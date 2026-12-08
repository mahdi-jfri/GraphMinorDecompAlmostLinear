module

public import MinorDecomp.Drivers.SplitWallExtractBranches
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Degree-2/3 branch processing (`SplitWallExtractProcDeg23`)

Implements and verifies `weProcessBranchDeg23`, which builds the local branch tree graph,
runs incidence construction and BFS, dispatches to `weBranchDeg2` or `weBranchDeg3`, and clears
`locId`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- Process a branch `u` of degree `2` or `3`: build local graph, build incidence arrays, run BFS,
dispatch to `weBranchDeg2` or `weBranchDeg3`, and clear `locId`. -/
wram_def weProcessBranchDeg23 (buildLocP incBuildP bfsP deg2P deg3P clearLocP : ℕ)
    (u, cnt, jPtr, bPtr, tPtr, incEP, incSdP, incCP, medP,
     a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP) {
  bLen := mem[bPtr]
  tLen := mem[tPtr]
  poolPos := mem[curP]
  incH := mem[curP + 1]
  tmp := buildLocP(jPtr, bPtr, tPtr, locIdP, gLocP)
  incH2 := incBuildP(gLocP, incH)
  mem[curP + 1] := incH2
  c0 := mem[incCP + (u + u + u)]
  r0 := mem[locIdP + c0]
  tmp := bfsP(bLen, tPtr, r0, incH, incH + bLen + 1, incH + bLen + 1 + tLen + tLen,
              bfsBase, bfsBase + bLen, bfsBase + 2 * bLen, bfsBase + 3 * bLen, bfsBase + 4 * bLen)
  if cnt == 2 {
    poolPos := deg2P(u, bPtr, locIdP, bfsBase + 3 * bLen, bfsBase + 4 * bLen,
                     bfsBase + 6 * bLen, bfsBase + 7 * bLen,
                     incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, poolPos)
  } else {
    poolPos := deg3P(u, bPtr, locIdP, bfsBase + 2 * bLen, bfsBase + 3 * bLen, bfsBase + 4 * bLen,
                     bfsBase + 5 * bLen, bfsBase + 6 * bLen, bfsBase + 7 * bLen,
                     incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, poolPos)
  }
  mem[curP] := poolPos
  tmp := clearLocP(bPtr, locIdP)
  return 0
}

/-- Input bundle for `weProcessBranchDeg23` and `weProcessOneBranch`. -/
structure WeProcessBranchInput where
  J : Graph
  Z : List ℕ
  R : ConcreteRow
  W_row : RowWitness
  Q : ℕ
  u : ℕ
  st : WeIncState
  joinIds : List ℕ
  c1Of : ℕ → ℕ
  c2Of : ℕ → ℕ
  meds : List ℕ
  arms : WeArmTables
  poolPos : ℕ
  incH : ℕ
  incRem : ℕ

/-- Specification of `weProcessBranchDeg23`. -/
def weProcessBranchDeg23Spec (w : ℕ) : Spec WeProcessBranchInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (bPtr : ℕ) (tPtr : ℕ) (incEP : ℕ) (incSdP : ℕ) (incCP : ℕ) (medP : ℕ)
      (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ) (poolP : ℕ)
      (locIdP : ℕ) (gLocP : ℕ) (bfsBase : ℕ) (curP : ℕ),
      let B := s.W_row.branches.getD s.u []
      let T := s.W_row.branchTrees.getD s.u []
      let cnt := (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length
      let need := B.length + 1 + (T.length + T.length) + (T.length + T.length)
      ⌜args = [s.u, cnt, jPtr, bPtr, tPtr, incEP, incSdP, incCP, medP,
          a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP] ∧
        s.J.IsSimple ∧ 2 ≤ s.Q ∧ s.R.graph = grid (2 * s.Q) (2 * s.Q) ∧
        s.W_row.IsValid s.J s.Z s.R ∧ s.u < 2 * s.Q * s.Q ∧
        (cnt = 2 ∨ cnt = 3) ∧
        WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of ∧
        s.meds.length = 2 * s.Q * s.Q ∧
        s.arms.a1Off.length = 3 * s.Q * s.Q ∧ s.arms.a1Len.length = 3 * s.Q * s.Q ∧
        s.arms.a2Off.length = 3 * s.Q * s.Q ∧ s.arms.a2Len.length = 3 * s.Q * s.Q ∧
        s.poolPos + 6 * B.length ≤ s.arms.pool.length ∧
        need ≤ s.incRem ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        gLocP + (2 + 2 * s.J.n) < 2 ^ w ∧
        bfsBase + 8 * s.J.n < 2 ^ w ∧
        s.incH + s.incRem < 2 ^ w ∧
        s.arms.pool.length < 2 ^ w ∧ 8 * s.Q * s.Q < 2 ^ w ∧ s.J.n + 1 < 2 ^ w⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list bPtr (encList B) *
      Assn.list tPtr (encList T) *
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
      (curP ↦ s.poolPos) * (curP + 1 ↦ s.incH) *
      Assn.tank s.incH s.incRem
  post := fun s args ret =>
    ⨆ (jPtr : ℕ) (bPtr : ℕ) (tPtr : ℕ) (incEP : ℕ) (incSdP : ℕ) (incCP : ℕ) (medP : ℕ)
      (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ) (poolP : ℕ)
      (locIdP : ℕ) (gLocP : ℕ) (bfsBase : ℕ) (curP : ℕ)
      (med : ℕ) (a1Off' : List ℕ) (a1Len' : List ℕ) (a2Off' : List ℕ) (a2Len' : List ℕ)
      (pool' : List ℕ) (poolPos' : ℕ),
      let B := s.W_row.branches.getD s.u []
      let T := s.W_row.branchTrees.getD s.u []
      let cnt := (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length
      let need := B.length + 1 + (T.length + T.length) + (T.length + T.length)
      let arms' : WeArmTables := ⟨a1Off', a1Len', a2Off', a2Len', pool'⟩
      ⌜args = [s.u, cnt, jPtr, bPtr, tPtr, incEP, incSdP, incCP, medP,
          a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP] ∧
        ret = 0 ∧
        s.poolPos ≤ poolPos' ∧ poolPos' ≤ s.poolPos + 6 * B.length ∧
        a1Off'.length = 3 * s.Q * s.Q ∧ a1Len'.length = 3 * s.Q * s.Q ∧
        a2Off'.length = 3 * s.Q * s.Q ∧ a2Len'.length = 3 * s.Q * s.Q ∧
        pool'.length = s.arms.pool.length ∧
        pool'.take s.poolPos = s.arms.pool.take s.poolPos ∧
        (∀ eIdx < (elemWallEdgePairs s.Q).length,
          ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).1 ≠ s.u →
          a1Off'.getD eIdx 0 = s.arms.a1Off.getD eIdx 0 ∧
          a1Len'.getD eIdx 0 = s.arms.a1Len.getD eIdx 0) ∧
        (∀ eIdx < (elemWallEdgePairs s.Q).length,
          ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).2 ≠ s.u →
          a2Off'.getD eIdx 0 = s.arms.a2Off.getD eIdx 0 ∧
          a2Len'.getD eIdx 0 = s.arms.a2Len.getD eIdx 0) ∧
        BranchSlotOk s.J s.W_row s.Q s.u s.st s.c1Of s.c2Of med arms' poolPos'⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list bPtr (encList B) *
      Assn.list tPtr (encList T) *
      Assn.list incEP s.st.incE *
      Assn.list incSdP s.st.incSide *
      Assn.list incCP s.st.incC *
      Assn.list medP (s.meds.set s.u med) *
      Assn.list a1OffP a1Off' *
      Assn.list a1LenP a1Len' *
      Assn.list a2OffP a2Off' *
      Assn.list a2LenP a2Len' *
      Assn.list poolP pool' *
      Assn.list locIdP (List.replicate s.J.n 0) *
      Assn.block gLocP (2 + 2 * s.J.n) *
      Assn.block bfsBase (8 * s.J.n) *
      (curP ↦ poolPos') * (curP + 1 ↦ s.incH + need) *
      Assn.block s.incH need *
      Assn.tank (s.incH + need) (s.incRem - need)

private lemma we_8blocks_split (bfsBase bLen : ℕ) :
    Assn.block bfsBase (8 * bLen) =
      Assn.block bfsBase bLen * Assn.block (bfsBase + bLen) bLen *
      Assn.block (bfsBase + 2 * bLen) bLen * Assn.block (bfsBase + 3 * bLen) bLen *
      Assn.block (bfsBase + 4 * bLen) bLen * Assn.block (bfsBase + 5 * bLen) bLen *
      Assn.block (bfsBase + 6 * bLen) bLen * Assn.block (bfsBase + 7 * bLen) bLen := by
  have hsp : ∀ k, Assn.block bfsBase ((k + 1) * bLen) =
      Assn.block bfsBase (k * bLen) * Assn.block (bfsBase + k * bLen) bLen := fun k => by
    rw [Nat.add_mul, one_mul]; exact Assn.block_add bfsBase (k * bLen) bLen
  rw [hsp 7, hsp 6, hsp 5, hsp 4, hsp 3, hsp 2, hsp 1]
  simp [one_mul]

private lemma weProcDeg23_cost_le {Kinc bLen tLen sz : ℕ} (ht : tLen < bLen) (hsz : sz ≤ 2 * bLen) :
    (45 * bLen + 95 * tLen + 80) + Kinc * (sz + 1) + (150 * bLen + 220 * tLen + 120) +
      (820 * bLen + 750) + (45 * bLen + 35) + 400 ≤
      (2 * Kinc + 1500) * (bLen + 1) + 1200 := by
  have hKmul : Kinc * (sz + 1) ≤ (2 * Kinc) * (bLen + 1) := by
    calc Kinc * (sz + 1)
        ≤ Kinc * (2 * (bLen + 1)) := Nat.mul_le_mul_left Kinc (by wr_omega)
      _ = (2 * Kinc) * (bLen + 1) := by ring
  have hdist : (2 * Kinc + 1500) * (bLen + 1) = (2 * Kinc) * (bLen + 1) + 1500 * bLen + 1500 := by
    ring
  rw [hdist]; wr_omega

private abbrev weProc23Names : List String :=
  ["u", "cnt", "jPtr", "bPtr", "tPtr", "incEP", "incSdP", "incCP", "medP",
   "a1OffP", "a1LenP", "a2OffP", "a2LenP", "poolP", "locIdP", "gLocP", "bfsBase", "curP",
   "bLen", "tLen", "poolPos", "incH", "tmp", "incH2", "c0", "r0"]

private lemma se_of_prod_eq {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs₁ Hs₂ : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : Hs₁.prod = Hs₂.prod) (hse : SE w p names l c Hs₂ s Q) :
    SE w p names l c Hs₁ s Q := by
  unfold SE at *; rwa [h]

private lemma se_chunk_deg2 {A1 A2 A3 A4 A5 A6 A7 A8 : List Assn} :
    (A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7 ++ A8).prod =
    ((A2 ++ A4 ++ A6 ++ A7).prod :: (A5 ++ A8 ++ A3 ++ A1)).prod := by
  simp only [List.prod_cons, List.prod_append]; ac_rfl

private lemma se_chunk_deg3 {A1 A2 A3 A4 A5 A6 A7 A8 : List Assn} :
    (A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7 ++ A8).prod =
    ((A2 ++ A4 ++ A6).prod :: (A5 ++ A7 ++ A8 ++ A3 ++ A1)).prod := by
  simp only [List.prod_cons, List.prod_append]; ac_rfl

private lemma se_unchunk_deg2 {G1 M1 F2 F3 D1 U1 U2 U3 : List Assn} :
    (((G1 ++ M1) ++ F2 ++ F3 ++ D1).prod :: (U1 ++ U2 ++ U3)).prod =
    (G1 ++ F2 ++ F3 ++ U1 ++ D1 ++ U2 ++ M1 ++ U3).prod := by
  simp only [List.prod_cons, List.prod_append]; ac_rfl

private lemma se_unchunk_deg3 {F1 F2 F3 U : List Assn} :
    ((F1 ++ F2 ++ F3).prod :: U).prod = (F1 ++ F2 ++ F3 ++ U).prod := by
  simp only [List.prod_cons, List.prod_append, mul_assoc]

/-- Shared tail (`mem[curP] := poolPos'; clearLocP; ret 0`) after `deg2P` or `deg3P`. -/
private lemma weProc23_fin {w : ℕ} {p : Program} {clearLocP Kinc : ℕ}
    (hcl : Meets w p clearLocP ((weBranchClearLocSpec w).withCost fun x _ => 45 * x.2.1.length + 35))
    {s : WeProcessBranchInput}
    {jPtr bPtr tPtr incEP incSdP incCP medP a1OffP a1LenP a2OffP a2LenP poolP
     locIdP gLocP bfsBase curP tmp poolPos' med : ℕ}
    {budget : ℤ} {locId vis dist parV parE a1Off' a1Len' a2Off' a2Len' pool' : List ℕ}
    (hB_nd : (s.W_row.branches.getD s.u []).Nodup)
    (hB_lt : ∀ v ∈ s.W_row.branches.getD s.u [], v < s.J.n)
    (hBleN : (s.W_row.branches.getD s.u []).length ≤ s.J.n)
    (hloc : IsBranchLocId s.J.n (s.W_row.branches.getD s.u []) locId)
    (hT : IsBranchBfsTree s.J (s.W_row.branches.getD s.u [])
      (locId.getD (s.st.incC.getD (3 * s.u) 0) 0) vis dist parV parE)
    (hpost :
      let B := s.W_row.branches.getD s.u []
      s.poolPos ≤ poolPos' ∧ poolPos' ≤ s.poolPos + 6 * B.length ∧
      a1Off'.length = 3 * s.Q * s.Q ∧ a1Len'.length = 3 * s.Q * s.Q ∧
      a2Off'.length = 3 * s.Q * s.Q ∧ a2Len'.length = 3 * s.Q * s.Q ∧
      pool'.length = s.arms.pool.length ∧
      pool'.take s.poolPos = s.arms.pool.take s.poolPos ∧
      (∀ eIdx < (elemWallEdgePairs s.Q).length,
        ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).1 ≠ s.u →
        a1Off'.getD eIdx 0 = s.arms.a1Off.getD eIdx 0 ∧
        a1Len'.getD eIdx 0 = s.arms.a1Len.getD eIdx 0) ∧
      (∀ eIdx < (elemWallEdgePairs s.Q).length,
        ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).2 ≠ s.u →
        a2Off'.getD eIdx 0 = s.arms.a2Off.getD eIdx 0 ∧
        a2Len'.getD eIdx 0 = s.arms.a2Len.getD eIdx 0) ∧
      BranchSlotOk s.J s.W_row s.Q s.u s.st s.c1Of s.c2Of med
        ⟨a1Off', a1Len', a2Off', a2Len', pool'⟩ poolPos')
    (hbud : (45 * (s.W_row.branches.getD s.u []).length + 80 : ℤ) ≤ budget) :
    let B := s.W_row.branches.getD s.u []
    let T := s.W_row.branchTrees.getD s.u []
    let cnt := (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length
    let need := B.length + 1 + (T.length + T.length) + (T.length + T.length)
    SE w p weProc23Names
      [s.u, cnt, jPtr, bPtr, tPtr, incEP, incSdP, incCP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP,
       B.length, T.length, poolPos', s.incH, tmp, s.incH + need,
       s.st.incC.getD (3 * s.u) 0, locId.getD (s.st.incC.getD (3 * s.u) 0) 0]
      budget
      [Assn.block gLocP (2 + 2 * s.J.n),
       Assn.block (bfsBase + 8 * B.length) (8 * s.J.n - 8 * B.length),
       curP ↦ s.poolPos, curP + 1 ↦ s.incH + need,
       Assn.list jPtr s.J.encode, Assn.tank (s.incH + need) (s.incRem - need),
       Assn.list tPtr (encList T), Assn.block s.incH need,
       Assn.block bfsBase B.length, Assn.list (bfsBase + B.length) vis,
       Assn.list bPtr (encList B), Assn.list locIdP locId,
       Assn.list (bfsBase + 2 * B.length) dist,
       Assn.list (bfsBase + 3 * B.length) parV, Assn.list (bfsBase + 4 * B.length) parE,
       Assn.block (bfsBase + 5 * B.length) B.length,
       Assn.block (bfsBase + 6 * B.length) B.length, Assn.block (bfsBase + 7 * B.length) B.length,
       Assn.list incEP s.st.incE, Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
       Assn.list medP (s.meds.set s.u med),
       Assn.list a1OffP a1Off', Assn.list a1LenP a1Len',
       Assn.list a2OffP a2Off', Assn.list a2LenP a2Len', Assn.list poolP pool']
      (Stmt.store (Expr.reg 17) (Expr.reg 20) ;;
       Stmt.call 22 clearLocP [Expr.reg 3, Expr.reg 14] ;;
       Stmt.ret (Expr.const 0))
      (fun o _ =>
        ((weProcessBranchDeg23Spec w).withCost fun s _ =>
          (2 * Kinc + 1500) * ((s.W_row.branches.getD s.u []).length + 1) + 1200).post s
          [s.u, cnt, jPtr, bPtr, tPtr, incEP, incSdP, incCP, medP,
           a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP] o.value) := by
  intro B T cnt need
  rcases hpost with ⟨hpGe, hpLe, ha1O', ha1L', ha2O', ha2L', hpL', hpTake', hna1, hna2, hslot⟩
  dsimp only [weProc23Names]
  sep_step -- mem[curP] := poolPos'
  sep_step from (s.J.n, B, locId) -- clearLocP
  sep_apply Assn.list_le_block (a := bfsBase + B.length) hT.2.2.2.1
  sep_apply Assn.list_le_block (a := bfsBase + 2 * B.length) hT.2.2.2.2.1
  sep_apply Assn.list_le_block (a := bfsBase + 3 * B.length) hT.2.2.2.2.2.1
  sep_apply Assn.list_le_block (a := bfsBase + 4 * B.length) hT.2.2.2.2.2.2.1
  sep_apply (we_8blocks_split bfsBase B.length).symm
  sep_apply we_merge2 (a := bfsBase) (b := bfsBase + 8 * B.length)
    (k1 := 8 * B.length) (k2 := 8 * s.J.n - 8 * B.length) (k3 := 8 * s.J.n) rfl
    (by dsimp only [B]; wr_omega)
  sep_run
  · clear * - hbud; dsimp only [B] at *; wr_omega

private lemma eval_bfs_off {w : ℕ} {ρ : Regs} {H : Assn} {bfsBase bLen k : ℕ}
    (h16 : ρ 16 = bfsBase) (h18 : ρ 18 = bLen)
    (hk : k < 2 ^ w) (hmul : k * bLen < 2 ^ w) (hadd : bfsBase + k * bLen < 2 ^ w) :
    EvalsTo w ρ H
      (Expr.bin BinOp.add (Expr.reg 16) (Expr.bin BinOp.mul (Expr.const k) (Expr.reg 18)))
      (bfsBase + k * bLen) := by
  refine EvalsTo.add (h16 ▸ EvalsTo.reg 16)
    (EvalsTo.mul (EvalsTo.const hk) (h18 ▸ EvalsTo.reg 18) hmul) hadd

private lemma le_mul_assoc_list_15 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 : Assn} :
    [A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15].prod =
    A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 := by
  simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]

private lemma le_mul_assoc_list_17 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 : Assn} :
    [A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17].prod =
    A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 := by
  simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]

private lemma pure_mul_assoc_15 {P : Prop} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 : Assn} :
    ⌜P⌝ * A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 =
    ⌜P⌝ * (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15) := by
  simp only [mul_assoc]

private lemma pure_mul_assoc_17 {P : Prop}
    {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 : Assn} :
    ⌜P⌝ * A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 =
    ⌜P⌝ * (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17) := by
  simp only [mul_assoc]

/-- Framed degree-2 call CPS helper (direct `SE.call_seq`, zero `sep_step` overhead). -/
private lemma weProc23_deg2_call {w : ℕ} {p : Program} {deg2P : ℕ}
    (hd2 : Meets w p deg2P ((weBranchDeg2Spec w).withCost fun s _ =>
      360 * (s.W_row.branches.getD s.u []).length + 450))
    {s : WeProcessBranchInput}
    {jPtr bPtr tPtr incEP incSdP incCP medP a1OffP a1LenP a2OffP a2LenP poolP
     locIdP gLocP bfsBase curP tmp cnt need : ℕ}
    {budget : ℤ} {F : Assn} {rest : Stmt} {Q : Outcome → Regs → Assn}
    {locId vis dist parV parE : List ℕ}
    (hQ : 2 ≤ s.Q) (hu : s.u < 2 * s.Q * s.Q)
    (hdeg2 : (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 2)
    (hinv : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of)
    (hmedL : s.meds.length = 2 * s.Q * s.Q)
    (ha1O : s.arms.a1Off.length = 3 * s.Q * s.Q) (ha1L : s.arms.a1Len.length = 3 * s.Q * s.Q)
    (ha2O : s.arms.a2Off.length = 3 * s.Q * s.Q) (ha2L : s.arms.a2Len.length = 3 * s.Q * s.Q)
    (hpoolB : s.poolPos + 6 * (s.W_row.branches.getD s.u []).length ≤ s.arms.pool.length)
    (hbfsB : bfsBase + 8 * (s.W_row.branches.getD s.u []).length < 2 ^ w)
    (hpoolF : s.arms.pool.length < 2 ^ w) (h8Q : 8 * s.Q * s.Q < 2 ^ w)
    (hBfit : (s.W_row.branches.getD s.u []).length + 1 < 2 ^ w)
    (hloc : IsBranchLocId s.J.n (s.W_row.branches.getD s.u []) locId)
    (hT : IsBranchBfsTree s.J (s.W_row.branches.getD s.u [])
      (locId.getD (s.st.incC.getD (3 * s.u) 0) 0) vis dist parV parE)
    (hcont : ∀ (med poolPos' : ℕ) (a1Off' a1Len' a2Off' a2Len' pool' : List ℕ) (budget' : ℤ),
      let B := s.W_row.branches.getD s.u []
      s.poolPos ≤ poolPos' → poolPos' ≤ s.poolPos + 6 * B.length →
      a1Off'.length = 3 * s.Q * s.Q → a1Len'.length = 3 * s.Q * s.Q →
      a2Off'.length = 3 * s.Q * s.Q → a2Len'.length = 3 * s.Q * s.Q →
      pool'.length = s.arms.pool.length → pool'.take s.poolPos = s.arms.pool.take s.poolPos →
      (∀ eIdx < (elemWallEdgePairs s.Q).length, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).1 ≠ s.u →
        a1Off'.getD eIdx 0 = s.arms.a1Off.getD eIdx 0 ∧ a1Len'.getD eIdx 0 = s.arms.a1Len.getD eIdx 0) →
      (∀ eIdx < (elemWallEdgePairs s.Q).length, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).2 ≠ s.u →
        a2Off'.getD eIdx 0 = s.arms.a2Off.getD eIdx 0 ∧ a2Len'.getD eIdx 0 = s.arms.a2Len.getD eIdx 0) →
      BranchSlotOk s.J s.W_row s.Q s.u s.st s.c1Of s.c2Of med ⟨a1Off', a1Len', a2Off', a2Len', pool'⟩ poolPos' →
      budget - (360 * B.length + 450 : ℤ) - 50 ≤ budget' →
      SE w p weProc23Names
        [s.u, cnt, jPtr, bPtr, tPtr, incEP, incSdP, incCP, medP,
         a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP,
         B.length, (s.W_row.branchTrees.getD s.u []).length, poolPos', s.incH, tmp, s.incH + need,
         s.st.incC.getD (3 * s.u) 0, locId.getD (s.st.incC.getD (3 * s.u) 0) 0]
        budget'
        [F, Assn.list bPtr (encList B), Assn.list locIdP locId,
         Assn.list (bfsBase + 3 * B.length) parV, Assn.list (bfsBase + 4 * B.length) parE,
         Assn.block (bfsBase + 6 * B.length) B.length, Assn.block (bfsBase + 7 * B.length) B.length,
         Assn.list incEP s.st.incE, Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
         Assn.list medP (s.meds.set s.u med),
         Assn.list a1OffP a1Off', Assn.list a1LenP a1Len',
         Assn.list a2OffP a2Off', Assn.list a2LenP a2Len', Assn.list poolP pool']
        rest Q) :
    let B := s.W_row.branches.getD s.u []
    SE w p weProc23Names
      [s.u, cnt, jPtr, bPtr, tPtr, incEP, incSdP, incCP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP,
       B.length, (s.W_row.branchTrees.getD s.u []).length, s.poolPos, s.incH, tmp, s.incH + need,
       s.st.incC.getD (3 * s.u) 0, locId.getD (s.st.incC.getD (3 * s.u) 0) 0]
      budget
      [F, Assn.list bPtr (encList B), Assn.list locIdP locId,
       Assn.list (bfsBase + 3 * B.length) parV, Assn.list (bfsBase + 4 * B.length) parE,
       Assn.block (bfsBase + 6 * B.length) B.length, Assn.block (bfsBase + 7 * B.length) B.length,
       Assn.list incEP s.st.incE, Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
       Assn.list medP s.meds, Assn.list a1OffP s.arms.a1Off, Assn.list a1LenP s.arms.a1Len,
       Assn.list a2OffP s.arms.a2Off, Assn.list a2LenP s.arms.a2Len, Assn.list poolP s.arms.pool]
      (Stmt.call 20 deg2P
         [Expr.reg 0, Expr.reg 3, Expr.reg 14,
          Expr.bin BinOp.add (Expr.reg 16) (Expr.bin BinOp.mul (Expr.const 3) (Expr.reg 18)),
          Expr.bin BinOp.add (Expr.reg 16) (Expr.bin BinOp.mul (Expr.const 4) (Expr.reg 18)),
          Expr.bin BinOp.add (Expr.reg 16) (Expr.bin BinOp.mul (Expr.const 6) (Expr.reg 18)),
          Expr.bin BinOp.add (Expr.reg 16) (Expr.bin BinOp.mul (Expr.const 7) (Expr.reg 18)),
          Expr.reg 5, Expr.reg 6, Expr.reg 7, Expr.reg 8, Expr.reg 9, Expr.reg 10, Expr.reg 11, Expr.reg 12,
          Expr.reg 13, Expr.reg 20] ;; rest) Q := by
  intro B
  wr_set degIn : WeBranchDegInput :=
    ⟨s.J, s.W_row, s.Q, s.u, s.st, s.joinIds, s.c1Of, s.c2Of,
     locId, locId.getD (s.st.incC.getD (3 * s.u) 0) 0, vis, dist, parV, parE,
     s.meds, s.arms, s.poolPos⟩
  wr_set cost : ℤ := ↑(360 * B.length + 450)
  have hw8 : 8 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have hbfsB' : bfsBase + 8 * B.length < 2 ^ w := hbfsB
  refine SE.call_seq hd2 degIn
    (vs := [s.u, bPtr, locIdP, bfsBase + 3 * B.length, bfsBase + 4 * B.length,
            bfsBase + 6 * B.length, bfsBase + 7 * B.length,
            incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, s.poolPos])
    (c₁ := budget - cost) (Hs₁ := [F]) (n := 35) ?_ ?_ (by simp) (by rfl) ?_
  · refine EvalsArgs.cons (EvalsTo.reg 0) (EvalsArgs.cons (EvalsTo.reg 3) (EvalsArgs.cons (EvalsTo.reg 14)
      (EvalsArgs.cons (eval_bfs_off rfl rfl (by wr_omega) (by clear * - hbfsB'; wr_omega) (by clear * - hbfsB'; wr_omega))
      (EvalsArgs.cons (eval_bfs_off rfl rfl (by wr_omega) (by clear * - hbfsB'; wr_omega) (by clear * - hbfsB'; wr_omega))
      (EvalsArgs.cons (eval_bfs_off rfl rfl (by wr_omega) (by clear * - hbfsB'; wr_omega) (by clear * - hbfsB'; wr_omega))
      (EvalsArgs.cons (eval_bfs_off rfl rfl (by wr_omega) (by clear * - hbfsB'; wr_omega) (by clear * - hbfsB'; wr_omega))
      (EvalsArgs.cons (EvalsTo.reg 5) (EvalsArgs.cons (EvalsTo.reg 6) (EvalsArgs.cons (EvalsTo.reg 7)
      (EvalsArgs.cons (EvalsTo.reg 8) (EvalsArgs.cons (EvalsTo.reg 9) (EvalsArgs.cons (EvalsTo.reg 10)
      (EvalsArgs.cons (EvalsTo.reg 11) (EvalsArgs.cons (EvalsTo.reg 12) (EvalsArgs.cons (EvalsTo.reg 13)
      (EvalsArgs.cons (EvalsTo.reg 20) EvalsArgs.nil))))))))))))))))
  · intro h c hpre
    rw [List.prod_cons, le_mul_assoc_list_15] at hpre
    have hsplit : ($ budget * (F * (Assn.list bPtr (encList B) * Assn.list locIdP locId *
        Assn.list (bfsBase + 3 * B.length) parV * Assn.list (bfsBase + 4 * B.length) parE *
        Assn.block (bfsBase + 6 * B.length) B.length * Assn.block (bfsBase + 7 * B.length) B.length *
        Assn.list incEP s.st.incE * Assn.list incSdP s.st.incSide * Assn.list incCP s.st.incC *
        Assn.list medP s.meds * Assn.list a1OffP s.arms.a1Off * Assn.list a1LenP s.arms.a1Len *
        Assn.list a2OffP s.arms.a2Off * Assn.list a2LenP s.arms.a2Len * Assn.list poolP s.arms.pool))) =
        ((Assn.list bPtr (encList B) * Assn.list locIdP locId *
        Assn.list (bfsBase + 3 * B.length) parV * Assn.list (bfsBase + 4 * B.length) parE *
        Assn.block (bfsBase + 6 * B.length) B.length * Assn.block (bfsBase + 7 * B.length) B.length *
        Assn.list incEP s.st.incE * Assn.list incSdP s.st.incSide * Assn.list incCP s.st.incC *
        Assn.list medP s.meds * Assn.list a1OffP s.arms.a1Off * Assn.list a1LenP s.arms.a1Len *
        Assn.list a2OffP s.arms.a2Off * Assn.list a2LenP s.arms.a2Len * Assn.list poolP s.arms.pool *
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
    simp only [weBranchDeg2Spec, Assn.iSup_apply]
    refine ⟨bPtr, locIdP, bfsBase + 3 * B.length, bfsBase + 4 * B.length,
      bfsBase + 6 * B.length, bfsBase + 7 * B.length,
      incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, ?_⟩
    rw [pure_mul_assoc_15]
    exact Assn.pure_mul_apply.mpr
      ⟨⟨rfl, hQ, hu, hinv, hdeg2, hloc, rfl, hT, hmedL, ha1O, ha1L, ha2O, ha2L, hpoolB, hpoolF, h8Q, hBfit⟩, h2ok⟩
  · intro poolPos' st ω h₀ hf c₀ hpre hd hin hok hw
    obtain ⟨hreg, hH⟩ := Assn.pure_credits_apply.mp hpre
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hH
    obtain ⟨hF, hP, cF, cP, hdFP, rfl, hcEq, hFok, hPok⟩ := hH
    simp only [Spec.withCost, weBranchDeg2Spec, Assn.iSup_apply] at hPok
    obtain ⟨bP', lP', pVP', pEP', vBP', eBP', iEP', iSP', iCP', mP', a1OP', a1LP', a2OP', a2LP', plP',
      med, a1Off', a1Len', a2Off', a2Len', pool', hPok⟩ := hPok
    rw [pure_mul_assoc_15] at hPok
    obtain ⟨⟨hargs_eq, hpGe, hpLe, ha1O', ha1L', ha2O', ha2L', hpL', hpTake', hna1, hna2, hslot⟩, hPat⟩ :=
      Assn.pure_mul_apply.mp hPok
    simp only [List.cons.injEq, and_true] at hargs_eq
    rcases hargs_eq with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
    refine hcont med poolPos' a1Off' a1Len' a2Off' a2Len' pool' (budget - cost - 35)
      hpGe hpLe ha1O' ha1L' ha2O' ha2L' hpL' hpTake' hna1 hna2 hslot (by dsimp only [cost, B]; wr_omega)
      st ω (hF.union hP) hf c₀ ?_ hd hin hok hw
    refine Assn.pure_credits_apply.mpr ⟨hreg, ?_⟩
    rw [List.prod_cons, le_mul_assoc_list_15]
    exact ⟨hF, hP, cF, cP, hdFP, rfl, hcEq, hFok, hPat⟩

/-- Framed degree-3 call CPS helper (direct `SE.call_seq`, zero `sep_step` overhead). -/
private lemma weProc23_deg3_call {w : ℕ} {p : Program} {deg3P : ℕ}
    (hd3 : Meets w p deg3P ((weBranchDeg3Spec w).withCost fun s _ =>
      820 * (s.W_row.branches.getD s.u []).length + 750))
    {s : WeProcessBranchInput}
    {jPtr bPtr tPtr incEP incSdP incCP medP a1OffP a1LenP a2OffP a2LenP poolP
     locIdP gLocP bfsBase curP tmp cnt need : ℕ}
    {budget : ℤ} {F : Assn} {rest : Stmt} {Q : Outcome → Regs → Assn}
    {locId vis dist parV parE : List ℕ}
    (hQ : 2 ≤ s.Q) (hu : s.u < 2 * s.Q * s.Q)
    (hdeg3 : (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 3)
    (hinv : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of)
    (hmedL : s.meds.length = 2 * s.Q * s.Q)
    (ha1O : s.arms.a1Off.length = 3 * s.Q * s.Q) (ha1L : s.arms.a1Len.length = 3 * s.Q * s.Q)
    (ha2O : s.arms.a2Off.length = 3 * s.Q * s.Q) (ha2L : s.arms.a2Len.length = 3 * s.Q * s.Q)
    (hpoolB : s.poolPos + 6 * (s.W_row.branches.getD s.u []).length ≤ s.arms.pool.length)
    (hbfsB : bfsBase + 8 * (s.W_row.branches.getD s.u []).length < 2 ^ w)
    (hpoolF : s.arms.pool.length < 2 ^ w) (h8Q : 8 * s.Q * s.Q < 2 ^ w)
    (hBfit : (s.W_row.branches.getD s.u []).length + 1 < 2 ^ w)
    (hloc : IsBranchLocId s.J.n (s.W_row.branches.getD s.u []) locId)
    (hT : IsBranchBfsTree s.J (s.W_row.branches.getD s.u [])
      (locId.getD (s.st.incC.getD (3 * s.u) 0) 0) vis dist parV parE)
    (hcont : ∀ (med poolPos' : ℕ) (a1Off' a1Len' a2Off' a2Len' pool' : List ℕ) (budget' : ℤ),
      let B := s.W_row.branches.getD s.u []
      s.poolPos ≤ poolPos' → poolPos' ≤ s.poolPos + 6 * B.length →
      a1Off'.length = 3 * s.Q * s.Q → a1Len'.length = 3 * s.Q * s.Q →
      a2Off'.length = 3 * s.Q * s.Q → a2Len'.length = 3 * s.Q * s.Q →
      pool'.length = s.arms.pool.length → pool'.take s.poolPos = s.arms.pool.take s.poolPos →
      (∀ eIdx < (elemWallEdgePairs s.Q).length, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).1 ≠ s.u →
        a1Off'.getD eIdx 0 = s.arms.a1Off.getD eIdx 0 ∧ a1Len'.getD eIdx 0 = s.arms.a1Len.getD eIdx 0) →
      (∀ eIdx < (elemWallEdgePairs s.Q).length, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).2 ≠ s.u →
        a2Off'.getD eIdx 0 = s.arms.a2Off.getD eIdx 0 ∧ a2Len'.getD eIdx 0 = s.arms.a2Len.getD eIdx 0) →
      BranchSlotOk s.J s.W_row s.Q s.u s.st s.c1Of s.c2Of med ⟨a1Off', a1Len', a2Off', a2Len', pool'⟩ poolPos' →
      budget - (820 * B.length + 750 : ℤ) - 65 ≤ budget' →
      SE w p weProc23Names
        [s.u, cnt, jPtr, bPtr, tPtr, incEP, incSdP, incCP, medP,
         a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP,
         B.length, (s.W_row.branchTrees.getD s.u []).length, poolPos', s.incH, tmp, s.incH + need,
         s.st.incC.getD (3 * s.u) 0, locId.getD (s.st.incC.getD (3 * s.u) 0) 0]
        budget'
        [F, Assn.list bPtr (encList B), Assn.list locIdP locId,
         Assn.list (bfsBase + 2 * B.length) dist,
         Assn.list (bfsBase + 3 * B.length) parV, Assn.list (bfsBase + 4 * B.length) parE,
         Assn.block (bfsBase + 5 * B.length) B.length,
         Assn.block (bfsBase + 6 * B.length) B.length, Assn.block (bfsBase + 7 * B.length) B.length,
         Assn.list incEP s.st.incE, Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
         Assn.list medP (s.meds.set s.u med),
         Assn.list a1OffP a1Off', Assn.list a1LenP a1Len',
         Assn.list a2OffP a2Off', Assn.list a2LenP a2Len', Assn.list poolP pool']
        rest Q) :
    let B := s.W_row.branches.getD s.u []
    SE w p weProc23Names
      [s.u, cnt, jPtr, bPtr, tPtr, incEP, incSdP, incCP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP,
       B.length, (s.W_row.branchTrees.getD s.u []).length, s.poolPos, s.incH, tmp, s.incH + need,
       s.st.incC.getD (3 * s.u) 0, locId.getD (s.st.incC.getD (3 * s.u) 0) 0]
      budget
      [F, Assn.list bPtr (encList B), Assn.list locIdP locId,
       Assn.list (bfsBase + 2 * B.length) dist,
       Assn.list (bfsBase + 3 * B.length) parV, Assn.list (bfsBase + 4 * B.length) parE,
       Assn.block (bfsBase + 5 * B.length) B.length,
       Assn.block (bfsBase + 6 * B.length) B.length, Assn.block (bfsBase + 7 * B.length) B.length,
       Assn.list incEP s.st.incE, Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
       Assn.list medP s.meds, Assn.list a1OffP s.arms.a1Off, Assn.list a1LenP s.arms.a1Len,
       Assn.list a2OffP s.arms.a2Off, Assn.list a2LenP s.arms.a2Len, Assn.list poolP s.arms.pool]
      (Stmt.call 20 deg3P
         [Expr.reg 0, Expr.reg 3, Expr.reg 14,
          Expr.bin BinOp.add (Expr.reg 16) (Expr.bin BinOp.mul (Expr.const 2) (Expr.reg 18)),
          Expr.bin BinOp.add (Expr.reg 16) (Expr.bin BinOp.mul (Expr.const 3) (Expr.reg 18)),
          Expr.bin BinOp.add (Expr.reg 16) (Expr.bin BinOp.mul (Expr.const 4) (Expr.reg 18)),
          Expr.bin BinOp.add (Expr.reg 16) (Expr.bin BinOp.mul (Expr.const 5) (Expr.reg 18)),
          Expr.bin BinOp.add (Expr.reg 16) (Expr.bin BinOp.mul (Expr.const 6) (Expr.reg 18)),
          Expr.bin BinOp.add (Expr.reg 16) (Expr.bin BinOp.mul (Expr.const 7) (Expr.reg 18)),
          Expr.reg 5, Expr.reg 6, Expr.reg 7, Expr.reg 8, Expr.reg 9, Expr.reg 10, Expr.reg 11, Expr.reg 12,
          Expr.reg 13, Expr.reg 20] ;; rest) Q := by
  intro B
  wr_set degIn : WeBranchDegInput :=
    ⟨s.J, s.W_row, s.Q, s.u, s.st, s.joinIds, s.c1Of, s.c2Of,
     locId, locId.getD (s.st.incC.getD (3 * s.u) 0) 0, vis, dist, parV, parE,
     s.meds, s.arms, s.poolPos⟩
  wr_set cost : ℤ := ↑(820 * B.length + 750)
  have hw8 : 8 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have hbfsB' : bfsBase + 8 * B.length < 2 ^ w := hbfsB
  refine SE.call_seq hd3 degIn
    (vs := [s.u, bPtr, locIdP, bfsBase + 2 * B.length, bfsBase + 3 * B.length,
            bfsBase + 4 * B.length, bfsBase + 5 * B.length, bfsBase + 6 * B.length,
            bfsBase + 7 * B.length,
            incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, s.poolPos])
    (c₁ := budget - cost) (Hs₁ := [F]) (n := 45) ?_ ?_ (by simp) (by rfl) ?_
  · refine EvalsArgs.cons (EvalsTo.reg 0) (EvalsArgs.cons (EvalsTo.reg 3) (EvalsArgs.cons (EvalsTo.reg 14)
      (EvalsArgs.cons (eval_bfs_off rfl rfl (by wr_omega) (by clear * - hbfsB'; wr_omega) (by clear * - hbfsB'; wr_omega))
      (EvalsArgs.cons (eval_bfs_off rfl rfl (by wr_omega) (by clear * - hbfsB'; wr_omega) (by clear * - hbfsB'; wr_omega))
      (EvalsArgs.cons (eval_bfs_off rfl rfl (by wr_omega) (by clear * - hbfsB'; wr_omega) (by clear * - hbfsB'; wr_omega))
      (EvalsArgs.cons (eval_bfs_off rfl rfl (by wr_omega) (by clear * - hbfsB'; wr_omega) (by clear * - hbfsB'; wr_omega))
      (EvalsArgs.cons (eval_bfs_off rfl rfl (by wr_omega) (by clear * - hbfsB'; wr_omega) (by clear * - hbfsB'; wr_omega))
      (EvalsArgs.cons (eval_bfs_off rfl rfl (by wr_omega) (by clear * - hbfsB'; wr_omega) (by clear * - hbfsB'; wr_omega))
      (EvalsArgs.cons (EvalsTo.reg 5) (EvalsArgs.cons (EvalsTo.reg 6) (EvalsArgs.cons (EvalsTo.reg 7)
      (EvalsArgs.cons (EvalsTo.reg 8) (EvalsArgs.cons (EvalsTo.reg 9) (EvalsArgs.cons (EvalsTo.reg 10)
      (EvalsArgs.cons (EvalsTo.reg 11) (EvalsArgs.cons (EvalsTo.reg 12) (EvalsArgs.cons (EvalsTo.reg 13)
      (EvalsArgs.cons (EvalsTo.reg 20) EvalsArgs.nil))))))))))))))))))
  · intro h c hpre
    rw [List.prod_cons, le_mul_assoc_list_17] at hpre
    have hsplit : ($ budget * (F * (Assn.list bPtr (encList B) * Assn.list locIdP locId *
        Assn.list (bfsBase + 2 * B.length) dist * Assn.list (bfsBase + 3 * B.length) parV *
        Assn.list (bfsBase + 4 * B.length) parE * Assn.block (bfsBase + 5 * B.length) B.length *
        Assn.block (bfsBase + 6 * B.length) B.length * Assn.block (bfsBase + 7 * B.length) B.length *
        Assn.list incEP s.st.incE * Assn.list incSdP s.st.incSide * Assn.list incCP s.st.incC *
        Assn.list medP s.meds * Assn.list a1OffP s.arms.a1Off * Assn.list a1LenP s.arms.a1Len *
        Assn.list a2OffP s.arms.a2Off * Assn.list a2LenP s.arms.a2Len * Assn.list poolP s.arms.pool))) =
        ((Assn.list bPtr (encList B) * Assn.list locIdP locId *
        Assn.list (bfsBase + 2 * B.length) dist * Assn.list (bfsBase + 3 * B.length) parV *
        Assn.list (bfsBase + 4 * B.length) parE * Assn.block (bfsBase + 5 * B.length) B.length *
        Assn.block (bfsBase + 6 * B.length) B.length * Assn.block (bfsBase + 7 * B.length) B.length *
        Assn.list incEP s.st.incE * Assn.list incSdP s.st.incSide * Assn.list incCP s.st.incC *
        Assn.list medP s.meds * Assn.list a1OffP s.arms.a1Off * Assn.list a1LenP s.arms.a1Len *
        Assn.list a2OffP s.arms.a2Off * Assn.list a2LenP s.arms.a2Len * Assn.list poolP s.arms.pool *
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
    simp only [weBranchDeg3Spec, Assn.iSup_apply]
    refine ⟨bPtr, locIdP, bfsBase + 2 * B.length, bfsBase + 3 * B.length, bfsBase + 4 * B.length,
      bfsBase + 5 * B.length, bfsBase + 6 * B.length, bfsBase + 7 * B.length,
      incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, ?_⟩
    rw [pure_mul_assoc_17]
    exact Assn.pure_mul_apply.mpr
      ⟨⟨rfl, hQ, hu, hinv, hdeg3, hloc, rfl, hT, hmedL, ha1O, ha1L, ha2O, ha2L, hpoolB, hpoolF, h8Q, hBfit⟩, h2ok⟩
  · intro poolPos' st ω h₀ hf c₀ hpre hd hin hok hw
    obtain ⟨hreg, hH⟩ := Assn.pure_credits_apply.mp hpre
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hH
    obtain ⟨hF, hP, cF, cP, hdFP, rfl, hcEq, hFok, hPok⟩ := hH
    simp only [Spec.withCost, weBranchDeg3Spec, Assn.iSup_apply] at hPok
    obtain ⟨bP', lP', dP', pVP', pEP', mkP', vBP', eBP', iEP', iSP', iCP', mP', a1OP', a1LP', a2OP', a2LP', plP',
      med, a1Off', a1Len', a2Off', a2Len', pool', hPok⟩ := hPok
    rw [pure_mul_assoc_17] at hPok
    obtain ⟨⟨hargs_eq, hpGe, hpLe, ha1O', ha1L', ha2O', ha2L', hpL', hpTake', hna1, hna2, hslot⟩, hPat⟩ :=
      Assn.pure_mul_apply.mp hPok
    simp only [List.cons.injEq, and_true] at hargs_eq
    rcases hargs_eq with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
    refine hcont med poolPos' a1Off' a1Len' a2Off' a2Len' pool' (budget - cost - 45)
      hpGe hpLe ha1O' ha1L' ha2O' ha2L' hpL' hpTake' hna1 hna2 hslot (by dsimp only [cost, B]; wr_omega)
      st ω (hF.union hP) hf c₀ ?_ hd hin hok hw
    refine Assn.pure_credits_apply.mpr ⟨hreg, ?_⟩
    rw [List.prod_cons, le_mul_assoc_list_17]
    exact ⟨hF, hP, cF, cP, hdFP, rfl, hcEq, hFok, hPat⟩

theorem weProcessBranchDeg23_meets {w : ℕ} {p : Program}
    {f buildLocP incBuildP bfsP deg2P deg3P clearLocP Kinc : ℕ}
    (hp : p.procs[f]? = some (weProcessBranchDeg23 buildLocP incBuildP bfsP deg2P deg3P clearLocP))
    (hbl : Meets w p buildLocP ((weBranchBuildLocSpec w).withCost fun x _ =>
      45 * x.2.1.length + 95 * x.2.2.length + 80))
    (hinc : Meets w p incBuildP ((incBuildSpec w).withCost fun x _ => Kinc * (x.1.size + 1)))
    (hbfs : Meets w p bfsP ((weBranchBfsSpec w).withCost fun s _ =>
      150 * s.B.length + 220 * s.T.length + 120))
    (hd2 : Meets w p deg2P ((weBranchDeg2Spec w).withCost fun s _ =>
      360 * (s.W_row.branches.getD s.u []).length + 450))
    (hd3 : Meets w p deg3P ((weBranchDeg3Spec w).withCost fun s _ =>
      820 * (s.W_row.branches.getD s.u []).length + 750))
    (hcl : Meets w p clearLocP ((weBranchClearLocSpec w).withCost fun x _ =>
      45 * x.2.1.length + 35)) :
    Meets w p f ((weProcessBranchDeg23Spec w).withCost fun s _ =>
      (2 * Kinc + 1500) * ((s.W_row.branches.getD s.u []).length + 1) + 1200) := by
  sep_enter s with hJ hQ hRg hW hu hcnt23 hinv hmedL ha1O ha1L ha2O ha2L hpoolB hneed
    hjFit hgFit hbfsFit hincFit hpoolF h8Q hnFit
  have hJv : s.J.IsValid := hJ.1
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  wr_set B := s.W_row.branches.getD s.u []
  wr_set T := s.W_row.branchTrees.getD s.u []
  wr_set need := B.length + 1 + (T.length + T.length) + (T.length + T.length)
  have huR : s.u < s.R.graph.n := by
    have hRn : s.R.graph.n = (2 * s.Q) * (2 * s.Q) := by rw [hRg]; rfl
    rw [hRn]; wr_nlinarith only [hu, hQ]
  have hbu := hW.2.2.2.1 s.u huR
  have hB_nd : B.Nodup := hbu.1
  have hB_lt : ∀ v ∈ B, v < s.J.n := fun v hv => hbu.2.1 v (List.mem_toFinset.mpr hv)
  have hBT : 0 < B.length ∧ T.length < B.length := rowWitness_branch_tree_lt hJ hW huR
  have hBleN : B.length ≤ s.J.n := by
    have hsub : B.toFinset ⊆ Finset.range s.J.n := fun v hv =>
      Finset.mem_range.mpr (hbu.2.1 v hv)
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hbu.1, Finset.card_range] at hc; exact hc
  have hBfit : B.length + 1 < 2 ^ w := by wr_omega
  have hTok : ∀ eid ∈ T, eid < s.J.m ∧
      (s.J.edges.getD eid (0, 0)).1 ∈ B ∧ (s.J.edges.getD eid (0, 0)).2 ∈ B := fun eid he => by
    have h1 := hbu.2.2.2.2.1 eid he
    exact ⟨h1.1, List.mem_toFinset.mp h1.2.1, List.mem_toFinset.mp h1.2.2⟩
  have hBenc : Assn.list bPtr (encList B) = (bPtr ↦ B.length) * Assn.list (bPtr + 1) B := by
    simp [encList, Assn.list_cons]
  have hTenc : Assn.list tPtr (encList T) = (tPtr ↦ T.length) * Assn.list (tPtr + 1) T := by
    simp [encList, Assn.list_cons]
  sep_apply hBenc
  sep_apply hTenc
  sep_step -- bLen := mem[bPtr]
  sep_step -- tLen := mem[tPtr]
  sep_apply hBenc.symm
  sep_apply hTenc.symm
  sep_step -- poolPos := mem[curP]
  sep_step -- incH := mem[curP + 1]
  sep_apply we_block_split_le (p := gLocP) (a := 2 + (T.length + T.length)) (b := 2 + 2 * s.J.n) (by wr_omega)
  sep_step from (s.J, B, T) with hloc hGloc hGn hGm hGe
  have htank_rw : Assn.tank s.incH s.incRem =
      Assn.tank s.incH ((branchLocGraph s.J B T locId).n + 1 +
        ((branchLocGraph s.J B T locId).m + (branchLocGraph s.J B T locId).m) +
        ((branchLocGraph s.J B T locId).m + (branchLocGraph s.J B T locId).m) + (s.incRem - need)) := by
    congr 1; dsimp only [need]; rw [hGn, hGm]; wr_omega
  sep_apply htank_rw
  sep_step from (branchLocGraph s.J B T locId, s.incRem - need)
  have hGloc_encL : (branchLocGraph s.J B T locId).encode.length = 2 + (T.length + T.length) := by
    rw [graph_encode_length, hGm]; wr_omega
  sep_apply Assn.list_le_block (a := gLocP) hGloc_encL
  sep_apply we_merge2 (a := gLocP) (b := gLocP + (2 + (T.length + T.length)))
    (k1 := 2 + (T.length + T.length)) (k2 := 2 + 2 * s.J.n - (2 + (T.length + T.length)))
    (k3 := 2 + 2 * s.J.n) rfl (by wr_omega)
  have hGloc_need : (branchLocGraph s.J B T locId).n + 1 +
      ((branchLocGraph s.J B T locId).m + (branchLocGraph s.J B T locId).m) +
      ((branchLocGraph s.J B T locId).m + (branchLocGraph s.J B T locId).m) = need := by
    dsimp only [need]; rw [hGn, hGm]
  have hincH2_eq : incH2 = s.incH + need := by
    rw [hincH2, ← hGloc_need]; wr_omega
  subst hincH2_eq
  rw [hGloc_need]
  sep_step -- mem[curP + 1] := incH2
  have h3u_eq : s.u + s.u + s.u = 3 * s.u := by wr_omega
  have h3u_lt : 3 * s.u < s.st.incC.length := by rw [hinv.2.2.2.2.1]; wr_omega
  have hc0_loc : s.st.incC.getD (3 * s.u) 0 < locId.length := by
    rw [hloc.1]; exact (we_slot_info hinv hu (r := 0) (by wr_omega)).2.2.2.2.2.2.2.1
  have hr0_lt : locId.getD (s.st.incC.getD (3 * s.u) 0) 0 < B.length :=
    (we_locId_of_mem hloc (we_slot_info hinv hu (r := 0) (by wr_omega)).2.2.2.2.2.2.2.2).1
  sep_step with hc0_s; rw [← we_getD_lt (d := 0) (by wr_omega : s.u + s.u + s.u < s.st.incC.length), h3u_eq] at hc0_s; subst hc0_s
  sep_step with hr0_s; rw [← we_getD_lt (d := 0) hc0_loc] at hr0_s; subst hr0_s
  sep_apply we_block_split_le (p := bfsBase) (a := 8 * B.length) (b := 8 * s.J.n) (by wr_omega)
  sep_apply we_8blocks_split bfsBase B.length
  have hinc_rw : incAssn s.incH (s.incH + (branchLocGraph s.J B T locId).n + 1)
      (s.incH + (branchLocGraph s.J B T locId).n + 1 +
        ((branchLocGraph s.J B T locId).m + (branchLocGraph s.J B T locId).m))
      (branchLocGraph s.J B T locId) =
      incAssn s.incH (s.incH + B.length + 1) (s.incH + B.length + 1 + T.length + T.length)
        (branchLocGraph s.J B T locId) := by
    rw [hGn, hGm, show s.incH + B.length + 1 + (T.length + T.length) = s.incH + B.length + 1 + T.length + T.length by wr_omega]
  sep_apply hinc_rw
  have hbfs_conn : (SimpleGraph.induce (↑B.toFinset) (branchTreeGraph s.J T)).Connected :=
    hbu.2.2.2.2.2.connected
  sep_step from (⟨s.J, B, T, branchLocGraph s.J B T locId,
    locId.getD (s.st.incC.getD (3 * s.u) 0) 0⟩ : WeBranchBfsInput) with hT _
  sep_apply hinc_rw.symm
  sep_apply we_incAssn_le_block s.incH hGloc
  rw [hGloc_need]
  have hGloc_sz : (branchLocGraph s.J B T locId).size ≤ 2 * B.length := by
    unfold Graph.size; rw [hGn, hGm]; wr_omega
  have hcost := weProcDeg23_cost_le (Kinc := Kinc) hBT.2 hGloc_sz
  have hbfsB : bfsBase + 8 * B.length < 2 ^ w := by clear * - hbfsFit hBleN; wr_omega
  sep_step -- if cnt == 2
  · refine se_of_prod_eq
      (se_chunk_deg2
        (A1 := [Assn.list incEP s.st.incE, Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
                Assn.list medP s.meds, Assn.list a1OffP s.arms.a1Off, Assn.list a1LenP s.arms.a1Len,
                Assn.list a2OffP s.arms.a2Off, Assn.list a2LenP s.arms.a2Len, Assn.list poolP s.arms.pool])
        (A2 := [Assn.block gLocP (2 + 2 * s.J.n)] ++ [Assn.block (bfsBase + 5 * B.length) B.length])
        (A3 := [Assn.block (bfsBase + 6 * B.length) B.length, Assn.block (bfsBase + 7 * B.length) B.length])
        (A4 := [Assn.block (bfsBase + 8 * B.length) (8 * s.J.n - 8 * B.length),
                curP ↦ s.poolPos, curP + 1 ↦ s.incH + need, Assn.list jPtr s.J.encode])
        (A5 := [Assn.list bPtr (encList B), Assn.list locIdP locId])
        (A6 := [Assn.tank (s.incH + need) (s.incRem - need), Assn.list tPtr (encList T),
                Assn.block s.incH need, Assn.block bfsBase B.length, Assn.list (bfsBase + B.length) vis])
        (A7 := [Assn.list (bfsBase + 2 * B.length) dist])
        (A8 := [Assn.list (bfsBase + 3 * B.length) parV, Assn.list (bfsBase + 4 * B.length) parE])) ?_
    refine weProc23_deg2_call hd2 hQ hu hcond hinv hmedL ha1O ha1L ha2O ha2L hpoolB hbfsB hpoolF h8Q
      hBfit hloc hT
      fun med poolPos' a1Off' a1Len' a2Off' a2Len' pool' bud' hpGe hpLe ha1O' ha1L' ha2O' ha2L'
        hpL' hpTake' hna1 hna2 hslot hbud' => ?_
    refine se_of_prod_eq
      (se_unchunk_deg2
        (U1 := [Assn.list bPtr (encList B), Assn.list locIdP locId])
        (U2 := [Assn.list (bfsBase + 3 * B.length) parV, Assn.list (bfsBase + 4 * B.length) parE])
        (U3 := [Assn.block (bfsBase + 6 * B.length) B.length, Assn.block (bfsBase + 7 * B.length) B.length,
                Assn.list incEP s.st.incE, Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
                Assn.list medP (s.meds.set s.u med), Assn.list a1OffP a1Off', Assn.list a1LenP a1Len',
                Assn.list a2OffP a2Off', Assn.list a2LenP a2Len', Assn.list poolP pool']))
      (weProc23_fin hcl hB_nd hB_lt hBleN hloc hT
        ⟨hpGe, hpLe, ha1O', ha1L', ha2O', ha2L', hpL', hpTake', hna1, hna2, hslot⟩ ?_)
    clear * - hcost hbud'; dsimp only [B, T] at *; wr_omega
  · refine se_of_prod_eq
      (se_chunk_deg3
        (A1 := [Assn.list incEP s.st.incE, Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
                Assn.list medP s.meds, Assn.list a1OffP s.arms.a1Off, Assn.list a1LenP s.arms.a1Len,
                Assn.list a2OffP s.arms.a2Off, Assn.list a2LenP s.arms.a2Len, Assn.list poolP s.arms.pool])
        (A2 := [Assn.block gLocP (2 + 2 * s.J.n)])
        (A3 := [Assn.block (bfsBase + 5 * B.length) B.length,
                Assn.block (bfsBase + 6 * B.length) B.length, Assn.block (bfsBase + 7 * B.length) B.length])
        (A4 := [Assn.block (bfsBase + 8 * B.length) (8 * s.J.n - 8 * B.length),
                curP ↦ s.poolPos, curP + 1 ↦ s.incH + need, Assn.list jPtr s.J.encode])
        (A5 := [Assn.list bPtr (encList B), Assn.list locIdP locId])
        (A6 := [Assn.tank (s.incH + need) (s.incRem - need), Assn.list tPtr (encList T),
                Assn.block s.incH need, Assn.block bfsBase B.length, Assn.list (bfsBase + B.length) vis])
        (A7 := [Assn.list (bfsBase + 2 * B.length) dist])
        (A8 := [Assn.list (bfsBase + 3 * B.length) parV, Assn.list (bfsBase + 4 * B.length) parE])) ?_
    refine weProc23_deg3_call hd3 hQ hu (hcnt23.resolve_left hcond) hinv hmedL ha1O ha1L ha2O ha2L
      hpoolB hbfsB hpoolF h8Q hBfit hloc hT
      fun med poolPos' a1Off' a1Len' a2Off' a2Len' pool' bud' hpGe hpLe ha1O' ha1L' ha2O' ha2L'
        hpL' hpTake' hna1 hna2 hslot hbud' => ?_
    refine se_of_prod_eq se_unchunk_deg3
      (weProc23_fin hcl hB_nd hB_lt hBleN hloc hT
        ⟨hpGe, hpLe, ha1O', ha1L', ha2O', ha2L', hpL', hpTake', hna1, hna2, hslot⟩ ?_)
    clear * - hcost hbud'; dsimp only [B, T] at *; wr_omega

end MinorDecomp
