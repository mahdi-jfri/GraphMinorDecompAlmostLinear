module

public import MinorDecomp.Drivers.SplitWallExtractProcDeg23
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Per-branch wall extraction (`SplitWallExtractProcOne`)

Implements and verifies `weProcessOneBranch`, which dispatches a branch `u < 2 * Q * Q` of any
degree `0, 1, 2, 3` (delegating degrees `2` and `3` to `weProcessBranchDeg23`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- Process one branch `u < 2 * Q * Q` of any degree `0, 1, 2, 3`. -/
wram_def weProcessOneBranch (storeP deg23P : ℕ)
    (u, jPtr, bPtr, tPtr, incCntP, incEP, incSdP, incCP, medP,
     a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP) {
  cnt := mem[incCntP + u]
  if cnt == 0 {
    med := mem[bPtr + 1]
    mem[medP + u] := med
  } else {
    if cnt == 1 {
      s := u + u + u
      c0 := mem[incCP + s]
      e0 := mem[incEP + s]
      sd0 := mem[incSdP + s]
      mem[medP + u] := c0
      mem[bfsBase] := c0
      poolPos := mem[curP]
      poolPos := storeP(e0, sd0, bfsBase, bfsBase + 1, 1, 0, poolP, poolPos,
                        a1OffP, a1LenP, a2OffP, a2LenP)
      mem[curP] := poolPos
    } else {
      tmp := deg23P(u, cnt, jPtr, bPtr, tPtr, incEP, incSdP, incCP, medP,
                    a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP)
    }
  }
  return 0
}

/-- Specification of `weProcessOneBranch`. -/
def weProcessOneBranchSpec (w : ℕ) : Spec WeProcessBranchInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (bPtr : ℕ) (tPtr : ℕ) (incCntP : ℕ) (incEP : ℕ) (incSdP : ℕ) (incCP : ℕ)
      (medP : ℕ) (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ) (poolP : ℕ)
      (locIdP : ℕ) (gLocP : ℕ) (bfsBase : ℕ) (curP : ℕ),
      let B := s.W_row.branches.getD s.u []
      let T := s.W_row.branchTrees.getD s.u []
      let need := B.length + 1 + (T.length + T.length) + (T.length + T.length)
      ⌜args = [s.u, jPtr, bPtr, tPtr, incCntP, incEP, incSdP, incCP, medP,
          a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP] ∧
        s.J.IsSimple ∧ 2 ≤ s.Q ∧ s.R.graph = grid (2 * s.Q) (2 * s.Q) ∧
        s.W_row.IsValid s.J s.Z s.R ∧ s.u < 2 * s.Q * s.Q ∧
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
      (curP ↦ s.poolPos) * (curP + 1 ↦ s.incH) *
      Assn.tank s.incH s.incRem
  post := fun s args ret =>
    ⨆ (jPtr : ℕ) (bPtr : ℕ) (tPtr : ℕ) (incCntP : ℕ) (incEP : ℕ) (incSdP : ℕ) (incCP : ℕ)
      (medP : ℕ) (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ) (poolP : ℕ)
      (locIdP : ℕ) (gLocP : ℕ) (bfsBase : ℕ) (curP : ℕ)
      (med : ℕ) (a1Off' : List ℕ) (a1Len' : List ℕ) (a2Off' : List ℕ) (a2Len' : List ℕ)
      (pool' : List ℕ) (poolPos' : ℕ) (used : ℕ),
      let B := s.W_row.branches.getD s.u []
      let T := s.W_row.branchTrees.getD s.u []
      let need := B.length + 1 + (T.length + T.length) + (T.length + T.length)
      let arms' : WeArmTables := ⟨a1Off', a1Len', a2Off', a2Len', pool'⟩
      ⌜args = [s.u, jPtr, bPtr, tPtr, incCntP, incEP, incSdP, incCP, medP,
          a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP] ∧
        ret = 0 ∧
        used ≤ need ∧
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
      Assn.list incCntP s.st.incCnt *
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
      (curP ↦ poolPos') * (curP + 1 ↦ s.incH + used) *
      Assn.block s.incH used *
      Assn.tank (s.incH + used) (s.incRem - used)

/-- Pure postcondition lemma for the degree-1 branch case of `weProcessOneBranch`. -/
private lemma we_deg1_post {s : WeProcessBranchInput} {pool' : List ℕ}
    (hu : s.u < 2 * s.Q * s.Q)
    (hinv : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of)
    (hcnt1 : (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 1)
    (ha1O : s.arms.a1Off.length = 3 * s.Q * s.Q) (ha1L : s.arms.a1Len.length = 3 * s.Q * s.Q)
    (ha2O : s.arms.a2Off.length = 3 * s.Q * s.Q) (ha2L : s.arms.a2Len.length = 3 * s.Q * s.Q)
    (harm0_eq : decodePoolArm pool' s.poolPos 1 =
      if 0 = 0 then ⟨[s.st.incC.getD (3 * s.u) 0].take 1, ([] : List ℕ).take (1 - 1)⟩
      else reversePath ⟨[s.st.incC.getD (3 * s.u) 0].take 1, ([] : List ℕ).take (1 - 1)⟩) :
    let numE := (elemWallEdgePairs s.Q).length
    let e0 := (weIncList s.Q numE s.u)[0]'(by dsimp [numE]; rw [hcnt1]; decide)
    let c0 := s.st.incC.getD (3 * s.u) 0
    let sd0 := s.st.incSide.getD (3 * s.u) 0
    let a1O1 := if sd0 = 0 then s.arms.a1Off.set e0 s.poolPos else s.arms.a1Off
    let a1L1 := if sd0 = 0 then s.arms.a1Len.set e0 1 else s.arms.a1Len
    let a2O1 := if sd0 = 0 then s.arms.a2Off else s.arms.a2Off.set e0 s.poolPos
    let a2L1 := if sd0 = 0 then s.arms.a2Len else s.arms.a2Len.set e0 1
    (∀ eIdx < numE, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).1 ≠ s.u →
      a1O1.getD eIdx 0 = s.arms.a1Off.getD eIdx 0 ∧ a1L1.getD eIdx 0 = s.arms.a1Len.getD eIdx 0) ∧
    (∀ eIdx < numE, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).2 ≠ s.u →
      a2O1.getD eIdx 0 = s.arms.a2Off.getD eIdx 0 ∧ a2L1.getD eIdx 0 = s.arms.a2Len.getD eIdx 0) ∧
    BranchSlotOk s.J s.W_row s.Q s.u s.st s.c1Of s.c2Of c0
      ⟨a1O1, a1L1, a2O1, a2L1, pool'⟩ (s.poolPos + 1 + (1 - 1)) := by
  intro numE e0 c0 sd0 a1O1 a1L1 a2O1 a2L1
  have hs0 := we_slot_info hinv hu (r := 0) (by rw [hcnt1]; decide)
  have hs0Sd : sd0 = if ((elemWallEdgePairs s.Q).getD e0 (0, 0)).1 = s.u then 0 else 1 := hs0.2.2.2.2.2.1
  have hsd0_iff : sd0 = 0 ↔ ((elemWallEdgePairs s.Q).getD e0 (0, 0)).1 = s.u := by
    rw [hs0Sd]; by_cases h : ((elemWallEdgePairs s.Q).getD e0 (0, 0)).1 = s.u <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro eIdx heIdx hne1
    have he_lt : eIdx < 3 * s.Q * s.Q := lt_of_lt_of_le heIdx (elemWallEdgePairs_length_le_3QQ s.Q)
    have hnot0 : ¬ (sd0 = 0 ∧ eIdx = e0) := fun ⟨h1, h2⟩ => hne1 (h2 ▸ hsd0_iff.mp h1)
    dsimp only [a1O1, a1L1]
    rw [we_cond_set_getD (by simp [ha1O, he_lt]), ite_eq_right hnot0,
        we_cond_set_getD (by simp [ha1L, he_lt]), ite_eq_right hnot0]
    exact ⟨rfl, rfl⟩
  · intro eIdx heIdx hne2
    have he_lt : eIdx < 3 * s.Q * s.Q := lt_of_lt_of_le heIdx (elemWallEdgePairs_length_le_3QQ s.Q)
    have hnot0 : ¬ (sd0 ≠ 0 ∧ eIdx = e0) := fun ⟨h1, h2⟩ =>
      hne2 (h2 ▸ hs0.2.2.1.resolve_left (fun h => h1 (hsd0_iff.mpr h)))
    dsimp only [a2O1, a2L1]
    rw [show (if sd0 = 0 then s.arms.a2Off else s.arms.a2Off.set e0 s.poolPos) =
        if sd0 ≠ 0 then s.arms.a2Off.set e0 s.poolPos else s.arms.a2Off by split_ifs <;> simp_all,
        show (if sd0 = 0 then s.arms.a2Len else s.arms.a2Len.set e0 1) =
        if sd0 ≠ 0 then s.arms.a2Len.set e0 1 else s.arms.a2Len by split_ifs <;> simp_all,
        we_cond_set_getD (by simp [ha2O, he_lt]), ite_eq_right hnot0,
        we_cond_set_getD (by simp [ha2L, he_lt]), ite_eq_right hnot0]
    exact ⟨rfl, rfl⟩
  · refine ⟨List.mem_toFinset.mpr hs0.2.2.2.2.2.2.2.2, fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ hne => by wr_omega⟩
    have hr0 : r = 0 := by wr_omega
    subst hr0
    dsimp only
    have he0_lt : e0 < 3 * s.Q * s.Q := hs0.2.1
    have hget0 : (if ((elemWallEdgePairs s.Q).getD e0 (0, 0)).1 = s.u then a1O1.getD e0 0 else a2O1.getD e0 0) = s.poolPos ∧
        (if ((elemWallEdgePairs s.Q).getD e0 (0, 0)).1 = s.u then a1L1.getD e0 0 else a2L1.getD e0 0) = 1 := by
      split_ifs with h1
      · have hsd : sd0 = 0 := hsd0_iff.mpr h1
        dsimp only [a1O1, a1L1]
        rw [ite_eq_left hsd, ite_eq_left hsd, we_getD_lt (by simp [ha1O, he0_lt]), List.getElem_set_self,
            we_getD_lt (by simp [ha1L, he0_lt]), List.getElem_set_self]
        exact ⟨rfl, rfl⟩
      · have hsd : sd0 ≠ 0 := fun h => h1 (hsd0_iff.mp h)
        dsimp only [a2O1, a2L1]
        rw [ite_eq_right hsd, ite_eq_right hsd, we_getD_lt (by simp [ha2O, he0_lt]), List.getElem_set_self,
            we_getD_lt (by simp [ha2L, he0_lt]), List.getElem_set_self]
        exact ⟨rfl, rfl⟩
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [show (weIncList s.Q numE s.u)[0]'hr = e0 from rfl, hget0.1, hget0.2, harm0_eq]
    simp only [↓reduceIte, List.take_succ_cons, List.take_zero, Nat.sub_self]
    refine ⟨le_rfl, by wr_omega, trivial_path_ok hs0.2.2.2.2.2.2.2.1, rfl, hs0.2.2.2.2.2.2.1,
      fun v hv => by simp at hv; rw [hv]; exact List.mem_toFinset.mpr hs0.2.2.2.2.2.2.2.2⟩

private abbrev weProcOneNames : List String :=
  ["u", "jPtr", "bPtr", "tPtr", "incCntP", "incEP", "incSdP", "incCP", "medP",
   "a1OffP", "a1LenP", "a2OffP", "a2LenP", "poolP", "locIdP", "gLocP", "bfsBase", "curP",
   "cnt", "med", "s", "c0", "e0", "sd0", "poolPos", "tmp"]

/-- Tail (`storeP` + `mem[curP]` + `ret 0`) of the degree-1 branch in `weProcessOneBranch`. -/
private lemma weProcOne_deg1_store {w : ℕ} {p : Program} {storeP Kinc : ℕ}
    (hst : Meets w p storeP ((weStoreArmSpec w).withCost fun s _ => 135 * s.vLen + 110))
    {s : WeProcessBranchInput}
    {jPtr bPtr tPtr incCntP incEP incSdP incCP medP a1OffP a1LenP a2OffP a2LenP poolP
     locIdP gLocP bfsBase curP e0 : ℕ} {budget : ℤ}
    (hQ : 2 ≤ s.Q) (hu : s.u < 2 * s.Q * s.Q)
    (hinv : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of)
    (hcnt1 : (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 1)
    (he0_eq : e0 = (weIncList s.Q (elemWallEdgePairs s.Q).length s.u)[0]'(by rw [hcnt1]; decide))
    (ha1O : s.arms.a1Off.length = 3 * s.Q * s.Q) (ha1L : s.arms.a1Len.length = 3 * s.Q * s.Q)
    (ha2O : s.arms.a2Off.length = 3 * s.Q * s.Q) (ha2L : s.arms.a2Len.length = 3 * s.Q * s.Q)
    (hpoolB : s.poolPos + 6 * (s.W_row.branches.getD s.u []).length ≤ s.arms.pool.length)
    (hbfsFit : bfsBase + 8 * s.J.n < 2 ^ w)
    (hpoolF : s.arms.pool.length < 2 ^ w) (h8Q : 8 * s.Q * s.Q < 2 ^ w)
    (hBpos : 0 < (s.W_row.branches.getD s.u []).length) (hNpos : 0 < s.J.n)
    (hbud : (300 : ℤ) ≤ budget) :
    let B := s.W_row.branches.getD s.u []
    let T := s.W_row.branchTrees.getD s.u []
    let c0 := s.st.incC.getD (3 * s.u) 0
    let sd0 := s.st.incSide.getD (3 * s.u) 0
    SE w p weProcOneNames
      [s.u, jPtr, bPtr, tPtr, incCntP, incEP, incSdP, incCP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP,
       1, 0, 3 * s.u, c0, e0, sd0, s.poolPos, 0]
      budget
      [Assn.list jPtr s.J.encode, Assn.list bPtr (encList B), Assn.list tPtr (encList T),
       Assn.list incCntP s.st.incCnt, Assn.list incEP s.st.incE, Assn.list incSdP s.st.incSide,
       Assn.list incCP s.st.incC, Assn.list medP (s.meds.set s.u c0),
       Assn.list a1OffP s.arms.a1Off, Assn.list a1LenP s.arms.a1Len,
       Assn.list a2OffP s.arms.a2Off, Assn.list a2LenP s.arms.a2Len,
       Assn.list poolP s.arms.pool, Assn.list locIdP (List.replicate s.J.n 0),
       Assn.block gLocP (2 + 2 * s.J.n), Assn.list bfsBase [c0],
       Assn.block (bfsBase + 1) (8 * s.J.n - 1), curP ↦ s.poolPos, curP + 1 ↦ s.incH,
       Assn.tank s.incH s.incRem]
      ((Stmt.call 24 storeP
          [Expr.reg 22, Expr.reg 23, Expr.reg 16, Expr.bin BinOp.add (Expr.reg 16) (Expr.const 1),
           Expr.const 1, Expr.const 0, Expr.reg 13, Expr.reg 24,
           Expr.reg 9, Expr.reg 10, Expr.reg 11, Expr.reg 12] ;;
        Stmt.store (Expr.reg 17) (Expr.reg 24)) ;;
       Stmt.ret (Expr.const 0))
      (fun o _ =>
        ((weProcessOneBranchSpec w).withCost fun s _ =>
          (2 * Kinc + 1500) * ((s.W_row.branches.getD s.u []).length + 1) + 1350).post s
          [s.u, jPtr, bPtr, tPtr, incCntP, incEP, incSdP, incCP, medP,
           a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP] o.value) := by
  intro B T c0 sd0
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have he0_3Q : e0 < 3 * s.Q * s.Q := by
    rw [he0_eq]; exact (we_slot_info hinv hu (r := 0) (by rw [hcnt1]; decide)).2.1
  dsimp only [weProcOneNames]
  have hst_e : Assn.list bfsBase [c0] = Assn.list bfsBase [c0] * Assn.list (bfsBase + 1) [] := by
    simp [Assn.list_nil]
  sep_apply hst_e
  sep_step; sep_step from (⟨e0, sd0, [c0], [], 1, 0, s.poolPos, s.arms⟩ : WeStoreArmInput)
    with hp1L hp1Take harm0_eq
  generalize ha1O1_eq : (if sd0 = 0 then s.arms.a1Off.set e0 s.poolPos else s.arms.a1Off) = a1O1
  generalize ha1L1_eq : (if sd0 = 0 then s.arms.a1Len.set e0 1 else s.arms.a1Len) = a1L1
  generalize ha2O1_eq : (if sd0 = 0 then s.arms.a2Off else s.arms.a2Off.set e0 s.poolPos) = a2O1
  generalize ha2L1_eq : (if sd0 = 0 then s.arms.a2Len else s.arms.a2Len.set e0 1) = a2L1
  sep_apply hst_e.symm
  sep_step -- mem[curP] := poolPos'
  sep_apply Assn.list_le_block (a := bfsBase) (l := [c0]) (n := 1) rfl
  sep_apply we_merge2 (a := bfsBase) (b := bfsBase + 1) (k1 := 1) (k2 := 8 * s.J.n - 1)
    (k3 := 8 * s.J.n) rfl (by wr_omega)
  have h0blk : (curP + 1 ↦ s.incH) = (curP + 1 ↦ s.incH + 0) * Assn.block s.incH 0 := by
    rw [Assn.block_zero, mul_one]; rfl
  have h0tk : Assn.tank s.incH s.incRem = Assn.tank (s.incH + 0) (s.incRem - 0) := rfl
  sep_apply h0blk
  sep_apply h0tk
  sep_run
  · rw [← ha1O1_eq]; split_ifs <;> simp [ha1O]
  · rw [← ha1L1_eq]; split_ifs <;> simp [ha1L]
  · rw [← ha2O1_eq]; split_ifs <;> simp [ha2O]
  · rw [← ha2L1_eq]; split_ifs <;> simp [ha2L]
  · subst ha1O1_eq ha1L1_eq he0_eq
    exact (we_deg1_post hu hinv hcnt1 ha1O ha1L ha2O ha2L harm0_eq).1
  · subst ha2O1_eq ha2L1_eq he0_eq
    exact (we_deg1_post hu hinv hcnt1 ha1O ha1L ha2O ha2L harm0_eq).2.1
  · subst ha1O1_eq ha1L1_eq ha2O1_eq ha2L1_eq he0_eq hpoolPos
    exact (we_deg1_post hu hinv hcnt1 ha1O ha1L ha2O ha2L harm0_eq).2.2

/-- Degree-1 branch helper for `weProcessOneBranch_meets`. -/
private lemma weProcOne_deg1 {w : ℕ} {p : Program} {storeP Kinc : ℕ}
    (hst : Meets w p storeP ((weStoreArmSpec w).withCost fun s _ => 135 * s.vLen + 110))
    {s : WeProcessBranchInput}
    {jPtr bPtr tPtr incCntP incEP incSdP incCP medP a1OffP a1LenP a2OffP a2LenP poolP
     locIdP gLocP bfsBase curP : ℕ} {budget : ℤ}
    (hQ : 2 ≤ s.Q) (hu : s.u < 2 * s.Q * s.Q)
    (hinv : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of)
    (hcnt1 : (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 1)
    (hmedL : s.meds.length = 2 * s.Q * s.Q)
    (ha1O : s.arms.a1Off.length = 3 * s.Q * s.Q) (ha1L : s.arms.a1Len.length = 3 * s.Q * s.Q)
    (ha2O : s.arms.a2Off.length = 3 * s.Q * s.Q) (ha2L : s.arms.a2Len.length = 3 * s.Q * s.Q)
    (hpoolB : s.poolPos + 6 * (s.W_row.branches.getD s.u []).length ≤ s.arms.pool.length)
    (hbfsFit : bfsBase + 8 * s.J.n < 2 ^ w)
    (hpoolF : s.arms.pool.length < 2 ^ w) (h8Q : 8 * s.Q * s.Q < 2 ^ w)
    (hBpos : 0 < (s.W_row.branches.getD s.u []).length) (hNpos : 0 < s.J.n)
    (hbud : (400 : ℤ) ≤ budget) :
    let B := s.W_row.branches.getD s.u []
    let T := s.W_row.branchTrees.getD s.u []
    SE w p weProcOneNames
      [s.u, jPtr, bPtr, tPtr, incCntP, incEP, incSdP, incCP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP,
       1, 0, 0, 0, 0, 0, 0, 0]
      budget
      [Assn.list jPtr s.J.encode, Assn.list bPtr (encList B), Assn.list tPtr (encList T),
       Assn.list incCntP s.st.incCnt, Assn.list incEP s.st.incE, Assn.list incSdP s.st.incSide,
       Assn.list incCP s.st.incC, Assn.list medP s.meds,
       Assn.list a1OffP s.arms.a1Off, Assn.list a1LenP s.arms.a1Len,
       Assn.list a2OffP s.arms.a2Off, Assn.list a2LenP s.arms.a2Len,
       Assn.list poolP s.arms.pool, Assn.list locIdP (List.replicate s.J.n 0),
       Assn.block gLocP (2 + 2 * s.J.n), Assn.block bfsBase (8 * s.J.n),
       curP ↦ s.poolPos, curP + 1 ↦ s.incH, Assn.tank s.incH s.incRem]
      ((Stmt.assign 20 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 0) (Expr.reg 0)) (Expr.reg 0)) ;;
        Stmt.assign 21 (Expr.bin BinOp.add (Expr.reg 7) (Expr.reg 20)).load ;;
        Stmt.assign 22 (Expr.bin BinOp.add (Expr.reg 5) (Expr.reg 20)).load ;;
        Stmt.assign 23 (Expr.bin BinOp.add (Expr.reg 6) (Expr.reg 20)).load ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 8) (Expr.reg 0)) (Expr.reg 21) ;;
        Stmt.store (Expr.reg 16) (Expr.reg 21) ;;
        Stmt.assign 24 (Expr.reg 17).load ;;
        Stmt.call 24 storeP
          [Expr.reg 22, Expr.reg 23, Expr.reg 16, Expr.bin BinOp.add (Expr.reg 16) (Expr.const 1),
           Expr.const 1, Expr.const 0, Expr.reg 13, Expr.reg 24,
           Expr.reg 9, Expr.reg 10, Expr.reg 11, Expr.reg 12] ;;
        Stmt.store (Expr.reg 17) (Expr.reg 24)) ;;
       Stmt.ret (Expr.const 0))
      (fun o _ =>
        ((weProcessOneBranchSpec w).withCost fun s _ =>
          (2 * Kinc + 1500) * ((s.W_row.branches.getD s.u []).length + 1) + 1350).post s
          [s.u, jPtr, bPtr, tPtr, incCntP, incEP, incSdP, incCP, medP,
           a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP] o.value) := by
  intro B T
  wr_set numE := (elemWallEdgePairs s.Q).length
  wr_set e0 := (weIncList s.Q numE s.u)[0]'(by dsimp [numE]; rw [hcnt1]; decide)
  have hs0E : s.st.incE.getD (3 * s.u) 0 = e0 :=
    (we_slot_info hinv hu (r := 0) (by rw [hcnt1]; decide)).2.2.2.2.1
  have h3u_lt : 3 * s.u < 3 * (2 * s.Q * s.Q) := by clear * - hu; wr_omega
  have h3u_incC : 3 * s.u < s.st.incC.length := by rw [hinv.2.2.2.2.1]; exact h3u_lt
  have h3u_incE : 3 * s.u < s.st.incE.length := by rw [hinv.2.2.1]; exact h3u_lt
  have h3u_incSd : 3 * s.u < s.st.incSide.length := by rw [hinv.2.2.2.1]; exact h3u_lt
  dsimp only [weProcOneNames]
  sep_step; sep_step with hs_1; rw [show s.u + s.u + s.u = 3 * s.u by wr_omega] at hs_1; subst hs_1
  sep_step; sep_step with hc0_s; rw [← we_getD_lt (d := 0) h3u_incC] at hc0_s; subst hc0_s
  sep_step; sep_step with he0_s; rw [← we_getD_lt (d := 0) h3u_incE, hs0E] at he0_s; subst he0_s
  sep_step; sep_step with hsd0_s; rw [← we_getD_lt (d := 0) h3u_incSd] at hsd0_s; subst hsd0_s
  sep_step; sep_step -- mem[medP + u] := c0
  sep_apply we_block_split_le (p := bfsBase) (a := 1) (b := 8 * s.J.n) (by wr_omega)
  sep_apply we_list_of_block bfsBase 1
  have hbuf1 : buf.length = 1 := by assumption
  rcases List.length_eq_one_iff.mp hbuf1 with ⟨z0, rfl⟩
  sep_apply Assn.list_singleton bfsBase z0
  sep_step; sep_step -- mem[bfsBase] := c0
  sep_apply (Assn.list_singleton bfsBase (s.st.incC.getD (3 * s.u) 0)).symm
  sep_step; sep_step -- poolPos := mem[curP]
  refine weProcOne_deg1_store hst hQ hu hinv hcnt1 rfl ha1O ha1L ha2O ha2L hpoolB hbfsFit hpoolF h8Q
    hBpos hNpos ?_
  clear * - hbud; wr_omega

theorem weProcessOneBranch_meets {w : ℕ} {p : Program} {f storeP deg23P Kinc : ℕ}
    (hp : p.procs[f]? = some (weProcessOneBranch storeP deg23P))
    (hst : Meets w p storeP ((weStoreArmSpec w).withCost fun s _ => 135 * s.vLen + 110))
    (h23 : Meets w p deg23P ((weProcessBranchDeg23Spec w).withCost fun s _ =>
      (2 * Kinc + 1500) * ((s.W_row.branches.getD s.u []).length + 1) + 1200)) :
    Meets w p f ((weProcessOneBranchSpec w).withCost fun s _ =>
      (2 * Kinc + 1500) * ((s.W_row.branches.getD s.u []).length + 1) + 1350) := by
  sep_enter s with hJ hQ hRg hW hu hinv hmedL ha1O ha1L ha2O ha2L hpoolB hneed
    hjFit hgFit hbfsFit hincFit hpoolF h8Q hnFit
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  wr_set B := s.W_row.branches.getD s.u []
  wr_set T := s.W_row.branchTrees.getD s.u []
  wr_set numE := (elemWallEdgePairs s.Q).length
  have huR : s.u < s.R.graph.n := by
    have hRn : s.R.graph.n = (2 * s.Q) * (2 * s.Q) := by rw [hRg]; rfl
    rw [hRn]; wr_nlinarith only [hu, hQ]
  have hBT := rowWitness_branch_tree_lt hJ hW huR
  have hBpos : 0 < B.length := hBT.1
  have hNpos : 0 < s.J.n := by
    have hbu := hW.2.2.2.1 s.u huR
    have hv := hbu.2.1 (B[0]'hBpos) (List.mem_toFinset.mpr (List.getElem_mem hBpos)); wr_omega
  have hu_cnt : s.u < s.st.incCnt.length := by rw [hinv.2.1]; exact hu
  have hcnt_eq := hinv.2.2.2.2.2.2.1 s.u hu
  have hcnt_le3 := weIncList_length_le_three hQ (le_refl numE) s.u
  sep_step with hcnt_s; rw [← we_getD_lt (d := 0) hu_cnt, hcnt_eq] at hcnt_s; subst hcnt_s
  sep_step -- if cnt == 0
  · have hBenc : Assn.list bPtr (encList B) = (bPtr ↦ B.length) * Assn.list (bPtr + 1) B := by
      simp [encList, Assn.list_cons]
    sep_apply hBenc
    sep_step; sep_step -- seq_assoc; med := mem[bPtr + 1]
    sep_apply hBenc.symm
    sep_step -- mem[medP + u] := med
    have h0blk : (curP + 1 ↦ s.incH) = (curP + 1 ↦ s.incH + 0) * Assn.block s.incH 0 := by
      rw [Assn.block_zero, mul_one]; rfl
    have h0tk : Assn.tank s.incH s.incRem = Assn.tank (s.incH + 0) (s.incRem - 0) := rfl
    sep_apply h0blk
    sep_apply h0tk
    sep_run
    exact ⟨List.mem_toFinset.mpr (List.getElem_mem hBpos),
      fun r hr => by dsimp [numE] at hcond; wr_omega,
      fun r₁ hr₁ => by dsimp [numE] at hcond; wr_omega⟩
  · sep_step -- if cnt == 1
    · have hcnt1 : (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 1 := hcond_1
      rw [hcnt1]
      exact weProcOne_deg1 hst hQ hu hinv hcnt1 hmedL ha1O ha1L ha2O ha2L hpoolB hbfsFit hpoolF h8Q
        hBpos hNpos (by clear * -; dsimp only [B]; wr_omega)
    · have hcnt23 : (weIncList s.Q numE s.u).length = 2 ∨ (weIncList s.Q numE s.u).length = 3 := by wr_omega
      sep_step from s with hpGe hpLe ha1O' ha1L' ha2O' ha2L' hpL' hpTake' hna1 hna2 hslot
      sep_run
      dsimp only [B]; wr_omega

end MinorDecomp
