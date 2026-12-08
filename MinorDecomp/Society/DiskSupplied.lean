module

public import MinorDecomp.Society.DiskSuppliedFilter
public import MinorDecomp.Society.DiskSuppliedPrep
public import MinorDecomp.Society.DiskSuppliedPlanarWrap
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (`Disk`, supplied `B`) — Top-level supplied-bag procedure

Implements `diskSuppliedMain` and proves `diskSuppliedMain_meets`, meeting
`diskSuppliedSpec w diskSuppliedBudget` for **Lemma 8.3 (A vortex-free disk test)**
(`lem:r5s-rural`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time*.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

namespace MinorDecomp

/-- Top-level word-RAM procedure for supplied-`B` `Disk` (Lemma 8.3), meeting
`diskSuppliedSpec w diskSuppliedBudget`. -/
wram_def diskSuppliedMain (prepAllP planFiltP planarWrapP : ℕ) (a, len, mbPtr, hp) {
  n := mem[a]
  m := mem[a + 1]
  omLen := mem[a + 2 + m + m]
  omPtr := a + 2 + m + m + 1
  mH := prepAllP(a, mbPtr, n, m, omPtr, omLen, hp)
  numC := mem[hp]
  buf := hp + 3
  h2 := buf + n + 1 + 4 * m
  nB := mem[h2]
  mB := mem[h2 + 1]
  hTest := buf + 13 * n + 12 * m + 9
  capE := mB + 3 * numC + omLen + omLen
  hInc2 := hTest + 7 + 2 * nB + 9 * capE
  hPl := hInc2 + nB + 2 + 4 * capE
  p0Buf := hPl + 64 * (nB + 1 + mH + 2)
  ok := planFiltP(hInc2, hInc2 + nB + 2, hInc2 + nB + 2 + mH + mH, nB, mH, hPl, p0Buf)
  if ok == 0 {
    outPtr := p0Buf + 2 * nB + 11 * mH + 5
    mem[hp] := 0
    mem[hp + 1] := outPtr
    mem[hp + 2] := 0
    return outPtr
  } else {
    m0 := ok - 1
    scr := p0Buf + 2 * nB + 11 * mH + 5
    outPtr := scr + 15 + 19 * nB + 76 * m0 + 61 * numC + 37 * mB
    outEnd := planarWrapP(n, m, omPtr, omLen, buf, h2, nB, mB, numC, p0Buf, mH, m0, scr, outPtr)
    mem[hp] := 1
    mem[hp + 1] := outPtr
    mem[hp + 2] := outEnd - outPtr
    return outEnd
  }
}

private abbrev diskSuppliedMainNames : List String :=
  ["a", "len", "mbPtr", "hp", "n", "m", "omLen", "omPtr", "mH", "numC", "buf", "h2",
   "nB", "mB", "hTest", "capE", "hInc2", "hPl", "p0Buf", "ok", "outPtr", "m0", "scr", "outEnd"]

private lemma diskSupplied_free0 {hp total prepSz r : ℕ} (hle : 3 + prepSz ≤ total) :
    Assn.free hp (total + r) =
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) *
      Assn.free (hp + 3) prepSz * Assn.free (hp + 3 + prepSz) ((total - 3 - prepSz) + r) := by
  have h1 : total + r = 3 + (prepSz + ((total - 3 - prepSz) + r)) := by wr_omega
  rw [h1, free_split, free_split]
  have h3 : Assn.free hp 3 = (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) := by
    change Assn.list hp [0, 0, 0] = _
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl
  rw [h3]; ac_rfl

private lemma diskSupplied_merge_f2 {buf hTest hPl pSp tpFull tpCur rem2 r : ℕ}
    (hhT : hTest = buf + pSp) (hhPl : hPl = hTest + tpCur) (hle : tpCur ≤ tpFull) :
    Assn.free hPl (tpFull - tpCur) * Assn.free (buf + (pSp + tpFull)) (rem2 + r) =
    Assn.free hPl (((tpFull - tpCur) + rem2) + r) := by
  have haddr : hPl + (tpFull - tpCur) = buf + (pSp + tpFull) := by wr_omega
  rw [← haddr, ← free_split, Nat.add_assoc]

private lemma diskSupplied_free3 {hPl p0Buf scrV plSp p0Sp rem2' r : ℕ}
    (hp0 : p0Buf = hPl + plSp) (hscr : scrV = p0Buf + p0Sp) (hle : plSp + p0Sp ≤ rem2') :
    Assn.free hPl (rem2' + r) =
      Assn.free hPl plSp * Assn.free p0Buf p0Sp * Assn.free scrV ((rem2' - plSp - p0Sp) + r) := by
  have h1 : rem2' + r = plSp + (p0Sp + ((rem2' - plSp - p0Sp) + r)) := by wr_omega
  rw [h1, free_split, free_split, ← hp0, ← hscr, mul_assoc]

private lemma diskSupplied_free4 {scrV outPtrV scrSp outCap rem3 r : ℕ}
    (hout : outPtrV = scrV + scrSp) (hle : scrSp + outCap ≤ rem3) :
    Assn.free scrV (rem3 + r) =
      Assn.free scrV scrSp * Assn.free outPtrV outCap *
      Assn.free (outPtrV + outCap) ((rem3 - scrSp - outCap) + r) := by
  have h1 : rem3 + r = scrSp + (outCap + ((rem3 - scrSp - outCap) + r)) := by wr_omega
  rw [h1, free_split, free_split, ← hout, mul_assoc]

private lemma diskSupplied_test_blk {hTest hInc2 hPl p0Buf off nB capE plSp : ℕ} {H_test : Graph}
    (h1 : hInc2 = hTest + off) (h2 : hPl = hInc2 + (nB + 2 + 4 * capE))
    (h3 : p0Buf = hPl + plSp) (hm : H_test.m ≤ capE) (hval : H_test.IsValid) (hn : H_test.n = nB + 1) :
    Assn.block hTest off *
    Wram.incAssn hInc2 (hInc2 + nB + 2) (hInc2 + nB + 2 + (H_test.m + H_test.m)) H_test *
    Assn.block (hInc2 + nB + 2 + 4 * H_test.m) (4 * capE - 4 * H_test.m) *
    Assn.block hPl plSp ≤
    Assn.block hTest (p0Buf - hTest) := by
  have hinc_blk : Wram.incAssn hInc2 (hInc2 + nB + 2) (hInc2 + nB + 2 + (H_test.m + H_test.m)) H_test ≤
      Assn.block hInc2 (nB + 2 + 4 * H_test.m) := by
    have h := incAssn_le_block (h := hInc2) hval
    rw [hn] at h
    simpa only [show nB + 1 + 1 = nB + 2 by wr_omega, Nat.add_assoc,
      show H_test.m + H_test.m + (H_test.m + H_test.m) = 4 * H_test.m by wr_omega] using h
  calc _ ≤ Assn.block hTest off *
           Assn.block hInc2 (nB + 2 + 4 * H_test.m) *
           Assn.block (hInc2 + nB + 2 + 4 * H_test.m) (4 * capE - 4 * H_test.m) *
           Assn.block hPl plSp := by gcongr
    _ = Assn.block hTest (p0Buf - hTest) := disk_merge_test_blocks h1 h2 h3 hm

private theorem diskSuppliedMain_fail {w : ℕ} {p : Program}
    {S : Society} {B : Finset ℕ} {M_B : List ℕ} {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    {C_B H_test : Graph} {origV origE embR : List ℕ}
    {r a mbPtr hp omPtr buf h2 hTest capE hInc2 hPl p0Buf scrV rem3 : ℕ}
    {c0 : ℤ}
    (hw1 : 1 < 2 ^ w) (hcross : S.HasProperCross)
    (hmB_le : C_B.m ≤ S.graph.m) (hnB_le : origV.length ≤ S.graph.n) (hoe_le : origE.length ≤ S.graph.m)
    (hemb_len : embR.length = S.graph.n) (hL_len : L.length = S.graph.n) (hnumC_le : numC ≤ S.graph.n)
    (hstartN : start N numC ≤ S.graph.m + S.graph.m)
    (homPtrV : omPtr = a + 2 + S.graph.m + S.graph.m + 1)
    (hbufV : buf = hp + 3)
    (hhTestV : hTest = buf + diskPiecesSpace S.graph.n S.graph.m)
    (hhTest_le : hTest ≤ p0Buf)
    (hscrV : scrV = p0Buf + p0BufSpace C_B.n H_test.m)
    (hscrV_w : p0Buf + 2 * C_B.n + 11 * H_test.m + 5 < 2 ^ w)
    (hscrV_le : scrV ≤ hp + diskSuppliedBudget * (S.size + 1))
    (hhp3_le : hp + 3 ≤ scrV)
    (hhpFit : hp + diskSuppliedBudget * (S.size + 1) + r < 2 ^ w)
    (hbudget_big : 250000 * (S.graph.n + S.graph.m + 1) ≤ diskSuppliedBudget * (S.size + 1))
    (hc0 : (100 : ℤ) ≤ c0) :
    SE w p diskSuppliedMainNames
      [a, S.encode.length, mbPtr, hp, S.graph.n, S.graph.m, S.sites.length, omPtr, H_test.m,
       numC, buf, h2, C_B.n, C_B.m, hTest, capE, hInc2, hPl, p0Buf, 0, 0, 0, 0, 0]
      c0
      [(a + 2 + S.graph.m + S.graph.m ↦ S.sites.length),
       (hp + 1 ↦ 0),
       (hp + 2 ↦ 0),
       Assn.free scrV (rem3 + r),
       (hp ↦ numC),
       Assn.list a S.graph.encode,
       Assn.list mbPtr M_B,
       Assn.list omPtr S.sites,
       diskPiecesAllAssn buf S.graph C_B numC L N origV origE embR,
       Assn.block hTest (p0Buf - hTest),
       Assn.block p0Buf (p0BufSpace C_B.n H_test.m)]
      (Stmt.seq
        (Stmt.assign 20 (.bin .add (.bin .add (.bin .add (.reg 18) (.bin .mul (.const 2) (.reg 12))) (.bin .mul (.const 11) (.reg 8))) (.const 5)))
        (Stmt.seq
          (Stmt.store (.reg 3) (.const 0))
          (Stmt.seq
            (Stmt.store (.bin .add (.reg 3) (.const 1)) (.reg 20))
            (Stmt.seq
              (Stmt.store (.bin .add (.reg 3) (.const 2)) (.const 0))
              (Stmt.ret (.reg 20))))))
      (fun o _ => (diskSuppliedSpec w diskSuppliedBudget).post (S, B, M_B, r) [a, S.encode.length, mbPtr, hp] o.value) := by
  have _ := hw1
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (diskSuppliedSpec w diskSuppliedBudget).post (S, B, M_B, r) [a, S.encode.length, mbPtr, hp] o.value) = postFn
  sep_apply (diskPiecesAllAssn_le_block hmB_le hnB_le hoe_le hemb_len hL_len hnumC_le hstartN)
  sep_apply (disk_merge_3_blocks hbufV hhTestV hhTest_le hscrV)
  sep_apply (congrArg (fun x => Assn.list x S.sites) homPtrV)
  sep_apply (diskSociety_encode_split a S).symm
  sep_step; have houtP_eq : outPtr = scrV := by unfold p0BufSpace at hscrV; wr_linarith only [houtPtr, hscrV]
  rw [houtP_eq]; clear houtP_eq houtPtr hscrV_w
  have hw6 : 6 < 2 ^ w := by wr_linarith only [hhpFit, hbudget_big]
  sep_step; sep_step; sep_step
  have hdrop : Assn.free scrV (rem3 + r) ≤ Assn.free scrV r * Assn.gc := by
    rw [Nat.add_comm, free_split]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
  sep_apply hdrop; clear hdrop
  subst hPost
  sep_step -- return outPtr
  sep_exists a, mbPtr, hp, scrV, (none : Option Rendition)
  simp only [diskFlag, diskWords, List.length_nil, Nat.add_zero, Nat.sub_self, Assn.list_nil,
    Assn.block_zero, mul_one]
  sep_entail

private theorem diskSuppliedMain_ok_ret {w : ℕ} {p : Program}
    {S : Society} {B : Finset ℕ} {M_B : List ℕ} {numC : ℕ}
    {C_B H_test : Graph} {P_0 : PosRot} {R : Rendition}
    {r a mbPtr hp omPtr buf h2 hTest capE hInc2 hPl p0Buf scrV outPtrV outEnd rem4 ok : ℕ}
    {c0 : ℤ}
    (hw1 : 1 < 2 ^ w)
    (hR_len_le : R.encode.length ≤ diskOutCap S.graph.n S.graph.m)
    (hR_val : DiskSuppliedResult S B (some R))
    (houtEnd : outEnd = outPtrV + R.encode.length)
    (hbufV : buf = hp + 3)
    (hhTestV : hTest = buf + diskPiecesSpace S.graph.n S.graph.m)
    (hhTest_le : hTest ≤ p0Buf)
    (hscrV : scrV = p0Buf + p0BufSpace C_B.n H_test.m)
    (houtPtrV : outPtrV = scrV + diskPlanScrSpace P_0.n P_0.m numC C_B.m)
    (homPtrV : omPtr = a + 2 + S.graph.m + S.graph.m + 1)
    (houtEnd_le : outEnd ≤ hp + diskSuppliedBudget * (S.size + 1))
    (hhp3_le : hp + 3 ≤ outPtrV)
    (hhpFit : hp + diskSuppliedBudget * (S.size + 1) + r < 2 ^ w)
    (hbudget_big : 250000 * (S.graph.n + S.graph.m + 1) ≤ diskSuppliedBudget * (S.size + 1))
    (hc0 : (100 : ℤ) ≤ c0) :
    SE w p diskSuppliedMainNames
      [a, S.encode.length, mbPtr, hp, S.graph.n, S.graph.m, S.sites.length, omPtr, H_test.m,
       numC, buf, h2, C_B.n, C_B.m, hTest, capE, hInc2, hPl, p0Buf, ok, outPtrV, P_0.m, scrV, outEnd]
      c0
      [(a + 2 + S.graph.m + S.graph.m ↦ S.sites.length),
       (hp + 1 ↦ 0),
       (hp + 2 ↦ 0),
       Assn.free (outPtrV + diskOutCap S.graph.n S.graph.m) (rem4 + r),
       (hp ↦ numC),
       Assn.list a S.graph.encode,
       Assn.list mbPtr M_B,
       Assn.block hTest (p0Buf - hTest),
       Assn.list omPtr S.sites,
       Assn.block buf (diskPiecesSpace S.graph.n S.graph.m),
       Assn.block p0Buf (p0BufSpace C_B.n H_test.m),
       Assn.block scrV (diskPlanScrSpace P_0.n P_0.m numC C_B.m),
       Assn.list outPtrV R.encode,
       Assn.free (outPtrV + R.encode.length) (diskOutCap S.graph.n S.graph.m - R.encode.length)]
      (Stmt.seq
        (Stmt.store (.reg 3) (.const 1))
        (Stmt.seq
          (Stmt.store (.bin .add (.reg 3) (.const 1)) (.reg 20))
          (Stmt.seq
            (Stmt.store (.bin .add (.reg 3) (.const 2)) (.bin .sub (.reg 23) (.reg 20)))
            (Stmt.ret (.reg 23)))))
      (fun o _ => (diskSuppliedSpec w diskSuppliedBudget).post (S, B, M_B, r) [a, S.encode.length, mbPtr, hp] o.value) := by
  have _ := hw1
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (diskSuppliedSpec w diskSuppliedBudget).post (S, B, M_B, r) [a, S.encode.length, mbPtr, hp] o.value) = postFn
  have hw6 : 6 < 2 ^ w := by wr_linarith only [hhpFit, hbudget_big]
  sep_step; sep_step; sep_step
  sep_apply (disk_merge_4_blocks hbufV hhTestV hhTest_le hscrV houtPtrV)
  sep_apply (disk_tail_free_drop hR_len_le)
  sep_apply (congrArg (fun x => Assn.list x S.sites) homPtrV)
  sep_apply (diskSociety_encode_split a S).symm
  subst hPost
  sep_step -- return outEnd
  sep_exists a, mbPtr, hp, outPtrV, (some R : Option Rendition)
  · simp only [diskFlag, diskWords, houtEnd, Nat.add_sub_cancel_left, Nat.sub_self,
      Assn.block_zero, mul_one]
    sep_entail
  · simp only [diskWords, houtEnd]; exact le_rfl

private theorem diskSuppliedMain_ok {w : ℕ} {p : Program} {planarWrapP : ℕ}
    {S : Society} {B : Finset ℕ} {M_B : List ℕ} {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    {C_B H_test : Graph} {origV origE embR : List ℕ}
    {P_0 : PosRot} {R_rot : RotationSystem} {kept : List ℕ} {eIdx : ℕ → Option ℕ}
    {r a mbPtr hp omPtr buf h2 hTest capE hInc2 hPl p0Buf scrV rem2' rem3 ok : ℕ}
    {c0 : ℤ}
    (hw1 : 1 < 2 ^ w)
    (hplanar : Meets w p planarWrapP ((diskSuppliedPlanarWrapSpec w).withCost fun x _ =>
      136500 * (x.1.size + 1)))
    (hS : S.IsValid) (hΩ4 : 4 ≤ S.sites.length) (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    (hM_len : M_B.length = S.graph.n) (hM_set : Wram.markSet M_B = (B : Set ℕ))
    (hComp : Wram.IsCompOff S.graph (B : Set ℕ) numC L N)
    (hstartN : start N numC ≤ S.graph.m + S.graph.m)
    (horigV : origV = Wram.inducedOrigV S.graph M_B)
    (horigE : origE = Wram.inducedOrigE S.graph M_B)
    (hCB : C_B = Wram.inducedGraph S.graph M_B)
    (hembR : embR = embRListStep origV S.graph.n origV.length)
    (hDiskTest : IsDiskTestGraph S B C_B.n (fun i => origV.getD i 0) (fun v => embR.getD v 0) H_test)
    (hCBn : C_B.n = origV.length) (hnB_le : origV.length ≤ S.graph.n)
    (hmB_le : C_B.m ≤ S.graph.m) (hnumC_le : numC ≤ S.graph.n) (hom_le : S.sites.length ≤ S.graph.n)
    (hmH_le_cap : H_test.m ≤ capE) (hcapE_def : capE = C_B.m + 3 * numC + 2 * S.sites.length)
    (hcapE_le : capE ≤ S.graph.m + 5 * S.graph.n)
    (hok_eq : ok = P_0.m + 1) (hRC : R_rot.Contains H_test) (hRSph : R_rot.IsSphereEmbedding)
    (hkept_nd : kept.Nodup)
    (hkept_iff : ∀ e, e ∈ kept ↔
      e < H_test.m ∧ (R_rot.ends.getD e (0, 0)).1 < C_B.n ∧ (R_rot.ends.getD e (0, 0)).2 < C_B.n)
    (heIdx : ∀ e j, eIdx e = some j ↔ ∃ hj : j < kept.length, kept[j]'hj = e)
    (hP0_eq : P_0 = R_rot.toPosRot.filterEdges C_B.n id id kept eIdx)
    (haFit : a + S.encode.length < 2 ^ w)
    (hhpFit : hp + diskSuppliedBudget * (S.size + 1) + r < 2 ^ w)
    (hSenc_len : S.encode.length = 2 + 2 * S.graph.m + 1 + S.sites.length)
    (hbudget_big : 250000 * (S.graph.n + S.graph.m + 1) ≤ diskSuppliedBudget * (S.size + 1))
    (homPtrV : omPtr = a + 2 + S.graph.m + S.graph.m + 1)
    (hbufV : buf = hp + 3)
    (hh2V : h2 = buf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m)))
    (hbuf_hi : buf + (13 * S.graph.n + 12 * S.graph.m + 9) + 4 < 2 ^ w)
    (hhTestV : hTest = buf + diskPiecesSpace S.graph.n S.graph.m)
    (hhPlV : hPl = hTest + diskTestPrepSpace C_B.n C_B.m numC S.sites.length)
    (htp_mono : diskTestPrepSpace C_B.n C_B.m numC S.sites.length ≤
      diskTestPrepSpace C_B.n C_B.m S.graph.n S.sites.length)
    (hp0BufV : p0Buf = hPl + planaritySpace (C_B.n + 1) H_test.m)
    (hscrV : scrV = p0Buf + p0BufSpace C_B.n H_test.m)
    (hrem2_ge : planaritySpace (C_B.n + 1) H_test.m + p0BufSpace C_B.n H_test.m +
      diskPlanScrSpace C_B.n H_test.m numC C_B.m + diskOutCap S.graph.n S.graph.m ≤ rem2')
    (hrem3_def : rem3 = rem2' - planaritySpace (C_B.n + 1) H_test.m - p0BufSpace C_B.n H_test.m)
    (hhpPl : hPl + rem2' + r < 2 ^ w)
    (hscr_tot : scrV + rem3 = hp + diskSuppliedBudget * (S.size + 1))
    (hc0 : (136500 * (S.size + 1) + 200 : ℤ) ≤ c0) :
    SE w p diskSuppliedMainNames
      [a, S.encode.length, mbPtr, hp, S.graph.n, S.graph.m, S.sites.length, omPtr, H_test.m,
       numC, buf, h2, C_B.n, C_B.m, hTest, capE, hInc2, hPl, p0Buf, ok, 0, 0, 0, 0]
      c0
      [(a + 2 + S.graph.m + S.graph.m ↦ S.sites.length),
       (hp + 1 ↦ 0),
       (hp + 2 ↦ 0),
       Assn.free scrV (rem3 + r),
       (hp ↦ numC),
       Assn.list a S.graph.encode,
       Assn.list mbPtr M_B,
       Assn.list omPtr S.sites,
       diskPiecesAllAssn buf S.graph C_B numC L N origV origE embR,
       Assn.block hTest (p0Buf - hTest),
       posRotBufAssn p0Buf C_B.n H_test.m P_0]
      (Stmt.seq
        (Stmt.assign 21 (.bin .sub (.reg 19) (.const 1)))
        (Stmt.seq
          (Stmt.assign 22 (.bin .add (.bin .add (.bin .add (.reg 18) (.bin .mul (.const 2) (.reg 12))) (.bin .mul (.const 11) (.reg 8))) (.const 5)))
          (Stmt.seq
            (Stmt.assign 20 (.bin .add (.bin .add (.bin .add (.bin .add (.bin .add (.reg 22) (.const 15)) (.bin .mul (.const 19) (.reg 12))) (.bin .mul (.const 76) (.reg 21))) (.bin .mul (.const 61) (.reg 9))) (.bin .mul (.const 37) (.reg 13))))
            (Stmt.seq
              (Stmt.call 23 planarWrapP [.reg 4, .reg 5, .reg 7, .reg 6, .reg 10, .reg 11, .reg 12, .reg 13, .reg 9, .reg 18, .reg 8, .reg 21, .reg 22, .reg 20])
              (Stmt.seq
                (Stmt.store (.reg 3) (.const 1))
                (Stmt.seq
                  (Stmt.store (.bin .add (.reg 3) (.const 1)) (.reg 20))
                  (Stmt.seq
                    (Stmt.store (.bin .add (.reg 3) (.const 2)) (.bin .sub (.reg 23) (.reg 20)))
                    (Stmt.ret (.reg 23)))))))))
      (fun o _ => (diskSuppliedSpec w diskSuppliedBudget).post (S, B, M_B, r) [a, S.encode.length, mbPtr, hp] o.value) := by
  have _ := hw1
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (diskSuppliedSpec w diskSuppliedBudget).post (S, B, M_B, r) [a, S.encode.length, mbPtr, hp] o.value) = postFn
  have hsz : S.size = S.graph.n + S.graph.m := rfl
  have hw6 : 6 < 2 ^ w := by wr_linarith only [hhpFit, hbudget_big]
  have hP0_n : P_0.n = C_B.n := by rw [hP0_eq]; rfl
  have hP0_m_le : P_0.m ≤ H_test.m := by
    have h1 : P_0.m = kept.length := by rw [hP0_eq]; rfl
    rw [h1]
    have hsub : kept.toFinset ⊆ Finset.range H_test.m := fun e he =>
      Finset.mem_range.mpr ((hkept_iff e).mp (List.mem_toFinset.mp he)).1
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hkept_nd, Finset.card_range] at hcard
    exact hcard
  sep_step -- m0 := ok - 1
  rw [hok_eq, Nat.add_sub_cancel]; clear hok_eq
  have hp0_hi : p0Buf + (2 * C_B.n + 11 * H_test.m + 5) < 2 ^ w := by
    unfold p0BufSpace at hrem2_ge; wr_linarith only [hhpPl, hp0BufV, hrem2_ge]
  sep_step; have hscr_eq : scr = scrV := by unfold p0BufSpace at hscrV; wr_linarith only [hscr, hscrV]
  rw [hscr_eq]; clear hscr_eq hscr
  have hscr_le : diskPlanScrSpace P_0.n P_0.m numC C_B.m ≤ diskPlanScrSpace C_B.n H_test.m numC C_B.m := by
    rw [diskPlanScrSpace_eq, diskPlanScrSpace_eq, hP0_n]; wr_linarith only [hP0_m_le]
  have hrem3_ge : diskPlanScrSpace P_0.n P_0.m numC C_B.m + diskOutCap S.graph.n S.graph.m ≤ rem3 := by
    rw [hrem3_def]
    have h1 : planaritySpace (C_B.n + 1) H_test.m + p0BufSpace C_B.n H_test.m +
        (diskPlanScrSpace P_0.n P_0.m numC C_B.m + diskOutCap S.graph.n S.graph.m) ≤ rem2' := by
      wr_linarith only [hrem2_ge, hscr_le]
    exact Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' (by wr_linarith only [h1]))
  obtain ⟨outPtrV, houtPtrV⟩ : ∃ x, x = scrV + diskPlanScrSpace P_0.n P_0.m numC C_B.m := ⟨_, rfl⟩
  have hhpS : scrV + rem3 + r < 2 ^ w := by wr_linarith only [hhpFit, hscr_tot]
  have houtP_w : scrV + 15 + 19 * C_B.n + 76 * P_0.m + 61 * numC + 37 * C_B.m < 2 ^ w := by
    have h1 := diskPlanScrSpace_eq P_0.n P_0.m numC C_B.m
    wr_linarith only [hhpS, hrem3_ge, h1, hP0_n]
  sep_step; have houtP_eq : outPtr = outPtrV := by
    have h1 := diskPlanScrSpace_eq P_0.n P_0.m numC C_B.m; wr_linarith only [houtPtr, houtPtrV, h1, hP0_n]
  rw [houtP_eq]; clear houtP_eq houtPtr houtP_w
  wr_set rem4 := rem3 - diskPlanScrSpace P_0.n P_0.m numC C_B.m - diskOutCap S.graph.n S.graph.m
  sep_apply (diskSupplied_free4 (rem3 := rem3) (r := r) houtPtrV hrem3_ge)
  have hpureP : DiskSuppliedPlanarPure S B M_B numC L N origV origE embR C_B H_test P_0 R_rot kept eIdx :=
    ⟨hS, hΩ4, hB, hM_len, hM_set, hComp, horigV, horigE, hCB, hembR,
     hCBn ▸ hDiskTest, le_trans hmH_le_cap hcapE_le, hRC, hRSph, hkept_nd,
     hCBn ▸ hkept_iff, heIdx, hCBn ▸ hP0_eq, hP0_m_le⟩
  have hsp_om : omPtr + S.sites.length < 2 ^ w := by wr_linarith only [haFit, hSenc_len, homPtrV]
  have hsp_scr : scrV + diskPlanScrSpace P_0.n P_0.m numC C_B.m + 4 < 2 ^ w := by
    unfold diskOutCap at hrem3_ge; wr_linarith only [hhpS, hrem3_ge]
  have hsp_out : outPtrV + diskOutCap S.graph.n S.graph.m + 4 < 2 ^ w := by
    have h4r : 4 + (3 + diskPiecesSpace S.graph.n S.graph.m +
        diskTestPrepSpace C_B.n C_B.m S.graph.n S.sites.length + planaritySpace (C_B.n + 1) H_test.m +
        p0BufSpace C_B.n H_test.m + diskPlanScrSpace P_0.n P_0.m numC C_B.m + diskOutCap S.graph.n S.graph.m) ≤
        diskSuppliedBudget * (S.size + 1) := by
      rw [hsz, hP0_n, hCBn]
      exact diskSupplied_space_gap4 hnB_le hmB_le hnumC_le hom_le (by wr_linarith only [hmH_le_cap, hcapE_def]) hP0_m_le
    have htot : outPtrV + diskOutCap S.graph.n S.graph.m =
        hp + (3 + diskPiecesSpace S.graph.n S.graph.m +
          diskTestPrepSpace C_B.n C_B.m numC S.sites.length + planaritySpace (C_B.n + 1) H_test.m +
          p0BufSpace C_B.n H_test.m + diskPlanScrSpace P_0.n P_0.m numC C_B.m +
          diskOutCap S.graph.n S.graph.m) := by
      wr_linarith only [hbufV, hhTestV, hhPlV, hp0BufV, hscrV, houtPtrV]
    wr_linarith only [hhpFit, h4r, htot, htp_mono]
  have hsp_4m : 4 * P_0.m + 4 < 2 ^ w := by wr_linarith only [hP0_m_le, hmH_le_cap, hcapE_le, hbudget_big, hhpFit]
  sep_step from (S, B, M_B, numC, L, N, origV, origE, embR, C_B, H_test, P_0, R_rot, kept, eIdx)
    with _ hR_len_le hR_val
  clear hplanar hpureP hsp_om hsp_scr hsp_out hsp_4m
  have houtEnd_le : outEnd ≤ hp + diskSuppliedBudget * (S.size + 1) := by
    wr_linarith only [hscr_tot, houtEnd, hR_len_le, houtPtrV, hrem3_ge]
  have hhp3_le : hp + 3 ≤ outPtrV := by wr_linarith only [hbufV, hhTestV, hhPlV, hp0BufV, hscrV, houtPtrV]
  subst hPost
  refine diskSuppliedMain_ok_ret (rem4 := rem4) hw1 hR_len_le hR_val houtEnd
    hbufV hhTestV (by wr_linarith only [hhPlV, hp0BufV]) hscrV houtPtrV homPtrV houtEnd_le hhp3_le
    hhpFit hbudget_big ?_
  push_cast; wr_linarith only [hc0]

theorem diskSuppliedMain_meets {w : ℕ} {p : Program}
    {f prepAllP planFiltP planarWrapP : ℕ}
    (hproc : p.procs[f]? = some (diskSuppliedMain prepAllP planFiltP planarWrapP))
    (hprep : Meets w p prepAllP ((diskSuppliedPrepSpec w).withCost fun x _ => 10000 * (x.1.size + 1)))
    (hplan : Meets w p planFiltP ((planarityAndFilterSpec w).withCost fun x _ =>
      8200 * (x.2.2.1 + x.2.2.2.2.2.m + 2)))
    (hplanar : Meets w p planarWrapP ((diskSuppliedPlanarWrapSpec w).withCost fun x _ =>
      136500 * (x.1.size + 1))) :
    Meets w p f (diskSuppliedSpec w diskSuppliedBudget) := by
  sep_enter ⟨S, B, M_B, r⟩ with hS hΩ4 hM_len hM_set hB haFit hmbFit hhpFit
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (diskSuppliedSpec w diskSuppliedBudget).post (S, B, M_B, r) [a, S.encode.length, mbPtr, hp] o.value) = postFn
  have hsz : S.size = S.graph.n + S.graph.m := rfl
  have hom_le : S.sites.length ≤ S.graph.n := by
    have hsub : S.sites.toFinset ⊆ Finset.range S.graph.n := fun v hv =>
      Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hS.2.1, Finset.card_range] at hcard
    exact hcard
  have hSenc_len : S.encode.length = 2 + 2 * S.graph.m + 1 + S.sites.length := by
    simp [Society.encode, graph_encode_length, encList]; wr_omega
  have hbudget_big : 250000 * (S.graph.n + S.graph.m + 1) ≤ diskSuppliedBudget * (S.size + 1) := by
    rw [hsz]; unfold diskSuppliedBudget; exact le_rfl
  have hw6 : 6 < 2 ^ w := by wr_linarith only [hhpFit, hbudget_big]
  wr_set C_B := Wram.inducedGraph S.graph M_B
  wr_set origV := Wram.inducedOrigV S.graph M_B
  wr_set origE := Wram.inducedOrigE S.graph M_B
  wr_set embR := embRListStep origV S.graph.n origV.length
  have hCBn : C_B.n = origV.length := rfl
  have hnB_le : origV.length ≤ S.graph.n := Wram.subOrigV_length_le S.graph.n _
  have hmB_le : C_B.m ≤ S.graph.m := by
    rw [show C_B.m = origE.length from Wram.subGraph_m ..]; exact Wram.subOrigE_length_le ..
  have hoe_le : origE.length ≤ S.graph.m := Wram.subOrigE_length_le ..
  have hemb_len : embR.length = S.graph.n := length_embRListStep ..
  -- Split society encoding and read `n, m, omLen, omPtr`.
  sep_apply (diskSociety_encode_split a S)
  sep_apply (Wram.list_encode_eq a S.graph)
  sep_step; subst hn
  sep_step; subst hm
  sep_apply (Wram.list_encode_eq a S.graph).symm
  have ha2m : a + 2 + S.graph.m + S.graph.m + 1 < 2 ^ w := by wr_linarith only [haFit, hSenc_len, hΩ4]
  sep_step; subst homLen
  sep_step
  obtain ⟨omPtrV, homPtrV⟩ : ∃ x, x = a + 2 + S.graph.m + S.graph.m + 1 := ⟨_, rfl⟩
  have homP_eq : omPtr = omPtrV := by wr_linarith only [homPtr, homPtrV]
  subst homP_eq; clear homPtr ha2m
  sep_apply (congrArg (fun x => Assn.list x S.sites) homPtrV.symm)
  -- Split `Assn.free hp (diskSuppliedBudget * (S.size + 1) + r)` into 3-word header + prep + rest.
  wr_set prepSz := diskPiecesSpace S.graph.n S.graph.m +
    diskTestPrepSpace C_B.n C_B.m S.graph.n S.sites.length
  have hprepSz_le : 3 + prepSz + 4 ≤ diskSuppliedBudget * (S.size + 1) := by
    have hsp := diskSupplied_space_bound (mH := C_B.m + 3 * S.graph.n + 2 * S.sites.length)
      (m0 := C_B.m + 3 * S.graph.n + 2 * S.sites.length) hnB_le hmB_le le_rfl hom_le le_rfl le_rfl
    unfold diskPlanScrSpace diskStage1Space diskTablesSpace diskExpListsSpace diskExpMaxSpace diskOutCap at hsp
    dsimp only [prepSz]; rw [hsz, hCBn]; wr_linarith only [hsp]
  wr_set rem2 := diskSuppliedBudget * (S.size + 1) - 3 - prepSz
  obtain ⟨buf, hbufV⟩ : ∃ x, x = hp + 3 := ⟨_, rfl⟩
  obtain ⟨hTestV, hhTestV⟩ : ∃ x, x = buf + diskPiecesSpace S.graph.n S.graph.m := ⟨_, rfl⟩
  sep_apply (diskSupplied_free0 (prepSz := prepSz) (r := r) (by wr_linarith only [hprepSz_le]))
  -- 1. `mH := prepAllP(a, mbPtr, n, m, omPtr, omLen, hp)`
  have hg_w : a + 2 + 2 * S.graph.m < 2 ^ w := by wr_linarith only [haFit, hSenc_len]
  have hprep_w : hp + 3 + diskPiecesSpace S.graph.n S.graph.m +
      diskTestPrepSpace (Wram.inducedGraph S.graph M_B).n (Wram.inducedGraph S.graph M_B).m
        S.graph.n S.sites.length + 4 < 2 ^ w := by
    dsimp only [prepSz, C_B] at hprepSz_le; wr_linarith only [hhpFit, hprepSz_le]
  sep_step from (S, B, M_B) with hComp hstartN hmH_le_cap hDiskTest
  clear hprep hg_w hprep_w
  have hnumC_le : numC ≤ S.graph.n := hComp.2.1
  have hL_len : L.length = S.graph.n := hComp.1
  wr_set capE := diskTestCapE C_B.m numC S.sites.length
  have hcapE_le : capE ≤ S.graph.m + 5 * S.graph.n := by
    dsimp only [capE, diskTestCapE]; wr_linarith only [hmB_le, hnumC_le, hom_le]
  -- Read `numC := mem[hp]`, compute `buf, h2`, peek `nB, mB` from `C_B`.
  sep_step -- numC := mem[hp]
  sep_step -- buf := hp + 3
  rw [← hbufV]
  obtain ⟨h2V, hh2V⟩ : ∃ x, x = buf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m)) := ⟨_, rfl⟩
  have hbuf_hi : buf + (13 * S.graph.n + 12 * S.graph.m + 9) + 4 < 2 ^ w := by
    dsimp only [prepSz] at hprepSz_le; unfold diskPiecesSpace at hprepSz_le
    wr_linarith only [hhpFit, hbufV, hprepSz_le]
  sep_step; have hh2_eq : h2 = h2V := by wr_linarith only [hh2, hh2V]
  subst hh2_eq; clear hh2
  have hpeek : diskPiecesAllAssn buf S.graph C_B numC L N origV origE embR =
      (h2 ↦ C_B.n) * (h2 + 1 ↦ C_B.m) * Assn.list (h2 + 1 + 1) (edgeCells C_B.edges) *
      (Assn.list (h2 + (1 + 1 + (S.graph.m + S.graph.m) + S.graph.n + S.graph.m + S.graph.n)) embR *
       Assn.adj (h2 + (1 + 1 + (S.graph.m + S.graph.m) + S.graph.n + S.graph.m + S.graph.n) + S.graph.n + S.graph.n)
         (h2 + (1 + 1 + (S.graph.m + S.graph.m) + S.graph.n + S.graph.m + S.graph.n) + S.graph.n + S.graph.n + S.graph.n + 1) numC N *
       diskPiecesIdleAssn buf S.graph C_B numC L N origV origE) := by
    unfold diskPiecesAllAssn; dsimp only; rw [← hh2V, Wram.list_encode_eq]; ac_rfl
  sep_apply hpeek
  sep_step -- nB := mem[h2]
  sep_step -- mB := mem[h2 + 1]
  sep_apply hpeek.symm; clear hpeek
  -- Compute `hTest, capE, hInc2, hPl, p0Buf`.
  sep_step; have hhT_eq : hTest = hTestV := by unfold diskPiecesSpace at hhTestV; wr_linarith only [hhTest, hhTestV]
  subst hhT_eq; clear hhTest
  have hcapE_w : C_B.m + 3 * numC + S.sites.length + S.sites.length < 2 ^ w := by
    dsimp only [capE, diskTestCapE] at hcapE_le; wr_linarith only [hcapE_le, hbudget_big, hhpFit]
  sep_step
  have hcapE_reg : capE_1 = capE := by dsimp only [capE, diskTestCapE]; wr_linarith only [hcapE_1]
  subst hcapE_reg; clear hcapE_1 hcapE_w
  have htp_mono : diskTestPrepSpace C_B.n C_B.m numC S.sites.length ≤
      diskTestPrepSpace C_B.n C_B.m S.graph.n S.sites.length := diskTestPrepSpace_mono hnumC_le
  obtain ⟨hInc2V, hhInc2V⟩ : ∃ x, x = hTest + diskTestInc2Off C_B.n C_B.m numC S.sites.length := ⟨_, rfl⟩
  obtain ⟨hPlV, hhPlV⟩ : ∃ x, x = hTest + diskTestPrepSpace C_B.n C_B.m numC S.sites.length := ⟨_, rfl⟩
  wr_set rem2' := (diskTestPrepSpace C_B.n C_B.m S.graph.n S.sites.length -
      diskTestPrepSpace C_B.n C_B.m numC S.sites.length) + rem2
  rw [← hhTestV, ← hhInc2V, ← hhPlV]
  sep_apply (diskSupplied_merge_f2 hhTestV hhPlV htp_mono)
  have hhInc2_w : hTest + 7 + 2 * C_B.n + 9 * capE < 2 ^ w := by
    have h1 := diskTestInc2Off_eq C_B.n C_B.m numC S.sites.length
    have h2 : diskTestInc2Off C_B.n C_B.m numC S.sites.length ≤ diskTestPrepSpace C_B.n C_B.m numC S.sites.length := by
      unfold diskTestPrepSpace; wr_omega
    dsimp only [prepSz] at hprepSz_le; wr_linarith only [hhpFit, hbufV, hhTestV, hprepSz_le, htp_mono, h1, h2]
  sep_step; have hhInc2_eq : hInc2 = hInc2V := by
    have h1 := diskTestInc2Off_eq C_B.n C_B.m numC S.sites.length; wr_linarith only [hhInc2, hhInc2V, h1]
  subst hhInc2_eq; clear hhInc2 hhInc2_w
  have hhPl_w : hInc2 + C_B.n + 2 + 4 * capE < 2 ^ w := by
    have h1 : hInc2 + (C_B.n + 2 + 4 * capE) = hPlV := by
      unfold diskTestPrepSpace at hhPlV; wr_linarith only [hhPlV, hhInc2V]
    dsimp only [prepSz] at hprepSz_le; wr_linarith only [hhpFit, hbufV, hhTestV, hhPlV, hprepSz_le, htp_mono, h1]
  sep_step; have hhPl_eq : hPl = hPlV := by
    unfold diskTestPrepSpace at hhPlV; wr_linarith only [hhPl, hhPlV, hhInc2V]
  subst hhPl_eq; clear hhPl hhPl_w
  -- Split `planaritySpace (C_B.n + 1) H_test.m` and `p0BufSpace C_B.n H_test.m` from `hPl`.
  have hsp_all := diskSupplied_space_bound (mH := H_test.m) (m0 := H_test.m)
    hnB_le hmB_le hnumC_le hom_le hmH_le_cap le_rfl
  have hrem2_ge : planaritySpace (C_B.n + 1) H_test.m + p0BufSpace C_B.n H_test.m +
      diskPlanScrSpace C_B.n H_test.m numC C_B.m + diskOutCap S.graph.n S.graph.m ≤ rem2' := by
    dsimp only [rem2', rem2, prepSz]; rw [hsz, hCBn]; wr_omega
  have hhpPl : hPl + rem2' + r < 2 ^ w := by
    dsimp only [rem2', rem2, prepSz] at *; wr_omega
  obtain ⟨p0BufV, hp0BufV⟩ : ∃ x, x = hPl + planaritySpace (C_B.n + 1) H_test.m := ⟨_, rfl⟩
  obtain ⟨scrV, hscrV⟩ : ∃ x, x = p0BufV + p0BufSpace C_B.n H_test.m := ⟨_, rfl⟩
  wr_set rem3 := rem2' - planaritySpace (C_B.n + 1) H_test.m - p0BufSpace C_B.n H_test.m
  sep_apply (diskSupplied_free3 (rem2' := rem2') (r := r) hp0BufV hscrV (by wr_linarith only [hrem2_ge]))
  have hp0B_w : hPl + 64 * (C_B.n + 1 + H_test.m + 2) < 2 ^ w := by
    unfold planaritySpace at hrem2_ge; wr_linarith only [hhpPl, hrem2_ge]
  sep_step; have hp0B_eq : p0Buf = p0BufV := by unfold planaritySpace at hp0BufV; wr_linarith only [hp0Buf, hp0BufV]
  subst hp0B_eq; clear hp0Buf hp0B_w
  -- 2. `ok := planFiltP(...)`
  have hpf_hPl : hPl + planaritySpace (C_B.n + 1) H_test.m < 2 ^ w := by wr_linarith only [hhpPl, hrem2_ge]
  have hpf_p0 : p0Buf + p0BufSpace C_B.n H_test.m < 2 ^ w := by wr_linarith only [hhpPl, hp0BufV, hrem2_ge]
  have hpf_do : hPl + planaritySpace (C_B.n + 1) H_test.m ≤ hInc2 ∨ hInc2 + C_B.n + 2 ≤ hPl :=
    Or.inr (by unfold diskTestPrepSpace at hhPlV; wr_linarith only [hhPlV, hhInc2V])
  have hpf_dnb : hPl + planaritySpace (C_B.n + 1) H_test.m ≤ hInc2 + C_B.n + 2 ∨
      hInc2 + C_B.n + 2 + 2 * H_test.m ≤ hPl :=
    Or.inr (by unfold diskTestPrepSpace at hhPlV; wr_linarith only [hhPlV, hhInc2V, hmH_le_cap])
  have hpf_ded : hPl + planaritySpace (C_B.n + 1) H_test.m ≤ hInc2 + C_B.n + 2 + H_test.m + H_test.m ∨
      hInc2 + C_B.n + 2 + H_test.m + H_test.m + 2 * H_test.m ≤ hPl :=
    Or.inr (by unfold diskTestPrepSpace at hhPlV; wr_linarith only [hhPlV, hhInc2V, hmH_le_cap])
  have hpf_dp0 : hPl + planaritySpace (C_B.n + 1) H_test.m ≤ p0Buf ∨ p0Buf + p0BufSpace C_B.n H_test.m ≤ hPl :=
    Or.inl (by wr_linarith only [hp0BufV])
  have hpf_4m : 4 * H_test.m + 4 < 2 ^ w := by
    wr_linarith only [hmH_le_cap, hcapE_le, hbudget_big, hhpFit]
  have hpf_ed_w : hInc2 + C_B.n + 2 + H_test.m + H_test.m < 2 ^ w := by
    unfold diskTestPrepSpace at hhPlV; wr_linarith only [hhpPl, hhPlV, hhInc2V, hmH_le_cap]
  have hinc_assoc :
      Wram.incAssn hInc2 (hInc2 + C_B.n + 2) (hInc2 + C_B.n + 2 + (H_test.m + H_test.m)) H_test =
      Wram.incAssn hInc2 (hInc2 + C_B.n + 2) (hInc2 + C_B.n + 2 + H_test.m + H_test.m) H_test := by
    congr 1; wr_omega
  replace hplan := planarityAndFilter_to_opt hplan
  sep_apply hinc_assoc
  sep_step from (S, B, C_B.n, fun i => origV.getD i 0, fun v => embR.getD v 0, H_test) with hpfRel
  sep_apply hinc_assoc.symm; clear hplan hinc_assoc
  clear hpf_hPl hpf_p0 hpf_do hpf_dnb hpf_ded hpf_dp0 hpf_4m hpf_ed_w
  -- Collapse `[hTest, p0Buf)` into `Assn.block hTest (p0Buf - hTest)`.
  sep_apply (diskSupplied_test_blk hhInc2V
    (by unfold diskTestPrepSpace at hhPlV; wr_linarith only [hhPlV, hhInc2V])
    hp0BufV hmH_le_cap hDiskTest.1.1 hDiskTest.2.1)
  have hscr_tot : scrV + rem3 = hp + diskSuppliedBudget * (S.size + 1) := by
    dsimp only [rem3, rem2', rem2, prepSz] at *; wr_omega
  -- Branch on `ok == 0`.
  sep_step
  · -- Branch `ok = 0` (non-planar ⇒ `S.HasProperCross`).
    clear hplanar
    rcases res with _ | ⟨P_0, R_rot, kept, eIdx⟩
    · dsimp only [planFiltBufAssn]
      subst hPost
      rw [hcond]
      refine diskSuppliedMain_fail (by wr_omega) hpfRel.2 hmB_le hnB_le hoe_le hemb_len hL_len hnumC_le
        hstartN homPtrV hbufV hhTestV (by wr_linarith only [hhPlV, hp0BufV]) hscrV
        (by unfold p0BufSpace at hscrV hrem2_ge; wr_linarith only [hhpPl, hp0BufV, hrem2_ge])
        (by wr_linarith only [hscr_tot]) (by wr_linarith only [hbufV, hhTestV, hhPlV, hp0BufV, hscrV])
        hhpFit hbudget_big ?_
      have hcost : 10000 * (S.size + 1) + 8200 * (C_B.n + H_test.m + 2) + 500 ≤
          diskSuppliedBudget * (S.size + 1) := by
        wr_linarith only [hsz, hCBn, hnB_le, hmH_le_cap, hcapE_le, hbudget_big]
      zify at hcost; push_cast; wr_linarith only [hcost]
    · exact absurd (hcond.symm.trans hpfRel.1) (Nat.zero_ne_add_one _)
  · -- Branch `ok ≠ 0` (planar: call `diskSuppliedPlanarWrap`).
    rcases res with _ | ⟨P_0, R_rot, kept, eIdx⟩
    · exact absurd hpfRel.1 hcond
    obtain ⟨hok_eq, hRC, hRSph, hkept_nd, hkept_iff, heIdx, hP0_eq, _, _, _⟩ := hpfRel
    dsimp only [planFiltBufAssn]
    subst hPost
    refine diskSuppliedMain_ok (by wr_omega) hplanar hS hΩ4 hB hM_len hM_set hComp hstartN
      rfl rfl rfl rfl hDiskTest hCBn hnB_le hmB_le hnumC_le hom_le hmH_le_cap rfl hcapE_le
      hok_eq hRC hRSph hkept_nd hkept_iff heIdx hP0_eq haFit hhpFit hSenc_len hbudget_big
      homPtrV hbufV hh2V hbuf_hi hhTestV hhPlV htp_mono hp0BufV hscrV hrem2_ge rfl hhpPl
      hscr_tot ?_
    have hcost : 10000 * (S.size + 1) + 8200 * (C_B.n + H_test.m + 2) + 136500 * (S.size + 1) + 500 ≤
        diskSuppliedBudget * (S.size + 1) := by
      wr_linarith only [hsz, hCBn, hnB_le, hmH_le_cap, hcapE_le, hbudget_big]
    zify at hcost; push_cast; wr_linarith only [hcost]

end MinorDecomp
