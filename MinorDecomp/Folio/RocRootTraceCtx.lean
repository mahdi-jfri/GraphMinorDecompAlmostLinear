module

public import MinorDecomp.Folio.RocRootTraceDefs
import MinorDecomp.Wram.FastArithHook

/-!
# Root-tracing context-record writers (`RocRootTraceCtx`)

This file implements and verifies the two flat record-initialization procedures used by
`rocInitTraceCtxTail` in **the rows-or-clique step of Lemma 14.1** (Section 14):

* `rocInitWriteTrCtx` (`rocInitWriteTrCtxSpec`, `rocInitWriteTrCtx_meets`): writes the 13-word
  `trCtx` record at `trCtx[0..12]`.
* `rocInitWriteRtCtx` (`rocInitWriteRtCtxSpec`, `rocInitWriteRtCtx_meets`): computes the scratch
  array offsets and writes the 18-word `rtCtx` record at `endHp[0..17]` and the 4-word `rtSt`
  record at `endHp[31..34]`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Write the 13-word `trCtx` record at `trCtx[0..12]` with `trCtx[2..3] = [0, 0]`. -/
wram_def rocInitWriteTrCtx (trCtx, d', eMax, gPtr, descPtrsA, chOff, chVal, brIdA, rootsA,
    jArrA, stkBagA, stkReqA) {
  mem[trCtx] := d'
  mem[trCtx + 1] := eMax
  mem[trCtx + 2] := 0
  mem[trCtx + 3] := 0
  mem[trCtx + 4] := gPtr
  mem[trCtx + 5] := descPtrsA
  mem[trCtx + 6] := chOff
  mem[trCtx + 7] := chVal
  mem[trCtx + 8] := brIdA
  mem[trCtx + 9] := rootsA
  mem[trCtx + 10] := jArrA
  mem[trCtx + 11] := stkBagA
  mem[trCtx + 12] := stkReqA
  return 0
}

structure RocWriteTrInput where
  trCtx : ℕ
  d' : ℕ
  eMax : ℕ
  gPtr : ℕ
  descPtrsA : ℕ
  chOff : ℕ
  chVal : ℕ
  brIdA : ℕ
  rootsA : ℕ
  jArrA : ℕ
  stkBagA : ℕ
  stkReqA : ℕ

def rocInitWriteTrCtxSpec (w : ℕ) : Spec RocWriteTrInput where
  pre := fun inp args =>
    ⌜args = [inp.trCtx, inp.d', inp.eMax, inp.gPtr, inp.descPtrsA, inp.chOff, inp.chVal,
        inp.brIdA, inp.rootsA, inp.jArrA, inp.stkBagA, inp.stkReqA] ∧
      inp.trCtx + 13 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.free inp.trCtx 13 * $ (120 : ℤ)
  post := fun inp args v =>
    ⌜args = [inp.trCtx, inp.d', inp.eMax, inp.gPtr, inp.descPtrsA, inp.chOff, inp.chVal,
        inp.brIdA, inp.rootsA, inp.jArrA, inp.stkBagA, inp.stkReqA] ∧ v = 0⌝ *
    Assn.list inp.trCtx [inp.d', inp.eMax, 0, 0, inp.gPtr, inp.descPtrsA, inp.chOff, inp.chVal,
      inp.brIdA, inp.rootsA, inp.jArrA, inp.stkBagA, inp.stkReqA]

private lemma rt_free13_split (p : ℕ) :
    Assn.free p 13 =
      (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) * ((p + 3) ↦ 0) * ((p + 4) ↦ 0) *
      ((p + 5) ↦ 0) * ((p + 6) ↦ 0) * ((p + 7) ↦ 0) * ((p + 8) ↦ 0) * ((p + 9) ↦ 0) *
      ((p + 10) ↦ 0) * ((p + 11) ↦ 0) * ((p + 12) ↦ 0) := by
  unfold Assn.free
  simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
    mul_one, Nat.add_assoc]
  norm_num only
  simp only [mul_assoc]

theorem rocInitWriteTrCtx_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocInitWriteTrCtx) :
    Meets w p f (rocInitWriteTrCtxSpec w) := by
  sep_enter inp with htrW hw1
  sep_apply rt_free13_split inp.trCtx
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hfold : (inp.trCtx ↦ inp.d') * ((inp.trCtx + 1) ↦ inp.eMax) * ((inp.trCtx + 2) ↦ 0) *
      ((inp.trCtx + 3) ↦ 0) * ((inp.trCtx + 4) ↦ inp.gPtr) * ((inp.trCtx + 5) ↦ inp.descPtrsA) *
      ((inp.trCtx + 6) ↦ inp.chOff) * ((inp.trCtx + 7) ↦ inp.chVal) * ((inp.trCtx + 8) ↦ inp.brIdA) *
      ((inp.trCtx + 9) ↦ inp.rootsA) * ((inp.trCtx + 10) ↦ inp.jArrA) *
      ((inp.trCtx + 11) ↦ inp.stkBagA) * ((inp.trCtx + 12) ↦ inp.stkReqA) =
      Assn.list inp.trCtx [inp.d', inp.eMax, 0, 0, inp.gPtr, inp.descPtrsA, inp.chOff, inp.chVal,
        inp.brIdA, inp.rootsA, inp.jArrA, inp.stkBagA, inp.stkReqA] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one]; norm_num only [Nat.add_assoc]; ac_rfl
  sep_apply hfold
  refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
  dsimp only [argRegs, Outcome.value, rocInitWriteTrCtxSpec, Expr.size]
  rw [rt_pure_eq_one (⟨rfl, rfl⟩ : _ = _ ∧ (0 : ℕ) = 0), one_mul]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [mul_comm ($ _)]
  exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl)) (Assn.credits_le_gc (by wr_omega))

/-- Write the 18-word `rtCtx` record at `endHp[0..17]` and the 4-word `rtSt` record at
`endHp[31..34]`. -/
wram_def rocInitWriteRtCtx (endHp, d, n, m, rBag, brIdA, bCap, mCap, k, outPtr, liftBase, rTblPtr) {
  incBase := endHp + 39
  visA := brIdA + n
  vBufA := visA + n
  teBufA := vBufA + n
  rootsA := teBufA + n
  qLensA := rootsA + bCap
  tLensA := qLensA + bCap
  jArrA := tLensA + bCap
  stkBagA := jArrA + mCap
  stkReqA := stkBagA + k
  mem[endHp] := d
  mem[endHp + 1] := n
  mem[endHp + 2] := rBag
  mem[endHp + 3] := incBase
  mem[endHp + 4] := incBase + n + 1
  mem[endHp + 5] := incBase + n + 1 + m + m
  mem[endHp + 6] := brIdA
  mem[endHp + 7] := visA
  mem[endHp + 8] := vBufA
  mem[endHp + 9] := teBufA
  mem[endHp + 10] := rootsA
  mem[endHp + 11] := qLensA
  mem[endHp + 12] := tLensA
  mem[endHp + 13] := jArrA
  mem[endHp + 14] := endHp + 37
  mem[endHp + 15] := stkBagA
  mem[endHp + 16] := stkReqA
  mem[endHp + 17] := endHp + 18
  mem[endHp + 31] := rTblPtr + 1
  mem[endHp + 32] := outPtr + 2
  mem[endHp + 33] := 0
  mem[endHp + 34] := liftBase
  return 0
}

structure RocWriteRtInput where
  endHp : ℕ
  d : ℕ
  n : ℕ
  m : ℕ
  rBag : ℕ
  brIdA : ℕ
  bCap : ℕ
  mCap : ℕ
  k : ℕ
  outPtr : ℕ
  liftBase : ℕ
  rTblPtr : ℕ

def RocWriteRtPre (w : ℕ) (inp : RocWriteRtInput) : Prop :=
  inp.endHp + 39 + inp.n + 1 + inp.m + inp.m < 2 ^ w ∧
  inp.brIdA + inp.n + inp.n + inp.n + inp.n + inp.bCap + inp.bCap + inp.bCap + inp.mCap + inp.k < 2 ^ w ∧
  inp.rTblPtr + 1 < 2 ^ w ∧
  inp.outPtr + 2 < 2 ^ w ∧
  1 < 2 ^ w

def rocInitWriteRtCtxSpec (w : ℕ) : Spec RocWriteRtInput where
  pre := fun inp args =>
    ⌜args = [inp.endHp, inp.d, inp.n, inp.m, inp.rBag, inp.brIdA, inp.bCap, inp.mCap,
        inp.k, inp.outPtr, inp.liftBase, inp.rTblPtr] ∧ RocWriteRtPre w inp⌝ *
    Assn.free inp.endHp 18 * Assn.free (inp.endHp + 31) 4 * $ (260 : ℤ)
  post := fun inp args v =>
    let incBase := inp.endHp + 39
    let visA := inp.brIdA + inp.n
    let vBufA := visA + inp.n
    let teBufA := vBufA + inp.n
    let rootsA := teBufA + inp.n
    let qLensA := rootsA + inp.bCap
    let tLensA := qLensA + inp.bCap
    let jArrA := tLensA + inp.bCap
    let stkBagA := jArrA + inp.mCap
    let stkReqA := stkBagA + inp.k
    ⌜args = [inp.endHp, inp.d, inp.n, inp.m, inp.rBag, inp.brIdA, inp.bCap, inp.mCap,
        inp.k, inp.outPtr, inp.liftBase, inp.rTblPtr] ∧ v = 0⌝ *
    Assn.list inp.endHp (rocRtCtxList inp.d inp.n inp.rBag incBase (incBase + inp.n + 1)
      (incBase + inp.n + 1 + (inp.m + inp.m)) inp.brIdA visA vBufA teBufA rootsA qLensA tLensA
      jArrA (inp.endHp + 37) stkBagA stkReqA (inp.endHp + 18)) *
    Assn.list (inp.endHp + 31) [inp.rTblPtr + 1, inp.outPtr + 2, 0, inp.liftBase]

private lemma rt_free9_split (p : ℕ) :
    Assn.free p 9 =
      (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) * ((p + 3) ↦ 0) * ((p + 4) ↦ 0) *
      ((p + 5) ↦ 0) * ((p + 6) ↦ 0) * ((p + 7) ↦ 0) * ((p + 8) ↦ 0) := by
  unfold Assn.free
  simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
    mul_one, Nat.add_assoc]
  norm_num only
  simp only [mul_assoc]

private lemma rt_free4_split (p : ℕ) :
    Assn.free p 4 = (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) * ((p + 3) ↦ 0) := by
  unfold Assn.free
  simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
    mul_one, Nat.add_assoc]
  norm_num only
  simp only [mul_assoc]

theorem rocInitWriteRtCtx_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocInitWriteRtCtx) :
    Meets w p f (rocInitWriteRtCtxSpec w) := by
  sep_enter inp with hPre
  rcases hPre with ⟨hincW, hbrW, hrTblW, houtW, hw1⟩
  have h18 : Assn.free inp.endHp 18 = Assn.free inp.endHp 9 * Assn.free (inp.endHp + 9) 9 := by
    rw [show (18 : ℕ) = 9 + 9 by wr_omega, Assn.free_add']
  sep_apply h18
  sep_apply rt_free9_split inp.endHp
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  have hfold_lo :
      (inp.endHp ↦ inp.d) * ((inp.endHp + 1) ↦ inp.n) * ((inp.endHp + 2) ↦ inp.rBag) *
      ((inp.endHp + 3) ↦ incBase) * ((inp.endHp + 4) ↦ incBase + inp.n + 1) *
      ((inp.endHp + 5) ↦ incBase + inp.n + 1 + inp.m + inp.m) *
      ((inp.endHp + 6) ↦ inp.brIdA) * ((inp.endHp + 7) ↦ visA) *
      ((inp.endHp + 8) ↦ vBufA) =
      Assn.list inp.endHp [inp.d, inp.n, inp.rBag, incBase, incBase + inp.n + 1,
        incBase + inp.n + 1 + inp.m + inp.m, inp.brIdA, visA, vBufA] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; norm_num only; ac_rfl
  sep_apply hfold_lo
  have h9_hi : Assn.free (inp.endHp + 9) 9 =
      ((inp.endHp + 9) ↦ 0) * ((inp.endHp + 10) ↦ 0) * ((inp.endHp + 11) ↦ 0) *
      ((inp.endHp + 12) ↦ 0) * ((inp.endHp + 13) ↦ 0) * ((inp.endHp + 14) ↦ 0) *
      ((inp.endHp + 15) ↦ 0) * ((inp.endHp + 16) ↦ 0) * ((inp.endHp + 17) ↦ 0) :=
    rt_free9_split (inp.endHp + 9)
  sep_apply h9_hi
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  have hfold_hi :
      ((inp.endHp + 9) ↦ teBufA) * ((inp.endHp + 10) ↦ rootsA) * ((inp.endHp + 11) ↦ qLensA) *
      ((inp.endHp + 12) ↦ tLensA) * ((inp.endHp + 13) ↦ jArrA) * ((inp.endHp + 14) ↦ inp.endHp + 37) *
      ((inp.endHp + 15) ↦ stkBagA) * ((inp.endHp + 16) ↦ stkReqA) * ((inp.endHp + 17) ↦ inp.endHp + 18) =
      Assn.list (inp.endHp + 9) [teBufA, rootsA, qLensA, tLensA, jArrA, inp.endHp + 37,
        stkBagA, stkReqA, inp.endHp + 18] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; norm_num only; ac_rfl
  sep_apply hfold_hi
  have hfold1 :
      Assn.list inp.endHp [inp.d, inp.n, inp.rBag, incBase, incBase + inp.n + 1,
        incBase + inp.n + 1 + inp.m + inp.m, inp.brIdA, visA, vBufA] *
      Assn.list (inp.endHp + 9) [teBufA, rootsA, qLensA, tLensA, jArrA, inp.endHp + 37,
        stkBagA, stkReqA, inp.endHp + 18] =
      Assn.list inp.endHp (rocRtCtxList inp.d inp.n inp.rBag (inp.endHp + 39)
        (inp.endHp + 39 + inp.n + 1) (inp.endHp + 39 + inp.n + 1 + (inp.m + inp.m))
        inp.brIdA (inp.brIdA + inp.n) (inp.brIdA + inp.n + inp.n) (inp.brIdA + inp.n + inp.n + inp.n)
        (inp.brIdA + inp.n + inp.n + inp.n + inp.n)
        (inp.brIdA + inp.n + inp.n + inp.n + inp.n + inp.bCap)
        (inp.brIdA + inp.n + inp.n + inp.n + inp.n + inp.bCap + inp.bCap)
        (inp.brIdA + inp.n + inp.n + inp.n + inp.n + inp.bCap + inp.bCap + inp.bCap)
        (inp.endHp + 37)
        (inp.brIdA + inp.n + inp.n + inp.n + inp.n + inp.bCap + inp.bCap + inp.bCap + inp.mCap)
        (inp.brIdA + inp.n + inp.n + inp.n + inp.n + inp.bCap + inp.bCap + inp.bCap + inp.mCap + inp.k)
        (inp.endHp + 18)) := by
    have := (Assn.list_append inp.endHp
      [inp.d, inp.n, inp.rBag, incBase, incBase + inp.n + 1,
        incBase + inp.n + 1 + inp.m + inp.m, inp.brIdA, visA, vBufA]
      [teBufA, rootsA, qLensA, tLensA, jArrA, inp.endHp + 37,
        stkBagA, stkReqA, inp.endHp + 18]).symm
    simp only [List.length_cons, List.length_nil] at this
    rw [this]; unfold rocRtCtxList
    subst incBase visA vBufA teBufA rootsA qLensA tLensA jArrA stkBagA stkReqA
    simp only [List.cons_append, List.nil_append]
    rw [show inp.endHp + 39 + inp.n + 1 + (inp.m + inp.m) =
      inp.endHp + 39 + inp.n + 1 + inp.m + inp.m by wr_omega]
  sep_apply hfold1
  sep_apply rt_free4_split (inp.endHp + 31)
  sep_step; sep_step; sep_step; sep_step
  have hfold2 :
      ((inp.endHp + 31) ↦ inp.rTblPtr + 1) * ((inp.endHp + 32) ↦ inp.outPtr + 2) *
      ((inp.endHp + 33) ↦ 0) * ((inp.endHp + 34) ↦ inp.liftBase) =
      Assn.list (inp.endHp + 31) [inp.rTblPtr + 1, inp.outPtr + 2, 0, inp.liftBase] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; norm_num only; ac_rfl
  sep_apply hfold2
  refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
  dsimp only [argRegs, Outcome.value, rocInitWriteRtCtxSpec, Expr.size]
  rw [rt_pure_eq_one (⟨rfl, rfl⟩ : _ = _ ∧ (0 : ℕ) = 0), one_mul]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [mul_comm ($ _)]
  exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl)) (Assn.credits_le_gc (by wr_omega))

end MinorDecomp
