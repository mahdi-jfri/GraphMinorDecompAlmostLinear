module

public import MinorDecomp.Folio.RocRootTraceCtx
import MinorDecomp.Wram.FastArithHook

/-!
# Root-tracing context initialization tail (`RocRootTraceTail`)

This file implements and verifies `rocInitTraceCtxTail`, the second half of root-tracing context
initialization for **the rows-or-clique step of Lemma 14.1** (Section 14):

* `rocInitTraceCtxTail`: calls `rocCountKeptRootRows`, computes the scratch/output/lift-arena
  offsets, populates `trCtx`, `rtCtx`, and `rtSt` via `rocInitWriteTrCtx` and `rocInitWriteRtCtx`,
  stores `entries.length` into `mem[endHp + 35]`, and returns `outPtr`.
* `RocInitTailInput`, `RocInitTailPre`, `rocInitTraceCtxTailCost`, `rocInitTraceCtxTailSpec`,
  `rocInitTraceCtxTail_meets`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Tail of `rocInitTraceCtx`: count kept root rows via `countKeptP`, compute the scratch/output
offsets, write `trCtx`, `rtCtx`, and `rtSt`, store `entries.length` in `mem[endHp + 35]`, and
return `outPtr`. -/
wram_def rocInitTraceCtxTail (countKeptP writeTrP writeRtP : ℕ)
    (endHp, a, d, d', eMax, gPtr, descPtrsA, chOff, chVal, n, m, k, rBag, rTblPtr, incEnd) {
  keptCnt := countKeptP(d, rTblPtr, endHp + 35)
  bCap := a + d
  mCap := bCap * bCap
  rootsA := incEnd + n + n + n + n
  jArrA := rootsA + bCap + bCap + bCap
  stkBagA := jArrA + mCap
  stkReqA := stkBagA + k
  outPtr := stkReqA + k
  entryMax := 2 * n + 4 * mCap
  entryMax := entryMax + 4 * bCap + a + 10
  liftBase := outPtr + 2 + keptCnt * entryMax
  ign := writeTrP(endHp + 18, d', eMax, gPtr, descPtrsA, chOff, chVal, incEnd, rootsA, jArrA, stkBagA, stkReqA)
  ign := writeRtP(endHp, d, n, m, rBag, incEnd, bCap, mCap, k, outPtr, liftBase, rTblPtr)
  cnt := mem[rTblPtr]
  mem[endHp + 35] := cnt
  return outPtr
}

structure RocInitTailInput where
  entries : List (ConcreteRow × RowWitness)
  endHp : ℕ
  a : ℕ
  d : ℕ
  d' : ℕ
  eMax : ℕ
  gPtr : ℕ
  descPtrsA : ℕ
  chOff : ℕ
  chVal : ℕ
  n : ℕ
  m : ℕ
  k : ℕ
  rBag : ℕ
  rTblPtr : ℕ
  incEnd : ℕ

def RocInitTailPre (w : ℕ) (inp : RocInitTailInput) : Prop :=
  let keptCnt := (inp.entries.filter fun e => decide (e.1.detail ≤ inp.d)).length
  let bCap := inp.a + inp.d
  let mCap := bCap * bCap
  let outPtr := inp.incEnd + 4 * inp.n + 3 * bCap + mCap + 2 * inp.k
  let entryMax := rocMaxWitEntryLen inp.n inp.a inp.d
  (∀ e ∈ inp.entries, e.1.labels.length = e.1.graph.n) ∧
  inp.rTblPtr + (encodeFolioTable inp.entries).length < 2 ^ w ∧
  inp.endHp + 39 + inp.n + 1 + inp.m + inp.m < 2 ^ w ∧
  outPtr + 2 + keptCnt * entryMax < 2 ^ w ∧
  entryMax < 2 ^ w ∧
  inp.d + 1 < 2 ^ w ∧
  1 < 2 ^ w

def rocInitTraceCtxTailCost (tblLen : ℕ) : ℕ :=
  80 * tblLen + 600

def rocInitTraceCtxTailSpec (w : ℕ) : Spec RocInitTailInput where
  pre := fun inp args =>
    ⌜args = [inp.endHp, inp.a, inp.d, inp.d', inp.eMax, inp.gPtr, inp.descPtrsA, inp.chOff,
        inp.chVal, inp.n, inp.m, inp.k, inp.rBag, inp.rTblPtr, inp.incEnd] ∧
      RocInitTailPre w inp⌝ *
    Assn.list inp.rTblPtr (encodeFolioTable inp.entries) *
    Assn.free inp.endHp 18 *
    Assn.free (inp.endHp + 18) 13 *
    Assn.free (inp.endHp + 31) 4 *
    ((inp.endHp + 35) ↦ 0) * ((inp.endHp + 36) ↦ 0) *
    $ (rocInitTraceCtxTailCost (encodeFolioTable inp.entries).length : ℤ)
  post := fun inp args outPtr =>
    let keptCnt := (inp.entries.filter fun e => decide (e.1.detail ≤ inp.d)).length
    let bCap := inp.a + inp.d
    let mCap := bCap * bCap
    let incBase := inp.endHp + 39
    let visA := inp.incEnd + inp.n
    let vBufA := visA + inp.n
    let teBufA := vBufA + inp.n
    let rootsA := teBufA + inp.n
    let qLensA := rootsA + bCap
    let tLensA := qLensA + bCap
    let jArrA := tLensA + bCap
    let stkBagA := jArrA + mCap
    let stkReqA := stkBagA + inp.k
    let entryMax := rocMaxWitEntryLen inp.n inp.a inp.d
    let liftStart := outPtr + 2 + keptCnt * entryMax
    ⨆ (s1 : ℕ),
    ⌜args = [inp.endHp, inp.a, inp.d, inp.d', inp.eMax, inp.gPtr, inp.descPtrsA, inp.chOff,
        inp.chVal, inp.n, inp.m, inp.k, inp.rBag, inp.rTblPtr, inp.incEnd] ∧
      outPtr = stkReqA + inp.k⌝ *
    Assn.list inp.rTblPtr (encodeFolioTable inp.entries) *
    Assn.list inp.endHp (rocRtCtxList inp.d inp.n inp.rBag incBase (incBase + inp.n + 1)
      (incBase + inp.n + 1 + (inp.m + inp.m)) inp.incEnd visA vBufA teBufA rootsA qLensA tLensA
      jArrA (inp.endHp + 37) stkBagA stkReqA (inp.endHp + 18)) *
    Assn.list (inp.endHp + 18) [inp.d', inp.eMax, 0, 0, inp.gPtr, inp.descPtrsA, inp.chOff,
      inp.chVal, inp.incEnd, rootsA, jArrA, stkBagA, stkReqA] *
    Assn.list (inp.endHp + 31) [inp.rTblPtr + 1, outPtr + 2, 0, liftStart] *
    ((inp.endHp + 35) ↦ inp.entries.length) * ((inp.endHp + 36) ↦ s1)

theorem rocInitTraceCtxTail_meets {w : ℕ} {p : Program} {f countKeptP writeTrP writeRtP : ℕ}
    (hp : p.procs[f]? = some (rocInitTraceCtxTail countKeptP writeTrP writeRtP))
    (hcnt : Meets w p countKeptP (rocCountKeptRootRowsSpec w))
    (hwTr : Meets w p writeTrP (rocInitWriteTrCtxSpec w))
    (hwRt : Meets w p writeRtP (rocInitWriteRtCtxSpec w)) :
    Meets w p f (rocInitTraceCtxTailSpec w) := by
  sep_enter inp with hPre
  rcases hPre with ⟨hlab, htblW, hincW, houtW, hentW, hdW, hw1⟩
  let bCap0 := inp.a + inp.d
  let mCap0 := bCap0 * bCap0
  let keptCnt0 := (inp.entries.filter fun e => decide (e.1.detail ≤ inp.d)).length
  let entryMax0 := rocMaxWitEntryLen inp.n inp.a inp.d
  let visA := inp.incEnd + inp.n
  let vBufA := visA + inp.n
  let teBufA := vBufA + inp.n
  let rootsA0 := teBufA + inp.n
  let qLensA := rootsA0 + bCap0
  let tLensA := qLensA + bCap0
  let jArrA0 := tLensA + bCap0
  let stkBagA0 := jArrA0 + mCap0
  let stkReqA0 := stkBagA0 + inp.k
  let outPtr0 := stkReqA0 + inp.k
  let liftStart0 := outPtr0 + 2 + keptCnt0 * entryMax0
  have hst2W : inp.endHp + 35 + 2 < 2 ^ w := by wr_omega
  let ckInp : RocCountKeptInput := ⟨inp.entries, inp.d, inp.rTblPtr, inp.endHp + 35, 0, 0⟩
  sep_step from ckInp -- keptCnt := countKeptP(...)
  · subst keptCnt
    have houtW' : outPtr0 + 2 + keptCnt0 * entryMax0 < 2 ^ w := by
      dsimp only [outPtr0, stkReqA0, stkBagA0, jArrA0, tLensA, qLensA, rootsA0, teBufA, vBufA, visA,
        bCap0, mCap0, keptCnt0, entryMax0] at houtW ⊢; wr_omega
    have hentW' : 2 * inp.n + 4 * (bCap0 * bCap0) + 4 * bCap0 + inp.a + 10 < 2 ^ w := by
      have h4 : 4 * (inp.a + inp.d) * (inp.a + inp.d) = 4 * (bCap0 * bCap0) := by
        dsimp only [bCap0]; ring
      unfold rocMaxWitEntryLen at hentW
      dsimp only [bCap0] at h4 ⊢; wr_omega
    have hbCapW : inp.a + inp.d < 2 ^ w := by dsimp only [bCap0] at hentW'; wr_omega
    have hmCapW : bCap0 * bCap0 < 2 ^ w := by wr_omega
    have hrootsW : inp.incEnd + inp.n + inp.n + inp.n + inp.n < 2 ^ w := by
      dsimp only [outPtr0, stkReqA0, stkBagA0, jArrA0, tLensA, qLensA, rootsA0, teBufA, vBufA, visA] at houtW'; wr_omega
    have hjArrW : rootsA0 + bCap0 + bCap0 + bCap0 < 2 ^ w := by
      dsimp only [outPtr0, stkReqA0, stkBagA0, jArrA0, tLensA, qLensA] at houtW'; wr_omega
    have hstkBagW : jArrA0 + bCap0 * bCap0 < 2 ^ w := by
      dsimp only [outPtr0, stkReqA0, stkBagA0, mCap0] at houtW'; wr_omega
    have hstkReqW : stkBagA0 + inp.k < 2 ^ w := by
      dsimp only [outPtr0, stkReqA0] at houtW'; wr_omega
    have houtPtrW : stkReqA0 + inp.k < 2 ^ w := by
      dsimp only [outPtr0] at houtW'; wr_omega
    have h2nW : 2 * inp.n < 2 ^ w := by wr_omega
    have h4mW : 4 * (bCap0 * bCap0) < 2 ^ w := by wr_omega
    have h2n4mW : 2 * inp.n + 4 * (bCap0 * bCap0) < 2 ^ w := by wr_omega
    have h4bW : 4 * bCap0 < 2 ^ w := by wr_omega
    have hkmW : keptCnt0 * entryMax0 < 2 ^ w := by wr_omega
    sep_step -- bCap
    have hbCap_eq : bCap = bCap0 := hbCap
    subst hbCap_eq
    sep_step -- mCap (small: bCap0 * bCap0 = mCap0)
    sep_step -- rootsA
    have hrtA_eq : rootsA = rootsA0 := by dsimp only [rootsA0, teBufA, vBufA, visA]; wr_omega
    subst hrtA_eq
    sep_step -- jArrA
    have hjA_eq : jArrA = jArrA0 := by dsimp only [jArrA0, tLensA, qLensA, bCap0]; wr_omega
    subst hjA_eq
    sep_step -- stkBagA
    have hsbA_eq : stkBagA = stkBagA0 := by dsimp only [stkBagA0, mCap0]; wr_omega
    subst hsbA_eq
    sep_step -- stkReqA
    have hsrA_eq : stkReqA = stkReqA0 := by dsimp only [stkReqA0]; wr_omega
    subst hsrA_eq
    sep_step -- outPtr
    have hout_eq : outPtr = outPtr0 := by dsimp only [outPtr0]; wr_omega
    subst hout_eq
    sep_step -- entryMax := 2 * n + 4 * mCap
    sep_step -- entryMax := entryMax + 4 * bCap + a + 10
    have hent_eq : entryMax_1 = entryMax0 := by
      unfold entryMax0 rocMaxWitEntryLen
      have h4 : 4 * (inp.a + inp.d) * (inp.a + inp.d) = 4 * (bCap0 * bCap0) := by dsimp only [bCap0]; ring
      dsimp only [bCap0] at *; wr_omega
    subst hent_eq
    sep_step -- liftBase
    have hlb_eq : liftBase = liftStart0 := by
      dsimp only [liftStart0, keptCnt0, ckInp] at *; wr_omega
    subst hlb_eq
    have htrW : inp.endHp + 18 + 13 < 2 ^ w := by wr_omega
    let wTrInp : RocWriteTrInput :=
      ⟨inp.endHp + 18, inp.d', inp.eMax, inp.gPtr, inp.descPtrsA, inp.chOff, inp.chVal,
       inp.incEnd, rootsA0, jArrA0, stkBagA0, stkReqA0⟩
    sep_step from wTrInp -- ign := writeTrP(...)
    · let wRtInp : RocWriteRtInput :=
        ⟨inp.endHp, inp.d, inp.n, inp.m, inp.rBag, inp.incEnd, bCap0, mCap0, inp.k, outPtr0,
         liftStart0, inp.rTblPtr⟩
      have hwRtPre : RocWriteRtPre w wRtInp := by
        have htbl_pos : 1 ≤ (encodeFolioTable inp.entries).length := by
          unfold encodeFolioTable; simp
        dsimp only [RocWriteRtPre, wRtInp, outPtr0, stkReqA0, stkBagA0, jArrA0, tLensA, qLensA,
          rootsA0, teBufA, vBufA, visA] at hincW houtW' htblW ⊢
        exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, hw1⟩
      sep_step from wRtInp -- ign := writeRtP(...)
      · have htbl_cons : Assn.list inp.rTblPtr (encodeFolioTable inp.entries) =
            (inp.rTblPtr ↦ inp.entries.length) *
            Assn.list (inp.rTblPtr + 1)
              (inp.entries.flatMap fun e => e.1.encode ++ e.2.encode) :=
          Assn.list_cons _ _ _
        sep_apply htbl_cons
        sep_step -- cnt := mem[rTblPtr]
        have hcnt_eq : cnt = inp.entries.length := ‹_›
        subst hcnt_eq
        sep_apply htbl_cons.symm
        sep_step -- mem[endHp + 35] := cnt
        refine SE.ret (v := outPtr0) (EvalsTo.reg _) rfl rfl ?_
        dsimp only [argRegs, Outcome.value, rocInitTraceCtxTailSpec, Expr.size]
        refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ s1) le_rfl)
        rw [rt_pure_eq_one (⟨rfl, rfl⟩ : _ = _ ∧ outPtr0 = stkReqA0 + inp.k), one_mul]
        simp only [List.prod_cons, List.prod_nil, mul_one]
        dsimp only [ckInp, wTrInp, wRtInp, rootsA0, jArrA0, stkBagA0, stkReqA0, qLensA, tLensA,
          teBufA, vBufA, visA, bCap0, mCap0, outPtr0, liftStart0, keptCnt0, entryMax0]
        rw [mul_comm ($ _)]
        exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl))
          (Assn.credits_le_gc (by
            unfold rocInitTraceCtxTailCost rocCountKeptCost; wr_omega))

end MinorDecomp
