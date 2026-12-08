module

public import MinorDecomp.Folio.RocRootTraceTail
import MinorDecomp.Wram.FastArithHook

/-!
# Root-tracing context initialization (`RocRootTraceInit`)

This file implements and verifies `rocInitTraceCtx`, which initializes all root-tracing context
records (`rtCtx`, `trCtx`, `rtSt`, `st2`, `bfsMeta`), builds `Wram.incAssn`, counts kept root rows,
partitions scratch/output/lift buffers, and provides the block-collapse lemma back into
`Assn.block hpCore (outPtr - hpCore)` for **the rows-or-clique step of Lemma 14.1** ("Rows or a
clique", Section 14):

* `rocInitTraceCtx`, `rocInitTraceCtxSpec`, `rocInitTraceCtx_meets`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Initialize the root-tracing context records (`rtCtx`, `trCtx`, `rtSt`, `st2`, `bfsMeta`),
build `Wram.incAssn` at `endHp + 39`, count kept root rows and partition scratch/output buffers via
`tailP`, store `Vr.tbl.length` in `mem[endHp + 35]`, and return `outPtr`. -/
wram_def rocInitTraceCtx (incP tailP : ℕ) (hpCore, gPtr, endHp) {
  hp1 := mem[hpCore]
  hp2 := mem[hpCore + 1]
  a := mem[hpCore + 4]
  d := mem[hpCore + 5]
  d' := mem[hpCore + 6]
  eMax := mem[hpCore + 9]
  k := mem[hp1]
  rBag := mem[hp1 + 1]
  chOff := mem[hp1 + 9]
  chVal := mem[hp1 + 10]
  n := mem[hp1 + 12]
  m := mem[hp1 + 13]
  descPtrsA := hp2 + n + k
  rTblPtr := mem[descPtrsA + k + 1]
  incEnd := incP(gPtr, endHp + 39)
  outPtr := tailP(endHp, a, d, d', eMax, gPtr, descPtrsA, chOff, chVal, n, m, k, rBag, rTblPtr, incEnd)
  return outPtr
}

private lemma rt_free39_chunks (p : ℕ) :
    Assn.free p 39 =
      Assn.free p 18 * Assn.free (p + 18) 13 * Assn.free (p + 31) 4 *
      ((p + 35) ↦ 0) * ((p + 36) ↦ 0) * Assn.list (p + 37) [0, 0] := by
  have hf1 : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
  have hf2 : Assn.free (p + 37) 2 = Assn.list (p + 37) [0, 0] := rfl
  rw [show (39 : ℕ) = 18 + (13 + (4 + (1 + (1 + 2)))) by wr_omega,
    Assn.free_add' p 18 _, Assn.free_add' (p + 18) 13 _,
    Assn.free_add' (p + 18 + 13) 4 _, Assn.free_add' (p + 18 + 13 + 4) 1 _,
    Assn.free_add' (p + 18 + 13 + 4 + 1) 1 2, hf1, hf1]
  simp only [Nat.add_assoc]; norm_num only; rw [hf2]; ac_rfl

/-- Clean specification of `rocInitTraceCtx` using the deterministic `rocMakeRootEnv`. -/
def rocInitTraceCtxSpec (w : ℕ) (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (C_lift : ℕ × ℕ × ℕ → ℕ) :
    Spec (RocTraceTableInput C_lean C'_lean eBound C_tg T_bag) where
  pre := fun inp args =>
    let traceBud := rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift
      (inp.h, inp.X.length, inp.d) inp.G.size
    let Vr := rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0 inp.out.r.1 inp.out.r.2
    ⌜args = [inp.hpCore, inp.gPtr, inp.st.curHp] ∧ RocTraceTablePre w C_lift inp⌝ *
    Assn.list inp.gPtr inp.G.encode *
    rocPostCoreAssn eBound inp.hpCore inp.hp1 inp.hp2 inp.xPtr 1 inp.d inp.out inp.st *
    Assn.free inp.st.curHp (traceBud + inp.r) *
    $ (rocInitTraceCtxCost inp.G.n inp.G.m (encodeFolioTable Vr.tbl).length : ℤ)
  post := fun inp args outPtr =>
    let Vr := rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0 inp.out.r.1 inp.out.r.2
    let keptCnt := (Vr.tbl.filter fun e => decide (e.1.detail ≤ inp.d)).length
    let entryMax := rocMaxWitEntryLen inp.G.n inp.X.length inp.d
    let oneLift := rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
      (inp.h, inp.X.length, inp.d) inp.G.size
    let liftStart := outPtr + 2 + keptCnt * entryMax
    ⨆ (hk_le : inp.out.D.k ≤ C_lean (rowsOrCliqueM inp.h inp.X.length) * (inp.G.size + 1) +
        C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1))
      (hb_le : totalBagSize inp.out.D ≤ C_lean (rowsOrCliqueM inp.h inp.X.length) * (inp.G.size + 1) +
        C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1))
      (sc : RocRootScratch) (coreKeep : Assn),
    let renv := rocMakeRootEnv C_lift inp hk_le hb_le
    ⌜args = [inp.hpCore, inp.gPtr, inp.st.curHp] ∧
      outPtr = rocTraceOutPtr inp.st.curHp inp.G.n inp.G.m inp.X.length inp.d inp.out.D.k ∧
      liftStart + keptCnt * oneLift + inp.r ≤ renv.liftBound ∧
      RocRootWordBounds w renv ∧
      RocRootScratchValid inp.G.n inp.X.length inp.d inp.out.D.k sc ∧
      sc.s0 = Vr.tbl.length ∧
      (∀ (sc1 : RocRootScratch) (rtL : List ℕ),
        RocRootScratchValid inp.G.n inp.X.length inp.d inp.out.D.k sc1 →
        rtL.length = 4 →
        rocRootReadOnlyAssn renv * rocRootScratchAssn renv sc1 *
        Assn.list (inp.st.curHp + 31) rtL * rocCoreKeep coreKeep ≤
        Assn.list inp.gPtr inp.G.encode *
        Assn.block inp.hpCore (outPtr - inp.hpCore))⌝ *
    rocRootReadOnlyAssn renv *
    rocRootScratchAssn renv sc *
    Assn.list (inp.st.curHp + 31) [(inp.st.recs inp.out.r.1).tblPtr + 1, outPtr + 2, 0, liftStart] *
    (outPtr ↦ 0) * ((outPtr + 1) ↦ 0) *
    Assn.free (outPtr + 2) (keptCnt * entryMax) *
    Assn.free liftStart (keptCnt * oneLift + inp.r) *
    rocCoreKeep coreKeep

private lemma rt_collapse_blocks (hpCore endHp n m a d k : ℕ) (hle : hpCore ≤ endHp) :
    let bCap := a + d
    let mCap := bCap * bCap
    let incLen := n + 1 + (m + m) + (m + m)
    let brIdA := endHp + 39 + n + 1 + (m + m) + (m + m)
    let visA := brIdA + n
    let vBufA := visA + n
    let teBufA := vBufA + n
    let rootsA := teBufA + n
    let qLensA := rootsA + bCap
    let tLensA := qLensA + bCap
    let jArrA := tLensA + bCap
    let stkBagA := jArrA + mCap
    let stkReqA := stkBagA + k
    Assn.block hpCore (endHp - hpCore) *
    Assn.block endHp 18 * Assn.block (endHp + 18) 13 *
    Assn.block (endHp + 31) 4 * Assn.block (endHp + 35) 2 *
    Assn.block (endHp + 37) 2 * Assn.block (endHp + 39) incLen *
    Assn.block brIdA n * Assn.block visA n *
    Assn.block vBufA n * Assn.block teBufA n *
    Assn.block rootsA bCap * Assn.block qLensA bCap *
    Assn.block tLensA bCap * Assn.block jArrA mCap *
    Assn.block stkBagA k * Assn.block stkReqA k =
    Assn.block hpCore (rocTraceOutPtr endHp n m a d k - hpCore) := by
  intro bCap mCap incLen brIdA visA vBufA teBufA rootsA qLensA tLensA jArrA stkBagA stkReqA
  have bm : ∀ {p q s t : ℕ}, p + s = q → Assn.block p s * Assn.block q t = Assn.block p (s + t) := by
    intro p q s t h; subst h; exact (Assn.block_add p s t).symm
  have h1 : Assn.block endHp 18 * Assn.block (endHp + 18) 13 *
      Assn.block (endHp + 31) 4 * Assn.block (endHp + 35) 2 * Assn.block (endHp + 37) 2 =
      Assn.block endHp 39 := by
    rw [bm rfl, bm rfl, bm rfl, bm rfl]
  have h2 : Assn.block endHp 39 * Assn.block (endHp + 39) incLen =
      Assn.block endHp (39 + incLen) := bm rfl
  have hbr : endHp + (39 + incLen) = brIdA := by
    dsimp only [incLen, brIdA]; simp only [Nat.add_assoc]
  have h3 : Assn.block endHp (39 + incLen) * Assn.block brIdA n * Assn.block visA n *
      Assn.block vBufA n * Assn.block teBufA n *
      Assn.block rootsA bCap * Assn.block qLensA bCap * Assn.block tLensA bCap *
      Assn.block jArrA mCap * Assn.block stkBagA k * Assn.block stkReqA k =
      Assn.block endHp (39 + incLen + n + n + n + n + bCap + bCap + bCap + mCap + k + k) := by
    rw [bm hbr,
      bm (by dsimp only [visA]; rw [← Nat.add_assoc, hbr]),
      bm (by dsimp only [vBufA, visA]; rw [← Nat.add_assoc, ← Nat.add_assoc, hbr]),
      bm (by dsimp only [teBufA, vBufA, visA]; rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, hbr]),
      bm (by dsimp only [rootsA, teBufA, vBufA, visA]; simp only [← Nat.add_assoc, hbr]),
      bm (by dsimp only [qLensA, rootsA, teBufA, vBufA, visA]; simp only [← Nat.add_assoc, hbr]),
      bm (by dsimp only [tLensA, qLensA, rootsA, teBufA, vBufA, visA]; simp only [← Nat.add_assoc, hbr]),
      bm (by dsimp only [jArrA, tLensA, qLensA, rootsA, teBufA, vBufA, visA]; simp only [← Nat.add_assoc, hbr]),
      bm (by dsimp only [stkBagA, jArrA, tLensA, qLensA, rootsA, teBufA, vBufA, visA]; simp only [← Nat.add_assoc, hbr]),
      bm (by dsimp only [stkReqA, stkBagA, jArrA, tLensA, qLensA, rootsA, teBufA, vBufA, visA]; simp only [← Nat.add_assoc, hbr])]
  have htail : Assn.block endHp 18 * Assn.block (endHp + 18) 13 *
      Assn.block (endHp + 31) 4 * Assn.block (endHp + 35) 2 *
      Assn.block (endHp + 37) 2 * Assn.block (endHp + 39) incLen *
      Assn.block brIdA n * Assn.block visA n *
      Assn.block vBufA n * Assn.block teBufA n *
      Assn.block rootsA bCap * Assn.block qLensA bCap *
      Assn.block tLensA bCap * Assn.block jArrA mCap *
      Assn.block stkBagA k * Assn.block stkReqA k =
      Assn.block endHp (39 + incLen + n + n + n + n + bCap + bCap + bCap + mCap + k + k) := by
    rw [h1, h2, h3]
  simp only [mul_assoc] at htail ⊢
  rw [htail, bm (Nat.add_sub_of_le hle)]
  congr 1
  dsimp only [rocTraceOutPtr, incLen, bCap, mCap]
  rw [← Nat.sub_add_comm hle]
  simp only [Nat.add_assoc]

private lemma rt_re_all_ac (gA dpA chA bdA coreA rtA trA stA s2A bmA incA
    brA viA vbA teA roA qlA tlA jaA sbA srA : Assn) :
    (gA * incA * dpA * chA * bdA * rtA) *
    (brA * viA * vbA * teA * roA * qlA * tlA * jaA * bmA * sbA * srA * trA * s2A) *
    stA * coreA =
    gA * (dpA * chA * bdA * coreA) * rtA * trA * stA * s2A * bmA * incA *
    brA * viA * vbA * teA * roA * qlA * tlA * jaA * sbA * srA := by
  ac_rfl

private lemma rt_mk_wordBounds {w : ℕ} {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (inp : RocTraceTableInput C_lean C'_lean eBound C_tg T_bag)
    (hk_le : inp.out.D.k ≤ C_lean (rowsOrCliqueM inp.h inp.X.length) * (inp.G.size + 1) +
      C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1))
    (hb_le : totalBagSize inp.out.D ≤ C_lean (rowsOrCliqueM inp.h inp.X.length) * (inp.G.size + 1) +
      C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1))
    (hgW : inp.gPtr + inp.G.encode.length < 2 ^ w)
    (htr_lt : inp.st.curHp + rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift
      (inp.h, inp.X.length, inp.d) inp.G.size + inp.r < 2 ^ w)
    (hout_lt : rocTraceOutPtr inp.st.curHp inp.G.n inp.G.m inp.X.length inp.d inp.out.D.k < 2 ^ w)
    (hbase : inp.hp2 + inp.G.n + inp.out.D.k + inp.out.D.k + 3 ≤ inp.st.curHp)
    (hchOff : inp.out.chOff + inp.out.D.k + 1 ≤ inp.hp2)
    (hchVal : inp.out.chVal + start (childrenFun inp.out.par inp.out.r.1 inp.out.D.k) inp.out.D.k ≤ inp.hp2)
    (htrace_ge : 4 * (inp.G.n + inp.G.m) + 4 * (inp.X.length + inp.d) + 10 ≤
      rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift (inp.h, inp.X.length, inp.d) inp.G.size)
    (htblW : (inp.st.recs inp.out.r.1).tblPtr + (inp.st.recs inp.out.r.1).tbl.length < 2 ^ w)
    (hdp_lt : RocAllBagDescWordBounds w inp.out inp.st)
    (hw1 : 1 < 2 ^ w) :
    RocRootWordBounds w (rocMakeRootEnv C_lift inp hk_le hb_le) := by
  dsimp only [RocRootWordBounds, rocMakeRootEnv]
  let endHp := inp.st.curHp; let n := inp.G.n; let m := inp.G.m; let k := inp.out.D.k
  let bCap := inp.X.length + inp.d; let mCap := bCap * bCap
  let traceBud := rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift (inp.h, inp.X.length, inp.d) inp.G.size
  let brIdA := endHp + 39 + n + 1 + (m + m) + (m + m)
  let visA := brIdA + n; let vBufA := visA + n; let teBufA := vBufA + n
  let rootsA := teBufA + n; let qLensA := rootsA + bCap; let tLensA := qLensA + bCap
  let jArrA := tLensA + bCap; let stkBagA := jArrA + mCap; let stkReqA := stkBagA + k
  have hsr_lt : stkReqA + k < 2 ^ w := hout_lt
  have hsb_lt : stkBagA + k < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsr_lt
  have hja_lt : jArrA + mCap < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsb_lt
  have htl_lt : tLensA + bCap < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hja_lt
  have hql_lt : qLensA + bCap < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) htl_lt
  have hro_lt : rootsA + bCap < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hql_lt
  have hte_lt : teBufA + n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hro_lt
  have hvb_lt : vBufA + n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hte_lt
  have hvi_lt : visA + n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hvb_lt
  have hbr_lt : brIdA + n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hvi_lt
  have hbr0 : endHp + 39 ≤ brIdA :=
    le_trans (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have h39_lt : endHp + 39 < 2 ^ w := Nat.lt_of_le_of_lt (le_trans hbr0 (Nat.le_add_right _ _)) hbr_lt
  have hhp_lt : endHp < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h39_lt
  have hhp2_le : inp.hp2 ≤ endHp :=
    le_trans (le_trans (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) hbase
  have hhp2_lt : inp.hp2 < 2 ^ w := Nat.lt_of_le_of_lt hhp2_le hhp_lt
  have htr0 : traceBud < 2 ^ w := Nat.lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) htr_lt
  exact ⟨hgW,
    Nat.lt_of_le_of_lt (le_trans (Nat.le_add_right _ 3) hbase) hhp_lt,
    Nat.lt_of_le_of_lt hchOff hhp2_lt,
    Nat.lt_of_le_of_lt hchVal hhp2_lt,
    hbr_lt, hvi_lt, hvb_lt, hte_lt, hro_lt, hql_lt, htl_lt, hja_lt,
    h39_lt, hsb_lt, hsr_lt,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 18 ≤ 39) endHp) h39_lt,
    Nat.lt_of_le_of_lt (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide : 31 ≤ 39) endHp) h39_lt,
    Nat.lt_of_le_of_lt (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide : 37 ≤ 39) endHp) h39_lt,
    htr_lt,
    Nat.lt_of_le_of_lt (le_trans (le_trans (Nat.le_add_right n m) (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)))
      (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) htrace_ge)) htr0,
    Nat.lt_of_le_of_lt (le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left bCap (by decide : 0 < 4)) (by decide : 1 ≤ 10))
      (le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 10) htrace_ge)) htr0,
    htblW, hdp_lt, hw1⟩

private lemma rt_tail_fold_ac (om br vi vb te ro ql tl ja sb sr o0 o1 fr1 fr2 : Assn) :
    om * br * vi * vb * te * ro * ql * tl * ja * sb * sr * o0 * o1 * fr1 * fr2 =
    br * vi * vb * te * ro * ql * tl * ja * om * sb * sr * o0 * o1 * fr1 * fr2 := by
  ac_rfl

private lemma rt_hdr_fold_ac (p0 p1 c4 c5 c6 c9 h0 h1 h2 l0 cfg ch dp bd cr tbl : Assn) :
    p0 * p1 * c4 * c5 * c6 * c9 * h0 * h1 * h2 * l0 * (cfg * ch * dp * bd * cr) * tbl =
    dp * ch * (tbl * bd) * (p0 * p1 * (c4 * c5 * c6 * c9 * cfg) * h0 * h1 * h2 * l0 * cr) := by
  ac_rfl

private lemma rt_main_fold_ac (gA incA dpA chA bdA ckA rtA trA s0 s1
    br vi vb te ro ql tl ja om sb sr o0 o1 fr1 fr2 : Assn) :
    gA * incA * (dpA * chA * bdA * ckA) * rtA * trA * s0 * s1 *
      (br * vi * vb * te * ro * ql * tl * ja * om * sb * sr * o0 * o1 * fr1 * fr2) =
    (gA * incA * dpA * chA * bdA * rtA) *
      (br * vi * vb * te * ro * ql * tl * ja * om * sb * sr * trA * s0 * s1) *
      o0 * o1 * fr1 * fr2 * ckA := by
  ac_rfl

private lemma rt_free_trim (endHp n m a d k keptCnt entryMax oneLift traceBud r : ℕ)
    (htotal : 39 + (n + 1 + (m + m) + (m + m)) + 4 * n + 3 * (a + d) + (a + d) * (a + d) +
      2 * k + 2 + keptCnt * entryMax + keptCnt * oneLift ≤ traceBud) :
    let bCap := a + d
    let mCap := bCap * bCap
    let incLen := n + 1 + (m + m) + (m + m)
    let outPtr := rocTraceOutPtr endHp n m a d k
    let liftStart := outPtr + 2 + keptCnt * entryMax
    let tailRest : Assn :=
      Assn.list (endHp + 37) [0, 0] *
      Assn.free (endHp + 39 + incLen) n *
      Assn.free (endHp + 39 + incLen + n) n *
      Assn.free (endHp + 39 + incLen + n + n) n *
      Assn.free (endHp + 39 + incLen + n + n + n) n *
      Assn.free (endHp + 39 + incLen + n + n + n + n) bCap *
      Assn.free (endHp + 39 + incLen + n + n + n + n + bCap) bCap *
      Assn.free (endHp + 39 + incLen + n + n + n + n + bCap + bCap) bCap *
      Assn.free (endHp + 39 + incLen + n + n + n + n + bCap + bCap + bCap) mCap *
      Assn.free (endHp + 39 + incLen + n + n + n + n + bCap + bCap + bCap + mCap) k *
      Assn.free (endHp + 39 + incLen + n + n + n + n + bCap + bCap + bCap + mCap + k) k *
      (outPtr ↦ 0) * ((outPtr + 1) ↦ 0) *
      Assn.free (outPtr + 2) (keptCnt * entryMax) *
      Assn.free liftStart (keptCnt * oneLift + r)
    Assn.free endHp (traceBud + r) ≤
      Assn.free endHp 18 * Assn.free (endHp + 18) 13 * Assn.free (endHp + 31) 4 *
      ((endHp + 35) ↦ 0) * ((endHp + 36) ↦ 0) *
      Assn.free (endHp + 39) incLen *
      rocTopOp tailRest * Assn.gc := by
  intro bCap mCap incLen outPtr liftStart tailRest
  let scrLen := 4 * n + 3 * bCap + mCap + 2 * k
  let usedLen := 39 + incLen + scrLen + 2 + keptCnt * entryMax + keptCnt * oneLift
  have hsp1 : Assn.free endHp (traceBud + r) =
      Assn.free endHp (usedLen + r) *
      Assn.free (endHp + (usedLen + r)) (traceBud - usedLen) := by
    rw [show traceBud + r = (usedLen + r) + (traceBud - usedLen) by
      dsimp only [usedLen, incLen, scrLen, bCap, mCap]; wr_omega, Assn.free_add']
  rw [hsp1]
  refine Assn.mul_le_mul_of_le ?_ (Assn.noDebt_free _ _)
  apply le_of_eq
  have hf1 : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
  have hsp_tail : ∀ (p x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : ℕ),
      Assn.free p (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (x9 +
        (x10 + (x11 + (x12 + (x13 + (x14 + x15)))))))))))))) =
      Assn.free p x1 * Assn.free (p + x1) x2 * Assn.free (p + x1 + x2) x3 *
      Assn.free (p + x1 + x2 + x3) x4 * Assn.free (p + x1 + x2 + x3 + x4) x5 *
      Assn.free (p + x1 + x2 + x3 + x4 + x5) x6 *
      Assn.free (p + x1 + x2 + x3 + x4 + x5 + x6) x7 *
      Assn.free (p + x1 + x2 + x3 + x4 + x5 + x6 + x7) x8 *
      Assn.free (p + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) x9 *
      Assn.free (p + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) x10 *
      Assn.free (p + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10) x11 *
      Assn.free (p + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11) x12 *
      Assn.free (p + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12) x13 *
      Assn.free (p + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13) x14 *
      Assn.free (p + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14) x15 := by
    intro p x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
    rw [Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
      Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
      Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
    simp only [mul_assoc]
  rw [show usedLen + r = 39 + (incLen + (n + (n + (n + (n + (bCap + (bCap + (bCap +
      (mCap + (k + (k + (1 + (1 + (keptCnt * entryMax + (keptCnt * oneLift + r))))))))))))))) by
    dsimp only [usedLen, incLen, scrLen]; wr_omega]
  rw [Assn.free_add' endHp 39 _, hsp_tail (endHp + 39) incLen n n n n bCap bCap bCap mCap k k 1 1
      (keptCnt * entryMax) (keptCnt * oneLift + r)]
  rw [rt_free39_chunks endHp, hf1, hf1, rocTopOp_eq]
  have h1 : endHp + 39 + incLen + n + n + n + n + bCap + bCap + bCap + mCap + k + k = outPtr := by
    dsimp only [outPtr, rocTraceOutPtr, incLen, bCap, mCap]; wr_omega
  have h2 : outPtr + 2 + keptCnt * entryMax = liftStart := rfl
  rw [h1, show outPtr + 1 + 1 = outPtr + 2 by wr_omega, h2]
  dsimp only [tailRest]
  simp only [mul_assoc]
  congr 1; congr 1; congr 1; congr 1; congr 1
  rw [← mul_assoc (Assn.list (endHp + 37) [0, 0]), mul_comm (Assn.list (endHp + 37) [0, 0]),
    mul_assoc]

/-- Collapse the preserved core, read-only root-tracing state, scratch arrays, and `rtSt` back into
`Assn.list inp.gPtr inp.G.encode * Assn.block inp.hpCore (outPtr - inp.hpCore)`. -/
private theorem rocInitTraceCtx_collapse
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (inp : RocTraceTableInput C_lean C'_lean eBound C_tg T_bag)
    (hhp1_lo : inp.hpCore + 12 ≤ inp.hp1)
    (hhp1_bo : inp.hp1 + 16 ≤ inp.out.boPtr)
    (hoe_hp2 : inp.out.oeVal + inp.G.m ≤ inp.hp2)
    (hbase_end : inp.hp2 + inp.G.n + inp.out.D.k + inp.out.D.k + 3 ≤ inp.st.curHp)
    (hk_le : inp.out.D.k ≤ C_lean (rowsOrCliqueM inp.h inp.X.length) * (inp.G.size + 1) +
      C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1))
    (hb_le : totalBagSize inp.out.D ≤ C_lean (rowsOrCliqueM inp.h inp.X.length) * (inp.G.size + 1) +
      C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1))
    (coreRest : Assn)
    (hcoreFac : rocPostCoreAssn eBound inp.hpCore inp.hp1 inp.hp2 inp.xPtr 1 inp.d inp.out inp.st =
      (inp.hpCore ↦ inp.hp1) * ((inp.hpCore + 1) ↦ inp.hp2) *
      rocCfgAssn eBound (inp.hpCore + 2) 1 inp.h inp.X.length inp.d *
      Assn.list inp.hp1 (rocPrepHdr0 inp.out) *
      Assn.list (inp.hp1 + 5) (rocPrepHdr1 inp.out) *
      Assn.list (inp.hp1 + 12) (rocPrepHdr2 inp.G inp.xPtr inp.X) *
      Assn.adj inp.out.chOff inp.out.chVal inp.out.D.k
        (childrenFun inp.out.par inp.out.r.1 inp.out.D.k) *
      Assn.list (inp.hp2 + inp.G.n + inp.out.D.k) inp.st.descPtrs *
      Assn.list (inp.hp2 + inp.G.n + inp.out.D.k + inp.out.D.k)
        [0, inp.st.lastTblPtr, inp.st.lastTblLen] *
      ((List.finRange inp.out.D.k).map fun u : Fin inp.out.D.k =>
        rocModelBagDescAssn inp.hG inp.hXnd inp.out inp.hinv inp.hfl0 u.1 u.2).prod *
      coreRest)
    (sc1 : RocRootScratch) (rtL : List ℕ)
    (hsc1V : RocRootScratchValid inp.G.n inp.X.length inp.d inp.out.D.k sc1)
    (hrtLL : rtL.length = 4) :
    let renv := rocMakeRootEnv C_lift inp hk_le hb_le
    let coreKeep : Assn :=
      (inp.hpCore ↦ inp.hp1) * ((inp.hpCore + 1) ↦ inp.hp2) *
      rocCfgAssn eBound (inp.hpCore + 2) 1 inp.h inp.X.length inp.d *
      Assn.list inp.hp1 (rocPrepHdr0 inp.out) *
      Assn.list (inp.hp1 + 5) (rocPrepHdr1 inp.out) *
      Assn.list (inp.hp1 + 12) (rocPrepHdr2 inp.G inp.xPtr inp.X) *
      Assn.list (inp.hp2 + inp.G.n + inp.out.D.k + inp.out.D.k)
        [0, inp.st.lastTblPtr, inp.st.lastTblLen] *
      coreRest
    let outPtr := rocTraceOutPtr inp.st.curHp inp.G.n inp.G.m inp.X.length inp.d inp.out.D.k
    rocRootReadOnlyAssn renv * rocRootScratchAssn renv sc1 *
      Assn.list (inp.st.curHp + 31) rtL * rocCoreKeep coreKeep ≤
      Assn.list inp.gPtr inp.G.encode *
      Assn.block inp.hpCore (outPtr - inp.hpCore) := by
  intro renv coreKeep outPtr
  rw [rocCoreKeep_eq]
  let endHp := inp.st.curHp
  let k := inp.out.D.k
  let n := inp.G.n
  let m := inp.G.m
  let a := inp.X.length
  let d := inp.d
  let d' := rowsOrCliqueD' d inp.h
  let eMax := rocEMaxOf eBound (rowsOrCliqueM inp.h a) d'
  let bCap := a + d
  let mCap := bCap * bCap
  let incLen := n + 1 + (m + m) + (m + m)
  have hhp1_le_hp2 : inp.hp1 ≤ inp.hp2 := by
    rcases inp.out.hlayout with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; wr_omega
  have hcore_re :
      Assn.list renv.descPtrsA inp.st.descPtrs *
      Assn.adj inp.out.chOff inp.out.chVal k (childrenFun inp.out.par inp.out.r.1 k) *
      ((List.finRange k).map fun u : Fin k =>
        rocModelBagDescAssn inp.hG inp.hXnd inp.out inp.hinv inp.hfl0 u.1 u.2).prod *
      coreKeep =
      rocPostCoreAssn eBound inp.hpCore inp.hp1 inp.hp2 inp.xPtr 1 d inp.out inp.st := by
    rw [hcoreFac]; dsimp only [coreKeep, renv, rocMakeRootEnv, n, k, a]; ac_rfl
  have hcore_blk : rocPostCoreAssn eBound inp.hpCore inp.hp1 inp.hp2 inp.xPtr 1 d inp.out inp.st ≤
      Assn.block inp.hpCore (endHp - inp.hpCore) :=
    rocPostCoreAssn_to_block inp.hG inp.out hhp1_lo hhp1_bo hoe_hp2 inp.hinv
  have hinc_blk := rt_incAssn_le_block (endHp + 39) inp.hG
  have hrtCtx_blk : Assn.list endHp (rocRtCtxList d n inp.out.r.1 renv.oG renv.bG renv.eG
      renv.brIdA renv.visA renv.vBufA renv.teBufA renv.rootsA renv.qLensA renv.tLensA
      renv.jArrA renv.bfsMeta renv.stkBagA renv.stkReqA renv.trCtx) ≤ Assn.block endHp 18 :=
    Assn.list_le_block rfl
  have htrCtx_blk : Assn.list (endHp + 18) [d', eMax, sc1.trB0, sc1.trM0, inp.gPtr,
      renv.descPtrsA, inp.out.chOff, inp.out.chVal, renv.brIdA, renv.rootsA, renv.jArrA,
      renv.stkBagA, renv.stkReqA] ≤ Assn.block (endHp + 18) 13 :=
    Assn.list_le_block rfl
  have hrtSt_blk : Assn.list (endHp + 31) rtL ≤ Assn.block (endHp + 31) 4 :=
    Assn.list_le_block hrtLL
  have hst2_blk : (endHp + 35 ↦ sc1.s0) * ((endHp + 36) ↦ sc1.s1) ≤ Assn.block (endHp + 35) 2 := by
    have : (endHp + 35 ↦ sc1.s0) * ((endHp + 36) ↦ sc1.s1) =
        Assn.list (endHp + 35) [sc1.s0, sc1.s1] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one]
    rw [this]; exact Assn.list_le_block rfl
  have hbm_blk : Assn.list (endHp + 37) sc1.om ≤ Assn.block (endHp + 37) 2 :=
    Assn.list_le_block hsc1V.2.2.2.2.2.2.2.2.1
  have hbr_blk : Assn.list renv.brIdA sc1.brId ≤ Assn.block renv.brIdA n :=
    Assn.list_le_block hsc1V.1
  have hvis_blk : Assn.list renv.visA sc1.vis ≤ Assn.block renv.visA n :=
    Assn.list_le_block hsc1V.2.1
  have hvb_blk : Assn.list renv.vBufA sc1.vBuf ≤ Assn.block renv.vBufA n :=
    Assn.list_le_block hsc1V.2.2.1
  have hte_blk : Assn.list renv.teBufA sc1.teBuf ≤ Assn.block renv.teBufA n :=
    Assn.list_le_block hsc1V.2.2.2.1
  have hrt_blk : Assn.list renv.rootsA sc1.roots ≤ Assn.block renv.rootsA bCap :=
    Assn.list_le_block hsc1V.2.2.2.2.1
  have hql_blk : Assn.list renv.qLensA sc1.qLens ≤ Assn.block renv.qLensA bCap :=
    Assn.list_le_block hsc1V.2.2.2.2.2.1
  have htl_blk : Assn.list renv.tLensA sc1.tLens ≤ Assn.block renv.tLensA bCap :=
    Assn.list_le_block hsc1V.2.2.2.2.2.2.1
  have hj_blk : Assn.list renv.jArrA sc1.jArr ≤ Assn.block renv.jArrA mCap :=
    Assn.list_le_block hsc1V.2.2.2.2.2.2.2.1
  have hsb_blk : Assn.list renv.stkBagA sc1.stkBag ≤ Assn.block renv.stkBagA k :=
    Assn.list_le_block hsc1V.2.2.2.2.2.2.2.2.2.1
  have hsr_blk : Assn.list renv.stkReqA sc1.stkReq ≤ Assn.block renv.stkReqA k :=
    Assn.list_le_block hsc1V.2.2.2.2.2.2.2.2.2.2
  have hre_all :
      rocRootReadOnlyAssn renv * rocRootScratchAssn renv sc1 *
      Assn.list (endHp + 31) rtL * coreKeep =
      Assn.list inp.gPtr inp.G.encode *
      (Assn.list renv.descPtrsA inp.st.descPtrs *
       Assn.adj inp.out.chOff inp.out.chVal k (childrenFun inp.out.par inp.out.r.1 k) *
       ((List.finRange k).map fun u : Fin k =>
         rocModelBagDescAssn inp.hG inp.hXnd inp.out inp.hinv inp.hfl0 u.1 u.2).prod *
       coreKeep) *
      Assn.list endHp (rocRtCtxList d n inp.out.r.1 renv.oG renv.bG renv.eG
        renv.brIdA renv.visA renv.vBufA renv.teBufA renv.rootsA renv.qLensA renv.tLensA
        renv.jArrA renv.bfsMeta renv.stkBagA renv.stkReqA renv.trCtx) *
      Assn.list (endHp + 18) [d', eMax, sc1.trB0, sc1.trM0, inp.gPtr,
        renv.descPtrsA, inp.out.chOff, inp.out.chVal, renv.brIdA, renv.rootsA, renv.jArrA,
        renv.stkBagA, renv.stkReqA] *
      Assn.list (endHp + 31) rtL *
      ((endHp + 35 ↦ sc1.s0) * ((endHp + 36) ↦ sc1.s1)) *
      Assn.list (endHp + 37) sc1.om *
      Wram.incAssn (endHp + 39) (endHp + 39 + n + 1) (endHp + 39 + n + 1 + (m + m)) inp.G *
      Assn.list renv.brIdA sc1.brId * Assn.list renv.visA sc1.vis *
      Assn.list renv.vBufA sc1.vBuf * Assn.list renv.teBufA sc1.teBuf *
      Assn.list renv.rootsA sc1.roots * Assn.list renv.qLensA sc1.qLens *
      Assn.list renv.tLensA sc1.tLens * Assn.list renv.jArrA sc1.jArr *
      Assn.list renv.stkBagA sc1.stkBag * Assn.list renv.stkReqA sc1.stkReq := by
    unfold rocRootReadOnlyAssn rocRootScratchAssn
    dsimp only [renv, rocMakeRootEnv, d', eMax, n, m, a, d, k, endHp]
    rw [mul_assoc _ ((endHp + 35 ↦ sc1.s0)) ((endHp + 36) ↦ sc1.s1)]
    exact rt_re_all_ac _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hre_all, hcore_re]
  calc _ ≤ Assn.list inp.gPtr inp.G.encode *
        Assn.block inp.hpCore (endHp - inp.hpCore) *
        Assn.block endHp 18 * Assn.block (endHp + 18) 13 *
        Assn.block (endHp + 31) 4 * Assn.block (endHp + 35) 2 *
        Assn.block (endHp + 37) 2 * Assn.block (endHp + 39) incLen *
        Assn.block renv.brIdA n * Assn.block renv.visA n *
        Assn.block renv.vBufA n * Assn.block renv.teBufA n *
        Assn.block renv.rootsA bCap * Assn.block renv.qLensA bCap *
        Assn.block renv.tLensA bCap * Assn.block renv.jArrA mCap *
        Assn.block renv.stkBagA k * Assn.block renv.stkReqA k := by
        gcongr
    _ = Assn.list inp.gPtr inp.G.encode * Assn.block inp.hpCore (outPtr - inp.hpCore) := by
        simp only [mul_assoc]
        congr 1
        simp only [← mul_assoc]
        have hhpC_le : inp.hpCore ≤ endHp := by wr_omega
        exact rt_collapse_blocks inp.hpCore endHp n m a d k hhpC_le

set_option maxHeartbeats 600000 in
theorem rocInitTraceCtx_meets {w : ℕ} {p : Program} {f incP tailP : ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocInitTraceCtx incP tailP))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ =>
      Wram.incBuildCost x.1.n x.1.m))
    (htail : Meets w p tailP (rocInitTraceCtxTailSpec w)) :
    Meets w p f (rocInitTraceCtxSpec w C_lean C'_lean eBound C_tg T_bag C_lift) := by
  sep_enter inp with hPre
  rcases hPre with ⟨hhp_eq, hhp1_lo, hhp1_bo, hoe_hp2, hbase_end, hend_loop, hk_le, hb_le,
    hgW, hbudW⟩
  obtain ⟨Vr, hVr⟩ : ∃ V, V = rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
      inp.out.r.1 inp.out.r.2 := ⟨_, rfl⟩
  let endHp := inp.st.curHp
  let k := inp.out.D.k
  let n := inp.G.n
  let m := inp.G.m
  let a := inp.X.length
  let d := inp.d
  let d' := rowsOrCliqueD' d inp.h
  let eMax := rocEMaxOf eBound (rowsOrCliqueM inp.h a) d'
  let bCap := a + d
  let mCap := bCap * bCap
  let keptCnt := (Vr.tbl.filter fun e => decide (e.1.detail ≤ d)).length
  let entryMax := rocMaxWitEntryLen n a d
  let oneLift := rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift (inp.h, a, d) inp.G.size
  let traceBud := rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift (inp.h, a, d) inp.G.size
  let outPtr := rocTraceOutPtr endHp n m a d k
  let liftStart := outPtr + 2 + keptCnt * entryMax
  have hkept_le : keptCnt ≤ rocRowCountBound a d := by
    dsimp only [keptCnt]; rw [hVr]; exact rt_root_kept_count_le inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
  have hent_mono : entryMax ≤ rocMaxWitEntryLen inp.G.size a d := by
    unfold entryMax rocMaxWitEntryLen Graph.size; wr_omega
  have hmul_le : keptCnt * (entryMax + oneLift) ≤
      rocRowCountBound a d * (oneLift + 300 * rocMaxWitEntryLen inp.G.size a d +
        800 * inp.G.size + 800 * (a + d) + 2000) :=
    Nat.mul_le_mul hkept_le (by wr_omega)
  have hmul_dist : keptCnt * (entryMax + oneLift) = keptCnt * entryMax + keptCnt * oneLift :=
    Nat.mul_add keptCnt entryMax oneLift
  have htotal_space :
      39 + (n + 1 + (m + m) + (m + m)) + 4 * n + 3 * bCap + mCap + 2 * k + 2 +
        keptCnt * entryMax + keptCnt * oneLift ≤ traceBud := by
    have hGsz : inp.G.size = n + m := rfl
    have h4m : 4 * (a + d) * (a + d) = 4 * ((a + d) * (a + d)) := by ring
    dsimp only [a, d] at h4m
    unfold traceBud rocRootTraceBud
    dsimp only [oneLift, bCap, mCap, k, a, d] at hmul_le hmul_dist hk_le ⊢
    wr_omega
  have hliftStart_bnd : liftStart + keptCnt * oneLift + inp.r ≤ endHp + traceBud + inp.r := by
    dsimp only [liftStart, outPtr, rocTraceOutPtr, bCap, mCap, k] at htotal_space ⊢; wr_omega
  have hhp1_le_hp2 : inp.hp1 ≤ inp.hp2 := by
    rcases inp.out.hlayout with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; wr_omega
  have hlastTbl := rocModelRoot_lastTbl_eq inp.out inp.hinv inp.hfl0
  obtain ⟨coreRest, hcoreFac⟩ := rocPostCoreAssn_model_eq inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
  obtain ⟨cfgRest, hcfgFac⟩ := rt_rocCfgAssn_factor eBound (inp.hpCore + 2) 1 inp.h a d
  obtain ⟨bdRest, hbdFac⟩ := rocBagDescs_factor_rootTbl inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
  have hcore_un : rocPostCoreAssn eBound inp.hpCore inp.hp1 inp.hp2 inp.xPtr 1 d inp.out inp.st =
      (inp.hpCore ↦ inp.hp1) * ((inp.hpCore + 1) ↦ inp.hp2) *
      ((inp.hpCore + 4) ↦ a) * ((inp.hpCore + 5) ↦ d) *
      ((inp.hpCore + 6) ↦ d') * ((inp.hpCore + 9) ↦ eMax) *
      Assn.list inp.hp1 [k, inp.out.r.1, totalBagSize inp.out.D, inp.out.boPtr, inp.out.bvPtr] *
      Assn.list (inp.hp1 + 5) [inp.out.oeOff, inp.out.oeVal, inp.out.sepOff, inp.out.sepVal,
        inp.out.chOff, inp.out.chVal, inp.out.postPtr] *
      Assn.list (inp.hp1 + 12) [n, m, inp.xPtr, a] *
      Assn.list (inp.hp2 + n + k + k) [0, inp.st.lastTblPtr, inp.st.lastTblLen] *
      Assn.list (inp.st.recs inp.out.r.1).tblPtr (encodeFolioTable Vr.tbl) *
      rocTopOp (cfgRest *
        Assn.adj inp.out.chOff inp.out.chVal k (childrenFun inp.out.par inp.out.r.1 k) *
        Assn.list (inp.hp2 + n + k) inp.st.descPtrs *
        bdRest * coreRest) := by
    rw [hcoreFac, hcfgFac, hbdFac, ← hVr, rocTopOp_eq]
    unfold rocPrepHdr0 rocPrepHdr1 rocPrepHdr2
    rw [show inp.hpCore + 2 + 2 = inp.hpCore + 4 by wr_omega,
        show inp.hpCore + 2 + 3 = inp.hpCore + 5 by wr_omega,
        show inp.hpCore + 2 + 4 = inp.hpCore + 6 by wr_omega,
        show inp.hpCore + 2 + 7 = inp.hpCore + 9 by wr_omega]
    dsimp only [a, d, d', eMax, n, m, k]; ac_rfl
  let incLen := n + 1 + (m + m) + (m + m)
  let tailRest : Assn :=
    Assn.list (endHp + 37) [0, 0] *
    Assn.free (endHp + 39 + incLen) n *
    Assn.free (endHp + 39 + incLen + n) n *
    Assn.free (endHp + 39 + incLen + n + n) n *
    Assn.free (endHp + 39 + incLen + n + n + n) n *
    Assn.free (endHp + 39 + incLen + n + n + n + n) bCap *
    Assn.free (endHp + 39 + incLen + n + n + n + n + bCap) bCap *
    Assn.free (endHp + 39 + incLen + n + n + n + n + bCap + bCap) bCap *
    Assn.free (endHp + 39 + incLen + n + n + n + n + bCap + bCap + bCap) mCap *
    Assn.free (endHp + 39 + incLen + n + n + n + n + bCap + bCap + bCap + mCap) k *
    Assn.free (endHp + 39 + incLen + n + n + n + n + bCap + bCap + bCap + mCap + k) k *
    (outPtr ↦ 0) * ((outPtr + 1) ↦ 0) *
    Assn.free (outPtr + 2) (keptCnt * entryMax) *
    Assn.free liftStart (keptCnt * oneLift + inp.r)
  have hfree_trim : Assn.free endHp (traceBud + inp.r) ≤
      Assn.free endHp 18 * Assn.free (endHp + 18) 13 * Assn.free (endHp + 31) 4 *
      ((endHp + 35) ↦ 0) * ((endHp + 36) ↦ 0) *
      Assn.free (endHp + 39) incLen *
      rocTopOp tailRest * Assn.gc :=
    rt_free_trim endHp n m a d k keptCnt entryMax oneLift traceBud inp.r htotal_space
  have hincF := rocIncBuild_meets_free hinc
  sep_apply hcore_un
  sep_step -- hp1
  sep_step -- hp2
  sep_step -- a
  sep_step -- d
  sep_step -- d'
  sep_step -- eMax
  sep_step -- k
  sep_step -- rBag
  sep_step -- chOff
  sep_step -- chVal
  sep_step -- n
  sep_step -- m
  have hk_eq : k_1 = k := by rw [hk_1]; rfl
  have hrB_eq : rBag = inp.out.r.1 := by rw [hrBag]; rfl
  have hco_eq : chOff = inp.out.chOff := by rw [hchOff]; rfl
  have hcv_eq : chVal = inp.out.chVal := by rw [hchVal]; rfl
  have hn_eq : n_1 = n := by rw [hn_1]; rfl
  have hm_eq : m_1 = m := by rw [hm_1]; rfl
  subst hk_eq hrB_eq hco_eq hcv_eq hn_eq hm_eq
  sep_step -- descPtrsA
  sep_step -- rTblPtr
  have hrTbl_eq : rTblPtr = (inp.st.recs inp.out.r.1).tblPtr := by
    have hsub : descPtrsA + k + 1 - (inp.hp2 + n + k + k) = 1 := by wr_omega
    rw [hrTblPtr]; simp [hsub, hlastTbl.1]
  subst descPtrsA hrTbl_eq
  let hdrFrame : Assn :=
    (inp.hpCore ↦ inp.hp1) * ((inp.hpCore + 1) ↦ inp.hp2) *
    ((inp.hpCore + 4) ↦ a) * ((inp.hpCore + 5) ↦ d) *
    ((inp.hpCore + 6) ↦ d') * ((inp.hpCore + 9) ↦ eMax) *
    Assn.list inp.hp1 [k, inp.out.r.1, totalBagSize inp.out.D, inp.out.boPtr, inp.out.bvPtr] *
    Assn.list (inp.hp1 + 5) [inp.out.oeOff, inp.out.oeVal, inp.out.sepOff, inp.out.sepVal,
      inp.out.chOff, inp.out.chVal, inp.out.postPtr] *
    Assn.list (inp.hp1 + 12) [n, m, inp.xPtr, a] *
    Assn.list (inp.hp2 + n + k + k) [0, inp.st.lastTblPtr, inp.st.lastTblLen] *
    rocTopOp (cfgRest *
      Assn.adj inp.out.chOff inp.out.chVal k (childrenFun inp.out.par inp.out.r.1 k) *
      Assn.list (inp.hp2 + n + k) inp.st.descPtrs *
      bdRest * coreRest)
  have hhdrFr_eq :
      (inp.hpCore ↦ inp.hp1) * ((inp.hpCore + 1) ↦ inp.hp2) *
      ((inp.hpCore + 4) ↦ a) * ((inp.hpCore + 5) ↦ d) *
      ((inp.hpCore + 6) ↦ d') * ((inp.hpCore + 9) ↦ eMax) *
      Assn.list inp.hp1 [k, inp.out.r.1, totalBagSize inp.out.D, inp.out.boPtr, inp.out.bvPtr] *
      Assn.list (inp.hp1 + 5) [inp.out.oeOff, inp.out.oeVal, inp.out.sepOff, inp.out.sepVal,
        inp.out.chOff, inp.out.chVal, inp.out.postPtr] *
      Assn.list (inp.hp1 + 12) [n, m, inp.xPtr, a] *
      Assn.list (inp.hp2 + n + k + k) [0, inp.st.lastTblPtr, inp.st.lastTblLen] *
      rocTopOp (cfgRest *
        Assn.adj inp.out.chOff inp.out.chVal k (childrenFun inp.out.par inp.out.r.1 k) *
        Assn.list (inp.hp2 + n + k) inp.st.descPtrs *
        bdRest * coreRest) = rocTopOp hdrFrame := (rocTopOp_eq _).symm
  sep_apply hhdrFr_eq
  sep_apply hfree_trim
  have hg2 : inp.gPtr + 1 + 1 < 2 ^ w := by
    have hge := graph_encode_length inp.G; wr_omega
  have hinc_endW : endHp + 39 + inp.G.n + 1 + (inp.G.m + inp.G.m) + (inp.G.m + inp.G.m) < 2 ^ w := by
    dsimp only [endHp, n, m, a, d, traceBud] at htotal_space hbudW ⊢; wr_omega
  have hdW : d + 1 < 2 ^ w := by
    dsimp only [d, traceBud, rocRootTraceBud] at hbudW ⊢; wr_omega
  have hw1 : 1 < 2 ^ w := by
    dsimp only [traceBud, rocRootTraceBud] at hbudW ⊢; wr_omega
  have hG : inp.G.IsValid := inp.hG
  clear hcore_un hfree_trim hhdrFr_eq hinc hmul_le hmul_dist
  sep_step from inp.G -- incEnd := incP(gPtr, endHp + 39)
  · subst incEnd
    clear hincF
    have hlab_vr : ∀ e ∈ Vr.tbl, e.1.labels.length = e.1.graph.n := by
      intro e he
      have hroot_fol := rocModelRoot_folio_rows inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
      have hmem : e.1 ∈ (rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
          inp.out.r.1 inp.out.r.2).tbl.map Prod.fst :=
        List.mem_map.mpr ⟨e, by rw [← hVr]; exact he, rfl⟩
      exact (hroot_fol.1 e.1 hmem).1.2.1
    have htbl_end_lt : (inp.st.recs inp.out.r.1).tblPtr + (encodeFolioTable Vr.tbl).length < 2 ^ w := by
      have h1 := rt_root_tbl_end_le_curHp inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
      rw [← hVr] at h1; dsimp only [endHp] at *; wr_omega
    let renv := rocMakeRootEnv C_lift inp hk_le hb_le
    let tailInp : RocInitTailInput :=
      ⟨Vr.tbl, endHp, a, d, d', eMax, inp.gPtr, inp.hp2 + n + k, inp.out.chOff, inp.out.chVal,
       n, m, k, inp.out.r.1, (inp.st.recs inp.out.r.1).tblPtr, renv.brIdA⟩
    have hTailPre : RocInitTailPre w tailInp := by
      have hentW : entryMax < 2 ^ w := by
        have hGsz : inp.G.size = n + m := rfl
        unfold entryMax rocMaxWitEntryLen
        dsimp only [rocRootTraceBud] at hbudW
        dsimp only [n, m, a, d] at hGsz hbudW ⊢; wr_omega
      dsimp only [RocInitTailPre, tailInp, renv, rocMakeRootEnv]
      refine ⟨hlab_vr, htbl_end_lt, by dsimp only [endHp, n, m] at hinc_endW ⊢; wr_omega,
        by dsimp only [outPtr, rocTraceOutPtr, liftStart, bCap, mCap, k, n, m, a, d, keptCnt,
          entryMax, endHp, traceBud] at hliftStart_bnd hbudW ⊢; wr_omega, hentW, hdW, hw1⟩
    sep_step from tailInp -- outPtr := tailP(...)
    · have houtPtr_reg : outPtr_1 = outPtr := by
        have h : outPtr_1 = tailInp.incEnd + tailInp.n + tailInp.n + tailInp.n + tailInp.n +
            (tailInp.a + tailInp.d) + (tailInp.a + tailInp.d) + (tailInp.a + tailInp.d) +
            (tailInp.a + tailInp.d) * (tailInp.a + tailInp.d) + tailInp.k + tailInp.k := by
          assumption
        dsimp only [tailInp, renv, rocMakeRootEnv, outPtr, rocTraceOutPtr, bCap, mCap, k, n, m, a, d] at h ⊢
        wr_omega
      subst houtPtr_reg
      let sc : RocRootScratch :=
        ⟨List.replicate n 0, List.replicate n 0, List.replicate n 0, List.replicate n 0,
         List.replicate bCap 0, List.replicate bCap 0, List.replicate bCap 0,
         List.replicate mCap 0, [0, 0], List.replicate k 0, List.replicate k 0,
         0, 0, Vr.tbl.length, s1⟩
      let coreKeep : Assn :=
        (inp.hpCore ↦ inp.hp1) * ((inp.hpCore + 1) ↦ inp.hp2) *
        rocCfgAssn eBound (inp.hpCore + 2) 1 inp.h a d *
        Assn.list inp.hp1 (rocPrepHdr0 inp.out) *
        Assn.list (inp.hp1 + 5) (rocPrepHdr1 inp.out) *
        Assn.list (inp.hp1 + 12) (rocPrepHdr2 inp.G inp.xPtr inp.X) *
        Assn.list (inp.hp2 + n + k + k) [0, inp.st.lastTblPtr, inp.st.lastTblLen] *
        coreRest
      have hScV : RocRootScratchValid n a d k sc := by
        refine ⟨by simp [sc], by simp [sc], by simp [sc], by simp [sc], by simp [sc, bCap],
          by simp [sc, bCap], by simp [sc, bCap], by simp [sc, mCap, bCap], rfl,
          by simp [sc], by simp [sc]⟩
      have hWB : RocRootWordBounds w renv := by
        have htr_lt : endHp + traceBud + inp.r < 2 ^ w := hbudW
        have houtPtr_lt : outPtr < 2 ^ w := by
          dsimp only [liftStart] at hliftStart_bnd; wr_omega
        have hhp2_lt : inp.hp2 < 2 ^ w := by
          dsimp only [endHp] at htr_lt; wr_omega
        have hch_off : inp.out.chOff + inp.out.D.k + 1 ≤ inp.hp2 := by
          rcases inp.out.hlayout with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; wr_omega
        have hch_val : inp.out.chVal + start (childrenFun inp.out.par inp.out.r.1 inp.out.D.k) inp.out.D.k ≤ inp.hp2 := by
          rcases inp.out.hlayout with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
          have hsum := sum_childrenFun_length_le inp.out
          have hstart_eq : start (childrenFun inp.out.par inp.out.r.1 inp.out.D.k) inp.out.D.k =
              ((List.range inp.out.D.k).map fun u => (childrenFun inp.out.par inp.out.r.1 inp.out.D.k u).length).sum := rfl
          have hk_pos : 0 < inp.out.D.k := Fin.pos inp.out.r
          wr_omega
        have hdp_lt : RocAllBagDescWordBounds w inp.out inp.st := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · rcases inp.out.hlayout with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; wr_omega
          · wr_omega
          · dsimp only [endHp] at htr_lt; wr_omega
          · intro u hu
            have h1 := rt_descPtr_add13_le_curHp inp.out inp.hinv inp.hfl0 hu
            dsimp only [endHp] at *; wr_omega
        have htblW : (inp.st.recs inp.out.r.1).tblPtr + (inp.st.recs inp.out.r.1).tbl.length < 2 ^ w := by
          rw [← show encodeFolioTable Vr.tbl = (inp.st.recs inp.out.r.1).tbl by
            rw [hVr]; exact rocModelBagView_tbl_encode inp.hG inp.hXnd inp.out inp.hinv
              inp.hfl0 inp.out.r.2]
          exact htbl_end_lt
        have htrace_ge : 4 * (n + m) + 4 * bCap + 10 ≤ traceBud := by
          have hGsz : inp.G.size = n + m := rfl
          unfold traceBud rocRootTraceBud
          dsimp only [bCap, a, d] at ⊢; wr_omega
        exact rt_mk_wordBounds inp hk_le hb_le hgW htr_lt houtPtr_lt hbase_end hch_off hch_val
          htrace_ge htblW hdp_lt hw1
      have hcollapse : ∀ (sc1 : RocRootScratch) (rtL : List ℕ),
          RocRootScratchValid n a d k sc1 → rtL.length = 4 →
          rocRootReadOnlyAssn renv * rocRootScratchAssn renv sc1 *
          Assn.list (endHp + 31) rtL * rocCoreKeep coreKeep ≤
          Assn.list inp.gPtr inp.G.encode *
          Assn.block inp.hpCore (outPtr - inp.hpCore) :=
        fun sc1 rtL hsc1V hrtLL =>
          rocInitTraceCtx_collapse inp hhp1_lo hhp1_bo hoe_hp2 hbase_end hk_le hb_le
            coreRest hcoreFac sc1 rtL hsc1V hrtLL
      have htail_fold :
          rocTopOp tailRest =
          Assn.list renv.brIdA sc.brId * Assn.list renv.visA sc.vis *
          Assn.list renv.vBufA sc.vBuf * Assn.list renv.teBufA sc.teBuf *
          Assn.list renv.rootsA sc.roots * Assn.list renv.qLensA sc.qLens *
          Assn.list renv.tLensA sc.tLens * Assn.list renv.jArrA sc.jArr *
          Assn.list renv.bfsMeta sc.om * Assn.list renv.stkBagA sc.stkBag *
          Assn.list renv.stkReqA sc.stkReq *
          (outPtr ↦ 0) * ((outPtr + 1) ↦ 0) *
          Assn.free (outPtr + 2) (keptCnt * entryMax) *
          Assn.free liftStart (keptCnt * oneLift + inp.r) := by
        rw [rocTopOp_eq]
        have hbrE : endHp + 39 + incLen = renv.brIdA := by
          dsimp only [renv, rocMakeRootEnv, incLen, endHp, n, m]; wr_omega
        dsimp only [tailRest]
        rw [hbrE]
        change Assn.list renv.bfsMeta sc.om *
          Assn.list renv.brIdA sc.brId * Assn.list renv.visA sc.vis *
          Assn.list renv.vBufA sc.vBuf * Assn.list renv.teBufA sc.teBuf *
          Assn.list renv.rootsA sc.roots * Assn.list renv.qLensA sc.qLens *
          Assn.list renv.tLensA sc.tLens * Assn.list renv.jArrA sc.jArr *
          Assn.list renv.stkBagA sc.stkBag * Assn.list renv.stkReqA sc.stkReq *
          (outPtr ↦ 0) * ((outPtr + 1) ↦ 0) *
          Assn.free (outPtr + 2) (keptCnt * entryMax) *
          Assn.free liftStart (keptCnt * oneLift + inp.r) = _
        exact rt_tail_fold_ac _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have hhdr_fold :
          rocTopOp hdrFrame *
          Assn.list (inp.st.recs inp.out.r.1).tblPtr (encodeFolioTable Vr.tbl) =
          Assn.list renv.descPtrsA inp.st.descPtrs *
          Assn.adj inp.out.chOff inp.out.chVal k (childrenFun inp.out.par inp.out.r.1 k) *
          ((List.finRange k).map fun u : Fin k =>
            rocModelBagDescAssn inp.hG inp.hXnd inp.out inp.hinv inp.hfl0 u.1 u.2).prod *
          rocCoreKeep coreKeep := by
        rw [rocTopOp_eq, rocCoreKeep_eq]
        dsimp only [hdrFrame]
        rw [rocTopOp_eq]
        have hcfg' : ((inp.hpCore + 4) ↦ a) * ((inp.hpCore + 5) ↦ d) *
            ((inp.hpCore + 6) ↦ d') * ((inp.hpCore + 9) ↦ eMax) * cfgRest =
            rocCfgAssn eBound (inp.hpCore + 2) 1 inp.h a d := by
          rw [hcfgFac]
        have hbd' : Assn.list (inp.st.recs inp.out.r.1).tblPtr (encodeFolioTable Vr.tbl) * bdRest =
            ((List.finRange k).map fun u : Fin k =>
              rocModelBagDescAssn inp.hG inp.hXnd inp.out inp.hinv inp.hfl0 u.1 u.2).prod := by
          rw [hbdFac, ← hVr]
        dsimp only [coreKeep]
        unfold rocPrepHdr0 rocPrepHdr1 rocPrepHdr2
        rw [← hcfg', ← hbd']
        dsimp only [renv, rocMakeRootEnv, n, m, a, d, k]
        exact rt_hdr_fold_ac _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have hmain_fold :
          Assn.list inp.gPtr inp.G.encode *
          Wram.incAssn (endHp + 39) (endHp + 39 + n + 1) (endHp + 39 + n + 1 + (m + m)) inp.G *
          rocTopOp hdrFrame *
          Assn.list (inp.st.recs inp.out.r.1).tblPtr (encodeFolioTable Vr.tbl) *
          Assn.list endHp (rocRtCtxList d n inp.out.r.1 renv.oG renv.bG renv.eG
            renv.brIdA renv.visA renv.vBufA renv.teBufA renv.rootsA renv.qLensA renv.tLensA
            renv.jArrA renv.bfsMeta renv.stkBagA renv.stkReqA renv.trCtx) *
          Assn.list (endHp + 18) [d', eMax, 0, 0, inp.gPtr, renv.descPtrsA,
            inp.out.chOff, inp.out.chVal, renv.brIdA, renv.rootsA, renv.jArrA,
            renv.stkBagA, renv.stkReqA] *
          ((endHp + 35) ↦ Vr.tbl.length) * ((endHp + 36) ↦ s1) *
          rocTopOp tailRest =
          rocRootReadOnlyAssn renv * rocRootScratchAssn renv sc *
          (outPtr ↦ 0) * ((outPtr + 1) ↦ 0) *
          Assn.free (outPtr + 2) (keptCnt * entryMax) *
          Assn.free liftStart (keptCnt * oneLift + inp.r) *
          rocCoreKeep coreKeep := by
        have hro_eq : rocRootReadOnlyAssn renv =
            Assn.list inp.gPtr inp.G.encode *
            Wram.incAssn (endHp + 39) (endHp + 39 + n + 1) (endHp + 39 + n + 1 + (m + m)) inp.G *
            Assn.list renv.descPtrsA inp.st.descPtrs *
            Assn.adj inp.out.chOff inp.out.chVal k (childrenFun inp.out.par inp.out.r.1 k) *
            ((List.finRange k).map fun u : Fin k =>
              rocModelBagDescAssn inp.hG inp.hXnd inp.out inp.hinv inp.hfl0 u.1 u.2).prod *
            Assn.list endHp (rocRtCtxList d n inp.out.r.1 renv.oG renv.bG renv.eG
              renv.brIdA renv.visA renv.vBufA renv.teBufA renv.rootsA renv.qLensA renv.tLensA
              renv.jArrA renv.bfsMeta renv.stkBagA renv.stkReqA renv.trCtx) := rfl
        have hsc_eq : rocRootScratchAssn renv sc =
            Assn.list renv.brIdA sc.brId * Assn.list renv.visA sc.vis *
            Assn.list renv.vBufA sc.vBuf * Assn.list renv.teBufA sc.teBuf *
            Assn.list renv.rootsA sc.roots * Assn.list renv.qLensA sc.qLens *
            Assn.list renv.tLensA sc.tLens * Assn.list renv.jArrA sc.jArr *
            Assn.list renv.bfsMeta sc.om * Assn.list renv.stkBagA sc.stkBag *
            Assn.list renv.stkReqA sc.stkReq *
            Assn.list (endHp + 18) [d', eMax, 0, 0, inp.gPtr, renv.descPtrsA,
              inp.out.chOff, inp.out.chVal, renv.brIdA, renv.rootsA, renv.jArrA,
              renv.stkBagA, renv.stkReqA] *
            ((endHp + 35) ↦ Vr.tbl.length) * ((endHp + 36) ↦ s1) := rfl
        rw [hro_eq, hsc_eq, htail_fold,
          mul_assoc (Assn.list inp.gPtr inp.G.encode *
            Wram.incAssn (endHp + 39) (endHp + 39 + n + 1) (endHp + 39 + n + 1 + (m + m)) inp.G)
            (rocTopOp hdrFrame), hhdr_fold]
        exact rt_main_fold_ac _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      refine SE.ret (v := outPtr) (EvalsTo.reg _) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocInitTraceCtxSpec, Expr.size]
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (le_iSup_of_le hk_le (le_iSup_of_le hb_le (le_iSup_of_le sc (le_iSup_of_le coreKeep le_rfl))))
        le_rfl)
      have hpure : [inp.hpCore, inp.gPtr, inp.st.curHp] = [inp.hpCore, inp.gPtr, inp.st.curHp] ∧
          outPtr = rocTraceOutPtr inp.st.curHp inp.G.n inp.G.m inp.X.length inp.d inp.out.D.k ∧
          liftStart + keptCnt * oneLift + inp.r ≤ renv.liftBound ∧
          RocRootWordBounds w renv ∧
          RocRootScratchValid inp.G.n inp.X.length inp.d inp.out.D.k sc ∧
          sc.s0 = (rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
            inp.out.r.1 inp.out.r.2).tbl.length ∧
          (∀ (sc1 : RocRootScratch) (rtL : List ℕ),
            RocRootScratchValid inp.G.n inp.X.length inp.d inp.out.D.k sc1 → rtL.length = 4 →
            rocRootReadOnlyAssn renv * rocRootScratchAssn renv sc1 *
            Assn.list (inp.st.curHp + 31) rtL * rocCoreKeep coreKeep ≤
            Assn.list inp.gPtr inp.G.encode *
            Assn.block inp.hpCore (outPtr - inp.hpCore)) :=
        ⟨rfl, rfl, hliftStart_bnd, hWB, hScV, by rw [← hVr], hcollapse⟩
      rw [← hVr]
      rw [rt_pure_eq_one (by simpa only [← hVr] using hpure), one_mul]
      have hre_post :
          rocRootReadOnlyAssn renv * rocRootScratchAssn renv sc *
          Assn.list (endHp + 31) [(inp.st.recs inp.out.r.1).tblPtr + 1, outPtr + 2, 0, liftStart] *
          (outPtr ↦ 0) * ((outPtr + 1) ↦ 0) *
          Assn.free (outPtr + 2) (keptCnt * entryMax) *
          Assn.free liftStart (keptCnt * oneLift + inp.r) *
          rocCoreKeep coreKeep =
          (rocRootReadOnlyAssn renv * rocRootScratchAssn renv sc *
           (outPtr ↦ 0) * ((outPtr + 1) ↦ 0) *
           Assn.free (outPtr + 2) (keptCnt * entryMax) *
           Assn.free liftStart (keptCnt * oneLift + inp.r) *
           rocCoreKeep coreKeep) *
          Assn.list (endHp + 31) [(inp.st.recs inp.out.r.1).tblPtr + 1, outPtr + 2, 0, liftStart] := by
        ac_rfl
      rw [hre_post, ← hmain_fold]
      simp only [List.prod_cons, List.prod_nil, mul_one]
      dsimp only [tailInp]
      have hrtCtx_eq :
          rocRtCtxList d n inp.out.r.1 (endHp + 39) (endHp + 39 + n + 1)
            (endHp + 39 + n + 1 + (m + m)) renv.brIdA (renv.brIdA + n) (renv.brIdA + n + n)
            (renv.brIdA + n + n + n) (renv.brIdA + n + n + n + n)
            (renv.brIdA + n + n + n + n + (a + d))
            (renv.brIdA + n + n + n + n + (a + d) + (a + d))
            (renv.brIdA + n + n + n + n + (a + d) + (a + d) + (a + d))
            (endHp + 37)
            (renv.brIdA + n + n + n + n + (a + d) + (a + d) + (a + d) + (a + d) * (a + d))
            (renv.brIdA + n + n + n + n + (a + d) + (a + d) + (a + d) + (a + d) * (a + d) + k)
            (endHp + 18) =
          rocRtCtxList d n inp.out.r.1 renv.oG renv.bG renv.eG renv.brIdA renv.visA renv.vBufA
            renv.teBufA renv.rootsA renv.qLensA renv.tLensA renv.jArrA renv.bfsMeta renv.stkBagA
            renv.stkReqA renv.trCtx := rfl
      have htrCtx_eq :
          [d', eMax, 0, 0, inp.gPtr, inp.hp2 + n + k, inp.out.chOff, inp.out.chVal, renv.brIdA,
            renv.brIdA + n + n + n + n,
            renv.brIdA + n + n + n + n + (a + d) + (a + d) + (a + d),
            renv.brIdA + n + n + n + n + (a + d) + (a + d) + (a + d) + (a + d) * (a + d),
            renv.brIdA + n + n + n + n + (a + d) + (a + d) + (a + d) + (a + d) * (a + d) + k] =
          [d', eMax, 0, 0, inp.gPtr, renv.descPtrsA, inp.out.chOff, inp.out.chVal, renv.brIdA,
            renv.rootsA, renv.jArrA, renv.stkBagA, renv.stkReqA] := rfl
      have hrt31_eq :
          [(inp.st.recs inp.out.r.1).tblPtr + 1,
            renv.brIdA + n + n + n + n + (a + d) + (a + d) + (a + d) + (a + d) * (a + d) + k + k + 2,
            0,
            renv.brIdA + n + n + n + n + (a + d) + (a + d) + (a + d) + (a + d) * (a + d) + k + k + 2 +
              (Vr.tbl.filter fun e => decide (e.1.detail ≤ d)).length * rocMaxWitEntryLen n a d] =
          [(inp.st.recs inp.out.r.1).tblPtr + 1, outPtr + 2, 0, liftStart] := rfl
      have hinc_eq :
          Wram.incAssn (inp.st.curHp + 39) (inp.st.curHp + 39 + inp.G.n + 1)
            (inp.st.curHp + 39 + inp.G.n + 1 + (inp.G.m + inp.G.m)) inp.G =
          Wram.incAssn (endHp + 39) (endHp + 39 + n + 1)
            (endHp + 39 + n + 1 + (m + m)) inp.G := rfl
      rw [hrtCtx_eq, htrCtx_eq, hrt31_eq, hinc_eq]
      rw [mul_comm ($ _)]
      exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl))
        (Assn.credits_le_gc (by
          unfold rocInitTraceCtxCost Wram.incBuildCost rocInitTraceCtxTailCost; wr_omega))

end MinorDecomp
