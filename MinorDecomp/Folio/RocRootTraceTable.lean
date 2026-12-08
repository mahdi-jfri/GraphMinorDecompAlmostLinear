module

public import MinorDecomp.Folio.RocRootTraceInit
import MinorDecomp.Wram.FastArithHook

/-!
# Root-table tracing driver (`RocRootTraceTable`)

This file implements and verifies `rocTraceRootTable`, which calls `rocInitTraceCtx`, loops over
every entry `(R, W_J)` of the root bag's saved model-mode table `V_r.tbl` via
`rocTraceOneRootEntry`, filters to entries with `R.detail ≤ d`, writes `0 :: encodeFolioTable entries`
at `outPtr` with header `[outPtr, outLen]` at `mem[hp..hp+1]`, collapses all scratch memory into
blocks, and proves `IsFolioTable G X hXnd d entries` for **the rows-or-clique step of Lemma 14.1**
("Rows or a clique", Section 14):

* `rocTraceRootTable`, `rocTraceRootTableSpec`, `rocTraceRootTable_meets`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Trace every kept root row in `V_r.tbl` into a complete encoded folio table at `outPtr`,
write `[outPtr, outLen]` to `mem[hp..hp+1]`, collapse scratch memory and the lift arena into
blocks, and return `finalHp`. -/
wram_def rocTraceRootTable (initP oneEntryP : ℕ) (hpCore, gPtr, endHp, hp) {
  outPtr := initP(hpCore, gPtr, endHp)
  cnt := mem[endHp + 35]
  for i in 0 .. cnt {
    ign := oneEntryP(endHp, endHp + 31, endHp + 35)
  }
  outCur := mem[endHp + 32]
  outCnt := mem[endHp + 33]
  finalHp := mem[endHp + 34]
  mem[outPtr] := 0
  mem[outPtr + 1] := outCnt
  mem[hp] := outPtr
  mem[hp + 1] := outCur - outPtr
  return finalHp
}

def rocTraceRootTableSpec (w : ℕ) (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (C_lift : ℕ × ℕ × ℕ → ℕ) :
    Spec (RocTraceTableInput C_lean C'_lean eBound C_tg T_bag) where
  pre := fun inp args =>
    let traceBud := rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift
      (inp.h, inp.X.length, inp.d) inp.G.size
    ⌜args = [inp.hpCore, inp.gPtr, inp.st.curHp, inp.hp] ∧ RocTraceTablePre w C_lift inp⌝ *
    Assn.list inp.gPtr inp.G.encode *
    (inp.hp ↦ 0) * ((inp.hp + 1) ↦ 0) *
    rocPostCoreAssn eBound inp.hpCore inp.hp1 inp.hp2 inp.xPtr 1 inp.d inp.out inp.st *
    Assn.free inp.st.curHp (traceBud + inp.r) *
    $ (traceBud : ℤ)
  post := fun inp args finalHp =>
    let traceBud := rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift
      (inp.h, inp.X.length, inp.d) inp.G.size
    ⨆ (outPtr : ℕ) (entries : List (ConcreteRow × RowWitness)),
    let out := 0 :: encodeFolioTable entries
    ⌜args = [inp.hpCore, inp.gPtr, inp.st.curHp, inp.hp] ∧
      inp.hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ finalHp ∧
      finalHp ≤ inp.st.curHp + traceBud ∧
      IsFolioTable inp.G inp.X inp.hXnd inp.d entries⌝ *
    Assn.list inp.gPtr inp.G.encode *
    (inp.hp ↦ outPtr) * ((inp.hp + 1) ↦ out.length) *
    Assn.block (inp.hp + 2) (outPtr - (inp.hp + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (finalHp - (outPtr + out.length)) *
    Assn.free finalHp inp.r

/-- Loop state carried across iterations `0 .. Vr.tbl.length` of `rocTraceRootTable`. -/
private structure RocTableLoopSt where
  sc : RocRootScratch
  outEnt : List (ConcreteRow × RowWitness)
  liftCur : ℕ

/-- Bundled spatial state of the `rocTraceRootTable` loop so `sep_for` matches `ls : RocTableLoopSt`
directly in a single atom. -/
private def rocTableLoopStateAssn
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (renv : RocRootTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift)
    (endHp outPtr liftStart keptCnt entryMax oneLift r rowPtrI keptI : ℕ)
    (ls : RocTableLoopSt) : Assn :=
  let outFlat := ls.outEnt.flatMap fun e => e.1.encode ++ e.2.encode
  rocRootScratchAssn renv ls.sc *
  Assn.list (endHp + 31) [rowPtrI, outPtr + 2 + outFlat.length, keptI, ls.liftCur] *
  Assn.list (outPtr + 2) outFlat *
  Assn.free (outPtr + 2 + outFlat.length) (keptCnt * entryMax - outFlat.length) *
  Assn.block liftStart (ls.liftCur - liftStart) *
  Assn.free ls.liftCur ((keptCnt - keptI) * oneLift + r)

/-- Bundled loop invariant predicate for `rocTraceRootTable` so `sep_for` treats it as one atom. -/
private def RocTableLoopInv
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (inp : RocTraceTableInput C_lean C'_lean eBound C_tg T_bag)
    (tbl : List (ConcreteRow × RowWitness))
    (liftStart keptCnt entryMax oneLift liftBound : ℕ)
    (i : ℕ) (ls : RocTableLoopSt) : Prop :=
  let keptI := ((tbl.take i).filter fun e => decide (e.1.detail ≤ inp.d)).length
  let outFlat := ls.outEnt.flatMap fun e => e.1.encode ++ e.2.encode
  i ≤ tbl.length ∧
  RocRootScratchValid inp.G.n inp.X.length inp.d inp.out.D.k ls.sc ∧
  ls.outEnt.length = keptI ∧
  ls.outEnt.map Prod.fst =
    ((tbl.take i).filter fun e => decide (e.1.detail ≤ inp.d)).map Prod.fst ∧
  (∀ x ∈ ls.outEnt, x.2.IsValid inp.G inp.X x.1) ∧
  outFlat.length ≤ keptI * entryMax ∧
  liftStart ≤ ls.liftCur ∧
  ls.liftCur + (keptCnt - keptI) * oneLift + inp.r ≤ liftBound

private lemma rocTable_folio_of_filtered
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (inp : RocTraceTableInput C_lean C'_lean eBound C_tg T_bag)
    {outEnt : List (ConcreteRow × RowWitness)}
    (houtMap : outEnt.map Prod.fst =
      ((rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0 inp.out.r.1 inp.out.r.2).tbl.filter
        fun e => decide (e.1.detail ≤ inp.d)).map Prod.fst)
    (houtVal : ∀ x ∈ outEnt, x.2.IsValid inp.G inp.X x.1) :
    IsFolioTable inp.G inp.X inp.hXnd inp.d outEnt := by
  have hroot_fol := rocModelRoot_folio_rows inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
  have hfilt := hroot_fol.filter_detail_le (d := inp.d) (le_max_left inp.d inp.h)
  have hrows_eq : outEnt.map Prod.fst =
      ((rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
        inp.out.r.1 inp.out.r.2).tbl.map Prod.fst).filter fun R => decide (R.detail ≤ inp.d) := by
    rw [houtMap, List.filter_map]; simp [Function.comp_def]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have hmem : e.1 ∈ outEnt.map Prod.fst := List.mem_map.mpr ⟨e, he, rfl⟩
    rw [hrows_eq] at hmem
    obtain ⟨hv, hdet, _⟩ := hfilt.1 e.1 hmem
    exact ⟨hv, hdet, houtVal e he⟩
  · intro i hi j hj hij hRi hRj
    have hi' : i < (((rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
        inp.out.r.1 inp.out.r.2).tbl.map Prod.fst).filter fun R => decide (R.detail ≤ inp.d)).length := by
      rw [← hrows_eq, List.length_map]; exact hi
    have hj' : j < (((rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
        inp.out.r.1 inp.out.r.2).tbl.map Prod.fst).filter fun R => decide (R.detail ≤ inp.d)).length := by
      rw [← hrows_eq, List.length_map]; exact hj
    have h1 := hfilt.2.1 i hi' j hj' hij
    have hgi : (((rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
        inp.out.r.1 inp.out.r.2).tbl.map Prod.fst).filter fun R => decide (R.detail ≤ inp.d))[i]'hi' =
        (outEnt[i]'hi).1 := by
      have h := congrArg (fun L => L.getD i ⟨⟨0, []⟩, []⟩) hrows_eq
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi),
        List.getElem_map, List.getD_eq_getElem _ _ hi'] at h
      exact h.symm
    have hgj : (((rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
        inp.out.r.1 inp.out.r.2).tbl.map Prod.fst).filter fun R => decide (R.detail ≤ inp.d))[j]'hj' =
        (outEnt[j]'hj).1 := by
      have h := congrArg (fun L => L.getD j ⟨⟨0, []⟩, []⟩) hrows_eq
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj),
        List.getElem_map, List.getD_eq_getElem _ _ hj'] at h
      exact h.symm
    intro hq
    apply h1 (by rwa [hgi]) (by rwa [hgj])
    simpa only [hgi, hgj] using hq
  · intro c hc
    obtain ⟨R', hR'mem, hR'val, hR'q⟩ := hfilt.2.2 c hc
    rw [← hrows_eq] at hR'mem
    obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hR'mem
    exact ⟨e, he_mem, hR'val, hR'q⟩

set_option maxHeartbeats 600000 in
theorem rocTraceRootTable_meets {w : ℕ} {p : Program} {f initP oneEntryP : ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocTraceRootTable initP oneEntryP))
    (hinit : Meets w p initP
      (rocInitTraceCtxSpec w C_lean C'_lean eBound C_tg T_bag C_lift))
    (hone : Meets w p oneEntryP
      (rocTraceOneRootEntrySpec w C_lean C'_lean eBound C_tg T_bag C_lift)) :
    Meets w p f (rocTraceRootTableSpec w C_lean C'_lean eBound C_tg T_bag C_lift) := by
  sep_enter inp with hPre
  obtain ⟨Vr, hVr⟩ : ∃ V, V = rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
      inp.out.r.1 inp.out.r.2 := ⟨_, rfl⟩
  rcases hPre with ⟨hhp_eq, hhp1_lo, hhp1_bo, hoe_hp2, hbase_end, hend_loop, hk_le0, hb_le0,
    hgW, hbudW⟩
  let endHp := inp.st.curHp
  let keptCnt := (Vr.tbl.filter fun e => decide (e.1.detail ≤ inp.d)).length
  let entryMax := rocMaxWitEntryLen inp.G.n inp.X.length inp.d
  let oneLift := rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
    (inp.h, inp.X.length, inp.d) inp.G.size
  let traceBud := rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift
    (inp.h, inp.X.length, inp.d) inp.G.size
  let outPtr := rocTraceOutPtr endHp inp.G.n inp.G.m inp.X.length inp.d inp.out.D.k
  let liftStart := outPtr + 2 + keptCnt * entryMax
  sep_step from inp -- outPtr := initP(...)
  · have houtPtr_eq : outPtr_1 = outPtr := ‹_›
    subst houtPtr_eq
    let renv := rocMakeRootEnv C_lift inp hk_le hb_le
    have hliftStart_bnd : liftStart + keptCnt * oneLift + inp.r ≤ renv.liftBound := by
      have h : rocTraceOutPtr inp.st.curHp inp.G.n inp.G.m inp.X.length inp.d inp.out.D.k + 2 +
          ((rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0 inp.out.r.1 inp.out.r.2).tbl.filter
            fun e => decide (e.1.detail ≤ inp.d)).length *
            rocMaxWitEntryLen inp.G.n inp.X.length inp.d +
          ((rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0 inp.out.r.1 inp.out.r.2).tbl.filter
            fun e => decide (e.1.detail ≤ inp.d)).length *
            rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
              (inp.h, inp.X.length, inp.d) inp.G.size + inp.r ≤
          (rocMakeRootEnv C_lift inp hk_le hb_le).liftBound := by assumption
      simpa only [← hVr] using h
    have hWB : RocRootWordBounds w renv := ‹_›
    have hScV0 : RocRootScratchValid inp.G.n inp.X.length inp.d inp.out.D.k sc := ‹_›
    have hs0_cnt : sc.s0 = Vr.tbl.length := by
      have h : sc.s0 = (rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
          inp.out.r.1 inp.out.r.2).tbl.length := by assumption
      rwa [← hVr] at h
    have hcollapse : ∀ (sc1 : RocRootScratch) (rtL : List ℕ),
        RocRootScratchValid inp.G.n inp.X.length inp.d inp.out.D.k sc1 → rtL.length = 4 →
        rocRootReadOnlyAssn renv * rocRootScratchAssn renv sc1 *
        Assn.list (endHp + 31) rtL * rocCoreKeep coreKeep ≤
        Assn.list inp.gPtr inp.G.encode * Assn.block inp.hpCore (outPtr - inp.hpCore) := ‹_›
    have hsc0_st2 : rocRootScratchAssn renv sc =
        (endHp + 35 ↦ sc.s0) *
        rocTopOp (Assn.list renv.brIdA sc.brId * Assn.list renv.visA sc.vis *
          Assn.list renv.vBufA sc.vBuf * Assn.list renv.teBufA sc.teBuf *
          Assn.list renv.rootsA sc.roots * Assn.list renv.qLensA sc.qLens *
          Assn.list renv.tLensA sc.tLens * Assn.list renv.jArrA sc.jArr *
          Assn.list renv.bfsMeta sc.om * Assn.list renv.stkBagA sc.stkBag *
          Assn.list renv.stkReqA sc.stkReq *
          Assn.list renv.trCtx [rowsOrCliqueD' inp.d inp.h,
            rocEMaxOf eBound (rowsOrCliqueM inp.h inp.X.length) (rowsOrCliqueD' inp.d inp.h),
            sc.trB0, sc.trM0, inp.gPtr, renv.descPtrsA,
            inp.out.chOff, inp.out.chVal, renv.brIdA, renv.rootsA, renv.jArrA,
            renv.stkBagA, renv.stkReqA] *
          ((endHp + 36) ↦ sc.s1)) := by
      unfold rocRootScratchAssn; rw [rocTopOp_eq]; dsimp only [renv, rocMakeRootEnv, endHp]; ac_rfl
    have hend35W : endHp + 35 < 2 ^ w := by
      have := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [renv, rocMakeRootEnv] at this; wr_omega
    sep_apply hsc0_st2
    sep_step -- cnt := mem[endHp + 35]
    sep_apply hsc0_st2.symm
    rw [hs0_cnt, ← hVr]
    let frameAssn : Assn :=
      (inp.hp ↦ 0) * ((inp.hp + 1) ↦ 0) * (outPtr ↦ 0) * ((outPtr + 1) ↦ 0) * rocCoreKeep coreKeep
    have hframe_eq : (inp.hp ↦ 0) * ((inp.hp + 1) ↦ 0) * (outPtr ↦ 0) * ((outPtr + 1) ↦ 0) *
        rocCoreKeep coreKeep = rocTopOp frameAssn := (rocTopOp_eq _).symm
    let ls0 : RocTableLoopSt := ⟨sc, [], liftStart⟩
    have hls0 :
        rocRootScratchAssn renv sc *
        Assn.list (endHp + 31) [(inp.st.recs inp.out.r.1).tblPtr + 1, outPtr + 2, 0, liftStart] *
        Assn.free (outPtr + 2) (keptCnt * entryMax) *
        Assn.free liftStart (keptCnt * oneLift + inp.r) =
        rocTableLoopStateAssn renv endHp outPtr liftStart keptCnt entryMax oneLift inp.r
          ((inp.st.recs inp.out.r.1).tblPtr + 1 +
            ((Vr.tbl.take 0).flatMap fun e => e.1.encode ++ e.2.encode).length)
          ((Vr.tbl.take 0).filter fun e => decide (e.1.detail ≤ inp.d)).length ls0 := by
      unfold rocTableLoopStateAssn
      simp [ls0, Assn.list_nil, Assn.block_zero]
    sep_apply hframe_eq
    sep_apply hls0
    let remCred : ℕ → ℕ := fun i =>
      ((Vr.tbl.drop i).map fun e =>
        rocOneEntryCred C_lean C'_lean eBound C_tg T_bag C_lift
          inp.h inp.X.length inp.d inp.G.size e + 40).sum
    have hremCred0 : remCred 0 ≤
        110 * (encodeFolioTable Vr.tbl).length +
        keptCnt * (rocKeptRowCred C_lean C'_lean eBound C_tg T_bag C_lift
          inp.h inp.X.length inp.d inp.G.size + 60) := by
      have hgo : ∀ L : List (ConcreteRow × RowWitness),
          (L.map fun e => rocOneEntryCred C_lean C'_lean eBound C_tg T_bag C_lift
            inp.h inp.X.length inp.d inp.G.size e + 40).sum ≤
          110 * (L.flatMap fun e => e.1.encode ++ e.2.encode).length +
          (L.filter fun e => decide (e.1.detail ≤ inp.d)).length *
            (rocKeptRowCred C_lean C'_lean eBound C_tg T_bag C_lift
              inp.h inp.X.length inp.d inp.G.size + 60) := by
        intro L
        induction L with
        | nil => simp
        | cons e es ih =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
            List.filter_cons]
          have h6 := rt_entry_ge_six e
          have hmul110 : 110 * (e.1.encode.length + e.2.encode.length +
              (es.flatMap fun e => e.1.encode ++ e.2.encode).length) =
              110 * (e.1.encode.length + e.2.encode.length) +
              110 * (es.flatMap fun e => e.1.encode ++ e.2.encode).length := by ring
          have hhead : rocOneEntryCred C_lean C'_lean eBound C_tg T_bag C_lift
                inp.h inp.X.length inp.d inp.G.size e + 40 ≤
              110 * (e.1.encode.length + e.2.encode.length) +
              if e.1.detail ≤ inp.d then
                rocKeptRowCred C_lean C'_lean eBound C_tg T_bag C_lift
                  inp.h inp.X.length inp.d inp.G.size + 60
              else 0 := by
            unfold rocOneEntryCred; split_ifs <;> wr_omega
          by_cases hd : e.1.detail ≤ inp.d
          · simp only [hd, decide_true, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul] at hhead ⊢
            wr_omega
          · simp only [hd, decide_false, ↓reduceIte, Bool.false_eq_true] at hhead ⊢
            wr_omega
      have h1 := hgo Vr.tbl
      have henc : (encodeFolioTable Vr.tbl).length =
          1 + (Vr.tbl.flatMap fun e => e.1.encode ++ e.2.encode).length := by
        unfold encodeFolioTable; simp; wr_omega
      dsimp only [remCred, keptCnt]; rw [List.drop_zero]; wr_omega
    have htbl_le_loop : (encodeFolioTable Vr.tbl).length ≤
        rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (inp.h, inp.X.length, inp.d) inp.G.size := by
      have h1 := rt_root_tbl_length_le inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
      rw [← hVr] at h1; dsimp only [endHp] at *; wr_omega
    have htbl_len6 : 6 * Vr.tbl.length ≤ (encodeFolioTable Vr.tbl).length := by
      have hgo : ∀ L : List (ConcreteRow × RowWitness),
          6 * L.length ≤ (L.flatMap fun e => e.1.encode ++ e.2.encode).length := by
        intro L; induction L with
        | nil => simp
        | cons e es ih =>
          simp only [List.length_cons, List.flatMap_cons, List.length_append]
          have := rt_entry_ge_six e; wr_omega
      unfold encodeFolioTable; simp only [List.length_cons]; have := hgo Vr.tbl; wr_omega
    sep_for (fun i (ls : RocTableLoopSt) =>
      let pref := (Vr.tbl.take i).flatMap fun e => e.1.encode ++ e.2.encode
      let rowPtrI := (inp.st.recs inp.out.r.1).tblPtr + 1 + pref.length
      let keptI := ((Vr.tbl.take i).filter fun e => decide (e.1.detail ≤ inp.d)).length
      ⟨[inp.hpCore, inp.gPtr, endHp, inp.hp, outPtr, Vr.tbl.length, i, 0, 0, 0, 0],
       RocTableLoopInv inp Vr.tbl liftStart keptCnt entryMax oneLift renv.liftBound i ls,
       (remCred i + 120 : ℤ),
       [rocRootReadOnlyAssn renv,
        rocTableLoopStateAssn renv endHp outPtr liftStart keptCnt entryMax oneLift inp.r
          rowPtrI keptI ls,
        rocTopOp frameAssn]⟩) with ls
    · -- Loop body at index `i < Vr.tbl.length`
      rcases hinv with ⟨hi_le, hScVi, houtLen_eq, houtMap_eq, houtVal, houtFlat_le,
        hlift_ge, hlift_hi⟩
      let curE := Vr.tbl[i]'hhi
      let pref := (Vr.tbl.take i).flatMap fun e => e.1.encode ++ e.2.encode
      let rowPtrI := (inp.st.recs inp.out.r.1).tblPtr + 1 + pref.length
      let keptI := ((Vr.tbl.take i).filter fun e => decide (e.1.detail ≤ inp.d)).length
      let outFlat := ls.outEnt.flatMap fun e => e.1.encode ++ e.2.encode
      have hloop_un : rocTableLoopStateAssn renv endHp outPtr liftStart keptCnt entryMax oneLift inp.r
          rowPtrI keptI ls =
          rocRootScratchAssn renv ls.sc *
          Assn.list (endHp + 31) [rowPtrI, outPtr + 2 + outFlat.length, keptI, ls.liftCur] *
          Assn.list (outPtr + 2) outFlat *
          Assn.free (outPtr + 2 + outFlat.length) (keptCnt * entryMax - outFlat.length) *
          Assn.block liftStart (ls.liftCur - liftStart) *
          Assn.free ls.liftCur ((keptCnt - keptI) * oneLift + inp.r) := rfl
      sep_apply hloop_un
      have hkept_succ : ((Vr.tbl.take (i + 1)).filter fun e => decide (e.1.detail ≤ inp.d)).length =
          keptI + if curE.1.detail ≤ inp.d then 1 else 0 := by
        rw [List.take_succ_eq_append_getElem hhi, List.filter_append, List.filter_cons,
          List.filter_nil, List.length_append]
        by_cases hd : curE.1.detail ≤ inp.d <;> simp [keptI, curE, hd]
      have hkept_le_tot : ((Vr.tbl.take (i + 1)).filter fun e => decide (e.1.detail ≤ inp.d)).length ≤
          keptCnt := by
        have hsp : Vr.tbl = Vr.tbl.take (i + 1) ++ Vr.tbl.drop (i + 1) := (List.take_append_drop _ _).symm
        conv_rhs => unfold keptCnt; rw [hsp]
        rw [List.filter_append, List.length_append]; wr_omega
      have hkeptI_le : keptI ≤ keptCnt := by wr_omega
      have hkept_cond : curE.1.detail ≤ inp.d →
          1 ≤ keptCnt - keptI ∧ entryMax ≤ keptCnt * entryMax - outFlat.length := by
        intro hd
        have h1 : keptI + 1 ≤ keptCnt := by simp only [hd, ↓reduceIte] at hkept_succ; wr_omega
        have h2 : (keptI + 1) * entryMax ≤ keptCnt * entryMax :=
          Nat.mul_le_mul_right entryMax h1
        rw [Nat.add_mul, Nat.one_mul] at h2
        dsimp only [keptI, outFlat] at houtFlat_le h1 h2 ⊢
        exact ⟨by wr_omega, by wr_omega⟩
      have hrem_drop : remCred i =
          (rocOneEntryCred C_lean C'_lean eBound C_tg T_bag C_lift
            inp.h inp.X.length inp.d inp.G.size curE + 40) + remCred (i + 1) := by
        dsimp only [remCred]
        rw [List.drop_eq_getElem_cons hhi, List.map_cons, List.sum_cons]
      let oneInp : RocOneEntryInput C_lean C'_lean eBound C_tg T_bag C_lift :=
        ⟨renv, ls.sc, endHp + 31, i, rowPtrI, outPtr + 2 + outFlat.length, keptI,
         keptCnt * entryMax - outFlat.length, ls.liftCur, keptCnt - keptI, inp.r⟩
      have hOnePre : RocOneEntryPre w oneInp := by
        have houtBuf_lt : outPtr + 2 + keptCnt * entryMax < 2 ^ w := by
          have := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [liftStart] at hliftStart_bnd; wr_omega
        have houtFlat_le_tot : outFlat.length ≤ keptCnt * entryMax :=
          le_trans houtFlat_le (Nat.mul_le_mul_right entryMax hkeptI_le)
        have houtCnt_lt : keptI + 1 < 2 ^ w := by
          have hkept_le := rt_root_kept_count_le inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
          rw [← hVr] at hkept_le
          have htr_lt : traceBud < 2 ^ w := by wr_omega
          dsimp only [traceBud, rocRootTraceBud] at htr_lt
          have hone_ge : 1 ≤ rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
              (inp.h, inp.X.length, inp.d) inp.G.size +
              300 * rocMaxWitEntryLen inp.G.size inp.X.length inp.d +
              800 * inp.G.size + 800 * (inp.X.length + inp.d) + 2000 := by wr_omega
          have hrc_lt : rocRowCountBound inp.X.length inp.d ≤
              rocRowCountBound inp.X.length inp.d *
                (rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
                  (inp.h, inp.X.length, inp.d) inp.G.size +
                  300 * rocMaxWitEntryLen inp.G.size inp.X.length inp.d +
                  800 * inp.G.size + 800 * (inp.X.length + inp.d) + 2000) :=
            Nat.le_mul_of_pos_right _ hone_ge
          dsimp only [keptCnt, keptI] at hkeptI_le hkept_le ⊢; wr_omega
        have hrtSt_lt : endHp + 31 + 4 < 2 ^ w := by
          have := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [renv, rocMakeRootEnv] at this; wr_omega
        dsimp only [RocOneEntryPre, oneInp, renv, rocMakeRootEnv]
        refine ⟨hWB, hScVi, hrtSt_lt,
          by dsimp only [outFlat, keptI, keptCnt] at houtFlat_le_tot houtBuf_lt ⊢; wr_omega, houtCnt_lt, hlift_hi,
          ⟨by rw [← hVr]; exact hhi, by dsimp only [rowPtrI, pref]; rw [← hVr], ?_⟩⟩
        intro hd
        have hd' : curE.1.detail ≤ inp.d := by
          dsimp only [curE]; revert hd; subst hVr; intro hd; exact hd
        exact hkept_cond hd'
      have hcur_getD : (rocModelBagView inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
          inp.out.r.1 inp.out.r.2).tbl.getD i (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩) = curE := by
        rw [← hVr, List.getD_eq_getElem _ _ hhi]
      have harg31 : endHp + 31 < 2 ^ w := by
        have := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [renv, rocMakeRootEnv] at this; wr_omega
      have harg35 : endHp + 35 < 2 ^ w := by
        have := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [renv, rocMakeRootEnv] at this; wr_omega
      sep_apply (show Assn.free ls.liftCur ((keptCnt - keptI) * oneLift + inp.r) =
          Assn.free oneInp.liftCur
            (oneInp.remKept * rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
              (oneInp.renv.h, oneInp.renv.X.length, oneInp.renv.d) oneInp.renv.G.size +
              oneInp.rTailEnd) from rfl)
      sep_step from oneInp -- ign := oneEntryP(...)
      simp only [List.prod_append, List.prod_singleton, Assn.mul_iSup, Assn.iSup_mul, mul_assoc]
      refine iSup_le fun sc' => iSup_le fun newEnt => iSup_le fun liftCur' => ?_
      have hpure_elim : ∀ (P : Prop) (A B C : Assn), (P → A * B ≤ C) → A * (⌜P⌝ * B) ≤ C := by
        intro P A B C h
        by_cases hP : P
        · rw [rt_pure_eq_one hP, one_mul]; exact h hP
        · rw [show ⌜P⌝ = ⌜False⌝ by simp [hP], Assn.pure_false_mul, Assn.mul_bot]; exact bot_le
      rw [← mul_assoc ($ _)]
      refine hpure_elim _ _ _ _ fun hpost => ?_
      rcases hpost with ⟨_, hign0, hScV', hnewLen0, hnewMap0, hnewVal, hnewFlat_le, _, hlift_step, hlift_hi'⟩
      subst hign0
      dsimp only [oneInp, renv, rocMakeRootEnv] at hnewFlat_le
      have hnewLen : newEnt.length = (if curE.1.detail ≤ inp.d then 1 else 0) := by
        simpa only [oneInp, renv, rocMakeRootEnv, hcur_getD] using hnewLen0
      have hnewMap : newEnt.map Prod.fst = (if curE.1.detail ≤ inp.d then [curE.1] else []) := by
        simpa only [oneInp, renv, rocMakeRootEnv, hcur_getD] using hnewMap0
      let newFlat := newEnt.flatMap fun x => x.1.encode ++ x.2.encode
      have hout_m : Assn.list (outPtr + 2) outFlat *
          Assn.list (outPtr + 2 + outFlat.length) newFlat =
          Assn.list (outPtr + 2) ((ls.outEnt ++ newEnt).flatMap fun x => x.1.encode ++ x.2.encode) := by
        rw [List.flatMap_append, Assn.list_append]
      have hblk_m : Assn.block liftStart (ls.liftCur - liftStart) *
          Assn.block ls.liftCur (liftCur' - ls.liftCur) =
          Assn.block liftStart (liftCur' - liftStart) :=
        rt_block_merge hlift_ge hlift_step
      have houtFlat'_len : ((ls.outEnt ++ newEnt).flatMap fun x => x.1.encode ++ x.2.encode).length =
          outFlat.length + newFlat.length := by
        rw [List.flatMap_append, List.length_append]
      have hrowPtr_succ : rowPtrI + curE.1.encode.length + curE.2.encode.length =
          (inp.st.recs inp.out.r.1).tblPtr + 1 +
            ((Vr.tbl.take (i + 1)).flatMap fun e => e.1.encode ++ e.2.encode).length := by
        rw [rt_flat_prefix_len_succ Vr.tbl i hhi]; dsimp only [rowPtrI, pref, curE]; wr_omega
      have houtMap_succ : (ls.outEnt ++ newEnt).map Prod.fst =
          ((Vr.tbl.take (i + 1)).filter fun e => decide (e.1.detail ≤ inp.d)).map Prod.fst := by
        rw [List.map_append, houtMap_eq, hnewMap, List.take_succ_eq_append_getElem hhi,
          List.filter_append, List.filter_cons, List.filter_nil, List.map_append]
        by_cases hd : curE.1.detail ≤ inp.d <;> simp [curE, hd]
      have houtVal_succ : ∀ x ∈ ls.outEnt ++ newEnt, x.2.IsValid inp.G inp.X x.1 := by
        intro x hx; rcases List.mem_append.mp hx with h1 | h2
        · exact houtVal x h1
        · exact hnewVal x h2
      have houtFlat_succ_le : ((ls.outEnt ++ newEnt).flatMap fun x => x.1.encode ++ x.2.encode).length ≤
          ((Vr.tbl.take (i + 1)).filter fun e => decide (e.1.detail ≤ inp.d)).length * entryMax := by
        rw [houtFlat'_len, hkept_succ, Nat.add_mul, ← hnewLen]
        exact Nat.add_le_add houtFlat_le hnewFlat_le
      let ls' : RocTableLoopSt := ⟨sc', ls.outEnt ++ newEnt, liftCur'⟩
      have hloop_fold :
          rocRootScratchAssn renv sc' *
          Assn.list (endHp + 31)
            [rowPtrI + curE.1.encode.length + curE.2.encode.length,
             outPtr + 2 + outFlat.length + newFlat.length, keptI + newEnt.length, liftCur'] *
          Assn.list (outPtr + 2) ((ls.outEnt ++ newEnt).flatMap fun x => x.1.encode ++ x.2.encode) *
          Assn.free (outPtr + 2 + outFlat.length + newFlat.length)
            (keptCnt * entryMax - outFlat.length - newFlat.length) *
          Assn.block liftStart (liftCur' - liftStart) *
          Assn.free liftCur' ((keptCnt - keptI - newEnt.length) * oneLift + inp.r) =
          rocTableLoopStateAssn renv endHp outPtr liftStart keptCnt entryMax oneLift inp.r
            ((inp.st.recs inp.out.r.1).tblPtr + 1 +
              ((Vr.tbl.take (i + 1)).flatMap fun e => e.1.encode ++ e.2.encode).length)
            ((Vr.tbl.take (i + 1)).filter fun e => decide (e.1.detail ≤ inp.d)).length ls' := by
        unfold rocTableLoopStateAssn
        dsimp only [ls']
        rw [hrowPtr_succ,
          show outPtr + 2 + outFlat.length + newFlat.length =
              outPtr + 2 + ((ls.outEnt ++ newEnt).flatMap fun x => x.1.encode ++ x.2.encode).length by
            rw [houtFlat'_len]; wr_omega,
          show keptI + newEnt.length =
              ((Vr.tbl.take (i + 1)).filter fun e => decide (e.1.detail ≤ inp.d)).length by
            rw [hkept_succ, hnewLen],
          show keptCnt * entryMax - outFlat.length - newFlat.length =
              keptCnt * entryMax - ((ls.outEnt ++ newEnt).flatMap fun x => x.1.encode ++ x.2.encode).length by
            rw [houtFlat'_len]; wr_omega,
          show keptCnt - keptI - newEnt.length =
              keptCnt - ((Vr.tbl.take (i + 1)).filter fun e => decide (e.1.detail ≤ inp.d)).length by
            rw [hkept_succ, hnewLen]; wr_omega]
      refine le_trans ?_ (le_iSup _ ls')
      have hinv' : RocTableLoopInv inp Vr.tbl liftStart keptCnt entryMax oneLift renv.liftBound
          (i + 1) ls' :=
        ⟨by wr_omega, hScV', by simp [ls', houtLen_eq, hnewLen, hkept_succ, keptI], houtMap_succ,
         houtVal_succ, houtFlat_succ_le, le_trans hlift_ge hlift_step,
         by dsimp only [ls', oneInp] at hlift_hi' ⊢; rw [hkept_succ, ← hnewLen, ← Nat.sub_sub]; exact hlift_hi'⟩
      dsimp only [List.set]
      rw [rt_pure_eq_one (⟨rfl, hinv'⟩ : _ = _ ∧ _), one_mul]
      rw [mul_assoc ($ _)]
      refine rocTopStepLeGc (by dsimp only [oneInp, renv, rocMakeRootEnv]; rw [hcur_getD]; wr_omega) ?_
      have hcur_getD' : (rocModelBagView renv.hG renv.hXnd renv.out renv.hinv renv.hfl0
          renv.out.r.1 renv.out.r.2).tbl.getD i (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩) = curE := hcur_getD
      have hrenv_lift : rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
          (renv.h, renv.X.length, renv.d) renv.G.size = oneLift := rfl
      simp only [List.prod_cons, List.prod_nil, mul_one, oneInp, hcur_getD', hrenv_lift]
      rw [← hloop_fold, ← hout_m, ← hblk_m]
      dsimp only [newFlat]
      ac_rfl
    · -- Loop exit: `i = Vr.tbl.length`
      rcases hinv with ⟨_, hScVf, houtLen_f, houtMap_f, houtVal_f, houtFlat_f, hlift_ge_f, hlift_hi_f⟩
      have htake_all : Vr.tbl.take Vr.tbl.length = Vr.tbl := List.take_length
      have hloop_un_f :
          rocTableLoopStateAssn renv endHp outPtr liftStart keptCnt entryMax oneLift inp.r
            ((inp.st.recs inp.out.r.1).tblPtr + 1 +
              ((Vr.tbl.take Vr.tbl.length).flatMap fun e => e.1.encode ++ e.2.encode).length)
            ((Vr.tbl.take Vr.tbl.length).filter fun e => decide (e.1.detail ≤ inp.d)).length ls =
          rocRootScratchAssn renv ls.sc *
          Assn.list (endHp + 31)
            [(inp.st.recs inp.out.r.1).tblPtr + 1 +
                ((Vr.tbl.take Vr.tbl.length).flatMap fun e => e.1.encode ++ e.2.encode).length,
              outPtr + 2 + (ls.outEnt.flatMap fun e => e.1.encode ++ e.2.encode).length,
              keptCnt, ls.liftCur] *
          Assn.list (outPtr + 2) (ls.outEnt.flatMap fun e => e.1.encode ++ e.2.encode) *
          Assn.free (outPtr + 2 + (ls.outEnt.flatMap fun e => e.1.encode ++ e.2.encode).length)
            (keptCnt * entryMax - (ls.outEnt.flatMap fun e => e.1.encode ++ e.2.encode).length) *
          Assn.block liftStart (ls.liftCur - liftStart) *
          Assn.free ls.liftCur ((keptCnt - keptCnt) * oneLift + inp.r) := by
        unfold rocTableLoopStateAssn; rw [htake_all]
      sep_apply hloop_un_f
      rw [htake_all] at houtLen_f houtMap_f houtFlat_f hlift_hi_f
      change ls.outEnt.length = keptCnt at houtLen_f
      have hrem0 : keptCnt - keptCnt = 0 := Nat.sub_self _
      let outFlat := ls.outEnt.flatMap fun e => e.1.encode ++ e.2.encode
      have hrtSt_sp : Assn.list (endHp + 31)
          [(inp.st.recs inp.out.r.1).tblPtr + 1 +
              ((Vr.tbl.take Vr.tbl.length).flatMap fun e => e.1.encode ++ e.2.encode).length,
            outPtr + 2 + outFlat.length, keptCnt, ls.liftCur] =
          ((endHp + 31) ↦ (inp.st.recs inp.out.r.1).tblPtr + 1 +
              ((Vr.tbl.take Vr.tbl.length).flatMap fun e => e.1.encode ++ e.2.encode).length) *
          ((endHp + 32) ↦ outPtr + 2 + outFlat.length) *
          ((endHp + 33) ↦ keptCnt) * ((endHp + 34) ↦ ls.liftCur) := by
        simp only [Assn.list_cons, Assn.list_nil, mul_one]
        norm_num only [Nat.add_assoc]; ac_rfl
      have hframe_un : rocTopOp frameAssn =
          (inp.hp ↦ 0) * ((inp.hp + 1) ↦ 0) * (outPtr ↦ 0) * ((outPtr + 1) ↦ 0) *
          rocCoreKeep coreKeep :=
        rocTopOp_eq _
      have hhp1_le_hp2 : inp.hp1 ≤ inp.hp2 := by
        rcases inp.out.hlayout with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; wr_omega
      have hliftB_lt : renv.liftBound < 2 ^ w := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hend34W : endHp + 34 < 2 ^ w := by
        have := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [renv, rocMakeRootEnv] at this; wr_omega
      have hout1W : outPtr + 1 < 2 ^ w := by
        dsimp only [liftStart] at hliftStart_bnd; wr_omega
      have hhp1W : inp.hp + 1 < 2 ^ w := by
        dsimp only [outPtr, rocTraceOutPtr, endHp] at hout1W; wr_omega
      sep_apply hrtSt_sp
      sep_apply hframe_un
      sep_step -- outCur := mem[endHp + 32]
      sep_step -- outCnt := mem[endHp + 33]
      sep_step -- finalHp := mem[endHp + 34]
      subst houtCur
      sep_step -- mem[outPtr] := 0
      sep_step -- mem[outPtr + 1] := outCnt
      sep_step -- mem[hp] := outPtr
      sep_step -- mem[hp + 1] := outCur - outPtr
      sep_apply hrtSt_sp.symm
      let outList := 0 :: encodeFolioTable ls.outEnt
      have houtList_len : outList.length = 2 + outFlat.length := by
        unfold outList encodeFolioTable; simp [outFlat]; wr_omega
      have houtList_eq : (outPtr ↦ 0) * ((outPtr + 1) ↦ keptCnt) * Assn.list (outPtr + 2) outFlat =
          Assn.list outPtr outList := by
        unfold outList encodeFolioTable
        rw [Assn.list_cons, Assn.list_cons, houtLen_f, show outPtr + 1 + 1 = outPtr + 2 by wr_omega]
        ac_rfl
      have hpre_blk := hcollapse ls.sc
        [(inp.st.recs inp.out.r.1).tblPtr + 1 +
            ((Vr.tbl.take Vr.tbl.length).flatMap fun e => e.1.encode ++ e.2.encode).length,
          outPtr + 2 + outFlat.length, keptCnt, ls.liftCur] hScVf rfl
      rw [← hhp_eq] at hpre_blk
      have houtFlat_f' : outFlat.length ≤ keptCnt * entryMax := houtFlat_f
      have htail_blk : Assn.free (outPtr + 2 + outFlat.length) (keptCnt * entryMax - outFlat.length) *
          Assn.block liftStart (ls.liftCur - liftStart) ≤
          Assn.block (outPtr + outList.length) (ls.liftCur - (outPtr + outList.length)) := by
        calc _ ≤ Assn.block (outPtr + 2 + outFlat.length) (keptCnt * entryMax - outFlat.length) *
              Assn.block liftStart (ls.liftCur - liftStart) :=
              Assn.mul_le_mul_of_le (rt_free_le_block _ _) le_rfl
          _ = Assn.block (outPtr + outList.length) (ls.liftCur - (outPtr + outList.length)) := by
              rw [show outPtr + 2 + outFlat.length = outPtr + outList.length by wr_omega,
                show keptCnt * entryMax - outFlat.length = liftStart - (outPtr + outList.length) by
                  dsimp only [liftStart]; wr_omega]
              exact rt_block_merge (by dsimp only [liftStart]; wr_omega) hlift_ge_f
      have hfree_r : Assn.free ls.liftCur ((keptCnt - keptCnt) * oneLift + inp.r) =
          Assn.free ls.liftCur inp.r := by simp
      have hfol_out : IsFolioTable inp.G inp.X inp.hXnd inp.d ls.outEnt :=
        rocTable_folio_of_filtered inp (by rwa [← hVr]) houtVal_f
      sep_apply houtList_eq
      sep_apply hpre_blk
      sep_apply htail_blk
      sep_apply hfree_r
      refine SE.ret (v := ls.liftCur) (EvalsTo.reg _) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocTraceRootTableSpec, Expr.size]
      refine rt_le_iSup2_gc outPtr ls.outEnt _ ?_
      have hfinal_le : ls.liftCur ≤ endHp + traceBud := by
        change ls.liftCur + (keptCnt - keptCnt) * oneLift + inp.r ≤ renv.liftBound at hlift_hi_f
        dsimp only [renv, rocMakeRootEnv] at hlift_hi_f; simp only [hrem0] at hlift_hi_f; wr_omega
      have houtSub : outPtr + 2 + outFlat.length - outPtr = outList.length := by wr_omega
      have hpure : [inp.hpCore, inp.gPtr, inp.st.curHp, inp.hp] =
            [inp.hpCore, inp.gPtr, inp.st.curHp, inp.hp] ∧
          inp.hp + 2 ≤ outPtr ∧ outPtr + outList.length ≤ ls.liftCur ∧
          ls.liftCur ≤ inp.st.curHp + traceBud ∧
          IsFolioTable inp.G inp.X inp.hXnd inp.d ls.outEnt :=
        ⟨rfl, by dsimp only [outPtr, rocTraceOutPtr]; wr_omega,
         by dsimp only [liftStart] at hlift_ge_f; wr_omega,
         hfinal_le, hfol_out⟩
      rw [rt_pure_eq_one hpure, one_mul, houtSub]
      simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [mul_comm ($ _)]
      exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl)) (Assn.credits_le_gc (by wr_omega))
    · -- Entry into `sep_for`: credit inequality
      have hkept_le := rt_root_kept_count_le inp.hG inp.hXnd inp.out inp.hinv inp.hfl0
      rw [← hVr] at hkept_le
      have hmul_c : keptCnt * (rocKeptRowCred C_lean C'_lean eBound C_tg T_bag C_lift
            inp.h inp.X.length inp.d inp.G.size + 60) ≤
          rocRowCountBound inp.X.length inp.d *
            (oneLift + 300 * rocMaxWitEntryLen inp.G.size inp.X.length inp.d +
              800 * inp.G.size + 800 * (inp.X.length + inp.d) + 2000) := by
        refine Nat.mul_le_mul hkept_le ?_
        unfold rocKeptRowCred; dsimp only [oneLift]; wr_omega
      have hGsz : inp.G.size = inp.G.n + inp.G.m := rfl
      clear * - hmul_c hGsz hremCred0 htbl_le_loop htbl_len6
      dsimp only [rocRootTraceBud, rocInitTraceCtxCost, oneLift] at hmul_c ⊢
      wr_omega
    · -- Entry into `sep_for`: invariant at `0`
      exact ⟨Nat.zero_le _, hScV0, by simp [ls0], by simp [ls0], by simp [ls0], by simp [ls0],
        le_rfl, by simpa [ls0] using hliftStart_bnd⟩

end MinorDecomp
