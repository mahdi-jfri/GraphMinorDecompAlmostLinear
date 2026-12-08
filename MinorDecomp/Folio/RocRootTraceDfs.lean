module

public import MinorDecomp.Folio.RocRootTraceMath
import MinorDecomp.Wram.FastArithHook

/-!
# Top-down DFS lift loop and root-table scan for the rows-or-clique step of Lemma 14.1
(`RocRootTraceDfs`)

This file implements the top-down DFS stack-machine lift for a single kept root row (`rocTraceStep`,
`rocTraceOneRow`) and the root-table witness-skip and kept-row-counting helpers
(`rocSkipRootWitness`, `rocCountKeptRootRows`) used by **the rows-or-clique step of Lemma 14.1**
("Rows or a clique", Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026).

## Main definitions and results
* `RocTraceEnv`, `RocTraceInv`: read-only tracing environment and DFS stack/heap invariant, with
  pure state-transition lemmas `rocTraceInv_init`, `rocTraceInv_step`, and `rocTraceInv_done`.
* `rocTraceStep`, `rocTraceStep_meets`: pops one `(u, reqPtr)` from `(stkBag, stkReq)`, invokes
  `liftBagStep`, applies `(ctxV, ctxJ)` to `(brId, roots, jArr)`, and pushes child tasks.
* `rocTraceOneRow`, `rocTraceOneRow_meets`: runs `while 0 < sp` calling `rocTraceStep`, closing
  `IsClosedTrace` on exit and collapsing the lift bump-allocation arena to `Assn.block`.
* `rocSkipRootWitness`, `rocSkipRootWitness_meets`: skips an encoded `RowWitness` in linear time.
* `rocCountKeptRootRows`, `rocCountKeptRootRows_meets`: pre-pass counting detail-`≤ d` rows in the
  root table so `rocTraceRootTable` can allocate the exact linear-size output buffer.
* `rocRootTraceDfsMod`: deterministic `Module String` bundling these four procedures.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure heap-factorization and DFS stack invariant -/

/-- Root `LiftReq` built for a kept root row `R`: identity branch IDs `0, …, R.graph.n - 1`
and identity join IDs `0, …, R.graph.m - 1`. -/
def rocRootLiftReq (R : ConcreteRow) : LiftReq :=
  ⟨R, List.range R.graph.n, List.range R.graph.m⟩

private lemma rt_encLists_length_ge (Ls : List (List ℕ)) : Ls.length + 1 ≤ (encLists Ls).length := by
  rw [encLists_length_eq]; wr_omega

private lemma rt_traceArrInv_init {n b m₀ bCap mCap : ℕ} {roots jArr : List ℕ}
    (hb : b ≤ bCap) (hm : m₀ ≤ mCap) (hr : roots.length = bCap) (hj : jArr.length = mCap) :
    RocTraceArrInv n b m₀ [] [] (List.replicate n 0) roots jArr := by
  refine ⟨List.length_replicate, by wr_omega, by wr_omega, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
    simp
  · intro v hv hnz
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate] at hnz
    exact absurd rfl hnz
  · intro g hg ⟨_, hv⟩; simp at hv
  · intro j hj ⟨_, he⟩; simp at he

private lemma rt_traceArrInv_perm {n b m₀ : ℕ} {accV₁ accV₂ accJ₁ accJ₂ : List (ℕ × ℕ)}
    {brId roots jArr : List ℕ}
    (hV : ∀ p, p ∈ accV₂ ↔ p ∈ accV₁) (hJ : ∀ p, p ∈ accJ₂ ↔ p ∈ accJ₁)
    (h : RocTraceArrInv n b m₀ accV₁ accJ₁ brId roots jArr) :
    RocTraceArrInv n b m₀ accV₂ accJ₂ brId roots jArr := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [h.2.2.2.1 v hv]
    exact ⟨fun h0 g hm => h0 g ((hV _).mp hm), fun h0 g hm => h0 g ((hV _).mpr hm)⟩
  · intro v hv hnz
    exact (hV _).mpr (h.2.2.2.2.1 v hv hnz)
  · intro g hg ⟨v, hv⟩
    exact (hV _).mpr (h.2.2.2.2.2.1 g hg ⟨v, (hV _).mp hv⟩)
  · intro j hj ⟨e, he⟩
    exact (hJ _).mpr (h.2.2.2.2.2.2 j hj ⟨e, (hJ _).mp he⟩)

private lemma rt_list_exists_concat {α : Type} {l : List α} (h : l ≠ []) :
    ∃ l' x, l = l' ++ [x] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_append_getLast h).symm⟩

/-- Factor a single term `f u` out of `((List.finRange k).map f).prod` with exact equality. -/
theorem list_prod_finRange_factor {k : ℕ} (f : Fin k → Assn) (u : Fin k) :
    ((List.finRange k).map f).prod = f u * (((List.finRange k).erase u).map f).prod := by
  have hperm : (List.finRange k).Perm (u :: (List.finRange k).erase u) :=
    List.perm_cons_erase (List.mem_finRange u)
  rw [(hperm.map f).prod_eq, List.map_cons, List.prod_cons]

/-- Factor the root bag's encoded table `Assn.list tblPtr (encodeFolioTable V_r.tbl)` out of
`((List.finRange k).map (rocModelBagDescAssn ...)).prod` with exact equality. -/
theorem rocBagDescs_factor_rootTbl {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) :
    let Vr := rocModelBagView hG hXnd out hinv hfl0 out.r.1 out.r.2
    ∃ rest : Assn,
      ((List.finRange out.D.k).map fun u : Fin out.D.k =>
        rocModelBagDescAssn hG hXnd out hinv hfl0 u.1 u.2).prod =
        Assn.list (st.recs out.r.1).tblPtr (encodeFolioTable Vr.tbl) * rest := by
  intro Vr
  rw [list_prod_finRange_factor _ out.r]
  have hbag : ∃ r0 : Assn,
      rocModelBagDescAssn hG hXnd out hinv hfl0 out.r.1 out.r.2 =
        Assn.list (st.recs out.r.1).tblPtr (encodeFolioTable Vr.tbl) * r0 := by
    unfold rocModelBagDescAssn bagDescAssn
    exact ⟨_, mul_comm _ _⟩
  obtain ⟨r0, hr0⟩ := hbag
  refine ⟨r0 * (((List.finRange out.D.k).erase out.r).map fun u : Fin out.D.k =>
    rocModelBagDescAssn hG hXnd out hinv hfl0 u.1 u.2).prod, ?_⟩
  rw [hr0]; ac_rfl

/-- In model mode with `st.flag = 0`, `st.lastTblPtr` equals `(st.recs out.r.1).tblPtr` and
`st.lastTblLen` equals `(st.recs out.r.1).tbl.length`. -/
theorem rocModelRoot_lastTbl_eq {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) :
    st.lastTblPtr = (st.recs out.r.1).tblPtr ∧
    st.lastTblLen = (st.recs out.r.1).tbl.length := by
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  have hlast_r := rocPostorder_last_eq_root out
  obtain ⟨_, _, hpos⟩ := hinv.2.2.2.2.2.2.1 hfl0
  obtain ⟨_, h1, h2⟩ := hpos hk_pos
  rw [hlast_r] at h1 h2
  exact ⟨h1, h2⟩

/-- Read-only environment shared across all DFS steps while tracing one kept root row `R`. -/
structure RocTraceEnv (C_lean : ℕ → ℕ) (C'_lean : ℕ) (eBound C_tg : ℕ × ℕ → ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) (C_lift : ℕ × ℕ × ℕ → ℕ) where
  G : Graph
  X : List ℕ
  h : ℕ
  d : ℕ
  hp2 : ℕ
  hG : G.IsValid
  hXnd : X.Nodup
  out : RocPrepTreeOut G X (rowsOrCliqueM h X.length)
  st : RocPostLoopState
  hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d
    (hp2 + G.n + out.D.k + out.D.k + 3)
    (hp2 + rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (h, X.length, d) G.size) out.D.k st
  hfl0 : st.flag = 0
  R : ConcreteRow
  hR_val : R.IsValid X.length
  hR_det : R.detail ≤ d
  hR_mod : (R.toRow X hXnd hR_val).HasModel G
  bCap : ℕ
  mCap : ℕ
  hbCap : R.graph.n ≤ bCap
  hmCap : R.graph.m ≤ mCap
  gPtr : ℕ
  descPtrsA : ℕ
  brIdA : ℕ
  rootsA : ℕ
  jArrA : ℕ
  stkBagA : ℕ
  stkReqA : ℕ
  trCtx : ℕ
  st2 : ℕ
  liftBase : ℕ
  rTail : ℕ
  liftBound : ℕ

/-- Per-bag credit allowance charged by `rocTraceStep` + `rocTraceOneRow` on bag `u`. -/
noncomputable def rocPerBagCred {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift) (u : ℕ) : ℕ :=
  55 * rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u +
  140 * (childrenFun env.out.par env.out.r.1 env.out.D.k u).length + 350

/-- Remaining heap budget across unvisited bags `Finset.univ \ vis`. -/
noncomputable def rocRemHeap {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift)
    (vis : Finset (Fin env.out.D.k)) : ℕ :=
  (Finset.univ \ vis).sum fun u : Fin env.out.D.k =>
    rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u.1

/-- Remaining credit budget across unvisited bags `Finset.univ \ vis`. -/
noncomputable def rocRemCred {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift)
    (vis : Finset (Fin env.out.D.k)) : ℕ :=
  (Finset.univ \ vis).sum fun u : Fin env.out.D.k => rocPerBagCred env u.1

/-- Accumulated branch-vertex pairs across all bags in `vis`. -/
def rocAllCtxV {k : ℕ} (vis : Finset (Fin k)) (outOf : Fin k → BagLiftOut) : List (ℕ × ℕ) :=
  ((List.finRange k).filter fun w => decide (w ∈ vis)).flatMap fun w => (outOf w).ctxV

/-- Accumulated join-edge pairs across all bags in `vis`. -/
def rocAllCtxJ {k : ℕ} (vis : Finset (Fin k)) (outOf : Fin k → BagLiftOut) : List (ℕ × ℕ) :=
  ((List.finRange k).filter fun w => decide (w ∈ vis)).flatMap fun w => (outOf w).ctxJ

/-- Product of `Assn.list reqPtr req.encode` over all pending stack entries. -/
def rocStkReqsAssn {k : ℕ} (stk : List (Fin k × LiftReq × ℕ)) : Assn :=
  (stk.map fun t => Assn.list t.2.2 t.2.1.encode).prod

/-- The 13-word context record passed to `rocTraceStep` and `rocTraceOneRow`. -/
def rocTrCtxList {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift) : List ℕ :=
  [rowsOrCliqueD' env.d env.h,
   rocEMaxOf eBound (rowsOrCliqueM env.h env.X.length) (rowsOrCliqueD' env.d env.h),
   env.R.graph.n, env.R.graph.m, env.gPtr, env.descPtrsA, env.out.chOff, env.out.chVal,
   env.brIdA, env.rootsA, env.jArrA, env.stkBagA, env.stkReqA]

/-- Bundled word-size bounds for all bag descriptors after `rocPostorderLoop`:
every bag's `B_u`, `ownedE_u`, and record `[bagStart, hpEnd)` sit below `2 ^ w`. -/
def RocAllBagDescWordBounds (w : ℕ) {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) (st : RocPostLoopState) : Prop :=
  out.bvPtr + totalBagSize out.D < 2 ^ w ∧
  out.oeVal + G.m < 2 ^ w ∧
  st.curHp < 2 ^ w ∧
  ∀ u (_ : u < out.D.k), (st.descPtrs.getD u 0) + 13 < 2 ^ w

/-- Word-size bounds required throughout DFS tracing. -/
def RocTraceWordBounds (w : ℕ) {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift) : Prop :=
  env.gPtr + env.G.encode.length < 2 ^ w ∧
  env.descPtrsA + env.out.D.k < 2 ^ w ∧
  env.out.chOff + env.out.D.k + 1 < 2 ^ w ∧
  env.out.chVal + start (childrenFun env.out.par env.out.r.1 env.out.D.k) env.out.D.k < 2 ^ w ∧
  env.brIdA + env.G.n < 2 ^ w ∧
  env.rootsA + env.bCap < 2 ^ w ∧
  env.jArrA + env.mCap < 2 ^ w ∧
  env.stkBagA + env.out.D.k < 2 ^ w ∧
  env.stkReqA + env.out.D.k < 2 ^ w ∧
  env.trCtx + 13 < 2 ^ w ∧
  env.st2 + 2 < 2 ^ w ∧
  env.liftBound < 2 ^ w ∧
  env.R.graph.n + 1 < 2 ^ w ∧
  RocAllBagDescWordBounds w env.out env.st ∧
  1 < 2 ^ w

/-- Full pure + separation-logic invariant maintained by the DFS lift loop `rocTraceOneRow`. -/
def RocTraceInv {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift)
    (vis : Finset (Fin env.out.D.k))
    (stk : List (Fin env.out.D.k × LiftReq × ℕ))
    (reqOf : Fin env.out.D.k → LiftReq)
    (outOf : Fin env.out.D.k → BagLiftOut)
    (brId roots jArr stkBag stkReq : List ℕ)
    (liftHp freeRem : ℕ) (usedBlk : Assn) : Prop :=
  let hT := env.out.hLean.1.2.2.1
  let d' := rowsOrCliqueD' env.d env.h
  let b := env.R.graph.n
  let m₀ := env.R.graph.m
  let k := env.out.D.k
  stkBag.length = k ∧
  stkReq.length = k ∧
  stk.length ≤ k ∧
  vis.card + stk.length ≤ k ∧
  (∀ i (hi : i < stk.length),
    stkBag.getD i 0 = (stk[i]'hi).1.1 ∧ stkReq.getD i 0 = (stk[i]'hi).2.2) ∧
  (stk.map Prod.fst).Nodup ∧
  (∀ t ∈ stk, t.1 ∉ vis ∧ Disjoint (rocSubNodes hT env.out.r t.1) vis) ∧
  (∀ i (hi : i < stk.length) j (hj : j < stk.length), i ≠ j →
    Disjoint (rocSubNodes hT env.out.r (stk[i]'hi).1) (rocSubNodes hT env.out.r (stk[j]'hj).1)) ∧
  ((env.out.r ∈ vis ∧ reqOf env.out.r = rocRootLiftReq env.R) ∨
    (∃ p, (env.out.r, rocRootLiftReq env.R, p) ∈ stk)) ∧
  (∀ w ∈ vis, IsBagLiftStep (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 w.1 w.2)
    (reqOf w) b m₀ (outOf w)) ∧
  (∀ w ∈ vis, ∀ q ∈ (outOf w).childTasks,
    let C := childrenFun env.out.par env.out.r.1 k w.1
    ∃ hc : C.getD q.1 0 < k,
      let c : Fin k := ⟨C.getD q.1 0, hc⟩
      (c ∈ vis ∧ reqOf c = q.2) ∨ (∃ p, (c, q.2, p) ∈ stk)) ∧
  (∀ w : Fin k, (w ∈ vis ∨ ∃ req p, (w, req, p) ∈ stk) → w ≠ env.out.r →
    ∃ hp_lt : env.out.par.getD w.1 0 < k,
      let pw : Fin k := ⟨env.out.par.getD w.1 0, hp_lt⟩
      let C := childrenFun env.out.par env.out.r.1 k pw.1
      pw ∈ vis ∧
      ∃ cIdx < C.length, C.getD cIdx 0 = w.1 ∧
        ((w ∈ vis ∧ (cIdx, reqOf w) ∈ (outOf pw).childTasks) ∨
         (∃ req p, (w, req, p) ∈ stk ∧ (cIdx, req) ∈ (outOf pw).childTasks))) ∧
  (∀ t ∈ stk,
    let Vu := rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 t.1.1 t.1.2
    t.2.1.IsValid Vu.S.length d' b m₀ ∧
    (∃ hR : t.2.1.row.IsValid Vu.S.length,
      (t.2.1.row.toRow (Vu.S.map fun v => Vu.B.idxOf v) Vu.hS_ren_nd
        (by simpa using hR)).HasModel Vu.J) ∧
    t.2.2 + t.2.1.encode.length ≤ liftHp) ∧
  RocTraceArrInv env.G.n b m₀ (rocAllCtxV vis outOf) (rocAllCtxJ vis outOf) brId roots jArr ∧
  roots.length = env.bCap ∧
  jArr.length = env.mCap ∧
  env.liftBase ≤ liftHp ∧
  rocRemHeap env vis + env.rTail ≤ freeRem ∧
  liftHp + freeRem ≤ env.liftBound ∧
  rocStkReqsAssn stk * usedBlk ≤ Assn.block env.liftBase (liftHp - env.liftBase)

/-- Read-only heap block owned throughout DFS tracing (untouched by every DFS step). -/
def rocTraceReadOnlyAssn {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift) : Assn :=
  Assn.list env.gPtr env.G.encode *
  Assn.list env.descPtrsA env.st.descPtrs *
  Assn.adj env.out.chOff env.out.chVal env.out.D.k
    (childrenFun env.out.par env.out.r.1 env.out.D.k) *
  ((List.finRange env.out.D.k).map fun u : Fin env.out.D.k =>
    rocModelBagDescAssn env.hG env.hXnd env.out env.hinv env.hfl0 u.1 u.2).prod *
  Assn.list env.trCtx (rocTrCtxList env)

/-- Bound on `rocRemHeap env ∅` and `rocRemCred env ∅` in terms of `rocOneRowLiftBud`. -/
theorem rocRem_empty_le {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift)
    (hk_le : env.out.D.k ≤ C_lean (rowsOrCliqueM env.h env.X.length) * (env.G.size + 1) +
      C'_lean * (env.G.size + env.X.length * env.X.length + 1))
    (hb_le : totalBagSize env.out.D ≤ C_lean (rowsOrCliqueM env.h env.X.length) * (env.G.size + 1) +
      C'_lean * (env.G.size + env.X.length * env.X.length + 1)) :
    let m := rowsOrCliqueM env.h env.X.length
    let d' := rowsOrCliqueD' env.d env.h
    rocRemHeap env ∅ + rocMaxReqLen m d' ≤
      rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift (env.h, env.X.length, env.d) env.G.size ∧
    rocRemCred env ∅ + 100 ≤
      rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift (env.h, env.X.length, env.d) env.G.size := by
  intro m d'
  have hsum := rocTrace_sum_liftBud_le (C_lift := C_lift) env.hG env.out hk_le hb_le env.hinv env.hfl0
  have hch_sum : (Finset.univ.sum fun u : Fin env.out.D.k =>
      (childrenFun env.out.par env.out.r.1 env.out.D.k u.1).length) ≤ env.out.D.k := by
    have hsr : ∀ (f : ℕ → ℕ) (n : ℕ), (Finset.range n).sum f = ((List.range n).map f).sum := by
      intro f n; induction n with
      | zero => simp
      | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]
    rw [Fin.sum_univ_eq_sum_range (f := fun u => (childrenFun env.out.par env.out.r.1 env.out.D.k u).length), hsr]
    exact sum_childrenFun_length_le env.out
  have hheap : rocRemHeap env ∅ =
      Finset.univ.sum fun u : Fin env.out.D.k => rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u.1 := by
    unfold rocRemHeap; simp
  have hcred : rocRemCred env ∅ =
      55 * (Finset.univ.sum fun u : Fin env.out.D.k => rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u.1) +
      140 * (Finset.univ.sum fun u : Fin env.out.D.k =>
        (childrenFun env.out.par env.out.r.1 env.out.D.k u.1).length) +
      350 * env.out.D.k := by
    unfold rocRemCred rocPerBagCred
    simp only [Finset.sdiff_empty, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  unfold rocOneRowLiftBud
  dsimp only [m, d'] at hsum ⊢
  constructor <;> wr_omega

/-- Initial DFS invariant after pushing `(env.out.r, rocRootLiftReq env.R, env.liftBase)` onto the
stack with zeroed `brId`, `vis = ∅`, and `liftHp = env.liftBase + (rocRootLiftReq env.R).encode.length`. -/
theorem rocTraceInv_init {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift)
    {roots jArr stkBag stkReq : List ℕ} {freeRem0 : ℕ}
    (hroots : roots.length = env.bCap) (hjArr : jArr.length = env.mCap)
    (hstkBag : stkBag.length = env.out.D.k) (hstkReq : stkReq.length = env.out.D.k)
    (hfree0 : rocRemHeap env ∅ + env.rTail ≤ freeRem0)
    (hliftBnd : env.liftBase + (rocRootLiftReq env.R).encode.length + freeRem0 ≤ env.liftBound) :
    let rReq := rocRootLiftReq env.R
    let stk0 : List (Fin env.out.D.k × LiftReq × ℕ) := [(env.out.r, rReq, env.liftBase)]
    RocTraceInv env ∅ stk0 (fun _ => rReq) (fun _ => ⟨[], [], [], []⟩)
      (List.replicate env.G.n 0) roots jArr
      (stkBag.set 0 env.out.r.1) (stkReq.set 0 env.liftBase)
      (env.liftBase + rReq.encode.length) freeRem0 1 := by
  intro rReq stk0
  have hk_pos : 0 < env.out.D.k := Fin.pos env.out.r
  have hVr_S : (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 env.out.r.1 env.out.r.2).S = env.X :=
    sepFun_root env.X env.out.r.1 env.out.high (bagFun env.out.D)
  have hd_le_d' : env.d ≤ rowsOrCliqueD' env.d env.h := by
    unfold rowsOrCliqueD'; wr_omega
  have hrReq_val : rReq.IsValid (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 env.out.r.1 env.out.r.2).S.length
      (rowsOrCliqueD' env.d env.h) env.R.graph.n env.R.graph.m := by
    rw [hVr_S]
    exact ⟨env.hR_val, le_trans env.hR_det hd_le_d', List.length_range, List.length_range,
      fun x hx => Nat.le_of_lt (List.mem_range.mp hx),
      fun x hx => Nat.le_of_lt (List.mem_range.mp hx)⟩
  -- Transfer `env.hR_mod : (R.toRow X ...).HasModel G` to `HasModel Vr.J`
  have hrReq_mod : ∃ hR : rReq.row.IsValid (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 env.out.r.1 env.out.r.2).S.length,
      (rReq.row.toRow ((rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 env.out.r.1 env.out.r.2).S.map fun v =>
        (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 env.out.r.1 env.out.r.2).B.idxOf v)
        (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 env.out.r.1 env.out.r.2).hS_ren_nd
        (by simpa using hR)).HasModel
        (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 env.out.r.1 env.out.r.2).J := by
    have hR_S : env.R.IsValid (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 env.out.r.1 env.out.r.2).S.length := by
      rw [hVr_S]; exact env.hR_val
    refine ⟨hR_S, ?_⟩
    have hrec_r := rocModelRec_of_postInv env.out env.hinv env.hfl0 env.out.r.2
    have hfol_r := hrec_r.2.2.1.2.2.2.2.2.2.2.2.1 env.out.r.2
    let B := bagFun env.out.D env.out.r.1
    let d' := rowsOrCliqueD' env.d env.h
    have hXsub : ∀ v ∈ env.X, v ∈ B := fun v hv =>
      (mem_bag_iff_mem_bagFun env.out.D env.out.r.1 v).mp (env.out.hrX (List.mem_toFinset.mpr hv))
    have hsub_idx : ∀ v ∈ env.X,
        (rocSubVertList env.out.hLean.1.2.2.1 env.out.r env.out.r).idxOf v = B.idxOf v := fun v hv =>
      rocSubVertList_idxOf_bag env.out.hLean.1.2.2.1 env.out.r env.out.r (hXsub v hv)
    have hφ_inj : Set.InjOn (fun v => B.idxOf v) env.X.toFinset := fun a ha b hb hEq => by
      dsimp only at hEq
      have h1 := getD_idxOf_of_mem (hXsub a (List.mem_toFinset.mp ha))
      have h2 := getD_idxOf_of_mem (hXsub b (List.mem_toFinset.mp hb))
      rw [← h1, ← h2, hEq]
    have hroot_fol := rocSubGraph_root_folio env.hG env.out.hD_G env.out.r env.out.hdist env.out.hhigh
      (env.out.hBnd env.out.r.1 env.out.r.2) hXsub d'
    let R0 := env.R.toRow env.X env.hXnd env.hR_val
    have hR0_det : R0.detail ≤ d' := by
      rw [ConcreteRow.toRow_detail]; exact le_trans env.hR_det hd_le_d'
    have hmod_sub : (R0.map (fun v => B.idxOf v) hφ_inj).HasModel
        (rocSubGraph env.G env.out.hLean.1.2.2.1 env.out.r env.out.dist env.out.high env.out.r) := by
      have hmem : (⟦R0⟧ : RowClass env.X.toFinset) ∈ folio env.G env.X.toFinset d' :=
        ⟨hR0_det, env.hR_mod⟩
      rw [← hroot_fol] at hmem
      exact hmem.2
    -- Show `(R0.map B.idxOf)` has the same model as `R.toRow (X.map B.idxOf)` in `rocSubGraph`
    have hS_nd : (env.X.map fun v => B.idxOf v).Nodup := by
      rw [← hVr_S]; exact (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 env.out.r.1 env.out.r.2).hS_ren_nd
    have hmod_sub2 : (env.R.toRow (env.X.map fun v => B.idxOf v) hS_nd (by simpa using env.hR_val)).HasModel
        (rocSubGraph env.G env.out.hLean.1.2.2.1 env.out.r env.out.dist env.out.high env.out.r) := by
      have hEq : env.X.toFinset.image (fun v => B.idxOf v) = (env.X.map fun v => B.idxOf v).toFinset := by
        ext x; simp
      let R1 : Row (env.X.map fun v => B.idxOf v).toFinset :=
        { n := (R0.map (fun v => B.idxOf v) hφ_inj).n
          graph := (R0.map (fun v => B.idxOf v) hφ_inj).graph
          label := (R0.map (fun v => B.idxOf v) hφ_inj).label
          label_subset := fun v => hEq ▸ (R0.map (fun v => B.idxOf v) hφ_inj).label_subset v
          label_disjoint := (R0.map (fun v => B.idxOf v) hφ_inj).label_disjoint }
      let R2 := env.R.toRow (env.X.map fun v => B.idxOf v) hS_nd (by simpa using env.hR_val)
      have hiso : RowIso R1 R2 :=
        { toGraphIso := SimpleGraph.Iso.refl
          map_label := fun x => by
            ext y
            change y ∈ R2.label x ↔ y ∈ (R0.label x).image (fun v => B.idxOf v)
            simp only [R2, R0, ConcreteRow.toRow, Finset.mem_image, List.mem_toFinset, List.mem_map]
            constructor
            · rintro ⟨idx, hidx, rfl⟩
              have hidx_lt : idx < env.X.length := (env.hR_val.2.2.1 x.1 x.2).2 idx hidx
              refine ⟨env.X[idx]'hidx_lt, ⟨idx, hidx, by rw [List.getD_eq_getElem _ _ hidx_lt]⟩, ?_⟩
              rw [List.getD_eq_getElem _ _ (by simp [hidx_lt]), List.getElem_map]
            · rintro ⟨v, ⟨idx, hidx, rfl⟩, rfl⟩
              have hidx_lt : idx < env.X.length := (env.hR_val.2.2.1 x.1 x.2).2 idx hidx
              refine ⟨idx, hidx, ?_⟩
              rw [List.getD_eq_getElem _ _ (by simp [hidx_lt]), List.getElem_map,
                List.getD_eq_getElem _ _ hidx_lt] }
      have h1_sub : R1.HasModel (rocSubGraph env.G env.out.hLean.1.2.2.1 env.out.r env.out.dist env.out.high env.out.r) := by
        rcases hmod_sub with ⟨⟨br, h1, h2, h3, h4, h5⟩⟩
        have hmap_tf : (List.map (fun v => B.idxOf v) env.X).toFinset =
            Finset.image (fun v => B.idxOf v) env.X.toFinset := by
          ext x; simp [Finset.mem_image]
        exact ⟨⟨br, h1, h2, h3, fun u => by conv_lhs => rw [hmap_tf]; exact h4 u, h5⟩⟩
      exact hiso.hasModel_iff.mp h1_sub
    have hR2_det : (env.R.toRow (env.X.map fun v => B.idxOf v) hS_nd (by simpa using env.hR_val)).detail ≤ d' := by
      rw [ConcreteRow.toRow_detail]; exact le_trans env.hR_det hd_le_d'
    have hfol_r' := hfol_r
    rw [sepFun_root env.X env.out.r.1 env.out.high (bagFun env.out.D)] at hfol_r'
    have hmod_Jr : (env.R.toRow (env.X.map fun v => B.idxOf v) hS_nd (by simpa using env.hR_val)).HasModel
        (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 env.out.r.1 env.out.r.2).J :=
      (folio_eq_iff.mp hfol_r' _ hR2_det).mpr hmod_sub2
    -- Cast `env.X` back to `Vr.S` along `hVr_S`
    have hcast : ∀ {S₁ S₂ : List ℕ} (hS : S₁ = S₂) {h₁ : (S₁.map fun v => B.idxOf v).Nodup}
        {h₂ : (S₂.map fun v => B.idxOf v).Nodup} {hR₁ : env.R.IsValid (S₁.map fun v => B.idxOf v).length}
        {hR₂ : env.R.IsValid (S₂.map fun v => B.idxOf v).length},
        (env.R.toRow (S₁.map fun v => B.idxOf v) h₁ hR₁).HasModel
          (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 env.out.r.1 env.out.r.2).J →
        (env.R.toRow (S₂.map fun v => B.idxOf v) h₂ hR₂).HasModel
          (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 env.out.r.1 env.out.r.2).J := by
      intro S₁ S₂ hS _ _ _ _ h; subst hS; exact h
    exact hcast hVr_S.symm hmod_Jr
  refine ⟨by simp [hstkBag], by simp [hstkReq], by simp [stk0]; wr_omega, by simp [stk0]; wr_omega,
    ?_, by simp [stk0], ?_, ?_, Or.inr ⟨env.liftBase, List.mem_cons_self⟩,
    fun _ hw => absurd hw (Finset.notMem_empty _),
    fun _ hw => absurd hw (Finset.notMem_empty _),
    ?_, ?_, ?_, hroots, hjArr, Nat.le_add_right _ _, hfree0, hliftBnd, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by simp [stk0] at hi; wr_omega
    subst hi0
    have h0b : 0 < (stkBag.set 0 env.out.r.1).length := by simp [hstkBag, hk_pos]
    have h0r : 0 < (stkReq.set 0 env.liftBase).length := by simp [hstkReq, hk_pos]
    rw [List.getD_eq_getElem _ _ h0b, List.getD_eq_getElem _ _ h0r,
      List.getElem_set_self (by wr_omega), List.getElem_set_self (by wr_omega)]
    exact ⟨rfl, rfl⟩
  · intro t ht
    simp only [stk0, List.mem_singleton] at ht; subst ht
    exact ⟨Finset.notMem_empty _, Finset.disjoint_empty_right _⟩
  · intro i hi j hj hne
    simp [stk0] at hi hj; wr_omega
  · intro w hw hne
    rcases hw with hw | ⟨_, _, ht⟩
    · exact absurd hw (Finset.notMem_empty _)
    · simp only [stk0, List.mem_singleton] at ht
      exact absurd (congrArg Prod.fst ht) hne
  · intro t ht
    simp only [stk0, List.mem_singleton] at ht; subst ht
    exact ⟨hrReq_val, hrReq_mod, le_rfl⟩
  · have heV : rocAllCtxV (k := env.out.D.k) ∅ (fun _ => ⟨[], [], [], []⟩) = [] := by
      unfold rocAllCtxV; simp
    have heJ : rocAllCtxJ (k := env.out.D.k) ∅ (fun _ => ⟨[], [], [], []⟩) = [] := by
      unfold rocAllCtxJ; simp
    rw [heV, heJ]
    exact rt_traceArrInv_init env.hbCap env.hmCap hroots hjArr
  · simp only [rocStkReqsAssn, stk0, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Nat.add_sub_cancel_left]
    exact Assn.list_le_block rfl

/-- Pure state-transition lemma for one DFS step (`rocTraceStep`): pops the top entry
`(u, req, reqPtr)` from `stk = stkInit ++ [(u, req, reqPtr)]`, marks `u` visited with
`(req, out)`, pushes `pushed := rocChildTaskPtrs (chTasksPtr + 1) out.childTasks`, and updates
`(brId, roots, jArr, stkBag, stkReq, liftHp, usedBlk)`. -/
private lemma mem_rocChildTaskPtrs_fst_snd {p : ℕ} {ts : List (ℕ × LiftReq)}
    {t : ℕ × LiftReq × ℕ} (ht : t ∈ rocChildTaskPtrs p ts) : (t.1, t.2.1) ∈ ts := by
  induction ts generalizing p with
  | nil => simp [rocChildTaskPtrs] at ht
  | cons hd tl ih =>
    simp only [rocChildTaskPtrs, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih ht)

theorem rocTraceInv_step {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift)
    {vis : Finset (Fin env.out.D.k)}
    {stkInit : List (Fin env.out.D.k × LiftReq × ℕ)}
    {u : Fin env.out.D.k} {req : LiftReq} {reqPtr : ℕ}
    {reqOf : Fin env.out.D.k → LiftReq} {outOf : Fin env.out.D.k → BagLiftOut}
    {brId roots jArr brId' roots' jArr' stkBag stkReq : List ℕ}
    {liftHp freeRem liftBudU outPtr newHp : ℕ} {out : BagLiftOut} {usedBlk outHdr : Assn}
    (hI : RocTraceInv env vis (stkInit ++ [(u, req, reqPtr)]) reqOf outOf
      brId roots jArr stkBag stkReq liftHp freeRem usedBlk)
    (hstep : IsBagLiftStep (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 u.1 u.2)
      req env.R.graph.n env.R.graph.m out)
    (hliftBud : liftBudU ≤ rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u.1)
    (hout_lo : liftHp + 2 ≤ outPtr)
    (hout_hi : outPtr + out.encode.length ≤ newHp)
    (hnew_le : newHp ≤ liftHp + liftBudU)
    (harr' : RocTraceArrInv env.G.n env.R.graph.n env.R.graph.m
      (out.ctxV ++ rocAllCtxV vis outOf) (out.ctxJ ++ rocAllCtxJ vis outOf) brId' roots' jArr')
    (hroots' : roots'.length = env.bCap) (hjArr' : jArr'.length = env.mCap)
    (hout_split : Assn.list outPtr out.encode =
      outHdr * ((rocChildTaskPtrs (outPtr + 1 + 2 * out.ctxV.length + 1 + 2 * out.ctxE.length +
        1 + 2 * out.ctxJ.length + 1) out.childTasks).map fun t => Assn.list t.2.2 t.2.1.encode).prod) :
    let k := env.out.D.k
    let C := childrenFun env.out.par env.out.r.1 k u.1
    let chTasksPtr := outPtr + 1 + 2 * out.ctxV.length + 1 + 2 * out.ctxE.length + 1 + 2 * out.ctxJ.length
    let pushedRaw := rocChildTaskPtrs (chTasksPtr + 1) out.childTasks
    let pushed : List (Fin k × LiftReq × ℕ) :=
      pushedRaw.pmap (fun (t : ℕ × LiftReq × ℕ) ht =>
        have hc_lt : C.getD t.1 0 < k := by
          have ht_in : (t.1, t.2.1) ∈ out.childTasks := mem_rocChildTaskPtrs_fst_snd ht
          have h1 : t.1 < C.length := by
            have := (hstep.2.1 _ ht_in).1
            simpa [rocModelBagView, rocAssembledGraph_bagAssemblyView, C] using this
          exact (mem_childrenFun_iff.mp (by rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1)).1
        (⟨C.getD t.1 0, hc_lt⟩, t.2.1, t.2.2)) (fun _ ht => ht)
    let sp := stkInit.length
    let stkBag' := stkBag.take sp ++ (pushedRaw.map fun t => C.getD t.1 0) ++ stkBag.drop (sp + out.childTasks.length)
    let stkReq' := stkReq.take sp ++ (pushedRaw.map fun t => t.2.2) ++ stkReq.drop (sp + out.childTasks.length)
    let usedBlk' := usedBlk * Assn.list reqPtr req.encode *
      (liftHp ↦ outPtr) * (liftHp + 1 ↦ out.encode.length) *
      Assn.block (liftHp + 2) (outPtr - (liftHp + 2)) * outHdr *
      Assn.block (outPtr + out.encode.length) (newHp - (outPtr + out.encode.length))
    u ∉ vis ∧
    sp + out.childTasks.length ≤ k ∧
    RocTraceInv env (insert u vis) (stkInit ++ pushed)
      (Function.update reqOf u req) (Function.update outOf u out)
      brId' roots' jArr' stkBag' stkReq' newHp (freeRem - liftBudU) usedBlk' := by
  intro k C chTasksPtr pushedRaw pushed sp stkBag' stkReq' usedBlk'
  classical
  have hT := env.out.hLean.1.2.2.1
  rcases hI with ⟨hsbL, hsrL, hstkL, hcardL, hstkMatch, hstkNd, hstkVis, hstkDisj,
    hrootCl, hvisStep, hchCl, hparCl, hstkVal, harr, hrootsL, hjArrL, hlbLe, hfreeLe, hremLe, hheap⟩
  have htop_mem : (u, req, reqPtr) ∈ stkInit ++ [(u, req, reqPtr)] := by simp
  have hu_nvis : u ∉ vis := (hstkVis _ htop_mem).1
  have hu_disj_vis : Disjoint (rocSubNodes hT env.out.r u) vis := (hstkVis _ htop_mem).2
  have hpart := rocSubNodes_child_partition hT env.out.r env.out.hpar u
  -- Helper: every element of `pushedRaw` comes from `out.childTasks` with pointer inside `[chTasksPtr + 1, outPtr + out.encode.length]`
  have hpushedRaw_mem : ∀ {p : ℕ} {ts : List (ℕ × LiftReq)} {t : ℕ × LiftReq × ℕ},
      t ∈ rocChildTaskPtrs p ts →
      (t.1, t.2.1) ∈ ts ∧ p + 1 ≤ t.2.2 ∧
        t.2.2 + t.2.1.encode.length ≤ p + (ts.flatMap fun q => q.1 :: q.2.encode).length := by
    intro p ts
    induction ts generalizing p with
    | nil => intro t ht; simp [rocChildTaskPtrs] at ht
    | cons hd tl ih =>
      intro t ht
      simp only [rocChildTaskPtrs, List.mem_cons] at ht
      rcases ht with rfl | ht
      · refine ⟨List.mem_cons_self, le_rfl, ?_⟩
        simp only [List.flatMap_cons, List.length_append, List.length_cons]; wr_omega
      · obtain ⟨hm, hlo, hhi⟩ := ih ht
        refine ⟨List.mem_cons_of_mem _ hm, by wr_omega, ?_⟩
        simp only [List.flatMap_cons, List.length_append, List.length_cons]; wr_omega
  have hpushedRaw_map1 : ∀ (p : ℕ) (ts : List (ℕ × LiftReq)),
      (rocChildTaskPtrs p ts).map (fun t => (t.1, t.2.1)) = ts := by
    intro p ts; induction ts generalizing p with
    | nil => rfl
    | cons hd tl ih => simp [rocChildTaskPtrs, ih]
  have hpushed_len : pushed.length = out.childTasks.length := by
    dsimp only [pushed, pushedRaw]; rw [List.length_pmap, rocChildTaskPtrs_length]
  have hpushed_mem_iff : ∀ (c : Fin k) (r : LiftReq) (p : ℕ),
      (c, r, p) ∈ pushed ↔ ∃ q ∈ pushedRaw, C.getD q.1 0 = c.1 ∧ q.2.1 = r ∧ q.2.2 = p := by
    intro c r p
    simp only [pushed, List.mem_pmap]
    constructor
    · rintro ⟨q, hq, hEq⟩
      have h1 : C.getD q.1 0 = c.1 := by
        have := congrArg (fun x => x.1.1) hEq; simpa using this
      have h2 : q.2.1 = r := by
        have := congrArg (fun x => x.2.1) hEq; simpa using this
      have h3 : q.2.2 = p := by
        have := congrArg (fun x => x.2.2) hEq; simpa using this
      exact ⟨q, hq, h1, h2, h3⟩
    · rintro ⟨q, hq, h1, h2, h3⟩
      refine ⟨q, hq, ?_⟩
      ext
      · exact h1
      · exact h2
      · exact h3
  -- Every `t ∈ pushed` has `t.1` as a child of `u`, so `rocSubNodes t.1 ⊆ rocSubNodes u` and `u ∉ rocSubNodes t.1`
  have hpushed_child : ∀ t ∈ pushed, t.1.1 ∈ C ∧ t.1 ≠ u ∧
      rocSubNodes hT env.out.r t.1 ⊆ rocSubNodes hT env.out.r u ∧
      u ∉ rocSubNodes hT env.out.r t.1 := by
    intro t ht
    obtain ⟨q, hq, hq1, _, _⟩ := (hpushed_mem_iff t.1 t.2.1 t.2.2).mp ht
    have hq_in := (hpushedRaw_mem hq).1
    have hq_lt : q.1 < C.length := by
      have := (hstep.2.1 _ hq_in).1
      simpa [rocModelBagView, rocAssembledGraph_bagAssemblyView, C] using this
    have hc_mem : t.1.1 ∈ C := by
      rw [← hq1, List.getD_eq_getElem _ _ hq_lt]; exact List.getElem_mem hq_lt
    obtain ⟨_, hu_not, hsub⟩ := hpart.1 t.1.1 hc_mem
    exact ⟨hc_mem, fun hEq => hu_not (hEq ▸ mem_rocSubNodes_self hT env.out.r u), hsub, hu_not⟩
  -- Distinct elements of `pushed` have disjoint subtrees (and hence distinct bag IDs)
  have hpushed_disj : ∀ i (hi : i < pushed.length) j (hj : j < pushed.length), i ≠ j →
      Disjoint (rocSubNodes hT env.out.r (pushed[i]'hi).1) (rocSubNodes hT env.out.r (pushed[j]'hj).1) := by
    intro i hi j hj hne
    have hiR : i < pushedRaw.length := by simpa [pushed] using hi
    have hjR : j < pushedRaw.length := by simpa [pushed] using hj
    have hiT : i < out.childTasks.length := by simpa [pushedRaw, rocChildTaskPtrs_length] using hiR
    have hjT : j < out.childTasks.length := by simpa [pushedRaw, rocChildTaskPtrs_length] using hjR
    have hqi : (pushedRaw[i]'hiR).1 = (out.childTasks[i]'hiT).1 := by
      have h := congrArg (fun L => (L.getD i (0, req)).1) (hpushedRaw_map1 (chTasksPtr + 1) out.childTasks)
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hiR), List.getElem_map,
        List.getD_eq_getElem _ _ hiT] at h
      exact h
    have hqj : (pushedRaw[j]'hjR).1 = (out.childTasks[j]'hjT).1 := by
      have h := congrArg (fun L => (L.getD j (0, req)).1) (hpushedRaw_map1 (chTasksPtr + 1) out.childTasks)
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjR), List.getElem_map,
        List.getD_eq_getElem _ _ hjT] at h
      exact h
    have hcIdx_ne : (pushedRaw[i]'hiR).1 ≠ (pushedRaw[j]'hjR).1 := by
      rw [hqi, hqj]
      intro hEq
      have hnd := hstep.1
      have h1 : (out.childTasks.map Prod.fst)[i]'(by simp [hiT]) = (out.childTasks.map Prod.fst)[j]'(by simp [hjT]) := by
        simpa using hEq
      exact hne ((List.Nodup.getElem_inj_iff hnd).mp h1)
    have hqi_lt : (pushedRaw[i]'hiR).1 < C.length := by
      rw [hqi]
      have := (hstep.2.1 _ (List.getElem_mem hiT)).1
      simpa [rocModelBagView, rocAssembledGraph_bagAssemblyView, C] using this
    have hqj_lt : (pushedRaw[j]'hjR).1 < C.length := by
      rw [hqj]
      have := (hstep.2.1 _ (List.getElem_mem hjT)).1
      simpa [rocModelBagView, rocAssembledGraph_bagAssemblyView, C] using this
    have hc_ne : (pushed[i]'hi).1.1 ≠ (pushed[j]'hj).1.1 := by
      simp only [pushed, List.getElem_pmap]
      rw [List.getD_eq_getElem _ _ hqi_lt, List.getD_eq_getElem _ _ hqj_lt]
      intro hEq
      exact hcIdx_ne ((List.Nodup.getElem_inj_iff (childrenFun_nodup env.out.par env.out.r.1 k u.1)).mp hEq)
    have hci_mem := (hpushed_child _ (List.getElem_mem hi)).1
    have hcj_mem := (hpushed_child _ (List.getElem_mem hj)).1
    exact hpart.2.1 _ hci_mem _ hcj_mem hc_ne (pushed[i]'hi).1.2 (pushed[j]'hj).1.2
  -- Subtree disjointness across `stkInit ++ pushed`
  have hstk'_disj : ∀ i (hi : i < (stkInit ++ pushed).length) j (hj : j < (stkInit ++ pushed).length),
      i ≠ j → Disjoint (rocSubNodes hT env.out.r ((stkInit ++ pushed)[i]'hi).1)
        (rocSubNodes hT env.out.r ((stkInit ++ pushed)[j]'hj).1) := by
    have htop_disj : ∀ a (ha : a < stkInit.length),
        Disjoint (rocSubNodes hT env.out.r (stkInit[a]'ha).1) (rocSubNodes hT env.out.r u) := by
      intro a ha
      have h := hstkDisj a (by simp; wr_omega) stkInit.length (by simp) (by wr_omega)
      simpa [List.getElem_append_left ha] using h
    intro i hi j hj hne
    by_cases hi1 : i < stkInit.length <;> by_cases hj1 : j < stkInit.length
    · have h := hstkDisj i (by simp; wr_omega) j (by simp; wr_omega) hne
      simpa [List.getElem_append_left hi1, List.getElem_append_left hj1] using h
    · have hj2 : j - stkInit.length < pushed.length := by simp at hj; wr_omega
      simp only [List.getElem_append_left hi1, List.getElem_append_right (Nat.le_of_not_lt hj1)]
      exact (htop_disj i hi1).mono_right (hpushed_child _ (List.getElem_mem hj2)).2.2.1
    · have hi2 : i - stkInit.length < pushed.length := by simp at hi; wr_omega
      simp only [List.getElem_append_right (Nat.le_of_not_lt hi1), List.getElem_append_left hj1]
      exact (htop_disj j hj1).symm.mono_left (hpushed_child _ (List.getElem_mem hi2)).2.2.1
    · have hi2 : i - stkInit.length < pushed.length := by simp at hi; wr_omega
      have hj2 : j - stkInit.length < pushed.length := by simp at hj; wr_omega
      simp only [List.getElem_append_right (Nat.le_of_not_lt hi1),
        List.getElem_append_right (Nat.le_of_not_lt hj1)]
      exact hpushed_disj _ hi2 _ hj2 (by wr_omega)
  -- `stkInit ++ pushed` has nodup bag IDs and disjoint subtrees from `insert u vis`
  have hstk'_nd : ((stkInit ++ pushed).map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hEq
    by_contra hne
    have ha : a.1 < (stkInit ++ pushed).length := by simpa using a.2
    have hb : b.1 < (stkInit ++ pushed).length := by simpa using b.2
    have hdisj := hstk'_disj a.1 ha b.1 hb (Fin.val_ne_of_ne hne)
    have hvalEq : ((stkInit ++ pushed)[a.1]'ha).1 = ((stkInit ++ pushed)[b.1]'hb).1 := by
      dsimp only at hEq
      rw [List.getElem_map, List.getElem_map] at hEq; exact hEq
    exact Finset.disjoint_left.mp hdisj (mem_rocSubNodes_self hT env.out.r _)
      (hvalEq ▸ mem_rocSubNodes_self hT env.out.r _)
  have hstk'_vis : ∀ t ∈ stkInit ++ pushed,
      t.1 ∉ insert u vis ∧ Disjoint (rocSubNodes hT env.out.r t.1) (insert u vis) := by
    intro t ht
    have hdisj : Disjoint (rocSubNodes hT env.out.r t.1) (insert u vis) := by
      rw [Finset.disjoint_insert_right]
      rcases List.mem_append.mp ht with ht1 | ht2
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ht1
        have hdisj_u := hstkDisj idx (by simp; wr_omega) stkInit.length (by simp) (by wr_omega)
        simp only [List.getElem_append_left hidx, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero] at hdisj_u
        exact ⟨fun hu_in => Finset.disjoint_left.mp hdisj_u hu_in (mem_rocSubNodes_self hT env.out.r u),
          (hstkVis _ (List.mem_append_left _ (List.getElem_mem hidx))).2⟩
      · have hc := hpushed_child t ht2
        exact ⟨hc.2.2.2, hu_disj_vis.mono_left hc.2.2.1⟩
    exact ⟨fun hm => Finset.disjoint_left.mp hdisj (mem_rocSubNodes_self hT env.out.r t.1) hm, hdisj⟩
  -- Cardinality bound: `(insert u vis).card + (stkInit ++ pushed).length ≤ k`
  have hcard' : (insert u vis).card + (stkInit ++ pushed).length ≤ k := by
    let S := ((stkInit ++ pushed).map Prod.fst).toFinset
    have hdisjS : Disjoint (insert u vis) S := by
      rw [Finset.disjoint_right]
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact (hstk'_vis t ht).1
    have hcardS : S.card = (stkInit ++ pushed).length := by
      rw [List.toFinset_card_of_nodup hstk'_nd, List.length_map]
    calc (insert u vis).card + (stkInit ++ pushed).length
        = (insert u vis).card + S.card := by rw [hcardS]
      _ = (insert u vis ∪ S).card := (Finset.card_union_of_disjoint hdisjS).symm
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := Fintype.card_fin k
  have hsp_le : sp + out.childTasks.length ≤ k := by
    have : (stkInit ++ pushed).length = sp + out.childTasks.length := by
      simp [sp, hpushed_len]
    wr_omega
  -- `stkBag'` / `stkReq'` lengths and alignment
  have hsbL' : stkBag'.length = k := by
    simp [stkBag', pushedRaw, rocChildTaskPtrs_length, hsbL]; wr_omega
  have hsrL' : stkReq'.length = k := by
    simp [stkReq', pushedRaw, rocChildTaskPtrs_length, hsrL]; wr_omega
  have hstkMatch' : ∀ i (hi : i < (stkInit ++ pushed).length),
      stkBag'.getD i 0 = ((stkInit ++ pushed)[i]'hi).1.1 ∧
      stkReq'.getD i 0 = ((stkInit ++ pushed)[i]'hi).2.2 := by
    intro i hi
    have hi_sb : i < stkBag'.length := by wr_omega
    have hi_sr : i < stkReq'.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hi_sb, List.getD_eq_getElem _ _ hi_sr]
    by_cases hi1 : i < sp
    · have hi1' : i < (stkBag.take sp).length := by simp [hsbL]; wr_omega
      have hi1'' : i < (stkReq.take sp).length := by simp [hsrL]; wr_omega
      have hm := hstkMatch i (by simp; wr_omega)
      simp only [stkBag', stkReq', List.append_assoc, List.getElem_append_left hi1',
        List.getElem_append_left hi1'', List.getElem_take, List.getElem_append_left hi1]
      rw [← List.getD_eq_getElem stkBag 0 (by wr_omega), ← List.getD_eq_getElem stkReq 0 (by wr_omega)]
      simpa [List.getElem_append_left hi1] using hm
    · have hi2 : i - sp < pushed.length := by simp at hi; wr_omega
      have hi2R : i - sp < pushedRaw.length := by simpa [pushed] using hi2
      have hlenB : (stkBag.take sp).length = sp := by simp [hsbL]; wr_omega
      have hlenR : (stkReq.take sp).length = sp := by simp [hsrL]; wr_omega
      simp only [stkBag', stkReq', List.append_assoc,
        List.getElem_append_right (by wr_omega : (stkBag.take sp).length ≤ i),
        List.getElem_append_right (by wr_omega : (stkReq.take sp).length ≤ i),
        hlenB, hlenR, List.getElem_append_left (by simp [hi2R] : i - sp < (pushedRaw.map fun t => C.getD t.1 0).length),
        List.getElem_append_left (by simp [hi2R] : i - sp < (pushedRaw.map fun t => t.2.2).length),
        List.getElem_map, List.getElem_append_right (Nat.le_of_not_lt hi1)]
      simp only [pushed, List.getElem_pmap, sp, and_self]
  -- `rocAllCtxV` / `rocAllCtxJ` permutation on `insert u vis`
  have hallV_perm : ∀ p, p ∈ rocAllCtxV (insert u vis) (Function.update outOf u out) ↔
      p ∈ out.ctxV ++ rocAllCtxV vis outOf := by
    intro p
    simp only [rocAllCtxV, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, Finset.mem_insert]
    constructor
    · rintro ⟨w, rfl | hw, hp⟩
      · left; simpa using hp
      · right; refine ⟨w, hw, ?_⟩
        have hne : w ≠ u := fun h => hu_nvis (h ▸ hw)
        simpa [Function.update_of_ne hne] using hp
    · rintro (hp | ⟨w, hw, hp⟩)
      · exact ⟨u, Or.inl rfl, by simpa using hp⟩
      · have hne : w ≠ u := fun h => hu_nvis (h ▸ hw)
        exact ⟨w, Or.inr hw, by simpa [Function.update_of_ne hne] using hp⟩
  have hallJ_perm : ∀ p, p ∈ rocAllCtxJ (insert u vis) (Function.update outOf u out) ↔
      p ∈ out.ctxJ ++ rocAllCtxJ vis outOf := by
    intro p
    simp only [rocAllCtxJ, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, Finset.mem_insert]
    constructor
    · rintro ⟨w, rfl | hw, hp⟩
      · left; simpa using hp
      · right; refine ⟨w, hw, ?_⟩
        have hne : w ≠ u := fun h => hu_nvis (h ▸ hw)
        simpa [Function.update_of_ne hne] using hp
    · rintro (hp | ⟨w, hw, hp⟩)
      · exact ⟨u, Or.inl rfl, by simpa using hp⟩
      · have hne : w ≠ u := fun h => hu_nvis (h ▸ hw)
        exact ⟨w, Or.inr hw, by simpa [Function.update_of_ne hne] using hp⟩
  -- Remaining heap bound
  have hrem_split : rocRemHeap env vis =
      rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u.1 + rocRemHeap env (insert u vis) := by
    unfold rocRemHeap
    have hmem : u ∈ (Finset.univ \ vis : Finset (Fin k)) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_nvis⟩
    have her : (Finset.univ \ vis : Finset (Fin k)).erase u = Finset.univ \ insert u vis := by
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    rw [← Finset.add_sum_erase _ _ hmem, her]
  -- Heap assertion preservation
  have hheap' : rocStkReqsAssn (stkInit ++ pushed) * usedBlk' ≤ Assn.block env.liftBase (newHp - env.liftBase) := by
    have hstk_sp1 : rocStkReqsAssn (stkInit ++ [(u, req, reqPtr)]) =
        rocStkReqsAssn stkInit * Assn.list reqPtr req.encode := by
      simp [rocStkReqsAssn]
    have hstk_sp2 : rocStkReqsAssn (stkInit ++ pushed) =
        rocStkReqsAssn stkInit *
        (pushedRaw.map fun t => Assn.list t.2.2 t.2.1.encode).prod := by
      simp only [rocStkReqsAssn, List.map_append, List.prod_append, pushed, List.map_pmap, List.pmap_eq_map]
    have hstep_blk : (liftHp ↦ outPtr) * (liftHp + 1 ↦ out.encode.length) *
        Assn.block (liftHp + 2) (outPtr - (liftHp + 2)) *
        Assn.list outPtr out.encode *
        Assn.block (outPtr + out.encode.length) (newHp - (outPtr + out.encode.length)) ≤
        Assn.block liftHp (newHp - liftHp) := by
      have hp01 : (liftHp ↦ outPtr) * (liftHp + 1 ↦ out.encode.length) ≤ Assn.block liftHp 2 := by
        have h : (liftHp ↦ outPtr) * (liftHp + 1 ↦ out.encode.length) =
            Assn.list liftHp [outPtr, out.encode.length] := by simp
        rw [h]; exact Assn.list_le_block rfl
      have h1 : liftHp + (outPtr - liftHp) = outPtr := by wr_omega
      have h2 : liftHp + ((outPtr - liftHp) + out.encode.length) = outPtr + out.encode.length := by wr_omega
      have hb01 : Assn.block liftHp 2 * Assn.block (liftHp + 2) (outPtr - (liftHp + 2)) =
          Assn.block liftHp (outPtr - liftHp) := by
        rw [← Assn.block_add liftHp 2 (outPtr - (liftHp + 2))]; congr 1; wr_omega
      have hb12 : Assn.block liftHp (outPtr - liftHp) * Assn.block outPtr out.encode.length =
          Assn.block liftHp ((outPtr - liftHp) + out.encode.length) := by
        rw [Assn.block_add, h1]
      have hb23 : Assn.block liftHp ((outPtr - liftHp) + out.encode.length) *
            Assn.block (outPtr + out.encode.length) (newHp - (outPtr + out.encode.length)) =
          Assn.block liftHp (newHp - liftHp) := by
        conv_rhs => rw [show newHp - liftHp = ((outPtr - liftHp) + out.encode.length) +
          (newHp - (outPtr + out.encode.length)) by wr_omega, Assn.block_add, h2]
      calc _ ≤ Assn.block liftHp 2 * Assn.block (liftHp + 2) (outPtr - (liftHp + 2)) *
            Assn.block outPtr out.encode.length *
            Assn.block (outPtr + out.encode.length) (newHp - (outPtr + out.encode.length)) := by
            exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hp01 le_rfl)
              (Assn.list_le_block rfl)) le_rfl
        _ = Assn.block liftHp (newHp - liftHp) := by
            rw [hb01, hb12, hb23]
    have hrearr : rocStkReqsAssn (stkInit ++ pushed) * usedBlk' =
        (rocStkReqsAssn (stkInit ++ [(u, req, reqPtr)]) * usedBlk) *
        ((liftHp ↦ outPtr) * (liftHp + 1 ↦ out.encode.length) *
          Assn.block (liftHp + 2) (outPtr - (liftHp + 2)) *
          Assn.list outPtr out.encode *
          Assn.block (outPtr + out.encode.length) (newHp - (outPtr + out.encode.length))) := by
      rw [hstk_sp1, hstk_sp2, hout_split]
      dsimp only [usedBlk', chTasksPtr, pushedRaw]; ac_rfl
    rw [hrearr]
    have h3 : env.liftBase + (liftHp - env.liftBase) = liftHp := by wr_omega
    have hb_all : Assn.block env.liftBase (liftHp - env.liftBase) * Assn.block liftHp (newHp - liftHp) =
        Assn.block env.liftBase (newHp - env.liftBase) := by
      rw [show newHp - env.liftBase = (liftHp - env.liftBase) + (newHp - liftHp) by wr_omega,
        Assn.block_add, h3]
    calc _ ≤ Assn.block env.liftBase (liftHp - env.liftBase) * Assn.block liftHp (newHp - liftHp) :=
          Assn.mul_le_mul_of_le hheap hstep_blk
      _ = Assn.block env.liftBase (newHp - env.liftBase) := hb_all
  -- Now assemble all conjuncts of `RocTraceInv`
  refine ⟨hu_nvis, hsp_le, hsbL', hsrL', by wr_omega, hcard', hstkMatch', hstk'_nd, hstk'_vis,
    hstk'_disj, ?_, ?_, ?_, ?_, ?_, rt_traceArrInv_perm hallV_perm hallJ_perm harr',
    hroots', hjArr', by wr_omega, by wr_omega, by wr_omega, hheap'⟩
  · -- Root closure
    rcases hrootCl with ⟨hr_vis, hr_req⟩ | ⟨p, hp⟩
    · left
      have hne : env.out.r ≠ u := fun h => hu_nvis (h ▸ hr_vis)
      exact ⟨Finset.mem_insert_of_mem hr_vis, by simp [Function.update_of_ne hne, hr_req]⟩
    · rcases List.mem_append.mp hp with hp1 | hp2
      · exact Or.inr ⟨p, List.mem_append_left _ hp1⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp2
        rcases hp2 with ⟨rfl, rfl, _⟩
        exact Or.inl ⟨Finset.mem_insert_self _ _, by simp⟩
  · -- `IsBagLiftStep` on `insert u vis`
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simpa using hstep
    · have hne : w ≠ u := fun h => hu_nvis (h ▸ hw)
      simpa [Function.update_of_ne hne] using hvisStep w hw
  · -- Child closure on `insert u vis`
    intro w hw q hq
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [Function.update_self] at hq
      have hq_lt : q.1 < C.length := by
        have := (hstep.2.1 q hq).1
        simpa [rocModelBagView, rocAssembledGraph_bagAssemblyView, C] using this
      have hc_lt : C.getD q.1 0 < k :=
        (mem_childrenFun_iff.mp (by rw [List.getD_eq_getElem _ _ hq_lt]; exact List.getElem_mem hq_lt)).1
      refine ⟨hc_lt, Or.inr ?_⟩
      -- Find `(q.1, q.2, p) ∈ pushedRaw` via `hpushedRaw_map1`
      have hmem_map : q ∈ pushedRaw.map (fun t => (t.1, t.2.1)) := by
        rw [hpushedRaw_map1]; exact hq
      obtain ⟨t, ht, htEq⟩ := List.mem_map.mp hmem_map
      have ht1 : t.1 = q.1 := congrArg Prod.fst htEq
      have ht2 : t.2.1 = q.2 := congrArg Prod.snd htEq
      refine ⟨t.2.2, List.mem_append_right _ ((hpushed_mem_iff ⟨C.getD q.1 0, hc_lt⟩ q.2 t.2.2).mpr
        ⟨t, ht, by simp [ht1], ht2, rfl⟩)⟩
    · have hne : w ≠ u := fun h => hu_nvis (h ▸ hw)
      simp only [Function.update_of_ne hne] at hq
      obtain ⟨hc_lt, hcl⟩ := hchCl w hw q hq
      refine ⟨hc_lt, ?_⟩
      rcases hcl with ⟨hc_vis, hc_req⟩ | ⟨p, hp⟩
      · have hc_ne : (⟨(childrenFun env.out.par env.out.r.1 k w.1).getD q.1 0, hc_lt⟩ : Fin k) ≠ u :=
          fun h => hu_nvis (h ▸ hc_vis)
        exact Or.inl ⟨Finset.mem_insert_of_mem hc_vis, by rw [Function.update_of_ne hc_ne, hc_req]⟩
      · rcases List.mem_append.mp hp with hp1 | hp2
        · exact Or.inr ⟨p, List.mem_append_left _ hp1⟩
        · simp only [List.mem_singleton, Prod.mk.injEq] at hp2
          rcases hp2 with ⟨huEq, hqEq, _⟩
          have hfin : (⟨(childrenFun env.out.par env.out.r.1 k w.1).getD q.1 0, hc_lt⟩ : Fin k) = u := huEq
          exact Or.inl ⟨hfin ▸ Finset.mem_insert_self _ _, by rw [hfin, Function.update_self, hqEq]⟩
  · -- Parent closure on `insert u vis ∪ (stkInit ++ pushed)`
    intro w hw hne_r
    have hcase : (w ∈ vis ∨ ∃ r p, (w, r, p) ∈ stkInit ++ [(u, req, reqPtr)]) ∨
        ∃ r p, (w, r, p) ∈ pushed := by
      rcases hw with hwV | ⟨r, p, hwS⟩
      · rcases Finset.mem_insert.mp hwV with rfl | hwV'
        · exact Or.inl (Or.inr ⟨req, reqPtr, List.mem_append_right _ List.mem_cons_self⟩)
        · exact Or.inl (Or.inl hwV')
      · rcases List.mem_append.mp hwS with hs1 | hs2
        · exact Or.inl (Or.inr ⟨r, p, List.mem_append_left _ hs1⟩)
        · exact Or.inr ⟨r, p, hs2⟩
    rcases hcase with hOld | ⟨r, p, hNew⟩
    · obtain ⟨hp_lt, hp_vis, cIdx, hcIdx, hget, hcl⟩ := hparCl w hOld hne_r
      have hpw_ne : (⟨env.out.par.getD w.1 0, hp_lt⟩ : Fin k) ≠ u := fun h => hu_nvis (h ▸ hp_vis)
      refine ⟨hp_lt, Finset.mem_insert_of_mem hp_vis, cIdx, hcIdx, hget, ?_⟩
      simp only [Function.update_of_ne hpw_ne]
      rcases hcl with ⟨hw_vis, htask⟩ | ⟨r0, p0, hp0, htask⟩
      · have hw_ne : w ≠ u := fun h => hu_nvis (h ▸ hw_vis)
        exact Or.inl ⟨Finset.mem_insert_of_mem hw_vis, by simpa [Function.update_of_ne hw_ne] using htask⟩
      · rcases List.mem_append.mp hp0 with hp1 | hp2
        · exact Or.inr ⟨r0, p0, List.mem_append_left _ hp1, htask⟩
        · simp only [List.mem_singleton, Prod.mk.injEq] at hp2
          rcases hp2 with ⟨rfl, rfl, _⟩
          exact Or.inl ⟨Finset.mem_insert_self _ _, by simpa using htask⟩
    · -- `w` is a newly pushed child of `u`
      obtain ⟨q, hq, hq1, hq2, _⟩ := (hpushed_mem_iff w r p).mp hNew
      have hq_in := (hpushedRaw_mem hq).1
      have hq_lt : q.1 < C.length := by
        have := (hstep.2.1 _ hq_in).1
        simpa [rocModelBagView, rocAssembledGraph_bagAssemblyView, C] using this
      have hc_mem : w.1 ∈ C := by
        rw [← hq1, List.getD_eq_getElem _ _ hq_lt]; exact List.getElem_mem hq_lt
      have hpar_eq : env.out.par.getD w.1 0 = u.1 := (mem_childrenFun_iff.mp hc_mem).2.2
      have hp_lt : env.out.par.getD w.1 0 < k := by rw [hpar_eq]; exact u.2
      have hpw_eq : (⟨env.out.par.getD w.1 0, hp_lt⟩ : Fin k) = u := Fin.ext hpar_eq
      have hq_lt' : q.1 < (childrenFun env.out.par env.out.r.1 k (env.out.par.getD w.1 0)).length := by
        rw [hpar_eq]; exact hq_lt
      have hq1' : (childrenFun env.out.par env.out.r.1 k (env.out.par.getD w.1 0)).getD q.1 0 = w.1 := by
        rw [hpar_eq]; exact hq1
      refine ⟨hp_lt, hpw_eq ▸ Finset.mem_insert_self _ _, q.1, hq_lt', hq1',
        Or.inr ⟨r, p, List.mem_append_right _ hNew, ?_⟩⟩
      rw [hpw_eq, Function.update_self, ← hq2]; exact hq_in
  · -- Validity, realization, and pointer bound on `stkInit ++ pushed`
    intro t ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · obtain ⟨h1, h2, h3⟩ := hstkVal t (List.mem_append_left _ ht1)
      exact ⟨h1, h2, by wr_omega⟩
    · obtain ⟨q, hq, hq1, hq2, hq3⟩ := (hpushed_mem_iff t.1 t.2.1 t.2.2).mp ht2
      obtain ⟨hq_in, _, hq_hi⟩ := hpushedRaw_mem hq
      have hq_lt : q.1 < C.length := by
        have := (hstep.2.1 _ hq_in).1
        simpa [rocModelBagView, rocAssembledGraph_bagAssemblyView, C] using this
      have hstep_q := hstep.2.1 _ hq_in
      have hchild := rocLiftReq_hasModel_child env.hG env.hXnd env.out env.hinv env.hfl0 u.2 hq_lt
        hstep_q.2.1 hstep_q.2.2
      have ht_fin : (⟨C.getD q.1 0, (mem_childrenFun_iff.mp (by rw [List.getD_eq_getElem _ _ hq_lt]; exact List.getElem_mem hq_lt)).1⟩ : Fin k) = t.1 :=
        Fin.ext hq1
      have hvalid_t : t.2.1.IsValid (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 t.1.1 t.1.2).S.length
          (rowsOrCliqueD' env.d env.h) env.R.graph.n env.R.graph.m ∧
          ∃ hR : t.2.1.row.IsValid (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 t.1.1 t.1.2).S.length,
            (t.2.1.row.toRow ((rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 t.1.1 t.1.2).S.map fun v =>
              (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 t.1.1 t.1.2).B.idxOf v)
              (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 t.1.1 t.1.2).hS_ren_nd
              (by simpa using hR)).HasModel
              (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 t.1.1 t.1.2).J := by
        have h1 := hchild
        dsimp only at h1
        rw [← hq2]
        have hcast : ∀ {c₁ c₂ : ℕ} (hc : c₁ = c₂) {h₁ : c₁ < k} {h₂ : c₂ < k},
            (q.2.1.IsValid (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 c₁ h₁).S.length
              (rowsOrCliqueD' env.d env.h) env.R.graph.n env.R.graph.m ∧
              ∃ hR : q.2.1.row.IsValid (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 c₁ h₁).S.length,
                (q.2.1.row.toRow ((rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 c₁ h₁).S.map fun v =>
                  (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 c₁ h₁).B.idxOf v)
                  (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 c₁ h₁).hS_ren_nd
                  (by simpa using hR)).HasModel
                  (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 c₁ h₁).J) →
            (q.2.1.IsValid (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 c₂ h₂).S.length
              (rowsOrCliqueD' env.d env.h) env.R.graph.n env.R.graph.m ∧
              ∃ hR : q.2.1.row.IsValid (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 c₂ h₂).S.length,
                (q.2.1.row.toRow ((rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 c₂ h₂).S.map fun v =>
                  (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 c₂ h₂).B.idxOf v)
                  (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 c₂ h₂).hS_ren_nd
                  (by simpa using hR)).HasModel
                  (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 c₂ h₂).J) := by
          intro c₁ c₂ hc _ _ h; subst hc; exact h
        exact hcast hq1 h1
      have hout_len : out.encode.length =
          1 + 2 * out.ctxV.length + (1 + 2 * out.ctxE.length) + (1 + 2 * out.ctxJ.length) + 1 +
          (out.childTasks.flatMap fun x => x.1 :: x.2.encode).length := by
        unfold BagLiftOut.encode rocEncPairs
        simp only [List.length_append, List.length_cons, List.length_nil, length_edgeCells]
        wr_omega
      refine ⟨hvalid_t.1, hvalid_t.2, ?_⟩
      rw [← hq2, ← hq3]
      dsimp only [chTasksPtr] at hq_hi
      wr_omega

/-- When the DFS stack becomes empty (`stk = []`), `RocTraceInv` closes `IsClosedTrace`, yields
the `rocRunBranchBfs` preconditions and join-edge array validity, and collapses `usedBlk` to
`Assn.block env.liftBase (liftHp - env.liftBase)`. -/
theorem rocTraceInv_done {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift)
    {vis : Finset (Fin env.out.D.k)}
    {reqOf : Fin env.out.D.k → LiftReq} {outOf : Fin env.out.D.k → BagLiftOut}
    {brId roots jArr stkBag stkReq : List ℕ}
    {liftHp freeRem : ℕ} {usedBlk : Assn}
    (hI : RocTraceInv env vis [] reqOf outOf brId roots jArr stkBag stkReq liftHp freeRem usedBlk) :
    env.rTail ≤ freeRem ∧
    liftHp + env.rTail ≤ env.liftBound ∧
    usedBlk ≤ Assn.block env.liftBase (liftHp - env.liftBase) ∧
    ∃ Bs : List (Finset ℕ),
      Bs.length = env.R.graph.n ∧
      brId.length = env.G.n ∧
      (∀ u (hu : u < Bs.length),
        Bs[u]'hu ⊆ Finset.range env.G.n ∧ env.G.IsConnectedSet ((Bs[u]'hu) : Set ℕ) ∧
        roots.getD u 0 ∈ Bs[u]'hu ∧
        ∀ v < env.G.n, brId.getD v 0 = u + 1 ↔ v ∈ Bs[u]'hu) ∧
      (∀ u (hu : u < Bs.length) v (hv : v < Bs.length), u ≠ v → Disjoint (Bs[u]'hu) (Bs[v]'hv)) ∧
      (∀ (Qs Ts : List (List ℕ)),
        Qs.length = Bs.length → Ts.length = Bs.length →
        (∀ u (hu : u < Bs.length),
          (Qs.getD u []).Nodup ∧ (Qs.getD u []).toFinset = Bs[u]'hu ∧
          IsBranchTree env.G (Bs[u]'hu) (Ts.getD u [])) →
        RowWitness.IsValid env.G env.X env.R ⟨Qs, Ts, jArr.take env.R.graph.m⟩) := by
  rcases hI with ⟨_, _, _, _, _, _, _, _, hrootCl, hvisStep, hchCl, hparCl, _, harr, _, _, _, hfreeLe, hremLe, hheap⟩
  have hblk : usedBlk ≤ Assn.block env.liftBase (liftHp - env.liftBase) := by
    simpa [rocStkReqsAssn] using hheap
  have hcl : IsClosedTrace env.hG env.hXnd env.out env.hinv env.hfl0
      (numBr := env.R.graph.n) (numJn := env.R.graph.m) vis reqOf outOf := by
    refine ⟨?_, hvisStep, ?_, ?_⟩
    · rcases hrootCl with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · simp at h
    · intro w hw q hq
      obtain ⟨hc, h1 | ⟨_, h2⟩⟩ := hchCl w hw q hq
      · exact ⟨hc, h1⟩
      · simp at h2
    · intro w hw hne
      obtain ⟨hp_lt, hp_vis, cIdx, hcIdx, hget, h1 | ⟨_, _, h2, _⟩⟩ := hparCl w (Or.inl hw) hne
      · exact ⟨hp_lt, hp_vis, cIdx, hcIdx, hget, h1.2⟩
      · simp at h2
  have hreq_r : reqOf env.out.r = rocRootLiftReq env.R := by
    rcases hrootCl with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · simp at h
  obtain ⟨allV, allE, allJ, hspan, hallV_iff, hallJ_iff⟩ :=
    rocTrace_isBranchSpanning_of_closed env.hG env.hXnd env.out env.hinv env.hfl0 hcl
  have hallV : ∀ p, p ∈ allV ↔ p ∈ rocAllCtxV vis outOf := by
    intro p; rw [hallV_iff]
    simp only [rocAllCtxV, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
  have hallJ : ∀ p, p ∈ allJ ↔ p ∈ rocAllCtxJ vis outOf := by
    intro p; rw [hallJ_iff]
    simp only [rocAllCtxJ, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
  have harr_tl := rt_traceArrInv_perm hallV hallJ harr
  obtain ⟨Bs, hBsLen, hBsProps5, hBsDisj, hJoin⟩ :=
    rocTrace_to_bfs_and_witness (hreq_r ▸ hspan) harr_tl
  have hBsProps : ∀ u (hu : u < Bs.length),
      Bs[u]'hu ⊆ Finset.range env.G.n ∧ env.G.IsConnectedSet ((Bs[u]'hu) : Set ℕ) ∧
      roots.getD u 0 ∈ Bs[u]'hu ∧
      ∀ v < env.G.n, brId.getD v 0 = u + 1 ↔ v ∈ Bs[u]'hu := fun u hu => by
    obtain ⟨h1, h2, h3, h4, _⟩ := hBsProps5 u hu
    have hrt_eq : (roots.take env.R.graph.n).getD u 0 = roots.getD u 0 := by
      have hrl := harr.2.1
      rw [List.getD_eq_getElem _ _ (by simp [hrl, hBsLen ▸ hu]), List.getElem_take,
        List.getD_eq_getElem _ _ (by wr_omega)]
    rw [hrt_eq] at h3
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨by wr_omega, by wr_omega, hblk, Bs, hBsLen, harr.1, hBsProps, hBsDisj, ?_⟩
  intro Qs Ts hQs hTs hQT
  exact rocRowWitness_of_bfs_direct env.hR_val hBsLen
    (fun u hu => (hBsProps5 u hu).1) (fun u hu => (hBsProps5 u hu).2.2.2.2) hBsDisj
    (by wr_omega) (by wr_omega) harr.2.2.1 hQT hJoin

/-! ## Section 2: DFS step (`rocTraceStep`) and DFS loop (`rocTraceOneRow`) -/

/-- Second half of one DFS lift step: applies `out.ctxV`/`out.ctxJ` to `(brId, roots, jArr)`,
pushes `out.childTasks` onto `(stkBag, stkReq)` starting at `sp`, and updates `mem[st2..st2+1]`. -/
wram_def rocTraceStepApplyPush (applyCtxP pushChP : ℕ) (trCtx, st2, u, sp, outP, newHp) {
  brIdA := mem[trCtx + 8]
  rootsA := mem[trCtx + 9]
  jArrA := mem[trCtx + 10]
  chTP := applyCtxP(outP, brIdA, rootsA, jArrA)
  chOff := mem[trCtx + 6]
  chVal := mem[trCtx + 7]
  stkBag := mem[trCtx + 11]
  stkReq := mem[trCtx + 12]
  sp2 := pushChP(chOff, chVal, u, chTP, stkBag, stkReq, sp)
  mem[st2] := sp2
  mem[st2 + 1] := newHp
  return 0
}

/-- Named input for `rocTraceStepApplyPushSpec`. -/
structure RocTraceApplyPushInput where
  n : ℕ
  b : ℕ
  m₀ : ℕ
  k : ℕ
  u : ℕ
  sp : ℕ
  outP : ℕ
  newHp : ℕ
  trCtx : ℕ
  st2 : ℕ
  chOff : ℕ
  chVal : ℕ
  brIdA : ℕ
  rootsA : ℕ
  jArrA : ℕ
  stkBagA : ℕ
  stkReqA : ℕ
  s0 : ℕ
  s1 : ℕ
  chFun : ℕ → List ℕ
  accV : List (ℕ × ℕ)
  accJ : List (ℕ × ℕ)
  out : BagLiftOut
  brId : List ℕ
  roots : List ℕ
  jArr : List ℕ
  stkBag : List ℕ
  stkReq : List ℕ

/-- Bundled pure precondition of `rocTraceStepApplyPush`. -/
def RocStepApplyPushPre (w : ℕ) (inp : RocTraceApplyPushInput) : Prop :=
  inp.u < inp.k ∧
  RocTraceArrInv inp.n inp.b inp.m₀ inp.accV inp.accJ inp.brId inp.roots inp.jArr ∧
  (∀ p ∈ inp.out.ctxV, p.1 < inp.b ∧ p.2 < inp.n) ∧
  (∀ p ∈ inp.out.ctxJ, p.1 < inp.m₀) ∧
  (∀ t ∈ inp.out.childTasks, t.1 < (inp.chFun inp.u).length) ∧
  inp.sp + inp.out.childTasks.length ≤ inp.stkBag.length ∧
  inp.stkReq.length = inp.stkBag.length ∧
  inp.trCtx + 13 < 2 ^ w ∧
  inp.st2 + 2 < 2 ^ w ∧
  inp.chOff + inp.k + 1 < 2 ^ w ∧
  inp.chVal + start inp.chFun inp.k < 2 ^ w ∧
  inp.outP + inp.out.encode.length < 2 ^ w ∧
  inp.brIdA + inp.n < 2 ^ w ∧
  inp.rootsA + inp.roots.length < 2 ^ w ∧
  inp.jArrA + inp.jArr.length < 2 ^ w ∧
  inp.stkBagA + inp.stkBag.length < 2 ^ w ∧
  inp.stkReqA + inp.stkReq.length < 2 ^ w ∧
  inp.b + 1 < 2 ^ w ∧ inp.newHp < 2 ^ w ∧ 1 < 2 ^ w

/-- Specification of `rocTraceStepApplyPush`. -/
def rocTraceStepApplyPushSpec (w : ℕ) : Spec RocTraceApplyPushInput where
  pre := fun inp args =>
    ⌜args = [inp.trCtx, inp.st2, inp.u, inp.sp, inp.outP, inp.newHp] ∧
      RocStepApplyPushPre w inp⌝ *
    Assn.list (inp.trCtx + 6)
      [inp.chOff, inp.chVal, inp.brIdA, inp.rootsA, inp.jArrA, inp.stkBagA, inp.stkReqA] *
    Assn.adj inp.chOff inp.chVal inp.k inp.chFun *
    Assn.list inp.outP inp.out.encode *
    Assn.list inp.brIdA inp.brId *
    Assn.list inp.rootsA inp.roots *
    Assn.list inp.jArrA inp.jArr *
    Assn.list inp.stkBagA inp.stkBag *
    Assn.list inp.stkReqA inp.stkReq *
    (inp.st2 ↦ inp.s0) * ((inp.st2 + 1) ↦ inp.s1) *
    $ (rocApplyLiftCtxCost inp.out + rocPushChildrenCost inp.out.childTasks + 100 : ℤ)
  post := fun inp args v => ⨆ (brId' : List ℕ) (roots' : List ℕ) (jArr' : List ℕ),
    let chTasksPtr := inp.outP + 1 + 2 * inp.out.ctxV.length + 1 + 2 * inp.out.ctxE.length +
      1 + 2 * inp.out.ctxJ.length
    let pushed := rocChildTaskPtrs (chTasksPtr + 1) inp.out.childTasks
    let newBags := pushed.map fun t => (inp.chFun inp.u).getD t.1 0
    let newReqs := pushed.map fun t => t.2.2
    ⌜args = [inp.trCtx, inp.st2, inp.u, inp.sp, inp.outP, inp.newHp] ∧ v = 0 ∧
      roots'.length = inp.roots.length ∧ jArr'.length = inp.jArr.length ∧
      RocTraceArrInv inp.n inp.b inp.m₀ (inp.out.ctxV ++ inp.accV) (inp.out.ctxJ ++ inp.accJ)
        brId' roots' jArr'⌝ *
    Assn.list (inp.trCtx + 6)
      [inp.chOff, inp.chVal, inp.brIdA, inp.rootsA, inp.jArrA, inp.stkBagA, inp.stkReqA] *
    Assn.adj inp.chOff inp.chVal inp.k inp.chFun *
    Assn.list inp.outP inp.out.encode *
    Assn.list inp.brIdA brId' *
    Assn.list inp.rootsA roots' *
    Assn.list inp.jArrA jArr' *
    Assn.list inp.stkBagA (inp.stkBag.take inp.sp ++ newBags ++ inp.stkBag.drop (inp.sp + inp.out.childTasks.length)) *
    Assn.list inp.stkReqA (inp.stkReq.take inp.sp ++ newReqs ++ inp.stkReq.drop (inp.sp + inp.out.childTasks.length)) *
    (inp.st2 ↦ (inp.sp + inp.out.childTasks.length)) * ((inp.st2 + 1) ↦ inp.newHp)

private lemma rocEncPairs_length (ps : List (ℕ × ℕ)) :
    (rocEncPairs ps).length = 1 + 2 * ps.length := by
  unfold rocEncPairs; simp [length_edgeCells]; wr_omega

theorem rocTraceStepApplyPush_meets {w : ℕ} {p : Program} {f applyCtxP pushChP : ℕ}
    (hp : p.procs[f]? = some (rocTraceStepApplyPush applyCtxP pushChP))
    (happ : Meets w p applyCtxP (rocApplyLiftCtxSpec w))
    (hpush : Meets w p pushChP (rocPushLiftChildrenSpec w)) :
    Meets w p f (rocTraceStepApplyPushSpec w) := by
  sep_enter inp with hpre
  rcases hpre with ⟨hu_lt, harr, hctxV, hctxJ, hts_lt, hsp_le, hsr_eq, htcW, hs2W, hcoW, hcvW,
    houtW, hbrW, hrtW, hjaW, hsbW, hsrW, hbW, hnhW, hw1⟩
  have htr7 : Assn.list (inp.trCtx + 6)
      [inp.chOff, inp.chVal, inp.brIdA, inp.rootsA, inp.jArrA, inp.stkBagA, inp.stkReqA] =
      (inp.trCtx + 6 ↦ inp.chOff) * (inp.trCtx + 7 ↦ inp.chVal) *
      (inp.trCtx + 8 ↦ inp.brIdA) * (inp.trCtx + 9 ↦ inp.rootsA) *
      (inp.trCtx + 10 ↦ inp.jArrA) * (inp.trCtx + 11 ↦ inp.stkBagA) *
      (inp.trCtx + 12 ↦ inp.stkReqA) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one]
    rw [show inp.trCtx + 6 + 1 = inp.trCtx + 7 by wr_omega,
        show inp.trCtx + 7 + 1 = inp.trCtx + 8 by wr_omega,
        show inp.trCtx + 8 + 1 = inp.trCtx + 9 by wr_omega,
        show inp.trCtx + 9 + 1 = inp.trCtx + 10 by wr_omega,
        show inp.trCtx + 10 + 1 = inp.trCtx + 11 by wr_omega,
        show inp.trCtx + 11 + 1 = inp.trCtx + 12 by wr_omega]
    ac_rfl
  sep_apply htr7
  sep_step -- brIdA := mem[trCtx + 8]
  sep_step -- rootsA := mem[trCtx + 9]
  sep_step -- jArrA := mem[trCtx + 10]
  let appInp : RocApplyLiftCtxInput :=
    { n := inp.n, b := inp.b, m₀ := inp.m₀, accV := inp.accV, accJ := inp.accJ,
      out := inp.out, brId := inp.brId, roots := inp.roots, jArr := inp.jArr,
      outPtr := inp.outP, brIdA := inp.brIdA, rootsA := inp.rootsA, jArrA := inp.jArrA }
  sep_step from appInp -- chTP := applyCtxP(...)
  · have hchTP_eq : chTP = inp.outP + ((rocEncPairs inp.out.ctxV).length +
        (rocEncPairs inp.out.ctxE).length + (rocEncPairs inp.out.ctxJ).length) := ‹_›
    have hroots'_len : roots'.length = inp.roots.length := ‹_›
    have hjArr'_len : jArr'.length = inp.jArr.length := ‹_›
    have harr' : RocTraceArrInv inp.n inp.b inp.m₀
        (inp.out.ctxV ++ inp.accV) (inp.out.ctxJ ++ inp.accJ) brId' roots' jArr' := ‹_›
    let chTasksPtr := inp.outP + 1 + 2 * inp.out.ctxV.length + 1 + 2 * inp.out.ctxE.length +
      1 + 2 * inp.out.ctxJ.length
    have hchTP_eq' : chTP = chTasksPtr := by
      rw [hchTP_eq]; simp only [rocEncPairs_length, chTasksPtr]; wr_omega
    subst hchTP_eq'
    have hout_len : inp.out.encode.length =
        1 + 2 * inp.out.ctxV.length + (1 + 2 * inp.out.ctxE.length) + (1 + 2 * inp.out.ctxJ.length) + 1 +
        (inp.out.childTasks.flatMap fun q => q.1 :: q.2.encode).length := by
      unfold BagLiftOut.encode
      simp only [List.length_append, List.length_cons, List.length_nil, rocEncPairs_length]
    have hout_sp_ch : Assn.list inp.outP inp.out.encode =
        Assn.list inp.outP (rocEncPairs inp.out.ctxV ++ rocEncPairs inp.out.ctxE ++ rocEncPairs inp.out.ctxJ) *
        Assn.list chTasksPtr (inp.out.childTasks.length ::
          inp.out.childTasks.flatMap fun q => q.1 :: q.2.encode) := by
      unfold BagLiftOut.encode
      rw [List.append_assoc _ [inp.out.childTasks.length], List.singleton_append, Assn.list_append]
      simp only [List.length_append, rocEncPairs_length]
      rw [show inp.outP + (1 + 2 * inp.out.ctxV.length + (1 + 2 * inp.out.ctxE.length) +
        (1 + 2 * inp.out.ctxJ.length)) = chTasksPtr by dsimp only [chTasksPtr]; wr_omega]
    sep_apply hout_sp_ch
    sep_step -- chOff := mem[trCtx + 6]
    sep_step -- chVal := mem[trCtx + 7]
    sep_step -- stkBag := mem[trCtx + 11]
    sep_step -- stkReq := mem[trCtx + 12]
    let pushInp : RocPushChildrenInput :=
      { k := inp.k, u := inp.u, chFun := inp.chFun, tasks := inp.out.childTasks,
        stkBag := inp.stkBag, stkReq := inp.stkReq, sp := inp.sp,
        chOff := inp.chOff, chVal := inp.chVal, chTasksPtr := chTasksPtr,
        stkBagA := inp.stkBagA, stkReqA := inp.stkReqA }
    sep_step from pushInp -- sp2 := pushChP(...)
    · have hsp2_eq : sp2 = inp.sp + inp.out.childTasks.length := ‹_›
      subst hsp2_eq
      sep_step -- mem[st2] := sp2
      sep_step -- mem[st2 + 1] := newHp
      sep_apply hout_sp_ch.symm
      sep_apply htr7.symm
      refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocTraceStepApplyPushSpec, Expr.size]
      simp only [Assn.iSup_mul]
      refine Assn.le_iSup_of brId' (Assn.le_iSup_of roots' (Assn.le_iSup_of jArr' ?_))
      have hpure : True ∧ True ∧
          roots'.length = inp.roots.length ∧ jArr'.length = inp.jArr.length ∧
          RocTraceArrInv inp.n inp.b inp.m₀ (inp.out.ctxV ++ inp.accV) (inp.out.ctxJ ++ inp.accJ)
            brId' roots' jArr' := ⟨trivial, trivial, hroots'_len, hjArr'_len, harr'⟩
      rw [eq_true hpure, Assn.pure_true, one_mul]
      dsimp only [chTasksPtr, appInp, pushInp]
      simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [mul_comm ($ _)]
      exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl)) (Assn.credits_le_gc (by wr_omega))
    all_goals dsimp only [chTasksPtr, appInp, pushInp] at *; wr_omega

/-- First half of one DFS lift step: pops `(u, reqP)` at `sp - 1`, loads the bag descriptor
pointer `descP`, and invokes `liftBagStep` at `liftHp`, returning `newHp`. -/
wram_def rocTraceStepLift (liftP : ℕ) (trCtx, st2) {
  sp := mem[st2]
  liftHp := mem[st2 + 1]
  sp := sp - 1
  stkBag := mem[trCtx + 11]
  stkReq := mem[trCtx + 12]
  u := mem[stkBag + sp]
  reqP := mem[stkReq + sp]
  descPtrs := mem[trCtx + 5]
  descP := mem[descPtrs + u]
  d' := mem[trCtx]
  eMax := mem[trCtx + 1]
  b := mem[trCtx + 2]
  m0 := mem[trCtx + 3]
  gPtr := mem[trCtx + 4]
  newHp := liftP(d', eMax, b, m0, gPtr, descP, reqP, liftHp)
  return newHp
}

/-- Named input for `rocTraceStepLiftSpec`. -/
structure RocTraceStepLiftInput where
  G : Graph
  d' : ℕ
  eMax : ℕ
  V : BagAssemblyView G d' eMax
  req : LiftReq
  numBr : ℕ
  numJn : ℕ
  u : ℕ
  sp : ℕ
  trCtx : ℕ
  st2 : ℕ
  gPtr : ℕ
  descPtrsA : ℕ
  descPtrs : List ℕ
  descPtr : ℕ
  bPtr : ℕ
  oePtr : ℕ
  sPtr : ℕ
  scOffPtr : ℕ
  scValPtr : ℕ
  basePtr : ℕ
  chGPtrArr : ℕ
  jPtr : ℕ
  tblPtr : ℕ
  chGPtrs : List ℕ
  stkBagA : ℕ
  stkReqA : ℕ
  stkBag : List ℕ
  stkReq : List ℕ
  reqPtr : ℕ
  liftHp : ℕ
  r : ℕ

/-- Bundled pure precondition of `rocTraceStepLift`. -/
def RocStepLiftPre (w : ℕ) (C_lift : ℕ × ℕ × ℕ → ℕ) (inp : RocTraceStepLiftInput) : Prop :=
  let tblLen := (encodeFolioTable inp.V.tbl).length
  let bud := C_lift (inp.V.S.length, inp.d', inp.eMax) *
    (inp.V.J.size + tblLen + inp.V.chSeps.length + inp.req.encode.length + 1)
  inp.G.IsValid ∧
  inp.chGPtrs.length = inp.V.chGraphs.length ∧
  inp.req.IsValid inp.V.S.length inp.d' inp.numBr inp.numJn ∧
  (∃ hR : inp.req.row.IsValid inp.V.S.length,
    (inp.req.row.toRow (inp.V.S.map fun v => inp.V.B.idxOf v) inp.V.hS_ren_nd
      (by simpa using hR)).HasModel inp.V.J) ∧
  inp.sp < inp.stkBag.length ∧ inp.stkReq.length = inp.stkBag.length ∧
  inp.stkBag.getD inp.sp 0 = inp.u ∧ inp.stkReq.getD inp.sp 0 = inp.reqPtr ∧
  inp.u < inp.descPtrs.length ∧ inp.descPtrs.getD inp.u 0 = inp.descPtr ∧
  inp.trCtx + 13 < 2 ^ w ∧ inp.st2 + 2 < 2 ^ w ∧
  inp.stkBagA + inp.stkBag.length < 2 ^ w ∧ inp.stkReqA + inp.stkReq.length < 2 ^ w ∧
  inp.descPtrsA + inp.descPtrs.length < 2 ^ w ∧
  inp.gPtr + inp.G.encode.length < 2 ^ w ∧
  inp.descPtr + 13 < 2 ^ w ∧
  BagDescWordBounds w
    { G := inp.G, d' := inp.d', eMax := inp.eMax, V := inp.V, req := inp.req,
      numBr := inp.numBr, numJn := inp.numJn, gPtr := inp.gPtr, descPtr := inp.descPtr,
      bPtr := inp.bPtr, oePtr := inp.oePtr, sPtr := inp.sPtr, scOffPtr := inp.scOffPtr,
      scValPtr := inp.scValPtr, basePtr := inp.basePtr, chGPtrArr := inp.chGPtrArr,
      jPtr := inp.jPtr, tblPtr := inp.tblPtr, chGPtrs := inp.chGPtrs,
      reqPtr := inp.reqPtr, hp := inp.liftHp, r := inp.r } ∧
  inp.reqPtr + inp.req.encode.length < 2 ^ w ∧
  inp.liftHp + bud + inp.r < 2 ^ w ∧ 1 < 2 ^ w

/-- Specification of `rocTraceStepLift`. -/
def rocTraceStepLiftSpec (w : ℕ) (C_lift : ℕ × ℕ × ℕ → ℕ) : Spec RocTraceStepLiftInput where
  pre := fun inp args =>
    let tblLen := (encodeFolioTable inp.V.tbl).length
    let bud := C_lift (inp.V.S.length, inp.d', inp.eMax) *
      (inp.V.J.size + tblLen + inp.V.chSeps.length + inp.req.encode.length + 1)
    ⌜args = [inp.trCtx, inp.st2] ∧ RocStepLiftPre w C_lift inp⌝ *
    Assn.list inp.trCtx [inp.d', inp.eMax, inp.numBr, inp.numJn, inp.gPtr, inp.descPtrsA] *
    (inp.trCtx + 11 ↦ inp.stkBagA) * (inp.trCtx + 12 ↦ inp.stkReqA) *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.descPtrsA inp.descPtrs *
    bagDescAssn inp.descPtr inp.V inp.bPtr inp.oePtr inp.sPtr inp.scOffPtr inp.scValPtr
      inp.basePtr inp.chGPtrArr inp.jPtr inp.tblPtr inp.chGPtrs *
    Assn.list inp.stkBagA inp.stkBag *
    Assn.list inp.stkReqA inp.stkReq *
    (inp.st2 ↦ inp.sp + 1) * ((inp.st2 + 1) ↦ inp.liftHp) *
    Assn.list inp.reqPtr inp.req.encode *
    Assn.free inp.liftHp (bud + inp.r) *
    $ (bud + 120 : ℤ)
  post := fun inp args v => ⨆ (outPtr : ℕ) (out : BagLiftOut),
    let tblLen := (encodeFolioTable inp.V.tbl).length
    let bud := C_lift (inp.V.S.length, inp.d', inp.eMax) *
      (inp.V.J.size + tblLen + inp.V.chSeps.length + inp.req.encode.length + 1)
    ⌜args = [inp.trCtx, inp.st2] ∧
      inp.liftHp + 2 ≤ outPtr ∧ outPtr + out.encode.length ≤ v ∧ v ≤ inp.liftHp + bud ∧
      IsBagLiftStep inp.V inp.req inp.numBr inp.numJn out⌝ *
    Assn.list inp.trCtx [inp.d', inp.eMax, inp.numBr, inp.numJn, inp.gPtr, inp.descPtrsA] *
    (inp.trCtx + 11 ↦ inp.stkBagA) * (inp.trCtx + 12 ↦ inp.stkReqA) *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.descPtrsA inp.descPtrs *
    bagDescAssn inp.descPtr inp.V inp.bPtr inp.oePtr inp.sPtr inp.scOffPtr inp.scValPtr
      inp.basePtr inp.chGPtrArr inp.jPtr inp.tblPtr inp.chGPtrs *
    Assn.list inp.stkBagA inp.stkBag *
    Assn.list inp.stkReqA inp.stkReq *
    (inp.st2 ↦ inp.sp + 1) * ((inp.st2 + 1) ↦ inp.liftHp) *
    Assn.list inp.reqPtr inp.req.encode *
    (inp.liftHp ↦ outPtr) * (inp.liftHp + 1 ↦ out.encode.length) *
    Assn.block (inp.liftHp + 2) (outPtr - (inp.liftHp + 2)) *
    Assn.list outPtr out.encode *
    Assn.block (outPtr + out.encode.length) (v - (outPtr + out.encode.length)) *
    Assn.free v inp.r

theorem rocTraceStepLift_meets {w : ℕ} {p : Program} {f liftP : ℕ}
    {C_lift : ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocTraceStepLift liftP))
    (hlift : Meets w p liftP (liftBagStepSpec w C_lift)) :
    Meets w p f (rocTraceStepLiftSpec w C_lift) := by
  sep_enter inp with hpre
  rcases hpre with ⟨hG, hchGL, hreqV, hreqM, hspL, hsrL, hsbU, hsrP, huD, hdpU, htcW, hs2W,
    hsbW, hsrW, hdpW, hgW, hdescW, hbdW, hreqW, hhpW, hw1⟩
  have htr6 : Assn.list inp.trCtx [inp.d', inp.eMax, inp.numBr, inp.numJn, inp.gPtr, inp.descPtrsA] =
      (inp.trCtx ↦ inp.d') * (inp.trCtx + 1 ↦ inp.eMax) * (inp.trCtx + 2 ↦ inp.numBr) *
      (inp.trCtx + 3 ↦ inp.numJn) * (inp.trCtx + 4 ↦ inp.gPtr) * (inp.trCtx + 5 ↦ inp.descPtrsA) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one]
    rw [show inp.trCtx + 1 + 1 = inp.trCtx + 2 by wr_omega,
        show inp.trCtx + 2 + 1 = inp.trCtx + 3 by wr_omega,
        show inp.trCtx + 3 + 1 = inp.trCtx + 4 by wr_omega,
        show inp.trCtx + 4 + 1 = inp.trCtx + 5 by wr_omega]
    ac_rfl
  sep_apply htr6
  sep_step -- sp := mem[st2]
  sep_step -- liftHp := mem[st2 + 1]
  sep_step -- sp := sp - 1
  have hsp_sub : sp - 1 = inp.sp := by wr_omega
  sep_step -- stkBag := mem[trCtx + 11]
  sep_step -- stkReq := mem[trCtx + 12]
  sep_step -- u := mem[stkBag + sp]
  have hu_eq : u = inp.u := by rw [hu, ← List.getD_eq_getElem _ 0 (by wr_omega), hsp_sub]; exact hsbU
  subst hu_eq
  sep_step -- reqP := mem[stkReq + sp]
  have hreqP_eq : reqP = inp.reqPtr := by rw [hreqP, ← List.getD_eq_getElem _ 0 (by wr_omega), hsp_sub]; exact hsrP
  subst hreqP_eq
  sep_step -- descPtrs := mem[trCtx + 5]
  sep_step -- descP := mem[descPtrs + u]
  have hdescP_eq : descP = inp.descPtr := by rw [hdescP, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hdpU
  subst hdescP_eq
  sep_step -- d' := mem[trCtx]
  sep_step -- eMax := mem[trCtx + 1]
  sep_step -- b := mem[trCtx + 2]
  sep_step -- m0 := mem[trCtx + 3]
  sep_step -- gPtr := mem[trCtx + 4]
  let liftInp : LiftBagStepInput :=
    { G := inp.G, d' := inp.d', eMax := inp.eMax, V := inp.V, req := inp.req,
      numBr := inp.numBr, numJn := inp.numJn, gPtr := inp.gPtr, descPtr := inp.descPtr,
      bPtr := inp.bPtr, oePtr := inp.oePtr, sPtr := inp.sPtr, scOffPtr := inp.scOffPtr,
      scValPtr := inp.scValPtr, basePtr := inp.basePtr, chGPtrArr := inp.chGPtrArr,
      jPtr := inp.jPtr, tblPtr := inp.tblPtr, chGPtrs := inp.chGPtrs,
      reqPtr := inp.reqPtr, hp := inp.liftHp, r := inp.r }
  sep_step from liftInp -- newHp := liftP(...)
  · have hout_lo : inp.liftHp + 2 ≤ outPtr := ‹_›
    have hout_hi : outPtr + out.encode.length ≤ newHp := ‹_›
    have hnew_le : newHp ≤ inp.liftHp + C_lift (inp.V.S.length, inp.d', inp.eMax) *
        (inp.V.J.size + (encodeFolioTable inp.V.tbl).length + inp.V.chSeps.length + inp.req.encode.length + 1) := ‹_›
    have hstep : IsBagLiftStep inp.V inp.req inp.numBr inp.numJn out := ‹_›
    sep_apply htr6.symm
    refine SE.ret (EvalsTo.reg _) rfl rfl ?_
    dsimp only [argRegs, Outcome.value, rocTraceStepLiftSpec, Expr.size]
    rw [show [inp.trCtx, inp.st2, sp - 1, inp.liftHp, inp.stkBagA, inp.stkReqA, inp.u, inp.reqPtr,
      inp.descPtrsA, inp.descPtr, inp.d', inp.eMax, inp.numBr, inp.numJn, inp.gPtr, newHp].getD 15 0 = newHp from rfl]
    simp only [Assn.iSup_mul]
    refine Assn.le_iSup_of outPtr (Assn.le_iSup_of out ?_)
    have hpure : True ∧ inp.liftHp + 2 ≤ outPtr ∧ outPtr + out.encode.length ≤ newHp ∧
        newHp ≤ inp.liftHp + C_lift (inp.V.S.length, inp.d', inp.eMax) *
          (inp.V.J.size + (encodeFolioTable inp.V.tbl).length + inp.V.chSeps.length + inp.req.encode.length + 1) ∧
        IsBagLiftStep inp.V inp.req inp.numBr inp.numJn out :=
      ⟨trivial, hout_lo, hout_hi, hnew_le, hstep⟩
    rw [eq_true hpure, Assn.pure_true, one_mul]
    dsimp only [liftInp]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    generalize bagDescAssn inp.descPtr inp.V inp.bPtr inp.oePtr inp.sPtr inp.scOffPtr inp.scValPtr
      inp.basePtr inp.chGPtrArr inp.jPtr inp.tblPtr inp.chGPtrs = aBD
    rw [mul_comm ($ _)]
    exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl)) (Assn.credits_le_gc (by dsimp only [liftInp] at *; wr_omega))

/-- One iteration of the top-down DFS trace for a single kept root row: invokes `rocTraceStepLift`
and `rocTraceStepApplyPush`. -/
wram_def rocTraceStep (stepLiftP applyPushP : ℕ) (trCtx, st2) {
  newHp := stepLiftP(trCtx, st2)
  sp := mem[st2] - 1
  stkBag := mem[trCtx + 11]
  u := mem[stkBag + sp]
  liftHp := mem[st2 + 1]
  outP := mem[liftHp]
  ign := applyPushP(trCtx, st2, u, sp, outP, newHp)
  return 0
}

/-- Named input for `rocTraceStepSpec`. -/
structure RocTraceStepInput (C_lean : ℕ → ℕ) (C'_lean : ℕ) (eBound C_tg : ℕ × ℕ → ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) (C_lift : ℕ × ℕ × ℕ → ℕ) where
  env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift
  vis : Finset (Fin env.out.D.k)
  stk : List (Fin env.out.D.k × LiftReq × ℕ)
  reqOf : Fin env.out.D.k → LiftReq
  outOf : Fin env.out.D.k → BagLiftOut
  brId : List ℕ
  roots : List ℕ
  jArr : List ℕ
  stkBag : List ℕ
  stkReq : List ℕ
  liftHp : ℕ
  freeRem : ℕ
  usedBlk : Assn

/-- Specification of `rocTraceStep`. -/
def rocTraceStepSpec (w : ℕ) (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (C_lift : ℕ × ℕ × ℕ → ℕ) :
    Spec (RocTraceStepInput C_lean C'_lean eBound C_tg T_bag C_lift) where
  pre := fun inp args =>
    ⌜args = [inp.env.trCtx, inp.env.st2] ∧
      0 < inp.stk.length ∧
      RocTraceWordBounds w inp.env ∧
      RocTraceInv inp.env inp.vis inp.stk inp.reqOf inp.outOf
        inp.brId inp.roots inp.jArr inp.stkBag inp.stkReq inp.liftHp inp.freeRem inp.usedBlk⌝ *
    rocTraceReadOnlyAssn inp.env *
    Assn.list inp.env.brIdA inp.brId *
    Assn.list inp.env.rootsA inp.roots *
    Assn.list inp.env.jArrA inp.jArr *
    Assn.list inp.env.stkBagA inp.stkBag *
    Assn.list inp.env.stkReqA inp.stkReq *
    (inp.env.st2 ↦ inp.stk.length) *
    ((inp.env.st2 + 1) ↦ inp.liftHp) *
    rocStkReqsAssn inp.stk *
    inp.usedBlk *
    Assn.free inp.liftHp inp.freeRem *
    $ (rocRemCred inp.env inp.vis : ℤ)
  post := fun inp args v =>
    ⨆ (vis' : Finset (Fin inp.env.out.D.k))
      (stk' : List (Fin inp.env.out.D.k × LiftReq × ℕ))
      (reqOf' : Fin inp.env.out.D.k → LiftReq)
      (outOf' : Fin inp.env.out.D.k → BagLiftOut)
      (brId' : List ℕ) (roots' : List ℕ) (jArr' : List ℕ)
      (stkBag' : List ℕ) (stkReq' : List ℕ)
      (liftHp' : ℕ) (freeRem' : ℕ) (usedBlk' : Assn),
    ⌜args = [inp.env.trCtx, inp.env.st2] ∧ v = 0 ∧
      vis'.card = inp.vis.card + 1 ∧
      RocTraceInv inp.env vis' stk' reqOf' outOf'
        brId' roots' jArr' stkBag' stkReq' liftHp' freeRem' usedBlk'⌝ *
    rocTraceReadOnlyAssn inp.env *
    Assn.list inp.env.brIdA brId' *
    Assn.list inp.env.rootsA roots' *
    Assn.list inp.env.jArrA jArr' *
    Assn.list inp.env.stkBagA stkBag' *
    Assn.list inp.env.stkReqA stkReq' *
    (inp.env.st2 ↦ stk'.length) *
    ((inp.env.st2 + 1) ↦ liftHp') *
    rocStkReqsAssn stk' *
    usedBlk' *
    Assn.free liftHp' freeRem' *
    $ (rocRemCred inp.env vis' + 40 : ℤ)

private lemma rocTrace_bagLiftBud_ge {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift)
    (u : Fin env.out.D.k) {req : LiftReq}
    (hreq : req.IsValid (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 u.1 u.2).S.length
      (rowsOrCliqueD' env.d env.h) env.R.graph.n env.R.graph.m) :
    let V := rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 u.1 u.2
    let d' := rowsOrCliqueD' env.d env.h
    let eMax := rocEMaxOf eBound (rowsOrCliqueM env.h env.X.length) d'
    C_lift (V.S.length, d', eMax) *
      (V.J.size + (encodeFolioTable V.tbl).length + V.chSeps.length + req.encode.length + 1) ≤
      rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u.1 := by
  intro V d' eMax
  have hrec := rocModelRec_of_postInv env.out env.hinv env.hfl0 u.2
  have hval := hrec.2.2.1
  have hS_lt : V.S.length < rowsOrCliqueM env.h env.X.length := by
    have hXlt : env.X.length < rowsOrCliqueM env.h env.X.length := by
      unfold rowsOrCliqueM; wr_omega
    exact sepFun_length_lt env.out.hLean env.out.r env.out.hpar env.out.hhigh_lean
      env.hXnd hXlt env.out.hBnd u
  have hcL : C_lift (V.S.length, d', eMax) ≤
      rocCLiftMax C_lift (rowsOrCliqueM env.h env.X.length) d' eMax :=
    le_rocCLiftMax C_lift hS_lt
  have hJ_le : V.J.size ≤ rocBagJBound env.out eMax u.1 := by
    have hsz := rocAssembledGraph_size_le env.G (bagFun env.out.D u.1)
      (ownedEdgeIdsFun env.G env.out.dist env.out.high u.1)
      ((childrenFun env.out.par env.out.r.1 env.out.D.k u.1).map
        (sepFun env.X env.out.r.1 env.out.high (bagFun env.out.D)))
      (env.st.recs u.1).chGraphs
    have hchLen : (env.st.recs u.1).chGraphs.length =
        (childrenFun env.out.par env.out.r.1 env.out.D.k u.1).length := hval.2.2.2.2.1
    have hchProp := hval.2.2.2.2.2.2.1
    have hsum_le : ((List.range (env.st.recs u.1).chGraphs.length).map fun i =>
        ((env.st.recs u.1).chGraphs.getD i ⟨0, []⟩).size).sum ≤
        (childrenFun env.out.par env.out.r.1 env.out.D.k u.1).length * (eMax + eMax * eMax) := by
      rw [hchLen]
      have hle_each : ∀ i ∈ List.range (childrenFun env.out.par env.out.r.1 env.out.D.k u.1).length,
          ((env.st.recs u.1).chGraphs.getD i ⟨0, []⟩).size ≤ eMax + eMax * eMax := by
        intro i hi
        have hi' := List.mem_range.mp hi
        obtain ⟨hsim, _, hn_le⟩ := hchProp i hi'
        have hn_le' : ((env.st.recs u.1).chGraphs.getD i ⟨0, []⟩).n ≤ eMax := hn_le
        have hm_le : ((env.st.recs u.1).chGraphs.getD i ⟨0, []⟩).m ≤ eMax * eMax :=
          le_trans (graph_isSimple_m_le_sq hsim) (Nat.mul_le_mul hn_le' hn_le')
        unfold Graph.size; wr_omega
      calc _ ≤ ((List.range (childrenFun env.out.par env.out.r.1 env.out.D.k u.1).length).map
              fun _ => eMax + eMax * eMax).sum := List.sum_le_sum hle_each
        _ = _ := by simp
    unfold rocBagJBound
    change (rocAssembledGraph env.G (bagFun env.out.D u.1)
      (ownedEdgeIdsFun env.G env.out.dist env.out.high u.1)
      ((childrenFun env.out.par env.out.r.1 env.out.D.k u.1).map
        (sepFun env.X env.out.r.1 env.out.high (bagFun env.out.D)))
      (env.st.recs u.1).chGraphs).size ≤ _
    wr_omega
  have htbl_eq : (encodeFolioTable V.tbl).length = (env.st.recs u.1).tbl.length := by
    rw [rocModelBagView_tbl_encode env.hG env.hXnd env.out env.hinv env.hfl0 u.2]
  have hch_eq : V.chSeps.length = (childrenFun env.out.par env.out.r.1 env.out.D.k u.1).length := by
    simp [V, rocModelBagView, rocAssembledGraph_bagAssemblyView]
  have hreq_le : req.encode.length ≤ rocMaxReqLen (rowsOrCliqueM env.h env.X.length) d' :=
    le_trans (rocLiftReq_encode_length_le hreq) (rocMaxReqLen_mono (Nat.le_of_lt hS_lt) le_rfl)
  unfold rocBagLiftBud
  apply Nat.mul_le_mul hcL
  dsimp only [d', eMax] at hJ_le hreq_le ⊢
  wr_omega

private lemma rocChildTasks_labels_sum_le (ts : List (ℕ × LiftReq)) :
    (ts.map fun t => 30 * t.2.row.labels.length).sum ≤
      30 * (ts.flatMap fun q => q.1 :: q.2.encode).length := by
  induction ts with
  | nil => simp
  | cons q tl ih =>
    have hlab : q.2.row.labels.length ≤ q.2.encode.length := by
      unfold LiftReq.encode ConcreteRow.encode encLists
      simp only [List.length_append, List.length_cons]
      have hfl : q.2.row.labels.length ≤ (q.2.row.labels.flatMap encList).length := by
        clear * -
        induction q.2.row.labels with
        | nil => simp
        | cons l ls ihl => simp [encList]; wr_omega
      wr_omega
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, List.length_cons]
    wr_omega

@[irreducible] private def rtOp (A : Assn) : Assn := A

private lemma rtOp_eq (A : Assn) : rtOp A = A := by unfold rtOp; rfl

private lemma rocTraceStep_sp_le {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift)
    {vis : Finset (Fin env.out.D.k)} {stkInit : List (Fin env.out.D.k × LiftReq × ℕ)}
    {u : Fin env.out.D.k} {req : LiftReq} {reqPtr : ℕ}
    {reqOf : Fin env.out.D.k → LiftReq} {outOf : Fin env.out.D.k → BagLiftOut}
    {brId roots jArr stkBag stkReq : List ℕ} {liftHp freeRem : ℕ} {usedBlk : Assn}
    {out : BagLiftOut}
    (hI : RocTraceInv env vis (stkInit ++ [(u, req, reqPtr)]) reqOf outOf
      brId roots jArr stkBag stkReq liftHp freeRem usedBlk)
    (hstep : IsBagLiftStep (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 u.1 u.2)
      req env.R.graph.n env.R.graph.m out) :
    stkInit.length + out.childTasks.length ≤ env.out.D.k := by
  let k := env.out.D.k
  let C_u := childrenFun env.out.par env.out.r.1 k u.1
  have hts_lt : ∀ t ∈ out.childTasks, t.1 < C_u.length := fun t ht => by
    have := (hstep.2.1 t ht).1
    simpa [rocModelBagView, rocAssembledGraph_bagAssemblyView, C_u] using this
  have htop_mem : (u, req, reqPtr) ∈ stkInit ++ [(u, req, reqPtr)] := by simp
  have hstkDisj := hI.2.2.2.2.2.2.2.1
  have hT := env.out.hLean.1.2.2.1
  have hpart := rocSubNodes_child_partition hT env.out.r env.out.hpar u
  have hu_sub_card : 1 + out.childTasks.length ≤ (rocSubNodes hT env.out.r u).card := by
    have hch_nd : (out.childTasks.map Prod.fst).Nodup := hstep.1
    have hcard_le : out.childTasks.length ≤ ((rocSubNodes hT env.out.r u).erase u).card := by
      have hinj : Function.Injective (fun i : Fin out.childTasks.length =>
          (⟨C_u.getD (out.childTasks[i.1]'i.2).1 0,
            (mem_childrenFun_iff.mp (by
              have hlt := hts_lt _ (List.getElem_mem i.2)
              rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)).1⟩ : Fin k)) := by
        intro i j hEq
        simp only [Fin.mk.injEq] at hEq
        have hi := hts_lt _ (List.getElem_mem i.2)
        have hj := hts_lt _ (List.getElem_mem j.2)
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hEq
        have hidx_eq : (out.childTasks[i.1]'i.2).1 = (out.childTasks[j.1]'j.2).1 :=
          (List.Nodup.getElem_inj_iff (childrenFun_nodup env.out.par env.out.r.1 k u.1)).mp hEq
        have hmap_eq : (out.childTasks.map Prod.fst)[i.1]'(by simp [i.2]) =
            (out.childTasks.map Prod.fst)[j.1]'(by simp [j.2]) := by simpa using hidx_eq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hch_nd).mp hmap_eq)
      have hsub : (Finset.univ.image (fun i : Fin out.childTasks.length =>
          (⟨C_u.getD (out.childTasks[i.1]'i.2).1 0,
            (mem_childrenFun_iff.mp (by
              have hlt := hts_lt _ (List.getElem_mem i.2)
              rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)).1⟩ : Fin k))) ⊆
          (rocSubNodes hT env.out.r u).erase u := by
        intro c hc
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
        have hlt := hts_lt _ (List.getElem_mem i.2)
        have hmemC : C_u.getD (out.childTasks[i.1]'i.2).1 0 ∈ C_u := by
          rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
        obtain ⟨hc_lt, hu_not, hsub_c⟩ := hpart.1 _ hmemC
        have hc_self := mem_rocSubNodes_self hT env.out.r ⟨C_u.getD (out.childTasks[i.1]'i.2).1 0, hc_lt⟩
        refine Finset.mem_erase.mpr ⟨fun hEq => hu_not (hEq ▸ mem_rocSubNodes_self hT env.out.r u), hsub_c hc_self⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at h1
      exact h1
    have hu_in : u ∈ rocSubNodes hT env.out.r u := mem_rocSubNodes_self hT env.out.r u
    have := Finset.card_erase_add_one hu_in
    wr_omega
  have hinit_card : stkInit.length ≤ (Finset.univ \ rocSubNodes hT env.out.r u).card := by
    have hnd_init : (stkInit.map Prod.fst).Nodup := by
      have := hI.2.2.2.2.2.1; rw [List.map_append, List.nodup_append] at this; exact this.1
    have hsub : (stkInit.map Prod.fst).toFinset ⊆ Finset.univ \ rocSubNodes hT env.out.r u := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ht
      have hdisj_u := hstkDisj idx (by simp; wr_omega) stkInit.length (by simp) (by wr_omega)
      simp only [List.getElem_append_left hidx, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_cons_zero] at hdisj_u
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx_u => ?_⟩
      exact Finset.disjoint_left.mp hdisj_u (mem_rocSubNodes_self hT env.out.r _) hx_u
    calc stkInit.length = (stkInit.map Prod.fst).length := by simp
      _ = (stkInit.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd_init).symm
      _ ≤ (Finset.univ \ rocSubNodes hT env.out.r u).card := Finset.card_le_card hsub
  have htot_sdiff : (Finset.univ \ rocSubNodes hT env.out.r u).card +
      (rocSubNodes hT env.out.r u).card = k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ (rocSubNodes hT env.out.r u)
    rw [Fintype.card_fin] at this; wr_omega
  wr_omega

private lemma le_iSup12_gc {α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ α₁₀ α₁₁ α₁₂ : Sort*}
    (F : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → α₉ → α₁₀ → α₁₁ → α₁₂ → Assn)
    (a₁ : α₁) (a₂ : α₂) (a₃ : α₃) (a₄ : α₄) (a₅ : α₅) (a₆ : α₆)
    (a₇ : α₇) (a₈ : α₈) (a₉ : α₉) (a₁₀ : α₁₀) (a₁₁ : α₁₁) (a₁₂ : α₁₂) {A : Assn}
    (h : A ≤ F a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ * Assn.gc) :
    A ≤ (⨆ x₁, ⨆ x₂, ⨆ x₃, ⨆ x₄, ⨆ x₅, ⨆ x₆, ⨆ x₇, ⨆ x₈, ⨆ x₉, ⨆ x₁₀, ⨆ x₁₁, ⨆ x₁₂,
      F x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂) * Assn.gc := by
  simp only [Assn.iSup_mul]
  exact Assn.le_iSup_of a₁ (Assn.le_iSup_of a₂ (Assn.le_iSup_of a₃ (Assn.le_iSup_of a₄
    (Assn.le_iSup_of a₅ (Assn.le_iSup_of a₆ (Assn.le_iSup_of a₇ (Assn.le_iSup_of a₈
      (Assn.le_iSup_of a₉ (Assn.le_iSup_of a₁₀ (Assn.le_iSup_of a₁₁
        (Assn.le_iSup_of a₁₂ h)))))))))))

private lemma pure_eq_one_rt {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  rw [eq_true h, Assn.pure_true]

theorem rocTraceStep_meets {w : ℕ} {p : Program} {f stepLiftP applyPushP : ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocTraceStep stepLiftP applyPushP))
    (hlift : Meets w p stepLiftP (rocTraceStepLiftSpec w C_lift))
    (happlyPush : Meets w p applyPushP (rocTraceStepApplyPushSpec w)) :
    Meets w p f (rocTraceStepSpec w C_lean C'_lean eBound C_tg T_bag C_lift) := by
  sep_enter inp with hstkPos hwb hI
  obtain ⟨stkInit, top, hstk_eq⟩ := rt_list_exists_concat (List.ne_nil_of_length_pos hstkPos)
  rcases top with ⟨u, req, reqPtr⟩
  rw [hstk_eq] at hI ⊢
  let env := inp.env
  let k := env.out.D.k
  let d' := rowsOrCliqueD' env.d env.h
  let eMax := rocEMaxOf eBound (rowsOrCliqueM env.h env.X.length) d'
  let b := env.R.graph.n
  let m₀ := env.R.graph.m
  let sp := stkInit.length
  have hsp_eq : (stkInit ++ [(u, req, reqPtr)]).length = sp + 1 := by
    simp only [List.length_append, List.length_singleton, sp]
  rw [hsp_eq]
  have hsbL : inp.stkBag.length = k := hI.1
  have hsrL : inp.stkReq.length = k := hI.2.1
  have hsp_lt : sp < k := by have := hI.2.2.1; simp at this; wr_omega
  have htop_match := hI.2.2.2.2.1 sp (by simp only [List.length_append, List.length_singleton, sp]; wr_omega)
  simp only [sp, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at htop_match
  have htop_mem : (u, req, reqPtr) ∈ stkInit ++ [(u, req, reqPtr)] := by simp
  have hu_nvis : u ∉ inp.vis := (hI.2.2.2.2.2.2.1 _ htop_mem).1
  have htop_val := hI.2.2.2.2.2.2.2.2.2.2.2.2.1 _ htop_mem
  have harr := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrootsL : inp.roots.length = env.bCap := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjArrL : inp.jArr.length = env.mCap := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfreeLe : rocRemHeap env inp.vis + env.rTail ≤ inp.freeRem :=
    hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hremLe : inp.liftHp + inp.freeRem ≤ env.liftBound :=
    hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdescL : env.st.descPtrs.length = k := env.hinv.2.2.2.2.2.1
  have hrec_u := rocModelRec_of_postInv env.out env.hinv env.hfl0 u.2
  have hdesc_u : env.st.descPtrs.getD u.1 0 =
      (env.st.recs u.1).bagStart + (sepFun env.X env.out.r.1 env.out.high (bagFun env.out.D) u.1).length :=
    hrec_u.1
  have hremH_sp : rocRemHeap env inp.vis =
      rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u.1 + rocRemHeap env (insert u inp.vis) := by
    unfold rocRemHeap
    have hmem : u ∈ (Finset.univ \ inp.vis : Finset (Fin k)) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_nvis⟩
    have her : (Finset.univ \ inp.vis : Finset (Fin k)).erase u = Finset.univ \ insert u inp.vis := by
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    rw [← Finset.add_sum_erase _ _ hmem, her]
  have hremC_sp : rocRemCred env inp.vis =
      rocPerBagCred env u.1 + rocRemCred env (insert u inp.vis) := by
    unfold rocRemCred
    have hmem : u ∈ (Finset.univ \ inp.vis : Finset (Fin k)) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_nvis⟩
    have her : (Finset.univ \ inp.vis : Finset (Fin k)).erase u = Finset.univ \ insert u inp.vis := by
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    rw [← Finset.add_sum_erase _ _ hmem, her]
  obtain ⟨Vu, hVu⟩ : ∃ V : BagAssemblyView env.G d' eMax,
      V = rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 u.1 u.2 := ⟨_, rfl⟩
  let liftBudU := C_lift (Vu.S.length, d', eMax) *
    (Vu.J.size + (encodeFolioTable Vu.tbl).length + Vu.chSeps.length + req.encode.length + 1)
  have hliftBud_le : liftBudU ≤ rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u.1 := by
    dsimp only [liftBudU]; rw [hVu]; exact rocTrace_bagLiftBud_ge env u htop_val.1
  obtain ⟨tailSp, htailSp⟩ : ∃ x : ℕ, inp.freeRem - liftBudU = x := ⟨_, rfl⟩
  have hfree_eq : Assn.free inp.liftHp inp.freeRem =
      Assn.free inp.liftHp (liftBudU + tailSp) := by congr 1; wr_omega
  have htrCtx_sp : Assn.list env.trCtx (rocTrCtxList env) =
      Assn.list env.trCtx [d', eMax, b, m₀, env.gPtr, env.descPtrsA] *
      Assn.list (env.trCtx + 6)
        [env.out.chOff, env.out.chVal, env.brIdA, env.rootsA, env.jArrA, env.stkBagA, env.stkReqA] := by
    have hsplit : rocTrCtxList env =
        [d', eMax, b, m₀, env.gPtr, env.descPtrsA] ++
        [env.out.chOff, env.out.chVal, env.brIdA, env.rootsA, env.jArrA, env.stkBagA, env.stkReqA] := rfl
    rw [hsplit, Assn.list_append]; rfl
  have htr7_sp : Assn.list (env.trCtx + 6)
      [env.out.chOff, env.out.chVal, env.brIdA, env.rootsA, env.jArrA, env.stkBagA, env.stkReqA] =
      Assn.list (env.trCtx + 6) [env.out.chOff, env.out.chVal, env.brIdA, env.rootsA, env.jArrA] *
      (env.trCtx + 11 ↦ env.stkBagA) * (env.trCtx + 12 ↦ env.stkReqA) := by
    have hsp : [env.out.chOff, env.out.chVal, env.brIdA, env.rootsA, env.jArrA, env.stkBagA, env.stkReqA] =
        [env.out.chOff, env.out.chVal, env.brIdA, env.rootsA, env.jArrA] ++ [env.stkBagA, env.stkReqA] := rfl
    rw [hsp, Assn.list_append]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
    rw [show env.trCtx + 6 + 5 = env.trCtx + 11 by wr_omega,
        Assn.list_cons (env.trCtx + 11), Assn.list_cons (env.trCtx + 11 + 1),
        Assn.list_nil, mul_one, show env.trCtx + 11 + 1 = env.trCtx + 12 by wr_omega]
    ac_rfl
  have hro_eq : rocTraceReadOnlyAssn env =
      Assn.list env.gPtr env.G.encode *
      Assn.list env.descPtrsA env.st.descPtrs *
      Assn.adj env.out.chOff env.out.chVal k (childrenFun env.out.par env.out.r.1 k) *
      rocModelBagDescAssn env.hG env.hXnd env.out env.hinv env.hfl0 u.1 u.2 *
      rtOp (((List.finRange k).erase u).map fun v : Fin k =>
        rocModelBagDescAssn env.hG env.hXnd env.out env.hinv env.hfl0 v.1 v.2).prod *
      Assn.list env.trCtx [d', eMax, b, m₀, env.gPtr, env.descPtrsA] *
      Assn.list (env.trCtx + 6)
        [env.out.chOff, env.out.chVal, env.brIdA, env.rootsA, env.jArrA, env.stkBagA, env.stkReqA] := by
    unfold rocTraceReadOnlyAssn
    rw [list_prod_finRange_factor _ u, htrCtx_sp, rtOp_eq]; ac_rfl
  have hstk_sp : rocStkReqsAssn (stkInit ++ [(u, req, reqPtr)]) =
      rocStkReqsAssn stkInit * Assn.list reqPtr req.encode := by simp [rocStkReqsAssn]
  rcases hwb with ⟨hgW, hdW, hcoW, hcvW, hbrW, hrtW, hjaW, hsbW, hsrW, htcW, hs2W, hlmW, hbW, hdpW, hw1⟩
  let r_u := env.st.recs u.1
  let C_u := childrenFun env.out.par env.out.r.1 k u.1
  let totSc := start (fun i => sepFun env.X env.out.r.1 env.out.high (bagFun env.out.D) (C_u.getD i 0)) C_u.length
  let dPtr := r_u.bagStart + (sepFun env.X env.out.r.1 env.out.high (bagFun env.out.D) u.1).length
  let scOff := dPtr + 13
  let scVal := scOff + (C_u.length + 1)
  let basePtr := scVal + totSc
  let chGPtrArr := basePtr + C_u.length
  let jPtr := chGPtrArr + C_u.length + 2 + (sepFun env.X env.out.r.1 env.out.high (bagFun env.out.D) u.1).length
  let stepLiftInp : RocTraceStepLiftInput :=
    { G := env.G, d' := d', eMax := eMax, V := Vu, req := req, numBr := b, numJn := m₀,
      u := u.1, sp := sp, trCtx := env.trCtx, st2 := env.st2,
      gPtr := env.gPtr, descPtrsA := env.descPtrsA, descPtrs := env.st.descPtrs, descPtr := dPtr,
      bPtr := env.out.bvPtr + start (bagFun env.out.D) u.1,
      oePtr := env.out.oeVal + start (ownedEdgeIdsFun env.G env.out.dist env.out.high) u.1,
      sPtr := r_u.bagStart, scOffPtr := scOff, scValPtr := scVal,
      basePtr := basePtr, chGPtrArr := chGPtrArr, jPtr := jPtr,
      tblPtr := r_u.tblPtr, chGPtrs := r_u.chGPtrs,
      stkBagA := env.stkBagA, stkReqA := env.stkReqA, stkBag := inp.stkBag, stkReq := inp.stkReq,
      reqPtr := reqPtr, liftHp := inp.liftHp, r := tailSp }
  have hchG_len : r_u.chGPtrs.length = Vu.chGraphs.length := by
    rw [hVu]
    have h1 := hrec_u.2.2.1.2.2.2.2.1
    have h2 := hrec_u.2.2.1.2.2.2.2.2.1
    change (env.st.recs u.1).chGPtrs.length = (env.st.recs u.1).chGraphs.length; wr_omega
  clear hrec_u
  rcases hdpW with ⟨hbvW, hoeW, hcurW, hdpW⟩
  have hrec_hpEnd_le : ∀ v < k, (env.st.recs v).hpEnd ≤ env.st.curHp := by
    intro v hv
    have hk_pos : 0 < k := Fin.pos env.out.r
    wr_set postOrd := postorderList k env.out.dist
    have hpo_len : postOrd.length = k := postorderList_length hk_pos env.out.dist
    have hpo_perm : postOrd.Perm (List.range k) := postorderList_perm hk_pos env.out.dist
    have hv_mem : v ∈ postOrd := hpo_perm.mem_iff.mpr (List.mem_range.mpr hv)
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv_mem
    have hidx_k : idx < k := by wr_omega
    have hgetD : postOrd.getD idx 0 = v := by rw [List.getD_eq_getElem _ _ hidx, hget]
    obtain ⟨hrecs, _, hpos⟩ := env.hinv.2.2.2.2.2.2.1 env.hfl0
    have hstep : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ < k →
        (env.st.recs (postOrd.getD j₁ 0)).hpEnd ≤ (env.st.recs (postOrd.getD j₂ 0)).hpEnd := by
      intro j₁ j₂ hle hj2
      induction j₂ with
      | zero => have : j₁ = 0 := by wr_omega
                subst this; exact le_rfl
      | succ m ih =>
        by_cases hEq : j₁ = m + 1
        · subst hEq; exact le_rfl
        · have h1 := ih (by wr_omega) (by wr_omega)
          have hr := hrecs (m + 1) hj2
          have hbs := hr.1
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hbs
          have h2 : (env.st.recs (postOrd.getD (m + 1) 0)).bagStart ≤
              (env.st.recs (postOrd.getD (m + 1) 0)).hpEnd := hr.2.1
          rw [hbs] at h2
          exact le_trans h1 h2
    have hcur := (hpos hk_pos).1
    have hle := hstep idx (k - 1) (by wr_omega) (by wr_omega)
    rw [hgetD] at hle
    rw [hcur]
    exact hle
  have hdp_uW : dPtr + 13 < 2 ^ w := by
    dsimp only [dPtr, r_u]; rw [← hdesc_u]; exact hdpW u.1 u.2
  have hbd_uW : BagDescWordBounds w
      { G := stepLiftInp.G, d' := stepLiftInp.d', eMax := stepLiftInp.eMax, V := stepLiftInp.V,
        req := stepLiftInp.req, numBr := stepLiftInp.numBr, numJn := stepLiftInp.numJn,
        gPtr := stepLiftInp.gPtr, descPtr := stepLiftInp.descPtr,
        bPtr := stepLiftInp.bPtr, oePtr := stepLiftInp.oePtr, sPtr := stepLiftInp.sPtr,
        scOffPtr := stepLiftInp.scOffPtr, scValPtr := stepLiftInp.scValPtr,
        basePtr := stepLiftInp.basePtr, chGPtrArr := stepLiftInp.chGPtrArr,
        jPtr := stepLiftInp.jPtr, tblPtr := stepLiftInp.tblPtr,
        chGPtrs := stepLiftInp.chGPtrs, reqPtr := stepLiftInp.reqPtr,
        hp := stepLiftInp.liftHp, r := stepLiftInp.r } := by
    have hrec_u' := rocModelRec_of_postInv env.out env.hinv env.hfl0 u.2
    have hval_u := hrec_u'.2.2.1
    have hhpEnd_u : r_u.hpEnd ≤ env.st.curHp := hrec_hpEnd_le u.1 u.2
    have htbl_eq : encodeFolioTable Vu.tbl = r_u.tbl := by
      rw [hVu]; exact rocModelBagView_tbl_encode env.hG env.hXnd env.out env.hinv env.hfl0 u.2
    have hB_le : start (bagFun env.out.D) u.1 + (bagFun env.out.D u.1).length ≤ totalBagSize env.out.D := by
      rw [← start_succ]
      have h1 : start (bagFun env.out.D) (u.1 + 1) ≤ start (bagFun env.out.D) k :=
        start_mono (bagFun env.out.D) (Nat.succ_le_of_lt u.2)
      have h2 : start (bagFun env.out.D) k = totalBagSize env.out.D := by
        rw [totalBagSize_eq_sum]
        have hsum : ∀ n, start (bagFun env.out.D) n = ((List.range n).map fun i => (env.out.D.bags.getD i []).length).sum := by
          intro n; induction n with
          | zero => simp [start]
          | succ n ih => rw [start_succ, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]; rfl
        rw [hsum]
        have hL : ∀ L : List (List ℕ), ((List.range L.length).map fun i => (L.getD i []).length).sum = (L.map List.length).sum := by
          intro L; induction L with
          | nil => simp
          | cons b tl ih =>
            simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
            exact congrArg (b.length + ·) ih
        exact hL env.out.D.bags
      wr_omega
    have hOE_le : start (ownedEdgeIdsFun env.G env.out.dist env.out.high) u.1 +
        (ownedEdgeIdsFun env.G env.out.dist env.out.high u.1).length ≤ env.G.m := by
      rw [← start_succ]
      have h1 : start (ownedEdgeIdsFun env.G env.out.dist env.out.high) (u.1 + 1) ≤
          start (ownedEdgeIdsFun env.G env.out.dist env.out.high) k :=
        start_mono _ (Nat.succ_le_of_lt u.2)
      have h2 : start (ownedEdgeIdsFun env.G env.out.dist env.out.high) k = env.G.m := by
        have hlt_own : ∀ e ∈ ownedEdgePairs env.G env.out.dist env.out.high, e.1 < k := by
          intro e he
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
          have hj_lt : j < env.G.m := List.mem_range.mp hj
          exact (rocEdgeOwner_mem_bag env.hG env.out.hD_G env.out.r env.out.hdist env.out.hhigh hj_lt).1
        rw [ownedEdgeIdsFun, start_adjOf_eq hlt_own]
        simp [ownedEdgePairs]
      wr_omega
    have hscStart_eq : start (fun i => (Vu.chSeps.getD i []).map Vu.B.idxOf) Vu.chSeps.length = totSc := by
      rw [hVu]; dsimp only [rocModelBagView, rocAssembledGraph_bagAssemblyView, totSc, C_u]
      rw [List.length_map]
      suffices ∀ n ≤ (childrenFun env.out.par env.out.r.1 k u.1).length,
          start (fun i => ((childrenFun env.out.par env.out.r.1 k u.1 |>.map
            (sepFun env.X env.out.r.1 env.out.high (bagFun env.out.D))).getD i []).map
              (bagFun env.out.D u.1).idxOf) n =
          start (fun i => sepFun env.X env.out.r.1 env.out.high (bagFun env.out.D)
            ((childrenFun env.out.par env.out.r.1 k u.1).getD i 0)) n from this _ le_rfl
      intro n hn; induction n with
      | zero => rfl
      | succ n ih =>
        rw [start_succ, start_succ, ih (by wr_omega), List.length_map]
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, List.getD_eq_getElem _ _ (by wr_omega)]
    have hchGW : ∀ i < Vu.chGraphs.length,
        r_u.chGPtrs.getD i 0 + (Vu.chGraphs.getD i ⟨0, []⟩).encode.length < 2 ^ w := by
      intro i hi
      have hVu_cg : Vu.chGraphs = r_u.chGraphs := by rw [hVu]; rfl
      rw [hVu_cg] at hi ⊢
      have hiC : i < C_u.length := by have := hval_u.2.2.2.2.1; dsimp only [C_u, k, r_u] at *; wr_omega
      have hch_i := hrec_u'.2.2.2.1 i hiC
      wr_set c := C_u.getD i 0
      have hc_mem : c ∈ C_u := by dsimp only [c]; rw [List.getD_eq_getElem _ _ hiC]; exact List.getElem_mem hiC
      have hc_lt : c < k := (mem_childrenFun_iff.mp hc_mem).1
      have hc_ne_r : c ≠ env.out.r.1 := (mem_childrenFun_iff.mp hc_mem).2.1
      have hrec_c := rocModelRec_of_postInv env.out env.hinv env.hfl0 hc_lt
      have hval_c := hrec_c.2.2.1
      have hch_hpEnd := hrec_hpEnd_le c hc_lt
      have hch_H := hval_c.2.2.2.2.2.2.2.2.2.2.1 hc_ne_r
      rw [hch_i.1, hch_i.2]
      dsimp only [env, k] at hch_hpEnd hch_H hcurW ⊢; wr_omega
    have hVu_B : Vu.B = bagFun env.out.D u.1 := by rw [hVu]; rfl
    have hVu_OE : Vu.ownedE = ownedEdgeIdsFun env.G env.out.dist env.out.high u.1 := by rw [hVu]; rfl
    have hVu_S : Vu.S = sepFun env.X env.out.r.1 env.out.high (bagFun env.out.D) u.1 := by rw [hVu]; rfl
    have hVu_csL : Vu.chSeps.length = C_u.length := by rw [hVu]; simp [rocModelBagView, rocAssembledGraph_bagAssemblyView, C_u, k]
    have hVu_cbL : Vu.chBases.length = C_u.length := by rw [Vu.hchBasesLen, hVu_csL]
    have hVu_J : Vu.J = rocAssembledGraph env.G (bagFun env.out.D u.1)
        (ownedEdgeIdsFun env.G env.out.dist env.out.high u.1)
        (C_u.map (sepFun env.X env.out.r.1 env.out.high (bagFun env.out.D))) r_u.chGraphs := by
      rw [hVu]; rfl
    have h1 := hval_u.1
    have h2 := hval_u.2.1
    have h3 := hval_u.2.2.1
    have h4 := hval_u.2.2.2.1
    have h5 := hval_u.2.2.2.2.2.1
    unfold BagDescWordBounds
    dsimp only [stepLiftInp, jPtr, chGPtrArr, basePtr, scVal, scOff, dPtr, r_u, C_u, totSc, env, k] at *
    refine ⟨by rw [hVu_B]; wr_omega, by rw [hVu_OE]; wr_omega, by rw [hVu_S]; wr_omega,
      by rw [hVu_csL]; wr_omega, by rw [hscStart_eq]; wr_omega, by rw [hVu_cbL]; wr_omega,
      by wr_omega, hchGW, by rw [hVu_J]; wr_omega, by rw [htbl_eq]; wr_omega, hw1⟩
  have hdesc_un : rocModelBagDescAssn env.hG env.hXnd env.out env.hinv env.hfl0 u.1 u.2 =
      bagDescAssn stepLiftInp.descPtr stepLiftInp.V stepLiftInp.bPtr stepLiftInp.oePtr stepLiftInp.sPtr
        stepLiftInp.scOffPtr stepLiftInp.scValPtr stepLiftInp.basePtr stepLiftInp.chGPtrArr
        stepLiftInp.jPtr stepLiftInp.tblPtr stepLiftInp.chGPtrs := by
    unfold rocModelBagDescAssn; dsimp only [stepLiftInp]; rw [hVu]
  have hLiftPre : RocStepLiftPre w C_lift stepLiftInp := by
    unfold RocStepLiftPre
    have hM : ∃ hR : req.row.IsValid Vu.S.length,
        (req.row.toRow (Vu.S.map fun v => Vu.B.idxOf v) Vu.hS_ren_nd
          (by simpa using hR)).HasModel Vu.J := hVu.symm ▸ htop_val.2.1
    have hV : req.IsValid Vu.S.length d' b m₀ := hVu.symm ▸ htop_val.1
    have hreq_le_hp : reqPtr + req.encode.length ≤ inp.liftHp := htop_val.2.2
    have hlift_le_rem : liftBudU ≤ inp.freeRem := by wr_omega
    dsimp only [stepLiftInp, env, k, liftBudU, d', eMax] at hsbL hsrL hsp_lt htailSp hlift_le_rem hremLe hlmW ⊢
    refine ⟨env.hG, hchG_len, hV, hM,
      by wr_omega, by wr_omega, htop_match.1, htop_match.2, by rw [hdescL]; exact u.2, hdesc_u,
      htcW, hs2W, by wr_omega, by wr_omega, by rw [hdescL]; exact hdW, hgW, hdp_uW, hbd_uW,
      by wr_omega, by wr_omega, hw1⟩
  have hLiftCred : (liftBudU + 120 : ℤ) ≤ (rocRemCred env inp.vis : ℤ) := by
    unfold rocPerBagCred at hremC_sp; wr_omega
  sep_apply hro_eq
  sep_apply htr7_sp
  sep_apply hstk_sp
  sep_apply hfree_eq
  sep_apply hdesc_un
  sep_step from stepLiftInp -- newHp := stepLiftP(trCtx, st2)
  · sep_apply hdesc_un.symm
    have huOp : rocModelBagDescAssn env.hG env.hXnd env.out env.hinv env.hfl0 u.1 u.2 =
        rtOp (rocModelBagDescAssn env.hG env.hXnd env.out env.hinv env.hfl0 u.1 u.2) := (rtOp_eq _).symm
    sep_apply huOp
    have hout_lo : inp.liftHp + 2 ≤ outPtr := ‹_›
    have hout_hi : outPtr + out.encode.length ≤ newHp := ‹_›
    have hnew_le : newHp ≤ inp.liftHp + liftBudU := ‹_›
    have hstep : IsBagLiftStep Vu req b m₀ out := ‹_›
    sep_step -- sp := mem[st2] - 1
    sep_step -- stkBag := mem[trCtx + 11]
    sep_apply htr7_sp.symm
    have hsp_sb : stepLiftInp.sp < stepLiftInp.stkBag.length := by dsimp only [stepLiftInp]; wr_omega
    sep_step -- u := mem[stkBag + sp]
    have hu_eq : u_1 = u.1 := by
      rw [hu_1, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact htop_match.1
    subst hu_eq
    sep_step -- liftHp := mem[st2 + 1]
    sep_step -- outP := mem[liftHp]
    have hctxV_ok : ∀ q ∈ out.ctxV, q.1 < b ∧ q.2 < env.G.n := fun q hq => by
      have h1 := hstep.2.2.1 q hq
      exact ⟨h1.1, Vu.hB_lt q.2 h1.2⟩
    have hctxJ_ok : ∀ q ∈ out.ctxJ, q.1 < m₀ := fun q hq => (hstep.2.2.2.2.2.2.1 q hq).1
    have hts_lt : ∀ t ∈ out.childTasks, t.1 < C_u.length := fun t ht => by
      have := (hstep.2.1 t ht).1
      rw [hVu] at this
      simpa [rocModelBagView, rocAssembledGraph_bagAssemblyView, C_u] using this
    have hch_len_le : out.childTasks.length ≤ C_u.length := by
      have hsub : (out.childTasks.map Prod.fst).toFinset ⊆ Finset.range C_u.length := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact Finset.mem_range.mpr (hts_lt t ht)
      calc out.childTasks.length = (out.childTasks.map Prod.fst).length := by simp
        _ = (out.childTasks.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hstep.1).symm
        _ ≤ (Finset.range C_u.length).card := Finset.card_le_card hsub
        _ = C_u.length := Finset.card_range _
    have hout_len : out.encode.length =
        1 + 2 * out.ctxV.length + (1 + 2 * out.ctxE.length) + (1 + 2 * out.ctxJ.length) + 1 +
        (out.childTasks.flatMap fun q => q.1 :: q.2.encode).length := by
      unfold BagLiftOut.encode
      simp only [List.length_append, List.length_cons, List.length_nil, rocEncPairs_length]
    have happCost_le : rocApplyLiftCtxCost out ≤
        23 * rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u.1 + 10 := by
      unfold rocApplyLiftCtxCost
      have : out.encode.length ≤ rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u.1 := by wr_omega
      wr_omega
    have hpushCost_le : rocPushChildrenCost out.childTasks ≤
        30 * rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u.1 +
        140 * C_u.length := by
      unfold rocPushChildrenCost
      have h1 := rocChildTasks_labels_sum_le out.childTasks
      have h2 : 4 + (out.childTasks.flatMap fun q => q.1 :: q.2.encode).length ≤
          rocBagLiftBud C_lift eBound (d := env.d) env.out env.st u.1 := by wr_omega
      have h3 := Nat.mul_le_mul_left 140 hch_len_le
      wr_omega
    let chTasksPtr := outPtr + 1 + 2 * out.ctxV.length + 1 + 2 * out.ctxE.length + 1 + 2 * out.ctxJ.length
    have hout_sp_ch : Assn.list outPtr out.encode =
        Assn.list outPtr (rocEncPairs out.ctxV ++ rocEncPairs out.ctxE ++ rocEncPairs out.ctxJ) *
        Assn.list chTasksPtr (out.childTasks.length ::
          out.childTasks.flatMap fun q => q.1 :: q.2.encode) := by
      unfold BagLiftOut.encode
      rw [List.append_assoc _ [out.childTasks.length], List.singleton_append, Assn.list_append]
      simp only [List.length_append, rocEncPairs_length]
      rw [show outPtr + (1 + 2 * out.ctxV.length + (1 + 2 * out.ctxE.length) + (1 + 2 * out.ctxJ.length)) =
        chTasksPtr by dsimp only [chTasksPtr]; wr_omega]
    obtain ⟨chHdr, hch_sp, _⟩ := rocChildTasks_split_assn (chTasksPtr + 1) out.childTasks
    have hout_split_all : Assn.list outPtr out.encode =
        (Assn.list outPtr (rocEncPairs out.ctxV ++ rocEncPairs out.ctxE ++ rocEncPairs out.ctxJ) *
          (chTasksPtr ↦ out.childTasks.length) * chHdr) *
        ((rocChildTaskPtrs (chTasksPtr + 1) out.childTasks).map fun t => Assn.list t.2.2 t.2.1.encode).prod := by
      rw [hout_sp_ch, Assn.list_cons, hch_sp]; ac_rfl
    have hstep0 : IsBagLiftStep (rocModelBagView env.hG env.hXnd env.out env.hinv env.hfl0 u.1 u.2)
        req b m₀ out := hVu ▸ hstep
    have hsp_le' : sp + out.childTasks.length ≤ k := rocTraceStep_sp_le env hI hstep0
    let apInp : RocTraceApplyPushInput :=
      { n := env.G.n, b := b, m₀ := m₀, k := k, u := u.1, sp := sp,
        outP := outPtr, newHp := newHp, trCtx := env.trCtx, st2 := env.st2,
        chOff := env.out.chOff, chVal := env.out.chVal,
        brIdA := env.brIdA, rootsA := env.rootsA, jArrA := env.jArrA,
        stkBagA := env.stkBagA, stkReqA := env.stkReqA,
        s0 := sp + 1, s1 := inp.liftHp,
        chFun := childrenFun env.out.par env.out.r.1 k,
        accV := rocAllCtxV inp.vis inp.outOf, accJ := rocAllCtxJ inp.vis inp.outOf,
        out := out, brId := inp.brId, roots := inp.roots, jArr := inp.jArr,
        stkBag := inp.stkBag, stkReq := inp.stkReq }
    have hApPre : RocStepApplyPushPre w apInp := by
      unfold RocStepApplyPushPre
      have hnew_lt : newHp < 2 ^ w := by
        have h1 : liftBudU ≤ inp.freeRem := by wr_omega
        dsimp only [env] at hremLe hlmW; wr_omega
      dsimp only [apInp, env, k] at hsbL hsrL hsp_le' hrootsL hjArrL hout_hi hnew_lt ⊢
      refine ⟨u.2, harr, hctxV_ok, hctxJ_ok, hts_lt, by wr_omega, by wr_omega, htcW, hs2W, hcoW, hcvW,
        by wr_omega, hbrW, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hbW, hnew_lt, hw1⟩
    sep_step from apInp -- ign := applyPushP(...)
    · sep_apply huOp.symm
      have hroots'_len : roots'.length = inp.roots.length := ‹_›
      have hjArr'_len : jArr'.length = inp.jArr.length := ‹_›
      have harr' : RocTraceArrInv env.G.n b m₀
          (out.ctxV ++ rocAllCtxV inp.vis inp.outOf) (out.ctxJ ++ rocAllCtxJ inp.vis inp.outOf)
          brId' roots' jArr' := ‹_›
      obtain ⟨_, _, hI'⟩ := rocTraceInv_step env hI hstep0 hliftBud_le hout_lo hout_hi
        hnew_le harr' (by wr_omega) (by wr_omega) hout_split_all
      sep_apply hout_split_all
      sep_apply hro_eq.symm
      let pushedRaw := rocChildTaskPtrs (chTasksPtr + 1) out.childTasks
      let pushed : List (Fin k × LiftReq × ℕ) :=
        pushedRaw.pmap (fun (t : ℕ × LiftReq × ℕ) ht =>
          have hc_lt : C_u.getD t.1 0 < k := by
            have ht_in : (t.1, t.2.1) ∈ out.childTasks := mem_rocChildTaskPtrs_fst_snd ht
            exact (mem_childrenFun_iff.mp (by
              rw [List.getD_eq_getElem _ _ (hts_lt _ ht_in)]
              exact List.getElem_mem (hts_lt _ ht_in))).1
          (⟨C_u.getD t.1 0, hc_lt⟩, t.2.1, t.2.2)) (fun _ ht => ht)
      have hstk'_eq : rocStkReqsAssn stkInit *
          (pushedRaw.map fun t => Assn.list t.2.2 t.2.1.encode).prod =
          rocStkReqsAssn (stkInit ++ pushed) := by
        simp only [rocStkReqsAssn, List.map_append, List.prod_append]
        congr 1; simp only [pushed, List.map_pmap, List.pmap_eq_map]
      have hstk'_len : sp + out.childTasks.length = (stkInit ++ pushed).length := by
        simp [pushed, pushedRaw, rocChildTaskPtrs_length, sp]
      sep_apply hstk'_eq
      refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocTraceStepSpec, Expr.size]
      let outHdr : Assn :=
        Assn.list outPtr (rocEncPairs out.ctxV ++ rocEncPairs out.ctxE ++ rocEncPairs out.ctxJ) *
        (chTasksPtr ↦ out.childTasks.length) * chHdr
      let usedBlk' : Assn :=
        inp.usedBlk * Assn.list reqPtr req.encode *
        (inp.liftHp ↦ outPtr) * (inp.liftHp + 1 ↦ out.encode.length) *
        Assn.block (inp.liftHp + 2) (outPtr - (inp.liftHp + 2)) * outHdr *
        Assn.block (outPtr + out.encode.length) (newHp - (outPtr + out.encode.length))
      let stkBag' := inp.stkBag.take sp ++ (pushedRaw.map fun t => C_u.getD t.1 0) ++
        inp.stkBag.drop (sp + out.childTasks.length)
      let stkReq' := inp.stkReq.take sp ++ (pushedRaw.map fun t => t.2.2) ++
        inp.stkReq.drop (sp + out.childTasks.length)
      refine le_iSup12_gc _ (insert u inp.vis) (stkInit ++ pushed)
        (Function.update inp.reqOf u req) (Function.update inp.outOf u out)
        brId' roots' jArr' stkBag' stkReq' newHp tailSp usedBlk' ?_
      have hpure : [inp.env.trCtx, inp.env.st2] = [inp.env.trCtx, inp.env.st2] ∧ (0 : ℕ) = 0 ∧
          (insert u inp.vis).card = inp.vis.card + 1 ∧
          RocTraceInv inp.env (insert u inp.vis) (stkInit ++ pushed)
            (Function.update inp.reqOf u req) (Function.update inp.outOf u out)
            brId' roots' jArr' stkBag' stkReq' newHp tailSp usedBlk' :=
        ⟨rfl, rfl, Finset.card_insert_of_notMem hu_nvis, by rw [← htailSp]; exact hI'⟩
      rw [pure_eq_one_rt hpure, one_mul, ← hstk'_len]
      have hcr_split : ∀ (c1 c2 : ℤ), $ c1 = $ c2 * $ (c1 - c2) := fun c1 c2 => by
        rw [← Assn.credits_add]; congr 1; wr_omega
      dsimp only [usedBlk', outHdr, stkBag', stkReq', env, k, pushedRaw, C_u, chTasksPtr, sp, apInp, stepLiftInp]
      simp only [List.prod_cons, List.prod_nil, mul_one]
      generalize rocTraceReadOnlyAssn inp.env = aRO
      generalize rocStkReqsAssn (stkInit ++ pushed) = aSK
      rw [hcr_split _ (rocRemCred inp.env (insert u inp.vis) + 40 : ℤ)]
      wr_set cEx : ℤ := _ - (rocRemCred inp.env (insert u inp.vis) + 40 : ℤ)
      have hcEx : (0 : ℤ) ≤ cEx := by
        unfold rocPerBagCred at hremC_sp
        dsimp only [cEx, env, k, liftBudU, d', eMax, C_u, stepLiftInp, apInp] at hremC_sp hliftBud_le happCost_le hpushCost_le ⊢
        wr_omega
      refine le_trans (le_of_eq (by ac_rfl))
        (Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc hcEx))

/-- Top-down DFS lift loop for a single kept root row: repeatedly executes `rocTraceStep` while
`0 < mem[st2]` (`sp > 0`), and returns the final lift heap pointer `mem[st2 + 1]`. -/
wram_def rocTraceOneRow (stepP : ℕ) (trCtx, st2) {
  sp := mem[st2]
  while 0 < sp {
    ign := stepP(trCtx, st2)
    sp := mem[st2]
  }
  return mem[st2 + 1]
}

/-- Named input for `rocTraceOneRowSpec`. -/
structure RocTraceOneRowInput (C_lean : ℕ → ℕ) (C'_lean : ℕ) (eBound C_tg : ℕ × ℕ → ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) (C_lift : ℕ × ℕ × ℕ → ℕ) where
  env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift
  roots : List ℕ
  jArr : List ℕ
  stkBag : List ℕ
  stkReq : List ℕ
  freeRem0 : ℕ

/-- Specification of `rocTraceOneRow`: starting from the root request pushed at `env.liftBase`
with zeroed `brId` and `freeRem0 ≥ rocRemHeap env ∅ + env.rTail`, runs to `sp = 0`, yields valid
branch sets `Bs` for `rocRunBranchBfs` + witness constructor, collapses the lift arena
`[env.liftBase, liftHp')` to `Assn.block`, and returns `liftHp'` with `Assn.free liftHp' env.rTail`. -/
def rocTraceOneRowSpec (w : ℕ) (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (C_lift : ℕ × ℕ × ℕ → ℕ) :
    Spec (RocTraceOneRowInput C_lean C'_lean eBound C_tg T_bag C_lift) where
  pre := fun inp args =>
    let rReq := rocRootLiftReq inp.env.R
    ⌜args = [inp.env.trCtx, inp.env.st2] ∧
      RocTraceWordBounds w inp.env ∧
      inp.roots.length = inp.env.bCap ∧
      inp.jArr.length = inp.env.mCap ∧
      inp.stkBag.length = inp.env.out.D.k ∧
      inp.stkReq.length = inp.env.out.D.k ∧
      rocRemHeap inp.env ∅ + inp.env.rTail ≤ inp.freeRem0 ∧
      inp.env.liftBase + rReq.encode.length + inp.freeRem0 ≤ inp.env.liftBound⌝ *
    rocTraceReadOnlyAssn inp.env *
    Assn.list inp.env.brIdA (List.replicate inp.env.G.n 0) *
    Assn.list inp.env.rootsA inp.roots *
    Assn.list inp.env.jArrA inp.jArr *
    Assn.list inp.env.stkBagA (inp.stkBag.set 0 inp.env.out.r.1) *
    Assn.list inp.env.stkReqA (inp.stkReq.set 0 inp.env.liftBase) *
    (inp.env.st2 ↦ 1) *
    ((inp.env.st2 + 1) ↦ (inp.env.liftBase + rReq.encode.length)) *
    Assn.list inp.env.liftBase rReq.encode *
    Assn.free (inp.env.liftBase + rReq.encode.length) inp.freeRem0 *
    $ (rocRemCred inp.env ∅ + 60 : ℤ)
  post := fun inp args liftHp' =>
    ⨆ (brId' : List ℕ) (roots' : List ℕ) (jArr' : List ℕ)
      (stkBag' : List ℕ) (stkReq' : List ℕ)
      (Bs : List (Finset ℕ)),
    ⌜args = [inp.env.trCtx, inp.env.st2] ∧
      inp.env.liftBase ≤ liftHp' ∧
      liftHp' + inp.env.rTail ≤ inp.env.liftBound ∧
      brId'.length = inp.env.G.n ∧
      roots'.length = inp.env.bCap ∧
      jArr'.length = inp.env.mCap ∧
      stkBag'.length = inp.env.out.D.k ∧
      stkReq'.length = inp.env.out.D.k ∧
      Bs.length = inp.env.R.graph.n ∧
      (∀ u (hu : u < Bs.length),
        Bs[u]'hu ⊆ Finset.range inp.env.G.n ∧ inp.env.G.IsConnectedSet ((Bs[u]'hu) : Set ℕ) ∧
        roots'.getD u 0 ∈ Bs[u]'hu ∧
        ∀ v < inp.env.G.n, brId'.getD v 0 = u + 1 ↔ v ∈ Bs[u]'hu) ∧
      (∀ u (hu : u < Bs.length) v (hv : v < Bs.length), u ≠ v → Disjoint (Bs[u]'hu) (Bs[v]'hv)) ∧
      (∀ (Qs Ts : List (List ℕ)),
        Qs.length = Bs.length → Ts.length = Bs.length →
        (∀ u (hu : u < Bs.length),
          (Qs.getD u []).Nodup ∧ (Qs.getD u []).toFinset = Bs[u]'hu ∧
          IsBranchTree inp.env.G (Bs[u]'hu) (Ts.getD u [])) →
        RowWitness.IsValid inp.env.G inp.env.X inp.env.R ⟨Qs, Ts, jArr'.take inp.env.R.graph.m⟩)⌝ *
    rocTraceReadOnlyAssn inp.env *
    Assn.list inp.env.brIdA brId' *
    Assn.list inp.env.rootsA roots' *
    Assn.list inp.env.jArrA jArr' *
    Assn.list inp.env.stkBagA stkBag' *
    Assn.list inp.env.stkReqA stkReq' *
    (inp.env.st2 ↦ 0) *
    ((inp.env.st2 + 1) ↦ liftHp') *
    Assn.block inp.env.liftBase (liftHp' - inp.env.liftBase) *
    Assn.free liftHp' inp.env.rTail

/-- State tuple carried across iterations of `rocTraceOneRow`. -/
private structure RocLoopSt {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (env : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift) where
  vis : Finset (Fin env.out.D.k)
  stk : List (Fin env.out.D.k × LiftReq × ℕ)
  reqOf : Fin env.out.D.k → LiftReq
  outOf : Fin env.out.D.k → BagLiftOut
  brId : List ℕ
  roots : List ℕ
  jArr : List ℕ
  stkBag : List ℕ
  stkReq : List ℕ
  liftHp : ℕ
  freeRem : ℕ
  usedBlk : Assn

theorem rocTraceOneRow_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocTraceOneRow stepP))
    (hstep : Meets w p stepP (rocTraceStepSpec w C_lean C'_lean eBound C_tg T_bag C_lift)) :
    Meets w p f (rocTraceOneRowSpec w C_lean C'_lean eBound C_tg T_bag C_lift) := by
  sep_enter inp with hwb hrootsL hjArrL hsbL hsrL hfree0 hliftBnd
  let env := inp.env
  let rReq := rocRootLiftReq env.R
  have hI0 := rocTraceInv_init env hrootsL hjArrL hsbL hsrL hfree0 hliftBnd
  sep_step -- sp := mem[st2]
  sep_apply (show Assn.list env.liftBase rReq.encode =
      rocStkReqsAssn [(env.out.r, rReq, env.liftBase)] * (1 : Assn) by
    simp [rocStkReqsAssn])
  let s0 : RocLoopSt env :=
    ⟨∅, [(env.out.r, rReq, env.liftBase)], fun _ => rReq,
     fun _ => ⟨[], [], [], []⟩, List.replicate env.G.n 0, inp.roots, inp.jArr,
     inp.stkBag.set 0 env.out.r.1, inp.stkReq.set 0 env.liftBase,
     env.liftBase + rReq.encode.length, inp.freeRem0, 1⟩
  sep_while (fun (s : RocLoopSt env) =>
    ⟨[env.trCtx, env.st2, s.stk.length, 0],
     RocTraceInv env s.vis s.stk s.reqOf s.outOf s.brId s.roots s.jArr s.stkBag s.stkReq
       s.liftHp s.freeRem s.usedBlk,
     (rocRemCred env s.vis + 25 : ℤ),
     [rocTraceReadOnlyAssn env,
      Assn.list env.brIdA s.brId,
      Assn.list env.rootsA s.roots,
      Assn.list env.jArrA s.jArr,
      Assn.list env.stkBagA s.stkBag,
      Assn.list env.stkReqA s.stkReq,
      (env.st2 ↦ s.stk.length),
      ((env.st2 + 1) ↦ s.liftHp),
      rocStkReqsAssn s.stk,
      s.usedBlk,
      Assn.free s.liftHp s.freeRem]⟩)
    (fun s => env.out.D.k - s.vis.card) from s0 with s
  · -- Body: `0 < s.stk.length`
    let stepInp : RocTraceStepInput C_lean C'_lean eBound C_tg T_bag C_lift :=
      ⟨env, s.vis, s.stk, s.reqOf, s.outOf, s.brId, s.roots, s.jArr, s.stkBag, s.stkReq,
        s.liftHp, s.freeRem, s.usedBlk⟩
    have hcard_lt : s.vis.card < env.out.D.k := by
      have := hinv.2.2.2.1; wr_omega
    sep_step from stepInp -- ign := stepP(trCtx, st2)
    · have hcard' : vis'.card = s.vis.card + 1 := ‹_›
      have hI' : RocTraceInv env vis' stk' reqOf' outOf' brId' roots' jArr'
          stkBag' stkReq' liftHp' freeRem' usedBlk' := ‹_›
      sep_step -- sp := mem[st2]
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (⟨vis', stk', reqOf', outOf', brId',
        roots', jArr', stkBag', stkReq', liftHp', freeRem', usedBlk'⟩ : RocLoopSt env)) le_rfl)
      have hdec : env.out.D.k - vis'.card < env.out.D.k - s.vis.card := by wr_omega
      have hpair : argRegs [env.trCtx, env.st2, stk'.length, 0] =
          argRegs [env.trCtx, env.st2, stk'.length, 0] ∧
          RocTraceInv env vis' stk' reqOf' outOf' brId' roots' jArr'
            stkBag' stkReq' liftHp' freeRem' usedBlk' := ⟨rfl, hI'⟩
      rw [eq_true hdec, Assn.pure_true, one_mul, eq_true hpair, Assn.pure_true, one_mul]
      simp only [List.prod_cons, List.prod_nil, mul_one, stepInp, env]
      rw [show (↑(rocRemCred inp.env s.vis) + 25 - 4 - ↑(rocRemCred inp.env s.vis) +
            (↑(rocRemCred inp.env vis') + 40) - 7 : ℤ) =
          (↑(rocRemCred inp.env vis') + 25) + 29 by wr_omega,
        Assn.credits_add, mul_assoc, mul_comm ($ (29 : ℤ)), ← mul_assoc]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
  · -- Exit: `s.stk.length = 0`, so `s.stk = []`
    have hstk0 : s.stk.length = 0 := by wr_omega
    have hstk_nil : s.stk = [] := List.eq_nil_of_length_eq_zero hstk0
    have hinv_nil : RocTraceInv env s.vis [] s.reqOf s.outOf s.brId s.roots s.jArr
        s.stkBag s.stkReq s.liftHp s.freeRem s.usedBlk := hstk_nil ▸ hinv
    obtain ⟨hrTail_le, hlift_le, hblk, Bs, hBsLen, hbrLen, hBsProps, hBsDisj, hWit⟩ :=
      rocTraceInv_done env hinv_nil
    have hfree_shrink : Assn.free s.liftHp s.freeRem ≤ Assn.free s.liftHp env.rTail * Assn.gc := by
      rw [show s.freeRem = env.rTail + (s.freeRem - env.rTail) by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
    sep_apply (show rocStkReqsAssn s.stk * s.usedBlk ≤
        Assn.block env.liftBase (s.liftHp - env.liftBase) by
      rw [hstk_nil]; simpa [rocStkReqsAssn] using hblk)
    sep_apply hfree_shrink
    sep_step -- return mem[st2 + 1]
    rw [hstk0]
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of s.brId (Assn.le_iSup_of s.roots (Assn.le_iSup_of s.jArr
        (Assn.le_iSup_of s.stkBag (Assn.le_iSup_of s.stkReq (Assn.le_iSup_of Bs le_rfl)))))) le_rfl)
    have hpure : [inp.env.trCtx, inp.env.st2] = [inp.env.trCtx, inp.env.st2] ∧
        inp.env.liftBase ≤ s.liftHp ∧
        s.liftHp + inp.env.rTail ≤ inp.env.liftBound ∧
        s.brId.length = inp.env.G.n ∧
        s.roots.length = inp.env.bCap ∧
        s.jArr.length = inp.env.mCap ∧
        s.stkBag.length = inp.env.out.D.k ∧
        s.stkReq.length = inp.env.out.D.k ∧
        Bs.length = inp.env.R.graph.n ∧
        (∀ u (hu : u < Bs.length),
          Bs[u]'hu ⊆ Finset.range inp.env.G.n ∧ inp.env.G.IsConnectedSet ((Bs[u]'hu) : Set ℕ) ∧
          s.roots.getD u 0 ∈ Bs[u]'hu ∧
          ∀ v < inp.env.G.n, s.brId.getD v 0 = u + 1 ↔ v ∈ Bs[u]'hu) ∧
        (∀ u (hu : u < Bs.length) v (hv : v < Bs.length), u ≠ v → Disjoint (Bs[u]'hu) (Bs[v]'hv)) ∧
        (∀ (Qs Ts : List (List ℕ)),
          Qs.length = Bs.length → Ts.length = Bs.length →
          (∀ u (hu : u < Bs.length),
            (Qs.getD u []).Nodup ∧ (Qs.getD u []).toFinset = Bs[u]'hu ∧
            IsBranchTree inp.env.G (Bs[u]'hu) (Ts.getD u [])) →
          RowWitness.IsValid inp.env.G inp.env.X inp.env.R ⟨Qs, Ts, s.jArr.take inp.env.R.graph.m⟩) :=
      ⟨rfl, hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hlift_le, hbrLen,
        hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hinv.1, hinv.2.1, hBsLen, hBsProps, hBsDisj, hWit⟩
    rw [eq_true hpure, Assn.pure_true, one_mul]
    simp only [List.prod_cons, List.prod_nil, mul_one, env]
    rw [mul_comm ($ (↑(rocRemCred inp.env s.vis) + 25 - 9))]
    exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl)) (Assn.credits_le_gc (by wr_omega))
  · simp only [s0, mul_one, List.length_singleton]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by dsimp only [env]; wr_omega))

/-! ## Section 3: Root-table witness skip and kept-row count pre-pass -/

/-- Skip an encoded `RowWitness` at `wPtr`, returning `wPtr + W.encode.length`. -/
wram_def rocSkipRootWitness (skipListsP : ℕ) (wPtr) {
  p1 := skipListsP(wPtr)
  p2 := skipListsP(p1)
  jeLen := mem[p2]
  return p2 + 1 + jeLen
}

/-- Specification of `rocSkipRootWitness`. -/
def rocSkipRootWitnessSpec (w : ℕ) : Spec RowWitness where
  pre := fun W args => ⨆ wPtr : ℕ,
    ⌜args = [wPtr] ∧ wPtr + W.encode.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list wPtr W.encode *
    $ ((30 * W.encode.length : ℕ) : ℤ)
  post := fun W args v => ⨆ wPtr : ℕ,
    ⌜args = [wPtr] ∧ v = wPtr + W.encode.length⌝ *
    Assn.list wPtr W.encode

theorem rocSkipRootWitness_meets {w : ℕ} {p : Program} {f skipListsP : ℕ}
    (hp : p.procs[f]? = some (rocSkipRootWitness skipListsP))
    (hskip : Meets w p skipListsP (rocSkipEncListsSpec w)) :
    Meets w p f (rocSkipRootWitnessSpec w) := by
  sep_enter W with hwW hw1
  have hW_len : W.encode.length =
      (encLists W.branches).length + (encLists W.branchTrees).length + 1 + W.joinEdges.length := by
    unfold RowWitness.encode encList
    simp only [List.length_append, List.length_cons]; wr_omega
  have hbr_ge : W.branches.length + 1 ≤ (encLists W.branches).length :=
    rt_encLists_length_ge W.branches
  have hbt_ge : W.branchTrees.length + 1 ≤ (encLists W.branchTrees).length :=
    rt_encLists_length_ge W.branchTrees
  have hsp : Assn.list wPtr W.encode =
      Assn.list wPtr (encLists W.branches) *
      Assn.list (wPtr + (encLists W.branches).length) (encLists W.branchTrees) *
      ((wPtr + (encLists W.branches).length + (encLists W.branchTrees).length) ↦ W.joinEdges.length) *
      Assn.list (wPtr + (encLists W.branches).length + (encLists W.branchTrees).length + 1) W.joinEdges := by
    unfold RowWitness.encode encList
    rw [Assn.list_append, Assn.list_append, Assn.list_cons, List.length_append]
    rw [show wPtr + ((encLists W.branches).length + (encLists W.branchTrees).length) =
      wPtr + (encLists W.branches).length + (encLists W.branchTrees).length by wr_omega]
    ac_rfl
  sep_apply hsp
  sep_step from W.branches -- p1 := skipListsP(wPtr)
  · subst p1
    sep_step from W.branchTrees -- p2 := skipListsP(p1)
    · subst p2
      sep_step -- jeLen := mem[p2]
      sep_apply hsp.symm
      sep_run

/-- Pre-pass over an encoded model-mode folio table at `tblPtr`: counts how many entries have
`R.detail ≤ d` using `rocScanLabelsDetail` and `rocSkipRootWitness`. -/
wram_def rocCountKeptRootRows (scanLabP skipWitP : ℕ) (d, tblPtr, st2) {
  cnt := mem[tblPtr]
  p := tblPtr + 1
  kept := 0
  for i in 0 .. cnt {
    rm := mem[p + 1]
    ign := scanLabP(p + 2 + rm + rm, st2)
    wPtr := mem[st2]
    det := mem[st2 + 1]
    p := skipWitP(wPtr)
    if det < d + 1 {
      kept := kept + 1
    } else {
      skip
    }
  }
  return kept
}

/-- Named input for `rocCountKeptRootRowsSpec`. -/
structure RocCountKeptInput where
  entries : List (ConcreteRow × RowWitness)
  d : ℕ
  tblPtr : ℕ
  st2 : ℕ
  st0 : ℕ
  st1 : ℕ

/-- Cost of `rocCountKeptRootRows`. -/
def rocCountKeptCost (entries : List (ConcreteRow × RowWitness)) : ℕ :=
  80 * (encodeFolioTable entries).length + 80

/-- Specification of `rocCountKeptRootRows`. -/
def rocCountKeptRootRowsSpec (w : ℕ) : Spec RocCountKeptInput where
  pre := fun inp args =>
    ⌜args = [inp.d, inp.tblPtr, inp.st2] ∧
      (∀ e ∈ inp.entries, e.1.labels.length = e.1.graph.n) ∧
      inp.tblPtr + (encodeFolioTable inp.entries).length < 2 ^ w ∧
      inp.st2 + 2 < 2 ^ w ∧ inp.d + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.tblPtr (encodeFolioTable inp.entries) *
    (inp.st2 ↦ inp.st0) * ((inp.st2 + 1) ↦ inp.st1) *
    $ (rocCountKeptCost inp.entries : ℤ)
  post := fun inp args v => ⨆ (s0 : ℕ) (s1 : ℕ),
    ⌜args = [inp.d, inp.tblPtr, inp.st2] ∧
      v = (inp.entries.filter fun e => decide (e.1.detail ≤ inp.d)).length⌝ *
    Assn.list inp.tblPtr (encodeFolioTable inp.entries) *
    (inp.st2 ↦ s0) * ((inp.st2 + 1) ↦ s1)

theorem rocCountKeptRootRows_meets {w : ℕ} {p : Program} {f scanLabP skipWitP : ℕ}
    (hp : p.procs[f]? = some (rocCountKeptRootRows scanLabP skipWitP))
    (hscan : Meets w p scanLabP (rocScanLabelsDetailSpec w))
    (hskip : Meets w p skipWitP (rocSkipRootWitnessSpec w)) :
    Meets w p f (rocCountKeptRootRowsSpec w) := by
  sep_enter inp with hlab htblW hstW hdW hw1
  let flat := inp.entries.flatMap fun e => e.1.encode ++ e.2.encode
  have henc_len : (encodeFolioTable inp.entries).length = 1 + flat.length := by
    unfold encodeFolioTable; simp only [List.length_cons, flat]; wr_omega
  have hcons : Assn.list inp.tblPtr (encodeFolioTable inp.entries) =
      (inp.tblPtr ↦ inp.entries.length) * Assn.list (inp.tblPtr + 1) flat := by
    unfold encodeFolioTable; exact Assn.list_cons _ _ _
  have hent_ge : ∀ e : ConcreteRow × RowWitness, 6 ≤ e.1.encode.length + e.2.encode.length := by
    intro ⟨R, W⟩
    have h1 : 3 ≤ R.encode.length := by
      unfold ConcreteRow.encode; rw [List.length_append, graph_encode_length]
      have := rt_encLists_length_ge R.labels; wr_omega
    have h2 : 3 ≤ W.encode.length := by
      unfold RowWitness.encode encList
      simp only [List.length_append, List.length_cons]
      have := rt_encLists_length_ge W.branches
      have := rt_encLists_length_ge W.branchTrees
      wr_omega
    dsimp only; wr_omega
  have hlen_le_flat : 6 * inp.entries.length ≤ flat.length := by
    dsimp only [flat]; clear * - hent_ge
    induction inp.entries with
    | nil => simp
    | cons e es ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have := hent_ge e; wr_omega
  sep_apply hcons
  sep_step -- cnt := mem[tblPtr]
  subst cnt
  sep_step -- p := tblPtr + 1
  subst p_1
  sep_step -- kept := 0
  sep_apply (show Assn.list (inp.tblPtr + 1) flat =
      Assn.list (inp.tblPtr + 1) [] *
      Assn.list (inp.tblPtr + 1 + 0) (inp.entries.flatMap fun e => e.1.encode ++ e.2.encode) by
    simp [flat])
  sep_for (fun i (st : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) =>
    let pref := (inp.entries.take i).flatMap fun e => e.1.encode ++ e.2.encode
    let suf := (inp.entries.drop i).flatMap fun e => e.1.encode ++ e.2.encode
    let keptI := ((inp.entries.take i).filter fun e => decide (e.1.detail ≤ inp.d)).length
    ⟨[inp.d, inp.tblPtr, inp.st2, inp.entries.length, inp.tblPtr + 1 + pref.length, keptI, i,
      st.1.1, st.1.2.1, st.1.2.2.1, st.1.2.2.2],
     i ≤ inp.entries.length,
     (75 * suf.length + 25 : ℤ),
     [(inp.tblPtr ↦ inp.entries.length),
      Assn.list (inp.tblPtr + 1) pref,
      Assn.list (inp.tblPtr + 1 + pref.length) suf,
      (inp.st2 ↦ st.2.1), ((inp.st2 + 1) ↦ st.2.2)]⟩) with st
  · -- Body
    let curE := inp.entries[i]'hhi
    let R := curE.1
    let W := curE.2
    let pref := (inp.entries.take i).flatMap fun e => e.1.encode ++ e.2.encode
    let sufRest := (inp.entries.drop (i + 1)).flatMap fun e => e.1.encode ++ e.2.encode
    have hdrop : inp.entries.drop i = curE :: inp.entries.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have hG_len : R.graph.encode.length = 2 + 2 * R.graph.m := graph_encode_length R.graph
    have hR_len : R.encode.length = 2 + 2 * R.graph.m + (encLists R.labels).length := by
      unfold ConcreteRow.encode; rw [List.length_append, hG_len]
    have hsuf_len : ((inp.entries.drop i).flatMap fun e => e.1.encode ++ e.2.encode).length =
        R.encode.length + W.encode.length + sufRest.length := by
      rw [hdrop, List.flatMap_cons, List.length_append, List.length_append]
    have htot_len : pref.length + R.encode.length + W.encode.length + sufRest.length = flat.length := by
      have h1 : inp.entries = inp.entries.take i ++ (curE :: inp.entries.drop (i + 1)) := by
        rw [← hdrop, List.take_append_drop]
      have h2 := congrArg (fun L => (L.flatMap fun e => e.1.encode ++ e.2.encode).length) h1
      simp only [List.flatMap_append, List.flatMap_cons, List.length_append] at h2
      dsimp only [pref, sufRest, flat, R, W] at h2 ⊢; wr_omega
    have hRW_sp : Assn.list (inp.tblPtr + 1 + pref.length) (R.encode ++ W.encode) =
        ((inp.tblPtr + 1 + pref.length) ↦ R.graph.n) *
        ((inp.tblPtr + 1 + pref.length + 1) ↦ R.graph.m) *
        Assn.list (inp.tblPtr + 1 + pref.length + 2) (edgeCells R.graph.edges) *
        Assn.list (inp.tblPtr + 1 + pref.length + 2 + 2 * R.graph.m) (encLists R.labels) *
        Assn.list (inp.tblPtr + 1 + pref.length + R.encode.length) W.encode := by
      rw [Assn.list_append]
      conv_lhs => rw [ConcreteRow.encode, Assn.list_append, Wram.list_encode_eq, hG_len]
      rw [show inp.tblPtr + 1 + pref.length + 1 + 1 = inp.tblPtr + 1 + pref.length + 2 by wr_omega,
        show inp.tblPtr + 1 + pref.length + (2 + 2 * R.graph.m) =
          inp.tblPtr + 1 + pref.length + 2 + 2 * R.graph.m by wr_omega]
      ac_rfl
    have hsuf_sp : Assn.list (inp.tblPtr + 1 + pref.length)
        ((inp.entries.drop i).flatMap fun e => e.1.encode ++ e.2.encode) =
        ((inp.tblPtr + 1 + pref.length) ↦ R.graph.n) *
        ((inp.tblPtr + 1 + pref.length + 1) ↦ R.graph.m) *
        Assn.list (inp.tblPtr + 1 + pref.length + 2) (edgeCells R.graph.edges) *
        Assn.list (inp.tblPtr + 1 + pref.length + 2 + 2 * R.graph.m) (encLists R.labels) *
        Assn.list (inp.tblPtr + 1 + pref.length + R.encode.length) W.encode *
        Assn.list (inp.tblPtr + 1 + pref.length + R.encode.length + W.encode.length) sufRest := by
      rw [hdrop, List.flatMap_cons, Assn.list_append, List.length_append,
        show inp.tblPtr + 1 + pref.length + (curE.1.encode.length + curE.2.encode.length) =
          inp.tblPtr + 1 + pref.length + R.encode.length + W.encode.length by dsimp only [R, W]; wr_omega]
      change Assn.list (inp.tblPtr + 1 + pref.length) (R.encode ++ W.encode) * _ = _
      rw [hRW_sp]
    have hlab_ge : R.labels.length + 1 ≤ (encLists R.labels).length :=
      rt_encLists_length_ge R.labels
    have hR_ge : R.labels.length + 3 ≤ R.encode.length := by wr_omega
    have hW_ge : 3 ≤ W.encode.length := by
      unfold RowWitness.encode encList; simp only [List.length_append, List.length_cons]
      have := rt_encLists_length_ge W.branches; have := rt_encLists_length_ge W.branchTrees; wr_omega
    have hkept_le_i : ((inp.entries.take i).filter fun e => decide (e.1.detail ≤ inp.d)).length ≤ i :=
      le_trans (List.length_filter_le _ _) (by simp)
    sep_apply hsuf_sp
    sep_step -- rm := mem[p + 1]
    subst rm
    sep_step from (R.labels, inp.tblPtr + 1 + pref.length + 2 + 2 * R.graph.m, inp.st2, st.2.1, st.2.2)
    · sep_step -- wPtr := mem[st2]
      sep_step -- det := mem[st2 + 1]
      have hwPtr_eq : wPtr = inp.tblPtr + 1 + pref.length + R.encode.length := by wr_omega
      subst hwPtr_eq
      have hdet_eq : det = R.detail := by
        rw [hdet]; unfold ConcreteRow.detail
        rw [hlab curE (List.getElem_mem hhi)]
      subst hdet_eq
      sep_step from W -- p := skipWitP(wPtr)
      · -- Merge `curE` back into `pref`
        have hpref_m : Assn.list (inp.tblPtr + 1) pref *
            (((inp.tblPtr + 1 + pref.length) ↦ R.graph.n) *
              ((inp.tblPtr + 1 + pref.length + 1) ↦ R.graph.m) *
              Assn.list (inp.tblPtr + 1 + pref.length + 2) (edgeCells R.graph.edges) *
              Assn.list (inp.tblPtr + 1 + pref.length + 2 + 2 * R.graph.m) (encLists R.labels) *
              Assn.list (inp.tblPtr + 1 + pref.length + R.encode.length) W.encode) =
            Assn.list (inp.tblPtr + 1) ((inp.entries.take (i + 1)).flatMap fun e => e.1.encode ++ e.2.encode) := by
          rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append, List.flatMap_singleton,
            Assn.list_append, ← hRW_sp]
        have hpref_len : ((inp.entries.take (i + 1)).flatMap fun e => e.1.encode ++ e.2.encode).length =
            pref.length + R.encode.length + W.encode.length := by
          rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append, List.flatMap_singleton,
            List.length_append, List.length_append]; dsimp only [pref, curE, R, W]; wr_omega
        have hkept_succ : ((inp.entries.take (i + 1)).filter fun e => decide (e.1.detail ≤ inp.d)).length =
            ((inp.entries.take i).filter fun e => decide (e.1.detail ≤ inp.d)).length +
              if R.detail ≤ inp.d then 1 else 0 := by
          rw [List.take_succ_eq_append_getElem hhi, List.filter_append, List.filter_cons,
            List.filter_nil, List.length_append]
          by_cases hd : R.detail ≤ inp.d <;> simp [curE, R, hd]
        sep_apply hpref_m
        sep_step -- if det < d + 1
        · sep_step -- kept := kept + 1
          all_goals
            dsimp only [pref, sufRest, curE, R, W] at *
            try (rw [hkept_succ]; split_ifs <;> wr_omega)
            try wr_omega
        · sep_step -- skip
          all_goals
            dsimp only [pref, sufRest, curE, R, W] at *
            try (rw [hkept_succ]; split_ifs <;> wr_omega)
            try wr_omega
    all_goals dsimp only [pref, sufRest, curE, R, W] at *; wr_omega
  · -- Exit
    have htake : inp.entries.take inp.entries.length = inp.entries := List.take_length
    have hdrop : inp.entries.drop inp.entries.length = [] := List.drop_length
    sep_apply (show Assn.list (inp.tblPtr + 1) ((inp.entries.take inp.entries.length).flatMap fun e => e.1.encode ++ e.2.encode) *
        Assn.list (inp.tblPtr + 1 + ((inp.entries.take inp.entries.length).flatMap fun e => e.1.encode ++ e.2.encode).length)
          ((inp.entries.drop inp.entries.length).flatMap fun e => e.1.encode ++ e.2.encode) =
        Assn.list (inp.tblPtr + 1) flat by
      rw [htake, hdrop]; simp [flat])
    sep_apply hcons.symm
    sep_run
  all_goals
    try unfold rocCountKeptCost
    try simp
    have hcast : ((inp.entries.map (Nat.cast ∘ fun e => e.1.encode.length)).sum : ℤ) +
        (inp.entries.map (Nat.cast ∘ fun e => e.2.encode.length)).sum = (flat.length : ℤ) := by
      dsimp only [flat]; clear * -
      induction inp.entries with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
          Function.comp_apply, Nat.cast_add] at ih ⊢
        wr_omega
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))

/-- Deterministic `Module String` bundling the DFS lift and root-table pre-pass procedures. -/
def rocRootTraceDfsMod (liftName : String) : Module String := ⟨[
  ("rocTraceStepLift", fun idx => rocTraceStepLift (idx liftName)),
  ("rocTraceStepApplyPush", fun idx => rocTraceStepApplyPush (idx "rocApplyLiftCtx") (idx "rocPushLiftChildren")),
  ("rocTraceStep", fun idx => rocTraceStep (idx "rocTraceStepLift") (idx "rocTraceStepApplyPush")),
  ("rocTraceOneRow", fun idx => rocTraceOneRow (idx "rocTraceStep")),
  ("rocSkipRootWitness", fun idx => rocSkipRootWitness (idx "rocSkipEncLists")),
  ("rocCountKeptRootRows", fun idx => rocCountKeptRootRows (idx "rocScanLabelsDetail") (idx "rocSkipRootWitness"))
]⟩

theorem rocRootTraceDfsMod_noRand (liftName : String) : (rocRootTraceDfsMod liftName).NoRand := by
  unfold rocRootTraceDfsMod; wram_no_rand

end MinorDecomp
