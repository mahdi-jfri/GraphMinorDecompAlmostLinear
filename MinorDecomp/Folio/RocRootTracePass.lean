module

public import MinorDecomp.Folio.RocRootTraceTable
import MinorDecomp.Wram.FastArithHook

/-!
# Model-mode postorder pass and root-tracing top module (`RocRootTracePass`)

This file completes the model-mode postorder pass of **the rows-or-clique step of Lemma 14.1**
("Rows or a clique", Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

* `rocPassModel` (`rocPassModel_meets`): runs `rocPostorderCore` with `mode = 1`; on early clique
  detection (`flag = 1`) emits `[1]` certifying `(completeGraph h).HasMinor G`; on `flag = 0` calls
  `rocTraceRootTable` to trace all kept root rows (`R.detail ≤ d`) into
  `0 :: encodeFolioTable entries` satisfying `IsFolioTable G X hXnd d entries`.
* `rocRootTraceTopMod` (`rocRootTraceTopMod_noRand`): deterministic `Module String` exporting
  `rocInitWriteTrCtx`, `rocInitWriteRtCtx`, `rocInitTraceCtxTail`, `rocInitTraceCtx`,
  `rocTraceRootTable`, and `rocPassModel`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Model-mode postorder pass of the rows-or-clique step of Lemma 14.1 (`rocPassModelSpec`): runs
`rocPostorderCore` with `mode = 1`; on `flag = 1` emits `[1]`; on `flag = 0` calls
`rocTraceRootTable` to trace all kept root rows (`R.detail ≤ d`) into an encoded folio table
`0 :: encodeFolioTable entries`. -/
wram_def rocPassModel (coreP traceP : ℕ) (h, d, gPtr, xPtr, a, hp) {
  endHp := coreP(1, h, d, gPtr, xPtr, a, hp + 2)
  hp1 := mem[hp + 2]
  hp2 := mem[hp + 3]
  k := mem[hp1]
  n := mem[hp1 + 12]
  stPtr := hp2 + n + k + k
  flag := mem[stPtr]
  if flag == 0 {
    retV := traceP(hp + 2, gPtr, endHp, hp)
    return retV
  } else {
    mem[endHp] := 1
    mem[hp] := endHp
    mem[hp + 1] := 1
    retV := endHp + 1
    return retV
  }
}

theorem rocPassModel_meets {w : ℕ} {p : Program} {f coreP traceP : ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {T_m : ℕ × ℕ → ℕ} {T_t : ℕ → ℕ} {T_e T_q : ℕ × ℕ → ℕ}
    {C_lift : ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocPassModel coreP traceP))
    (hcore : Meets w p coreP
      (rocPostorderCoreSpec w C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q))
    (htrace : Meets w p traceP
      (rocTraceRootTableSpec w C_lean C'_lean eBound C_tg T_bag C_lift)) :
    Meets w p f (rocPassModelSpec w
      (rocPassModelBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q C_lift)) := by
  sep_enter ⟨G, X, d, h, r⟩ with hh2 hG hXnd hXlt hgW hxW hhpW
  wr_set coreBud := rocPostCoreBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q
    (h, X.length, d) G.size
  wr_set traceBud := rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift (h, X.length, d) G.size
  wr_set bud := rocPassModelBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q C_lift
    (h, X.length, d) G.size
  have hbud_eq : bud = coreBud + traceBud + 600 := rfl
  have hfree0 : Assn.free hp_1 (bud + r) =
      (hp_1 ↦ 0) * ((hp_1 + 1) ↦ 0) *
      Assn.free (hp_1 + 2) (coreBud + (traceBud + 598 + r)) := by
    have hf1 : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    rw [show bud + r = 1 + (1 + (coreBud + (traceBud + 598 + r))) by wr_omega,
      Assn.free_add' hp_1 1 _, Assn.free_add' (hp_1 + 1) 1 _, hf1, hf1,
      show hp_1 + 1 + 1 = hp_1 + 2 by wr_omega]
    ac_rfl
  sep_apply hfree0
  sep_step from ⟨1, h, d, G, X, g, xPtr, hp_1 + 2, traceBud + 598 + r⟩ -- endHp := coreP(...)
  · have hhp1_lo : hp_1 + 2 + 12 ≤ hp1 := by with_reducible assumption
    have hhp1_bo : hp1 + 16 ≤ out.boPtr := by with_reducible assumption
    have hoe_hp2 : out.oeVal + G.m ≤ hp2 := by with_reducible assumption
    have hbase_end : hp2 + G.n + out.D.k + out.D.k + 3 ≤ st.curHp := by with_reducible assumption
    have hend_loop : st.curHp ≤ hp2 + rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (h, X.length, d) G.size := by
      with_reducible assumption
    have hend_core : st.curHp ≤ hp_1 + 2 + coreBud := by with_reducible assumption
    have hk_le : out.D.k ≤ C_lean (rowsOrCliqueM h X.length) * (G.size + 1) +
        C'_lean * (G.size + X.length * X.length + 1) := by with_reducible assumption
    have hb_le : totalBagSize out.D ≤ C_lean (rowsOrCliqueM h X.length) * (G.size + 1) +
        C'_lean * (G.size + X.length * X.length + 1) := by with_reducible assumption
    have hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d
        (hp2 + G.n + out.D.k + out.D.k + 3)
        (hp2 + rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (h, X.length, d) G.size) out.D.k st := by
      with_reducible assumption
    let endHp := st.curHp
    have hcore_un : rocPostCoreAssn eBound (hp_1 + 2) hp1 hp2 xPtr 1 d out st =
        (hp_1 + 2 ↦ hp1) * ((hp_1 + 3) ↦ hp2) *
        Assn.list hp1 [out.D.k, out.r.1, totalBagSize out.D, out.boPtr, out.bvPtr] *
        Assn.list (hp1 + 12) [G.n, G.m, xPtr, X.length] *
        Assn.list (hp2 + G.n + out.D.k + out.D.k) [st.flag, st.lastTblPtr, st.lastTblLen] *
        rocTopOp (rocCfgAssn eBound (hp_1 + 2 + 2) 1 h X.length d *
          Assn.block (hp_1 + 2 + 12) (hp1 - (hp_1 + 2 + 12)) *
          Assn.list (hp1 + 5) (rocPrepHdr1 out) *
          Assn.adj out.boPtr out.bvPtr out.D.k (bagFun out.D) *
          Assn.adj out.oeOff out.oeVal out.D.k (ownedEdgeIdsFun G out.dist out.high) *
          Assn.adj out.sepOff out.sepVal out.D.k (sepFun X out.r.1 out.high (bagFun out.D)) *
          Assn.adj out.chOff out.chVal out.D.k (childrenFun out.par out.r.1 out.D.k) *
          Assn.list out.postPtr (postorderList out.D.k out.dist) *
          rocPrepTreeBlocks hp1 hp2 out *
          Assn.list hp2 (List.replicate G.n 0) *
          Assn.list (hp2 + G.n) st.allHPtrs *
          Assn.list (hp2 + G.n + out.D.k) st.descPtrs *
          rocPostLoopWork out (hp2 + G.n + out.D.k + out.D.k + 3) out.D.k st) := by
      unfold rocPostCoreAssn rocPrepTreeAssn rocPrepHdr0 rocPrepHdr2 rocPostStateArrays
      rw [rocTopOp_eq, show hp_1 + 2 + 1 = hp_1 + 3 by wr_omega]; ac_rfl
    have hhp1_le_hp2 : hp1 ≤ hp2 := by
      rcases out.hlayout with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; wr_omega
    sep_apply hcore_un
    sep_step -- hp1 := mem[hp + 2]
    sep_step -- hp2 := mem[hp + 3]
    sep_step -- k := mem[hp1]
    sep_step -- n := mem[hp1 + 12]
    simp only [List.getElem_cons_zero] at hk hn
    subst hk hn
    sep_step -- stPtr := hp2 + n + k + k
    sep_step -- flag := mem[stPtr]
    simp only [List.getElem_cons_zero] at hflag
    subst hflag
    sep_apply hcore_un.symm
    sep_step with hfl0 -- if flag == 0
    · -- Folio branch (`flag = 0`): call `rocTraceRootTable`
      have hfree_tr : Assn.free endHp (traceBud + 598 + r) ≤
          Assn.free endHp (traceBud + r) * Assn.gc := by
        rw [show traceBud + 598 + r = (traceBud + r) + 598 by wr_omega, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
      sep_apply hfree_tr
      let trInp : RocTraceTableInput C_lean C'_lean eBound C_tg T_bag :=
        ⟨G, X, h, d, g, xPtr, hp_1 + 2, hp1, hp2, hp_1, r, hG, hXnd, out, st, hinv, hfl0⟩
      have hTrPre : RocTraceTablePre w C_lift trInp :=
        ⟨rfl, hhp1_lo, hhp1_bo, hoe_hp2, hbase_end, hend_loop, hk_le, hb_le, hgW,
         by dsimp only [trInp, endHp] at *; wr_omega⟩
      sep_step from trInp -- retV := traceP(...)
      · refine SE.ret (v := retV) (EvalsTo.reg _) rfl rfl ?_
        dsimp only [argRegs, Outcome.value, rocPassModelSpec, Expr.size]
        refine rt_le_iSup5_gc g xPtr hp_1 outPtr (0 :: encodeFolioTable entries) _ ?_
        have hans : IsRowsOrCliquePassAnswer G X d h (0 :: encodeFolioTable entries) :=
          Or.inl ⟨entries, hXnd, rfl, ‹_›⟩
        have hret_le : retV ≤ hp_1 + bud := by
          have : retV ≤ endHp + traceBud := ‹_›; wr_omega
        have hpure : [h, d, g, xPtr, X.length, hp_1] = [h, d, g, xPtr, X.length, hp_1] ∧
            hp_1 + 2 ≤ outPtr ∧ outPtr + (0 :: encodeFolioTable entries).length ≤ retV ∧
            retV ≤ hp_1 + bud ∧ IsRowsOrCliquePassAnswer G X d h (0 :: encodeFolioTable entries) :=
          ⟨rfl, ‹_›, ‹_›, hret_le, hans⟩
        rw [rt_pure_eq_one hpure, one_mul]
        simp only [List.prod_cons, List.prod_nil, mul_one, List.length_cons]
        dsimp only [trInp]
        rw [mul_comm ($ _)]
        exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl)) (Assn.credits_le_gc (by wr_omega))
    · -- Early clique branch (`flag = 1`): emit `[1]`
      have hfl1 : st.flag = 1 := by
        rcases hinv.2.1 with h0 | h1
        · exact absurd h0 hfl0
        · exact h1
      have hKh : (completeGraph h).HasMinor G := hinv.2.2.2.2.2.2.2 hfl1
      have hcore_blk : rocPostCoreAssn eBound (hp_1 + 2) hp1 hp2 xPtr 1 d out st ≤
          Assn.block (hp_1 + 2) (endHp - (hp_1 + 2)) :=
        rocPostCoreAssn_to_block hG out hhp1_lo hhp1_bo hoe_hp2 hinv
      have hfree_1 : Assn.free endHp (traceBud + 598 + r) =
          (endHp ↦ 0) * Assn.free (endHp + 1) (traceBud + 597 + r) := by
        have hf1 : Assn.free endHp 1 = (endHp ↦ 0) := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
        rw [show traceBud + 598 + r = 1 + (traceBud + 597 + r) by wr_omega,
          Assn.free_add' endHp 1 _, hf1]
      have hfree_drop : Assn.free (endHp + 1) (traceBud + 597 + r) ≤
          Assn.free (endHp + 1) r * Assn.gc := by
        rw [Nat.add_comm (traceBud + 597) r, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
      sep_apply hcore_blk
      sep_apply hfree_1
      sep_step -- mem[endHp] := 1
      sep_step -- mem[hp] := endHp
      sep_step -- mem[hp + 1] := 1
      sep_step -- retV := endHp + 1
      have hret_eq : retV = endHp + 1 := by wr_omega
      subst hret_eq
      sep_apply hfree_drop
      have hlist1 : (endHp ↦ 1) = Assn.list endHp [1] := by
        simp only [Assn.list_cons, Assn.list_nil, mul_one]
      sep_apply hlist1
      refine SE.ret (v := endHp + 1) (EvalsTo.reg _) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocPassModelSpec, Expr.size]
      refine rt_le_iSup5_gc g xPtr hp_1 endHp [1] _ ?_
      have hans : IsRowsOrCliquePassAnswer G X d h [1] := Or.inr ⟨rfl, hKh⟩
      have hpure : [h, d, g, xPtr, X.length, hp_1] = [h, d, g, xPtr, X.length, hp_1] ∧
          hp_1 + 2 ≤ endHp ∧ endHp + ([1] : List ℕ).length ≤ endHp + 1 ∧
          endHp + 1 ≤ hp_1 + bud ∧ IsRowsOrCliquePassAnswer G X d h [1] :=
        ⟨rfl, by wr_omega, by simp, by wr_omega, hans⟩
      rw [rt_pure_eq_one hpure, one_mul,
        show endHp + 1 - (endHp + ([1] : List ℕ).length) = 0 by simp, Assn.block_zero]
      simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [mul_comm ($ _)]
      exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl)) (Assn.credits_le_gc (by wr_omega))

/-- Deterministic `Module String` bundling all top-level root-tracing and model-mode pass
procedures of the rows-or-clique step of Lemma 14.1. -/
def rocRootTraceTopMod : Module String := ⟨[
  ("rocInitWriteTrCtx", fun _ => rocInitWriteTrCtx),
  ("rocInitWriteRtCtx", fun _ => rocInitWriteRtCtx),
  ("rocInitTraceCtxTail", fun idx => rocInitTraceCtxTail
    (idx "rocCountKeptRootRows") (idx "rocInitWriteTrCtx") (idx "rocInitWriteRtCtx")),
  ("rocInitTraceCtx", fun idx => rocInitTraceCtx
    (idx "incBuild") (idx "rocInitTraceCtxTail")),
  ("rocTraceRootTable", fun idx => rocTraceRootTable
    (idx "rocInitTraceCtx") (idx "rocTraceOneRootEntry")),
  ("rocPassModel", fun idx => rocPassModel
    (idx "rocPostorderCore") (idx "rocTraceRootTable"))
]⟩

theorem rocRootTraceTopMod_noRand : rocRootTraceTopMod.NoRand := by
  unfold rocRootTraceTopMod; wram_no_rand

end MinorDecomp
