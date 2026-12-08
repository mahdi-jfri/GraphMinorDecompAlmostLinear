module

public import MinorDecomp.Mso.ProgramBounds
import MinorDecomp.Wram.FastArithHook

/-!
# Automaton execution stage of `BagQuery` (`bagQueryExecAuto`)

Runs `initTblP`, `dpP`, `findP`, and (on hit) `recP` + `decP` on the binary tree produced by
`buildTree`, returning `1` with the decoded witness at `outAddr` or `0` if unsatisfiable.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Mso

/-- Parameter-free automaton evaluation, witness recovery, and witness decoding stage of `BagQuery`,
assuming `deltaTbl` and `accTbl` are already populated in memory at `hpTbl` and `accAddr`. -/
wram_def bagQueryExecAuto
    (dpP findP recP decP : ℕ)
    (total, Q, initQ, nV, nE, n, m, nT, vnAddr, enAddr, tlAddr, lAddr, rAddr, ordAddr,
      hpTbl, accAddr, hpDp, hpTgt, hpVal, outAddr) {
  u := dpP(total, Q, initQ, nT, tlAddr, lAddr, rAddr, ordAddr, hpTbl, hpDp)
  qAcc := findP(Q, hpDp, accAddr)
  if qAcc < Q {
    u := recP(total, Q, nT, qAcc, tlAddr, lAddr, rAddr, ordAddr, hpTbl, hpDp, hpTgt, hpVal)
    u := decP(nV, nE, n, m, vnAddr, enAddr, hpVal, outAddr)
    return 1
  } else {
    return 0
  }
}

/-- Ghost input for `bagQueryExecAutoSpec`. -/
structure BagQueryAutoInput {lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE) (k : ℕ) where
  L : LabelledGraph
  D : TreeDecomp
  nT : ℕ
  vertNode : List ℕ
  edgeNode : List ℕ
  tLabel : List ℕ
  tLeft : List ℕ
  tRight : List ℕ
  tOrder : List ℕ
  B : BagEncoding L D lv le k
  AT : IsArrayTreeOf (treeAlphabetSize k lv le) nT tLabel tLeft tRight B.tree

/-- Step cost of `bagQueryExecAuto`. -/
def bagQueryExecAutoCost {lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE) (k nT n m : ℕ) : ℕ :=
  let Q := (queryDTA k φ).numStates
  let V := 2 ^ (nV + nE)
  ((90 * (V * Q * Q) + 140) * nT + 60) +
  (70 * Q + 40) +
  ((130 * (V * Q * Q) + 150) * nT + 60) +
  decodeSetsCost nV nE n m + 50

/-- Specification of `bagQueryExecAuto` (parameter-free automaton execution on pre-populated tables). -/
def bagQueryExecAutoSpec {lv le nV nE : ℕ} (w : ℕ) (φ : Formula lv le 0 0 nV nE) (k : ℕ) :
    Spec (BagQueryAutoInput φ k) where
  pre := fun x args =>
    let A := queryDTA k φ
    let σ := treeAlphabetSize k lv le
    let Q := A.numStates
    let total := 2 ^ (nV + nE) * Q * Q
    let deltaLen := σ * total
    ⨆ (vnAddr : ℕ) (enAddr : ℕ) (tlAddr : ℕ) (lAddr : ℕ) (rAddr : ℕ) (ordAddr : ℕ)
      (hpTbl : ℕ) (hpDp : ℕ) (hpTgt : ℕ) (hpVal : ℕ) (outAddr : ℕ),
    ⌜args = [total, Q, A.init.1, nV, nE,
             x.L.graph.n, x.L.graph.m, x.nT, vnAddr, enAddr, tlAddr, lAddr, rAddr, ordAddr,
             hpTbl, hpTbl + deltaLen, hpDp, hpTgt, hpVal, outAddr] ∧
      0 < x.nT ∧ x.vertNode.length = x.L.graph.n ∧ x.edgeNode.length = x.L.graph.m ∧
      IsTopOrder x.nT x.tLeft x.tRight x.tOrder ∧
      (∀ v : Fin x.L.graph.n, ∃ hv : x.vertNode.getD v.1 0 < x.nT,
        x.AT.pos ⟨x.vertNode.getD v.1 0, hv⟩ = x.B.vertPos v) ∧
      (∀ e : Fin x.L.graph.m, ∃ he : x.edgeNode.getD e.1 0 < x.nT,
        x.AT.pos ⟨x.edgeNode.getD e.1 0, he⟩ = x.B.edgePos e) ∧
      hpTbl + (deltaLen + Q) ≤ 2 ^ w ∧
      hpDp + (x.nT + 1) * Q ≤ 2 ^ w ∧
      hpTgt + x.nT ≤ 2 ^ w ∧
      hpVal + x.nT ≤ 2 ^ w ∧
      vnAddr + x.L.graph.n ≤ 2 ^ w ∧
      enAddr + x.L.graph.m ≤ 2 ^ w ∧
      outAddr + witnessBound nV nE x.L.graph.n x.L.graph.m ≤ 2 ^ w ∧
      σ < 2 ^ w ∧ deltaLen < 2 ^ w ∧ Q < 2 ^ w ∧
      (x.nT + 1) * Q < 2 ^ w ∧ x.nT < 2 ^ w ∧
      x.L.graph.n < 2 ^ w ∧ x.L.graph.m < 2 ^ w ∧
      nV + nE < 2 ^ w ∧ witnessBound nV nE x.L.graph.n x.L.graph.m < 2 ^ w ∧
      55 ≤ 2 ^ w⌝ *
      Assn.list vnAddr x.vertNode *
      Assn.list enAddr x.edgeNode *
      Assn.list tlAddr x.tLabel *
      Assn.list lAddr x.tLeft *
      Assn.list rAddr x.tRight *
      Assn.list ordAddr x.tOrder *
      Assn.list hpTbl (deltaTableList A) *
      Assn.list (hpTbl + deltaLen) (acceptTableList A) *
      Assn.free hpDp ((x.nT + 1) * Q) *
      Assn.free hpTgt x.nT *
      Assn.free hpVal x.nT *
      Assn.free outAddr (witnessBound nV nE x.L.graph.n x.L.graph.m)
  post := fun x args ret =>
    let A := queryDTA k φ
    let σ := treeAlphabetSize k lv le
    let Q := A.numStates
    let total := 2 ^ (nV + nE) * Q * Q
    let deltaLen := σ * total
    ⨆ (vnAddr : ℕ) (enAddr : ℕ) (tlAddr : ℕ) (lAddr : ℕ) (rAddr : ℕ) (ordAddr : ℕ)
      (hpTbl : ℕ) (hpDp : ℕ) (hpTgt : ℕ) (hpVal : ℕ) (outAddr : ℕ),
    ⌜args = [total, Q, A.init.1, nV, nE,
             x.L.graph.n, x.L.graph.m, x.nT, vnAddr, enAddr, tlAddr, lAddr, rAddr, ordAddr,
             hpTbl, hpTbl + deltaLen, hpDp, hpTgt, hpVal, outAddr]⌝ *
      Assn.list vnAddr x.vertNode *
      Assn.list enAddr x.edgeNode *
      Assn.list tlAddr x.tLabel *
      Assn.list lAddr x.tLeft *
      Assn.list rAddr x.tRight *
      Assn.list ordAddr x.tOrder *
      Assn.block hpTbl (deltaLen + Q) *
      Assn.block hpDp ((x.nT + 1) * Q) *
      Assn.block hpTgt x.nT *
      Assn.block hpVal x.nT *
      bagQueryOutAssn φ outAddr x.L ret *
      Assn.gc

set_option maxHeartbeats 400000 in
theorem bagQueryExecAuto_meets {w lv le nV nE k : ℕ} (φ : Formula lv le 0 0 nV nE)
    {p : Program} {f dpP findP recP decP : ℕ}
    (hp_proc : p.procs[f]? = some (bagQueryExecAuto dpP findP recP decP))
    (hdp : Meets w p dpP ((dpBottomUpSpec w (queryDTA k φ)).withCost fun x _ =>
      (90 * (2 ^ (nV + nE) * (queryDTA k φ).numStates * (queryDTA k φ).numStates) + 140) * x.nT + 60))
    (hfind : Meets w p findP ((findAcceptSpec w (queryDTA k φ).numStates).withCost fun _ _ =>
      70 * (queryDTA k φ).numStates + 40))
    (hrec : Meets w p recP ((recoverTopDownSpec w (queryDTA k φ)).withCost fun x _ =>
      (130 * (2 ^ (nV + nE) * (queryDTA k φ).numStates * (queryDTA k φ).numStates) + 150) * x.nT + 60))
    (hdec : Meets w p decP ((decodeSetsSpec w nV nE).withCost fun x _ =>
      decodeSetsCost nV nE x.n x.m)) :
    Meets w p f ((bagQueryExecAutoSpec w φ k).withCost fun x _ =>
      bagQueryExecAutoCost φ k x.nT x.L.graph.n x.L.graph.m) := by
  sep_enter x with hnT_pos hvn_len hen_len htop hvert_pos hedge_pos
    htbl_fit hdp_fit htgt_fit hval_fit hvn_fit hen_fit hout_fit
    hσ_w hdt_w hQ_w hnTQ_w hnT_w hn_w hm_w hnvne_w hwb_w hw55
  wr_set σ := treeAlphabetSize k lv le
  wr_set A := queryDTA k φ
  wr_set deltaLen := σ * (2 ^ (nV + nE) * A.numStates * A.numStates)
  have hQ_pos : 0 < A.numStates := Fin.pos A.init
  have hdt_len : (deltaTableList A).length = deltaLen := length_deltaTableList A
  have hacc_len : (acceptTableList A).length = A.numStates := length_acceptTableList A
  sep_step from (⟨x.nT, x.tLabel, x.tLeft, x.tRight, x.tOrder, x.B.tree, x.AT⟩ : DpBottomUpInput A) -- dpP
  have hdp_valid : DpTableValid A x.AT dpS := by assumption
  have hdpS_len : dpS.length = (x.nT + 1) * A.numStates := hdp_valid.1
  have hQ_le_dpS : A.numStates ≤ dpS.length := by
    rw [hdpS_len]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
  sep_step from (dpS, acceptTableList A) -- findP
  have hqAcc_le : qAcc ≤ A.numStates := by assumption
  have hqAcc_hit : qAcc < A.numStates → 0 < dpS.getD qAcc 0 ∧ 0 < (acceptTableList A).getD qAcc 0 := by assumption
  have hqAcc_miss : qAcc = A.numStates → ∀ q < A.numStates,
      ¬ (0 < dpS.getD q 0 ∧ 0 < (acceptTableList A).getD q 0) := by assumption
  have hrepack_tbl : Assn.list hpTbl (deltaTableList A) * Assn.list (hpTbl + deltaLen) (acceptTableList A) ≤
      Assn.block hpTbl (deltaLen + A.numStates) * Assn.gc := by
    have h1 := Assn.mul_le_mul_of_le (Assn.list_le_block (a := hpTbl) hdt_len)
      (Assn.list_le_block (a := hpTbl + deltaLen) hacc_len)
    rw [← Assn.block_add] at h1
    exact h1.trans (Assn.le_mul_gc _)
  sep_step -- if qAcc < Q
  · -- Hit branch (`qAcc < Q`)
    have hqAcc_lt : qAcc < A.numStates := by wr_omega
    obtain ⟨hdp_reach, hacc_pos⟩ := hqAcc_hit hqAcc_lt
    sep_step from (⟨x.nT, qAcc, x.tLabel, x.tLeft, x.tRight, x.tOrder, dpS, x.B.tree, x.AT⟩ : RecoverTopDownInput A) -- recP
    have hct_len : target.length = x.nT := by assumption
    have hcv_len : val.length = x.nT := by assumption
    have hval_run : ∃ hq : qAcc < A.numStates,
        A.run (x.B.tree.tag fun i p =>
          if hp : x.B.tree.ValidPos p then (val.getD (x.AT.pos_surj p hp).choose.1 0).testBit i.1
          else false) = ⟨qAcc, hq⟩ := by assumption
    obtain ⟨_, hrun_eq⟩ := hval_run
    let W : Fin (nV + nE) → Pos → Bool := fun i pos =>
      if hp : x.B.tree.ValidPos pos then
        (val.getD (x.AT.pos_surj pos hp).choose.1 0).testBit i.1
      else false
    have hacc_true : A.accept ⟨qAcc, hqAcc_lt⟩ = true := by
      have hget := getElem_acceptTableList A ⟨qAcc, hqAcc_lt⟩
      rw [List.getD_eq_getElem _ _ (by rw [length_acceptTableList]; exact hqAcc_lt)] at hacc_pos
      rw [hget] at hacc_pos
      cases ha : A.accept ⟨qAcc, hqAcc_lt⟩
      · simp [ha] at hacc_pos
      · rfl
    have hA_accepts : A.accepts (x.B.tree.tag W) = true := by
      unfold DTA.accepts; rw [hrun_eq]; exact hacc_true
    have hsat_tree : (translateQuery k φ).Sat x.B.tree W :=
      (TreeFormula.toDTA_accepts_iff (translateQuery k φ) x.B.tree W).mp hA_accepts
    have hsat_graph : φ.Satisfies x.L (x.B.toValidTreeEncoding.decodeAssign W) :=
      satisfies_decodeAssign_of_translateQuery x.B.toValidTreeEncoding hsat_tree
    have hvn_lt_val : ∀ i < x.L.graph.n, x.vertNode.getD i 0 < val.length := fun i hi => by
      rw [hcv_len]; exact (hvert_pos ⟨i, hi⟩).1
    have hen_lt_val : ∀ j < x.L.graph.m, x.edgeNode.getD j 0 < val.length := fun j hj => by
      rw [hcv_len]; exact (hedge_pos ⟨j, hj⟩).1
    sep_step from (⟨x.L.graph.n, x.L.graph.m, x.vertNode, x.edgeNode, val⟩ : DecodeSetsInput) -- decP
    have hwit : IsWitnessLists (x.B.toValidTreeEncoding.decodeAssign W)
        (decodedVLists nV x.L.graph.n x.vertNode val)
        (decodedELists nV nE x.L.graph.m x.edgeNode val) :=
      decodedLists_isWitnessLists x.B x.AT hvert_pos hedge_pos
    sep_apply bagQueryOutAssn_hit φ outAddr x.L (x.B.toValidTreeEncoding.decodeAssign W)
      (decodedVLists nV x.L.graph.n x.vertNode val)
      (decodedELists nV nE x.L.graph.m x.edgeNode val) hsat_graph hwit
    sep_apply hrepack_tbl
    sep_apply (show Assn.list hpDp dpS ≤ Assn.block hpDp ((x.nT + 1) * A.numStates) * Assn.gc from
      (Assn.list_le_block hdpS_len).trans (Assn.le_mul_gc _))
    sep_apply (show Assn.list hpTgt target ≤ Assn.block hpTgt x.nT * Assn.gc from
      (Assn.list_le_block hct_len).trans (Assn.le_mul_gc _))
    sep_apply (show Assn.list hpVal val ≤ Assn.block hpVal x.nT * Assn.gc from
      (Assn.list_le_block hcv_len).trans (Assn.le_mul_gc _))
    have hcost_hit :
        (((90 * (2 ^ (nV + nE) * A.numStates * A.numStates) + 140) * x.nT + 60 : ℕ) : ℤ) +
        ((70 * A.numStates + 40 : ℕ) : ℤ) +
        (((130 * (2 ^ (nV + nE) * A.numStates * A.numStates) + 150) * x.nT + 60 : ℕ) : ℤ) +
        ((decodeSetsCost nV nE x.L.graph.n x.L.graph.m : ℕ) : ℤ) + 50 =
        ((bagQueryExecAutoCost φ k x.nT x.L.graph.n x.L.graph.m : ℕ) : ℤ) := by
      unfold bagQueryExecAutoCost; dsimp only [A]; push_cast; ring
    sep_run
  · -- Miss branch (`qAcc = Q`)
    have hqAcc_eq : qAcc = A.numStates := by wr_omega
    have hmiss : ¬ ∃ A_wit : Assignment nV nE, φ.Satisfies x.L A_wit := by
      intro hex
      obtain ⟨W, hacc⟩ := (queryDTA_exists_iff x.B.toValidTreeEncoding φ).mpr hex
      wr_set q := A.run (x.B.tree.tag W)
      have hacc_q : 0 < (acceptTableList A).getD q.1 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [length_acceptTableList]; exact q.2),
          getElem_acceptTableList A q]
        have hacc' : A.accept q = true := hacc
        simp [hacc']
      have hreach_q : DTA.dpReach A x.B.tree q = true :=
        (DTA.dpReach_iff A x.B.tree q).mpr ⟨W, rfl⟩
      have hsub_nil : x.B.tree.subtreeAt (x.AT.pos ⟨0, hnT_pos⟩) = x.B.tree := by
        rw [x.AT.pos_root]; cases x.B.tree <;> rfl
      have hdp_q : 0 < dpS.getD q.1 0 := by
        have h1 := (hdp_valid.2.2 ⟨0, hnT_pos⟩ q).mpr (by rw [hsub_nil]; exact hreach_q)
        simpa using h1
      exact hqAcc_miss hqAcc_eq q.1 q.2 ⟨hdp_q, hacc_q⟩
    sep_apply bagQueryOutAssn_miss φ outAddr x.L hmiss
    sep_apply hrepack_tbl
    sep_apply (show Assn.list hpDp dpS ≤ Assn.block hpDp ((x.nT + 1) * A.numStates) * Assn.gc from
      (Assn.list_le_block hdpS_len).trans (Assn.le_mul_gc _))
    sep_apply (show Assn.free hpTgt x.nT ≤ Assn.block hpTgt x.nT * Assn.gc from
      (Assn.free_le_block _ _).trans (Assn.le_mul_gc _))
    sep_apply (show Assn.free hpVal x.nT ≤ Assn.block hpVal x.nT * Assn.gc from
      (Assn.free_le_block _ _).trans (Assn.le_mul_gc _))
    have hcost_miss :
        (((90 * (2 ^ (nV + nE) * A.numStates * A.numStates) + 140) * x.nT + 60 : ℕ) : ℤ) +
        ((70 * A.numStates + 40 : ℕ) : ℤ) + 50 ≤
        ((bagQueryExecAutoCost φ k x.nT x.L.graph.n x.L.graph.m : ℕ) : ℤ) := by
      unfold bagQueryExecAutoCost; dsimp only [A]
      have hnat : ((90 * (2 ^ (nV + nE) * A.numStates * A.numStates) + 140) * x.nT + 60) +
          (70 * A.numStates + 40) + 50 ≤
          ((90 * (2 ^ (nV + nE) * A.numStates * A.numStates) + 140) * x.nT + 60) +
          (70 * A.numStates + 40) +
          ((130 * (2 ^ (nV + nE) * A.numStates * A.numStates) + 150) * x.nT + 60) +
          decodeSetsCost nV nE x.L.graph.n x.L.graph.m + 50 := by wr_omega
      exact_mod_cast hnat
    sep_run

end MinorDecomp.Mso

end
