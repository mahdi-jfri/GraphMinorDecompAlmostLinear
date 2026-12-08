module

public import MinorDecomp.Mso.RuntimeCompile
public import MinorDecomp.Mso.Program
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Compiled-automaton execution helper (`bagQueryExecCompiled`)

This file factors out the pointer-offset computation and call to `bagQueryExecAuto` from
`bagQueryRuntime`, consuming `buildTreeOutAssn` directly and returning the repacked
`Assn.block endArena (buildTreeMem k n m D.k)` together with the automaton and witness outputs.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-- Compute the internal array addresses inside `buildTreeOutAssn` and scratch `[endArena + btMem, ...)`,
call `bagQueryExecAuto`, and return the hit flag `0` or `1`. -/
wram_def bagQueryExecCompiled (execP : ℕ)
    (k, nV, nE, n, m, kBags, nT, total, Q, initQ, deltaLen, tblPtr, endArena, outAddr) {
  maxNodes := 2 * kBags + n + m
  btMem := 43 * kBags + 18 * n + 15 * m + 2 * k + 10
  hpDp := endArena + btMem
  hpTgt := hpDp + (nT + 1) * Q
  hpVal := hpTgt + nT
  enAddr := endArena + n
  tlAddr := endArena + n + m
  lAddr := tlAddr + maxNodes
  rAddr := tlAddr + 2 * maxNodes
  ordAddr := tlAddr + 3 * maxNodes + 9 * nT + 1
  accAddr := tblPtr + deltaLen
  hit := execP(total, Q, initQ, nV, nE, n, m, nT, endArena, enAddr, tlAddr, lAddr, rAddr, ordAddr,
               tblPtr, accAddr, hpDp, hpTgt, hpVal, outAddr)
  return hit
}

/-- Specification of `bagQueryExecCompiled`: takes `buildTreeOutAssn` and compiled DTA tables at
`tblPtr`, executes DP + recovery + decoding, and repacks the `buildTree` output into a single
`Assn.block endArena (buildTreeMem k n m D.k)`. -/
def bagQueryExecCompiledSpec {lv le nV nE : ℕ} (w : ℕ) (φ : Formula lv le 0 0 nV nE) (k : ℕ) :
    Spec (BagQueryAutoInput φ k) where
  pre := fun x args =>
    let A := queryDTA k φ
    let σ := treeAlphabetSize k lv le
    let Q := A.numStates
    let total := 2 ^ (nV + nE) * Q * Q
    let deltaLen := σ * total
    let btMem := buildTreeMem k x.L.graph.n x.L.graph.m x.D.k
    ⨆ (tblPtr : ℕ) (endArena : ℕ) (outAddr : ℕ),
      ⌜args = [k, nV, nE, x.L.graph.n, x.L.graph.m, x.D.k, x.nT, total, Q, A.init.1, deltaLen,
               tblPtr, endArena, outAddr] ∧
        0 < x.nT ∧ x.nT < 2 * x.D.k + x.L.graph.n + x.L.graph.m ∧
        x.vertNode.length = x.L.graph.n ∧ x.edgeNode.length = x.L.graph.m ∧
        IsTopOrder x.nT x.tLeft x.tRight x.tOrder ∧
        (∀ v : Fin x.L.graph.n, ∃ hv : x.vertNode.getD v.1 0 < x.nT,
          x.AT.pos ⟨x.vertNode.getD v.1 0, hv⟩ = x.B.vertPos v) ∧
        (∀ e : Fin x.L.graph.m, ∃ he : x.edgeNode.getD e.1 0 < x.nT,
          x.AT.pos ⟨x.edgeNode.getD e.1 0, he⟩ = x.B.edgePos e) ∧
        tblPtr + (deltaLen + Q) < 2 ^ w ∧
        endArena + btMem + (x.nT + 1) * Q + x.nT + x.nT < 2 ^ w ∧
        outAddr + witnessBound nV nE x.L.graph.n x.L.graph.m < 2 ^ w ∧
        σ < 2 ^ w ∧ nV + nE < 2 ^ w ∧
        witnessBound nV nE x.L.graph.n x.L.graph.m < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      buildTreeOutAssn k x.L x.D endArena x.nT x.vertNode x.edgeNode x.tLabel x.tLeft x.tRight x.tOrder *
      Assn.list tblPtr (deltaTableList A) *
      Assn.list (tblPtr + deltaLen) (acceptTableList A) *
      Assn.free (endArena + btMem) ((x.nT + 1) * Q) *
      Assn.free (endArena + btMem + (x.nT + 1) * Q) x.nT *
      Assn.free (endArena + btMem + (x.nT + 1) * Q + x.nT) x.nT *
      Assn.free outAddr (witnessBound nV nE x.L.graph.n x.L.graph.m) *
      $ ((bagQueryExecAutoCost φ k x.nT x.L.graph.n x.L.graph.m + 120 : ℕ) : ℤ)
  post := fun x args ret =>
    let A := queryDTA k φ
    let σ := treeAlphabetSize k lv le
    let Q := A.numStates
    let total := 2 ^ (nV + nE) * Q * Q
    let deltaLen := σ * total
    let btMem := buildTreeMem k x.L.graph.n x.L.graph.m x.D.k
    ⨆ (tblPtr : ℕ) (endArena : ℕ) (outAddr : ℕ),
      ⌜args = [k, nV, nE, x.L.graph.n, x.L.graph.m, x.D.k, x.nT, total, Q, A.init.1, deltaLen,
               tblPtr, endArena, outAddr]⌝ *
      Assn.block endArena btMem *
      Assn.block tblPtr (deltaLen + Q) *
      Assn.block (endArena + btMem) ((x.nT + 1) * Q) *
      Assn.block (endArena + btMem + (x.nT + 1) * Q) x.nT *
      Assn.block (endArena + btMem + (x.nT + 1) * Q + x.nT) x.nT *
      bagQueryOutAssn φ outAddr x.L ret *
      Assn.gc

set_option maxHeartbeats 600000 in
theorem bagQueryExecCompiled_meets {w lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE) (k : ℕ)
    {p : Program} {f execP : ℕ}
    (hp_proc : p.procs[f]? = some (bagQueryExecCompiled execP))
    (hexec : Meets w p execP ((bagQueryExecAutoSpec w φ k).withCost fun x _ =>
      bagQueryExecAutoCost φ k x.nT x.L.graph.n x.L.graph.m)) :
    Meets w p f (bagQueryExecCompiledSpec w φ k) := by
  sep_enter x with hnT_pos hnT_lt hvn_len hen_len htop hv_pos he_pos htbl_w hend_w hout_w hσ_w hnvne_w hwb_w hw100
  dsimp only [bagQueryExecCompiledSpec] at *
  have htl_len : x.tLabel.length = x.nT := x.AT.len_label
  have hl_len : x.tLeft.length = x.nT := x.AT.len_left
  have hr_len : x.tRight.length = x.nT := x.AT.len_right
  have ho_len : x.tOrder.length = x.nT := htop.1
  have hbt_sum : 43 * x.D.k + 18 * x.L.graph.n + 15 * x.L.graph.m + 2 * k + 10 =
      buildTreeMem k x.L.graph.n x.L.graph.m x.D.k := rfl
  have hbt_rep := buildTreeOutAssn_repack_le_block k x.L x.D endArena x.nT hnT_lt
    hvn_len hen_len htl_len hl_len hr_len ho_len
  wr_set bt0 := buildTreeMem k x.L.graph.n x.L.graph.m x.D.k
  wr_set Q0 := (queryDTA k φ).numStates
  wr_set init0 := (queryDTA k φ).init.1
  wr_set tot0 := 2 ^ (nV + nE) * Q0 * Q0
  wr_set dl0 := treeAlphabetSize k lv le * tot0
  have hQ0 : Q0 = (queryDTA k φ).numStates := rfl
  have hinit0 : init0 = (queryDTA k φ).init.1 := rfl
  have htot0 : tot0 = 2 ^ (nV + nE) * (queryDTA k φ).numStates * (queryDTA k φ).numStates := rfl
  have hdl0 : dl0 = treeAlphabetSize k lv le *
      (2 ^ (nV + nE) * (queryDTA k φ).numStates * (queryDTA k φ).numStates) := rfl
  clear_value bt0 Q0 init0 tot0 dl0
  have hdl_w : dl0 < 2 ^ w := by wr_omega
  have hQ_w : Q0 < 2 ^ w := by wr_omega
  have hnTQ_w : (x.nT + 1) * Q0 < 2 ^ w := by wr_omega
  have hnT_w : x.nT < 2 ^ w := by wr_omega
  have hmax_w : 2 * x.D.k + x.L.graph.n + x.L.graph.m < 2 ^ w := by wr_omega
  have h2max_w : 2 * (2 * x.D.k + x.L.graph.n + x.L.graph.m) < 2 ^ w := by wr_omega
  have h3max_w : 3 * (2 * x.D.k + x.L.graph.n + x.L.graph.m) < 2 ^ w := by wr_omega
  have h9nT_w : 9 * x.nT < 2 ^ w := by wr_omega
  sep_words
  sep_step -- maxNodes
  sep_step -- btMem
  sep_step -- hpDp
  sep_step -- hpTgt
  sep_step -- hpVal
  sep_step -- enAddr
  sep_step -- tlAddr
  sep_step -- lAddr
  sep_step -- rAddr
  sep_step -- ordAddr
  sep_step -- accAddr
  subst ordAddr rAddr tlAddr enAddr hpVal hpTgt
  subst maxNodes btMem
  rw [hbt_sum]
  clear hmax_w h2max_w h3max_w h9nT_w hbt_sum
  sep_apply buildTreeOutAssn_split k x.L x.D endArena x.nT
    x.vertNode x.edgeNode x.tLabel x.tLeft x.tRight x.tOrder
  simp only [hdl0, htot0, hinit0, hQ0] at *
  sep_step from x -- hit := execP(...)
  clear hexec hdl_w hQ_w hnTQ_w hnT_w htl_len hl_len hr_len ho_len hvn_len hen_len htop hv_pos he_pos
  sep_apply hbt_rep
  sep_step

end MinorDecomp.Mso
