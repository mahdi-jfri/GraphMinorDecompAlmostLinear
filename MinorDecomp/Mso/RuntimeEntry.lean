module

public import MinorDecomp.Mso.RuntimeExec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime `BagQuery` entry procedure (`bagQueryRuntime`, `bagQueryRuntime_meets`)

This file defines and verifies the parameter-free entry procedure `bagQueryRuntime`, which compiles
an encoded MSO₂ query `φ.encode` at run time via `bagQueryCompileDta`, builds the binary tree
encoding of `(L, D)` via `buildTree`, and runs `bagQueryExecCompiled` inside scratch space and time
`1 + bagQueryTheta (k, φ.encode) * bagQueryInputSize L D`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-- Parameter-free runtime entry procedure of `BagQuery`: compiles `φ.encode` into its DTA,
builds the binary tree encoding of `(L, D)`, executes the compiled automaton via
`bagQueryExecCompiled`, writes the hit flag at `hp`, and returns the bump-allocator end pointer. -/
wram_def bagQueryRuntime (pow3P compP buildP execCompP : ℕ)
    (k, phiAddr, phiLen, n, m, eAddr, vlAddr, elAddr, kBags, boAddr, beAddr, teAddr, outAddr, hp) {
  resAddr := compP(k, phiAddr, phiLen, hp)
  lv := mem[phiAddr + 0]
  le := mem[phiAddr + 1]
  nV := mem[phiAddr + 4]
  nE := mem[phiAddr + 5]
  Q := mem[resAddr + 0]
  initQ := mem[resAddr + 1]
  total := mem[resAddr + 2]
  deltaLen := mem[resAddr + 3]
  tblPtr := mem[resAddr + 4]
  endArena := mem[resAddr + 5]
  glueCode := pow3P(k + 1)
  nT := buildP(k, lv, le, glueCode, n, m, eAddr, vlAddr, elAddr, kBags, teAddr, boAddr, beAddr, endArena)
  btMem := 43 * kBags + 18 * n + 15 * m + 2 * k + 10
  endPtr := endArena + btMem + (nT + 1) * Q + nT + nT
  hit := execCompP(k, nV, nE, n, m, kBags, nT, total, Q, initQ, deltaLen, tblPtr, endArena, outAddr)
  mem[hp] := hit
  return endPtr
}

private theorem split_for_buildTree (hp endArena compileMem btMem budget r : ℕ)
    (hlo : hp + 1 ≤ endArena)
    (hhi : endArena ≤ hp + 1 + compileMem)
    (hcm : 1 + compileMem ≤ budget)
    (hbt : (endArena - (hp + 1)) + btMem ≤ budget - 1) :
    Assn.free endArena (hp + 1 + compileMem - endArena) *
    Assn.free (hp + 1 + compileMem) (budget - 1 - compileMem + r) ≤
      Assn.free endArena btMem *
      Assn.free (endArena + btMem) (hp + budget - (endArena + btMem) + r) *
      Assn.gc := by
  have hmerge : Assn.free endArena (hp + 1 + compileMem - endArena) *
      Assn.free (hp + 1 + compileMem) (budget - 1 - compileMem + r) =
      Assn.free endArena (hp + budget - endArena + r) := by
    have ha : endArena + (hp + 1 + compileMem - endArena) = hp + 1 + compileMem := by wr_omega
    have hsum : (hp + 1 + compileMem - endArena) + (budget - 1 - compileMem + r) =
        hp + budget - endArena + r := by wr_omega
    have hfa := (Assn.free_add' endArena (hp + 1 + compileMem - endArena) (budget - 1 - compileMem + r)).symm
    rw [ha, hsum] at hfa
    exact hfa
  rw [hmerge]
  have hsp : hp + budget - endArena + r = btMem + (hp + budget - (endArena + btMem) + r) := by wr_omega
  rw [hsp, Assn.free_add']
  exact Assn.le_mul_gc _

private theorem split_for_execAuto (hp base dpLen nT budget r : ℕ)
    (hfit : base + dpLen + nT + nT ≤ hp + budget) :
    Assn.free base (hp + budget - base + r) ≤
      Assn.free base dpLen *
      Assn.free (base + dpLen) nT *
      Assn.free (base + dpLen + nT) nT *
      Assn.free (base + dpLen + nT + nT) r *
      Assn.gc := by
  wr_set endPtr := base + dpLen + nT + nT
  have hsp : hp + budget - base + r = dpLen + (nT + (nT + (r + (hp + budget - endPtr)))) := by wr_omega
  rw [hsp, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  have hgc : Assn.free (endPtr + r) (hp + budget - endPtr) ≤ Assn.gc :=
    le_trans (Assn.free_le_block _ _) (Assn.noDebt_block _ _)
  simp only [Nat.add_assoc] at hgc ⊢
  calc Assn.free base dpLen *
        (Assn.free (base + dpLen) nT *
          (Assn.free (base + (dpLen + nT)) nT *
            (Assn.free (base + (dpLen + (nT + nT))) r *
              Assn.free (base + (dpLen + (nT + (nT + r)))) (hp + budget - endPtr))))
      ≤ Assn.free base dpLen *
        (Assn.free (base + dpLen) nT *
          (Assn.free (base + (dpLen + nT)) nT *
            (Assn.free (base + (dpLen + (nT + nT))) r * Assn.gc))) := by
        gcongr
        simpa only [endPtr, Nat.add_assoc] using hgc
    _ = _ := by simp only [endPtr, Nat.add_assoc]; ac_rfl

set_option maxHeartbeats 600000 in
theorem bagQueryRuntime_meets {w lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE)
    {p : Program} {f pow3P compP buildP execCompP : ℕ}
    (hp_proc : p.procs[f]? = some (bagQueryRuntime pow3P compP buildP execCompP))
    (hpow3 : Meets w p pow3P (pow3Spec w))
    (hcomp : Meets w p compP (bagQueryCompileDtaSpec w))
    (hbuild : ∀ k : ℕ, Meets w p buildP ((buildTreeSpec w lv le k).withCost fun x _ => buildTreeCost k x.1 x.2))
    (hexecComp : ∀ k : ℕ, Meets w p execCompP (bagQueryExecCompiledSpec w φ k)) :
    Meets w p f (bagQueryRuntimeSpec w bagQueryTheta φ) := by
  sep_enter ⟨k, L, D, r⟩ with hL hD hW hphi_w he_w hvl_w hel_w hbo_w hbe_w hte_w hout_w hhp_w
  dsimp only [bagQueryRuntimeSpec] at *
  have hS_pos : 1 ≤ bagQueryInputSize L D := bagQueryInputSize_pos L D
  have hth_1m : 1000000 ≤ bagQueryTheta (k, φ.encode) := bagQueryTheta_ge_million k φ
  have hth_le_thS : bagQueryTheta (k, φ.encode) ≤ bagQueryTheta (k, φ.encode) * bagQueryInputSize L D :=
    Nat.le_mul_of_pos_right _ hS_pos
  have hDk_pos : 0 < D.k := pos_k_of_isTreeDecomposition hD
  have hfit_all : ∀ nT : ℕ, nT < 2 * D.k + L.graph.n + L.graph.m →
      runtimeCompileMem k φ + buildTreeMem k L.graph.n L.graph.m D.k +
        (nT + 1) * (queryDTA k φ).numStates + nT + nT + (nV + nE + 10) * bagQueryInputSize L D ≤
        bagQueryTheta (k, φ.encode) * bagQueryInputSize L D :=
    fun _ hnT => runtime_space_fit k φ L D hnT
  have htime_all : ∀ nT : ℕ, nT < 2 * D.k + L.graph.n + L.graph.m →
      runtimeCompileCost k φ + (40 * (k + 1) + 40) + buildTreeCost k L D +
        bagQueryExecAutoCost φ k nT L.graph.n L.graph.m + 500 ≤
        bagQueryTheta (k, φ.encode) * bagQueryInputSize L D :=
    fun _ hnT => runtime_time_fit k φ L D hnT
  have hsig_le : treeAlphabetSize k lv le ≤ bagQueryTheta (k, φ.encode) := by
    have h1 := treeAlphabetSize_le_maxQ k φ
    have h2 : runtimeMaxQ k φ ≤ bagQueryTheta (k, φ.encode) := by
      unfold runtimeMaxQ bagQueryTheta
      dsimp only
      exact tower2_mono_left (by have := runtimeQueryH_add_le_bagQueryHeight φ; wr_omega)
    exact le_trans h1 h2
  have hwb_le : witnessBound nV nE L.graph.n L.graph.m < (nV + nE + 10) * bagQueryInputSize L D :=
    witnessBound_lt_space φ k L D
  have hnvne_le : nV + nE + 10 ≤ (nV + nE + 10) * bagQueryInputSize L D :=
    Nat.le_mul_of_pos_right _ hS_pos
  wr_set thS := bagQueryTheta (k, φ.encode) * bagQueryInputSize L D
  wr_set budget := 1 + thS
  have hbud_def : budget = 1 + thS := rfl
  clear_value thS budget
  have hbud_1m : 1000000 < budget := by wr_omega
  have hw100 : 100 < 2 ^ w := by wr_omega
  have hfit0 := hfit_all 0 (by wr_omega)
  have hcm_le : 1 + runtimeCompileMem k φ ≤ budget := by wr_omega
  have hlen_enc : φ.encode.length = 6 + φ.encodeBody.length := by simp [Formula.encode]; wr_omega
  have hget0 : φ.encode[0]'(by wr_omega) = lv := by simp [Formula.encode]
  have hget1 : φ.encode[1]'(by wr_omega) = le := by simp [Formula.encode]
  have hget4 : φ.encode[4]'(by wr_omega) = nV := by simp [Formula.encode]
  have hget5 : φ.encode[5]'(by wr_omega) = nE := by simp [Formula.encode]
  have hsig_w : treeAlphabetSize k lv le < 2 ^ w := by wr_omega
  have h3_w : 3 ^ (k + 1) < 2 ^ w := by unfold treeAlphabetSize at hsig_w; wr_omega
  have hwb_w : witnessBound nV nE L.graph.n L.graph.m < 2 ^ w := by wr_omega
  have hbt_sum : 43 * D.k + 18 * L.graph.n + 15 * L.graph.m + 2 * k + 10 =
      buildTreeMem k L.graph.n L.graph.m D.k := rfl
  have hnvne_w : nV + nE < 2 ^ w := by wr_omega
  clear hS_pos hth_1m hth_le_thS hsig_le hwb_le hnvne_le
  sep_words
  sep_apply split_runtime_init_free hp (runtimeCompileMem k φ) budget r hcm_le
  sep_step from ⟨k, lv, le, nV, nE, φ⟩ -- resAddr := compP(...)
  clear hcomp
  try subst resAddr
  wr_set cm0 := runtimeCompileMem k φ
  wr_set hdr0 := runtimeCompileHdr k lv le nV nE φ.encodeBody.length
  wr_set ac0 := runtimeArenaCap k φ
  wr_set compC0 := runtimeCompileCost k φ
  have hcm_def : cm0 = hdr0 + 6 + ac0 := rfl
  clear_value cm0 hdr0 ac0 compC0
  have htbl_ge : hp + 1 + hdr0 + 6 ≤ tblPtr := by assumption
  have htbl_end : tblPtr + (treeAlphabetSize k lv le * (2 ^ (nV + nE) * (queryDTA k φ).numStates * (queryDTA k φ).numStates) +
      (queryDTA k φ).numStates) + deadAfter =
      hp + 1 + hdr0 + 6 + bump := by assumption
  have hbump_le : bump ≤ ac0 := by assumption
  wr_set endArena0 := hp + 1 + hdr0 + 6 + bump
  have hend_def : endArena0 = hp + 1 + hdr0 + 6 + bump := rfl
  clear_value endArena0
  have hend_lo : hp + 1 ≤ endArena0 := by wr_omega
  have hend_hi : endArena0 ≤ hp + 1 + cm0 := by wr_omega
  have hfree_eq : ac0 - bump = hp + 1 + cm0 - endArena0 := by wr_omega
  rw [hfree_eq]
  sep_step; rw [hget0] at hlv_1; subst lv_1
  sep_step; rw [hget1] at hle_1; subst le_1
  sep_step; rw [hget4] at hnV_1; subst nV_1
  sep_step; rw [hget5] at hnE_1; subst nE_1
  clear hget0 hget1 hget4 hget5 hlen_enc
  sep_step; simp only [List.getElem_cons_zero] at hQ
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hinitQ
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at htotal
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hdeltaLen
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at htblPtr_1; subst tblPtr_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hendArena; subst endArena
  sep_step from (k + 1) -- glueCode := pow3P(k + 1)
  clear hpow3
  have hgl : glueCode = 3 ^ (k + 1) := by assumption
  subst glueCode
  sep_apply split_for_buildTree hp endArena0 cm0
    (buildTreeMem k L.graph.n L.graph.m D.k) budget r hend_lo hend_hi hcm_le (by wr_omega)
  have hbuild_k := hbuild k
  sep_step from (L, D) -- nT := buildP(...)
  clear hbuild hbuild_k hfit0
  have hnT_pos : 0 < nT := by assumption
  have hnT_lt : nT < 2 * D.k + L.graph.n + L.graph.m := by assumption
  have hvn_len : vertNode.length = L.graph.n := by assumption
  have hen_len : edgeNode.length = L.graph.m := by assumption
  have htop : IsTopOrder nT tLeft tRight tOrder := by assumption
  have htree_ex :
      ∃ (B : BagEncoding L D lv le k)
        (AT : IsArrayTreeOf (treeAlphabetSize k lv le) nT tLabel tLeft tRight B.tree),
        (∀ v : Fin L.graph.n, ∃ hv : vertNode.getD v.1 0 < nT,
          AT.pos ⟨vertNode.getD v.1 0, hv⟩ = B.vertPos v) ∧
        (∀ e : Fin L.graph.m, ∃ he : edgeNode.getD e.1 0 < nT,
          AT.pos ⟨edgeNode.getD e.1 0, he⟩ = B.edgePos e) := by assumption
  obtain ⟨B, AT, hvert_pos, hedge_pos⟩ := htree_ex
  have hfit_nT := hfit_all nT hnT_lt
  have htime_nT := htime_all nT hnT_lt
  clear hfit_all htime_all
  wr_set btC0 := buildTreeCost k L D
  clear_value btC0
  have hend_fit : endArena0 + buildTreeMem k L.graph.n L.graph.m D.k + (nT + 1) * Q + nT + nT ≤ hp + budget := by
    rw [hQ]; wr_omega
  sep_step; subst btMem; rw [hbt_sum]
  sep_step; subst endPtr
  subst Q; subst initQ; subst total; subst deltaLen
  sep_apply split_for_execAuto hp (endArena0 + buildTreeMem k L.graph.n L.graph.m D.k)
    ((nT + 1) * (queryDTA k φ).numStates) nT budget r hend_fit
  have hexecComp_k := hexecComp k
  sep_step from (⟨L, D, nT, vertNode, edgeNode, tLabel, tLeft, tRight, tOrder, B, AT⟩ : BagQueryAutoInput φ k) -- hit := execCompP(...)
  clear hexecComp hexecComp_k hvn_len hen_len htop hvert_pos hedge_pos hbt_sum hgl
  wr_set bt0 := buildTreeMem k L.graph.n L.graph.m D.k
  wr_set execC0 := bagQueryExecAutoCost φ k nT L.graph.n L.graph.m
  clear_value bt0 execC0
  sep_step -- mem[hp] := hit
  sep_apply (show
      Assn.block (hp + 1) hdr0 *
      Assn.list (hp + 1 + hdr0)
        [(queryDTA k φ).numStates, (queryDTA k φ).init.1,
         2 ^ (nV + nE) * (queryDTA k φ).numStates * (queryDTA k φ).numStates,
         treeAlphabetSize k lv le * (2 ^ (nV + nE) * (queryDTA k φ).numStates * (queryDTA k φ).numStates),
         tblPtr, endArena0] *
      Assn.block (hp + 1 + hdr0 + 6) (tblPtr - (hp + 1 + hdr0 + 6)) *
      Assn.block tblPtr
        (treeAlphabetSize k lv le * (2 ^ (nV + nE) * (queryDTA k φ).numStates * (queryDTA k φ).numStates) +
          (queryDTA k φ).numStates) *
      Assn.block (tblPtr + treeAlphabetSize k lv le * (2 ^ (nV + nE) * (queryDTA k φ).numStates * (queryDTA k φ).numStates) +
          (queryDTA k φ).numStates) deadAfter *
      Assn.block endArena0 bt0 *
      Assn.block (endArena0 + bt0) ((nT + 1) * (queryDTA k φ).numStates) *
      Assn.block (endArena0 + bt0 + (nT + 1) * (queryDTA k φ).numStates) nT *
      Assn.block (endArena0 + bt0 + (nT + 1) * (queryDTA k φ).numStates + nT) nT ≤
      Assn.block (hp + 1)
        (endArena0 + bt0 + (nT + 1) * (queryDTA k φ).numStates + nT + nT - (hp + 1)) *
      Assn.gc by
    rw [hend_def]
    exact merge_runtime_all_blocks hp hdr0 tblPtr
      (treeAlphabetSize k lv le * (2 ^ (nV + nE) * (queryDTA k φ).numStates * (queryDTA k φ).numStates))
      (queryDTA k φ).numStates deadAfter bump bt0
      ((nT + 1) * (queryDTA k φ).numStates) nT rfl htbl_ge (htbl_end.trans hend_def))
  sep_step

end MinorDecomp.Mso
