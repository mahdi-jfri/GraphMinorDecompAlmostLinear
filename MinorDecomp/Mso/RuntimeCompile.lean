module

public import MinorDecomp.Mso.RuntimeBounds
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime DTA compilation procedure (`bagQueryCompileDta`)

This file defines and verifies the runtime compilation stage `bagQueryCompileDta`, which reads an
encoded MSO₂ query `φ.encode` from memory, compiles it to an RPN stream via `formulaToRpn`, and
evaluates the RPN stream into the exact transition and acceptance tables of `queryDTA k φ` inside
contiguous scratch memory.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-- Compile an encoded MSO₂ query `φ.encode` at `phiAddr` (length `phiLen`) for width bound `k`
into its DTA transition and acceptance tables inside scratch `[hp + 1, hp + 1 + compileMem)`,
returning `resAddr` pointing to `[Q, initQ, total, deltaLen, tblPtr, endArena]`. -/
wram_def bagQueryCompileDta (pow3P rpnP evalP : ℕ) (k, phiAddr, phiLen, hp) {
  lv := mem[phiAddr + 0]
  le := mem[phiAddr + 1]
  nV := mem[phiAddr + 4]
  nE := mem[phiAddr + 5]
  bodyLen := phiLen - 6
  k1 := k + 1
  glueCode := pow3P(k1)
  sigma := glueCode + 1 + k1 * lv + k1 * k1 * le
  cap := nV + nE + 4 * bodyLen + 8
  maxRpn := 4 * (2 * (nV + nE) + (240 * k1 + 10) * bodyLen + 6)
  maxDepth := nV + nE + k + 2 * bodyLen + 25
  rpnStk := hp + 1
  rpnSt := rpnStk + 5 * cap
  rpnAddr := rpnSt + 8
  dtaStk := rpnAddr + maxRpn
  predBuf := dtaStk + 5 * maxDepth
  dtaSt := predBuf + sigma
  resAddr := dtaSt + 2
  arenaAddr := resAddr + 6
  nInstr := rpnP(k, phiAddr, rpnStk, cap, rpnAddr, rpnSt)
  _u := evalP(k, lv, le, sigma, rpnAddr, nInstr, dtaStk, maxDepth, predBuf, arenaAddr, dtaSt, resAddr)
  return resAddr
}

/-- Specification of `bagQueryCompileDta`: compiles `φ.encode` into exact `deltaTableList` and
`acceptTableList` of `queryDTA k φ` with contiguous scratch accounting. -/
def bagQueryCompileDtaSpec (w : ℕ) :
    Spec (Σ (_k lv le nV nE : ℕ), Formula lv le 0 0 nV nE) where
  pre := fun ⟨k, _lv, _le, _nV, _nE, φ⟩ args =>
    ⨆ (phiAddr : ℕ) (hp : ℕ),
      ⌜args = [k, phiAddr, φ.encode.length, hp] ∧
        phiAddr + φ.encode.length < 2 ^ w ∧
        hp + 1 + runtimeCompileMem k φ < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      Assn.list phiAddr φ.encode *
      Assn.free (hp + 1) (runtimeCompileMem k φ) *
      $ (runtimeCompileCost k φ : ℤ)
  post := fun ⟨k, lv, le, nV, nE, φ⟩ args v =>
    let σ := treeAlphabetSize k lv le
    let A := queryDTA k φ
    let Q := A.numStates
    let total := 2 ^ (nV + nE) * Q * Q
    let deltaLen := σ * total
    let hdr := runtimeCompileHdr k lv le nV nE φ.encodeBody.length
    let arenaCap := runtimeArenaCap k φ
    ⨆ (phiAddr : ℕ) (hp : ℕ) (tblPtr : ℕ) (deadAfter : ℕ) (bump : ℕ),
      ⌜args = [k, phiAddr, φ.encode.length, hp] ∧
        v = hp + 1 + hdr ∧
        hp + 1 + hdr + 6 ≤ tblPtr ∧
        tblPtr + (deltaLen + Q) + deadAfter = hp + 1 + hdr + 6 + bump ∧
        bump ≤ arenaCap⌝ *
      Assn.list phiAddr φ.encode *
      Assn.block (hp + 1) hdr *
      Assn.list (hp + 1 + hdr) [Q, A.init.1, total, deltaLen, tblPtr, hp + 1 + hdr + 6 + bump] *
      Assn.block (hp + 1 + hdr + 6) (tblPtr - (hp + 1 + hdr + 6)) *
      Assn.list tblPtr (deltaTableList A) *
      Assn.list (tblPtr + deltaLen) (acceptTableList A) *
      Assn.block (tblPtr + deltaLen + Q) deadAfter *
      Assn.free (hp + 1 + hdr + 6 + bump) (arenaCap - bump)

private theorem k_sq_lt_three_pow_succ_rt (k : ℕ) : (k + 1) * (k + 1) < 3 ^ (k + 1) := by
  match k with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have ih := k_sq_lt_three_pow_succ_rt (k + 1)
    have h1 : (k + 3) * (k + 3) ≤ 3 * ((k + 2) * (k + 2)) := by wr_nlinarith
    have h2 : 3 * ((k + 2) * (k + 2)) < 3 * 3 ^ (k + 2) := Nat.mul_lt_mul_of_pos_left ih (by wr_omega)
    have h3 : 3 ^ (k + 3) = 3 * 3 ^ (k + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    calc (k + 2 + 1) * (k + 2 + 1) = (k + 3) * (k + 3) := rfl
      _ ≤ 3 * ((k + 2) * (k + 2)) := h1
      _ < 3 * 3 ^ (k + 2) := h2
      _ = 3 ^ (k + 2 + 1) := h3.symm

set_option maxHeartbeats 600000 in
theorem bagQueryCompileDta_meets {w : ℕ} {p : Program} {f pow3P rpnP evalP : ℕ}
    (hp_proc : p.procs[f]? = some (bagQueryCompileDta pow3P rpnP evalP))
    (hpow3 : Meets w p pow3P (pow3Spec w))
    (hrpn : Meets w p rpnP (formulaToRpnSpec w))
    (heval : Meets w p evalP (evalRpnSpec w)) :
    Meets w p f (bagQueryCompileDtaSpec w) := by
  sep_enter ⟨k, lv, le, nV, nE, φ⟩ with hphi_w hcm_w hw100
  dsimp only [bagQueryCompileDtaSpec] at *
  have hlen_enc : φ.encode.length = 6 + φ.encodeBody.length := by simp [Formula.encode]; wr_omega
  have hsub6 : φ.encode.length - 6 = φ.encodeBody.length := by wr_omega
  have hget0 : φ.encode[0]'(by wr_omega) = lv := by simp [Formula.encode]
  have hget1 : φ.encode[1]'(by wr_omega) = le := by simp [Formula.encode]
  have hget4 : φ.encode[4]'(by wr_omega) = nV := by simp [Formula.encode]
  have hget5 : φ.encode[5]'(by wr_omega) = nE := by simp [Formula.encode]
  have hwt : WellTypedRpn k lv le (runtimeMaxQ k φ) (runtimeMaxNv φ)
      (runtimeMaxDepth k nV nE φ.encodeBody.length) (rpnOfQuery k φ) (nV + nE) (queryDTA k φ) :=
    rpnOfQuery_wellTyped k φ
  have hlen_rpn := length_rpnOfQuery_le k φ
  have hmaxQ4 : 4 ≤ runtimeMaxQ k φ :=
    le_trans (by wr_omega : 4 ≤ 22) (le_trans (bagQueryBase_ge_22 k φ) (le_tower2 _ _))
  have hsig_def : treeAlphabetSize k lv le = 3 ^ (k + 1) + 1 + (k + 1) * lv + (k + 1) * (k + 1) * le := rfl
  have hk1_sq := k_sq_lt_three_pow_succ_rt k
  have hcost_def : runtimeCompileCost k φ =
      (40 * (k + 1) + 40) + formulaToRpnCost k φ +
      evalRpnCost (treeAlphabetSize k lv le) (runtimeMaxQ k φ) (runtimeMaxNv φ) (rpnOfQuery k φ).length +
      300 := rfl
  wr_set A := queryDTA k φ
  wr_set maxQ0 := runtimeMaxQ k φ
  wr_set maxNv0 := runtimeMaxNv φ
  wr_set cap0 := runtimeRpnCap nV nE φ.encodeBody.length
  wr_set mr0 := runtimeMaxRpn k nV nE φ.encodeBody.length
  wr_set md0 := runtimeMaxDepth k nV nE φ.encodeBody.length
  wr_set ac0 := runtimeArenaCap k φ
  wr_set hdr0 := runtimeCompileHdr k lv le nV nE φ.encodeBody.length
  wr_set cm0 := runtimeCompileMem k φ
  have hcap_def : cap0 = nV + nE + 4 * φ.encodeBody.length + 8 := rfl
  have hmr_def : mr0 = 4 * (2 * (nV + nE) + (240 * (k + 1) + 10) * φ.encodeBody.length + 6) := rfl
  have hmd_def : md0 = nV + nE + k + 2 * φ.encodeBody.length + 25 := rfl
  have hhdr_def : hdr0 = 5 * cap0 + 8 + mr0 + 5 * md0 + treeAlphabetSize k lv le + 2 := rfl
  have hcm_def : cm0 = hdr0 + 6 + ac0 := rfl
  have hac_def : ac0 = (rpnOfQuery k φ).length * dtaMaxCell (treeAlphabetSize k lv le) maxQ0 maxNv0 := rfl
  have hcost_eq : runtimeCompileCost k φ =
      (40 * (k + 1) + 40) + formulaToRpnCost k φ +
      evalRpnCost (treeAlphabetSize k lv le) maxQ0 maxNv0 (rpnOfQuery k φ).length + 300 := hcost_def
  clear hcost_def
  clear_value A maxQ0 maxNv0 cap0 mr0 md0 ac0 hdr0 cm0
  have h3_w : 3 ^ (k + 1) < 2 ^ w := by wr_omega
  have hk1_sq_w : (k + 1) * (k + 1) < 2 ^ w := by wr_omega
  have hk1_lv_w : (k + 1) * lv < 2 ^ w := by wr_omega
  have hk1_sq_le_w : (k + 1) * (k + 1) * le < 2 ^ w := by wr_omega
  have h240_w : (240 * (k + 1) + 10) * φ.encodeBody.length < 2 ^ w := by wr_omega
  have h240_10 : 240 * (k + 1) + 10 < 2 ^ w := by
    by_cases hbl : φ.encodeBody.length = 0
    · have hne : φ.encodeBody ≠ [] := by cases φ <;> simp [Formula.encodeBody]
      exact absurd (List.length_eq_zero_iff.mp hbl) hne
    · have : 240 * (k + 1) + 10 ≤ (240 * (k + 1) + 10) * φ.encodeBody.length :=
        Nat.le_mul_of_pos_right _ (by wr_omega)
      wr_omega
  have h240_1 : 240 * (k + 1) < 2 ^ w := by wr_omega
  sep_words
  sep_apply (show Assn.free (hp + 1) cm0 ≤
      Assn.free (hp + 1) (5 * cap0) *
      Assn.free (hp + 1 + 5 * cap0) 8 *
      Assn.free (hp + 1 + 5 * cap0 + 8) mr0 *
      Assn.free (hp + 1 + 5 * cap0 + 8 + mr0) (5 * md0) *
      Assn.free (hp + 1 + 5 * cap0 + 8 + mr0 + 5 * md0) (treeAlphabetSize k lv le) *
      Assn.free (hp + 1 + 5 * cap0 + 8 + mr0 + 5 * md0 + treeAlphabetSize k lv le) 2 *
      Assn.free (hp + 1 + 5 * cap0 + 8 + mr0 + 5 * md0 + treeAlphabetSize k lv le + 2) 6 *
      Assn.free (hp + 1 + 5 * cap0 + 8 + mr0 + 5 * md0 + treeAlphabetSize k lv le + 2 + 6) ac0 *
      Assn.gc by
    rw [hcm_def, hhdr_def]
    exact split_compile_free (hp + 1) cap0 mr0 md0 (treeAlphabetSize k lv le) ac0)
  sep_step; rw [hget0] at hlv_1; subst lv_1
  sep_step; rw [hget1] at hle_1; subst le_1
  sep_step; rw [hget4] at hnV_1; subst nV_1
  sep_step; rw [hget5] at hnE_1; subst nE_1
  sep_step; have hbl_eq : bodyLen = φ.encodeBody.length := by wr_omega
  clear hbodyLen; subst bodyLen
  sep_step -- k1 := k + 1 (isSmall)
  sep_step from (k + 1) -- glueCode := pow3P(k + 1)
  have hgl : glueCode = 3 ^ (k + 1) := by assumption
  subst glueCode
  sep_step; have hsig_eq : sigma = treeAlphabetSize k lv le := by wr_omega
  clear hsigma; subst sigma
  sep_step; have hcap_eq : cap = cap0 := by wr_omega
  clear hcap; subst cap
  sep_step; have hmr_eq : maxRpn = mr0 := by wr_omega
  clear hmaxRpn; subst maxRpn
  sep_step; have hmd_eq : maxDepth = md0 := by wr_omega
  clear hmaxDepth; subst maxDepth
  sep_step -- rpnStk := hp + 1 (isSmall)
  sep_step; subst rpnSt -- rpnSt := rpnStk + 5 * cap
  sep_step; subst rpnAddr -- rpnAddr := rpnSt + 8
  sep_step; subst dtaStk -- dtaStk := rpnAddr + maxRpn
  sep_step; subst predBuf -- predBuf := dtaStk + 5 * maxDepth
  sep_step; subst dtaSt -- dtaSt := predBuf + sigma
  sep_step; subst resAddr -- resAddr := dtaSt + 2
  sep_step; subst arenaAddr -- arenaAddr := resAddr + 6
  sep_step from ⟨k, lv, le, nV, nE, φ, cap0, mr0⟩ -- rpnP
  have hnI : nInstr = (rpnOfQuery k φ).length := by assumption
  subst nInstr
  have hres_add : hp + 1 + 5 * cap0 + 8 + mr0 + 5 * md0 + treeAlphabetSize k lv le + 2 = hp + 1 + hdr0 := by
    wr_omega
  rw [hres_add]
  sep_step from ⟨k, lv, le, nV + nE, A, rpnOfQuery k φ, maxQ0, maxNv0, md0, ac0⟩ -- evalP
  sep_apply (show
      Assn.block (hp + 1) (5 * cap0) *
      Assn.block (hp + 1 + 5 * cap0) 8 *
      Assn.list (hp + 1 + 5 * cap0 + 8) (rpnToWords (rpnOfQuery k φ)) *
      Assn.free (hp + 1 + 5 * cap0 + 8 + 4 * (rpnOfQuery k φ).length)
        (mr0 - 4 * (rpnOfQuery k φ).length) *
      Assn.block (hp + 1 + 5 * cap0 + 8 + mr0) (5 * md0) *
      Assn.block (hp + 1 + 5 * cap0 + 8 + mr0 + 5 * md0) (treeAlphabetSize k lv le) *
      Assn.block (hp + 1 + 5 * cap0 + 8 + mr0 + 5 * md0 + treeAlphabetSize k lv le) 2 ≤
      Assn.block (hp + 1) hdr0 * Assn.gc by
    have h1 := merge_compile_hdr_blocks (hp + 1) cap0 mr0 md0 (treeAlphabetSize k lv le)
      (rpnW := rpnToWords (rpnOfQuery k φ)) (by rw [length_rpnToWords]; wr_omega)
    rw [length_rpnToWords] at h1
    rwa [hhdr_def])
  sep_step

theorem placed_sub {m₁ m₂ : Module String} {p : Program} {idx : String → ℕ}
    (hP : m₂.Placed p idx) (hsub : ∀ q ∈ m₁.procs, q ∈ m₂.procs) : m₁.Placed p idx :=
  fun n b hq => hP n b (hsub (n, b) hq)

theorem rpnCompileMod_placed_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : rpnCompileMod.Placed p idx) :
    Meets w p (idx "formulaToRpn") (formulaToRpnSpec w) := by
  have hM : rpnMacrosMod.Placed p idx :=
    placed_sub hP fun q hq => by simp [rpnCompileMod, hq]
  have hEmit := emitInstr_meets (w := w)
    (hM.get (n := "emitInstr") (b := fun _ => emitInstr) (by first | mem_step | simp [rpnMacrosMod]))
  have hNeg2 := emitNeg2_meets (w := w)
    (hM.get (n := "emitNeg2") (b := fun idx => emitNeg2 (idx "emitInstr")) (by first | mem_step | simp [rpnMacrosMod]))
    hEmit
  have hCloseOr := emitCloseOr_meets (w := w)
    (hM.get (n := "emitCloseOr") (b := fun idx => emitCloseOr (idx "emitInstr")) (by first | mem_step | simp [rpnMacrosMod]))
    hEmit
  have hCloseAll := emitCloseAll_meets (w := w)
    (hM.get (n := "emitCloseAll") (b := fun idx => emitCloseAll (idx "emitInstr")) (by first | mem_step | simp [rpnMacrosMod]))
    hEmit
  have hOBH := emitOwnerBagHead_meets (w := w)
    (hM.get (n := "emitOwnerBagHead") (b := fun idx => emitOwnerBagHead (idx "emitInstr") (idx "emitNeg2")) (by first | mem_step | simp [rpnMacrosMod]))
    hEmit hNeg2
  have hOBT := emitOwnerBagTail_meets (w := w)
    (hM.get (n := "emitOwnerBagTail") (b := fun idx => emitOwnerBagTail (idx "emitInstr") (idx "emitNeg2") (idx "emitCloseOr") (idx "emitCloseAll")) (by first | mem_step | simp [rpnMacrosMod]))
    hEmit hNeg2 hCloseOr hCloseAll
  have hOB := emitOwnerBag_meets (w := w)
    (hM.get (n := "emitOwnerBag") (b := fun idx => emitOwnerBag (idx "emitOwnerBagHead") (idx "emitOwnerBagTail")) (by first | mem_step | simp [rpnMacrosMod]))
    hOBH hOBT
  have hBAH := emitBagAliveHead_meets (w := w)
    (hM.get (n := "emitBagAliveHead") (b := fun idx => emitBagAliveHead (idx "emitInstr") (idx "emitNeg2") (idx "emitCloseOr")) (by first | mem_step | simp [rpnMacrosMod]))
    hEmit hNeg2 hCloseOr
  have hBAM := emitBagAliveMid_meets (w := w)
    (hM.get (n := "emitBagAliveMid") (b := fun idx => emitBagAliveMid (idx "emitInstr") (idx "emitNeg2") (idx "emitCloseOr")) (by first | mem_step | simp [rpnMacrosMod]))
    hEmit hNeg2 hCloseOr
  have hBA := emitBagAlive_meets (w := w)
    (hM.get (n := "emitBagAlive") (b := fun idx => emitBagAlive (idx "emitBagAliveHead") (idx "emitBagAliveMid") (idx "emitOwnerBagTail")) (by first | mem_step | simp [rpnMacrosMod]))
    hBAH hBAM hOBT
  have hIDH := emitIncDisjHead_meets (w := w)
    (hM.get (n := "emitIncDisjHead") (b := fun idx => emitIncDisjHead (idx "emitInstr") (idx "emitOwnerBag") (idx "emitBagAlive")) (by first | mem_step | simp [rpnMacrosMod]))
    hEmit hOB hBA
  have hIDT := emitIncDisjTail_meets (w := w)
    (hM.get (n := "emitIncDisjTail") (b := fun idx => emitIncDisjTail (idx "emitInstr") (idx "emitCloseOr")) (by first | mem_step | simp [rpnMacrosMod]))
    hEmit hCloseOr
  have hID := emitIncDisj_meets (w := w)
    (hM.get (n := "emitIncDisj") (b := fun idx => emitIncDisj (idx "emitIncDisjHead") (idx "emitIncDisjTail")) (by first | mem_step | simp [rpnMacrosMod]))
    hIDH hIDT
  have hInc := emitInc_meets (w := w)
    (hM.get (n := "emitInc") (b := fun idx => emitInc (idx "emitInstr") (idx "emitCloseOr") (idx "emitIncDisj")) (by first | mem_step | simp [rpnMacrosMod]))
    hEmit hCloseOr hID
  have hAtom := parseAtom_meets (w := w)
    (hP.get (n := "parseAtom") (b := fun idx => parseAtom (idx "emitInstr") (idx "emitInc")) (by first | mem_step | simp [rpnCompileMod]))
    hEmit hInc
  have hComp := parseComp_meets (w := w)
    (hP.get (n := "parseComp") (b := fun idx => parseComp (idx "emitInstr")) (by first | mem_step | simp [rpnCompileMod]))
    hEmit
  have hClose := execCloseTask_meets (w := w)
    (hP.get (n := "execCloseTask") (b := fun idx => execCloseTask (idx "emitInstr")) (by first | mem_step | simp [rpnCompileMod]))
    hEmit
  have hBody := formulaBodyToRpn_meets (w := w)
    (hP.get (n := "formulaBodyToRpn") (b := fun idx => formulaBodyToRpn (idx "parseAtom") (idx "parseComp") (idx "execCloseTask")) (by first | mem_step | simp [rpnCompileMod]))
    hAtom hComp hClose
  have hBig := emitBigAndLab_meets (w := w)
    (hP.get (n := "emitBigAndLab") (b := fun idx => emitBigAndLab (idx "emitInstr")) (by first | mem_step | simp [rpnCompileMod]))
    hEmit
  exact formulaToRpn_meets
    (hP.get (n := "formulaToRpn") (b := fun idx => formulaToRpn (idx "emitInstr") (idx "emitBigAndLab") (idx "formulaBodyToRpn")) (by first | mem_step | simp [rpnCompileMod]))
    hEmit hBig hBody

theorem dtaCompileMod_placed_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : dtaCompileMod.Placed p idx) :
    Meets w p (idx "pow3Proc") (pow3Spec w) ∧
    Meets w p (idx "evalRpnWram") (evalRpnSpec w) := by
  have hC : dtaCombMod.Placed p idx :=
    placed_sub hP fun q hq => by simp [dtaCompileMod, hq]
  have hA : dtaAtomicMod.Placed p idx :=
    placed_sub hC fun q hq => by simp [dtaCombMod, hq]
  have hPow2 := pow2Proc_meets (w := w)
    (hA.get (n := "pow2Proc") (b := fun _ => pow2Proc) (by first | mem_step | simp [dtaAtomicMod]))
  have hPow3 := pow3Proc_meets (w := w)
    (hA.get (n := "pow3Proc") (b := fun _ => pow3Proc) (by first | mem_step | simp [dtaAtomicMod]))
  have hEvalPred := evalPredWram_meets (w := w)
    (hA.get (n := "evalPredWram") (b := fun _ => evalPredWram) (by first | mem_step | simp [dtaAtomicMod]))
  have hFill := fillPredArr_meets (w := w)
    (hA.get (n := "fillPredArr") (b := fun idx => fillPredArr (idx "pow3Proc") (idx "evalPredWram")) (by first | mem_step | simp [dtaAtomicMod]))
    hPow3 hEvalPred
  have hBot := dtaBotWram_meets (w := w)
    (hA.get (n := "dtaBotWram") (b := fun _ => dtaBotWram) (by first | mem_step | simp [dtaAtomicMod]))
  have hSub := dtaSubWram_meets (w := w)
    (hA.get (n := "dtaSubWram") (b := fun _ => dtaSubWram) (by first | mem_step | simp [dtaAtomicMod]))
  have hLab := dtaLabPredWram_meets (w := w)
    (hA.get (n := "dtaLabPredWram") (b := fun _ => dtaLabPredWram) (by first | mem_step | simp [dtaAtomicMod]))
  have hSing := dtaIsSingletonWram_meets (w := w)
    (hA.get (n := "dtaIsSingletonWram") (b := fun _ => dtaIsSingletonWram) (by first | mem_step | simp [dtaAtomicMod]))
  have hChStep := childStepWram_meets (w := w)
    (hA.get (n := "childStepWram") (b := fun _ => childStepWram) (by first | mem_step | simp [dtaAtomicMod]))
  have hChild := dtaChildRelWram_meets (w := w)
    (hA.get (n := "dtaChildRelWram") (b := fun idx => dtaChildRelWram (idx "childStepWram")) (by first | mem_step | simp [dtaAtomicMod]))
    hChStep
  have hNeg := dtaNegWram_meets (w := w)
    (hC.get (n := "dtaNegWram") (b := fun _ => dtaNegWram) (by first | mem_step | simp [dtaCombMod]))
  have hAndStep := andStepWram_meets (w := w)
    (hC.get (n := "andStepWram") (b := fun _ => andStepWram) (by first | mem_step | simp [dtaCombMod]))
  have hAnd := dtaAndWram_meets (w := w)
    (hC.get (n := "dtaAndWram") (b := fun idx => dtaAndWram (idx "andStepWram")) (by first | mem_step | simp [dtaCombMod]))
    hAndStep
  have hProjMask := projMaskWram_meets (w := w)
    (hC.get (n := "projMaskWram") (b := fun _ => projMaskWram) (by first | mem_step | simp [dtaCombMod]))
  have hProjAcc := projAccWram_meets (w := w)
    (hC.get (n := "projAccWram") (b := fun _ => projAccWram) (by first | mem_step | simp [dtaCombMod]))
  have hProj := dtaProjectWram_meets (w := w)
    (hC.get (n := "dtaProjectWram") (b := fun idx => dtaProjectWram (idx "projMaskWram") (idx "projAccWram")) (by first | mem_step | simp [dtaCombMod]))
    hProjMask hProjAcc
  have hAlloc := allocAtomDtaWram_meets (w := w)
    (hP.get (n := "allocAtomDtaWram") (b := fun idx =>
      allocAtomDtaWram (idx "dtaBotWram") (idx "dtaSubWram")
        (idx "dtaIsSingletonWram") (idx "dtaChildRelWram")
        (idx "fillPredArr") (idx "dtaLabPredWram")) (by first | mem_step | simp [dtaCompileMod]))
    hBot hSub hSing hChild hFill hLab
  have hPush := evalRpnPushWram_meets (w := w)
    (hP.get (n := "evalRpnPushWram") (b := fun idx => evalRpnPushWram (idx "pow2Proc") (idx "allocAtomDtaWram")) (by first | mem_step | simp [dtaCompileMod]))
    hPow2 hAlloc
  have hENeg := evalNegWram_meets (w := w)
    (hP.get (n := "evalNegWram") (b := fun idx => evalNegWram (idx "dtaNegWram")) (by first | mem_step | simp [dtaCompileMod]))
    hNeg
  have hEAnd := evalAndWram_meets (w := w)
    (hP.get (n := "evalAndWram") (b := fun idx => evalAndWram (idx "dtaAndWram")) (by first | mem_step | simp [dtaCompileMod]))
    hAnd
  have hEProj := evalProjWram_meets (w := w)
    (hP.get (n := "evalProjWram") (b := fun idx => evalProjWram (idx "pow2Proc") (idx "dtaProjectWram")) (by first | mem_step | simp [dtaCompileMod]))
    hPow2 hProj
  have hComb := evalRpnCombWram_meets (w := w)
    (hP.get (n := "evalRpnCombWram") (b := fun idx => evalRpnCombWram (idx "evalNegWram") (idx "evalAndWram") (idx "evalProjWram")) (by first | mem_step | simp [dtaCompileMod]))
    hENeg hEAnd hEProj
  have hEval := evalRpnWram_meets (w := w)
    (hP.get (n := "evalRpnWram") (b := fun idx => evalRpnWram (idx "evalRpnPushWram") (idx "evalRpnCombWram")) (by first | mem_step | simp [dtaCompileMod]))
    hPush hComb
  exact ⟨hPow3, hEval⟩

end MinorDecomp.Mso
