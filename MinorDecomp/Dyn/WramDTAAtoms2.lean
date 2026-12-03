module

public import MinorDecomp.Dyn.WramDTAAtoms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Word-RAM Atomic DTA Table Builders, Part 2

Implements and verifies deterministic parameter-free Word-RAM procedures that construct the flat
`acceptTableList` and `deltaTableList` for:
1. `dtaBuildIsSingleton`: `DTA.isSingleton σ n X` (`Q = 3`, `O(σ · 2^n + 1)`).
2. `dtaChildStep` & `dtaBuildChildRel`: `DTA.childRel σ n dir X Y` (`Q = 4`, `O(σ · 2^n + 1)`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section WramDTAAtoms2

/-! ## 1. `dtaBuildIsSingleton`: constructs `DTA.isSingleton σ n X` (`Q = 3`) -/

wram_def dtaBuildIsSingleton (pAcc, pDelta, sig, pow2n, pow2X) {
  mem[pAcc] := 0
  mem[pAcc + 1] := 1
  mem[pAcc + 2] := 0
  tot := sig * pow2n * 9
  idx := 0
  while idx < tot {
    qr := idx % 3
    t1 := idx / 3
    ql := t1 % 3
    sym := t1 / 3
    v := sym % pow2n
    bx := (v / pow2X) % 2
    s := bx + ql + qr
    if 2 < s {
      s := 2
    }
    mem[pDelta + idx] := s
    idx := idx + 1
  }
  return 0
}

def dtaBuildIsSingletonSpec (ws : ℕ) : Spec (Σ σ n : ℕ, Fin n) where
  pre := fun ⟨σ, n, X⟩ args =>
    ⨆ (pAcc : ℕ) (pDelta : ℕ),
      ⌜args = [pAcc, pDelta, σ, 2 ^ n, 2 ^ X.1] ∧
        σ * 2 ^ n * 9 + 2 ^ n + 32 < 2 ^ ws⌝ *
      Assn.block pAcc 3 *
      Assn.block pDelta (σ * 2 ^ n * 9)
  post := fun ⟨σ, n, X⟩ args _ =>
    ⨆ (pAcc : ℕ) (pDelta : ℕ),
      ⌜args = [pAcc, pDelta, σ, 2 ^ n, 2 ^ X.1]⌝ *
      Assn.list pAcc (acceptTableList (DTA.isSingleton σ n X)) *
      Assn.list pDelta (deltaTableList (DTA.isSingleton σ n X))

lemma acceptTableList_isSingleton (σ n : ℕ) (X : Fin n) :
    acceptTableList (DTA.isSingleton σ n X) = [0, 1, 0] := rfl

private irreducible_def DtaSingInv (σ n : ℕ) (X : Fin n) (idx : ℕ) (out : List ℕ) : Prop :=
  idx ≤ σ * 2 ^ n * 9 ∧ out.length = σ * 2 ^ n * 9 ∧
  ∀ i < idx, out.getD i 0 = (deltaTableList (DTA.isSingleton σ n X)).getD i 0

private lemma deltaTableList_isSingleton_getElem (σ n : ℕ) (X : Fin n) {idx : ℕ}
    (hidx : idx < σ * 2 ^ n * 9) :
    let qr := idx % 3
    let ql := (idx / 3) % 3
    let sym := (idx / 3) / 3
    let v := sym % 2 ^ n
    let bx := (v / 2 ^ X.1) % 2
    (deltaTableList (DTA.isSingleton σ n X)).getD idx 0 = min (bx + ql + qr) 2 := by
  intro qr ql sym v bx
  have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
  have hQ : (DTA.isSingleton σ n X).numStates = 3 := rfl
  have hsym_lt : sym < σ * 2 ^ n := by dsimp only [sym]; wr_omega
  have ha_lt : sym / 2 ^ n < σ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsym_lt)
  have hv_lt : v < 2 ^ n := Nat.mod_lt sym hpow
  have hql_lt : ql < 3 := Nat.mod_lt _ (by wr_omega)
  have hqr_lt : qr < 3 := Nat.mod_lt _ (by wr_omega)
  have hidx_eq2 : ((sym / 2 ^ n) * 2 ^ n + v) * (DTA.isSingleton σ n X).numStates *
      (DTA.isSingleton σ n X).numStates + ql * (DTA.isSingleton σ n X).numStates + qr = idx := by
    have h1 : sym / 2 ^ n * 2 ^ n + v = sym := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod sym (2 ^ n)
    rw [hQ, h1]; dsimp only [sym, ql, qr]; wr_omega
  have hlen : (deltaTableList (DTA.isSingleton σ n X)).length = σ * 2 ^ n * 9 := by
    rw [length_deltaTableList, hQ]; ring
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  have hget := deltaTableList_getElem_av (DTA.isSingleton σ n X)
    ⟨sym / 2 ^ n, ha_lt⟩ ⟨v, hv_lt⟩ ⟨ql, hql_lt⟩ ⟨qr, hqr_lt⟩
  simp only [hidx_eq2] at hget
  rw [hget]
  change min ((if v.testBit X.1 = true then 1 else 0) + ql + qr) 2 = min (bx + ql + qr) 2
  rw [testBit_eq_div_mod v X.1]

set_option maxHeartbeats 600000 in
theorem dtaBuildIsSingleton_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaBuildIsSingleton) :
    Meets ws prog f ((dtaBuildIsSingletonSpec ws).withCost fun ⟨σ, n, _⟩ _ =>
      150 * (σ * 2 ^ n * 9) + 60) := by
  sep_enter ⟨σ, n, X⟩ with hws
  sep_apply (show Assn.block pAcc 3 = ⨆ a0 : List ℕ, ⌜a0.length = 3⌝ * Assn.list pAcc a0 from rfl)
  sep_apply (show Assn.block pDelta (σ * 2 ^ n * 9) =
    ⨆ d0 : List ℕ, ⌜d0.length = σ * 2 ^ n * 9⌝ * Assn.list pDelta d0 from rfl)
  sep_words
  have h32_ws : 32 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 32 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have h3_ws : 3 < 2 ^ ws := by wr_omega
  have h9_ws : 9 < 2 ^ ws := by wr_omega
  have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hpowX_pos : 0 < 2 ^ X.1 := Nat.two_pow_pos X.1
  have hsn_ws : σ * 2 ^ n < 2 ^ ws := by wr_omega
  have htot_ws : σ * 2 ^ n * 9 < 2 ^ ws := by wr_omega
  have hpA_end : pAcc + 3 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpD_end : 0 < σ * 2 ^ n * 9 → pDelta + σ * 2 ^ n * 9 ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- mem[pAcc] := 0
  sep_step -- mem[pAcc + 1] := 1
  sep_step -- mem[pAcc + 2] := 0
  have ha0_eq : ((a0.set 0 0).set 1 1).set 2 0 = acceptTableList (DTA.isSingleton σ n X) := by
    rw [acceptTableList_isSingleton]
    match a0, h with
    | [x, y, z], _ => rfl
  sep_apply (show Assn.list pAcc (((a0.set 0 0).set 1 1).set 2 0) =
    Assn.list pAcc (acceptTableList (DTA.isSingleton σ n X)) from congrArg _ ha0_eq)
  sep_step -- tot := sig * pow2n * 9
  sep_step -- idx := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pAcc, pDelta, σ, 2 ^ n, 2 ^ X.1, σ * 2 ^ n * 9, st.1,
        st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
        st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2],
      DtaSingInv σ n X st.1 st.2.1,
      150 * (σ * 2 ^ n * 9 - st.1) + 12,
      [Assn.list pAcc (acceptTableList (DTA.isSingleton σ n X)), Assn.list pDelta st.2.1]⟩ : SInv))
    (fun st => σ * 2 ^ n * 9 - st.1)
    from (0, d0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨idx, out, rqr, rt1, rql, rsym, rv, rbx, rs⟩
  · rw [DtaSingInv_def] at hinv
    rcases hinv with ⟨hidx_le, hout_len, hprev⟩
    have hqr_lt : idx % 3 < 3 := Nat.mod_lt _ (by wr_omega)
    have hql_lt : (idx / 3) % 3 < 3 := Nat.mod_lt _ (by wr_omega)
    have hv_lt : ((idx / 3) / 3) % 2 ^ n < 2 ^ n := Nat.mod_lt _ hpow_pos
    have hbx_lt : (((idx / 3) / 3) % 2 ^ n / 2 ^ X.1) % 2 < 2 := Nat.mod_lt _ (by wr_omega)
    have hspec := deltaTableList_isSingleton_getElem σ n X hcond
    dsimp only at hspec
    sep_step -- qr := idx % 3
    sep_step -- t1 := idx / 3
    sep_step -- ql := t1 % 3
    sep_step -- sym := t1 / 3
    sep_step -- v := sym % pow2n
    sep_step -- bx := (v / pow2X) % 2
    sep_step -- s := bx + ql + qr
    have hv_eq : v = ((idx / 3) / 3) % 2 ^ n := by rw [hv, hsym]
    have hbx_eq : bx = (((idx / 3) / 3) % 2 ^ n / 2 ^ X.1) % 2 := by rw [hbx, hv_eq]
    have hs_eq : s = (((idx / 3) / 3) % 2 ^ n / 2 ^ X.1) % 2 + (idx / 3) % 3 + idx % 3 := by
      rw [hs, hbx_eq, hql]
    sep_step -- if 2 < s
    · sep_step -- s := 2
      sep_step -- mem[pDelta + idx] := s
      have hval : 2 = (deltaTableList (DTA.isSingleton σ n X)).getD idx 0 := by
        rw [hspec]; wr_omega
      have hinv' : DtaSingInv σ n X (idx + 1) (out.set idx 2) := by
        rw [DtaSingInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
        · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
        · rw [List.getElem_set_self]; exact hval
      sep_step -- idx := idx + 1
    · sep_step -- skip
      sep_step -- mem[pDelta + idx] := s
      have hval : s = (deltaTableList (DTA.isSingleton σ n X)).getD idx 0 := by
        rw [hspec]; wr_omega
      have hinv' : DtaSingInv σ n X (idx + 1) (out.set idx s) := by
        rw [DtaSingInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
        · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
        · rw [List.getElem_set_self]; exact hval
      sep_step -- idx := idx + 1
  · rw [DtaSingInv_def] at hinv
    rcases hinv with ⟨hidx_le, hout_len, hprev⟩
    have hidx_eq : idx = σ * 2 ^ n * 9 := by wr_omega
    subst hidx_eq
    have hout_eq : out = deltaTableList (DTA.isSingleton σ n X) := by
      apply List.ext_getElem
      · rw [hout_len, length_deltaTableList]; change σ * 2 ^ n * 9 = σ * (2 ^ n * 3 * 3); ring
      · intro i hi1 hi2
        rw [← List.getD_eq_getElem out 0 hi1, ← List.getD_eq_getElem (deltaTableList _) 0 hi2]
        exact hprev i (by wr_omega)
    sep_apply (show Assn.list pDelta out = Assn.list pDelta (deltaTableList (DTA.isSingleton σ n X)) from congrArg _ hout_eq)
    sep_step -- return 0

/-! ## 2. `dtaChildStep` & `dtaBuildChildRel`: constructs `DTA.childRel σ n dir X Y` (`Q = 4`) -/

wram_def dtaChildStep (dir, bx, by_, ql, qr) {
  if bx == 0 {
    if by_ == 0 {
      if ql == 0 {
        if qr == 0 { return 0 }
        else { if qr == 2 { return 2 } else { return 3 } }
      } else {
        if ql == 2 { if qr == 0 { return 2 } else { return 3 } }
        else { return 3 }
      }
    } else {
      if ql == 0 { if qr == 0 { return 1 } else { return 3 } }
      else { return 3 }
    }
  } else {
    if by_ == 0 {
      if dir == 0 {
        if ql == 1 { if qr == 0 { return 2 } else { return 3 } }
        else { return 3 }
      } else {
        if ql == 0 { if qr == 1 { return 2 } else { return 3 } }
        else { return 3 }
      }
    } else {
      return 3
    }
  }
}

def dtaChildStepSpec (ws : ℕ) : Spec (Bool × Bool × Bool × ℕ × ℕ) where
  pre := fun (dir, bx, by_, ql, qr) args =>
    ⌜args = [if dir then 1 else 0, if bx then 1 else 0, if by_ then 1 else 0, ql, qr] ∧
      ql < 4 ∧ qr < 4 ∧ 16 < 2 ^ ws⌝
  post := fun (dir, bx, by_, ql, qr) args o =>
    ⌜args = [if dir then 1 else 0, if bx then 1 else 0, if by_ then 1 else 0, ql, qr] ∧
      o = DTA.childStep dir bx by_ ql qr⌝

theorem dtaChildStep_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaChildStep) :
    Meets ws prog f ((dtaChildStepSpec ws).withCost fun _ _ => 60) := by
  sep_enter ⟨dir, bx, by_, ql, qr⟩ with hql hqr hws
  sep_words
  cases dir <;> cases bx <;> cases by_ <;>
    simp only [dtaChildStepSpec, Spec.withCost, DTA.childStep, Bool.false_eq_true, ↓reduceIte] at * <;>
    repeat sep_step

wram_def dtaBuildChildRel (stepP : ℕ) (pAcc, pDelta, sig, pow2n, dir, pow2X, pow2Y) {
  mem[pAcc] := 0
  mem[pAcc + 1] := 0
  mem[pAcc + 2] := 1
  mem[pAcc + 3] := 0
  tot := sig * pow2n * 16
  idx := 0
  while idx < tot {
    qr := idx % 4
    t1 := idx / 4
    ql := t1 % 4
    sym := t1 / 4
    v := sym % pow2n
    bx := (v / pow2X) % 2
    by_ := (v / pow2Y) % 2
    st := stepP(dir, bx, by_, ql, qr)
    mem[pDelta + idx] := st
    idx := idx + 1
  }
  return 0
}

def dtaBuildChildRelSpec (ws : ℕ) : Spec (Σ σ n : ℕ, Bool × Fin n × Fin n) where
  pre := fun ⟨σ, n, dir, X, Y⟩ args =>
    ⨆ (pAcc : ℕ) (pDelta : ℕ),
      ⌜args = [pAcc, pDelta, σ, 2 ^ n, if dir then 1 else 0, 2 ^ X.1, 2 ^ Y.1] ∧
        σ * 2 ^ n * 16 + 2 ^ n + 32 < 2 ^ ws⌝ *
      Assn.block pAcc 4 *
      Assn.block pDelta (σ * 2 ^ n * 16)
  post := fun ⟨σ, n, dir, X, Y⟩ args _ =>
    ⨆ (pAcc : ℕ) (pDelta : ℕ),
      ⌜args = [pAcc, pDelta, σ, 2 ^ n, if dir then 1 else 0, 2 ^ X.1, 2 ^ Y.1]⌝ *
      Assn.list pAcc (acceptTableList (DTA.childRel σ n dir X Y)) *
      Assn.list pDelta (deltaTableList (DTA.childRel σ n dir X Y))

lemma acceptTableList_childRel (σ n : ℕ) (dir : Bool) (X Y : Fin n) :
    acceptTableList (DTA.childRel σ n dir X Y) = [0, 0, 1, 0] := rfl

private irreducible_def DtaChildInv (σ n : ℕ) (dir : Bool) (X Y : Fin n)
    (idx : ℕ) (out : List ℕ) : Prop :=
  idx ≤ σ * 2 ^ n * 16 ∧ out.length = σ * 2 ^ n * 16 ∧
  ∀ i < idx, out.getD i 0 = (deltaTableList (DTA.childRel σ n dir X Y)).getD i 0

private lemma deltaTableList_childRel_getElem (σ n : ℕ) (dir : Bool) (X Y : Fin n) {idx : ℕ}
    (hidx : idx < σ * 2 ^ n * 16) :
    let qr := idx % 4
    let ql := (idx / 4) % 4
    let sym := (idx / 4) / 4
    let v := sym % 2 ^ n
    (deltaTableList (DTA.childRel σ n dir X Y)).getD idx 0 =
      DTA.childStep dir (v.testBit X.1) (v.testBit Y.1) ql qr := by
  intro qr ql sym v
  have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
  have hQ : (DTA.childRel σ n dir X Y).numStates = 4 := rfl
  have hsym_lt : sym < σ * 2 ^ n := by dsimp only [sym]; wr_omega
  have ha_lt : sym / 2 ^ n < σ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsym_lt)
  have hv_lt : v < 2 ^ n := Nat.mod_lt sym hpow
  have hql_lt : ql < 4 := Nat.mod_lt _ (by wr_omega)
  have hqr_lt : qr < 4 := Nat.mod_lt _ (by wr_omega)
  have hidx_eq2 : ((sym / 2 ^ n) * 2 ^ n + v) * (DTA.childRel σ n dir X Y).numStates *
      (DTA.childRel σ n dir X Y).numStates + ql * (DTA.childRel σ n dir X Y).numStates + qr = idx := by
    have h1 : sym / 2 ^ n * 2 ^ n + v = sym := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod sym (2 ^ n)
    rw [hQ, h1]; dsimp only [sym, ql, qr]; wr_omega
  have hlen : (deltaTableList (DTA.childRel σ n dir X Y)).length = σ * 2 ^ n * 16 := by
    rw [length_deltaTableList, hQ]; ring
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  have hget := deltaTableList_getElem_av (DTA.childRel σ n dir X Y)
    ⟨sym / 2 ^ n, ha_lt⟩ ⟨v, hv_lt⟩ ⟨ql, hql_lt⟩ ⟨qr, hqr_lt⟩
  simp only [hidx_eq2] at hget
  rw [hget]
  rfl

set_option maxHeartbeats 600000 in
theorem dtaBuildChildRel_meets {ws : ℕ} {prog : Program} {f stepP : ℕ}
    (hp : prog.procs[f]? = some (dtaBuildChildRel stepP))
    (hstep : Meets ws prog stepP ((dtaChildStepSpec ws).withCost fun _ _ => 60)) :
    Meets ws prog f ((dtaBuildChildRelSpec ws).withCost fun ⟨σ, n, _, _, _⟩ _ =>
      200 * (σ * 2 ^ n * 16) + 80) := by
  sep_enter ⟨σ, n, dir, X, Y⟩ with hws
  sep_apply (show Assn.block pAcc 4 = ⨆ a0 : List ℕ, ⌜a0.length = 4⌝ * Assn.list pAcc a0 from rfl)
  sep_apply (show Assn.block pDelta (σ * 2 ^ n * 16) =
    ⨆ d0 : List ℕ, ⌜d0.length = σ * 2 ^ n * 16⌝ * Assn.list pDelta d0 from rfl)
  sep_words
  have h32_ws : 32 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 32 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have h3_ws : 3 < 2 ^ ws := by wr_omega
  have h4_ws : 4 < 2 ^ ws := by wr_omega
  have h16_ws : 16 < 2 ^ ws := by wr_omega
  have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hpowX_pos : 0 < 2 ^ X.1 := Nat.two_pow_pos X.1
  have hpowY_pos : 0 < 2 ^ Y.1 := Nat.two_pow_pos Y.1
  have hsn_ws : σ * 2 ^ n < 2 ^ ws := by wr_omega
  have htot_ws : σ * 2 ^ n * 16 < 2 ^ ws := by wr_omega
  have hpA_end : pAcc + 4 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpD_end : 0 < σ * 2 ^ n * 16 → pDelta + σ * 2 ^ n * 16 ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- mem[pAcc] := 0
  sep_step -- mem[pAcc + 1] := 0
  sep_step -- mem[pAcc + 2] := 1
  sep_step -- mem[pAcc + 3] := 0
  have ha0_eq : (((a0.set 0 0).set 1 0).set 2 1).set 3 0 = acceptTableList (DTA.childRel σ n dir X Y) := by
    rw [acceptTableList_childRel]
    match a0, h with
    | [x, y, z, u], _ => rfl
  sep_apply (show Assn.list pAcc ((((a0.set 0 0).set 1 0).set 2 1).set 3 0) =
    Assn.list pAcc (acceptTableList (DTA.childRel σ n dir X Y)) from congrArg _ ha0_eq)
  sep_step -- tot := sig * pow2n * 16
  sep_step -- idx := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pAcc, pDelta, σ, 2 ^ n, if dir then 1 else 0, 2 ^ X.1, 2 ^ Y.1, σ * 2 ^ n * 16, st.1,
        st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
        st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2],
      DtaChildInv σ n dir X Y st.1 st.2.1,
      200 * (σ * 2 ^ n * 16 - st.1) + 12,
      [Assn.list pAcc (acceptTableList (DTA.childRel σ n dir X Y)), Assn.list pDelta st.2.1]⟩ : SInv))
    (fun st => σ * 2 ^ n * 16 - st.1)
    from (0, d0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨idx, out, rqr, rt1, rql, rsym, rv, rbx, rby, rst⟩
  · rw [DtaChildInv_def] at hinv
    rcases hinv with ⟨hidx_le, hout_len, hprev⟩
    have hqr_lt : idx % 4 < 4 := Nat.mod_lt _ (by wr_omega)
    have hql_lt : (idx / 4) % 4 < 4 := Nat.mod_lt _ (by wr_omega)
    have hv_lt : ((idx / 4) / 4) % 2 ^ n < 2 ^ n := Nat.mod_lt _ hpow_pos
    have hbx_eq : (((idx / 4) / 4) % 2 ^ n / 2 ^ X.1) % 2 =
        if (((idx / 4) / 4) % 2 ^ n).testBit X.1 = true then 1 else 0 :=
      (testBit_eq_div_mod _ X.1).symm
    have hby_eq : (((idx / 4) / 4) % 2 ^ n / 2 ^ Y.1) % 2 =
        if (((idx / 4) / 4) % 2 ^ n).testBit Y.1 = true then 1 else 0 :=
      (testBit_eq_div_mod _ Y.1).symm
    have hspec := deltaTableList_childRel_getElem σ n dir X Y hcond
    dsimp only at hspec
    sep_step -- qr := idx % 4
    sep_step -- t1 := idx / 4
    sep_step -- ql := t1 % 4
    sep_step -- sym := t1 / 4
    sep_step -- v := sym % pow2n
    sep_step -- bx := (v / pow2X) % 2
    sep_step -- by_ := (v / pow2Y) % 2
    have hbx' : bx = if v.testBit X.1 = true then 1 else 0 := by
      rw [hbx]; exact (testBit_eq_div_mod v X.1).symm
    have hby' : by_ = if v.testBit Y.1 = true then 1 else 0 := by
      rw [hby_]; exact (testBit_eq_div_mod v Y.1).symm
    sep_step from (dir, v.testBit X.1, v.testBit Y.1, ql, idx % 4)
    sep_step -- mem[pDelta + idx] := st
    have hinv' : DtaChildInv σ n dir X Y (idx + 1)
        (out.set idx (DTA.childStep dir (v.testBit X.1) (v.testBit Y.1) ql (idx % 4))) := by
      rw [DtaChildInv_def]; refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
      · rw [List.getElem_set_self, hspec]; simp only [hv, hql, hsym]
    sep_step -- idx := idx + 1
  · rw [DtaChildInv_def] at hinv
    rcases hinv with ⟨hidx_le, hout_len, hprev⟩
    have hidx_eq : idx = σ * 2 ^ n * 16 := by wr_omega
    subst hidx_eq
    have hout_eq : out = deltaTableList (DTA.childRel σ n dir X Y) := by
      apply List.ext_getElem
      · rw [hout_len, length_deltaTableList]; change σ * 2 ^ n * 16 = σ * (2 ^ n * 4 * 4); ring
      · intro i hi1 hi2
        rw [← List.getD_eq_getElem out 0 hi1, ← List.getD_eq_getElem (deltaTableList _) 0 hi2]
        exact hprev i (by wr_omega)
    sep_apply (show Assn.list pDelta out = Assn.list pDelta (deltaTableList (DTA.childRel σ n dir X Y)) from congrArg _ hout_eq)
    sep_step -- return 0

end WramDTAAtoms2

end MinorDecomp.Dyn
