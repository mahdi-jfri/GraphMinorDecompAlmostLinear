module

public import MinorDecomp.Mso.DtaEvalPush
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Combinator Word-RAM steps for the RPN DTA evaluator (`DtaEvalStep`)

Implements `evalNegWram`, `evalAndWram`, `evalProjWram`, and `evalRpnCombWram`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## 5. Combinator steps (`evalNegWram`, `evalAndWram`, `evalProjWram`, `evalRpnCombWram`) -/

/-- Ghost input for combinator steps (no `2 ^ boundVar` in its type). -/
structure CombStepData (k lv le : ℕ) where
  op : ℕ
  slots : List (LiveSlot (treeAlphabetSize k lv le))
  bufs : DtaStkBufs
  bump : ℕ
  maxQ : ℕ
  maxNv : ℕ
  maxDepth : ℕ
  arenaCap : ℕ
  stkOut : DtaStack (treeAlphabetSize k lv le)

/-- Specification shared by `evalNegWram`, `evalAndWram`, `evalProjWram`, and `evalRpnCombWram`
for a predicate `P` on `op`. -/
def combOpSpec (w : ℕ) (P : ℕ → Prop) (extraCost : ℕ) : Spec (Σ k lv le : ℕ, CombStepData k lv le) where
  pre := fun ⟨k, lv, le, d⟩ args =>
    let σ := treeAlphabetSize k lv le
    ⨆ (stkBase : ℕ) (arenaAddr : ℕ) (stAddr : ℕ),
      ⌜args = [σ, stkBase, d.maxDepth, arenaAddr, stAddr, d.op] ∧
        P d.op ∧
        evalRpnStep k lv le ⟨d.op, 0, 0, 0⟩ (d.slots.map LiveSlot.entry) = some d.stkOut ∧
        4 ≤ d.maxQ ∧
        (∀ s ∈ d.slots, s.entry.1 ≤ d.maxNv ∧ s.entry.2.numStates ≤ d.maxQ) ∧
        (∀ e ∈ d.stkOut, e.1 ≤ d.maxNv ∧ e.2.numStates ≤ d.maxQ) ∧
        d.bufs.Ok d.maxDepth d.slots ∧
        StkArenaOk σ arenaAddr d.slots d.bump ∧
        d.bump + dtaMaxCell σ d.maxQ d.maxNv ≤ d.arenaCap ∧
        stkBase + 5 * d.maxDepth < 2 ^ w ∧
        arenaAddr + d.arenaCap < 2 ^ w ∧
        stAddr + 2 < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      dtaStkBufsAssn stkBase d.maxDepth d.bufs *
      stkArenaAssn σ arenaAddr d.slots d.bump *
      Assn.free (arenaAddr + d.bump) (d.arenaCap - d.bump) *
      Assn.list stAddr [d.slots.length, d.bump] *
      $ ((evalStepCost σ d.maxQ d.maxNv - extraCost : ℕ) : ℤ)
  post := fun ⟨k, lv, le, d⟩ args v =>
    let σ := treeAlphabetSize k lv le
    ⨆ (stkBase : ℕ) (arenaAddr : ℕ) (stAddr : ℕ)
      (slots' : List (LiveSlot σ)) (bufs' : DtaStkBufs) (bump' : ℕ),
      ⌜args = [σ, stkBase, d.maxDepth, arenaAddr, stAddr, d.op] ∧
        v = 0 ∧
        slots'.map LiveSlot.entry = d.stkOut ∧
        bufs'.Ok d.maxDepth slots' ∧
        StkArenaOk σ arenaAddr slots' bump' ∧
        bump' ≤ d.bump + dtaMaxCell σ d.maxQ d.maxNv⌝ *
      dtaStkBufsAssn stkBase d.maxDepth bufs' *
      stkArenaAssn σ arenaAddr slots' bump' *
      Assn.free (arenaAddr + bump') (d.arenaCap - bump') *
      Assn.list stAddr [slots'.length, bump']

abbrev evalRpnCombSpec (w : ℕ) := combOpSpec w (fun op => op = 5 ∨ op = 6 ∨ op = 7) 0

/-- Execute `neg` (`op = 5`) in place on the top automaton of the stack. -/
wram_def evalNegWram (negP : ℕ) (sigma, stkBase, maxDepth, arenaAddr, stAddr, op) {
  sp := mem[stAddr + 0]
  top := sp - 1
  V := mem[stkBase + maxDepth + top]
  Q := mem[stkBase + 2 * maxDepth + top]
  ptr := mem[stkBase + 4 * maxDepth + top]
  accAddr := ptr + sigma * (V * Q * Q)
  _u := negP(Q, accAddr)
  return 0
}

theorem evalNegWram_meets {w : ℕ} {p : Program} {f negP : ℕ}
    (hp : p.procs[f]? = some (evalNegWram negP))
    (hneg : Meets w p negP (dtaNegSpec w)) :
    Meets w p f (combOpSpec w (· = 5) 40) := by
  sep_enter ⟨k, lv, le, ⟨op, slots, bufs, bump, maxQ, maxNv, maxDepth, arenaCap, stkOut⟩⟩
    with h5 hstep hQ4 hslots_bd hout_bd hbufs harena hcap_rem hstk_w harena_w hst_w hw100
  dsimp only [combOpSpec] at *
  rcases slots with _ | ⟨⟨⟨nv, A⟩, ptr, deadA⟩, rest⟩
  · simp [evalRpnStep, h5] at hstep
  · have hσ_pos : 0 < treeAlphabetSize k lv le := treeAlphabetSize_pos_eval k lv le
    have hout_eq : stkOut = ⟨nv, A.neg⟩ :: rest.map LiveSlot.entry := by
      simp [evalRpnStep, h5] at hstep; exact hstep.symm
    obtain ⟨_, hv_top, hq_top, _, hptr_top⟩ := dtaStkBufs_top_vals hbufs
    dsimp only at hv_top hq_top hptr_top
    have hstk_len : bufs.nvB.length = maxDepth ∧ bufs.vB.length = maxDepth ∧
        bufs.qB.length = maxDepth ∧ bufs.initB.length = maxDepth ∧ bufs.ptrB.length = maxDepth :=
      ⟨hbufs.nv_len, hbufs.v_len, hbufs.q_len, hbufs.init_len, hbufs.ptr_len⟩
    have hsp_le : rest.length + 1 ≤ maxDepth := hbufs.sp_le
    have hq_le : A.numStates ≤ maxQ := (hslots_bd ⟨⟨nv, A⟩, ptr, deadA⟩ (by simp)).2
    rcases harena with ⟨hptr_ge, hptr_end, hrest_ok⟩
    dsimp only [dtaSize, dtaDeltaLen] at hptr_ge hptr_end
    have hdl_w : treeAlphabetSize k lv le * (2 ^ nv * A.numStates * A.numStates) < 2 ^ w := by wr_omega
    have hvqq_w : 2 ^ nv * A.numStates * A.numStates < 2 ^ w := by
      have := Nat.le_mul_of_pos_left (2 ^ nv * A.numStates * A.numStates) hσ_pos; wr_omega
    have hvq_w : 2 ^ nv * A.numStates < 2 ^ w := by
      have := Nat.le_mul_of_pos_right (2 ^ nv * A.numStates) A.init.pos; wr_omega
    have hacc_w : ptr + treeAlphabetSize k lv le * (2 ^ nv * A.numStates * A.numStates) + A.numStates < 2 ^ w := by wr_omega
    sep_apply unpack_dtaStkBufs stkBase maxDepth bufs
    sep_apply (show stkArenaAssn (treeAlphabetSize k lv le) arenaAddr (⟨⟨nv, A⟩, ptr, deadA⟩ :: rest) bump ≤
        stkArenaAssn (treeAlphabetSize k lv le) arenaAddr rest (ptr - arenaAddr) *
        Assn.list ptr (deltaTableList A) *
        Assn.list (ptr + treeAlphabetSize k lv le * (2 ^ nv * A.numStates * A.numStates)) (acceptTableList A) *
        Assn.block (ptr + dtaSize (treeAlphabetSize k lv le) ⟨nv, A⟩) deadA * Assn.gc by
      simp only [stkArenaAssn, dtaSlotAssn, dtaDeltaLen]
      exact (Assn.le_mul_gc _).trans (le_of_eq (by ac_rfl)))
    sep_words
    sep_step; simp only [List.getElem_cons_zero] at hsp; subst sp
    sep_step; have htop_eq : top = rest.length := by wr_omega
    clear htop; subst htop_eq
    sep_step; rw [hv_top] at hV; subst V
    sep_step; rw [hq_top] at hQ; subst Q
    sep_step; rw [hptr_top] at hptr_1; subst ptr_1
    sep_step; subst accAddr
    sep_step from ⟨treeAlphabetSize k lv le, nv, A⟩
    let s' : LiveSlot (treeAlphabetSize k lv le) := ⟨⟨nv, A.neg⟩, ptr, deadA⟩
    have hok_bufs' : bufs.Ok maxDepth (s' :: rest) :=
      ⟨hbufs.nv_len, hbufs.v_len, hbufs.q_len, hbufs.init_len, hbufs.ptr_len, hbufs.sp_le,
        by simpa [s', DTA.neg, List.reverse_cons] using hbufs.nv_take,
        by simpa [s', DTA.neg, List.reverse_cons] using hbufs.v_take,
        by simpa [s', DTA.neg, List.reverse_cons] using hbufs.q_take,
        by simpa [s', DTA.neg, List.reverse_cons] using hbufs.init_take,
        by simpa [s', DTA.neg, List.reverse_cons] using hbufs.ptr_take⟩
    have hok_arena' : StkArenaOk (treeAlphabetSize k lv le) arenaAddr (s' :: rest) bump :=
      ⟨hptr_ge, by simpa [s', dtaSize, dtaDeltaLen, DTA.neg] using hptr_end, hrest_ok⟩
    sep_apply pack_dtaStkBufs stkBase maxDepth bufs
    sep_apply (show stkArenaAssn (treeAlphabetSize k lv le) arenaAddr rest (ptr - arenaAddr) *
        Assn.list ptr (deltaTableList A) *
        Assn.list (ptr + treeAlphabetSize k lv le * (2 ^ nv * A.numStates * A.numStates)) (acceptTableList A.neg) *
        Assn.block (ptr + dtaSize (treeAlphabetSize k lv le) ⟨nv, A⟩) deadA ≤
        stkArenaAssn (treeAlphabetSize k lv le) arenaAddr (s' :: rest) bump * Assn.gc by
      simp only [stkArenaAssn, dtaSlotAssn, dtaDeltaLen, dtaSize, s', DTA.neg]
      exact (Assn.le_mul_gc _).trans (le_of_eq (by ac_rfl)))
    sep_run
    · have h1 : 40 * A.numStates ≤ (70 * maxQ + 200) * maxQ := by
        have hq : 40 * A.numStates ≤ 40 * maxQ := Nat.mul_le_mul_left 40 hq_le
        have hq2 : 40 * maxQ ≤ (70 * maxQ + 200) * maxQ := Nat.mul_le_mul_right maxQ (by wr_omega)
        wr_omega
      unfold evalStepCost; wr_omega
    · simp [s', hout_eq]

/-- Execute `and` (`op = 6`) popping `B` and `A` and pushing `A.and B` at `arenaAddr + bump`. -/
wram_def evalAndWram (andP : ℕ) (sigma, stkBase, maxDepth, arenaAddr, stAddr, op) {
  sp := mem[stAddr + 0]
  bump := mem[stAddr + 1]
  iB := sp - 1
  iA := sp - 2
  V := mem[stkBase + maxDepth + iA]
  qA := mem[stkBase + 2 * maxDepth + iA]
  initA := mem[stkBase + 3 * maxDepth + iA]
  ptrA := mem[stkBase + 4 * maxDepth + iA]
  qB := mem[stkBase + 2 * maxDepth + iB]
  initB := mem[stkBase + 3 * maxDepth + iB]
  ptrB := mem[stkBase + 4 * maxDepth + iB]
  accA := ptrA + sigma * (V * qA * qA)
  accB := ptrB + sigma * (V * qB * qB)
  out := arenaAddr + bump
  _u := andP(sigma, V, qA, qB, ptrA, accA, ptrB, accB, out)
  Q := qA * qB
  initQ := initA * qB + initB
  sz := sigma * (V * Q * Q) + Q
  mem[stkBase + 2 * maxDepth + iA] := Q
  mem[stkBase + 3 * maxDepth + iA] := initQ
  mem[stkBase + 4 * maxDepth + iA] := out
  mem[stAddr + 0] := sp - 1
  mem[stAddr + 1] := bump + sz
  return 0
}

private theorem repack_pop2 {σ arenaAddr ptrA ptrB deadA deadB bump : ℕ}
    {rest : List (LiveSlot σ)} {eA eB eNew : DtaEntry σ} {dlA dlB dlN : ℕ}
    (hA : dtaDeltaLen σ eA = dlA) (hB : dtaDeltaLen σ eB = dlB) (hN : dtaDeltaLen σ eNew = dlN)
    (hok : StkArenaOk σ arenaAddr (⟨eB, ptrB, deadB⟩ :: ⟨eA, ptrA, deadA⟩ :: rest) bump) :
    stkArenaAssn σ arenaAddr rest (ptrA - arenaAddr) *
    Assn.list ptrA (deltaTableList eA.2) *
    Assn.list (ptrA + dlA) (acceptTableList eA.2) *
    Assn.block (ptrA + dtaSize σ eA) deadA *
    Assn.list ptrB (deltaTableList eB.2) *
    Assn.list (ptrB + dlB) (acceptTableList eB.2) *
    Assn.block (ptrB + dtaSize σ eB) deadB *
    Assn.list (arenaAddr + bump) (deltaTableList eNew.2) *
    Assn.list (arenaAddr + bump + dlN) (acceptTableList eNew.2) ≤
      stkArenaAssn σ arenaAddr
        (⟨eNew, arenaAddr + bump, 0⟩ :: absorbDead rest (dtaSize σ eA + deadA + dtaSize σ eB + deadB))
        (bump + dtaSize σ eNew) * Assn.gc := by
  subst hA; subst hB; subst hN
  have h := stkArenaAssn_pop2_push hok eNew
  dsimp only [dtaSlotAssn] at h
  exact le_trans (le_of_eq (by ac_rfl)) h

private theorem repack_pop1 {σ arenaAddr ptrA deadA bump : ℕ}
    {rest : List (LiveSlot σ)} {eA eNew : DtaEntry σ} {dlA dlN : ℕ}
    (hA : dtaDeltaLen σ eA = dlA) (hN : dtaDeltaLen σ eNew = dlN)
    (hok : StkArenaOk σ arenaAddr (⟨eA, ptrA, deadA⟩ :: rest) bump) :
    stkArenaAssn σ arenaAddr rest (ptrA - arenaAddr) *
    Assn.list ptrA (deltaTableList eA.2) *
    Assn.list (ptrA + dlA) (acceptTableList eA.2) *
    Assn.block (ptrA + dtaSize σ eA) deadA *
    Assn.list (arenaAddr + bump) (deltaTableList eNew.2) *
    Assn.list (arenaAddr + bump + dlN) (acceptTableList eNew.2) ≤
      stkArenaAssn σ arenaAddr
        (⟨eNew, arenaAddr + bump, 0⟩ :: absorbDead rest (dtaSize σ eA + deadA))
        (bump + dtaSize σ eNew) * Assn.gc := by
  subst hA; subst hN
  have h := stkArenaAssn_pop1_push hok eNew
  dsimp only [dtaSlotAssn] at h
  exact le_trans (le_of_eq (by ac_rfl)) h

set_option maxHeartbeats 600000 in
theorem evalAndWram_meets {w : ℕ} {p : Program} {f andP : ℕ}
    (hp : p.procs[f]? = some (evalAndWram andP))
    (hand : Meets w p andP (dtaAndSpec w)) :
    Meets w p f (combOpSpec w (· = 6) 40) := by
  sep_enter ⟨k, lv, le, ⟨op, slots, bufs, bump, maxQ, maxNv, maxDepth, arenaCap, stkOut⟩⟩
    with h6 hstep hQ4 hslots_bd hout_bd hbufs harena hcap_rem hstk_w harena_w hst_w hw100
  dsimp only [combOpSpec] at *
  rcases slots with _ | ⟨⟨⟨nvB, B⟩, ptrB, deadB⟩, _ | ⟨⟨⟨nvA, A⟩, ptrA, deadA⟩, rest⟩⟩
  · simp [evalRpnStep, h6] at hstep
  · simp [evalRpnStep, h6] at hstep
  · have hσ_pos : 0 < treeAlphabetSize k lv le := treeAlphabetSize_pos_eval k lv le
    have hnv_eq : nvA = nvB := by
      simp only [evalRpnStep, h6, List.map_cons] at hstep
      split_ifs at hstep with h
      exact h
    subst hnv_eq
    have hout_eq : stkOut = ⟨nvA, A.and B⟩ :: rest.map LiveSlot.entry := by
      simp [evalRpnStep, h6] at hstep; exact hstep.symm
    obtain ⟨_, _, hqB_top, hinitB_top, hptrB_top⟩ := dtaStkBufs_top_vals hbufs
    simp only [List.length_cons] at hqB_top hinitB_top hptrB_top
    have hbufsA := dtaStkBufs_ok_pop hbufs
    obtain ⟨_, hvA_top, hqA_top, hinitA_top, hptrA_top⟩ := dtaStkBufs_top_vals hbufsA
    dsimp only at hvA_top hqA_top hinitA_top hptrA_top
    have hstk_len : bufs.nvB.length = maxDepth ∧ bufs.vB.length = maxDepth ∧
        bufs.qB.length = maxDepth ∧ bufs.initB.length = maxDepth ∧ bufs.ptrB.length = maxDepth :=
      ⟨hbufs.nv_len, hbufs.v_len, hbufs.q_len, hbufs.init_len, hbufs.ptr_len⟩
    have hsp_le : rest.length + 2 ≤ maxDepth := hbufs.sp_le
    have hnv_le : nvA ≤ maxNv := (hslots_bd ⟨⟨nvA, B⟩, ptrB, deadB⟩ (by simp)).1
    have hqAB_le : A.numStates * B.numStates ≤ maxQ := (hout_bd ⟨nvA, A.and B⟩ (by rw [hout_eq]; simp)).2
    have hszAB_le : dtaSize (treeAlphabetSize k lv le) ⟨nvA, A.and B⟩ ≤
        dtaMaxCell (treeAlphabetSize k lv le) maxQ maxNv :=
      dtaSize_le_maxCell ⟨nvA, A.and B⟩ hnv_le hqAB_le
    have harena_orig := harena
    rcases harena with ⟨hptrB_ge, hptrB_end, hptrA_ge, hptrA_end, hrest_ok⟩
    dsimp only [dtaSize, dtaDeltaLen] at hptrB_ge hptrB_end hptrA_ge hptrA_end
    have hdlA_w : treeAlphabetSize k lv le * (2 ^ nvA * A.numStates * A.numStates) < 2 ^ w := by wr_omega
    have hdlB_w : treeAlphabetSize k lv le * (2 ^ nvA * B.numStates * B.numStates) < 2 ^ w := by wr_omega
    have haccA_w : ptrA + treeAlphabetSize k lv le * (2 ^ nvA * A.numStates * A.numStates) + A.numStates < 2 ^ w := by wr_omega
    have haccB_w : ptrB + treeAlphabetSize k lv le * (2 ^ nvA * B.numStates * B.numStates) + B.numStates < 2 ^ w := by wr_omega
    have hdlAB_le : treeAlphabetSize k lv le * (2 ^ nvA * (A.numStates * B.numStates) * (A.numStates * B.numStates)) ≤
        treeAlphabetSize k lv le * (2 ^ maxNv * maxQ * maxQ) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by wr_omega) hnv_le) hqAB_le) hqAB_le)
    have hszAB_def : dtaSize (treeAlphabetSize k lv le) ⟨nvA, A.and B⟩ =
        treeAlphabetSize k lv le * (2 ^ nvA * (A.numStates * B.numStates) * (A.numStates * B.numStates)) + A.numStates * B.numStates := rfl
    have hdlAB_w : treeAlphabetSize k lv le * (2 ^ nvA * (A.numStates * B.numStates) * (A.numStates * B.numStates)) < 2 ^ w := by
      have : treeAlphabetSize k lv le * (2 ^ nvA * (A.numStates * B.numStates) * (A.numStates * B.numStates)) ≤
          dtaSize (treeAlphabetSize k lv le) ⟨nvA, A.and B⟩ := by rw [hszAB_def]; exact Nat.le_add_right _ _
      wr_omega
    have hvqqA_w : 2 ^ nvA * A.numStates * A.numStates < 2 ^ w := by
      have := Nat.le_mul_of_pos_left (2 ^ nvA * A.numStates * A.numStates) hσ_pos; wr_omega
    have hvqA_w : 2 ^ nvA * A.numStates < 2 ^ w := by
      have := Nat.le_mul_of_pos_right (2 ^ nvA * A.numStates) A.init.pos; wr_omega
    have hvqqB_w : 2 ^ nvA * B.numStates * B.numStates < 2 ^ w := by
      have := Nat.le_mul_of_pos_left (2 ^ nvA * B.numStates * B.numStates) hσ_pos; wr_omega
    have hvqB_w : 2 ^ nvA * B.numStates < 2 ^ w := by
      have := Nat.le_mul_of_pos_right (2 ^ nvA * B.numStates) B.init.pos; wr_omega
    have hvqqAB_w : 2 ^ nvA * (A.numStates * B.numStates) * (A.numStates * B.numStates) < 2 ^ w := by
      have := Nat.le_mul_of_pos_left (2 ^ nvA * (A.numStates * B.numStates) * (A.numStates * B.numStates)) hσ_pos; wr_omega
    have hvqAB_w : 2 ^ nvA * (A.numStates * B.numStates) < 2 ^ w := by
      have := Nat.le_mul_of_pos_right (2 ^ nvA * (A.numStates * B.numStates)) (Nat.mul_pos A.init.pos B.init.pos); wr_omega
    have hinitAB_lt : A.init.1 * B.numStates + B.init.1 < A.numStates * B.numStates :=
      (DTA.pairFin A.init B.init).2
    have hfree_split :
        Assn.free (arenaAddr + bump) (arenaCap - bump) ≤
          Assn.free (arenaAddr + bump) (dtaSize (treeAlphabetSize k lv le) ⟨nvA, A.and B⟩) *
          Assn.free (arenaAddr + (bump + dtaSize (treeAlphabetSize k lv le) ⟨nvA, A.and B⟩))
            (arenaCap - (bump + dtaSize (treeAlphabetSize k lv le) ⟨nvA, A.and B⟩)) * Assn.gc := by
      simpa only [Nat.add_assoc, Nat.sub_sub] using
        free_arena_split (arenaAddr + bump) (dtaSize (treeAlphabetSize k lv le) ⟨nvA, A.and B⟩) (arenaCap - bump) (by wr_omega)
    sep_apply unpack_dtaStkBufs stkBase maxDepth bufs
    sep_apply (show stkArenaAssn (treeAlphabetSize k lv le) arenaAddr
          (⟨⟨nvA, B⟩, ptrB, deadB⟩ :: ⟨⟨nvA, A⟩, ptrA, deadA⟩ :: rest) bump ≤
        stkArenaAssn (treeAlphabetSize k lv le) arenaAddr rest (ptrA - arenaAddr) *
        Assn.list ptrA (deltaTableList A) *
        Assn.list (ptrA + treeAlphabetSize k lv le * (2 ^ nvA * A.numStates * A.numStates)) (acceptTableList A) *
        Assn.block (ptrA + dtaSize (treeAlphabetSize k lv le) ⟨nvA, A⟩) deadA *
        Assn.list ptrB (deltaTableList B) *
        Assn.list (ptrB + treeAlphabetSize k lv le * (2 ^ nvA * B.numStates * B.numStates)) (acceptTableList B) *
        Assn.block (ptrB + dtaSize (treeAlphabetSize k lv le) ⟨nvA, B⟩) deadB * Assn.gc by
      simp only [stkArenaAssn, dtaSlotAssn, dtaDeltaLen]
      exact (Assn.le_mul_gc _).trans (le_of_eq (by ac_rfl)))
    sep_words
    sep_apply hfree_split
    rw [hszAB_def]
    sep_step; simp only [List.getElem_cons_zero] at hsp; subst sp
    sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hbump_1; subst bump_1
    sep_step; have hiB_eq : iB = rest.length + 1 := by wr_omega
    clear hiB; subst hiB_eq
    sep_step; have hiA_eq : iA = rest.length := by wr_omega
    clear hiA; subst hiA_eq
    sep_step; rw [hvA_top (by wr_omega)] at hV; subst V
    sep_step; rw [hqA_top (by wr_omega)] at hqA; subst qA
    sep_step; rw [hinitA_top (by wr_omega)] at hinitA; subst initA
    sep_step; rw [hptrA_top (by wr_omega)] at hptrA_1; subst ptrA_1
    sep_step; rw [hqB_top (by wr_omega)] at hqB; subst qB
    sep_step; rw [hinitB_top (by wr_omega)] at hinitB; subst initB
    sep_step; rw [hptrB_top (by wr_omega)] at hptrB_1; subst ptrB_1
    sep_step; try subst accA
    sep_step; try subst accB
    sep_step -- out
    sep_step from ⟨treeAlphabetSize k lv le, nvA, A, B⟩
    let rest' := absorbDead rest (dtaSize (treeAlphabetSize k lv le) ⟨nvA, A⟩ + deadA + dtaSize (treeAlphabetSize k lv le) ⟨nvA, B⟩ + deadB)
    let slots' : List (LiveSlot (treeAlphabetSize k lv le)) := ⟨⟨nvA, A.and B⟩, arenaAddr + bump, 0⟩ :: rest'
    have hpop2_ok := stkArenaOk_pop2_push harena_orig ⟨nvA, A.and B⟩
    have hqAB_eq : (A.and B).numStates = A.numStates * B.numStates := rfl
    sep_apply repack_pop2 (eA := ⟨nvA, A⟩) (eB := ⟨nvA, B⟩) (eNew := ⟨nvA, A.and B⟩)
      (dlA := treeAlphabetSize k lv le * (2 ^ nvA * A.numStates * A.numStates))
      (dlB := treeAlphabetSize k lv le * (2 ^ nvA * B.numStates * B.numStates))
      (dlN := treeAlphabetSize k lv le * (2 ^ nvA * (A.numStates * B.numStates) * (A.numStates * B.numStates)))
      rfl rfl rfl harena_orig
    clear harena_orig hdlA_w hdlB_w hvqqA_w hvqA_w hvqqB_w hvqB_w hvA_top hqA_top hinitA_top hptrA_top hqB_top hinitB_top hptrB_top
    sep_step; subst Q
    sep_step; subst initQ
    sep_step; try subst sz
    sep_step; sep_step; sep_step; sep_step; sep_step
    have hbufs_rest' : bufs.Ok maxDepth rest' :=
      dtaStkBufs_ok_absorbDead (dtaStkBufs_ok_pop hbufsA)
    have hbufs_ok' :
        (⟨bufs.nvB, bufs.vB,
          bufs.qB.set rest.length (A.numStates * B.numStates),
          bufs.initB.set rest.length (A.init.1 * B.numStates + B.init.1),
          bufs.ptrB.set rest.length (arenaAddr + bump)⟩ : DtaStkBufs).Ok maxDepth slots' := by
      have hrl : rest'.length = rest.length := absorbDead_length _ _
      have hrev_nv : (rest'.reverse.map fun s => s.entry.1) = rest.reverse.map fun s => s.entry.1 := by
        have := hbufs_rest'.nv_take; rw [hrl] at this
        rw [← this, (dtaStkBufs_ok_pop hbufsA).nv_take]
      have hrev_v : (rest'.reverse.map fun s => 2 ^ s.entry.1) = rest.reverse.map fun s => 2 ^ s.entry.1 := by
        have := hbufs_rest'.v_take; rw [hrl] at this
        rw [← this, (dtaStkBufs_ok_pop hbufsA).v_take]
      refine ⟨hbufs.nv_len, hbufs.v_len, by simp [hbufs.q_len], by simp [hbufs.init_len], by simp [hbufs.ptr_len],
        by simp [slots', hrl]; wr_omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [slots', List.length_cons, hrl, List.reverse_cons, List.map_append, List.map_singleton, hrev_nv]
        simpa [List.reverse_cons] using hbufsA.nv_take
      · simp only [slots', List.length_cons, hrl, List.reverse_cons, List.map_append, List.map_singleton, hrev_v]
        simpa [List.reverse_cons] using hbufsA.v_take
      · simp only [slots', List.length_cons, hrl, List.reverse_cons, List.map_append, List.map_singleton, hqAB_eq]
        have hrlq : (rest'.reverse.map fun s => s.entry.2.numStates).length = rest.length := by simp [hrl]
        simpa only [hrlq] using dtaStkBufs_list_take_set (buf := bufs.qB)
          (xs := rest'.reverse.map fun s => s.entry.2.numStates) (val := A.numStates * B.numStates)
          (by rw [hrlq, ← hrl]; exact hbufs_rest'.q_take) (by rw [hrlq, hbufs.q_len]; wr_omega)
      · simp only [slots', List.length_cons, hrl, List.reverse_cons, List.map_append, List.map_singleton]
        have hinit_val : (A.and B).init.1 = A.init.1 * B.numStates + B.init.1 := rfl
        rw [hinit_val]
        have hrli : (rest'.reverse.map fun s => s.entry.2.init.1).length = rest.length := by simp [hrl]
        simpa only [hrli] using dtaStkBufs_list_take_set (buf := bufs.initB)
          (xs := rest'.reverse.map fun s => s.entry.2.init.1) (val := A.init.1 * B.numStates + B.init.1)
          (by rw [hrli, ← hrl]; exact hbufs_rest'.init_take) (by rw [hrli, hbufs.init_len]; wr_omega)
      · simp only [slots', List.length_cons, hrl, List.reverse_cons, List.map_append, List.map_singleton]
        have hrlp : (rest'.reverse.map fun s => s.ptr).length = rest.length := by simp [hrl]
        simpa only [hrlp] using dtaStkBufs_list_take_set (buf := bufs.ptrB)
          (xs := rest'.reverse.map fun s => s.ptr) (val := arenaAddr + bump)
          (by rw [hrlp, ← hrl]; exact hbufs_rest'.ptr_take) (by rw [hrlp, hbufs.ptr_len]; wr_omega)
    let bufs' : DtaStkBufs :=
      ⟨bufs.nvB, bufs.vB,
       bufs.qB.set rest.length (A.numStates * B.numStates),
       bufs.initB.set rest.length (A.init.1 * B.numStates + B.init.1),
       bufs.ptrB.set rest.length (arenaAddr + bump)⟩
    sep_apply pack_dtaStkBufs stkBase maxDepth bufs'
    rw [← hszAB_def]
    sep_run
    · simp [absorbDead_length]
    · have h1 : 300 * (treeAlphabetSize k lv le * (2 ^ nvA * (A.numStates * B.numStates) * (A.numStates * B.numStates))) ≤
          (150 * (maxQ * maxQ) + 320) * (treeAlphabetSize k lv le * (2 ^ maxNv * maxQ * maxQ)) :=
        Nat.mul_le_mul (by wr_omega) hdlAB_le
      have h2 : 100 * (A.numStates * B.numStates) ≤ (70 * maxQ + 200) * maxQ :=
        le_trans (Nat.mul_le_mul_left 100 hqAB_le) (Nat.mul_le_mul_right maxQ (by wr_omega))
      unfold evalStepCost; wr_omega
    · simp [absorbDead_map_entry, hout_eq]

/-- Execute `project` (`op = 7`) popping `A` and pushing `A.project` at `arenaAddr + bump`. -/
wram_def evalProjWram (pow2P projP : ℕ) (sigma, stkBase, maxDepth, arenaAddr, stAddr, op) {
  sp := mem[stAddr + 0]
  bump := mem[stAddr + 1]
  top := sp - 1
  nvA := mem[stkBase + top]
  VA := mem[stkBase + maxDepth + top]
  qA := mem[stkBase + 2 * maxDepth + top]
  initA := mem[stkBase + 3 * maxDepth + top]
  ptrA := mem[stkBase + 4 * maxDepth + top]
  nvP := nvA - 1
  VP := VA / 2
  qP := pow2P(qA)
  initP := pow2P(initA)
  accA := ptrA + sigma * (VA * qA * qA)
  out := arenaAddr + bump
  _u := projP(sigma, VP, qA, qP, ptrA, accA, out)
  sz := sigma * (VP * qP * qP) + qP
  mem[stkBase + top] := nvP
  mem[stkBase + maxDepth + top] := VP
  mem[stkBase + 2 * maxDepth + top] := qP
  mem[stkBase + 3 * maxDepth + top] := initP
  mem[stkBase + 4 * maxDepth + top] := out
  mem[stAddr + 1] := bump + sz
  return 0
}

set_option maxHeartbeats 400000 in
theorem evalProjWram_meets {w : ℕ} {p : Program} {f pow2P projP : ℕ}
    (hp : p.procs[f]? = some (evalProjWram pow2P projP))
    (hpow2 : Meets w p pow2P (pow2Spec w))
    (hproj : Meets w p projP (dtaProjectSpec w)) :
    Meets w p f (combOpSpec w (· = 7) 40) := by
  sep_enter ⟨k, lv, le, ⟨op, slots, bufs, bump, maxQ, maxNv, maxDepth, arenaCap, stkOut⟩⟩
    with h7 hstep hQ4 hslots_bd hout_bd hbufs harena hcap_rem hstk_w harena_w hst_w hw100
  dsimp only [combOpSpec] at *
  rcases slots with _ | ⟨⟨⟨nvA, A⟩, ptrA, deadA⟩, rest⟩
  · simp [evalRpnStep, h7] at hstep
  · rcases nvA with _ | nv
    · simp [evalRpnStep, h7] at hstep
    · have hσ_pos : 0 < treeAlphabetSize k lv le := treeAlphabetSize_pos_eval k lv le
      have hout_eq : stkOut = ⟨nv, A.project⟩ :: rest.map LiveSlot.entry := by
        simp [evalRpnStep, h7] at hstep; exact hstep.symm
      obtain ⟨hnv_top, hv_top, hq_top, hinit_top, hptr_top⟩ := dtaStkBufs_top_vals hbufs
      dsimp only at hnv_top hv_top hq_top hinit_top hptr_top
      have hstk_len : bufs.nvB.length = maxDepth ∧ bufs.vB.length = maxDepth ∧
          bufs.qB.length = maxDepth ∧ bufs.initB.length = maxDepth ∧ bufs.ptrB.length = maxDepth :=
        ⟨hbufs.nv_len, hbufs.v_len, hbufs.q_len, hbufs.init_len, hbufs.ptr_len⟩
      have hsp_le : rest.length + 1 ≤ maxDepth := hbufs.sp_le
      have hnv_le : nv + 1 ≤ maxNv := (hslots_bd ⟨⟨nv + 1, A⟩, ptrA, deadA⟩ (by simp)).1
      have hqA_le : A.numStates ≤ maxQ := (hslots_bd ⟨⟨nv + 1, A⟩, ptrA, deadA⟩ (by simp)).2
      have hqP_le : 2 ^ A.numStates ≤ maxQ := (hout_bd ⟨nv, A.project⟩ (by rw [hout_eq]; simp)).2
      have hszP_le : dtaSize (treeAlphabetSize k lv le) ⟨nv, A.project⟩ ≤
          dtaMaxCell (treeAlphabetSize k lv le) maxQ maxNv :=
        dtaSize_le_maxCell ⟨nv, A.project⟩ (show nv ≤ maxNv by wr_omega) hqP_le
      have harena_orig := harena
      rcases harena with ⟨hptrA_ge, hptrA_end, hrest_ok⟩
      dsimp only [dtaSize, dtaDeltaLen] at hptrA_ge hptrA_end
      have h2nv_div : 2 ^ (nv + 1) / 2 = 2 ^ nv := by
        rw [Nat.pow_succ]; exact Nat.mul_div_cancel _ (by wr_omega)
      have h2qA_w : 2 ^ A.numStates < 2 ^ w := by
        have : 2 ^ A.numStates ≤ dtaMaxCell (treeAlphabetSize k lv le) maxQ maxNv := by unfold dtaMaxCell; wr_omega
        wr_omega
      have h2init_w : 2 ^ A.init.1 < 2 ^ w :=
        lt_of_lt_of_le (Nat.pow_lt_pow_right (by wr_omega) A.init.2) (le_of_lt h2qA_w)
      have hdlA_w : treeAlphabetSize k lv le * (2 ^ (nv + 1) * A.numStates * A.numStates) < 2 ^ w := by wr_omega
      have hvqqA_w : 2 ^ (nv + 1) * A.numStates * A.numStates < 2 ^ w := by
        have := Nat.le_mul_of_pos_left (2 ^ (nv + 1) * A.numStates * A.numStates) hσ_pos; wr_omega
      have hvqA_w : 2 ^ (nv + 1) * A.numStates < 2 ^ w := by
        have := Nat.le_mul_of_pos_right (2 ^ (nv + 1) * A.numStates) A.init.pos; wr_omega
      have hdlP_le : treeAlphabetSize k lv le * (2 ^ nv * 2 ^ A.numStates * 2 ^ A.numStates) ≤
          treeAlphabetSize k lv le * (2 ^ maxNv * maxQ * maxQ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)) hqP_le) hqP_le)
      have hszP_def : dtaSize (treeAlphabetSize k lv le) ⟨nv, A.project⟩ =
          treeAlphabetSize k lv le * (2 ^ nv * 2 ^ A.numStates * 2 ^ A.numStates) + 2 ^ A.numStates := rfl
      have hdlP_w : treeAlphabetSize k lv le * (2 ^ nv * 2 ^ A.numStates * 2 ^ A.numStates) < 2 ^ w := by
        have : treeAlphabetSize k lv le * (2 ^ nv * 2 ^ A.numStates * 2 ^ A.numStates) ≤
            dtaSize (treeAlphabetSize k lv le) ⟨nv, A.project⟩ := by rw [hszP_def]; exact Nat.le_add_right _ _
        wr_omega
      have hvqqP_w : 2 ^ nv * 2 ^ A.numStates * 2 ^ A.numStates < 2 ^ w := by
        have := Nat.le_mul_of_pos_left (2 ^ nv * 2 ^ A.numStates * 2 ^ A.numStates) hσ_pos; wr_omega
      have hvqP_w : 2 ^ nv * 2 ^ A.numStates < 2 ^ w := by
        have := Nat.le_mul_of_pos_right (2 ^ nv * 2 ^ A.numStates) (Nat.two_pow_pos A.numStates); wr_omega
      have hfree_split :
          Assn.free (arenaAddr + bump) (arenaCap - bump) ≤
            Assn.free (arenaAddr + bump) (dtaSize (treeAlphabetSize k lv le) ⟨nv, A.project⟩) *
            Assn.free (arenaAddr + (bump + dtaSize (treeAlphabetSize k lv le) ⟨nv, A.project⟩))
              (arenaCap - (bump + dtaSize (treeAlphabetSize k lv le) ⟨nv, A.project⟩)) * Assn.gc := by
        simpa only [Nat.add_assoc, Nat.sub_sub] using
          free_arena_split (arenaAddr + bump) (dtaSize (treeAlphabetSize k lv le) ⟨nv, A.project⟩) (arenaCap - bump) (by wr_omega)
      sep_apply unpack_dtaStkBufs stkBase maxDepth bufs
      sep_apply (show stkArenaAssn (treeAlphabetSize k lv le) arenaAddr
            (⟨⟨nv + 1, A⟩, ptrA, deadA⟩ :: rest) bump ≤
          stkArenaAssn (treeAlphabetSize k lv le) arenaAddr rest (ptrA - arenaAddr) *
          Assn.list ptrA (deltaTableList A) *
          Assn.list (ptrA + treeAlphabetSize k lv le * (2 ^ (nv + 1) * A.numStates * A.numStates)) (acceptTableList A) *
          Assn.block (ptrA + dtaSize (treeAlphabetSize k lv le) ⟨nv + 1, A⟩) deadA * Assn.gc by
        simp only [stkArenaAssn, dtaSlotAssn, dtaDeltaLen]
        exact (Assn.le_mul_gc _).trans (le_of_eq (by ac_rfl)))
      sep_words
      sep_apply hfree_split
      rw [hszP_def]
      sep_step; simp only [List.getElem_cons_zero] at hsp; subst sp
      sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hbump_1; subst bump_1
      sep_step; have htop_eq : top = rest.length := by wr_omega
      clear htop; subst htop_eq
      sep_step; rw [hnv_top] at hnvA; subst nvA
      sep_step; rw [hv_top] at hVA; subst VA
      sep_step; rw [hq_top] at hqA; subst qA
      sep_step; rw [hinit_top] at hinitA; subst initA
      sep_step; rw [hptr_top] at hptrA_1; subst ptrA_1
      sep_step -- nvP := nv + 1 - 1
      sep_step; try (rw [h2nv_div] at hVP; subst VP)
      sep_step from A.numStates -- qP
      try subst qP
      sep_step from A.init.1 -- initP
      try subst initP
      sep_step; try subst accA
      sep_step -- out
      sep_step from ⟨treeAlphabetSize k lv le, nv, A⟩
      let rest' := absorbDead rest (dtaSize (treeAlphabetSize k lv le) ⟨nv + 1, A⟩ + deadA)
      let slots' : List (LiveSlot (treeAlphabetSize k lv le)) := ⟨⟨nv, A.project⟩, arenaAddr + bump, 0⟩ :: rest'
      have hpop1_ok := stkArenaOk_pop1_push harena_orig ⟨nv, A.project⟩
      have hqP_eq : A.project.numStates = 2 ^ A.numStates := rfl
      sep_apply repack_pop1 (eA := ⟨nv + 1, A⟩) (eNew := ⟨nv, A.project⟩)
        (dlA := treeAlphabetSize k lv le * (2 ^ (nv + 1) * A.numStates * A.numStates))
        (dlN := treeAlphabetSize k lv le * (2 ^ nv * 2 ^ A.numStates * 2 ^ A.numStates))
        rfl rfl harena_orig
      sep_step; try subst sz
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      have hbufs_rest' : bufs.Ok maxDepth rest' :=
        dtaStkBufs_ok_absorbDead (dtaStkBufs_ok_pop hbufs)
      have hbufs_ok' :
          (⟨bufs.nvB.set rest.length nv,
            bufs.vB.set rest.length (2 ^ nv),
            bufs.qB.set rest.length (2 ^ A.numStates),
            bufs.initB.set rest.length (2 ^ A.init.1),
            bufs.ptrB.set rest.length (arenaAddr + bump)⟩ : DtaStkBufs).Ok maxDepth slots' := by
        have hrl : rest'.length = rest.length := absorbDead_length _ _
        have hinit_eq : A.project.init.1 = 2 ^ A.init.1 := project_init_val A
        have hp := dtaStkBufs_ok_push hbufs_rest' (by rw [hrl]; wr_omega) ⟨⟨nv, A.project⟩, arenaAddr + bump, 0⟩
        simpa only [slots', hrl, hinit_eq, hqP_eq] using hp
      let bufs' : DtaStkBufs :=
        ⟨bufs.nvB.set rest.length nv,
         bufs.vB.set rest.length (2 ^ nv),
         bufs.qB.set rest.length (2 ^ A.numStates),
         bufs.initB.set rest.length (2 ^ A.init.1),
         bufs.ptrB.set rest.length (arenaAddr + bump)⟩
      sep_apply pack_dtaStkBufs stkBase maxDepth bufs'
      rw [← hszP_def]
      sep_run
      · simp [absorbDead_length]
      · have hinit_le : A.init.1 ≤ maxQ := le_trans (le_of_lt A.init.2) hqA_le
        have hq2_le : A.numStates * A.numStates ≤ maxQ * maxQ := Nat.mul_le_mul hqA_le hqA_le
        have h1 : (150 * (A.numStates * A.numStates) + 220) *
              (treeAlphabetSize k lv le * (2 ^ nv * 2 ^ A.numStates * 2 ^ A.numStates)) ≤
            (150 * (maxQ * maxQ) + 320) * (treeAlphabetSize k lv le * (2 ^ maxNv * maxQ * maxQ)) :=
          Nat.mul_le_mul (by wr_omega) hdlP_le
        have h2a : (70 * A.numStates + 100) * 2 ^ A.numStates ≤ (70 * maxQ + 100) * maxQ :=
          Nat.mul_le_mul (by wr_omega) hqP_le
        have h2b : 30 * A.numStates + 30 * A.init.1 ≤ 100 * maxQ := by wr_omega
        have h2c : (70 * maxQ + 100) * maxQ + 100 * maxQ = (70 * maxQ + 200) * maxQ := by ring
        unfold evalStepCost; wr_omega
      · simp [absorbDead_map_entry, hout_eq]

/-- Dispatch one combinator RPN instruction (`5` = neg, `6` = and, `7` = project). -/
wram_def evalRpnCombWram (negE andE projE : ℕ)
    (sigma, stkBase, maxDepth, arenaAddr, stAddr, op) {
  if op == 5 {
    _u := negE(sigma, stkBase, maxDepth, arenaAddr, stAddr, op)
  } else {
    if op == 6 {
      _u := andE(sigma, stkBase, maxDepth, arenaAddr, stAddr, op)
    } else {
      _u := projE(sigma, stkBase, maxDepth, arenaAddr, stAddr, op)
    }
  }
  return 0
}

theorem evalRpnCombWram_meets {w : ℕ} {p : Program} {f negE andE projE : ℕ}
    (hp : p.procs[f]? = some (evalRpnCombWram negE andE projE))
    (hneg : Meets w p negE (combOpSpec w (· = 5) 40))
    (hand : Meets w p andE (combOpSpec w (· = 6) 40))
    (hproj : Meets w p projE (combOpSpec w (· = 7) 40)) :
    Meets w p f (evalRpnCombSpec w) := by
  sep_enter ⟨k, lv, le, d⟩ with hop hstep hQ4 hslots_bd hout_bd hbufs harena hcap_rem
    hstk_w harena_w hst_w hw100
  dsimp only [evalRpnCombSpec, combOpSpec] at *
  have hge40 : 40 ≤ evalStepCost (treeAlphabetSize k lv le) d.maxQ d.maxNv := by
    unfold evalStepCost; wr_omega
  sep_step
  · sep_step from ⟨k, lv, le, d⟩
    sep_run
  · sep_step
    · sep_step from ⟨k, lv, le, d⟩
      sep_run
    · sep_step from ⟨k, lv, le, d⟩
      sep_run

end MinorDecomp.Mso
