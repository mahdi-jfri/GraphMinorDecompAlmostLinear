module

public import MinorDecomp.Mso.DtaEvalStep
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Full Word-RAM RPN-to-DTA evaluator (`evalRpnWram`, `dtaCompileMod`)

This file implements `evalRpnWram`, which executes a flat 4-word RPN instruction stream
`rpnToWords prog` produced by `formulaToRpn` using `evalRpnPushWram` and `evalRpnCombWram`,
materializing the final deterministic bottom-up tree automaton `A` in the arena with exact
ownership of `deltaTableList A` and `acceptTableList A`, and writing its metadata
`[Q, initQ, 2 ^ nv * Q * Q, σ * (2 ^ nv * Q * Q), tblPtr, arenaAddr + bump]` to `resAddr`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## 1. Helper lemmas for `rpnToWords` indexing and `evalRpn` prefixes -/

theorem rpnToWords_getElem (prog : List RpnInstr) {pc : ℕ} (hpc : pc < prog.length) :
    (rpnToWords prog)[4 * pc]'(by rw [length_rpnToWords]; wr_omega) = prog[pc].op ∧
    (rpnToWords prog)[4 * pc + 1]'(by rw [length_rpnToWords]; wr_omega) = prog[pc].a1 ∧
    (rpnToWords prog)[4 * pc + 2]'(by rw [length_rpnToWords]; wr_omega) = prog[pc].a2 ∧
    (rpnToWords prog)[4 * pc + 3]'(by rw [length_rpnToWords]; wr_omega) = prog[pc].a3 := by
  induction prog generalizing pc with
  | nil => simp at hpc
  | cons i rest ih =>
    cases pc with
    | zero => simp [rpnToWords, RpnInstr.toWords]
    | succ pc' =>
      have hpc' : pc' < rest.length := by simp at hpc; wr_omega
      have hrec := ih hpc'
      simp only [rpnToWords, List.flatMap_cons, RpnInstr.toWords] at hrec ⊢
      have h0 : 4 * (pc' + 1) = 4 * pc' + 4 := by wr_omega
      have h1 : 4 * (pc' + 1) + 1 = (4 * pc' + 1) + 4 := by wr_omega
      have h2 : 4 * (pc' + 1) + 2 = (4 * pc' + 2) + 4 := by wr_omega
      have h3 : 4 * (pc' + 1) + 3 = (4 * pc' + 3) + 4 := by wr_omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [h0, List.cons_append, List.nil_append, List.getElem_cons_succ] using hrec.1
      · simpa only [h1, List.cons_append, List.nil_append, List.getElem_cons_succ] using hrec.2.1
      · simpa only [h2, List.cons_append, List.nil_append, List.getElem_cons_succ] using hrec.2.2.1
      · simpa only [h3, List.cons_append, List.nil_append, List.getElem_cons_succ] using hrec.2.2.2

theorem evalRpn_take_succ (k lv le : ℕ) (prog : List RpnInstr) {pc : ℕ} (hpc : pc < prog.length)
    (stk : DtaStack (treeAlphabetSize k lv le)) :
    evalRpn k lv le (prog.take (pc + 1)) stk =
      (evalRpn k lv le (prog.take pc) stk).bind (evalRpnStep k lv le prog[pc]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hpc, Option.toList_some, evalRpn_append]
  cases evalRpn k lv le (prog.take pc) stk with
  | none => rfl
  | some s =>
    simp only [Option.bind_some, evalRpn_cons, evalRpn_nil]
    cases evalRpnStep k lv le prog[pc] s <;> rfl

theorem free_5cap_dtaStkBufs (stkBase cap : ℕ) :
    Assn.free stkBase (5 * cap) ≤
      dtaStkBufsAssn stkBase cap
        ⟨List.replicate cap 0, List.replicate cap 0, List.replicate cap 0,
         List.replicate cap 0, List.replicate cap 0⟩ * Assn.gc := by
  unfold dtaStkBufsAssn
  have h5 : 5 * cap = cap + (cap + (cap + (cap + cap))) := by wr_omega
  rw [h5, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  have h2 : stkBase + cap + cap = stkBase + 2 * cap := by wr_omega
  have h3 : stkBase + 2 * cap + cap = stkBase + 3 * cap := by wr_omega
  have h4 : stkBase + 3 * cap + cap = stkBase + 4 * cap := by wr_omega
  rw [h2, h3, h4]
  change Assn.list stkBase (List.replicate cap 0) *
    (Assn.list (stkBase + cap) (List.replicate cap 0) *
      (Assn.list (stkBase + 2 * cap) (List.replicate cap 0) *
        (Assn.list (stkBase + 3 * cap) (List.replicate cap 0) *
          Assn.list (stkBase + 4 * cap) (List.replicate cap 0)))) ≤ _
  exact (Assn.le_mul_gc _).trans (le_of_eq (by ac_rfl))

/-! ## 2. Main RPN evaluator (`evalRpnWram`) -/

/-- Execute `nInstr` flat 4-word RPN instructions from `rpnAddr` and write the 6-word result
header `[Q, initQ, total, deltaLen, tblPtr, endArena]` to `resAddr`. -/
wram_def evalRpnWram (pushP combP : ℕ)
    (k, lv, le, sigma, rpnAddr, nInstr, stkBase, maxDepth, predBuf, arenaAddr, stAddr, resAddr) {
  mem[stAddr + 0] := 0
  mem[stAddr + 1] := 0
  for pc in 0 .. nInstr {
    base := 4 * pc
    op := mem[rpnAddr + base]
    a1 := mem[rpnAddr + base + 1]
    a2 := mem[rpnAddr + base + 2]
    a3 := mem[rpnAddr + base + 3]
    if op < 5 {
      _u := pushP(k, lv, le, sigma, stkBase, maxDepth, predBuf, arenaAddr, stAddr, op, a1, a2, a3)
    } else {
      if op < 8 {
        _u := combP(sigma, stkBase, maxDepth, arenaAddr, stAddr, op)
      } else {
        _u := pushP(k, lv, le, sigma, stkBase, maxDepth, predBuf, arenaAddr, stAddr, op, a1, a2, a3)
      }
    }
  }
  V := mem[stkBase + maxDepth]
  Q := mem[stkBase + 2 * maxDepth]
  initQ := mem[stkBase + 3 * maxDepth]
  tblPtr := mem[stkBase + 4 * maxDepth]
  bump := mem[stAddr + 1]
  tot := V * Q * Q
  deltaLen := sigma * tot
  mem[resAddr + 0] := Q
  mem[resAddr + 1] := initQ
  mem[resAddr + 2] := tot
  mem[resAddr + 3] := deltaLen
  mem[resAddr + 4] := tblPtr
  mem[resAddr + 5] := arenaAddr + bump
  return 0
}

/-- Total Word-RAM step bound for `evalRpnWram`. -/
def evalRpnCost (σ maxQ maxNv nInstr : ℕ) : ℕ :=
  (evalStepCost σ maxQ maxNv + 150) * nInstr + 200

/-- Specification of `evalRpnWram`: compiles any well-typed RPN program `prog` into the exact
transition and acceptance tables of `A` inside `[arenaAddr, arenaAddr + arenaCap)`. -/
def evalRpnSpec (w : ℕ) :
    Spec (Σ k lv le nv : ℕ, DTA (Fin (treeAlphabetSize k lv le) × (Fin nv → Bool)) ×
      List RpnInstr × ℕ × ℕ × ℕ × ℕ) where
  pre := fun ⟨k, lv, le, nv, A, prog, maxQ, maxNv, maxDepth, arenaCap⟩ args =>
    let σ := treeAlphabetSize k lv le
    ⨆ (rpnAddr : ℕ) (stkBase : ℕ) (predBuf : ℕ) (arenaAddr : ℕ) (stAddr : ℕ) (resAddr : ℕ),
      ⌜args = [k, lv, le, σ, rpnAddr, prog.length, stkBase, maxDepth, predBuf, arenaAddr, stAddr, resAddr] ∧
        WellTypedRpn k lv le maxQ maxNv maxDepth prog nv A ∧
        4 ≤ maxQ ∧
        1 ≤ maxDepth ∧
        prog.length * dtaMaxCell σ maxQ maxNv ≤ arenaCap ∧
        rpnAddr + 4 * prog.length < 2 ^ w ∧
        stkBase + 5 * maxDepth < 2 ^ w ∧
        predBuf + σ < 2 ^ w ∧
        arenaAddr + arenaCap < 2 ^ w ∧
        stAddr + 2 < 2 ^ w ∧
        resAddr + 6 < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      Assn.list rpnAddr (rpnToWords prog) *
      Assn.free stkBase (5 * maxDepth) *
      Assn.free predBuf σ *
      Assn.free arenaAddr arenaCap *
      Assn.free stAddr 2 *
      Assn.free resAddr 6 *
      $ (evalRpnCost σ maxQ maxNv prog.length : ℤ)
  post := fun ⟨k, lv, le, nv, A, prog, _maxQ, _maxNv, maxDepth, arenaCap⟩ args v =>
    let σ := treeAlphabetSize k lv le
    let Q := A.numStates
    let total := 2 ^ nv * Q * Q
    let deltaLen := σ * total
    ⨆ (rpnAddr : ℕ) (stkBase : ℕ) (predBuf : ℕ) (arenaAddr : ℕ) (stAddr : ℕ) (resAddr : ℕ)
      (tblPtr : ℕ) (deadAfter : ℕ) (bump : ℕ),
      ⌜args = [k, lv, le, σ, rpnAddr, prog.length, stkBase, maxDepth, predBuf, arenaAddr, stAddr, resAddr] ∧
        v = 0 ∧
        arenaAddr ≤ tblPtr ∧
        tblPtr + (deltaLen + Q) + deadAfter = arenaAddr + bump ∧
        bump ≤ arenaCap⌝ *
      Assn.list rpnAddr (rpnToWords prog) *
      Assn.block stkBase (5 * maxDepth) *
      Assn.block predBuf σ *
      Assn.block arenaAddr (tblPtr - arenaAddr) *
      Assn.list tblPtr (deltaTableList A) *
      Assn.list (tblPtr + deltaLen) (acceptTableList A) *
      Assn.block (tblPtr + deltaLen + Q) deadAfter *
      Assn.free (arenaAddr + bump) (arenaCap - bump) *
      Assn.block stAddr 2 *
      Assn.list resAddr [Q, A.init.1, total, deltaLen, tblPtr, arenaAddr + bump]

set_option maxHeartbeats 800000 in
theorem evalRpnWram_meets {w : ℕ} {p : Program} {f pushP combP : ℕ}
    (hp : p.procs[f]? = some (evalRpnWram pushP combP))
    (hpush : Meets w p pushP (evalRpnPushSpec w))
    (hcomb : Meets w p combP (evalRpnCombSpec w)) :
    Meets w p f (evalRpnSpec w) := by
  sep_enter ⟨k, lv, le, nv, A, prog, maxQ, maxNv, maxDepth, arenaCap⟩
    with hwt hQ4 hdep1 hcap_prog hrpn_w hstk_w hpred_w harena_w hst_w hres_w hw100
  dsimp only [evalRpnSpec, evalRpnCost] at *
  have hσ_pos : 0 < treeAlphabetSize k lv le := treeAlphabetSize_pos_eval k lv le
  have hrpn_len : (rpnToWords prog).length = 4 * prog.length := length_rpnToWords prog
  have hst_free : Assn.free stAddr 2 = Assn.list stAddr [0, 0] := rfl
  have hres_free : Assn.free resAddr 6 = Assn.list resAddr [0, 0, 0, 0, 0, 0] := rfl
  sep_words
  sep_apply free_5cap_dtaStkBufs stkBase maxDepth
  sep_apply (show Assn.free predBuf (treeAlphabetSize k lv le) ≤
      Assn.list predBuf (List.replicate (treeAlphabetSize k lv le) 0) * Assn.gc from Assn.le_mul_gc _)
  sep_apply (show Assn.free stAddr 2 ≤ Assn.list stAddr [0, 0] * Assn.gc by
    rw [hst_free]; exact Assn.le_mul_gc _)
  sep_apply (show Assn.free resAddr 6 ≤ Assn.list resAddr [0, 0, 0, 0, 0, 0] * Assn.gc by
    rw [hres_free]; exact Assn.le_mul_gc _)
  sep_apply (show Assn.free arenaAddr arenaCap ≤
      stkArenaAssn (treeAlphabetSize k lv le) arenaAddr [] 0 * Assn.free (arenaAddr + 0) (arenaCap - 0) * Assn.gc by
    simp only [stkArenaAssn, Assn.block_zero, one_mul, Nat.add_zero, Nat.sub_zero]
    exact Assn.le_mul_gc _)
  sep_step -- mem[stAddr + 0] := 0
  sep_step -- mem[stAddr + 1] := 0
  let initBufs : DtaStkBufs :=
    ⟨List.replicate maxDepth 0, List.replicate maxDepth 0, List.replicate maxDepth 0,
     List.replicate maxDepth 0, List.replicate maxDepth 0⟩
  have hinitBufs_ok : initBufs.Ok maxDepth ([] : List (LiveSlot (treeAlphabetSize k lv le))) :=
    ⟨by simp [initBufs], by simp [initBufs], by simp [initBufs], by simp [initBufs], by simp [initBufs],
     by simp, by simp, by simp, by simp, by simp, by simp⟩
  sep_for (fun pc (st : List (LiveSlot (treeAlphabetSize k lv le)) × DtaStkBufs × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let slots := st.1
    let bufs := st.2.1
    let pBuf := st.2.2.1
    let bump := st.2.2.2.1
    ⟨[k, lv, le, treeAlphabetSize k lv le, rpnAddr, prog.length, stkBase, maxDepth, predBuf, arenaAddr, stAddr, resAddr,
      pc, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.2, 0, 0, 0, 0, 0, 0, 0],
      pc ≤ prog.length ∧
      evalRpn k lv le (prog.take pc) [] = some (slots.map LiveSlot.entry) ∧
      slots.length ≤ maxDepth ∧
      (∀ s ∈ slots, s.entry.1 ≤ maxNv ∧ s.entry.2.numStates ≤ maxQ) ∧
      bufs.Ok maxDepth slots ∧
      StkArenaOk (treeAlphabetSize k lv le) arenaAddr slots bump ∧
      pBuf.length = treeAlphabetSize k lv le ∧
      bump ≤ pc * dtaMaxCell (treeAlphabetSize k lv le) maxQ maxNv,
      ((evalStepCost (treeAlphabetSize k lv le) maxQ maxNv + 140 : ℕ) : ℤ) * ((prog.length : ℤ) - (pc : ℤ)) + 150,
      [Assn.list rpnAddr (rpnToWords prog),
       dtaStkBufsAssn stkBase maxDepth bufs,
       Assn.list predBuf pBuf,
       stkArenaAssn (treeAlphabetSize k lv le) arenaAddr slots bump,
       Assn.free (arenaAddr + bump) (arenaCap - bump),
       Assn.list stAddr [slots.length, bump],
       Assn.list resAddr [0, 0, 0, 0, 0, 0]]⟩)
    with ⟨slots, bufs, pBuf, bump, base0, op0, a1_0, a2_0, a3_0, u0⟩
  · -- loop body (`pc < prog.length`)
    obtain ⟨hg0, hg1, hg2, hg3⟩ := rpnToWords_getElem prog hhi
    wr_set ins := prog[pc]'hhi
    have hvalid : ins.Valid k lv le maxNv := hwt.valid_instrs ins (List.getElem_mem hhi)
    obtain ⟨stkNext, hevNext, hlenNext, hbdNext⟩ := hwt.prefix_bounds [] (pc + 1) (by wr_omega)
    simp only [List.append_nil] at hevNext
    have hstep_eq : evalRpnStep k lv le ins (slots.map LiveSlot.entry) = some stkNext := by
      have h1 := evalRpn_take_succ k lv le prog hhi []
      rw [hinv_1, Option.bind_some] at h1
      rw [← h1, hevNext]
    have hrem_cap : bump + dtaMaxCell (treeAlphabetSize k lv le) maxQ maxNv ≤ arenaCap := by
      have h1 : (pc + 1) * dtaMaxCell (treeAlphabetSize k lv le) maxQ maxNv ≤
          prog.length * dtaMaxCell (treeAlphabetSize k lv le) maxQ maxNv :=
        Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      wr_omega
    sep_step -- base := 4 * pc
    sep_step; rw [hg0] at hop; subst op
    sep_step; rw [hg1] at ha1; subst a1
    sep_step; rw [hg2] at ha2; subst a2
    sep_step; rw [hg3] at ha3; subst a3
    sep_step -- if op < 5
    · -- op < 5: push
      have hex_e : ∃ eNew, stkNext = eNew :: slots.map LiveSlot.entry := by
        rcases hvalid with ⟨h0, _, _, _⟩ | ⟨h1, _, hx, hy⟩ | ⟨h2, _, hx, _⟩ |
          ⟨h3 | h4, _, hx, hy⟩ | ⟨h567, _, _, _⟩ | ⟨h10, _, _, _, _⟩ <;> try wr_omega
        · simp [evalRpnStep, h0] at hstep_eq; exact ⟨_, hstep_eq.symm⟩
        · simp [evalRpnStep, h1, hx, hy] at hstep_eq; exact ⟨_, hstep_eq.symm⟩
        · simp [evalRpnStep, h2, hx] at hstep_eq; exact ⟨_, hstep_eq.symm⟩
        · simp [evalRpnStep, h3, hx, hy] at hstep_eq; exact ⟨_, hstep_eq.symm⟩
        · simp [evalRpnStep, h4, hx, hy] at hstep_eq; exact ⟨_, hstep_eq.symm⟩
      obtain ⟨eNew, hstkNext_eq⟩ := hex_e
      have hsp_lt : slots.length < maxDepth := by
        have := congrArg List.length hstkNext_eq; simp at this; wr_omega
      have hstep_push : evalRpnStep k lv le ins (slots.map LiveSlot.entry) =
          some (eNew :: slots.map LiveSlot.entry) := by rwa [← hstkNext_eq]
      sep_step from ⟨k, lv, le,
        ⟨ins, slots, bufs, pBuf, bump, maxQ, maxNv, maxDepth, arenaCap, eNew⟩⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hbdNext eNew (by rw [hstkNext_eq]; simp)
      · exact hinv_3 s hs
    · sep_step -- if op < 8
      · -- 5 ≤ op < 8: comb
        have hop567 : ins.op = 5 ∨ ins.op = 6 ∨ ins.op = 7 := by wr_omega
        have hins_zero : ins = ⟨ins.op, 0, 0, 0⟩ := by
          rcases hvalid with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2, h3⟩ | ⟨h, _⟩ <;> try wr_omega
          have hmk : ins = ⟨ins.op, ins.a1, ins.a2, ins.a3⟩ := rfl
          rw [h1, h2, h3] at hmk
          exact hmk
        have hstep_cd : evalRpnStep k lv le ⟨ins.op, 0, 0, 0⟩ (slots.map LiveSlot.entry) = some stkNext := by
          rwa [← hins_zero]
        sep_step from ⟨k, lv, le,
          ⟨ins.op, slots, bufs, bump, maxQ, maxNv, maxDepth, arenaCap, stkNext⟩⟩
        · have hmap_eq : slots'.map LiveSlot.entry = stkNext := by assumption
          have := congrArg List.length hmap_eq; simp at this; wr_omega
        · have hmap_eq : slots'.map LiveSlot.entry = stkNext := by assumption
          intro s hs; exact hbdNext s.entry (by rw [← hmap_eq]; exact List.mem_map_of_mem hs)
      · -- 10 ≤ op < 20: labPred (push)
        have h10 : 10 ≤ ins.op ∧ ins.op < 20 ∧ ins.a3 < ins.a1 := by
          rcases hvalid with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h1, h2, _, h3, _⟩ <;> wr_omega
        have hex_e : ∃ eNew, stkNext = eNew :: slots.map LiveSlot.entry := by
          unfold evalRpnStep at hstep_eq
          match hop : ins.op with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => wr_omega
          | n + 8 =>
            simp only [hop, show 10 ≤ n + 8 ∧ n + 8 < 20 by wr_omega, and_self, ↓reduceIte,
              h10.2.2, ↓reduceDIte, Option.some.injEq] at hstep_eq
            exact ⟨_, hstep_eq.symm⟩
        obtain ⟨eNew, hstkNext_eq⟩ := hex_e
        have hsp_lt : slots.length < maxDepth := by
          have := congrArg List.length hstkNext_eq; simp at this; wr_omega
        have hstep_push : evalRpnStep k lv le ins (slots.map LiveSlot.entry) =
            some (eNew :: slots.map LiveSlot.entry) := by rwa [← hstkNext_eq]
        sep_step from ⟨k, lv, le,
          ⟨ins, slots, bufs, pBuf, bump, maxQ, maxNv, maxDepth, arenaCap, eNew⟩⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hbdNext eNew (by rw [hstkNext_eq]; simp)
        · exact hinv_3 s hs
  · -- Loop exit (`pc = prog.length`): `slots` has the single final automaton `⟨nv, A⟩`
    have hev_full : evalRpn k lv le prog [] = some [⟨nv, A⟩] := hwt.eval_eq []
    rw [List.take_length, hev_full, Option.some.injEq] at hinv_1
    rcases hslots_eq : slots with _ | ⟨s0, _ | _⟩
    · simp [hslots_eq] at hinv_1
    · subst hslots_eq
      rcases hs0 : s0 with ⟨e0, tblPtr, deadAfter⟩
      subst hs0
      have he0 : e0 = ⟨nv, A⟩ := by simpa using hinv_1.symm
      subst he0
      obtain ⟨_, hv0, hq0, hinit0, hptr0⟩ := dtaStkBufs_top_vals hinv_4
      simp only [List.length_nil] at hv0 hq0 hinit0 hptr0
      rcases hinv_5 with ⟨htbl_ge, htbl_end, _⟩
      dsimp only [dtaSize, dtaDeltaLen] at htbl_ge htbl_end
      have hbump_le : bump ≤ arenaCap := le_trans hinv_7 hcap_prog
      have hdl_w : treeAlphabetSize k lv le * (2 ^ nv * A.numStates * A.numStates) < 2 ^ w := by wr_omega
      have htot_w : 2 ^ nv * A.numStates * A.numStates < 2 ^ w := by
        have := Nat.le_mul_of_pos_left (2 ^ nv * A.numStates * A.numStates) hσ_pos; wr_omega
      have hvq_w : 2 ^ nv * A.numStates < 2 ^ w := by
        have := Nat.le_mul_of_pos_right (2 ^ nv * A.numStates) A.init.pos; wr_omega
      have hlen_stk : bufs.nvB.length = maxDepth ∧ bufs.vB.length = maxDepth ∧
          bufs.qB.length = maxDepth ∧ bufs.initB.length = maxDepth ∧ bufs.ptrB.length = maxDepth :=
        ⟨hinv_4.nv_len, hinv_4.v_len, hinv_4.q_len, hinv_4.init_len, hinv_4.ptr_len⟩
      sep_apply unpack_dtaStkBufs stkBase maxDepth bufs
      sep_apply (show stkArenaAssn (treeAlphabetSize k lv le) arenaAddr [⟨⟨nv, A⟩, tblPtr, deadAfter⟩] bump ≤
          Assn.block arenaAddr (tblPtr - arenaAddr) *
          Assn.list tblPtr (deltaTableList A) *
          Assn.list (tblPtr + treeAlphabetSize k lv le * (2 ^ nv * A.numStates * A.numStates)) (acceptTableList A) *
          Assn.block (tblPtr + treeAlphabetSize k lv le * (2 ^ nv * A.numStates * A.numStates) + A.numStates) deadAfter *
          Assn.gc by
        simp only [stkArenaAssn, dtaSlotAssn, dtaDeltaLen, dtaSize, Nat.add_assoc]
        exact (Assn.le_mul_gc _).trans (le_of_eq (by ac_rfl)))
      sep_step; rw [hv0 (by wr_omega)] at hV; subst V
      sep_step; rw [hq0 (by wr_omega)] at hQ; subst Q
      sep_step; rw [hinit0 (by wr_omega)] at hinitQ; subst initQ
      sep_step; rw [hptr0 (by wr_omega)] at htblPtr_1; subst tblPtr_1
      sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hbump_1; subst bump_1
      sep_step -- tot := 2 ^ nv * Q * Q
      sep_step -- deltaLen := σ * tot
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      sep_apply pack_dtaStkBufs stkBase maxDepth bufs
      sep_apply (dtaStkBufs_to_block stkBase maxDepth bufs
        hlen_stk.1 hlen_stk.2.1 hlen_stk.2.2.1 hlen_stk.2.2.2.1 hlen_stk.2.2.2.2)
      sep_apply (show Assn.list predBuf pBuf ≤ Assn.block predBuf (treeAlphabetSize k lv le) * Assn.gc by
        exact (Assn.list_le_block hinv_6).trans (Assn.le_mul_gc _))
      sep_apply (show Assn.list stAddr [1, bump] ≤ Assn.block stAddr 2 * Assn.gc by
        exact (Assn.list_le_block rfl).trans (Assn.le_mul_gc _))
      sep_run
    · simp [hslots_eq] at hinv_1
  · simp

/-! ## 3. Linked deterministic module `dtaCompileMod` -/

/-- Parameter-free deterministic Word-RAM module compiling any well-typed RPN instruction stream
into its deterministic bottom-up tree automaton tables in memory. -/
def dtaCompileMod : Module String :=
  ⟨dtaCombMod.procs ++
    [("allocAtomDtaWram", fun idx =>
       allocAtomDtaWram (idx "dtaBotWram") (idx "dtaSubWram")
         (idx "dtaIsSingletonWram") (idx "dtaChildRelWram")
         (idx "fillPredArr") (idx "dtaLabPredWram")),
     ("evalRpnPushWram", fun idx =>
       evalRpnPushWram (idx "pow2Proc") (idx "allocAtomDtaWram")),
     ("evalNegWram", fun idx => evalNegWram (idx "dtaNegWram")),
     ("evalAndWram", fun idx => evalAndWram (idx "dtaAndWram")),
     ("evalProjWram", fun idx => evalProjWram (idx "pow2Proc") (idx "dtaProjectWram")),
     ("evalRpnCombWram", fun idx =>
       evalRpnCombWram (idx "evalNegWram") (idx "evalAndWram") (idx "evalProjWram")),
     ("evalRpnWram", fun idx =>
       evalRpnWram (idx "evalRpnPushWram") (idx "evalRpnCombWram"))]⟩

theorem dtaCompileMod_noRand : dtaCompileMod.NoRand := by
  unfold dtaCompileMod dtaCombMod dtaAtomicMod
  wram_no_rand

end MinorDecomp.Mso
