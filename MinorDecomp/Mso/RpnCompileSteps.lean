module

public import MinorDecomp.Mso.RpnCompileBase
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Compound and close steps for the runtime MSO₂-to-RPN compiler (`parseComp`, `execCloseTask`)

Implements and verifies `parseComp` (tags `8..13`: `neg`, `and`, `exV`, `exE`, `exVS`, `exES`) and
`execCloseTask` (task tags `1..6`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## 1. `parseComp` (tags 8..13) -/

/-- Parse one compound formula (`tag ∈ {8, …, 13}`), emitting any prefix guards, pushing the
continuation task(s) onto `taskStk`, and updating `stAddr[0..7]`. -/
wram_def parseComp (emitP : ℕ) (phiAddr, stkBase, cap, rpnAddr, stAddr) {
  pos := mem[stAddr + 0]
  outPos := mem[stAddr + 1]
  sp := mem[stAddr + 2]
  m := mem[stAddr + 3]
  vSp := mem[stAddr + 4]
  eSp := mem[stAddr + 5]
  vsSp := mem[stAddr + 6]
  esSp := mem[stAddr + 7]
  tag := mem[phiAddr + pos]
  pos := pos + 1
  if tag == 8 {
    mem[stkBase + sp] := 1
    mem[stkBase + (sp + 1)] := 0
    sp := sp + 2
  } else {
    if tag == 9 {
      mem[stkBase + sp] := 2
      mem[stkBase + (sp + 1)] := 0
      mem[stkBase + (sp + 2)] := 0
      sp := sp + 3
    } else {
      m1 := m + 1
      if tag == 10 {
        outPos := emitP(rpnAddr, outPos, 2, m1, 0, 0)
        outPos := emitP(rpnAddr, outPos, 13, m1, 0, 0)
        mem[(stkBase + cap) + vSp] := m
        vSp := vSp + 1
        m := m1
        mem[stkBase + sp] := 3
        mem[stkBase + (sp + 1)] := 0
        sp := sp + 2
      } else {
        if tag == 11 {
          outPos := emitP(rpnAddr, outPos, 2, m1, 0, 0)
          outPos := emitP(rpnAddr, outPos, 14, m1, 0, 0)
          mem[(stkBase + 2 * cap) + eSp] := m
          eSp := eSp + 1
          m := m1
          mem[stkBase + sp] := 4
          mem[stkBase + (sp + 1)] := 0
          sp := sp + 2
        } else {
          if tag == 12 {
            outPos := emitP(rpnAddr, outPos, 13, m1, 0, 0)
            mem[(stkBase + 3 * cap) + vsSp] := m
            vsSp := vsSp + 1
            m := m1
            mem[stkBase + sp] := 5
            mem[stkBase + (sp + 1)] := 0
            sp := sp + 2
          } else {
            outPos := emitP(rpnAddr, outPos, 14, m1, 0, 0)
            mem[(stkBase + 4 * cap) + esSp] := m
            esSp := esSp + 1
            m := m1
            mem[stkBase + sp] := 6
            mem[stkBase + (sp + 1)] := 0
            sp := sp + 2
          }
        }
      }
    }
  }
  mem[stAddr + 0] := pos
  mem[stAddr + 1] := outPos
  mem[stAddr + 2] := sp
  mem[stAddr + 3] := m
  mem[stAddr + 4] := vSp
  mem[stAddr + 5] := eSp
  mem[stAddr + 6] := vsSp
  mem[stAddr + 7] := esSp
  return 0
}

/-- Specification of `parseComp`: deterministic transition to `compNext`. -/
def parseCompSpec (w : ℕ) :
    Spec (Σ (_k lv le nv ne nV nE : ℕ) (env : BirthEnv) (_μ : VarMap nv ne nV nE env.m),
      Formula lv le nv ne nV nE × StackBufs × List ℕ × List ℕ × List RpnInstr × List ℕ × List RpnInstr ×
      ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun ⟨_k, _lv, _le, _nv, _ne, _nV, _nE, env, _μ, φ, bufs, code, tags, pref, remEnc, _remRpn,
      pos, outPos, cap, maxRpn, _steps1⟩ args =>
    ⨆ (phiAddr : ℕ) (stkBase : ℕ) (rpnAddr : ℕ) (stAddr : ℕ),
      ⌜args = [phiAddr, stkBase, cap, rpnAddr, stAddr] ∧
        env.Balanced ∧
        bufs.Ok cap tags env ∧
        1 < φ.size ∧
        code.drop pos = φ.encodeBody ++ remEnc ∧
        pos ≤ code.length ∧
        outPos = 4 * pref.length ∧
        outPos + 8 ≤ maxRpn ∧
        tags.length + 3 ≤ cap ∧
        env.m + 6 < 2 ^ w ∧
        env.m + 1 ≤ cap ∧
        phiAddr + code.length < 2 ^ w ∧
        stkBase + 5 * cap < 2 ^ w ∧
        rpnAddr + maxRpn < 2 ^ w ∧
        stAddr + 8 < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      Assn.list phiAddr code *
      stackBufsAssn stkBase cap bufs *
      Assn.list rpnAddr (rpnToWords pref) *
      Assn.free (rpnAddr + outPos) (maxRpn - outPos) *
      Assn.list stAddr (stateBlock pos outPos tags env) *
      $ (300 : ℤ)
  post := fun ⟨k, _lv, _le, _nv, _ne, _nV, _nE, _env, μ, φ, bufs, code, tags, pref, remEnc, remRpn,
      pos, outPos, cap, maxRpn, steps1⟩ args v =>
    ⨆ (phiAddr : ℕ) (stkBase : ℕ) (rpnAddr : ℕ) (stAddr : ℕ),
      let nxt := compNext k μ φ bufs tags pref remEnc remRpn outPos steps1
      ⌜args = [phiAddr, stkBase, cap, rpnAddr, stAddr] ∧ v = 0⌝ *
      Assn.list phiAddr code *
      stackBufsAssn stkBase cap nxt.bufs *
      Assn.list rpnAddr (rpnToWords nxt.pref) *
      Assn.free (rpnAddr + nxt.outPos) (maxRpn - nxt.outPos) *
      Assn.list stAddr (stateBlock (pos + 1) nxt.outPos nxt.tags nxt.env)

set_option maxHeartbeats 800000 in
theorem parseComp_meets {w : ℕ} {p : Program} {f emitP : ℕ}
    (hp : p.procs[f]? = some (parseComp emitP))
    (hemit : Meets w p emitP (emitInstrSpec w)) :
    Meets w p f (parseCompSpec w) := by
  sep_enter ⟨k, lv, le, nv, ne, nV, nE, env, μ, φ, bufs, code, tags, pref, remEnc, remRpn,
    pos, outPos, cap, maxRpn, steps1⟩
    with hbal hbufs hsz hdrop hpos hout hrem hcap hm6 hmcap hphi hstk hrpn hst hw100
  dsimp only [parseCompSpec] at *
  unfold BirthEnv.Balanced at hbal
  have htl := hbufs.t_len; have hvl := hbufs.v_len; have hel := hbufs.e_len
  have hvsl := hbufs.vs_len; have hesl := hbufs.es_len
  unfold stackBufsAssn stateBlock at *
  sep_words
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst pos_1; subst outPos_1; subst sp; subst m; subst vSp; subst eSp; subst vsSp; subst esSp
  cases φ with
  | vEq _ _ | eEq _ _ | inc _ _ | vLab _ _ | eLab _ _ | vMem _ _ | eMem _ _ | bot =>
    simp [Formula.size] at hsz
  | neg ψ =>
    simp only [Formula.encodeBody, List.cons_append] at hdrop
    obtain ⟨hpos_lt, htag⟩ := list_getElem_of_drop_eq_cons hdrop
    sep_step; rw [htag]
    sep_step
    sep_step
    sep_step; sep_step; sep_step
    dsimp only [compNext]; sep_run
  | and ψ₁ ψ₂ =>
    simp only [Formula.encodeBody, List.cons_append] at hdrop
    obtain ⟨hpos_lt, htag⟩ := list_getElem_of_drop_eq_cons hdrop
    sep_step; rw [htag]
    sep_step
    sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step
    dsimp only [compNext]; sep_run
  | exV ψ =>
    simp only [Formula.encodeBody, List.cons_append] at hdrop
    obtain ⟨hpos_lt, htag⟩ := list_getElem_of_drop_eq_cons hdrop
    sep_step; rw [htag]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from ((2, env.m + 1, 0, 0), outPos, maxRpn - outPos)
    sep_step
    sep_step from ((13, env.m + 1, 0, 0), outPos + 4, maxRpn - (outPos + 4))
    sep_apply append_rpn_two rpnAddr outPos pref (RpnInstr.isSingleton (env.m + 1) 0)
      (RpnInstr.labPred 3 (env.m + 1) 0 0) hout
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    dsimp only [compNext, BirthEnv.pushV]; sep_run
  | exE ψ =>
    simp only [Formula.encodeBody, List.cons_append] at hdrop
    obtain ⟨hpos_lt, htag⟩ := list_getElem_of_drop_eq_cons hdrop
    sep_step; rw [htag]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from ((2, env.m + 1, 0, 0), outPos, maxRpn - outPos)
    sep_step
    sep_step from ((14, env.m + 1, 0, 0), outPos + 4, maxRpn - (outPos + 4))
    sep_apply append_rpn_two rpnAddr outPos pref (RpnInstr.isSingleton (env.m + 1) 0)
      (RpnInstr.labPred 4 (env.m + 1) 0 0) hout
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    dsimp only [compNext, BirthEnv.pushE]; sep_run
  | exVS ψ =>
    simp only [Formula.encodeBody, List.cons_append] at hdrop
    obtain ⟨hpos_lt, htag⟩ := list_getElem_of_drop_eq_cons hdrop
    sep_step; rw [htag]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from ((13, env.m + 1, 0, 0), outPos, maxRpn - outPos)
    sep_apply append_rpn_one rpnAddr outPos pref (RpnInstr.labPred 3 (env.m + 1) 0 0) hout
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    dsimp only [compNext, BirthEnv.pushVS]; sep_run
  | exES ψ =>
    simp only [Formula.encodeBody, List.cons_append] at hdrop
    obtain ⟨hpos_lt, htag⟩ := list_getElem_of_drop_eq_cons hdrop
    sep_step; rw [htag]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from ((14, env.m + 1, 0, 0), outPos, maxRpn - outPos)
    sep_apply append_rpn_one rpnAddr outPos pref (RpnInstr.labPred 4 (env.m + 1) 0 0) hout
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    dsimp only [compNext, BirthEnv.pushES]; sep_run

/-! ## 2. `execCloseTask` (task tags 1..6) -/

/-- Execute one closing task (`taskTag ∈ {1, …, 6}`), emitting the closing RPN instructions and
decrementing the corresponding stack pointer in `stAddr` when `taskTag ∈ {3, 4, 5, 6}`. -/
wram_def execCloseTask (emitP : ℕ) (rpnAddr, stAddr, taskTag) {
  outPos := mem[stAddr + 1]
  m := mem[stAddr + 3]
  vSp := mem[stAddr + 4]
  eSp := mem[stAddr + 5]
  vsSp := mem[stAddr + 6]
  esSp := mem[stAddr + 7]
  if taskTag == 1 {
    outPos := emitP(rpnAddr, outPos, 5, 0, 0, 0)
  } else {
    if taskTag == 2 {
      outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
    } else {
      m := m - 1
      if taskTag == 3 {
        vSp := vSp - 1
        outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
        outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
        outPos := emitP(rpnAddr, outPos, 7, 0, 0, 0)
      } else {
        if taskTag == 4 {
          eSp := eSp - 1
          outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
          outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
          outPos := emitP(rpnAddr, outPos, 7, 0, 0, 0)
        } else {
          if taskTag == 5 {
            vsSp := vsSp - 1
            outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
            outPos := emitP(rpnAddr, outPos, 7, 0, 0, 0)
          } else {
            esSp := esSp - 1
            outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
            outPos := emitP(rpnAddr, outPos, 7, 0, 0, 0)
          }
        }
      }
    }
  }
  mem[stAddr + 1] := outPos
  mem[stAddr + 3] := m
  mem[stAddr + 4] := vSp
  mem[stAddr + 5] := eSp
  mem[stAddr + 6] := vsSp
  mem[stAddr + 7] := esSp
  return 0
}

/-- Closing RPN instructions emitted by `execCloseTask` for `taskTag ∈ {1, …, 6}`. -/
def closeInstrs (taskTag : ℕ) : List RpnInstr :=
  if taskTag = 1 then [RpnInstr.neg]
  else if taskTag = 2 then [RpnInstr.and]
  else if taskTag = 3 ∨ taskTag = 4 then [RpnInstr.and, RpnInstr.and, RpnInstr.project]
  else [RpnInstr.and, RpnInstr.project]

/-- Environment before the push corresponding to `taskTag ∈ {1, …, 6}`. -/
def unpushEnv (taskTag : ℕ) (env : BirthEnv) : BirthEnv :=
  if taskTag = 3 then env.pushV
  else if taskTag = 4 then env.pushE
  else if taskTag = 5 then env.pushVS
  else if taskTag = 6 then env.pushES
  else env

/-- Specification of `execCloseTask` for any `taskTag ∈ {1, …, 6}`. -/
def execCloseTaskSpec (w : ℕ) :
    Spec (ℕ × BirthEnv × List ℕ × List RpnInstr × ℕ × ℕ × ℕ) where
  pre := fun (taskTag, env0, tags, pref, pos, outPos, maxRpn) args =>
    ⨆ (rpnAddr : ℕ) (stAddr : ℕ),
      let env := unpushEnv taskTag env0
      let ins := closeInstrs taskTag
      ⌜args = [rpnAddr, stAddr, taskTag] ∧
        1 ≤ taskTag ∧ taskTag ≤ 6 ∧
        outPos = 4 * pref.length ∧
        outPos + 4 * ins.length ≤ maxRpn ∧
        rpnAddr + maxRpn < 2 ^ w ∧
        stAddr + 8 < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      Assn.list rpnAddr (rpnToWords pref) *
      Assn.free (rpnAddr + outPos) (maxRpn - outPos) *
      Assn.list stAddr (stateBlock pos outPos tags env) *
      $ (250 : ℤ)
  post := fun (taskTag, env0, tags, pref, pos, outPos, maxRpn) args v =>
    ⨆ (rpnAddr : ℕ) (stAddr : ℕ),
      let ins := closeInstrs taskTag
      let outPos' := outPos + 4 * ins.length
      ⌜args = [rpnAddr, stAddr, taskTag] ∧ v = 0⌝ *
      Assn.list rpnAddr (rpnToWords (pref ++ ins)) *
      Assn.free (rpnAddr + outPos') (maxRpn - outPos') *
      Assn.list stAddr (stateBlock pos outPos' tags env0)

set_option maxHeartbeats 600000 in
theorem execCloseTask_meets {w : ℕ} {p : Program} {f emitP : ℕ}
    (hp : p.procs[f]? = some (execCloseTask emitP))
    (hemit : Meets w p emitP (emitInstrSpec w)) :
    Meets w p f (execCloseTaskSpec w) := by
  sep_enter ⟨taskTag, env0, tags, pref, pos, outPos, maxRpn⟩
    with ht1 ht6 hout hrem hrpn hst hw100
  dsimp only [execCloseTaskSpec] at *
  unfold stateBlock at *
  sep_words
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst outPos_1; subst m; subst vSp; subst eSp; subst vsSp; subst esSp
  rcases (show taskTag = 1 ∨ taskTag = 2 ∨ taskTag = 3 ∨ taskTag = 4 ∨ taskTag = 5 ∨ taskTag = 6 by wr_omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [unpushEnv, closeInstrs, ↓reduceIte, List.length_singleton] at hrem ⊢
    sep_step
    sep_step from ((5, 0, 0, 0), outPos, maxRpn - outPos)
    sep_apply append_rpn_one rpnAddr outPos pref RpnInstr.neg hout
    sep_run
  · simp only [unpushEnv, closeInstrs, ↓reduceIte, List.length_singleton, OfNat.ofNat_ne_one,
      show ¬ (2 = 3) by wr_omega, show ¬ (2 = 4) by wr_omega, show ¬ (2 = 5) by wr_omega, show ¬ (2 = 6) by wr_omega] at hrem ⊢
    sep_step; sep_step
    sep_step from ((6, 0, 0, 0), outPos, maxRpn - outPos)
    sep_apply append_rpn_one rpnAddr outPos pref RpnInstr.and hout
    sep_run
  · simp only [unpushEnv, closeInstrs, BirthEnv.pushV, ↓reduceIte, true_or, List.length_cons,
      List.length_nil, List.length_append, show ¬ (3 = 1) by wr_omega, show ¬ (3 = 2) by wr_omega] at hrem ⊢
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from ((6, 0, 0, 0), outPos, maxRpn - outPos)
    sep_step
    sep_step from ((6, 0, 0, 0), outPos + 4, maxRpn - (outPos + 4))
    sep_step from ((7, 0, 0, 0), outPos + 8, maxRpn - (outPos + 8))
    sep_apply append_rpn_three rpnAddr outPos pref RpnInstr.and RpnInstr.and RpnInstr.project hout
    sep_run
  · simp only [unpushEnv, closeInstrs, BirthEnv.pushE, ↓reduceIte, or_true, List.length_cons,
      List.length_nil, List.length_append, show ¬ (4 = 1) by wr_omega, show ¬ (4 = 2) by wr_omega, show ¬ (4 = 3) by wr_omega] at hrem ⊢
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from ((6, 0, 0, 0), outPos, maxRpn - outPos)
    sep_step
    sep_step from ((6, 0, 0, 0), outPos + 4, maxRpn - (outPos + 4))
    sep_step from ((7, 0, 0, 0), outPos + 8, maxRpn - (outPos + 8))
    sep_apply append_rpn_three rpnAddr outPos pref RpnInstr.and RpnInstr.and RpnInstr.project hout
    sep_run
  · simp only [unpushEnv, closeInstrs, BirthEnv.pushVS, ↓reduceIte, or_self, List.length_cons,
      List.length_nil, List.length_append, show ¬ (5 = 1) by wr_omega, show ¬ (5 = 2) by wr_omega,
      show ¬ (5 = 3) by wr_omega, show ¬ (5 = 4) by wr_omega] at hrem ⊢
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from ((6, 0, 0, 0), outPos, maxRpn - outPos)
    sep_step from ((7, 0, 0, 0), outPos + 4, maxRpn - (outPos + 4))
    sep_apply append_rpn_two rpnAddr outPos pref RpnInstr.and RpnInstr.project hout
    sep_run
  · simp only [unpushEnv, closeInstrs, BirthEnv.pushES, ↓reduceIte, or_self, List.length_cons,
      List.length_nil, List.length_append, show ¬ (6 = 1) by wr_omega, show ¬ (6 = 2) by wr_omega,
      show ¬ (6 = 3) by wr_omega, show ¬ (6 = 4) by wr_omega, show ¬ (6 = 5) by wr_omega] at hrem ⊢
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from ((6, 0, 0, 0), outPos, maxRpn - outPos)
    sep_step from ((7, 0, 0, 0), outPos + 4, maxRpn - (outPos + 4))
    sep_apply append_rpn_two rpnAddr outPos pref RpnInstr.and RpnInstr.project hout
    sep_run

end MinorDecomp.Mso
