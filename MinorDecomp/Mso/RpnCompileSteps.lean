module

public import MinorDecomp.Mso.RpnCompileBase
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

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

private lemma se_cond_eq_true {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {r k : ℕ} (v : ℕ) {c : ℤ} {Hs : List Assn} {s₁ s₂ t : Stmt} {Q : Outcome → Regs → Assn}
    (hr : argRegs l r = v) (hk : k < 2 ^ w) (h1w : 1 < 2 ^ w) (heq : v = k)
    (h : SE w p names l (c - 4) Hs (s₁ ;; t) Q) :
    SE w p names l c Hs (Stmt.cond (Expr.bin BinOp.eq (Expr.reg r) (Expr.const k)) s₁ s₂ ;; t) Q := by
  have hreg : EvalsTo w (argRegs l) Hs.prod (Expr.reg r) v := hr ▸ EvalsTo.reg r
  have he : EvalsTo w (argRegs l) Hs.prod (Expr.bin BinOp.eq (Expr.reg r) (Expr.const k)) 1 := by
    have hbin := EvalsTo.bin (op := BinOp.eq) hreg (EvalsTo.const hk)
      (by simp [BinOp.eval, heq, h1w])
    simpa [BinOp.eval, heq] using hbin
  exact SE.cond_seq he rfl rfl (fun _ => h) (fun h0 => absurd h0 (by decide))

private lemma se_cond_eq_false {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {r k : ℕ} (v : ℕ) {c : ℤ} {Hs : List Assn} {s₁ s₂ t : Stmt} {Q : Outcome → Regs → Assn}
    (hr : argRegs l r = v) (hk : k < 2 ^ w) (hne : v ≠ k)
    (h : SE w p names l (c - 4) Hs (s₂ ;; t) Q) :
    SE w p names l c Hs (Stmt.cond (Expr.bin BinOp.eq (Expr.reg r) (Expr.const k)) s₁ s₂ ;; t) Q := by
  have hreg : EvalsTo w (argRegs l) Hs.prod (Expr.reg r) v := hr ▸ EvalsTo.reg r
  have he : EvalsTo w (argRegs l) Hs.prod (Expr.bin BinOp.eq (Expr.reg r) (Expr.const k)) 0 := by
    have hbin := EvalsTo.bin (op := BinOp.eq) hreg (EvalsTo.const hk)
      (by simp [BinOp.eval, hne, Nat.two_pow_pos w])
    simpa [BinOp.eval, hne] using hbin
  exact SE.cond_seq he rfl rfl (fun h0 => absurd rfl h0) (fun _ => h)

private lemma steps_se_hide_Q {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Qpost : Outcome → Regs → Assn, Qpost = Q → SE w p names l c Hs s Qpost) :
    SE w p names l c Hs s Q :=
  h Q rfl

private lemma se_store_offset {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {baseReg vReg off base v0 v : ℕ} {c : ℤ} {pre post : List Assn} {t : Stmt} {Q : Outcome → Regs → Assn}
    (hb : argRegs l baseReg = base) (hv : argRegs l vReg = v)
    (hoff : off < 2 ^ w) (hsum : base + off < 2 ^ w)
    (h : SE w p names l (c - 6) (pre ++ ((base + off) ↦ v) :: post) t Q) :
    SE w p names l c (pre ++ ((base + off) ↦ v0) :: post)
      (Stmt.store (Expr.bin BinOp.add (Expr.reg baseReg) (Expr.const off)) (Expr.reg vReg) ;; t) Q :=
  SE.store_seq ⟨1, by rw [mul_one], fun _ => by rw [mul_one]⟩
    (EvalsTo.add (hb ▸ EvalsTo.reg baseReg) (EvalsTo.const hoff) hsum)
    (hv ▸ EvalsTo.reg vReg) rfl rfl h

private lemma append_rpn_one_eq (rpnAddr outPos : ℕ) (pref : List RpnInstr) (ins : RpnInstr)
    (hout : outPos = 4 * pref.length) :
    Assn.list rpnAddr (rpnToWords pref) *
    Assn.list (rpnAddr + outPos) (rpnToWords [ins]) =
      Assn.list rpnAddr (rpnToWords (pref ++ [ins])) := by
  rw [rpnToWords_append, Assn.list_append, length_rpnToWords, ← hout]

private lemma append_rpn_two_eq (rpnAddr outPos : ℕ) (pref : List RpnInstr) (i₁ i₂ : RpnInstr)
    (hout : outPos = 4 * pref.length) :
    Assn.list rpnAddr (rpnToWords pref) *
    Assn.list (rpnAddr + outPos) (rpnToWords [i₁]) *
    Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [i₂]) =
      Assn.list rpnAddr (rpnToWords (pref ++ [i₁, i₂])) := by
  have h1 := append_rpn_one_eq rpnAddr outPos pref i₁ hout
  have h2 := append_rpn_one_eq rpnAddr (outPos + 4) (pref ++ [i₁]) i₂ (by simp [hout]; omega)
  rw [h1, h2, List.append_assoc]; rfl

private lemma append_rpn_three_eq (rpnAddr outPos : ℕ) (pref : List RpnInstr) (i₁ i₂ i₃ : RpnInstr)
    (hout : outPos = 4 * pref.length) :
    Assn.list rpnAddr (rpnToWords pref) *
    Assn.list (rpnAddr + outPos) (rpnToWords [i₁]) *
    Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [i₂]) *
    Assn.list (rpnAddr + (outPos + 8)) (rpnToWords [i₃]) =
      Assn.list rpnAddr (rpnToWords (pref ++ [i₁, i₂, i₃])) := by
  have h12 := append_rpn_two_eq rpnAddr outPos pref i₁ i₂ hout
  have h3 := append_rpn_one_eq rpnAddr (outPos + 8) (pref ++ [i₁, i₂]) i₃ (by simp [hout]; omega)
  rw [h12, h3, List.append_assoc]; rfl

private lemma assn_list8_eq (a x0 x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    Assn.list a [x0, x1, x2, x3, x4, x5, x6, x7] =
      ((a + 0) ↦ x0) * ((a + 1) ↦ x1) * ((a + 2) ↦ x2) * ((a + 3) ↦ x3) *
      ((a + 4) ↦ x4) * ((a + 5) ↦ x5) * ((a + 6) ↦ x6) * ((a + 7) ↦ x7) := by
  simp only [Assn.list, mul_one, Nat.add_zero, Nat.add_assoc, ← mul_assoc]

private lemma pc_se_finish {w : ℕ} {p : Program} {names : List String}
    {l : List ℕ} {stAddr pos' outPos' sp' m' vSp' eSp' vsSp' esSp' : ℕ}
    (h4 : argRegs l 4 = stAddr) (h5 : argRegs l 5 = pos') (h6 : argRegs l 6 = outPos')
    (h7 : argRegs l 7 = sp') (h8 : argRegs l 8 = m') (h9 : argRegs l 9 = vSp')
    (h10 : argRegs l 10 = eSp') (h11 : argRegs l 11 = vsSp') (h12 : argRegs l 12 = esSp')
    {c : ℤ} {Hs : List Assn} {a0 a1 a2 a3 a4 a5 a6 a7 : ℕ}
    {Q : Outcome → Regs → Assn} {Hst : Assn}
    (hperm : Hs.prod = Assn.list stAddr [a0, a1, a2, a3, a4, a5, a6, a7] * Hst)
    (hst : stAddr + 8 < 2 ^ w) (hc : (50 : ℤ) ≤ c)
    (hpost : Assn.list stAddr [pos', outPos', sp', m', vSp', eSp', vsSp', esSp'] * Hst ≤
      Q (Outcome.returned 0) (argRegs l)) :
    SE w p names l c Hs
      (Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 0)) (Expr.reg 5) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 1)) (Expr.reg 6) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 2)) (Expr.reg 7) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 3)) (Expr.reg 8) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 4)) (Expr.reg 9) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 5)) (Expr.reg 10) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 6)) (Expr.reg 11) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 7)) (Expr.reg 12) ;;
        Stmt.ret (Expr.const 0))
      Q := by
  have hpre : SE w p names l c
      [(stAddr + 0) ↦ a0, (stAddr + 1) ↦ a1, (stAddr + 2) ↦ a2, (stAddr + 3) ↦ a3,
       (stAddr + 4) ↦ a4, (stAddr + 5) ↦ a5, (stAddr + 6) ↦ a6, (stAddr + 7) ↦ a7, Hst]
      (Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 0)) (Expr.reg 5) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 1)) (Expr.reg 6) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 2)) (Expr.reg 7) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 3)) (Expr.reg 8) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 4)) (Expr.reg 9) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 5)) (Expr.reg 10) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 6)) (Expr.reg 11) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 7)) (Expr.reg 12) ;;
        Stmt.ret (Expr.const 0))
      Q := by
    refine se_store_offset (pre := []) h4 h5 (by omega) (by omega) ?_
    refine se_store_offset (pre := [(stAddr + 0) ↦ pos']) h4 h6 (by omega) (by omega) ?_
    refine se_store_offset (pre := [(stAddr + 0) ↦ pos', (stAddr + 1) ↦ outPos']) h4 h7 (by omega) (by omega) ?_
    refine se_store_offset (pre := [(stAddr + 0) ↦ pos', (stAddr + 1) ↦ outPos', (stAddr + 2) ↦ sp'])
      h4 h8 (by omega) (by omega) ?_
    refine se_store_offset (pre := [(stAddr + 0) ↦ pos', (stAddr + 1) ↦ outPos', (stAddr + 2) ↦ sp', (stAddr + 3) ↦ m'])
      h4 h9 (by omega) (by omega) ?_
    refine se_store_offset (pre := [(stAddr + 0) ↦ pos', (stAddr + 1) ↦ outPos', (stAddr + 2) ↦ sp', (stAddr + 3) ↦ m',
      (stAddr + 4) ↦ vSp']) h4 h10 (by omega) (by omega) ?_
    refine se_store_offset (pre := [(stAddr + 0) ↦ pos', (stAddr + 1) ↦ outPos', (stAddr + 2) ↦ sp', (stAddr + 3) ↦ m',
      (stAddr + 4) ↦ vSp', (stAddr + 5) ↦ eSp']) h4 h11 (by omega) (by omega) ?_
    refine se_store_offset (pre := [(stAddr + 0) ↦ pos', (stAddr + 1) ↦ outPos', (stAddr + 2) ↦ sp', (stAddr + 3) ↦ m',
      (stAddr + 4) ↦ vSp', (stAddr + 5) ↦ eSp', (stAddr + 6) ↦ vsSp']) h4 h12 (by omega) (by omega) ?_
    apply SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl
    have hcr : $ (c - 6 - 6 - 6 - 6 - 6 - 6 - 6 - 6 - ↑((Expr.const 0).size + 1)) ≤ Assn.gc :=
      Assn.credits_le_gc (by simp [Expr.size]; omega)
    have hlist : ([(stAddr + 0) ↦ pos', (stAddr + 1) ↦ outPos', (stAddr + 2) ↦ sp', (stAddr + 3) ↦ m',
        (stAddr + 4) ↦ vSp', (stAddr + 5) ↦ eSp', (stAddr + 6) ↦ vsSp', (stAddr + 7) ↦ esSp', Hst] : List Assn).prod =
        Assn.list stAddr [pos', outPos', sp', m', vSp', eSp', vsSp', esSp'] * Hst := by
      simp only [List.prod_cons, List.prod_nil, mul_one, assn_list8_eq]; ac_rfl
    simp only [List.cons_append, List.nil_append]
    rw [hlist, mul_comm]
    exact Assn.mul_le_mul_of_le hpost hcr
  refine hpre.tri.mono_pre fun _ => le_of_eq ?_
  simp only [List.prod_cons, List.prod_nil, mul_one, hperm, assn_list8_eq]; ac_rfl

private lemma pc_post_close {cap maxRpn phiAddr stkBase rpnAddr stAddr pos' outPos1 freeAddr remFree
    s0 s1 s2 s3 s4 s5 s6 s7 lenTags1 m1 v1 e1 vs1 es1 : ℕ}
    {code tb vb eb vsb esb : List ℕ} {bufs1 : StackBufs} {pref' pref1 : List RpnInstr}
    {P0 : Prop} (hP0 : P0)
    (hs0 : s0 = pos') (hs1 : s1 = outPos1) (hs2 : s2 = lenTags1)
    (hs3 : s3 = m1) (hs4 : s4 = v1) (hs5 : s5 = e1)
    (hs6 : s6 = vs1) (hs7 : s7 = es1)
    (htb : tb = bufs1.tBuf) (hvb : vb = bufs1.vBuf) (heb : eb = bufs1.eBuf)
    (hvsb : vsb = bufs1.vsBuf) (hesb : esb = bufs1.esBuf)
    (hpref : pref' = pref1)
    (hfreeAddr : freeAddr = rpnAddr + outPos1)
    (hfree : remFree = maxRpn - outPos1) :
    Assn.list stAddr [s0, s1, s2, s3, s4, s5, s6, s7] *
      (Assn.list phiAddr code *
        (Assn.list stkBase tb * Assn.list (stkBase + cap) vb *
          Assn.list (stkBase + 2 * cap) eb * Assn.list (stkBase + 3 * cap) vsb *
          Assn.list (stkBase + 4 * cap) esb) *
        Assn.list rpnAddr (rpnToWords pref') *
        Assn.free freeAddr remFree) ≤
      ⨆ (phiAddr_1 : ℕ) (stkBase_1 : ℕ) (rpnAddr_1 : ℕ) (stAddr_1 : ℕ),
        ⌜[phiAddr, stkBase, cap, rpnAddr, stAddr] = [phiAddr_1, stkBase_1, cap, rpnAddr_1, stAddr_1] ∧ P0⌝ *
        Assn.list phiAddr_1 code *
        stackBufsAssn stkBase_1 cap bufs1 *
        Assn.list rpnAddr_1 (rpnToWords pref1) *
        Assn.free (rpnAddr_1 + outPos1) (maxRpn - outPos1) *
        Assn.list stAddr_1 [pos', outPos1, lenTags1, m1, v1, e1, vs1, es1] := by
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, htb, hvb, heb, hvsb, hesb, hpref, hfreeAddr, hfree]
  refine le_trans ?_
    (Assn.le_iSup_of phiAddr (Assn.le_iSup_of stkBase (Assn.le_iSup_of rpnAddr (Assn.le_iSup_of stAddr le_rfl))))
  change Assn.list stAddr [pos', outPos1, lenTags1, m1, v1, e1, vs1, es1] *
      (Assn.list phiAddr code * stackBufsAssn stkBase cap bufs1 *
        Assn.list rpnAddr (rpnToWords pref1) * Assn.free (rpnAddr + outPos1) (maxRpn - outPos1)) ≤ _
  have hre : ∀ (P : Prop) (a b c d e : Assn),
      ⌜P⌝ * a * b * c * d * e = ⌜P⌝ * (e * (a * b * c * d)) := fun _ _ _ _ _ _ => by ac_rfl
  rw [hre]
  exact Assn.le_pure_mul ⟨rfl, hP0⟩ le_rfl

private lemma int_le_dec {a b : ℤ} (h : decide (a ≤ b) = true) : a ≤ b := of_decide_eq_true h
private lemma nat_ne_dec {a b : ℕ} (h : decide (a ≠ b) = true) : a ≠ b := of_decide_eq_true h
private lemma nat_lt_pow100 {w k : ℕ} (hk : decide (k < 100) = true) (hw : 100 < 2 ^ w) : k < 2 ^ w :=
  Nat.lt_trans (of_decide_eq_true hk) hw
private lemma len_app2 (l : List ℕ) (a b : ℕ) : l.length + 2 = (l ++ [a, b]).length := by simp
private lemma len_app3 (l : List ℕ) (a b c : ℕ) : l.length + 3 = (l ++ [a, b, c]).length := by simp
private lemma len_snoc (l : List ℕ) (a : ℕ) : l.length + 1 = (l ++ [a]).length := by simp
private lemma add_4_4_eq (x : ℕ) : x + 4 + 4 = x + 8 := Nat.add_assoc x 4 4
private lemma add_rpn_8 (r x : ℕ) : r + (x + 4 + 4) = r + (x + 8) := congrArg (r + ·) (Nat.add_assoc x 4 4)
private lemma sub_sub_8 (m x : ℕ) : m - x - 4 - 4 = m - (x + 8) := by
  rw [Nat.sub_sub, Nat.sub_sub]
private lemma add_4_3 (x : ℕ) : x + 4 + 4 + 4 = x + 4 * 3 := by
  rw [Nat.add_assoc, Nat.add_assoc]
private lemma add_rpn_4_3 (r x : ℕ) : r + (x + 4 + 4 + 4) = r + (x + 4 * 3) := congrArg (r + ·) (add_4_3 x)
private lemma sub_sub_4_3 (m x : ℕ) : m - x - 4 - 4 - 4 = m - (x + 4 * 3) := by
  rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
private lemma add_4_2 (x : ℕ) : x + 4 + 4 = x + 4 * 2 := Nat.add_assoc x 4 4
private lemma add_rpn_4_2 (r x : ℕ) : r + (x + 4 + 4) = r + (x + 4 * 2) := congrArg (r + ·) (Nat.add_assoc x 4 4)
private lemma sub_sub_4_2 (m x : ℕ) : m - x - 4 - 4 = m - (x + 4 * 2) := by
  rw [Nat.sub_sub, Nat.sub_sub]

private lemma pc_perm_no_emit (a1 s1 s2 s3 s4 s5 a3 a4 a5 : Assn) :
    ([a1, s1, s2, s3, s4, s5, a3, a4, a5] : List Assn).prod =
    a5 * (a1 * (s1 * s2 * s3 * s4 * s5) * a3 * a4) := by
  simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl

private lemma pc_perm_emit (a1 s1 s2 s3 s4 s5 a3 a5 a4 : Assn) :
    ([a1, s1, s2, s3, s4, s5, a3, a5, a4] : List Assn).prod =
    a5 * (a1 * (s1 * s2 * s3 * s4 * s5) * a3 * a4) := by
  simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl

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
  unfold stateBlock at *
  sep_words
  refine steps_se_hide_Q fun Qpost hQpost => ?_
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst pos_1; subst outPos_1; subst sp; subst m; subst vSp; subst eSp; subst vsSp; subst esSp
  have hcomp : ∃ t0 rest, φ.encodeBody = t0 :: rest := by
    cases φ with
    | vEq _ _ | eEq _ _ | inc _ _ | vLab _ _ | eLab _ _ | vMem _ _ | eMem _ _ | bot =>
      simp [Formula.size] at hsz
    | neg _ | and _ _ | exV _ | exE _ | exVS _ | exES _ => exact ⟨_, _, rfl⟩
  rcases hcomp with ⟨t0, restEnc, henc⟩
  have hdrop1 : code.drop pos = t0 :: (restEnc ++ remEnc) := by rw [hdrop, henc]; rfl
  obtain ⟨hpos_lt, htag⟩ := list_getElem_of_drop_eq_cons hdrop1
  sep_step; rw [htag]
  sep_step -- pos := pos + 1
  have h1w : 1 < 2 ^ w := nat_lt_pow100 rfl hw100
  have h8w : 8 < 2 ^ w := nat_lt_pow100 rfl hw100
  have h9w : 9 < 2 ^ w := nat_lt_pow100 rfl hw100
  have h10w : 10 < 2 ^ w := nat_lt_pow100 rfl hw100
  have h11w : 11 < 2 ^ w := nat_lt_pow100 rfl hw100
  have h12w : 12 < 2 ^ w := nat_lt_pow100 rfl hw100
  sep_apply (show stackBufsAssn stkBase cap bufs =
      Assn.list stkBase bufs.tBuf *
      Assn.list (stkBase + cap) bufs.vBuf *
      Assn.list (stkBase + 2 * cap) bufs.eBuf *
      Assn.list (stkBase + 3 * cap) bufs.vsBuf *
      Assn.list (stkBase + 4 * cap) bufs.esBuf from rfl)
  cases φ with
  | vEq _ _ | eEq _ _ | inc _ _ | vLab _ _ | eLab _ _ | vMem _ _ | eMem _ _ | bot =>
    simp [Formula.size] at hsz
  | neg ψ =>
    simp only [Formula.encodeBody, List.cons.injEq] at henc; rcases henc with ⟨rfl, -⟩
    refine se_cond_eq_true 8 rfl h8w h1w rfl ?_
    sep_step; sep_step; sep_step; sep_step; sep_step
    subst sp
    subst hQpost
    refine pc_se_finish rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (pc_perm_no_emit _ _ _ _ _ _ _ _ _) hst (int_le_dec rfl) ?_
    dsimp only [compNext, Outcome.value]
    exact pc_post_close rfl rfl rfl (len_app2 tags 1 0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | and ψ₁ ψ₂ =>
    simp only [Formula.encodeBody, List.cons.injEq] at henc; rcases henc with ⟨rfl, -⟩
    refine se_cond_eq_false 9 rfl h8w (nat_ne_dec rfl) ?_
    refine se_cond_eq_true 9 rfl h9w h1w rfl ?_
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    subst sp
    subst hQpost
    refine pc_se_finish rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (pc_perm_no_emit _ _ _ _ _ _ _ _ _) hst (int_le_dec rfl) ?_
    dsimp only [compNext, Outcome.value]
    exact pc_post_close rfl rfl rfl (len_app3 tags 2 0 0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | exV ψ =>
    simp only [Formula.encodeBody, List.cons.injEq] at henc; rcases henc with ⟨rfl, -⟩
    refine se_cond_eq_false 10 rfl h8w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 10 rfl h9w (nat_ne_dec rfl) ?_
    sep_step; sep_step
    refine se_cond_eq_true 10 rfl h10w h1w rfl ?_
    sep_step
    sep_step from ((2, env.m + 1, 0, 0), outPos, maxRpn - outPos)
    sep_step
    sep_step from ((13, env.m + 1, 0, 0), outPos + 4, maxRpn - (outPos + 4))
    sep_apply append_rpn_two_eq rpnAddr outPos pref (RpnInstr.isSingleton (env.m + 1) 0)
      (RpnInstr.labPred 3 (env.m + 1) 0 0) hout
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    subst m1; subst vSp; subst sp; subst outPos_1
    subst hQpost
    refine pc_se_finish rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (pc_perm_emit _ _ _ _ _ _ _ _ _) hst (int_le_dec rfl) ?_
    dsimp only [compNext, BirthEnv.pushV, Outcome.value]
    exact pc_post_close rfl rfl (add_4_4_eq outPos) (len_app2 tags 3 0) rfl (len_snoc env.vB env.m)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (add_rpn_8 rpnAddr outPos) (sub_sub_8 maxRpn outPos)
  | exE ψ =>
    simp only [Formula.encodeBody, List.cons.injEq] at henc; rcases henc with ⟨rfl, -⟩
    refine se_cond_eq_false 11 rfl h8w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 11 rfl h9w (nat_ne_dec rfl) ?_
    sep_step; sep_step
    refine se_cond_eq_false 11 rfl h10w (nat_ne_dec rfl) ?_
    refine se_cond_eq_true 11 rfl h11w h1w rfl ?_
    sep_step
    sep_step from ((2, env.m + 1, 0, 0), outPos, maxRpn - outPos)
    sep_step
    sep_step from ((14, env.m + 1, 0, 0), outPos + 4, maxRpn - (outPos + 4))
    sep_apply append_rpn_two_eq rpnAddr outPos pref (RpnInstr.isSingleton (env.m + 1) 0)
      (RpnInstr.labPred 4 (env.m + 1) 0 0) hout
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    subst m1; subst eSp; subst sp; subst outPos_1
    subst hQpost
    refine pc_se_finish rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (pc_perm_emit _ _ _ _ _ _ _ _ _) hst (int_le_dec rfl) ?_
    dsimp only [compNext, BirthEnv.pushE, Outcome.value]
    exact pc_post_close rfl rfl (add_4_4_eq outPos) (len_app2 tags 4 0) rfl rfl (len_snoc env.eB env.m)
      rfl rfl rfl rfl rfl rfl rfl rfl (add_rpn_8 rpnAddr outPos) (sub_sub_8 maxRpn outPos)
  | exVS ψ =>
    simp only [Formula.encodeBody, List.cons.injEq] at henc; rcases henc with ⟨rfl, -⟩
    refine se_cond_eq_false 12 rfl h8w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 12 rfl h9w (nat_ne_dec rfl) ?_
    sep_step; sep_step
    refine se_cond_eq_false 12 rfl h10w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 12 rfl h11w (nat_ne_dec rfl) ?_
    refine se_cond_eq_true 12 rfl h12w h1w rfl ?_
    sep_step
    sep_step from ((13, env.m + 1, 0, 0), outPos, maxRpn - outPos)
    sep_apply append_rpn_one_eq rpnAddr outPos pref (RpnInstr.labPred 3 (env.m + 1) 0 0) hout
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    subst m1; subst vsSp; subst sp
    subst hQpost
    refine pc_se_finish rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (pc_perm_emit _ _ _ _ _ _ _ _ _) hst (int_le_dec rfl) ?_
    dsimp only [compNext, BirthEnv.pushVS, Outcome.value]
    exact pc_post_close rfl rfl rfl (len_app2 tags 5 0) rfl rfl rfl (len_snoc env.vsB env.m)
      rfl rfl rfl rfl rfl rfl rfl rfl (Nat.sub_sub ..)
  | exES ψ =>
    simp only [Formula.encodeBody, List.cons.injEq] at henc; rcases henc with ⟨rfl, -⟩
    refine se_cond_eq_false 13 rfl h8w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 13 rfl h9w (nat_ne_dec rfl) ?_
    sep_step; sep_step
    refine se_cond_eq_false 13 rfl h10w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 13 rfl h11w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 13 rfl h12w (nat_ne_dec rfl) ?_
    sep_step
    sep_step from ((14, env.m + 1, 0, 0), outPos, maxRpn - outPos)
    sep_apply append_rpn_one_eq rpnAddr outPos pref (RpnInstr.labPred 4 (env.m + 1) 0 0) hout
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    subst m1; subst esSp; subst sp
    subst hQpost
    refine pc_se_finish rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (pc_perm_emit _ _ _ _ _ _ _ _ _) hst (int_le_dec rfl) ?_
    dsimp only [compNext, BirthEnv.pushES, Outcome.value]
    exact pc_post_close rfl rfl rfl (len_app2 tags 6 0) rfl rfl rfl rfl (len_snoc env.esB env.m)
      rfl rfl rfl rfl rfl rfl rfl (Nat.sub_sub ..)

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

private lemma ect_se_finish {w : ℕ} {p : Program} {names : List String}
    {l : List ℕ} {stAddr outPos' m' vSp' eSp' vsSp' esSp' : ℕ}
    (h1 : argRegs l 1 = stAddr) (h3 : argRegs l 3 = outPos') (h4 : argRegs l 4 = m')
    (h5 : argRegs l 5 = vSp') (h6 : argRegs l 6 = eSp') (h7 : argRegs l 7 = vsSp')
    (h8 : argRegs l 8 = esSp')
    {c : ℤ} {Hs : List Assn} {a0 a1 a2 a3 a4 a5 a6 a7 : ℕ}
    {Q : Outcome → Regs → Assn} {Hst : Assn}
    (hperm : Hs.prod = Assn.list stAddr [a0, a1, a2, a3, a4, a5, a6, a7] * Hst)
    (hst : stAddr + 8 < 2 ^ w) (hc : (38 : ℤ) ≤ c)
    (hpost : Assn.list stAddr [a0, outPos', a2, m', vSp', eSp', vsSp', esSp'] * Hst ≤
      Q (Outcome.returned 0) (argRegs l)) :
    SE w p names l c Hs
      (Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 1)) (Expr.reg 3) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 3)) (Expr.reg 4) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 4)) (Expr.reg 5) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 5)) (Expr.reg 6) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 6)) (Expr.reg 7) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 7)) (Expr.reg 8) ;;
        Stmt.ret (Expr.const 0))
      Q := by
  have hpre : SE w p names l c
      [(stAddr + 0) ↦ a0, (stAddr + 1) ↦ a1, (stAddr + 2) ↦ a2, (stAddr + 3) ↦ a3,
       (stAddr + 4) ↦ a4, (stAddr + 5) ↦ a5, (stAddr + 6) ↦ a6, (stAddr + 7) ↦ a7, Hst]
      (Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 1)) (Expr.reg 3) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 3)) (Expr.reg 4) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 4)) (Expr.reg 5) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 5)) (Expr.reg 6) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 6)) (Expr.reg 7) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 7)) (Expr.reg 8) ;;
        Stmt.ret (Expr.const 0))
      Q := by
    refine se_store_offset (pre := [(stAddr + 0) ↦ a0]) h1 h3 (by omega) (by omega) ?_
    refine se_store_offset (pre := [(stAddr + 0) ↦ a0, (stAddr + 1) ↦ outPos', (stAddr + 2) ↦ a2])
      h1 h4 (by omega) (by omega) ?_
    refine se_store_offset (pre := [(stAddr + 0) ↦ a0, (stAddr + 1) ↦ outPos', (stAddr + 2) ↦ a2, (stAddr + 3) ↦ m'])
      h1 h5 (by omega) (by omega) ?_
    refine se_store_offset (pre := [(stAddr + 0) ↦ a0, (stAddr + 1) ↦ outPos', (stAddr + 2) ↦ a2, (stAddr + 3) ↦ m',
      (stAddr + 4) ↦ vSp']) h1 h6 (by omega) (by omega) ?_
    refine se_store_offset (pre := [(stAddr + 0) ↦ a0, (stAddr + 1) ↦ outPos', (stAddr + 2) ↦ a2, (stAddr + 3) ↦ m',
      (stAddr + 4) ↦ vSp', (stAddr + 5) ↦ eSp']) h1 h7 (by omega) (by omega) ?_
    refine se_store_offset (pre := [(stAddr + 0) ↦ a0, (stAddr + 1) ↦ outPos', (stAddr + 2) ↦ a2, (stAddr + 3) ↦ m',
      (stAddr + 4) ↦ vSp', (stAddr + 5) ↦ eSp', (stAddr + 6) ↦ vsSp']) h1 h8 (by omega) (by omega) ?_
    apply SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl
    have hcr : $ (c - 6 - 6 - 6 - 6 - 6 - 6 - ↑((Expr.const 0).size + 1)) ≤ Assn.gc :=
      Assn.credits_le_gc (by simp [Expr.size]; omega)
    have hlist : ([(stAddr + 0) ↦ a0, (stAddr + 1) ↦ outPos', (stAddr + 2) ↦ a2, (stAddr + 3) ↦ m',
        (stAddr + 4) ↦ vSp', (stAddr + 5) ↦ eSp', (stAddr + 6) ↦ vsSp', (stAddr + 7) ↦ esSp', Hst] : List Assn).prod =
        Assn.list stAddr [a0, outPos', a2, m', vSp', eSp', vsSp', esSp'] * Hst := by
      simp only [List.prod_cons, List.prod_nil, mul_one, assn_list8_eq]; ac_rfl
    simp only [List.cons_append, List.nil_append]
    rw [hlist, mul_comm]
    exact Assn.mul_le_mul_of_le hpost hcr
  refine hpre.tri.mono_pre fun _ => le_of_eq ?_
  simp only [List.prod_cons, List.prod_nil, mul_one, hperm, assn_list8_eq]; ac_rfl

private lemma ect_post_close {taskTag pos maxRpn rpnAddr stAddr outPos1 freeAddr remFree
    s0 s1 s2 s3 s4 s5 s6 s7 : ℕ}
    {env0 : BirthEnv} {tags : List ℕ} {pref ins' ins1 : List RpnInstr}
    {P0 : Prop} (hP0 : P0)
    (hs0 : s0 = pos) (hs1 : s1 = outPos1) (hs2 : s2 = tags.length)
    (hs3 : s3 = env0.m) (hs4 : s4 = env0.vB.length) (hs5 : s5 = env0.eB.length)
    (hs6 : s6 = env0.vsB.length) (hs7 : s7 = env0.esB.length)
    (hins : ins' = ins1)
    (hfreeAddr : freeAddr = rpnAddr + outPos1) (hfree : remFree = maxRpn - outPos1) :
    Assn.list stAddr [s0, s1, s2, s3, s4, s5, s6, s7] *
      (Assn.list rpnAddr (rpnToWords (pref ++ ins')) *
        Assn.free freeAddr remFree) ≤
      ⨆ (rpnAddr_1 : ℕ) (stAddr_1 : ℕ),
        ⌜[rpnAddr, stAddr, taskTag] = [rpnAddr_1, stAddr_1, taskTag] ∧ P0⌝ *
        Assn.list rpnAddr_1 (rpnToWords (pref ++ ins1)) *
        Assn.free (rpnAddr_1 + outPos1) (maxRpn - outPos1) *
        Assn.list stAddr_1 [pos, outPos1, tags.length, env0.m, env0.vB.length, env0.eB.length,
          env0.vsB.length, env0.esB.length] := by
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hins, hfreeAddr, hfree]
  refine le_trans ?_ (Assn.le_iSup_of rpnAddr (Assn.le_iSup_of stAddr le_rfl))
  have hre : ∀ (P : Prop) (a b c : Assn),
      ⌜P⌝ * a * b * c = ⌜P⌝ * (c * (a * b)) := fun _ _ _ _ => by ac_rfl
  rw [hre]
  exact Assn.le_pure_mul ⟨rfl, hP0⟩ le_rfl

private lemma ect_perm_after (a1 a3 a2 : Assn) :
    ([a1, a3, a2] : List Assn).prod = a3 * (a1 * a2) := by
  simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl

private lemma hrem_of_len {outPos maxRpn n : ℕ} {ins : List RpnInstr}
    (hrem : outPos + 4 * ins.length ≤ maxRpn) (hl : ins.length = n) :
    outPos + 4 * n ≤ maxRpn := hl ▸ hrem

private lemma unpushEnv_1 (e : BirthEnv) : unpushEnv 1 e = e := rfl
private lemma unpushEnv_2 (e : BirthEnv) : unpushEnv 2 e = e := rfl
private lemma unpushEnv_3_m (e : BirthEnv) : (unpushEnv 3 e).m - 1 = e.m := Nat.add_sub_cancel e.m 1
private lemma unpushEnv_3_v (e : BirthEnv) : (unpushEnv 3 e).vB.length - 1 = e.vB.length := by
  simp [unpushEnv, BirthEnv.pushV]
private lemma unpushEnv_4_m (e : BirthEnv) : (unpushEnv 4 e).m - 1 = e.m := Nat.add_sub_cancel e.m 1
private lemma unpushEnv_4_e (e : BirthEnv) : (unpushEnv 4 e).eB.length - 1 = e.eB.length := by
  simp [unpushEnv, BirthEnv.pushE]
private lemma unpushEnv_5_m (e : BirthEnv) : (unpushEnv 5 e).m - 1 = e.m := Nat.add_sub_cancel e.m 1
private lemma unpushEnv_5_vs (e : BirthEnv) : (unpushEnv 5 e).vsB.length - 1 = e.vsB.length := by
  simp [unpushEnv, BirthEnv.pushVS]
private lemma unpushEnv_6_m (e : BirthEnv) : (unpushEnv 6 e).m - 1 = e.m := Nat.add_sub_cancel e.m 1
private lemma unpushEnv_6_es (e : BirthEnv) : (unpushEnv 6 e).esB.length - 1 = e.esB.length := by
  simp [unpushEnv, BirthEnv.pushES]

theorem execCloseTask_meets {w : ℕ} {p : Program} {f emitP : ℕ}
    (hp : p.procs[f]? = some (execCloseTask emitP))
    (hemit : Meets w p emitP (emitInstrSpec w)) :
    Meets w p f (execCloseTaskSpec w) := by
  sep_enter ⟨taskTag, env0, tags, pref, pos, outPos, maxRpn⟩
    with ht1 ht6 hout hrem hrpn hst hw100
  dsimp only [execCloseTaskSpec] at *
  unfold stateBlock at *
  sep_words
  refine steps_se_hide_Q fun Qpost hQpost => ?_
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst outPos_1; subst m; subst vSp; subst eSp; subst vsSp; subst esSp
  have h1w : 1 < 2 ^ w := nat_lt_pow100 rfl hw100
  have h2w : 2 < 2 ^ w := nat_lt_pow100 rfl hw100
  have h3w : 3 < 2 ^ w := nat_lt_pow100 rfl hw100
  have h4w : 4 < 2 ^ w := nat_lt_pow100 rfl hw100
  have h5w : 5 < 2 ^ w := nat_lt_pow100 rfl hw100
  rcases (show taskTag = 1 ∨ taskTag = 2 ∨ taskTag = 3 ∨ taskTag = 4 ∨ taskTag = 5 ∨ taskTag = 6 by wr_omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · replace hrem := hrem_of_len hrem (n := 1) rfl
    refine se_cond_eq_true 1 rfl h1w h1w rfl ?_
    sep_step from ((5, 0, 0, 0), outPos, maxRpn - outPos)
    sep_apply append_rpn_one_eq rpnAddr outPos pref RpnInstr.neg hout
    subst hQpost
    refine ect_se_finish rfl rfl rfl rfl rfl rfl rfl
      (ect_perm_after _ _ _) hst (int_le_dec rfl) ?_
    dsimp only [Outcome.value]
    exact ect_post_close rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.sub_sub ..)
  · replace hrem := hrem_of_len hrem (n := 1) rfl
    refine se_cond_eq_false 2 rfl h1w (nat_ne_dec rfl) ?_
    refine se_cond_eq_true 2 rfl h2w h1w rfl ?_
    sep_step from ((6, 0, 0, 0), outPos, maxRpn - outPos)
    sep_apply append_rpn_one_eq rpnAddr outPos pref RpnInstr.and hout
    subst hQpost
    refine ect_se_finish rfl rfl rfl rfl rfl rfl rfl
      (ect_perm_after _ _ _) hst (int_le_dec rfl) ?_
    dsimp only [Outcome.value]
    exact ect_post_close rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.sub_sub ..)
  · replace hrem := hrem_of_len hrem (n := 3) rfl
    refine se_cond_eq_false 3 rfl h1w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 3 rfl h2w (nat_ne_dec rfl) ?_
    sep_step; sep_step
    subst m
    refine se_cond_eq_true 3 rfl h3w h1w rfl ?_
    sep_step; sep_step; sep_step
    subst vSp
    sep_step from ((6, 0, 0, 0), outPos, maxRpn - outPos)
    sep_step
    sep_step from ((6, 0, 0, 0), outPos + 4, maxRpn - (outPos + 4))
    sep_step from ((7, 0, 0, 0), outPos + 8, maxRpn - (outPos + 8))
    sep_apply append_rpn_three_eq rpnAddr outPos pref RpnInstr.and RpnInstr.and RpnInstr.project hout
    subst outPos_2
    subst hQpost
    refine ect_se_finish rfl rfl rfl rfl rfl rfl rfl
      (ect_perm_after _ _ _) hst (int_le_dec rfl) ?_
    dsimp only [Outcome.value]
    exact ect_post_close rfl rfl (add_4_3 outPos) rfl (unpushEnv_3_m env0) (unpushEnv_3_v env0)
      rfl rfl rfl rfl (add_rpn_4_3 rpnAddr outPos) (sub_sub_4_3 maxRpn outPos)
  · replace hrem := hrem_of_len hrem (n := 3) rfl
    refine se_cond_eq_false 4 rfl h1w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 4 rfl h2w (nat_ne_dec rfl) ?_
    sep_step; sep_step
    subst m
    refine se_cond_eq_false 4 rfl h3w (nat_ne_dec rfl) ?_
    refine se_cond_eq_true 4 rfl h4w h1w rfl ?_
    sep_step; sep_step; sep_step
    subst eSp
    sep_step from ((6, 0, 0, 0), outPos, maxRpn - outPos)
    sep_step
    sep_step from ((6, 0, 0, 0), outPos + 4, maxRpn - (outPos + 4))
    sep_step from ((7, 0, 0, 0), outPos + 8, maxRpn - (outPos + 8))
    sep_apply append_rpn_three_eq rpnAddr outPos pref RpnInstr.and RpnInstr.and RpnInstr.project hout
    subst outPos_2
    subst hQpost
    refine ect_se_finish rfl rfl rfl rfl rfl rfl rfl
      (ect_perm_after _ _ _) hst (int_le_dec rfl) ?_
    dsimp only [Outcome.value]
    exact ect_post_close rfl rfl (add_4_3 outPos) rfl (unpushEnv_4_m env0) rfl (unpushEnv_4_e env0)
      rfl rfl rfl (add_rpn_4_3 rpnAddr outPos) (sub_sub_4_3 maxRpn outPos)
  · replace hrem := hrem_of_len hrem (n := 2) rfl
    refine se_cond_eq_false 5 rfl h1w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 5 rfl h2w (nat_ne_dec rfl) ?_
    sep_step; sep_step
    subst m
    refine se_cond_eq_false 5 rfl h3w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 5 rfl h4w (nat_ne_dec rfl) ?_
    refine se_cond_eq_true 5 rfl h5w h1w rfl ?_
    sep_step; sep_step; sep_step
    subst vsSp
    sep_step from ((6, 0, 0, 0), outPos, maxRpn - outPos)
    sep_step from ((7, 0, 0, 0), outPos + 4, maxRpn - (outPos + 4))
    sep_apply append_rpn_two_eq rpnAddr outPos pref RpnInstr.and RpnInstr.project hout
    subst outPos_1
    subst hQpost
    refine ect_se_finish rfl rfl rfl rfl rfl rfl rfl
      (ect_perm_after _ _ _) hst (int_le_dec rfl) ?_
    dsimp only [Outcome.value]
    exact ect_post_close rfl rfl (add_4_2 outPos) rfl (unpushEnv_5_m env0) rfl rfl (unpushEnv_5_vs env0)
      rfl rfl (add_rpn_4_2 rpnAddr outPos) (sub_sub_4_2 maxRpn outPos)
  · replace hrem := hrem_of_len hrem (n := 2) rfl
    refine se_cond_eq_false 6 rfl h1w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 6 rfl h2w (nat_ne_dec rfl) ?_
    sep_step; sep_step
    subst m
    refine se_cond_eq_false 6 rfl h3w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 6 rfl h4w (nat_ne_dec rfl) ?_
    refine se_cond_eq_false 6 rfl h5w (nat_ne_dec rfl) ?_
    sep_step; sep_step; sep_step
    subst esSp
    sep_step from ((6, 0, 0, 0), outPos, maxRpn - outPos)
    sep_step from ((7, 0, 0, 0), outPos + 4, maxRpn - (outPos + 4))
    sep_apply append_rpn_two_eq rpnAddr outPos pref RpnInstr.and RpnInstr.project hout
    subst outPos_1
    subst hQpost
    refine ect_se_finish rfl rfl rfl rfl rfl rfl rfl
      (ect_perm_after _ _ _) hst (int_le_dec rfl) ?_
    dsimp only [Outcome.value]
    exact ect_post_close rfl rfl (add_4_2 outPos) rfl (unpushEnv_6_m env0) rfl rfl rfl (unpushEnv_6_es env0)
      rfl (add_rpn_4_2 rpnAddr outPos) (sub_sub_4_2 maxRpn outPos)

end MinorDecomp.Mso
