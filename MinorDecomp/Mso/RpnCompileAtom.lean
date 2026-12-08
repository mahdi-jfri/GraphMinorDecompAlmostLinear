module

public import MinorDecomp.Mso.RpnCompileBase
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Atomic formula step for the runtime MSO₂-to-RPN compiler (`parseAtom`)

Implements and verifies `parseAtom`, handling all 8 atomic MSO₂ formula tags (`0..7`: `vEq`,
`eEq`, `inc`, `vLab`, `eLab`, `vMem`, `eMem`, `bot`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-- Parse and emit one atomic formula (`tag ∈ {0, …, 7}`), updating `stAddr[0]` (`pos`) and
`stAddr[1]` (`outPos`). -/
wram_def parseAtom (emitP incP : ℕ) (k, phiAddr, stkBase, cap, rpnAddr, stAddr) {
  pos := mem[stAddr + 0]
  outPos := mem[stAddr + 1]
  m := mem[stAddr + 3]
  vSp := mem[stAddr + 4]
  eSp := mem[stAddr + 5]
  vsSp := mem[stAddr + 6]
  esSp := mem[stAddr + 7]
  tag := mem[phiAddr + pos]
  if tag == 7 {
    outPos := emitP(rpnAddr, outPos, 0, m, 0, 0)
    pos := pos + 1
  } else {
    a := mem[phiAddr + (pos + 1)]
    b := mem[phiAddr + (pos + 2)]
    pos := pos + 3
    if tag == 0 {
      bx := mem[(stkBase + cap) + (vSp - 1 - a)]
      byy := mem[(stkBase + cap) + (vSp - 1 - b)]
      outPos := emitP(rpnAddr, outPos, 1, m, m - 1 - bx, m - 1 - byy)
    } else {
      if tag == 1 {
        bx := mem[(stkBase + 2 * cap) + (eSp - 1 - a)]
        byy := mem[(stkBase + 2 * cap) + (eSp - 1 - b)]
        outPos := emitP(rpnAddr, outPos, 1, m, m - 1 - bx, m - 1 - byy)
      } else {
        if tag == 2 {
          bx := mem[(stkBase + cap) + (vSp - 1 - a)]
          byy := mem[(stkBase + 2 * cap) + (eSp - 1 - b)]
          outPos := incP(k, m, m - 1 - bx, m - 1 - byy, rpnAddr, outPos)
        } else {
          if tag == 3 {
            byy := mem[(stkBase + cap) + (vSp - 1 - b)]
            outPos := emitP(rpnAddr, outPos, 17, m, a, m - 1 - byy)
          } else {
            if tag == 4 {
              byy := mem[(stkBase + 2 * cap) + (eSp - 1 - b)]
              outPos := emitP(rpnAddr, outPos, 19, m, a, m - 1 - byy)
            } else {
              if tag == 5 {
                bx := mem[(stkBase + cap) + (vSp - 1 - a)]
                byy := mem[(stkBase + 3 * cap) + (vsSp - 1 - b)]
                outPos := emitP(rpnAddr, outPos, 1, m, m - 1 - bx, m - 1 - byy)
              } else {
                bx := mem[(stkBase + 2 * cap) + (eSp - 1 - a)]
                byy := mem[(stkBase + 4 * cap) + (esSp - 1 - b)]
                outPos := emitP(rpnAddr, outPos, 1, m, m - 1 - bx, m - 1 - byy)
              }
            }
          }
        }
      }
    }
  }
  mem[stAddr + 0] := pos
  mem[stAddr + 1] := outPos
  return 0
}

/-- Step cost bound for `parseAtom`. -/
def parseAtomCost (k : ℕ) : ℕ := 10000 * (k + 1) + 400

/-- Specification of `parseAtom`: given an atomic formula `φ` (`φ.size = 1`) at `code.drop pos`,
consumes `φ.encodeBody` and appends `rpnOfFormula k μ φ`. -/
def parseAtomSpec (w : ℕ) :
    Spec (Σ (_k lv le nv ne nV nE : ℕ) (env : BirthEnv) (_μ : VarMap nv ne nV nE env.m),
      Formula lv le nv ne nV nE × StackBufs × List ℕ × List ℕ × List RpnInstr × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun ⟨k, _lv, _le, _nv, _ne, _nV, _nE, env, μ, φ, bufs, code, tags, pref, remEnc, pos, outPos, cap, maxRpn⟩ args =>
    ⨆ (phiAddr : ℕ) (stkBase : ℕ) (rpnAddr : ℕ) (stAddr : ℕ),
      ⌜args = [k, phiAddr, stkBase, cap, rpnAddr, stAddr] ∧
        env.Matches μ ∧
        env.Balanced ∧
        bufs.Ok cap tags env ∧
        φ.size = 1 ∧
        code.drop pos = φ.encodeBody ++ remEnc ∧
        pos ≤ code.length ∧
        outPos = 4 * pref.length ∧
        outPos + 4 * (rpnOfFormula k μ φ).length ≤ maxRpn ∧
        env.m + 6 < 2 ^ w ∧
        env.m ≤ cap ∧
        tags.length ≤ cap ∧
        k + 1 < 2 ^ w ∧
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
      $ (parseAtomCost k : ℤ)
  post := fun ⟨k, _lv, _le, _nv, _ne, _nV, _nE, env, μ, φ, bufs, code, tags, pref, _remEnc, pos, outPos, cap, maxRpn⟩ args v =>
    ⨆ (phiAddr : ℕ) (stkBase : ℕ) (rpnAddr : ℕ) (stAddr : ℕ),
      let pos' := pos + φ.encodeBody.length
      let pref' := pref ++ rpnOfFormula k μ φ
      let outPos' := outPos + 4 * (rpnOfFormula k μ φ).length
      ⌜args = [k, phiAddr, stkBase, cap, rpnAddr, stAddr] ∧ v = 0⌝ *
      Assn.list phiAddr code *
      stackBufsAssn stkBase cap bufs *
      Assn.list rpnAddr (rpnToWords pref') *
      Assn.free (rpnAddr + outPos') (maxRpn - outPos') *
      Assn.list stAddr (stateBlock pos' outPos' tags env)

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

private lemma pa_se_hide_Q {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Qpost : Outcome → Regs → Assn, Qpost = Q → SE w p names l c Hs s Qpost) :
    SE w p names l c Hs s Q :=
  h Q rfl

private lemma pa_se_finish {w : ℕ} {p : Program} {names : List String}
    {l : List ℕ} {stAddr pos' outPos' : ℕ}
    (h5 : argRegs l 5 = stAddr) (h6 : argRegs l 6 = pos') (h7 : argRegs l 7 = outPos')
    {c : ℤ} {Hs : List Assn} {pos0 outPos0 : ℕ} {tail : List ℕ}
    {Q : Outcome → Regs → Assn} {Hst : Assn}
    (hperm : Hs.prod = Assn.list stAddr (pos0 :: outPos0 :: tail) * Hst)
    (hst : stAddr + 8 < 2 ^ w) (hc : (14 : ℤ) ≤ c)
    (hpost : Assn.list stAddr (pos' :: outPos' :: tail) * Hst ≤
      Q (Outcome.returned 0) (argRegs l)) :
    SE w p names l c Hs
      (Stmt.store (Expr.bin BinOp.add (Expr.reg 5) (Expr.const 0)) (Expr.reg 6) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 5) (Expr.const 1)) (Expr.reg 7) ;;
        Stmt.ret (Expr.const 0))
      Q := by
  have h0w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1w : 1 < 2 ^ w := by omega
  have hst0 : stAddr + 0 < 2 ^ w := by omega
  have hst1 : stAddr + 1 < 2 ^ w := by omega
  have hpre : SE w p names l c
      [stAddr ↦ pos0, (stAddr + 1) ↦ outPos0, Assn.list (stAddr + 2) tail * Hst]
      (Stmt.store (Expr.bin BinOp.add (Expr.reg 5) (Expr.const 0)) (Expr.reg 6) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 5) (Expr.const 1)) (Expr.reg 7) ;;
        Stmt.ret (Expr.const 0))
      Q := by
    refine SE.store_seq (pre := []) (post := [(stAddr + 1) ↦ outPos0, Assn.list (stAddr + 2) tail * Hst])
      (A := stAddr ↦ pos0) (x := stAddr) (v₀ := pos0) (v := pos')
      (upd := fun v => stAddr ↦ v) ⟨1, by rw [mul_one], fun _ => by rw [mul_one]⟩
      (by simpa only [Nat.add_zero] using EvalsTo.add (h5 ▸ EvalsTo.reg 5) (EvalsTo.const h0w) hst0)
      (h6 ▸ EvalsTo.reg 6) rfl rfl ?_
    refine SE.store_seq (pre := [stAddr ↦ pos']) (post := [Assn.list (stAddr + 2) tail * Hst])
      (A := (stAddr + 1) ↦ outPos0) (x := stAddr + 1) (v₀ := outPos0) (v := outPos')
      (upd := fun v => (stAddr + 1) ↦ v) ⟨1, by rw [mul_one], fun _ => by rw [mul_one]⟩
      (EvalsTo.add (h5 ▸ EvalsTo.reg 5) (EvalsTo.const h1w) hst1)
      (h7 ▸ EvalsTo.reg 7) rfl rfl ?_
    apply SE.ret (EvalsTo.const h0w) rfl rfl
    have hcr : $ (c - ↑((Expr.bin BinOp.add (Expr.reg 5) (Expr.const 0)).size + (Expr.reg 6).size + 2) -
        ↑((Expr.bin BinOp.add (Expr.reg 5) (Expr.const 1)).size + (Expr.reg 7).size + 2) -
        ↑((Expr.const 0).size + 1)) ≤ Assn.gc :=
      Assn.credits_le_gc (by simp [Expr.size]; omega)
    have hlist : ([stAddr ↦ pos', (stAddr + 1) ↦ outPos', Assn.list (stAddr + 2) tail * Hst] : List Assn).prod =
        Assn.list stAddr (pos' :: outPos' :: tail) * Hst := by
      simp only [List.prod_cons, List.prod_nil, mul_one, Assn.list, show stAddr + 1 + 1 = stAddr + 2 by omega]
      ac_rfl
    simp only [List.cons_append, List.nil_append]
    rw [hlist, mul_comm]
    exact Assn.mul_le_mul_of_le hpost hcr
  refine hpre.tri.mono_pre fun _ => le_of_eq ?_
  simp only [List.prod_cons, List.prod_nil, mul_one, hperm, Assn.list,
    show stAddr + 1 + 1 = stAddr + 2 by omega]
  ac_rfl

private lemma pa_post_close {k cap maxRpn phiAddr stkBase rpnAddr stAddr pos' outPos' freeAddr remFree pos1 outPos1 : ℕ}
    {bufs : StackBufs} {code tags : List ℕ} {env : BirthEnv} {pref rpn1 : List RpnInstr}
    (hpos' : pos' = pos1) (hout' : outPos' = outPos1)
    (hfreeAddr : freeAddr = rpnAddr + outPos1) (hfree : remFree = maxRpn - outPos1) :
    Assn.list stAddr (stateBlock pos' outPos' tags env) *
      (Assn.list phiAddr code * stackBufsAssn stkBase cap bufs *
        Assn.list rpnAddr (rpnToWords (pref ++ rpn1)) *
        Assn.free freeAddr remFree) ≤
      ⨆ (phiAddr_1 : ℕ) (stkBase_1 : ℕ) (rpnAddr_1 : ℕ) (stAddr_1 : ℕ),
        ⌜[k, phiAddr, stkBase, cap, rpnAddr, stAddr] = [k, phiAddr_1, stkBase_1, cap, rpnAddr_1, stAddr_1] ∧ 0 = 0⌝ *
        Assn.list phiAddr_1 code *
        stackBufsAssn stkBase_1 cap bufs *
        Assn.list rpnAddr_1 (rpnToWords (pref ++ rpn1)) *
        Assn.free (rpnAddr_1 + outPos1) (maxRpn - outPos1) *
        Assn.list stAddr_1 (stateBlock pos1 outPos1 tags env) := by
  subst hpos' hout' hfreeAddr hfree
  refine le_trans ?_
    (Assn.le_iSup_of phiAddr (Assn.le_iSup_of stkBase (Assn.le_iSup_of rpnAddr (Assn.le_iSup_of stAddr le_rfl))))
  have hre : ∀ (P : Prop) (a b c d e : Assn),
      ⌜P⌝ * a * b * c * d * e = ⌜P⌝ * (e * (a * b * c * d)) := fun _ _ _ _ _ _ => by ac_rfl
  rw [hre]
  exact Assn.le_pure_mul ⟨rfl, rfl⟩ le_rfl

private lemma append_rpn_one_eq (rpnAddr outPos : ℕ) (pref : List RpnInstr) (ins : RpnInstr)
    (hout : outPos = 4 * pref.length) :
    Assn.list rpnAddr (rpnToWords pref) *
    Assn.list (rpnAddr + outPos) (rpnToWords [ins]) =
      Assn.list rpnAddr (rpnToWords (pref ++ [ins])) := by
  rw [rpnToWords_append, Assn.list_append, length_rpnToWords, ← hout]

private lemma pa_perm_folded_after (a1 a2 a3 a5 a4 : Assn) :
    (a1 * (a2 * (a3 * (a5 * (a4 * 1))))) = a5 * (a1 * a2 * a3 * a4) := by ac_rfl

private lemma pa_perm_unfolded_after (a1 s1 s2 s3 s4 s5 a3 a5 a4 : Assn) :
    (a1 * (s1 * (s2 * (s3 * (s4 * (s5 * (a3 * (a5 * (a4 * 1))))))))) =
    a5 * (a1 * (s1 * s2 * s3 * s4 * s5) * a3 * a4) := by ac_rfl

set_option maxHeartbeats 800000 in
theorem parseAtom_meets {w : ℕ} {p : Program} {f emitP incP : ℕ}
    (hp : p.procs[f]? = some (parseAtom emitP incP))
    (hemit : Meets w p emitP (emitInstrSpec w))
    (hinc : Meets w p incP ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2.1, x.2.2.2, rpnAddr, outPos])
      (fun x => x.1 + 1 < 2 ^ w ∧ x.2.1 + 6 < 2 ^ w ∧ x.2.2.1 < x.2.1 ∧ x.2.2.2 < x.2.1)
      (fun x => rpnInc x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun x => 600 * (x.1 + 1) + 4)).withCost fun x _ => 10000 * (x.1.1 + 1) + 200)) :
    Meets w p f (parseAtomSpec w) := by
  sep_enter ⟨k, lv, le, nv, ne, nV, nE, env, μ, φ, bufs, code, tags, pref, remEnc, pos, outPos, cap, maxRpn⟩
    with hμ hbal hbufs hsz hdrop hpos hout hrem hm6 hmcap htagscap hk1 hphi hstk hrpn hst hw100
  dsimp only [parseAtomSpec, parseAtomCost] at *
  unfold BirthEnv.Balanced at hbal
  have hvl := hbufs.v_len; have hel := hbufs.e_len; have hvsl := hbufs.vs_len; have hesl := hbufs.es_len
  have hv_m := hμ.v_len; have he_m := hμ.e_len; have hvs_m := hμ.vs_len; have hes_m := hμ.es_len
  unfold stateBlock at *
  sep_words
  refine pa_se_hide_Q fun Qpost hQpost => ?_
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst pos_1; subst outPos_1; subst m; subst vSp; subst eSp; subst vsSp; subst esSp
  -- Handle `bot` first (with `stackBufsAssn` still folded!) vs the 7 binary/unary atoms
  by_cases hbot : φ = Formula.bot
  · subst hbot
    simp only [Formula.encodeBody, List.cons_append, List.nil_append, rpnOfFormula,
      List.length_singleton, Nat.mul_one] at hdrop hrem
    obtain ⟨hpos_lt, htag⟩ := list_getElem_of_drop_eq_cons hdrop
    sep_step; rw [htag]
    sep_step; sep_step
    sep_step from ((0, env.m, 0, 0), outPos, maxRpn - outPos)
    sep_apply append_rpn_one_eq rpnAddr outPos pref (RpnInstr.bot env.m) hout
    sep_step -- pos := pos + 1
    subst hQpost
    refine pa_se_finish rfl rfl rfl (by simp only [List.prod_cons, List.prod_nil]; exact pa_perm_folded_after _ _ _ _ _)
      hst (by wr_omega) ?_
    exact pa_post_close rfl rfl rfl (Nat.sub_sub ..)
  · -- Non-`bot` atomic formula: `φ.encodeBody = [t0, a0, b0]` with `t0 < 7`
    have hnonbot : ∃ t0 a0 b0, t0 < 7 ∧ φ.encodeBody = [t0, a0, b0] := by
      cases φ with
      | bot => exact absurd rfl hbot
      | vEq x y => exact ⟨0, x.1, y.1, by decide, rfl⟩
      | eEq e1 e2 => exact ⟨1, e1.1, e2.1, by decide, rfl⟩
      | inc x e => exact ⟨2, x.1, e.1, by decide, rfl⟩
      | vLab c x => exact ⟨3, c.1, x.1, by decide, rfl⟩
      | eLab c e => exact ⟨4, c.1, e.1, by decide, rfl⟩
      | vMem x X => exact ⟨5, x.1, X.1, by decide, rfl⟩
      | eMem e Y => exact ⟨6, e.1, Y.1, by decide, rfl⟩
      | neg ψ | exV ψ | exE ψ | exVS ψ | exES ψ =>
        have := formula_size_pos ψ; simp [Formula.size] at hsz; wr_omega
      | and ψ₁ ψ₂ =>
        have := formula_size_pos ψ₁; have := formula_size_pos ψ₂; simp [Formula.size] at hsz; wr_omega
    rcases hnonbot with ⟨t0, a0, b0, ht0_lt, henc3⟩
    have hdrop3 : code.drop pos = t0 :: a0 :: b0 :: remEnc := by rw [hdrop, henc3]; rfl
    obtain ⟨⟨hpos_lt, htag⟩, ⟨hpos1_lt, ha⟩, ⟨hpos2_lt, hb⟩⟩ := list_drop_eq_cons3 hdrop3
    -- Execute `tag`, `if tag == 7` (else), `a`, `b`, `pos := pos + 3` ONCE (with `stackBufsAssn` folded!)
    sep_step; rw [htag]
    sep_step; sep_step; sep_step; rw [ha] at *; subst a
    sep_step; sep_step; rw [hb] at *; subst b
    sep_step; sep_step
    have h0w : 0 < 2 ^ w := Nat.two_pow_pos w
    have h1w : 1 < 2 ^ w := by wr_omega
    have h2w : 2 < 2 ^ w := by wr_omega
    have h3w : 3 < 2 ^ w := by wr_omega
    have h4w : 4 < 2 ^ w := by wr_omega
    have h5w : 5 < 2 ^ w := by wr_omega
    -- Now unfold `stackBufsAssn` for the 7 tag branches
    sep_apply (show stackBufsAssn stkBase cap bufs =
        Assn.list stkBase bufs.tBuf *
        Assn.list (stkBase + cap) bufs.vBuf *
        Assn.list (stkBase + 2 * cap) bufs.eBuf *
        Assn.list (stkBase + 3 * cap) bufs.vsBuf *
        Assn.list (stkBase + 4 * cap) bufs.esBuf from rfl)
    cases φ with
    | bot => exact absurd rfl hbot
    | neg ψ | exV ψ | exE ψ | exVS ψ | exES ψ =>
      have := formula_size_pos ψ; simp [Formula.size] at hsz; wr_omega
    | and ψ₁ ψ₂ =>
      have := formula_size_pos ψ₁; have := formula_size_pos ψ₂; simp [Formula.size] at hsz; wr_omega
    | vEq x y =>
      simp only [Formula.encodeBody, List.cons.injEq, and_true] at henc3
      rcases henc3 with ⟨rfl, rfl, rfl⟩
      simp only [rpnOfFormula, List.length_singleton, Nat.mul_one] at hrem
      have hbx_lt := hμ.v_lt x.1 x.2; have hby_lt := hμ.v_lt y.1 y.2
      have hbx_eq := hμ.v_eq x; have hby_eq := hμ.v_eq y
      have hgx : bufs.vBuf[env.vB.length - 1 - x.1]'(by wr_omega) = env.vB[nv - 1 - x.1]'(by wr_omega) := by
        simpa [hv_m] using list_getElem_of_take_eq hbufs.v_take (show env.vB.length - 1 - x.1 < env.vB.length by wr_omega) (by wr_omega)
      have hgy : bufs.vBuf[env.vB.length - 1 - y.1]'(by wr_omega) = env.vB[nv - 1 - y.1]'(by wr_omega) := by
        simpa [hv_m] using list_getElem_of_take_eq hbufs.v_take (show env.vB.length - 1 - y.1 < env.vB.length by wr_omega) (by wr_omega)
      refine se_cond_eq_true 0 rfl h0w h1w rfl ?_
      sep_step; sep_step; rw [hgx] at *; subst bx
      sep_step; sep_step; rw [hgy] at *; subst byy
      sep_step from ((1, env.m, env.m - 1 - env.vB[nv - 1 - x.1]'(by wr_omega),
        env.m - 1 - env.vB[nv - 1 - y.1]'(by wr_omega)), outPos, maxRpn - outPos)
      rw [hbx_eq, hby_eq]
      sep_apply append_rpn_one_eq rpnAddr outPos pref (RpnInstr.sub env.m (μ.v x).1 (μ.v y).1) hout
      subst hQpost
      refine pa_se_finish rfl rfl rfl (by simp only [List.prod_cons, List.prod_nil]; exact pa_perm_unfolded_after _ _ _ _ _ _ _ _ _)
        hst (by wr_omega) ?_
      exact pa_post_close rfl rfl rfl (Nat.sub_sub ..)
    | eEq e1 e2 =>
      simp only [Formula.encodeBody, List.cons.injEq, and_true] at henc3
      rcases henc3 with ⟨rfl, rfl, rfl⟩
      simp only [rpnOfFormula, List.length_singleton, Nat.mul_one] at hrem
      have hbx_lt := hμ.e_lt e1.1 e1.2; have hby_lt := hμ.e_lt e2.1 e2.2
      have hbx_eq := hμ.e_eq e1; have hby_eq := hμ.e_eq e2
      have hgx : bufs.eBuf[env.eB.length - 1 - e1.1]'(by wr_omega) = env.eB[ne - 1 - e1.1]'(by wr_omega) := by
        simpa [he_m] using list_getElem_of_take_eq hbufs.e_take (show env.eB.length - 1 - e1.1 < env.eB.length by wr_omega) (by wr_omega)
      have hgy : bufs.eBuf[env.eB.length - 1 - e2.1]'(by wr_omega) = env.eB[ne - 1 - e2.1]'(by wr_omega) := by
        simpa [he_m] using list_getElem_of_take_eq hbufs.e_take (show env.eB.length - 1 - e2.1 < env.eB.length by wr_omega) (by wr_omega)
      refine se_cond_eq_false 1 rfl h0w (by decide) ?_
      refine se_cond_eq_true 1 rfl h1w h1w rfl ?_
      sep_step; sep_step; rw [hgx] at *; subst bx
      sep_step; sep_step; rw [hgy] at *; subst byy
      sep_step from ((1, env.m, env.m - 1 - env.eB[ne - 1 - e1.1]'(by wr_omega),
        env.m - 1 - env.eB[ne - 1 - e2.1]'(by wr_omega)), outPos, maxRpn - outPos)
      rw [hbx_eq, hby_eq]
      sep_apply append_rpn_one_eq rpnAddr outPos pref (RpnInstr.sub env.m (μ.e e1).1 (μ.e e2).1) hout
      subst hQpost
      refine pa_se_finish rfl rfl rfl (by simp only [List.prod_cons, List.prod_nil]; exact pa_perm_unfolded_after _ _ _ _ _ _ _ _ _)
        hst (by wr_omega) ?_
      exact pa_post_close rfl rfl rfl (Nat.sub_sub ..)
    | inc x e =>
      simp only [Formula.encodeBody, List.cons.injEq, and_true] at henc3
      rcases henc3 with ⟨rfl, rfl, rfl⟩
      have hbx_lt := hμ.v_lt x.1 x.2; have hby_lt := hμ.e_lt e.1 e.2
      have hbx_eq := hμ.v_eq x; have hby_eq := hμ.e_eq e
      have hgx : bufs.vBuf[env.vB.length - 1 - x.1]'(by wr_omega) = env.vB[nv - 1 - x.1]'(by wr_omega) := by
        simpa [hv_m] using list_getElem_of_take_eq hbufs.v_take (show env.vB.length - 1 - x.1 < env.vB.length by wr_omega) (by wr_omega)
      have hgy : bufs.eBuf[env.eB.length - 1 - e.1]'(by wr_omega) = env.eB[ne - 1 - e.1]'(by wr_omega) := by
        simpa [he_m] using list_getElem_of_take_eq hbufs.e_take (show env.eB.length - 1 - e.1 < env.eB.length by wr_omega) (by wr_omega)
      have hinc_len : (rpnInc k env.m (μ.v x).1 (μ.e e).1).length = 150 * (k + 1) + 1 :=
        length_rpnInc ..
      simp only [rpnOfFormula] at hrem
      rw [hinc_len] at hrem
      refine se_cond_eq_false 2 rfl h0w (by decide) ?_
      refine se_cond_eq_false 2 rfl h1w (by decide) ?_
      refine se_cond_eq_true 2 rfl h2w h1w rfl ?_
      sep_step; sep_step; rw [hgx] at *; subst bx
      sep_step; sep_step; rw [hgy] at *; subst byy
      have hxv : (μ.v x).1 < env.m := (μ.v x).2
      have hev : (μ.e e).1 < env.m := (μ.e e).2
      sep_step from ((k, env.m, env.m - 1 - env.vB[nv - 1 - x.1]'(by wr_omega),
        env.m - 1 - env.eB[ne - 1 - e.1]'(by wr_omega)), outPos, maxRpn - outPos)
      rw [hbx_eq, hby_eq]
      sep_apply (show
          Assn.list rpnAddr (rpnToWords pref) *
          Assn.list (rpnAddr + outPos) (rpnToWords (rpnInc k env.m (μ.v x).1 (μ.e e).1)) =
            Assn.list rpnAddr (rpnToWords (pref ++ rpnInc k env.m (μ.v x).1 (μ.e e).1)) by
        rw [rpnToWords_append, Assn.list_append, length_rpnToWords, ← hout])
      subst hQpost
      refine pa_se_finish rfl rfl rfl (by simp only [List.prod_cons, List.prod_nil]; exact pa_perm_unfolded_after _ _ _ _ _ _ _ _ _)
        hst (by wr_omega) ?_
      simp only [rpnOfFormula, hinc_len]
      have h600 : 4 * (150 * (k + 1) + 1) = 600 * (k + 1) + 4 := by rw [Nat.mul_add, ← Nat.mul_assoc]
      rw [h600]
      generalize rpnInc k env.m (μ.v x).1 (μ.e e).1 = incIns
      exact pa_post_close rfl
        (by simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero]; exact houtPos_1)
        rfl (Nat.sub_sub ..)
    | vLab c x =>
      simp only [Formula.encodeBody, List.cons.injEq, and_true] at henc3
      rcases henc3 with ⟨rfl, rfl, rfl⟩
      simp only [rpnOfFormula, List.length_singleton, Nat.mul_one] at hrem
      have hby_lt := hμ.v_lt x.1 x.2; have hby_eq := hμ.v_eq x
      have hgy : bufs.vBuf[env.vB.length - 1 - x.1]'(by wr_omega) = env.vB[nv - 1 - x.1]'(by wr_omega) := by
        simpa [hv_m] using list_getElem_of_take_eq hbufs.v_take (show env.vB.length - 1 - x.1 < env.vB.length by wr_omega) (by wr_omega)
      refine se_cond_eq_false 3 rfl h0w (by decide) ?_
      refine se_cond_eq_false 3 rfl h1w (by decide) ?_
      refine se_cond_eq_false 3 rfl h2w (by decide) ?_
      refine se_cond_eq_true 3 rfl h3w h1w rfl ?_
      sep_step; sep_step; rw [hgy] at *; subst byy
      sep_step from ((17, env.m, c.1, env.m - 1 - env.vB[nv - 1 - x.1]'(by wr_omega)), outPos, maxRpn - outPos)
      rw [hby_eq]
      sep_apply append_rpn_one_eq rpnAddr outPos pref (RpnInstr.labPred 7 env.m c.1 (μ.v x).1) hout
      subst hQpost
      refine pa_se_finish rfl rfl rfl (by simp only [List.prod_cons, List.prod_nil]; exact pa_perm_unfolded_after _ _ _ _ _ _ _ _ _)
        hst (by wr_omega) ?_
      exact pa_post_close rfl rfl rfl (Nat.sub_sub ..)
    | eLab c e =>
      simp only [Formula.encodeBody, List.cons.injEq, and_true] at henc3
      rcases henc3 with ⟨rfl, rfl, rfl⟩
      simp only [rpnOfFormula, List.length_singleton, Nat.mul_one] at hrem
      have hby_lt := hμ.e_lt e.1 e.2; have hby_eq := hμ.e_eq e
      have hgy : bufs.eBuf[env.eB.length - 1 - e.1]'(by wr_omega) = env.eB[ne - 1 - e.1]'(by wr_omega) := by
        simpa [he_m] using list_getElem_of_take_eq hbufs.e_take (show env.eB.length - 1 - e.1 < env.eB.length by wr_omega) (by wr_omega)
      refine se_cond_eq_false 4 rfl h0w (by decide) ?_
      refine se_cond_eq_false 4 rfl h1w (by decide) ?_
      refine se_cond_eq_false 4 rfl h2w (by decide) ?_
      refine se_cond_eq_false 4 rfl h3w (by decide) ?_
      refine se_cond_eq_true 4 rfl h4w h1w rfl ?_
      sep_step; sep_step; rw [hgy] at *; subst byy
      sep_step from ((19, env.m, c.1, env.m - 1 - env.eB[ne - 1 - e.1]'(by wr_omega)), outPos, maxRpn - outPos)
      rw [hby_eq]
      sep_apply append_rpn_one_eq rpnAddr outPos pref (RpnInstr.labPred 9 env.m c.1 (μ.e e).1) hout
      subst hQpost
      refine pa_se_finish rfl rfl rfl (by simp only [List.prod_cons, List.prod_nil]; exact pa_perm_unfolded_after _ _ _ _ _ _ _ _ _)
        hst (by wr_omega) ?_
      exact pa_post_close rfl rfl rfl (Nat.sub_sub ..)
    | vMem x X =>
      simp only [Formula.encodeBody, List.cons.injEq, and_true] at henc3
      rcases henc3 with ⟨rfl, rfl, rfl⟩
      simp only [rpnOfFormula, List.length_singleton, Nat.mul_one] at hrem
      have hbx_lt := hμ.v_lt x.1 x.2; have hby_lt := hμ.vs_lt X.1 X.2
      have hbx_eq := hμ.v_eq x; have hby_eq := hμ.vs_eq X
      have hgx : bufs.vBuf[env.vB.length - 1 - x.1]'(by wr_omega) = env.vB[nv - 1 - x.1]'(by wr_omega) := by
        simpa [hv_m] using list_getElem_of_take_eq hbufs.v_take (show env.vB.length - 1 - x.1 < env.vB.length by wr_omega) (by wr_omega)
      have hgy : bufs.vsBuf[env.vsB.length - 1 - X.1]'(by wr_omega) = env.vsB[nV - 1 - X.1]'(by wr_omega) := by
        simpa [hvs_m] using list_getElem_of_take_eq hbufs.vs_take (show env.vsB.length - 1 - X.1 < env.vsB.length by wr_omega) (by wr_omega)
      refine se_cond_eq_false 5 rfl h0w (by decide) ?_
      refine se_cond_eq_false 5 rfl h1w (by decide) ?_
      refine se_cond_eq_false 5 rfl h2w (by decide) ?_
      refine se_cond_eq_false 5 rfl h3w (by decide) ?_
      refine se_cond_eq_false 5 rfl h4w (by decide) ?_
      refine se_cond_eq_true 5 rfl h5w h1w rfl ?_
      sep_step; sep_step; rw [hgx] at *; subst bx
      sep_step; sep_step; rw [hgy] at *; subst byy
      sep_step from ((1, env.m, env.m - 1 - env.vB[nv - 1 - x.1]'(by wr_omega),
        env.m - 1 - env.vsB[nV - 1 - X.1]'(by wr_omega)), outPos, maxRpn - outPos)
      rw [hbx_eq, hby_eq]
      sep_apply append_rpn_one_eq rpnAddr outPos pref (RpnInstr.sub env.m (μ.v x).1 (μ.V X).1) hout
      subst hQpost
      refine pa_se_finish rfl rfl rfl (by simp only [List.prod_cons, List.prod_nil]; exact pa_perm_unfolded_after _ _ _ _ _ _ _ _ _)
        hst (by wr_omega) ?_
      exact pa_post_close rfl rfl rfl (Nat.sub_sub ..)
    | eMem e Y =>
      simp only [Formula.encodeBody, List.cons.injEq, and_true] at henc3
      rcases henc3 with ⟨rfl, rfl, rfl⟩
      simp only [rpnOfFormula, List.length_singleton, Nat.mul_one] at hrem
      have hbx_lt := hμ.e_lt e.1 e.2; have hby_lt := hμ.es_lt Y.1 Y.2
      have hbx_eq := hμ.e_eq e; have hby_eq := hμ.es_eq Y
      have hgx : bufs.eBuf[env.eB.length - 1 - e.1]'(by wr_omega) = env.eB[ne - 1 - e.1]'(by wr_omega) := by
        simpa [he_m] using list_getElem_of_take_eq hbufs.e_take (show env.eB.length - 1 - e.1 < env.eB.length by wr_omega) (by wr_omega)
      have hgy : bufs.esBuf[env.esB.length - 1 - Y.1]'(by wr_omega) = env.esB[nE - 1 - Y.1]'(by wr_omega) := by
        simpa [hes_m] using list_getElem_of_take_eq hbufs.es_take (show env.esB.length - 1 - Y.1 < env.esB.length by wr_omega) (by wr_omega)
      refine se_cond_eq_false 6 rfl h0w (by decide) ?_
      refine se_cond_eq_false 6 rfl h1w (by decide) ?_
      refine se_cond_eq_false 6 rfl h2w (by decide) ?_
      refine se_cond_eq_false 6 rfl h3w (by decide) ?_
      refine se_cond_eq_false 6 rfl h4w (by decide) ?_
      refine se_cond_eq_false 6 rfl h5w (by decide) ?_
      sep_step; sep_step; rw [hgx] at *; subst bx
      sep_step; sep_step; rw [hgy] at *; subst byy
      sep_step from ((1, env.m, env.m - 1 - env.eB[ne - 1 - e.1]'(by wr_omega),
        env.m - 1 - env.esB[nE - 1 - Y.1]'(by wr_omega)), outPos, maxRpn - outPos)
      rw [hbx_eq, hby_eq]
      sep_apply append_rpn_one_eq rpnAddr outPos pref (RpnInstr.sub env.m (μ.e e).1 (μ.E Y).1) hout
      subst hQpost
      refine pa_se_finish rfl rfl rfl (by simp only [List.prod_cons, List.prod_nil]; exact pa_perm_unfolded_after _ _ _ _ _ _ _ _ _)
        hst (by wr_omega) ?_
      exact pa_post_close rfl rfl rfl (Nat.sub_sub ..)

end MinorDecomp.Mso
