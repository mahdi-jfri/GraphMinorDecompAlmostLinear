module

public import MinorDecomp.Mso.RpnCompileBase
import WordRAM.Sep.Tactic
import WordRAM.Syntax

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
  unfold stackBufsAssn stateBlock at *
  sep_words
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst pos_1; subst outPos_1; subst m; subst vSp; subst eSp; subst vsSp; subst esSp
  cases φ with
  | neg ψ | exV ψ | exE ψ | exVS ψ | exES ψ =>
    have := formula_size_pos ψ; simp [Formula.size] at hsz; wr_omega
  | and ψ₁ ψ₂ =>
    have := formula_size_pos ψ₁; have := formula_size_pos ψ₂; simp [Formula.size] at hsz; wr_omega
  | bot =>
    simp only [Formula.encodeBody, List.cons_append, List.nil_append, rpnOfFormula,
      List.length_singleton, Nat.mul_one] at hdrop hrem ⊢
    obtain ⟨hpos_lt, htag⟩ := list_getElem_of_drop_eq_cons hdrop
    sep_step; rw [htag]
    sep_step; sep_step
    sep_step from ((0, env.m, 0, 0), outPos, maxRpn - outPos)
    sep_apply append_rpn_one rpnAddr outPos pref (RpnInstr.bot env.m) hout
    sep_run
  | vEq x y =>
    simp only [Formula.encodeBody, List.cons_append, List.nil_append, rpnOfFormula,
      List.length_cons, List.length_nil] at hdrop hrem ⊢
    obtain ⟨⟨hpos_lt, htag⟩, ⟨hpos1_lt, ha⟩, ⟨hpos2_lt, hb⟩⟩ := list_drop_eq_cons3 hdrop
    have hbx_lt := hμ.v_lt x.1 x.2; have hby_lt := hμ.v_lt y.1 y.2
    have hbx_eq := hμ.v_eq x; have hby_eq := hμ.v_eq y
    have hgx : bufs.vBuf[env.vB.length - 1 - x.1]'(by wr_omega) = env.vB[nv - 1 - x.1]'(by wr_omega) := by
      simpa [hv_m] using list_getElem_of_take_eq hbufs.v_take (show env.vB.length - 1 - x.1 < env.vB.length by wr_omega) (by wr_omega)
    have hgy : bufs.vBuf[env.vB.length - 1 - y.1]'(by wr_omega) = env.vB[nv - 1 - y.1]'(by wr_omega) := by
      simpa [hv_m] using list_getElem_of_take_eq hbufs.v_take (show env.vB.length - 1 - y.1 < env.vB.length by wr_omega) (by wr_omega)
    sep_step; rw [htag]
    sep_step; sep_step; sep_step; rw [ha] at *; subst a
    sep_step; sep_step; rw [hb] at *; subst b
    sep_step; sep_step
    sep_step; sep_step
    sep_step; rw [hgx] at *; subst bx
    sep_step; sep_step; rw [hgy] at *; subst byy
    sep_step from ((1, env.m, env.m - 1 - env.vB[nv - 1 - x.1]'(by wr_omega),
      env.m - 1 - env.vB[nv - 1 - y.1]'(by wr_omega)), outPos, maxRpn - outPos)
    rw [hbx_eq, hby_eq]
    sep_apply append_rpn_one rpnAddr outPos pref (RpnInstr.sub env.m (μ.v x).1 (μ.v y).1) hout
    sep_run
  | eEq e1 e2 =>
    simp only [Formula.encodeBody, List.cons_append, List.nil_append, rpnOfFormula,
      List.length_cons, List.length_nil] at hdrop hrem ⊢
    obtain ⟨⟨hpos_lt, htag⟩, ⟨hpos1_lt, ha⟩, ⟨hpos2_lt, hb⟩⟩ := list_drop_eq_cons3 hdrop
    have hbx_lt := hμ.e_lt e1.1 e1.2; have hby_lt := hμ.e_lt e2.1 e2.2
    have hbx_eq := hμ.e_eq e1; have hby_eq := hμ.e_eq e2
    have hgx : bufs.eBuf[env.eB.length - 1 - e1.1]'(by wr_omega) = env.eB[ne - 1 - e1.1]'(by wr_omega) := by
      simpa [he_m] using list_getElem_of_take_eq hbufs.e_take (show env.eB.length - 1 - e1.1 < env.eB.length by wr_omega) (by wr_omega)
    have hgy : bufs.eBuf[env.eB.length - 1 - e2.1]'(by wr_omega) = env.eB[ne - 1 - e2.1]'(by wr_omega) := by
      simpa [he_m] using list_getElem_of_take_eq hbufs.e_take (show env.eB.length - 1 - e2.1 < env.eB.length by wr_omega) (by wr_omega)
    sep_step; rw [htag]
    sep_step; sep_step; sep_step; rw [ha] at *; subst a
    sep_step; sep_step; rw [hb] at *; subst b
    sep_step; sep_step
    sep_step; sep_step; sep_step
    sep_step; rw [hgx] at *; subst bx
    sep_step; sep_step; rw [hgy] at *; subst byy
    sep_step from ((1, env.m, env.m - 1 - env.eB[ne - 1 - e1.1]'(by wr_omega),
      env.m - 1 - env.eB[ne - 1 - e2.1]'(by wr_omega)), outPos, maxRpn - outPos)
    rw [hbx_eq, hby_eq]
    sep_apply append_rpn_one rpnAddr outPos pref (RpnInstr.sub env.m (μ.e e1).1 (μ.e e2).1) hout
    sep_run
  | inc x e =>
    simp only [Formula.encodeBody, List.cons_append, List.nil_append, rpnOfFormula,
      List.length_cons, List.length_nil] at hdrop hrem ⊢
    obtain ⟨⟨hpos_lt, htag⟩, ⟨hpos1_lt, ha⟩, ⟨hpos2_lt, hb⟩⟩ := list_drop_eq_cons3 hdrop
    have hbx_lt := hμ.v_lt x.1 x.2; have hby_lt := hμ.e_lt e.1 e.2
    have hbx_eq := hμ.v_eq x; have hby_eq := hμ.e_eq e
    have hgx : bufs.vBuf[env.vB.length - 1 - x.1]'(by wr_omega) = env.vB[nv - 1 - x.1]'(by wr_omega) := by
      simpa [hv_m] using list_getElem_of_take_eq hbufs.v_take (show env.vB.length - 1 - x.1 < env.vB.length by wr_omega) (by wr_omega)
    have hgy : bufs.eBuf[env.eB.length - 1 - e.1]'(by wr_omega) = env.eB[ne - 1 - e.1]'(by wr_omega) := by
      simpa [he_m] using list_getElem_of_take_eq hbufs.e_take (show env.eB.length - 1 - e.1 < env.eB.length by wr_omega) (by wr_omega)
    have hinc_len : (rpnInc k env.m (μ.v x).1 (μ.e e).1).length = 150 * (k + 1) + 1 :=
      length_rpnInc ..
    rw [hinc_len] at hrem ⊢
    sep_step; rw [htag]
    sep_step; sep_step; sep_step; rw [ha] at *; subst a
    sep_step; sep_step; rw [hb] at *; subst b
    sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step
    sep_step; rw [hgx] at *; subst bx
    sep_step; sep_step; rw [hgy] at *; subst byy
    have hxv : (μ.v x).1 < env.m := (μ.v x).2
    have hev : (μ.e e).1 < env.m := (μ.e e).2
    sep_step from ((k, env.m, env.m - 1 - env.vB[nv - 1 - x.1]'(by wr_omega),
      env.m - 1 - env.eB[ne - 1 - e.1]'(by wr_omega)), outPos, maxRpn - outPos)
    rw [hbx_eq, hby_eq]
    sep_apply (show
        Assn.list rpnAddr (rpnToWords pref) *
        Assn.list (rpnAddr + outPos) (rpnToWords (rpnInc k env.m (μ.v x).1 (μ.e e).1)) ≤
          Assn.list rpnAddr (rpnToWords (pref ++ rpnInc k env.m (μ.v x).1 (μ.e e).1)) * Assn.gc by
      rw [rpnToWords_append, Assn.list_append, length_rpnToWords, ← hout]; exact Assn.le_mul_gc _)
    sep_run
    simp [List.set, houtPos_1]; wr_omega
  | vLab c x =>
    simp only [Formula.encodeBody, List.cons_append, List.nil_append, rpnOfFormula,
      List.length_cons, List.length_nil] at hdrop hrem ⊢
    obtain ⟨⟨hpos_lt, htag⟩, ⟨hpos1_lt, ha⟩, ⟨hpos2_lt, hb⟩⟩ := list_drop_eq_cons3 hdrop
    have hby_lt := hμ.v_lt x.1 x.2; have hby_eq := hμ.v_eq x
    have hgy : bufs.vBuf[env.vB.length - 1 - x.1]'(by wr_omega) = env.vB[nv - 1 - x.1]'(by wr_omega) := by
      simpa [hv_m] using list_getElem_of_take_eq hbufs.v_take (show env.vB.length - 1 - x.1 < env.vB.length by wr_omega) (by wr_omega)
    sep_step; rw [htag]
    sep_step; sep_step; sep_step; rw [ha] at *; subst a
    sep_step; sep_step; rw [hb] at *; subst b
    sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; rw [hgy] at *; subst byy
    sep_step from ((17, env.m, c.1, env.m - 1 - env.vB[nv - 1 - x.1]'(by wr_omega)), outPos, maxRpn - outPos)
    rw [hby_eq]
    sep_apply append_rpn_one rpnAddr outPos pref (RpnInstr.labPred 7 env.m c.1 (μ.v x).1) hout
    sep_run
  | eLab c e =>
    simp only [Formula.encodeBody, List.cons_append, List.nil_append, rpnOfFormula,
      List.length_cons, List.length_nil] at hdrop hrem ⊢
    obtain ⟨⟨hpos_lt, htag⟩, ⟨hpos1_lt, ha⟩, ⟨hpos2_lt, hb⟩⟩ := list_drop_eq_cons3 hdrop
    have hby_lt := hμ.e_lt e.1 e.2; have hby_eq := hμ.e_eq e
    have hgy : bufs.eBuf[env.eB.length - 1 - e.1]'(by wr_omega) = env.eB[ne - 1 - e.1]'(by wr_omega) := by
      simpa [he_m] using list_getElem_of_take_eq hbufs.e_take (show env.eB.length - 1 - e.1 < env.eB.length by wr_omega) (by wr_omega)
    sep_step; rw [htag]
    sep_step; sep_step; sep_step; rw [ha] at *; subst a
    sep_step; sep_step; rw [hb] at *; subst b
    sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; rw [hgy] at *; subst byy
    sep_step from ((19, env.m, c.1, env.m - 1 - env.eB[ne - 1 - e.1]'(by wr_omega)), outPos, maxRpn - outPos)
    rw [hby_eq]
    sep_apply append_rpn_one rpnAddr outPos pref (RpnInstr.labPred 9 env.m c.1 (μ.e e).1) hout
    sep_run
  | vMem x X =>
    simp only [Formula.encodeBody, List.cons_append, List.nil_append, rpnOfFormula,
      List.length_cons, List.length_nil] at hdrop hrem ⊢
    obtain ⟨⟨hpos_lt, htag⟩, ⟨hpos1_lt, ha⟩, ⟨hpos2_lt, hb⟩⟩ := list_drop_eq_cons3 hdrop
    have hbx_lt := hμ.v_lt x.1 x.2; have hby_lt := hμ.vs_lt X.1 X.2
    have hbx_eq := hμ.v_eq x; have hby_eq := hμ.vs_eq X
    have hgx : bufs.vBuf[env.vB.length - 1 - x.1]'(by wr_omega) = env.vB[nv - 1 - x.1]'(by wr_omega) := by
      simpa [hv_m] using list_getElem_of_take_eq hbufs.v_take (show env.vB.length - 1 - x.1 < env.vB.length by wr_omega) (by wr_omega)
    have hgy : bufs.vsBuf[env.vsB.length - 1 - X.1]'(by wr_omega) = env.vsB[nV - 1 - X.1]'(by wr_omega) := by
      simpa [hvs_m] using list_getElem_of_take_eq hbufs.vs_take (show env.vsB.length - 1 - X.1 < env.vsB.length by wr_omega) (by wr_omega)
    sep_step; rw [htag]
    sep_step; sep_step; sep_step; rw [ha] at *; subst a
    sep_step; sep_step; rw [hb] at *; subst b
    sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; rw [hgx] at *; subst bx
    sep_step; sep_step; rw [hgy] at *; subst byy
    sep_step from ((1, env.m, env.m - 1 - env.vB[nv - 1 - x.1]'(by wr_omega),
      env.m - 1 - env.vsB[nV - 1 - X.1]'(by wr_omega)), outPos, maxRpn - outPos)
    rw [hbx_eq, hby_eq]
    sep_apply append_rpn_one rpnAddr outPos pref (RpnInstr.sub env.m (μ.v x).1 (μ.V X).1) hout
    sep_run
  | eMem e Y =>
    simp only [Formula.encodeBody, List.cons_append, List.nil_append, rpnOfFormula,
      List.length_cons, List.length_nil] at hdrop hrem ⊢
    obtain ⟨⟨hpos_lt, htag⟩, ⟨hpos1_lt, ha⟩, ⟨hpos2_lt, hb⟩⟩ := list_drop_eq_cons3 hdrop
    have hbx_lt := hμ.e_lt e.1 e.2; have hby_lt := hμ.es_lt Y.1 Y.2
    have hbx_eq := hμ.e_eq e; have hby_eq := hμ.es_eq Y
    have hgx : bufs.eBuf[env.eB.length - 1 - e.1]'(by wr_omega) = env.eB[ne - 1 - e.1]'(by wr_omega) := by
      simpa [he_m] using list_getElem_of_take_eq hbufs.e_take (show env.eB.length - 1 - e.1 < env.eB.length by wr_omega) (by wr_omega)
    have hgy : bufs.esBuf[env.esB.length - 1 - Y.1]'(by wr_omega) = env.esB[nE - 1 - Y.1]'(by wr_omega) := by
      simpa [hes_m] using list_getElem_of_take_eq hbufs.es_take (show env.esB.length - 1 - Y.1 < env.esB.length by wr_omega) (by wr_omega)
    sep_step; rw [htag]
    sep_step; sep_step; sep_step; rw [ha] at *; subst a
    sep_step; sep_step; rw [hb] at *; subst b
    sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; rw [hgx] at *; subst bx
    sep_step; sep_step; rw [hgy] at *; subst byy
    sep_step from ((1, env.m, env.m - 1 - env.eB[ne - 1 - e.1]'(by wr_omega),
      env.m - 1 - env.esB[nE - 1 - Y.1]'(by wr_omega)), outPos, maxRpn - outPos)
    rw [hbx_eq, hby_eq]
    sep_apply append_rpn_one rpnAddr outPos pref (RpnInstr.sub env.m (μ.e e).1 (μ.E Y).1) hout
    sep_run

end MinorDecomp.Mso
