module

public import MinorDecomp.Mso.RpnCompileAtom
public import MinorDecomp.Mso.RpnCompileSteps
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime Word-RAM compiler from encoded MSO₂ queries to RPN (`formulaToRpn`)

This file implements `formulaBodyToRpn`, `emitBigAndLab`, and `formulaToRpn`, assembling the
parameter-free deterministic module `rpnCompileMod` that compiles any encoded MSO₂ query
`φ.encode` in memory into `rpnToWords (rpnOfQuery k φ)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## 1. Main body loop (`formulaBodyToRpn`) -/

/-- Iterative work-stack loop compiling a formula body into RPN instructions. -/
wram_def formulaBodyToRpn (atomP compP closeP : ℕ) (k, phiAddr, stkBase, cap, rpnAddr, stAddr) {
  sp := mem[stAddr + 2]
  while 0 < sp {
    sp := sp - 1
    mem[stAddr + 2] := sp
    taskTag := mem[stkBase + sp]
    if taskTag == 0 {
      pos := mem[stAddr + 0]
      tag := mem[phiAddr + pos]
      if tag < 8 {
        _tmp := atomP(k, phiAddr, stkBase, cap, rpnAddr, stAddr)
      } else {
        _tmp := compP(phiAddr, stkBase, cap, rpnAddr, stAddr)
      }
    } else {
      _tmp := closeP(rpnAddr, stAddr, taskTag)
    }
    sp := mem[stAddr + 2]
  }
  return mem[stAddr + 1]
}

private theorem encodeBody_head_lt8_iff {lv le nv ne nV nE : ℕ} (φ : Formula lv le nv ne nV nE) :
    (∀ hd tl, φ.encodeBody = hd :: tl → (hd < 8 → φ.size = 1) ∧ (8 ≤ hd → 1 < φ.size)) := by
  intro hd tl h
  cases φ with
  | vEq _ _ | eEq _ _ | inc _ _ | vLab _ _ | eLab _ _ | vMem _ _ | eMem _ _ | bot =>
    simp [Formula.encodeBody, Formula.size] at h ⊢; wr_omega
  | neg ψ | exV ψ | exE ψ | exVS ψ | exES ψ =>
    have := formula_size_pos ψ
    simp [Formula.encodeBody, Formula.size] at h ⊢; wr_omega
  | and ψ₁ ψ₂ =>
    have := formula_size_pos ψ₁; have := formula_size_pos ψ₂
    simp [Formula.encodeBody, Formula.size] at h ⊢; wr_omega

/-- Per-iteration cost bound for `formulaBodyToRpn`. -/
def bodyStepCost (k : ℕ) : ℕ := 10000 * (k + 1) + 500

/-- Specification of `formulaBodyToRpn`: drains the entire work stack, returning final
`outPos = 4 * totalRpn.length`. -/
def formulaBodyToRpnSpec (w : ℕ) :
    Spec (Σ (k lv le : ℕ), ParseState k lv le w) where
  pre := fun ⟨k, _lv, _le, s⟩ args =>
    ⌜args = [k, s.phiAddr, s.stkBase, s.cap, s.rpnAddr, s.stAddr] ∧ s.Ok⌝ *
    s.assn *
    $ ((bodyStepCost k * s.steps + 50 : ℕ) : ℤ)
  post := fun ⟨k, _lv, _le, s⟩ args v =>
    ⌜args = [k, s.phiAddr, s.stkBase, s.cap, s.rpnAddr, s.stAddr] ∧
      v = 4 * s.totalRpn.length⌝ *
    Assn.list s.phiAddr s.code *
    Assn.block s.stkBase (5 * s.cap) *
    Assn.list s.rpnAddr (rpnToWords s.totalRpn) *
    Assn.free (s.rpnAddr + 4 * s.totalRpn.length) (s.maxRpn - 4 * s.totalRpn.length) *
    Assn.block s.stAddr 8

private theorem bufs_ok_drop_tag {bufs : StackBufs} {cap : ℕ} {tags0 : List ℕ} {t : ℕ} {env : BirthEnv}
    (h : bufs.Ok cap (tags0 ++ [t]) env) :
    (∀ hlt : tags0.length < bufs.tBuf.length, bufs.tBuf[tags0.length]'hlt = t) ∧ bufs.Ok cap tags0 env := by
  have h1 := list_take_of_take_append (by simpa using h.t_take)
  exact ⟨h1.1, ⟨h.t_len, h.v_len, h.e_len, h.vs_len, h.es_len, h1.2, h.v_take, h.e_take, h.vs_take, h.es_take⟩⟩

private theorem bufs_ok_popV {bufs : StackBufs} {cap : ℕ} {tags : List ℕ} {env : BirthEnv}
    (h : bufs.Ok cap tags env.pushV) : bufs.Ok cap tags env :=
  ⟨h.t_len, h.v_len, h.e_len, h.vs_len, h.es_len, h.t_take,
    (list_take_of_take_append (by simpa [BirthEnv.pushV] using h.v_take)).2,
    h.e_take, h.vs_take, h.es_take⟩

private theorem bufs_ok_popE {bufs : StackBufs} {cap : ℕ} {tags : List ℕ} {env : BirthEnv}
    (h : bufs.Ok cap tags env.pushE) : bufs.Ok cap tags env :=
  ⟨h.t_len, h.v_len, h.e_len, h.vs_len, h.es_len, h.t_take, h.v_take,
    (list_take_of_take_append (by simpa [BirthEnv.pushE] using h.e_take)).2,
    h.vs_take, h.es_take⟩

private theorem bufs_ok_popVS {bufs : StackBufs} {cap : ℕ} {tags : List ℕ} {env : BirthEnv}
    (h : bufs.Ok cap tags env.pushVS) : bufs.Ok cap tags env :=
  ⟨h.t_len, h.v_len, h.e_len, h.vs_len, h.es_len, h.t_take, h.v_take, h.e_take,
    (list_take_of_take_append (by simpa [BirthEnv.pushVS] using h.vs_take)).2,
    h.es_take⟩

private theorem bufs_ok_popES {bufs : StackBufs} {cap : ℕ} {tags : List ℕ} {env : BirthEnv}
    (h : bufs.Ok cap tags env.pushES) : bufs.Ok cap tags env :=
  ⟨h.t_len, h.v_len, h.e_len, h.vs_len, h.es_len, h.t_take, h.v_take, h.e_take, h.vs_take,
    (list_take_of_take_append (by simpa [BirthEnv.pushES] using h.es_take)).2⟩

private theorem stackBufs_to_block (stkBase cap : ℕ) (b : StackBufs)
    (ht : b.tBuf.length = cap) (hv : b.vBuf.length = cap) (he : b.eBuf.length = cap)
    (hvs : b.vsBuf.length = cap) (hes : b.esBuf.length = cap) :
    stackBufsAssn stkBase cap b ≤ Assn.block stkBase (5 * cap) * Assn.gc := by
  unfold stackBufsAssn
  have s0 : Assn.list stkBase b.tBuf ≤ Assn.block stkBase cap := Assn.list_le_block ht
  have s1 : Assn.list (stkBase + cap) b.vBuf ≤ Assn.block (stkBase + cap) cap := Assn.list_le_block hv
  have s2 : Assn.list (stkBase + 2 * cap) b.eBuf ≤ Assn.block (stkBase + 2 * cap) cap := Assn.list_le_block he
  have s3 : Assn.list (stkBase + 3 * cap) b.vsBuf ≤ Assn.block (stkBase + 3 * cap) cap := Assn.list_le_block hvs
  have s4 : Assn.list (stkBase + 4 * cap) b.esBuf ≤ Assn.block (stkBase + 4 * cap) cap := Assn.list_le_block hes
  have h5 : Assn.block stkBase cap * Assn.block (stkBase + cap) cap *
      Assn.block (stkBase + 2 * cap) cap * Assn.block (stkBase + 3 * cap) cap *
      Assn.block (stkBase + 4 * cap) cap = Assn.block stkBase (5 * cap) := by
    rw [← Assn.block_add, show cap + cap = 2 * cap by wr_omega,
      ← Assn.block_add, show 2 * cap + cap = 3 * cap by wr_omega,
      ← Assn.block_add, show 3 * cap + cap = 4 * cap by wr_omega,
      ← Assn.block_add, show 4 * cap + cap = 5 * cap by wr_omega]
  calc Assn.list stkBase b.tBuf * Assn.list (stkBase + cap) b.vBuf *
        Assn.list (stkBase + 2 * cap) b.eBuf * Assn.list (stkBase + 3 * cap) b.vsBuf *
        Assn.list (stkBase + 4 * cap) b.esBuf
      ≤ Assn.block stkBase cap * Assn.block (stkBase + cap) cap *
        Assn.block (stkBase + 2 * cap) cap * Assn.block (stkBase + 3 * cap) cap *
        Assn.block (stkBase + 4 * cap) cap :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le s0 s1) s2) s3) s4
    _ = Assn.block stkBase (5 * cap) := h5
    _ ≤ Assn.block stkBase (5 * cap) * Assn.gc := Assn.le_mul_gc _

private theorem pack_stackBufs (stkBase cap : ℕ) (b : StackBufs) :
    Assn.list stkBase b.tBuf *
    Assn.list (stkBase + cap) b.vBuf *
    Assn.list (stkBase + 2 * cap) b.eBuf *
    Assn.list (stkBase + 3 * cap) b.vsBuf *
    Assn.list (stkBase + 4 * cap) b.esBuf ≤
      stackBufsAssn stkBase cap b * Assn.gc := by
  unfold stackBufsAssn; exact Assn.le_mul_gc _

set_option maxHeartbeats 800000 in
theorem formulaBodyToRpn_meets {w : ℕ} {p : Program} {f atomP compP closeP : ℕ}
    (hp : p.procs[f]? = some (formulaBodyToRpn atomP compP closeP))
    (hatom : Meets w p atomP (parseAtomSpec w))
    (hcomp : Meets w p compP (parseCompSpec w))
    (hclose : Meets w p closeP (execCloseTaskSpec w)) :
    Meets w p f (formulaBodyToRpnSpec w) := by
  sep_enter ⟨k, lv, le, s0⟩ with hs0
  dsimp only [formulaBodyToRpnSpec] at *
  unfold ParseState.assn stateBlock at *
  sep_words
  have hw1 : 1 < 2 ^ w := by simp only [List.length_cons, List.length_nil] at hwords_3; simp at hwords_3; wr_omega
  sep_step -- sp := mem[stAddr + 2]
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst sp
  let invFn := fun (st : ℕ × ℕ × List RpnInstr × List ℕ × BirthEnv × StackBufs × List ℕ × List RpnInstr × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let pos := st.1
    let outPos := st.2.1
    let pref := st.2.2.1
    let tags := st.2.2.2.1
    let env := st.2.2.2.2.1
    let bufs := st.2.2.2.2.2.1
    let remEnc := st.2.2.2.2.2.2.1
    let remRpn := st.2.2.2.2.2.2.2.1
    let steps := st.2.2.2.2.2.2.2.2.1
    let tTag := st.2.2.2.2.2.2.2.2.2.1
    let pTmp := st.2.2.2.2.2.2.2.2.2.2.1
    let tagTmp := st.2.2.2.2.2.2.2.2.2.2.2.1
    let rTmp := st.2.2.2.2.2.2.2.2.2.2.2.2
    let cur : ParseState k lv le w :=
      ⟨s0.code, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr, s0.maxRpn, s0.maxM,
        s0.totalRpn, pos, outPos, pref, tags, env, bufs, remEnc, remRpn, steps⟩
    (⟨[k, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr,
      tags.length, tTag, pTmp, tagTmp, rTmp],
      cur.Ok,
      bodyStepCost k * steps + 25,
      [Assn.list s0.phiAddr s0.code,
       stackBufsAssn s0.stkBase s0.cap bufs,
       Assn.list s0.rpnAddr (rpnToWords pref),
       Assn.free (s0.rpnAddr + outPos) (s0.maxRpn - outPos),
       Assn.list s0.stAddr (stateBlock pos outPos tags env)]⟩ : SInv)
  have finishStep : ∀ (steps0 : ℕ) (c : ℤ)
      (pos' outPos' : ℕ) (pref' : List RpnInstr) (tags' : List ℕ) (env' : BirthEnv) (bufs' : StackBufs)
      (remEnc' : List ℕ) (remRpn' : List RpnInstr) (steps' tTag' pTmp' tagTmp' rTmp' : ℕ),
      steps' < steps0 →
      (⟨s0.code, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr, s0.maxRpn, s0.maxM,
        s0.totalRpn, pos', outPos', pref', tags', env', bufs', remEnc', remRpn', steps'⟩ : ParseState k lv le w).Ok →
      (bodyStepCost k * steps' + 25 : ℤ) ≤ c →
      ($ c * [Assn.list s0.phiAddr s0.code,
              stackBufsAssn s0.stkBase s0.cap bufs',
              Assn.list s0.rpnAddr (rpnToWords pref'),
              Assn.free (s0.rpnAddr + outPos') (s0.maxRpn - outPos'),
              Assn.list s0.stAddr (stateBlock pos' outPos' tags' env')].prod : Assn) ≤
        (⨆ b,
          ⌜b.2.2.2.2.2.2.2.2.1 < steps0⌝ *
            (⌜argRegs [k, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr, tags'.length, tTag', pTmp', tagTmp', rTmp'] =
              argRegs (invFn b).regs ∧ (invFn b).fact⌝ *
            $ (invFn b).credits * (invFn b).own.prod)) * Assn.gc := by
    intro steps0 c pos' outPos' pref' tags' env' bufs' remEnc' remRpn' steps' tTag' pTmp' tagTmp' rTmp' hlt hok hc
    let b := (pos', outPos', pref', tags', env', bufs', remEnc', remRpn', steps', tTag', pTmp', tagTmp', rTmp')
    have hle1 : ($ c * (invFn b).own.prod : Assn) ≤
        (⌜steps' < steps0⌝ * (⌜argRegs [k, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr,
          tags'.length, tTag', pTmp', tagTmp', rTmp'] = argRegs (invFn b).regs ∧ (invFn b).fact⌝ *
          $ (invFn b).credits * (invFn b).own.prod)) * Assn.gc := by
      have hcr : ($ c : Assn) ≤ $ (invFn b).credits * Assn.gc := by
        have hsplit : c = (invFn b).credits + (c - (invFn b).credits) := by wr_omega
        rw [hsplit, Assn.credits_add]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by dsimp [invFn, b]; wr_omega))
      have hp1 : (1 : Assn) ≤ ⌜steps' < steps0⌝ := by simp [hlt]
      have hp2 : (1 : Assn) ≤ ⌜argRegs [k, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr,
          tags'.length, tTag', pTmp', tagTmp', rTmp'] = argRegs (invFn b).regs ∧ (invFn b).fact⌝ := by
        simp [invFn, b, hok]
      calc ($ c * (invFn b).own.prod : Assn)
          ≤ ($ (invFn b).credits * Assn.gc) * (invFn b).own.prod := Assn.mul_le_mul_of_le hcr le_rfl
        _ = 1 * (1 * $ (invFn b).credits * (invFn b).own.prod) * Assn.gc := by ac_rfl
        _ ≤ ⌜steps' < steps0⌝ * (⌜argRegs [k, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr,
              tags'.length, tTag', pTmp', tagTmp', rTmp'] = argRegs (invFn b).regs ∧ (invFn b).fact⌝ *
              $ (invFn b).credits * (invFn b).own.prod) * Assn.gc :=
            Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le hp1
                (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hp2 le_rfl) le_rfl))
              le_rfl
    exact le_trans hle1 (Assn.mul_le_mul_of_le (le_iSup (fun x =>
      ⌜x.2.2.2.2.2.2.2.2.1 < steps0⌝ *
        (⌜argRegs [k, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr, tags'.length, tTag', pTmp', tagTmp', rTmp'] =
          argRegs (invFn x).regs ∧ (invFn x).fact⌝ *
        $ (invFn x).credits * (invFn x).own.prod)) b) le_rfl)
  sep_while invFn
    (fun st => st.2.2.2.2.2.2.2.2.1)
    from (s0.pos, s0.outPos, s0.pref, s0.tags, s0.env, s0.bufs, s0.remEnc, s0.remRpn, s0.steps, 0, 0, 0, 0)
    with ⟨pos, outPos, pref, tags, env, bufs, remEnc, remRpn, steps, tTag, pTmp, tagTmp, rTmp⟩
  · -- body (`0 < tags.length`)
    rcases hinv with ⟨hv, hbufs, hdrop, hpos, hout, htot, hrem, hcap, hm_st, hm6', hmcap', hk1', hphi', hstk', hrpn', hst', hw100'⟩
    dsimp only at hv hbufs hdrop hpos hout htot hrem hcap hm_st hm6' hmcap' hk1' hphi' hstk' hrpn' hst' hw100'
    cases hv with
    | nil => simp at hcond
    | @parse nv ne nV nE env μ hμ φ tags0 remEnc1 remRpn1 steps1 hrest =>
      have hφ_pos := formula_size_pos φ
      obtain ⟨hget_tag, hbufs0⟩ := bufs_ok_drop_tag hbufs
      have htl := hbufs0.t_len
      have hbal := hrest.balanced
      unfold stackBufsAssn stateBlock at *
      sep_step -- sp := sp - 1
      have hsp_eq : sp = tags0.length := by simp [hsp]
      subst hsp_eq
      sep_step -- mem[stAddr + 2] := sp
      sep_step -- taskTag := mem[stkBase + sp]
      rw [hget_tag] at htaskTag; subst taskTag
      sep_step -- if taskTag == 0 (true)
      sep_step -- re-associate `(pos := ... ;; ...) ;; sp := ...`
      sep_step -- pos := mem[stAddr + 0]
      simp at hpos_1
      subst pos_1
      have hne_enc : φ.encodeBody ≠ [] := by cases φ <;> simp [Formula.encodeBody]
      obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne_enc
      have hdrop_c : s0.code.drop pos = hd :: (tl ++ remEnc1) := by rw [hdrop, hcons, List.cons_append]
      obtain ⟨hpos_lt, htag_eq⟩ := list_getElem_of_drop_eq_cons hdrop_c
      sep_step -- re-associate
      sep_step -- tag := mem[phiAddr + pos]
      rw [htag_eq] at htag; subst tag
      sep_step -- if tag < 8
      · -- atom (`hd < 8`)
        have hsz1 : φ.size = 1 := (encodeBody_head_lt8_iff φ hd tl hcons).1 (by wr_omega)
        have hrem_atom : outPos + 4 * (rpnOfFormula k μ φ).length ≤ s0.maxRpn := by
          simp only [List.length_append] at hrem; wr_omega
        have htags0_cap : tags0.length ≤ s0.cap := by simp at hcap; wr_omega
        have hst_set : ([pos, outPos, (tags0 ++ [0]).length, env.m, env.vB.length, env.eB.length,
            env.vsB.length, env.esB.length].set 2 tags0.length) = stateBlock pos outPos tags0 env := rfl
        rw [hst_set]
        sep_apply pack_stackBufs s0.stkBase s0.cap bufs
        sep_step from ⟨k, lv, le, nv, ne, nV, nE, env, μ, φ, bufs, s0.code, tags0, pref, remEnc1, pos, outPos, s0.cap, s0.maxRpn⟩
        unfold stateBlock
        sep_step -- sp := mem[stAddr + 2]
        have hdrop' : s0.code.drop (pos + φ.encodeBody.length) = remEnc1 := list_drop_add_of_drop hdrop
        have hpos' : pos + φ.encodeBody.length ≤ s0.code.length := by
          have := congrArg List.length hdrop; simp only [List.length_drop, List.length_append] at this; wr_omega
        have hstep_cost : bodyStepCost k * (steps1 + 2 * φ.size) =
            bodyStepCost k * steps1 + 2 * bodyStepCost k := by rw [hsz1]; ring
        have hok' : (⟨s0.code, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr, s0.maxRpn, s0.maxM,
            s0.totalRpn, pos + φ.encodeBody.length, outPos + 4 * (rpnOfFormula k μ φ).length,
            pref ++ rpnOfFormula k μ φ, tags0, env, bufs, remEnc1, remRpn1, steps1⟩ : ParseState k lv le w).Ok := by
          dsimp only [ParseState.Ok]
          exact ⟨hrest, hbufs0, hdrop', hpos', by simp; wr_omega, by simpa [List.append_assoc] using htot,
            by simp only [List.length_append] at hrem; wr_omega, by simp at hcap; wr_omega, by wr_omega,
            hm6', hmcap', hk1', hphi', hstk', hrpn', hst', hw100'⟩
        exact finishStep (steps1 + 2 * φ.size) _ (pos + φ.encodeBody.length)
          (outPos + 4 * (rpnOfFormula k μ φ).length) (pref ++ rpnOfFormula k μ φ) tags0 env bufs
          remEnc1 remRpn1 steps1 0 pos hd 0 (by wr_omega) hok' (by
            dsimp only [invFn]
            have hc1 : (bodyStepCost k * (steps1 + 2 * φ.size) : ℤ) =
                (bodyStepCost k * steps1 : ℤ) + 2 * (bodyStepCost k : ℤ) := by
              exact_mod_cast hstep_cost
            unfold bodyStepCost at hc1 ⊢
            unfold parseAtomCost
            push_cast at hc1 ⊢; wr_linarith)
      · -- compound (`8 ≤ hd`)
        have hszgt : 1 < φ.size := (encodeBody_head_lt8_iff φ hd tl hcons).2 (by wr_omega)
        have hrem8 : outPos + 8 ≤ s0.maxRpn := by
          have hlen_c : 2 ≤ (rpnOfFormula k μ φ).length := by
            cases φ with
            | vEq _ _ | eEq _ _ | inc _ _ | vLab _ _ | eLab _ _ | vMem _ _ | eMem _ _ | bot =>
              simp [Formula.size] at hszgt
            | neg ψ =>
              have h1 : 1 ≤ (rpnOfFormula k μ ψ).length := by
                have := (rpnOfFormula_wellTyped k (b := 16 + k) le_rfl μ ψ).eval_eq []
                cases h : rpnOfFormula k μ ψ with
                | nil => simp [h, evalRpn] at this
                | cons _ _ => simp
              simp [rpnOfFormula]; wr_omega
            | and ψ₁ ψ₂ =>
              have h1 : 1 ≤ (rpnOfFormula k μ ψ₁).length := by
                have := (rpnOfFormula_wellTyped k (b := 16 + k) le_rfl μ ψ₁).eval_eq []
                cases h : rpnOfFormula k μ ψ₁ with | nil => simp [h, evalRpn] at this | cons _ _ => simp
              simp [rpnOfFormula]; wr_omega
            | exV _ | exE _ | exVS _ | exES _ => simp [rpnOfFormula]
          simp only [List.length_append] at hrem; wr_omega
        have htags0_cap2 : tags0.length + 2 ≤ s0.cap := by simp at hcap; wr_omega
        have hst_set : ([pos, outPos, (tags0 ++ [0]).length, env.m, env.vB.length, env.eB.length,
            env.vsB.length, env.esB.length].set 2 tags0.length) = stateBlock pos outPos tags0 env := rfl
        rw [hst_set]
        sep_apply pack_stackBufs s0.stkBase s0.cap bufs
        sep_step from ⟨k, lv, le, nv, ne, nV, nE, env, μ, φ, bufs, s0.code, tags0, pref, remEnc1, remRpn1,
          pos, outPos, s0.cap, s0.maxRpn, steps1⟩
        wr_set nxt := compNext k μ φ bufs tags0 pref remEnc1 remRpn1 outPos steps1
        unfold stateBlock
        sep_step -- sp := mem[stAddr + 2]
        have ⟨hok', hlt'⟩ := compNext_ok hμ hbufs0 hszgt hrest hdrop hpos hout htot hrem
          (by simp at hcap; wr_omega) hm_st hm6' hmcap' hk1' hphi' hstk' hrpn' hst' hw100'
        change nxt.steps < steps1 + 2 * φ.size at hlt'
        have hstep_cost : bodyStepCost k * nxt.steps + bodyStepCost k ≤
            bodyStepCost k * (steps1 + 2 * φ.size) := by
          have : nxt.steps + 1 ≤ steps1 + 2 * φ.size := by wr_omega
          calc bodyStepCost k * nxt.steps + bodyStepCost k
              = bodyStepCost k * (nxt.steps + 1) := by ring
            _ ≤ bodyStepCost k * (steps1 + 2 * φ.size) := Nat.mul_le_mul_left _ this
        exact finishStep (steps1 + 2 * φ.size) _ (pos + 1) nxt.outPos nxt.pref nxt.tags nxt.env
          nxt.bufs nxt.remEnc nxt.remRpn nxt.steps 0 pos hd 0 hlt' hok' (by
            dsimp only [invFn]
            have hc1 : (bodyStepCost k * nxt.steps + bodyStepCost k : ℤ) ≤
                (bodyStepCost k * (steps1 + 2 * φ.size) : ℤ) := by exact_mod_cast hstep_cost
            unfold bodyStepCost at hc1 ⊢; push_cast at hc1 ⊢; wr_linarith)
    | @emitNeg env tags0 remEnc1 remRpn1 steps1 hrest =>
      obtain ⟨hget_tag, hbufs0⟩ := bufs_ok_drop_tag hbufs
      have htl := hbufs0.t_len
      unfold stackBufsAssn stateBlock at *
      sep_step; have hsp_eq : sp = tags0.length := by simp [hsp]
      subst hsp_eq
      sep_step; sep_step; rw [hget_tag] at htaskTag; subst taskTag; sep_step
      have hrem_c : outPos + 4 * (closeInstrs 1).length ≤ s0.maxRpn := by
        simp only [closeInstrs, ↓reduceIte, List.length_append, List.length_singleton] at hrem ⊢; wr_omega
      sep_step from (1, env, tags0, pref, pos, outPos, s0.maxRpn)
      simp only [closeInstrs, ↓reduceIte, List.length_singleton, Nat.mul_one] at *
      sep_apply pack_stackBufs s0.stkBase s0.cap bufs
      unfold stateBlock
      sep_step
      have hstep_cost : bodyStepCost k * (steps1 + 1) = bodyStepCost k * steps1 + bodyStepCost k := by ring
      have hok' : (⟨s0.code, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr, s0.maxRpn, s0.maxM,
          s0.totalRpn, pos, outPos + 4, pref ++ [RpnInstr.neg], tags0, env, bufs, remEnc, remRpn1, steps1⟩ : ParseState k lv le w).Ok := by
        dsimp only [ParseState.Ok]
        exact ⟨hrest, hbufs0, hdrop, hpos, by simp; wr_omega, by simpa [List.append_assoc] using htot,
          by simp only [List.length_append, List.length_singleton] at hrem; wr_omega,
          by simp at hcap; wr_omega, by wr_omega, hm6', hmcap', hk1', hphi', hstk', hrpn', hst', hw100'⟩
      exact finishStep (steps1 + 1) _ pos (outPos + 4) (pref ++ [RpnInstr.neg]) tags0 env bufs
        remEnc remRpn1 steps1 1 pTmp tagTmp 0 (by wr_omega) hok' (by
          dsimp only [invFn]
          have hc1 : (bodyStepCost k * (steps1 + 1) : ℤ) =
              (bodyStepCost k * steps1 : ℤ) + (bodyStepCost k : ℤ) := by exact_mod_cast hstep_cost
          unfold bodyStepCost at hc1 ⊢; push_cast at hc1 ⊢; wr_linarith)
    | @emitAnd env tags0 remEnc1 remRpn1 steps1 hrest =>
      obtain ⟨hget_tag, hbufs0⟩ := bufs_ok_drop_tag hbufs
      have htl := hbufs0.t_len
      unfold stackBufsAssn stateBlock at *
      sep_step; have hsp_eq : sp = tags0.length := by simp [hsp]
      subst hsp_eq
      sep_step; sep_step; rw [hget_tag] at htaskTag; subst taskTag; sep_step
      have hrem_c : outPos + 4 * (closeInstrs 2).length ≤ s0.maxRpn := by
        simp only [closeInstrs, show (2 : ℕ) ≠ 1 by wr_omega, ↓reduceIte, List.length_append,
          List.length_singleton] at hrem ⊢; wr_omega
      sep_step from (2, env, tags0, pref, pos, outPos, s0.maxRpn)
      simp only [closeInstrs, show (2 : ℕ) ≠ 1 by wr_omega, ↓reduceIte, List.length_singleton,
        Nat.mul_one] at *
      sep_apply pack_stackBufs s0.stkBase s0.cap bufs
      unfold stateBlock
      sep_step
      have hstep_cost : bodyStepCost k * (steps1 + 1) = bodyStepCost k * steps1 + bodyStepCost k := by ring
      have hok' : (⟨s0.code, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr, s0.maxRpn, s0.maxM,
          s0.totalRpn, pos, outPos + 4, pref ++ [RpnInstr.and], tags0, env, bufs, remEnc, remRpn1, steps1⟩ : ParseState k lv le w).Ok := by
        dsimp only [ParseState.Ok]
        exact ⟨hrest, hbufs0, hdrop, hpos, by simp; wr_omega, by simpa [List.append_assoc] using htot,
          by simp only [List.length_append, List.length_singleton] at hrem; wr_omega,
          by simp at hcap; wr_omega, by wr_omega, hm6', hmcap', hk1', hphi', hstk', hrpn', hst', hw100'⟩
      exact finishStep (steps1 + 1) _ pos (outPos + 4) (pref ++ [RpnInstr.and]) tags0 env bufs
        remEnc remRpn1 steps1 2 pTmp tagTmp 0 (by wr_omega) hok' (by
          dsimp only [invFn]
          have hc1 : (bodyStepCost k * (steps1 + 1) : ℤ) =
              (bodyStepCost k * steps1 : ℤ) + (bodyStepCost k : ℤ) := by exact_mod_cast hstep_cost
          unfold bodyStepCost at hc1 ⊢; push_cast at hc1 ⊢; wr_linarith)
    | @popV env0 tags0 remEnc1 remRpn1 steps1 hrest =>
      obtain ⟨hget_tag, hbufs0⟩ := bufs_ok_drop_tag hbufs
      have hbufs1 := bufs_ok_popV hbufs0
      have htl := hbufs0.t_len
      unfold stackBufsAssn stateBlock at *
      sep_step; have hsp_eq : sp = tags0.length := by simp [hsp]
      subst hsp_eq
      sep_step; sep_step; rw [hget_tag] at htaskTag; subst taskTag; sep_step
      have hrem_c : outPos + 4 * (closeInstrs 3).length ≤ s0.maxRpn := by
        simp only [closeInstrs, show (3 : ℕ) ≠ 1 by wr_omega, show (3 : ℕ) ≠ 2 by wr_omega, true_or,
          ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at hrem ⊢; wr_omega
      sep_step from (3, env0, tags0, pref, pos, outPos, s0.maxRpn)
      simp only [closeInstrs, show (3 : ℕ) ≠ 1 by wr_omega, show (3 : ℕ) ≠ 2 by wr_omega,
        true_or, ↓reduceIte, List.length_cons, List.length_nil] at *
      sep_apply pack_stackBufs s0.stkBase s0.cap bufs
      unfold stateBlock
      sep_step
      have hstep_cost : bodyStepCost k * (steps1 + 1) = bodyStepCost k * steps1 + bodyStepCost k := by ring
      have hok' : (⟨s0.code, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr, s0.maxRpn, s0.maxM,
          s0.totalRpn, pos, outPos + 12, pref ++ [RpnInstr.and, RpnInstr.and, RpnInstr.project], tags0, env0,
          bufs, remEnc, remRpn1, steps1⟩ : ParseState k lv le w).Ok := by
        dsimp only [ParseState.Ok]
        exact ⟨hrest, hbufs1, hdrop, hpos, by simp; wr_omega, by simpa [List.append_assoc] using htot,
          by simp only [List.length_append, List.length_cons] at hrem; wr_omega,
          by simp at hcap; wr_omega, by simp [BirthEnv.pushV] at hm_st; wr_omega,
          hm6', hmcap', hk1', hphi', hstk', hrpn', hst', hw100'⟩
      exact finishStep (steps1 + 1) _ pos (outPos + 12)
        (pref ++ [RpnInstr.and, RpnInstr.and, RpnInstr.project]) tags0 env0 bufs
        remEnc remRpn1 steps1 3 pTmp tagTmp 0 (by wr_omega) hok' (by
          dsimp only [invFn]
          have hc1 : (bodyStepCost k * (steps1 + 1) : ℤ) =
              (bodyStepCost k * steps1 : ℤ) + (bodyStepCost k : ℤ) := by exact_mod_cast hstep_cost
          unfold bodyStepCost at hc1 ⊢; push_cast at hc1 ⊢; wr_linarith)
    | @popE env0 tags0 remEnc1 remRpn1 steps1 hrest =>
      obtain ⟨hget_tag, hbufs0⟩ := bufs_ok_drop_tag hbufs
      have hbufs1 := bufs_ok_popE hbufs0
      have htl := hbufs0.t_len
      unfold stackBufsAssn stateBlock at *
      sep_step; have hsp_eq : sp = tags0.length := by simp [hsp]
      subst hsp_eq
      sep_step; sep_step; rw [hget_tag] at htaskTag; subst taskTag; sep_step
      have hrem_c : outPos + 4 * (closeInstrs 4).length ≤ s0.maxRpn := by
        simp only [closeInstrs, show (4 : ℕ) ≠ 1 by wr_omega, show (4 : ℕ) ≠ 2 by wr_omega, or_true,
          ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at hrem ⊢; wr_omega
      sep_step from (4, env0, tags0, pref, pos, outPos, s0.maxRpn)
      simp only [closeInstrs, show (4 : ℕ) ≠ 1 by wr_omega, show (4 : ℕ) ≠ 2 by wr_omega,
        or_true, ↓reduceIte, List.length_cons, List.length_nil] at *
      sep_apply pack_stackBufs s0.stkBase s0.cap bufs
      unfold stateBlock
      sep_step
      have hstep_cost : bodyStepCost k * (steps1 + 1) = bodyStepCost k * steps1 + bodyStepCost k := by ring
      have hok' : (⟨s0.code, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr, s0.maxRpn, s0.maxM,
          s0.totalRpn, pos, outPos + 12, pref ++ [RpnInstr.and, RpnInstr.and, RpnInstr.project], tags0, env0,
          bufs, remEnc, remRpn1, steps1⟩ : ParseState k lv le w).Ok := by
        dsimp only [ParseState.Ok]
        exact ⟨hrest, hbufs1, hdrop, hpos, by simp; wr_omega, by simpa [List.append_assoc] using htot,
          by simp only [List.length_append, List.length_cons] at hrem; wr_omega,
          by simp at hcap; wr_omega, by simp [BirthEnv.pushE] at hm_st; wr_omega,
          hm6', hmcap', hk1', hphi', hstk', hrpn', hst', hw100'⟩
      exact finishStep (steps1 + 1) _ pos (outPos + 12)
        (pref ++ [RpnInstr.and, RpnInstr.and, RpnInstr.project]) tags0 env0 bufs
        remEnc remRpn1 steps1 4 pTmp tagTmp 0 (by wr_omega) hok' (by
          dsimp only [invFn]
          have hc1 : (bodyStepCost k * (steps1 + 1) : ℤ) =
              (bodyStepCost k * steps1 : ℤ) + (bodyStepCost k : ℤ) := by exact_mod_cast hstep_cost
          unfold bodyStepCost at hc1 ⊢; push_cast at hc1 ⊢; wr_linarith)
    | @popVS env0 tags0 remEnc1 remRpn1 steps1 hrest =>
      obtain ⟨hget_tag, hbufs0⟩ := bufs_ok_drop_tag hbufs
      have hbufs1 := bufs_ok_popVS hbufs0
      have htl := hbufs0.t_len
      unfold stackBufsAssn stateBlock at *
      sep_step; have hsp_eq : sp = tags0.length := by simp [hsp]
      subst hsp_eq
      sep_step; sep_step; rw [hget_tag] at htaskTag; subst taskTag; sep_step
      have hrem_c : outPos + 4 * (closeInstrs 5).length ≤ s0.maxRpn := by
        simp only [closeInstrs, show (5 : ℕ) ≠ 1 by wr_omega, show (5 : ℕ) ≠ 2 by wr_omega,
          show (5 : ℕ) ≠ 3 by wr_omega, show (5 : ℕ) ≠ 4 by wr_omega, or_self, ↓reduceIte,
          List.length_append, List.length_cons, List.length_nil] at hrem ⊢; wr_omega
      sep_step from (5, env0, tags0, pref, pos, outPos, s0.maxRpn)
      simp only [closeInstrs, show (5 : ℕ) ≠ 1 by wr_omega, show (5 : ℕ) ≠ 2 by wr_omega,
        show (5 : ℕ) ≠ 3 by wr_omega, show (5 : ℕ) ≠ 4 by wr_omega, or_self, ↓reduceIte,
        List.length_cons, List.length_nil] at *
      sep_apply pack_stackBufs s0.stkBase s0.cap bufs
      unfold stateBlock
      sep_step
      have hstep_cost : bodyStepCost k * (steps1 + 1) = bodyStepCost k * steps1 + bodyStepCost k := by ring
      have hok' : (⟨s0.code, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr, s0.maxRpn, s0.maxM,
          s0.totalRpn, pos, outPos + 8, pref ++ [RpnInstr.and, RpnInstr.project], tags0, env0,
          bufs, remEnc, remRpn1, steps1⟩ : ParseState k lv le w).Ok := by
        dsimp only [ParseState.Ok]
        exact ⟨hrest, hbufs1, hdrop, hpos, by simp; wr_omega, by simpa [List.append_assoc] using htot,
          by simp only [List.length_append, List.length_cons] at hrem; wr_omega,
          by simp at hcap; wr_omega, by simp [BirthEnv.pushVS] at hm_st; wr_omega,
          hm6', hmcap', hk1', hphi', hstk', hrpn', hst', hw100'⟩
      exact finishStep (steps1 + 1) _ pos (outPos + 8)
        (pref ++ [RpnInstr.and, RpnInstr.project]) tags0 env0 bufs
        remEnc remRpn1 steps1 5 pTmp tagTmp 0 (by wr_omega) hok' (by
          dsimp only [invFn]
          have hc1 : (bodyStepCost k * (steps1 + 1) : ℤ) =
              (bodyStepCost k * steps1 : ℤ) + (bodyStepCost k : ℤ) := by exact_mod_cast hstep_cost
          unfold bodyStepCost at hc1 ⊢; push_cast at hc1 ⊢; wr_linarith)
    | @popES env0 tags0 remEnc1 remRpn1 steps1 hrest =>
      obtain ⟨hget_tag, hbufs0⟩ := bufs_ok_drop_tag hbufs
      have hbufs1 := bufs_ok_popES hbufs0
      have htl := hbufs0.t_len
      unfold stackBufsAssn stateBlock at *
      sep_step; have hsp_eq : sp = tags0.length := by simp [hsp]
      subst hsp_eq
      sep_step; sep_step; rw [hget_tag] at htaskTag; subst taskTag; sep_step
      have hrem_c : outPos + 4 * (closeInstrs 6).length ≤ s0.maxRpn := by
        simp only [closeInstrs, show (6 : ℕ) ≠ 1 by wr_omega, show (6 : ℕ) ≠ 2 by wr_omega,
          show (6 : ℕ) ≠ 3 by wr_omega, show (6 : ℕ) ≠ 4 by wr_omega, or_self, ↓reduceIte,
          List.length_append, List.length_cons, List.length_nil] at hrem ⊢; wr_omega
      sep_step from (6, env0, tags0, pref, pos, outPos, s0.maxRpn)
      simp only [closeInstrs, show (6 : ℕ) ≠ 1 by wr_omega, show (6 : ℕ) ≠ 2 by wr_omega,
        show (6 : ℕ) ≠ 3 by wr_omega, show (6 : ℕ) ≠ 4 by wr_omega, or_self, ↓reduceIte,
        List.length_cons, List.length_nil] at *
      sep_apply pack_stackBufs s0.stkBase s0.cap bufs
      unfold stateBlock
      sep_step
      have hstep_cost : bodyStepCost k * (steps1 + 1) = bodyStepCost k * steps1 + bodyStepCost k := by ring
      have hok' : (⟨s0.code, s0.phiAddr, s0.stkBase, s0.cap, s0.rpnAddr, s0.stAddr, s0.maxRpn, s0.maxM,
          s0.totalRpn, pos, outPos + 8, pref ++ [RpnInstr.and, RpnInstr.project], tags0, env0,
          bufs, remEnc, remRpn1, steps1⟩ : ParseState k lv le w).Ok := by
        dsimp only [ParseState.Ok]
        exact ⟨hrest, hbufs1, hdrop, hpos, by simp; wr_omega, by simpa [List.append_assoc] using htot,
          by simp only [List.length_append, List.length_cons] at hrem; wr_omega,
          by simp at hcap; wr_omega, by simp [BirthEnv.pushES] at hm_st; wr_omega,
          hm6', hmcap', hk1', hphi', hstk', hrpn', hst', hw100'⟩
      exact finishStep (steps1 + 1) _ pos (outPos + 8)
        (pref ++ [RpnInstr.and, RpnInstr.project]) tags0 env0 bufs
        remEnc remRpn1 steps1 6 pTmp tagTmp 0 (by wr_omega) hok' (by
          dsimp only [invFn]
          have hc1 : (bodyStepCost k * (steps1 + 1) : ℤ) =
              (bodyStepCost k * steps1 : ℤ) + (bodyStepCost k : ℤ) := by exact_mod_cast hstep_cost
          unfold bodyStepCost at hc1 ⊢; push_cast at hc1 ⊢; wr_linarith)
  · -- exit (`tags.length = 0`)
    rcases hinv with ⟨hv, hbufs, hdrop, hpos, hout, htot, hrem, hcap, hm_st, hm6', hmcap', hk1', hphi', hstk', hrpn', hst', hw100'⟩
    dsimp only at hv hbufs hdrop hpos hout htot hrem hcap hm_st hm6' hmcap' hk1' hphi' hstk' hrpn' hst' hw100'
    have htags_nil : tags = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
    subst htags_nil
    obtain ⟨hremE, hremR, hst0⟩ := hv.nil_iff
    subst hremE; subst hremR; subst hst0
    have hpref_eq : pref = s0.totalRpn := by simpa using htot
    subst hpref_eq
    subst hout
    sep_apply stackBufs_to_block s0.stkBase s0.cap bufs hbufs.t_len hbufs.v_len hbufs.e_len
      hbufs.vs_len hbufs.es_len
    unfold stateBlock
    sep_step -- return mem[stAddr + 1]
    dsimp only [invFn]
    exact (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega))
      (Assn.list_le_block (show [pos, 4 * s0.totalRpn.length, [].length, env.m, env.vB.length,
        env.eB.length, env.vsB.length, env.esB.length].length = 8 from rfl))).trans
      (le_of_eq (mul_comm _ _))
  · dsimp [invFn]; wr_omega

/-! ## 2. Free-variable domain guard emitter (`emitBigAndLab`) and top-level `formulaToRpn` -/

/-- Emit `rpnBigAnd m ((List.range count).map fun i => [⟨op, m, 0, baseIdx + i⟩])`. -/
wram_def emitBigAndLab (emitP : ℕ) (op, m, baseIdx, count, rpnAddr, outPos) {
  for i in 0 .. count {
    outPos := emitP(rpnAddr, outPos, op, m, 0, baseIdx + i)
    m := m
  }
  outPos := emitP(rpnAddr, outPos, 0, m, 0, 0)
  outPos := emitP(rpnAddr, outPos, 5, 0, 0, 0)
  for i in 0 .. count {
    outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
    m := m
  }
  return outPos
}

private def bigAndLabPrefix (op m baseIdx n : ℕ) : List RpnInstr :=
  (List.range n).map fun i => ⟨op, m, 0, baseIdx + i⟩

private theorem bigAndLab_flat_eq (op m baseIdx count : ℕ) :
    rpnBigAnd m ((List.range count).map fun i => [⟨op, m, 0, baseIdx + i⟩]) =
      (bigAndLabPrefix op m baseIdx count ++ [RpnInstr.bot m, RpnInstr.neg]) ++
      List.replicate count RpnInstr.and := by
  rw [rpnBigAnd_flat]
  have hf : ((List.range count).map fun i => [⟨op, m, 0, baseIdx + i⟩]).flatten =
      bigAndLabPrefix op m baseIdx count := by
    unfold bigAndLabPrefix
    induction count with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.flatten_append, ih]
  rw [hf, rpnTop]; simp only [List.length_map, List.length_range]

theorem emitBigAndLab_meets {w : ℕ} {p : Program} {f emitP : ℕ}
    (hp : p.procs[f]? = some (emitBigAndLab emitP))
    (hemit : Meets w p emitP (emitInstrSpec w)) :
    Meets w p f ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2.1, x.2.2.2, rpnAddr, outPos])
      (fun x => x.1 < 2 ^ w ∧ x.2.1 < 2 ^ w ∧ x.2.2.1 + x.2.2.2 < 2 ^ w)
      (fun x => rpnBigAnd x.2.1 ((List.range x.2.2.2).map fun i => [⟨x.1, x.2.1, 0, x.2.2.1 + i⟩]))
      (fun x => 8 * x.2.2.2 + 8)).withCost fun x _ => 150 * x.1.2.2.2 + 300) := by
  sep_enter ⟨⟨op, m, baseIdx, count⟩, outPos, rem⟩ with hop hm hbc hrem houtw hw100
  sep_words
  sep_apply (show Assn.free (rpnAddr + outPos) rem ≤
      Assn.list (rpnAddr + outPos) (rpnToWords (bigAndLabPrefix op m baseIdx 0)) *
      Assn.free (rpnAddr + (outPos + 4 * 0)) (rem - 4 * 0) * Assn.gc by
    simp [bigAndLabPrefix, rpnToWords, Assn.list_nil]; exact Assn.le_mul_gc _)
  sep_for (fun i (pos : ℕ) =>
    ⟨[op, m, baseIdx, count, rpnAddr, pos, i],
      i ≤ count ∧ pos = outPos + 4 * i,
      60 * (count - i) + 75 * count + 220,
      [Assn.list (rpnAddr + outPos) (rpnToWords (bigAndLabPrefix op m baseIdx i)),
       Assn.free (rpnAddr + (outPos + 4 * i)) (rem - 4 * i)]⟩)
    with pos
  · subst pos
    sep_step from ((op, m, 0, baseIdx + i), outPos + 4 * i, rem - 4 * i)
    sep_apply (show
        Assn.list (rpnAddr + outPos) (rpnToWords (bigAndLabPrefix op m baseIdx i)) *
        Assn.list (rpnAddr + (outPos + 4 * i)) (rpnToWords [⟨op, m, 0, baseIdx + i⟩]) ≤
          Assn.list (rpnAddr + outPos) (rpnToWords (bigAndLabPrefix op m baseIdx (i + 1))) * Assn.gc by
      have hlen : 4 * (bigAndLabPrefix op m baseIdx i).length = 4 * i := by
        simp [bigAndLabPrefix]
      have hsucc : bigAndLabPrefix op m baseIdx (i + 1) =
          bigAndLabPrefix op m baseIdx i ++ [⟨op, m, 0, baseIdx + i⟩] := by
        simp [bigAndLabPrefix, List.range_succ]
      rw [hsucc]; exact rpn_append_list rpnAddr outPos (4 * i) _ _ hlen)
    sep_run
  · subst pos
    sep_step from ((0, m, 0, 0), outPos + 4 * count, rem - 4 * count)
    sep_step from ((5, 0, 0, 0), outPos + (4 * count + 4), rem - (4 * count + 4))
    wr_set mid := bigAndLabPrefix op m baseIdx count ++ [RpnInstr.bot m, RpnInstr.neg]
    sep_apply (show
        Assn.list (rpnAddr + outPos) (rpnToWords (bigAndLabPrefix op m baseIdx count)) *
        Assn.list (rpnAddr + (outPos + 4 * count)) (rpnToWords [⟨0, m, 0, 0⟩]) *
        Assn.list (rpnAddr + (outPos + (4 * count + 4))) (rpnToWords [⟨5, 0, 0, 0⟩]) ≤
          Assn.list (rpnAddr + outPos) (rpnToWords (mid ++ List.replicate 0 RpnInstr.and)) * Assn.gc by
      have hmul : ∀ (k : ℕ) (p1 p2 : List RpnInstr), 4 * p1.length = k →
          Assn.list (rpnAddr + outPos) (rpnToWords p1) *
          Assn.list (rpnAddr + (outPos + k)) (rpnToWords p2) =
            Assn.list (rpnAddr + outPos) (rpnToWords (p1 ++ p2)) := by
        intro k p1 p2 hk
        rw [rpnToWords_append, Assn.list_append, length_rpnToWords, hk, Nat.add_assoc]
      have hlen1 : 4 * (bigAndLabPrefix op m baseIdx count).length = 4 * count := by
        simp [bigAndLabPrefix]
      have hlen2 : 4 * (bigAndLabPrefix op m baseIdx count ++ [RpnInstr.bot m]).length = 4 * count + 4 := by
        simp [bigAndLabPrefix]; wr_omega
      change Assn.list (rpnAddr + outPos) (rpnToWords (bigAndLabPrefix op m baseIdx count)) *
        Assn.list (rpnAddr + (outPos + 4 * count)) (rpnToWords [RpnInstr.bot m]) *
        Assn.list (rpnAddr + (outPos + (4 * count + 4))) (rpnToWords [RpnInstr.neg]) ≤ _
      rw [hmul (4 * count) _ [RpnInstr.bot m] hlen1,
        hmul (4 * count + 4) _ [RpnInstr.neg] hlen2]
      have heq : (bigAndLabPrefix op m baseIdx count ++ [RpnInstr.bot m]) ++ [RpnInstr.neg] =
          mid ++ List.replicate 0 RpnInstr.and := by
        simp [mid, List.append_assoc]
      rw [heq]; exact Assn.le_mul_gc _)
    sep_for (fun i (pos2 : ℕ) =>
      ⟨[op, m, baseIdx, count, rpnAddr, pos2, i],
        i ≤ count ∧ pos2 = outPos + (4 * count + 8 + 4 * i),
        60 * (count - i) + 25,
        [Assn.list (rpnAddr + outPos) (rpnToWords (mid ++ List.replicate i RpnInstr.and)),
         Assn.free (rpnAddr + (outPos + (4 * count + 8 + 4 * i)))
           (rem - (4 * count + 8 + 4 * i))]⟩)
      with pos2
    · subst pos2
      sep_step from ((6, 0, 0, 0), outPos + (4 * count + 8 + 4 * i), rem - (4 * count + 8 + 4 * i))
      sep_apply (show
          Assn.list (rpnAddr + outPos) (rpnToWords (mid ++ List.replicate i RpnInstr.and)) *
          Assn.list (rpnAddr + (outPos + (4 * count + 8 + 4 * i))) (rpnToWords [⟨6, 0, 0, 0⟩]) ≤
            Assn.list (rpnAddr + outPos) (rpnToWords (mid ++ List.replicate (i + 1) RpnInstr.and)) * Assn.gc by
        have hlen : 4 * (mid ++ List.replicate i RpnInstr.and).length = 4 * count + 8 + 4 * i := by
          simp [mid, bigAndLabPrefix]; wr_omega
        have hrep : List.replicate (i + 1) RpnInstr.and = List.replicate i RpnInstr.and ++ [⟨6, 0, 0, 0⟩] := by
          rw [List.replicate_succ']; rfl
        rw [hrep, ← List.append_assoc]
        exact rpn_append_list rpnAddr outPos (4 * count + 8 + 4 * i) _ _ hlen)
      sep_run
    · subst pos2
      dsimp only [Spec.withCost, emitRpnSpec]
      rw [bigAndLab_flat_eq]
      sep_run

/-- Top-level runtime compiler from an encoded MSO₂ query `φ.encode` at `phiAddr` into the RPN
instruction buffer `rpnAddr`, returning the exact instruction count `(rpnOfQuery k φ).length`. -/
wram_def formulaToRpn (emitP bigAndP bodyP : ℕ) (k, phiAddr, stkBase, cap, rpnAddr, stAddr) {
  nV := mem[phiAddr + 4]
  nE := mem[phiAddr + 5]
  m := nV + nE
  outPos := 0
  outPos := bigAndP(13, m, 0, nV, rpnAddr, outPos)
  outPos := bigAndP(14, m, nV, nE, rpnAddr, outPos)
  for t in 0 .. nV {
    mem[(stkBase + 3 * cap) + t] := nE + t
  }
  for t in 0 .. nE {
    mem[(stkBase + 4 * cap) + t] := t
  }
  mem[stkBase + 0] := 0
  mem[stAddr + 0] := 6
  mem[stAddr + 1] := outPos
  mem[stAddr + 2] := 1
  mem[stAddr + 3] := m
  mem[stAddr + 4] := 0
  mem[stAddr + 5] := 0
  mem[stAddr + 6] := nV
  mem[stAddr + 7] := nE
  outPos := bodyP(k, phiAddr, stkBase, cap, rpnAddr, stAddr)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  return outPos / 4
}

/-- Cost bound for `formulaToRpn` on width `k` and query `φ`. -/
def formulaToRpnCost {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) : ℕ :=
  300 * (nV + nE) + 2 * bodyStepCost k * φ.encodeBody.length + 1200

/-- Specification of `formulaToRpn` for any MSO₂ query `φ : Formula lv le 0 0 nV nE`. -/
def formulaToRpnSpec (w : ℕ) :
    Spec (Σ (_k lv le nV nE : ℕ), Formula lv le 0 0 nV nE × ℕ × ℕ) where
  pre := fun ⟨k, _lv, _le, nV, nE, φ, cap, maxRpn⟩ args =>
    ⨆ (phiAddr : ℕ) (stkBase : ℕ) (rpnAddr : ℕ) (stAddr : ℕ),
      ⌜args = [k, phiAddr, stkBase, cap, rpnAddr, stAddr] ∧
        nV + nE + 4 * φ.encodeBody.length + 8 ≤ cap ∧
        4 * (rpnOfQuery k φ).length ≤ maxRpn ∧
        nV + nE + 2 * φ.encodeBody.length + 6 < 2 ^ w ∧
        k + 1 < 2 ^ w ∧
        phiAddr + φ.encode.length < 2 ^ w ∧
        stkBase + 5 * cap < 2 ^ w ∧
        rpnAddr + maxRpn < 2 ^ w ∧
        stAddr + 8 < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      Assn.list phiAddr φ.encode *
      Assn.free stkBase (5 * cap) *
      Assn.free rpnAddr maxRpn *
      Assn.free stAddr 8 *
      $ (formulaToRpnCost k φ : ℤ)
  post := fun ⟨k, _lv, _le, _nV, _nE, φ, cap, maxRpn⟩ args v =>
    ⨆ (phiAddr : ℕ) (stkBase : ℕ) (rpnAddr : ℕ) (stAddr : ℕ),
      ⌜args = [k, phiAddr, stkBase, cap, rpnAddr, stAddr] ∧
        v = (rpnOfQuery k φ).length⌝ *
      Assn.list phiAddr φ.encode *
      Assn.block stkBase (5 * cap) *
      Assn.list rpnAddr (rpnToWords (rpnOfQuery k φ)) *
      Assn.free (rpnAddr + 4 * (rpnOfQuery k φ).length) (maxRpn - 4 * (rpnOfQuery k φ).length) *
      Assn.block stAddr 8

private theorem free_5cap_to_lists (stkBase cap : ℕ) :
    Assn.free stkBase (5 * cap) ≤
      Assn.list stkBase (List.replicate cap 0) *
      Assn.list (stkBase + cap) (List.replicate cap 0) *
      Assn.list (stkBase + 2 * cap) (List.replicate cap 0) *
      Assn.list (stkBase + 3 * cap) (List.replicate cap 0) *
      Assn.list (stkBase + 4 * cap) (List.replicate cap 0) * Assn.gc := by
  have h1 : 5 * cap = cap + (cap + (cap + (cap + cap))) := by wr_omega
  rw [h1, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  have ha2 : stkBase + cap + cap = stkBase + 2 * cap := by wr_omega
  have ha3 : stkBase + 2 * cap + cap = stkBase + 3 * cap := by wr_omega
  have ha4 : stkBase + 3 * cap + cap = stkBase + 4 * cap := by wr_omega
  rw [ha2, ha3, ha4]
  change Assn.list stkBase (List.replicate cap 0) *
    (Assn.list (stkBase + cap) (List.replicate cap 0) *
      (Assn.list (stkBase + 2 * cap) (List.replicate cap 0) *
        (Assn.list (stkBase + 3 * cap) (List.replicate cap 0) *
          Assn.list (stkBase + 4 * cap) (List.replicate cap 0)))) ≤ _
  exact (Assn.le_mul_gc _).trans (le_of_eq (by ac_rfl))

set_option maxHeartbeats 800000 in
theorem formulaToRpn_meets {w : ℕ} {p : Program} {f emitP bigAndP bodyP : ℕ}
    (hp : p.procs[f]? = some (formulaToRpn emitP bigAndP bodyP))
    (hemit : Meets w p emitP (emitInstrSpec w))
    (hbig : Meets w p bigAndP ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2.1, x.2.2.2, rpnAddr, outPos])
      (fun x => x.1 < 2 ^ w ∧ x.2.1 < 2 ^ w ∧ x.2.2.1 + x.2.2.2 < 2 ^ w)
      (fun x => rpnBigAnd x.2.1 ((List.range x.2.2.2).map fun i => [⟨x.1, x.2.1, 0, x.2.2.1 + i⟩]))
      (fun x => 8 * x.2.2.2 + 8)).withCost fun x _ => 150 * x.1.2.2.2 + 300))
    (hbody : Meets w p bodyP (formulaBodyToRpnSpec w)) :
    Meets w p f (formulaToRpnSpec w) := by
  sep_enter ⟨k, lv, le, nV, nE, φ, cap, maxRpn⟩
    with hcap hmaxRpn hm2w hk1 hphi hstk hrpn hst hw100
  dsimp only [formulaToRpnSpec, formulaToRpnCost] at *
  have hsz_le : φ.size ≤ φ.encodeBody.length := formula_size_le_encodeBody φ
  have hlen_enc : φ.encode.length = 6 + φ.encodeBody.length := by simp [Formula.encode]; wr_omega
  have hget4 : φ.encode[4]'(by wr_omega) = nV := by simp [Formula.encode]
  have hget5 : φ.encode[5]'(by wr_omega) = nE := by simp [Formula.encode]
  have hdrop6 : φ.encode.drop 6 = φ.encodeBody := by simp [Formula.encode]
  let gV := rpnBigAnd (nV + nE) ((List.range nV).map fun i => [⟨13, nV + nE, 0, 0 + i⟩])
  let gE := rpnBigAnd (nV + nE) ((List.range nE).map fun j => [⟨14, nV + nE, 0, nV + j⟩])
  have hgV_len : gV.length = 2 * nV + 2 := by
    simp [gV, bigAndLab_flat_eq, bigAndLabPrefix]; wr_omega
  have hgE_len : gE.length = 2 * nE + 2 := by
    simp [gE, bigAndLab_flat_eq, bigAndLabPrefix]; wr_omega
  have hq_eq : rpnOfQuery k φ = (gV ++ gE ++ rpnOfFormula k (VarMap.init nV nE) φ) ++ [RpnInstr.and, RpnInstr.and] := by
    simp only [rpnOfQuery, gV, gE, RpnInstr.labPred, Nat.zero_add, List.append_assoc, List.cons_append, List.nil_append]
  have hq_len : (rpnOfQuery k φ).length = (2 * nV + 2) + (2 * nE + 2) + (rpnOfFormula k (VarMap.init nV nE) φ).length + 2 := by
    rw [hq_eq]; simp [hgV_len, hgE_len]; wr_omega
  sep_words
  sep_step; rw [hget4] at hnV_1; subst nV_1 -- nV
  sep_step; rw [hget5] at hnE_1; subst nE_1 -- nE
  sep_step -- m := nV + nE
  sep_step -- outPos := 0
  sep_step from ((13, nV + nE, 0, nV), 0, maxRpn)
  sep_step from ((14, nV + nE, nV, nE), 8 * nV + 8, maxRpn - (8 * nV + 8))
  sep_apply (show
      Assn.list (rpnAddr + 0) (rpnToWords gV) *
      Assn.list (rpnAddr + (8 * nV + 8)) (rpnToWords gE) ≤
        Assn.list rpnAddr (rpnToWords (gV ++ gE)) * Assn.gc by
    simpa [Nat.add_zero] using rpn_append_list rpnAddr 0 (8 * nV + 8) gV gE (by rw [hgV_len]; wr_omega))
  sep_apply free_5cap_to_lists stkBase cap
  -- Initialize vsBuf[0..nV-1] := nE + t
  sep_for (fun t (vsB : List ℕ) =>
    ⟨[k, phiAddr, stkBase, cap, rpnAddr, stAddr, nV, nE, nV + nE, 8 * nV + 8 + (8 * nE + 8), t],
      t ≤ nV ∧ vsB.length = cap ∧ vsB.take t = (List.range t).map (nE + ·),
      45 * (nV - t) + 45 * nE + 2 * bodyStepCost k * φ.encodeBody.length + 340,
      [Assn.list phiAddr φ.encode,
       Assn.list stkBase (List.replicate cap 0),
       Assn.list (stkBase + cap) (List.replicate cap 0),
       Assn.list (stkBase + 2 * cap) (List.replicate cap 0),
       Assn.list (stkBase + 3 * cap) vsB,
       Assn.list (stkBase + 4 * cap) (List.replicate cap 0),
       Assn.list rpnAddr (rpnToWords (gV ++ gE)),
       Assn.free (rpnAddr + (8 * nV + 8 + (8 * nE + 8))) (maxRpn - (8 * nV + 8 + (8 * nE + 8))),
       Assn.free stAddr 8]⟩)
    with vsB
  · sep_step -- mem[(stkBase + 3 * cap) + t] := nE + t
    have htake' : (vsB.set t (nE + t)).take (t + 1) = (List.range (t + 1)).map (nE + ·) := by
      have h1 := list_take_set_push (buf := vsB) (xs := (List.range t).map (nE + ·)) (val := nE + t)
        (by simpa using hinv_2) (by simp; wr_omega)
      simpa [List.range_succ] using h1
    exact htake'
  · -- Initialize esBuf[0..nE-1] := t
    have hvs_len : vsB.length = cap := hinv_1
    have hvs_take : vsB.take nV = (List.range nV).map (nE + ·) := hinv_2
    clear hinv hinv_1 hinv_2
    sep_for (fun t (esB : List ℕ) =>
      ⟨[k, phiAddr, stkBase, cap, rpnAddr, stAddr, nV, nE, nV + nE, 8 * nV + 8 + (8 * nE + 8), t],
        t ≤ nE ∧ esB.length = cap ∧ esB.take t = List.range t,
        30 * (nE - t) + 2 * bodyStepCost k * φ.encodeBody.length + 240,
        [Assn.list phiAddr φ.encode,
         Assn.list stkBase (List.replicate cap 0),
         Assn.list (stkBase + cap) (List.replicate cap 0),
         Assn.list (stkBase + 2 * cap) (List.replicate cap 0),
         Assn.list (stkBase + 3 * cap) vsB,
         Assn.list (stkBase + 4 * cap) esB,
         Assn.list rpnAddr (rpnToWords (gV ++ gE)),
         Assn.free (rpnAddr + (8 * nV + 8 + (8 * nE + 8))) (maxRpn - (8 * nV + 8 + (8 * nE + 8))),
         Assn.free stAddr 8]⟩)
      with esB
    · sep_step -- mem[(stkBase + 4 * cap) + t] := t
      have htake' : (esB.set t t).take (t + 1) = List.range (t + 1) := by
        have h1 := list_take_set_push (buf := esB) (xs := List.range t) (val := t)
          (by simpa using hinv_2) (by simp; wr_omega)
        simpa [List.range_succ] using h1
      exact htake'
    · -- Push task 0 and initialize stAddr[0..7]
      sep_step -- mem[stkBase + 0] := 0
      have hst_free : Assn.free stAddr 8 = Assn.list stAddr [0, 0, 0, 0, 0, 0, 0, 0] := rfl
      sep_apply (show Assn.free stAddr 8 ≤ Assn.list stAddr [0, 0, 0, 0, 0, 0, 0, 0] * Assn.gc by
        rw [hst_free]; exact Assn.le_mul_gc _)
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      let bufsInit : StackBufs :=
        ⟨(List.replicate cap 0).set 0 0, List.replicate cap 0, List.replicate cap 0, vsB, esB⟩
      have hbufsInit : bufsInit.Ok cap [0] (BirthEnv.init nV nE) :=
        ⟨by simp [bufsInit], by simp [bufsInit], by simp [bufsInit], hvs_len, hinv_1,
          by simpa [bufsInit] using list_take_set_push (buf := List.replicate cap 0) (xs := []) (val := 0) rfl (by simp; wr_omega),
          by simp [bufsInit, BirthEnv.init], by simp [bufsInit, BirthEnv.init],
          by simpa [bufsInit, BirthEnv.init] using hvs_take,
          by simpa [bufsInit, BirthEnv.init] using hinv_2⟩
      let sInit : ParseState k lv le w :=
        ⟨φ.encode, phiAddr, stkBase, cap, rpnAddr, stAddr, maxRpn,
          nV + nE + 2 * φ.encodeBody.length, gV ++ gE ++ rpnOfFormula k (VarMap.init nV nE) φ,
          6, 8 * nV + 8 + (8 * nE + 8), gV ++ gE, [0], BirthEnv.init nV nE, bufsInit,
          φ.encodeBody, rpnOfFormula k (VarMap.init nV nE) φ, 2 * φ.size⟩
      have hsInit_ok : sInit.Ok := by
        dsimp only [ParseState.Ok, sInit]
        have hv_init : ParserValid k lv le (BirthEnv.init nV nE) ([] ++ [0])
            (φ.encodeBody ++ []) (rpnOfFormula k (VarMap.init nV nE) φ ++ []) (0 + 2 * φ.size) :=
          ParserValid.parse (BirthEnv.init_matches nV nE) φ (ParserValid.nil _ (BirthEnv.init_balanced nV nE))
        simp only [List.nil_append, List.append_nil, Nat.zero_add] at hv_init
        refine ⟨hv_init, hbufsInit, hdrop6, by wr_omega, by simp [hgV_len, hgE_len]; wr_omega, rfl,
          by wr_omega, by simp; wr_omega, by simp [BirthEnv.init]; wr_omega,
          hm2w, by wr_omega, hk1, hphi, hstk, hrpn, hst, hw100⟩
      have hcost_body : bodyStepCost k * (2 * φ.size) ≤ 2 * bodyStepCost k * φ.encodeBody.length := by
        calc bodyStepCost k * (2 * φ.size) = 2 * bodyStepCost k * φ.size := by ring
          _ ≤ 2 * bodyStepCost k * φ.encodeBody.length := Nat.mul_le_mul_left _ hsz_le
      sep_apply (show
          Assn.list phiAddr φ.encode *
          Assn.list stkBase ((List.replicate cap 0).set 0 0) *
          Assn.list (stkBase + cap) (List.replicate cap 0) *
          Assn.list (stkBase + 2 * cap) (List.replicate cap 0) *
          Assn.list (stkBase + 3 * cap) vsB *
          Assn.list (stkBase + 4 * cap) esB *
          Assn.list rpnAddr (rpnToWords (gV ++ gE)) *
          Assn.free (rpnAddr + (8 * nV + 8 + (8 * nE + 8))) (maxRpn - (8 * nV + 8 + (8 * nE + 8))) *
          Assn.list stAddr [6, 8 * nV + 8 + (8 * nE + 8), 1, nV + nE, 0, 0, nV, nE] ≤
            sInit.assn * Assn.gc by
        dsimp only [ParseState.assn, stackBufsAssn, stateBlock, sInit, bufsInit, BirthEnv.init]
        simp only [List.length_singleton, List.length_nil, List.length_map, List.length_range]
        exact (Assn.le_mul_gc _).trans (le_of_eq (by ac_rfl)))
      sep_step from ⟨k, lv, le, sInit⟩
      -- Emit final [and, and]
      wr_set bodyRpn := gV ++ gE ++ rpnOfFormula k (VarMap.init nV nE) φ
      have hbr_len : bodyRpn.length = (2 * nV + 2) + (2 * nE + 2) + (rpnOfFormula k (VarMap.init nV nE) φ).length := by
        simp [bodyRpn, hgV_len, hgE_len]; wr_omega
      sep_step from ((6, 0, 0, 0), 4 * bodyRpn.length, maxRpn - 4 * bodyRpn.length)
      sep_step from ((6, 0, 0, 0), 4 * bodyRpn.length + 4, maxRpn - (4 * bodyRpn.length + 4))
      sep_apply (show
          Assn.list rpnAddr (rpnToWords bodyRpn) *
          Assn.list (rpnAddr + 4 * bodyRpn.length) (rpnToWords [⟨6, 0, 0, 0⟩]) *
          Assn.list (rpnAddr + (4 * bodyRpn.length + 4)) (rpnToWords [⟨6, 0, 0, 0⟩]) ≤
            Assn.list rpnAddr (rpnToWords (rpnOfQuery k φ)) * Assn.gc by
        have h1 : Assn.list rpnAddr (rpnToWords bodyRpn) *
            Assn.list (rpnAddr + 4 * bodyRpn.length) (rpnToWords [⟨6, 0, 0, 0⟩]) =
            Assn.list rpnAddr (rpnToWords (bodyRpn ++ [⟨6, 0, 0, 0⟩])) := by
          symm; rw [rpnToWords_append, Assn.list_append, length_rpnToWords]
        have h2 : Assn.list rpnAddr (rpnToWords (bodyRpn ++ [⟨6, 0, 0, 0⟩])) *
            Assn.list (rpnAddr + (4 * bodyRpn.length + 4)) (rpnToWords [⟨6, 0, 0, 0⟩]) =
            Assn.list rpnAddr (rpnToWords ((bodyRpn ++ [⟨6, 0, 0, 0⟩]) ++ [⟨6, 0, 0, 0⟩])) := by
          symm
          rw [rpnToWords_append, Assn.list_append, length_rpnToWords]
          congr 2; simp only [List.length_append, List.length_singleton]; wr_omega
        rw [h1, h2, hq_eq, List.append_assoc]; exact Assn.le_mul_gc _)
      have hdiv4 : (4 * bodyRpn.length + 4 + 4) / 4 = (rpnOfQuery k φ).length := by wr_omega
      have hsteps_eq : sInit.steps = 2 * φ.size := rfl
      rw [hsteps_eq]
      sep_run
      push_cast at hcost_body ⊢; wr_linarith

/-! ## 3. Linked deterministic module `rpnCompileMod` -/

/-- Parameter-free Word-RAM module compiling any encoded MSO₂ query `φ.encode` into RPN. -/
def rpnCompileMod : Module String :=
  ⟨rpnMacrosMod.procs ++
    [("parseAtom", fun idx => parseAtom (idx "emitInstr") (idx "emitInc")),
     ("parseComp", fun idx => parseComp (idx "emitInstr")),
     ("execCloseTask", fun idx => execCloseTask (idx "emitInstr")),
     ("formulaBodyToRpn", fun idx =>
       formulaBodyToRpn (idx "parseAtom") (idx "parseComp") (idx "execCloseTask")),
     ("emitBigAndLab", fun idx => emitBigAndLab (idx "emitInstr")),
     ("formulaToRpn", fun idx =>
       formulaToRpn (idx "emitInstr") (idx "emitBigAndLab") (idx "formulaBodyToRpn"))]⟩

theorem rpnCompileMod_noRand : rpnCompileMod.NoRand := by
  unfold rpnCompileMod rpnMacrosMod
  wram_no_rand

end MinorDecomp.Mso
