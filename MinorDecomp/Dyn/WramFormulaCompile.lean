module

public import MinorDecomp.Dyn.WramFormulaEmitAtom
public import MinorDecomp.Dyn.WramWitnessAut

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Runtime Compiler from `MSO2Formula.encode` to `witnessDTA`

Implements and verifies the complete runtime compiler from an encoded one-free-vertex MSO₂ formula
`φ.encode` (plus treewidth bound `ℓ` and color count `numColors`) to the flat DTA tables of
`witnessDTA ℓ numColors φ` (`[KPS, Claim B.2]`):
* `emitMSO2Rec`: recursive emitter translating any prefix-encoded `MSO2Formula` into exact
  `(msoToTaggedTF ℓ numColors stk φ).encode` bytecode;
* `emitQuery`: emits the fixed 47-word `toMsoQuery` header followed by `emitMSO2Rec`;
* `compileWitnessDTA`: takes `(pF, lenF, pOut, ℓ, numColors, hp)` (no formula-dependent constants
  or precomputed sizes), computes runtime stack/buffer capacities directly from `(lenF, ℓ, numColors)`,
  calls `emitQuery` and `dtaCompileTF`, and writes `[Q, qInit, pAcc, pDelta]` with exact
  `acceptTableList (witnessDTA ℓ numColors φ)` and `deltaTableList (witnessDTA ℓ numColors φ) =
  encodeWitDelta (witnessDTA ℓ numColors φ)`;
* `dtaCompileMod`: single parameter-free `Module String` linking the entire DTA compiler stack.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

/-! ## Section 1: Exact `deltaTableList = encodeWitDelta` Bridge & Size Bounds -/

section CompileHelpers

lemma deltaTableList_eq_encodeWitDelta {σ : ℕ} (A : Mso.DTA (Fin σ × (Fin 1 → Bool))) :
    deltaTableList A = encodeWitDelta A := by
  have hlen : (deltaTableList A).length = (encodeWitDelta A).length := by
    rw [length_deltaTableList, encodeWitDelta_length]; simp; ring
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hi_lt : i < σ * 2 * A.numStates * A.numStates := by
    rw [encodeWitDelta_length] at hi2; exact hi2
  have hQpos : 0 < A.numStates := A.init.pos
  have hQ2pos : 0 < A.numStates * A.numStates := Nat.mul_pos hQpos hQpos
  wr_set Q := A.numStates
  wr_set qr := i % Q
  wr_set t1 := i / Q
  wr_set ql := t1 % Q
  wr_set t2 := t1 / Q
  wr_set bit := t2 % 2
  wr_set code := t2 / 2
  have hqr : qr < Q := Nat.mod_lt i hQpos
  have hql : ql < Q := Nat.mod_lt t1 hQpos
  have hbit : bit < 2 := Nat.mod_lt t2 (by decide)
  have ht1_lt : t1 < σ * 2 * Q := by
    have : i < (σ * 2 * Q) * Q := hi_lt
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at this)
  have ht2_lt : t2 < σ * 2 := by
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht1_lt)
  have hcode : code < σ := by
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht2_lt)
  have hi_eq : i = dtaDeltaIdx Q code bit ql qr := by
    unfold dtaDeltaIdx
    have h1 : t2 = code * 2 + bit := by
      have := Nat.div_add_mod t2 2; wr_omega
    have h2 : t1 = t2 * Q + ql := by
      have := Nat.div_add_mod t1 Q; dsimp only [t2, ql]; rw [Nat.mul_comm]; wr_omega
    have h3 : i = t1 * Q + qr := by
      have := Nat.div_add_mod i Q; dsimp only [t1, qr]; rw [Nat.mul_comm]; wr_omega
    rw [h3, h2, h1]
  have hrhs := encodeWitDelta_getElem A ⟨code, hcode⟩ (decide (bit = 1)) ⟨ql, hql⟩ ⟨qr, hqr⟩
  have hbit_ite : (if decide (bit = 1) = true then 1 else 0) = bit := by
    have : bit = 0 ∨ bit = 1 := by wr_omega
    rcases this with h0 | h1
    · simp [h0]
    · simp [h1]
  have hdec : decodeBits 1 ⟨bit, hbit⟩ = fun _ : Fin 1 => decide (bit = 1) := by
    funext j
    have hj : j = ⟨0, by wr_omega⟩ := Fin.ext (by wr_omega)
    subst hj
    have : bit = 0 ∨ bit = 1 := by wr_omega
    rcases this with h0 | h1
    · simp [decodeBits, h0]
    · simp [decodeBits, h1]
  have hlhs := deltaTableList_getElem_av A ⟨code, hcode⟩ ⟨bit, hbit⟩ ⟨ql, hql⟩ ⟨qr, hqr⟩
  have hidx_eq : (code * 2 ^ 1 + bit) * A.numStates * A.numStates + ql * A.numStates + qr = i := by
    rw [hi_eq]; unfold dtaDeltaIdx; dsimp only [Q]; ring
  have h1 : (deltaTableList A)[i]'hi1 =
      (A.delta (⟨code, hcode⟩, fun _ => decide (bit = 1)) ⟨ql, hql⟩ ⟨qr, hqr⟩).1 := by
    rw [← hdec]
    simpa only [hidx_eq] using hlhs
  have h2 : (encodeWitDelta A)[i]'hi2 =
      (A.delta (⟨code, hcode⟩, fun _ => decide (bit = 1)) ⟨ql, hql⟩ ⟨qr, hqr⟩).1 := by
    dsimp only at hrhs
    have hidx2 : dtaDeltaIdx A.numStates code (if decide (bit = 1) = true then 1 else 0) ql qr = i := by
      rw [hbit_ite, ← hi_eq]
    simpa only [hidx2] using hrhs
  rw [h1, h2]

lemma msoMaxPush_le_encode_length {numColors : ℕ} (φ : MSO2Formula numColors) :
    msoMaxPush φ ≤ φ.encode.length := by
  induction φ with
  | neg φ ih => simp [msoMaxPush, MSO2Formula.encode]; wr_omega
  | and φ₁ φ₂ ih₁ ih₂ => simp [msoMaxPush, MSO2Formula.encode]; wr_omega
  | existsV _ φ ih | existsE _ φ ih | existsVS _ φ ih | existsES _ φ ih =>
    simp [msoMaxPush, MSO2Formula.encode]; wr_omega
  | _ => simp [msoMaxPush]

lemma msoToTaggedTF_encode_length_le {ℓ numColors : ℕ} (φ : MSO2Formula numColors) :
    ∀ stk : List (ℕ × ℕ),
      (msoToTaggedTF ℓ numColors stk φ).encode.length ≤
        φ.encode.length * (230 * (ℓ + 1) + 8 * 2 ^ numColors + 20) := by
  wr_set M := 230 * (ℓ + 1) + 8 * 2 ^ numColors + 20
  have hM : 20 ≤ M := by wr_omega
  induction φ with
  | bot => intro _; simp [msoToTaggedTF, TaggedTF.encode, MSO2Formula.encode]; wr_omega
  | vEq x y =>
    intro stk; dsimp only [msoToTaggedTF, MSO2Formula.encode]
    cases stkLookup stk 0 x <;> cases stkLookup stk 0 y <;> simp [TaggedTF.encode] <;> wr_omega
  | eEq e₁ e₂ =>
    intro stk; dsimp only [msoToTaggedTF, MSO2Formula.encode]
    cases stkLookup stk 1 e₁ <;> cases stkLookup stk 1 e₂ <;> simp [TaggedTF.encode] <;> wr_omega
  | vMem x X =>
    intro stk; dsimp only [msoToTaggedTF, MSO2Formula.encode]
    cases stkLookup stk 0 x <;> cases stkLookup stk 2 X <;> simp [TaggedTF.encode] <;> wr_omega
  | eMem e Y =>
    intro stk; dsimp only [msoToTaggedTF, MSO2Formula.encode]
    cases stkLookup stk 1 e <;> cases stkLookup stk 3 Y <;> simp [TaggedTF.encode] <;> wr_omega
  | inc x e =>
    intro stk; dsimp only [msoToTaggedTF, MSO2Formula.encode]
    cases stkLookup stk 0 x with
    | none => simp [TaggedTF.encode]; wr_omega
    | some ix =>
      cases stkLookup stk 1 e with
      | none => simp [TaggedTF.encode]; wr_omega
      | some ie =>
        rw [encode_inc_eq_incPrefix]; simp [incPrefix_length]; wr_omega
  | col c x =>
    intro stk; dsimp only [msoToTaggedTF, MSO2Formula.encode]
    cases stkLookup stk 0 x with
    | none => simp [TaggedTF.encode]; wr_omega
    | some ix =>
      rw [encode_col_eq_colPrefix]; simp only [List.length_append, List.length_singleton]
      have := colPrefix_length_le c.1 ix (2 ^ numColors)
      simp only [List.length_cons, List.length_nil]
      wr_omega
  | neg φ ih =>
    intro stk
    simp only [msoToTaggedTF, TaggedTF.encode, MSO2Formula.encode, List.length_cons]
    have := ih stk; rw [Nat.add_mul]; wr_omega
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro stk
    simp only [msoToTaggedTF, TaggedTF.encode, MSO2Formula.encode, List.length_cons, List.length_append]
    have h1 := ih₁ stk; have h2 := ih₂ stk
    have : (φ₁.encode.length + φ₂.encode.length + 1) * M =
        φ₁.encode.length * M + φ₂.encode.length * M + M := by ring
    wr_omega
  | existsV x φ ih =>
    intro stk
    simp only [msoToTaggedTF, TaggedTF.encode, MSO2Formula.encode, List.length_cons, List.length_append, List.length_nil]
    have h1 := ih ((0, x) :: stk)
    have : (φ.encode.length + 1 + 1) * M = φ.encode.length * M + 2 * M := by ring
    wr_omega
  | existsE x φ ih =>
    intro stk
    simp only [msoToTaggedTF, TaggedTF.encode, MSO2Formula.encode, List.length_cons, List.length_append, List.length_nil]
    have h1 := ih ((1, x) :: stk)
    have : (φ.encode.length + 1 + 1) * M = φ.encode.length * M + 2 * M := by ring
    wr_omega
  | existsVS x φ ih =>
    intro stk
    simp only [msoToTaggedTF, TaggedTF.encode, MSO2Formula.encode, List.length_cons, List.length_append, List.length_nil]
    have h1 := ih ((2, x) :: stk)
    have : (φ.encode.length + 1 + 1) * M = φ.encode.length * M + 2 * M := by ring
    wr_omega
  | existsES x φ ih =>
    intro stk
    simp only [msoToTaggedTF, TaggedTF.encode, MSO2Formula.encode, List.length_cons, List.length_append, List.length_nil]
    have h1 := ih ((3, x) :: stk)
    have : (φ.encode.length + 1 + 1) * M = φ.encode.length * M + 2 * M := by ring
    wr_omega

/-- Fixed 47-word bytecode prefix of `queryToTaggedTF ℓ numColors φ`. -/
def queryHeader : List ℕ :=
  [7, 7, 2, 3, 0, 0, 6, 0,
   7, 6, 0, 8, 7, 3, 0, 7,
   2, 3, 0, 0, 7, 7, 1, 0,
   1, 6, 8, 7, 3, 0, 7, 2,
   3, 0, 0, 6, 6, 7, 6, 6,
   1, 0, 2, 6, 1, 0, 1]

lemma encode_queryToTaggedTF (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :
    (queryToTaggedTF ℓ numColors φ).encode =
      queryHeader ++ (msoToTaggedTF ℓ numColors [(0, 0), (4, 0)] φ).encode := by
  simp [queryToTaggedTF, queryHeader, TaggedTF.top, TaggedTF.encode_imp, TaggedTF.encode]

lemma queryToTaggedTF_encode_length_le (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :
    (queryToTaggedTF ℓ numColors φ).encode.length ≤
      47 + φ.encode.length * (230 * (ℓ + 1) + 8 * 2 ^ numColors + 20) := by
  rw [encode_queryToTaggedTF, List.length_append]
  have h1 := msoToTaggedTF_encode_length_le (ℓ := ℓ) φ [(0, 0), (4, 0)]
  have hq : queryHeader.length = 47 := rfl
  wr_omega

end CompileHelpers

/-! ## Section 2: Recursive `MSO2Formula` Bytecode Emitter (`emitMSO2Rec`) -/

section WramEmitMSO2Rec

/-- Recursive deterministic emitter translating any prefix-encoded `MSO2Formula` into exact
`(msoToTaggedTF ℓ numColors stk φ).encode` bytecode at `pBuf + pos`. -/
wram_def emitMSO2Rec (self atomP e1 e2 e4 : ℕ)
    (pF, pFCur, pBuf, pos, pStk, depth, B, pow2C) {
  fpos := mem[pFCur]
  tag := mem[pF + fpos]
  mem[pFCur] := fpos + 1
  if tag < 7 {
    pos := atomP(tag, pF, pFCur, pBuf, pos, pStk, depth, B, pow2C)
    return pos
  }
  if tag == 7 {
    pos := e1(pBuf, pos, 6)
    pos := self(pF, pFCur, pBuf, pos, pStk, depth, B, pow2C)
    return pos
  }
  if tag == 8 {
    pos := e1(pBuf, pos, 7)
    pos := self(pF, pFCur, pBuf, pos, pStk, depth, B, pow2C)
    pos := self(pF, pFCur, pBuf, pos, pStk, depth, B, pow2C)
    return pos
  }
  nm := mem[pF + fpos + 1]
  mem[pFCur] := fpos + 2
  if tag < 11 {
    pos := e4(pBuf, pos, 8, 7, 3, 0)
    pos := e4(pBuf, pos, 7, 2, tag - 6, 0)
    pos := e1(pBuf, pos, 0)
  } else {
    pos := e4(pBuf, pos, 8, 7, 2, tag - 8)
    pos := e2(pBuf, pos, 0, 0)
  }
  mem[pStk + 2 * depth] := tag - 9
  mem[pStk + 2 * depth + 1] := nm
  pos := self(pF, pFCur, pBuf, pos, pStk, depth + 1, B, pow2C)
  return pos
}

def emitMSO2RecSpec (ws : ℕ) : Spec MSOEmitIn where
  pre := fun d args =>
    ⨆ (pF : ℕ) (pFCur : ℕ) (pBuf : ℕ) (pStk : ℕ),
      let code := (msoToTaggedTF d.ℓ d.numColors d.stk d.φ).encode
      let fullF := d.preF ++ d.φ.encode ++ d.sufF
      ⌜args = [pF, pFCur, pBuf, d.preBuf.length, pStk, d.stk.length, d.ℓ + 1, 2 ^ d.numColors] ∧
        msoMaxPush d.φ ≤ d.extraStk ∧
        pBuf + d.preBuf.length + code.length + d.rBuf +
          3 ^ (d.ℓ + 1) + 2 ^ d.numColors + d.numColors + (d.stk.length + d.extraStk) + 64 < 2 ^ ws ∧
        pStk + 2 * (d.stk.length + d.extraStk) + 16 < 2 ^ ws ∧
        fullF.length + 16 < 2 ^ ws⌝ *
      Assn.list pF fullF *
      (pFCur ↦ d.preF.length) *
      Assn.list pBuf d.preBuf *
      Assn.block (pBuf + d.preBuf.length) (code.length + d.rBuf) *
      Assn.list pStk (encodeStk d.stk) *
      Assn.block (pStk + 2 * d.stk.length) (2 * d.extraStk)
  post := fun d args pos1 =>
    ⨆ (pF : ℕ) (pFCur : ℕ) (pBuf : ℕ) (pStk : ℕ),
      let code := (msoToTaggedTF d.ℓ d.numColors d.stk d.φ).encode
      let fullF := d.preF ++ d.φ.encode ++ d.sufF
      ⌜args = [pF, pFCur, pBuf, d.preBuf.length, pStk, d.stk.length, d.ℓ + 1, 2 ^ d.numColors] ∧
        pos1 = d.preBuf.length + code.length⌝ *
      Assn.list pF fullF *
      (pFCur ↦ d.preF.length + d.φ.encode.length) *
      Assn.list pBuf (d.preBuf ++ code) *
      Assn.block (pBuf + (d.preBuf ++ code).length) d.rBuf *
      Assn.list pStk (encodeStk d.stk) *
      Assn.block (pStk + 2 * d.stk.length) (2 * d.extraStk)

private def cMSOAtom (d : MSOEmitIn) : ℕ :=
  msoEmitCost d.ℓ d.numColors d.stk.length d.φ

private lemma mso_encode_ne_nil {numColors : ℕ} (φ : MSO2Formula numColors) : φ.encode ≠ [] := by
  cases φ <;> simp [MSO2Formula.encode]

private lemma mso_encode_head {numColors : ℕ} (φ : MSO2Formula numColors) :
    φ.encode[0]'(List.length_pos_of_ne_nil (mso_encode_ne_nil φ)) = φ.encode.headD 0 := by
  cases φ <;> rfl

private lemma mso_encode_head_lt_7 {numColors : ℕ} {φ : MSO2Formula numColors} (h : msoIsAtom φ) :
    φ.encode.headD 0 < 7 := by
  cases φ <;> simp [msoIsAtom, MSO2Formula.encode] at h ⊢

private lemma block_two_pts_rec (p : ℕ) :
    Assn.block p 2 = ⨆ a : ℕ, ⨆ b : ℕ, (p ↦ a) * ((p + 1) ↦ b) := by
  have h1 : ∀ q, Assn.block q 1 = ⨆ v : ℕ, (q ↦ v) := fun q => by
    simp only [Assn.block]
    apply le_antisymm
    · rw [iSup_le_iff]; intro l
      by_cases hl : l.length = 1
      · match l, hl with
        | [v], _ => simp; exact le_iSup (fun v' => (q ↦ v')) v
      · simp [hl, Assn.pure_false_mul]
    · rw [iSup_le_iff]; intro v
      exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list q l) [v])
  rw [show (2 : ℕ) = 1 + 1 from rfl, Assn.block_add, h1, h1]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  exact iSup_comm

private lemma getElem_pre_mid_suf_rec {pre mid suf : List ℕ} {i : ℕ} (hi : i < mid.length) :
    (pre ++ mid ++ suf)[pre.length + i]'(by simp; wr_omega) = mid[i]'hi := by
  simp only [List.append_assoc, List.getElem_append_right (Nat.le_add_right pre.length i),
    Nat.add_sub_cancel_left, List.getElem_append_left hi]

set_option maxHeartbeats 2400000 in
theorem emitMSO2Rec_meets {ws : ℕ} {prog : Program} {f atomP e1 e2 e4 : ℕ}
    (hp_proc : prog.procs[f]? = some (emitMSO2Rec f atomP e1 e2 e4))
    (hatom : Meets ws prog atomP ((emitMSO2AtomSpec ws).withCost fun d _ =>
      msoEmitCost d.ℓ d.numColors d.stk.length d.φ))
    (he1 : Meets ws prog e1 ((emit1Spec ws).withCost fun _ _ => 25))
    (he2 : Meets ws prog e2 ((emit2Spec ws).withCost fun _ _ => 35))
    (he4 : Meets ws prog e4 ((emit4Spec ws).withCost fun _ _ => 55)) :
    Meets ws prog f ((emitMSO2RecSpec ws).withCost fun d _ =>
      msoEmitCost d.ℓ d.numColors d.stk.length d.φ + 60) := by
  change Meets ws prog atomP ((emitMSO2AtomSpec ws).withCost fun d _ => cMSOAtom d) at hatom
  refine meets_of_below (fun d _ => msoSize d.φ) hp_proc fun N hN => ?_
  sep_enter d with hmeas hpush hws hstk_ws hflen
  sep_words
  rcases d with ⟨ℓ, numColors, φ, preF, sufF, preBuf, stk, extraStk, rBuf⟩
  dsimp only at hmeas hpush hws hstk_ws hflen hwords hwords_1 ⊢
  have h64 : 64 < 2 ^ ws := by
    have := Nat.zero_le (3 ^ (ℓ + 1)); have := Nat.zero_le (2 ^ numColors); wr_linarith
  have h1 : 1 < 2 ^ ws := by wr_omega
  have h2 : 2 < 2 ^ ws := by wr_omega
  have h7 : 7 < 2 ^ ws := by wr_omega
  have h8 : 8 < 2 ^ ws := by wr_omega
  have h11 : 11 < 2 ^ ws := by wr_omega
  have hne : φ.encode ≠ [] := mso_encode_ne_nil φ
  have hfull_ne : preF ++ φ.encode ++ sufF ≠ [] := by simp [hne]
  have hpF_end : pF + (preF ++ φ.encode ++ sufF).length ≤ 2 ^ ws := hwords hfull_ne
  have hpos_lt : preF.length < (preF ++ φ.encode ++ sufF).length := by
    have := List.length_pos_of_ne_nil hne; simp; wr_omega
  have hget0 : (preF ++ φ.encode ++ sufF)[preF.length]'hpos_lt = φ.encode.headD 0 := by
    have h0 := getElem_pre_mid_suf_rec (pre := preF) (mid := φ.encode) (suf := sufF)
      (i := 0) (List.length_pos_of_ne_nil hne)
    simpa [mso_encode_head] using h0
  by_cases hat : msoIsAtom φ
  · have hhead_lt : φ.encode.headD 0 < 7 := mso_encode_head_lt_7 hat
    have hcat : cMSOAtom ⟨ℓ, numColors, φ, preF, sufF, preBuf, stk, extraStk, rBuf⟩ =
        msoEmitCost ℓ numColors stk.length φ := rfl
    repeat sep_step
    sep_step from ⟨ℓ, numColors, φ, preF, sufF, preBuf, stk, extraStk, rBuf⟩
    sep_step
  · cases φ with
    | bot | vEq _ _ | eEq _ _ | inc _ _ | vMem _ _ | eMem _ _ | col _ _ =>
      exact False.elim (hat trivial)
    | neg ψ =>
      dsimp only [msoSize, msoMaxPush, msoEmitCost, MSO2Formula.encode, msoToTaggedTF,
        TaggedTF.encode, List.headD] at hmeas hpush hws hflen hget0 hwords_1 ⊢
      wr_set code := (msoToTaggedTF ℓ numColors stk ψ).encode
      have hsplitF : preF ++ (7 :: ψ.encode) ++ sufF = (preF ++ [7]) ++ ψ.encode ++ sufF := by
        simp [List.append_assoc]
      wr_set preF1 : List ℕ := preF ++ [7]
      have hpreF1 : preF1.length = preF.length + 1 := by simp [preF1]
      have hlenF1 : (preF1 ++ ψ.encode ++ sufF).length = (preF ++ (7 :: ψ.encode) ++ sufF).length := by
        rw [← hsplitF]
      have hcode_def : (msoToTaggedTF ℓ numColors stk ψ).encode.length = code.length := rfl
      have hlen_neg1 : (preBuf ++ [6]).length = preBuf.length + 1 := by simp
      have hlen_neg2 : (6 :: code).length = code.length + 1 := rfl
      have hws_neg : pBuf + preBuf.length + (code.length + 1) + rBuf +
          3 ^ (ℓ + 1) + 2 ^ numColors + numColors + (stk.length + extraStk) + 64 < 2 ^ ws := by
        simpa [hcode_def, List.length_cons] using hws
      have hws_neg_buf : pBuf + preBuf.length + (code.length + 1) + rBuf + 64 < 2 ^ ws := by
        have := Nat.zero_le (3 ^ (ℓ + 1)); have := Nat.zero_le (2 ^ numColors); wr_linarith
      repeat sep_step
      sep_apply (show Assn.block (pBuf + preBuf.length) ((6 :: code).length + rBuf) =
          Assn.block (pBuf + preBuf.length) (1 + (code.length + rBuf)) by
        congr 1; simp; wr_omega)
      sep_step from (preBuf, 6, code.length + rBuf)
      sep_apply (show Assn.list pF (preF ++ (7 :: ψ.encode) ++ sufF) =
          Assn.list pF (preF1 ++ ψ.encode ++ sufF) by rw [hsplitF])
      sep_apply (show (pFCur ↦ preF.length + 1) = (pFCur ↦ preF1.length) by rw [hpreF1])
      sep_step -- seq_assoc
      sep_step from ⟨ℓ, numColors, ψ, preF1, sufF, preBuf ++ [6], stk, extraStk, rBuf⟩
      sep_apply (show Assn.list pF (preF1 ++ ψ.encode ++ sufF) =
          Assn.list pF (preF ++ (7 :: ψ.encode) ++ sufF) by rw [hsplitF])
      sep_apply (show (pFCur ↦ preF1.length + ψ.encode.length) =
          (pFCur ↦ preF.length + (7 :: ψ.encode).length) by congr 1; simp [preF1]; wr_omega)
      sep_apply (show Assn.list pBuf ((preBuf ++ [6]) ++ code) =
          Assn.list pBuf (preBuf ++ (6 :: code)) by simp [List.append_assoc])
      have hblk_neg : Assn.block (pBuf + ((preBuf ++ [6]) ++ code).length) rBuf =
          Assn.block (pBuf + (preBuf ++ (6 :: code)).length) rBuf := by simp [List.append_assoc]
      sep_apply hblk_neg
      sep_step
    | and ψ₁ ψ₂ =>
      dsimp only [msoSize, msoMaxPush, msoEmitCost, MSO2Formula.encode, msoToTaggedTF,
        TaggedTF.encode, List.headD] at hmeas hpush hws hflen hget0 hwords_1 ⊢
      wr_set c1 := (msoToTaggedTF ℓ numColors stk ψ₁).encode
      wr_set c2 := (msoToTaggedTF ℓ numColors stk ψ₂).encode
      have hsplit1 : preF ++ (8 :: (ψ₁.encode ++ ψ₂.encode)) ++ sufF =
          (preF ++ [8]) ++ ψ₁.encode ++ (ψ₂.encode ++ sufF) := by simp [List.append_assoc]
      have hsplit2 : (preF ++ [8]) ++ ψ₁.encode ++ (ψ₂.encode ++ sufF) =
          (preF ++ [8] ++ ψ₁.encode) ++ ψ₂.encode ++ sufF := by simp [List.append_assoc]
      wr_set preF1 : List ℕ := preF ++ [8]
      wr_set preF2 : List ℕ := preF1 ++ ψ₁.encode
      have hpreF1 : preF1.length = preF.length + 1 := by simp [preF1]
      have hpreF2 : preF2.length = preF1.length + ψ₁.encode.length := by simp [preF2]
      have hlenF1 : (preF1 ++ ψ₁.encode ++ (ψ₂.encode ++ sufF)).length =
          (preF ++ (8 :: (ψ₁.encode ++ ψ₂.encode)) ++ sufF).length := by rw [← hsplit1]
      have hlenF2 : (preF2 ++ ψ₂.encode ++ sufF).length =
          (preF ++ (8 :: (ψ₁.encode ++ ψ₂.encode)) ++ sufF).length := by rw [← hsplit2, ← hsplit1]
      have hc1_def : (msoToTaggedTF ℓ numColors stk ψ₁).encode.length = c1.length := rfl
      have hc2_def : (msoToTaggedTF ℓ numColors stk ψ₂).encode.length = c2.length := rfl
      have hc12_len : (c1 ++ c2).length = c1.length + c2.length := List.length_append
      have hlen_and0 : (preBuf ++ [7]).length = preBuf.length + 1 := by simp
      have hlen_and1 : ((preBuf ++ [7]) ++ c1).length = preBuf.length + 1 + c1.length := by simp; wr_omega
      have hlen_and2 : (7 :: (c1 ++ c2)).length = 1 + c1.length + c2.length := by simp; wr_omega
      have hws_and : pBuf + preBuf.length + (1 + c1.length + c2.length) + rBuf +
          3 ^ (ℓ + 1) + 2 ^ numColors + numColors + (stk.length + extraStk) + 64 < 2 ^ ws := by
        have hlen7 : (7 :: ((msoToTaggedTF ℓ numColors stk ψ₁).encode ++ (msoToTaggedTF ℓ numColors stk ψ₂).encode)).length =
            1 + c1.length + c2.length := by simp [hc1_def, hc2_def]; wr_omega
        rwa [hlen7] at hws
      have hws_and_buf : pBuf + preBuf.length + (1 + c1.length + c2.length) + rBuf + 64 < 2 ^ ws := by
        have := Nat.zero_le (3 ^ (ℓ + 1)); have := Nat.zero_le (2 ^ numColors); wr_linarith
      have hpush1 : msoMaxPush ψ₁ ≤ extraStk := le_trans (le_max_left _ _) hpush
      have hpush2 : msoMaxPush ψ₂ ≤ extraStk := le_trans (le_max_right _ _) hpush
      repeat sep_step
      sep_apply (show Assn.block (pBuf + preBuf.length) ((7 :: (c1 ++ c2)).length + rBuf) =
          Assn.block (pBuf + preBuf.length) (1 + (c1.length + (c2.length + rBuf))) by
        congr 1; simp; wr_omega)
      sep_step from (preBuf, 7, c1.length + (c2.length + rBuf))
      sep_apply (show Assn.list pF (preF ++ (8 :: (ψ₁.encode ++ ψ₂.encode)) ++ sufF) =
          Assn.list pF (preF1 ++ ψ₁.encode ++ (ψ₂.encode ++ sufF)) by rw [hsplit1])
      sep_apply (show (pFCur ↦ preF.length + 1) = (pFCur ↦ preF1.length) by rw [hpreF1])
      sep_step -- seq_assoc
      sep_step from ⟨ℓ, numColors, ψ₁, preF1, ψ₂.encode ++ sufF, preBuf ++ [7], stk, extraStk, c2.length + rBuf⟩
      sep_apply (show Assn.list pF (preF1 ++ ψ₁.encode ++ (ψ₂.encode ++ sufF)) =
          Assn.list pF (preF2 ++ ψ₂.encode ++ sufF) by rw [hsplit2])
      sep_apply (show (pFCur ↦ preF1.length + ψ₁.encode.length) = (pFCur ↦ preF2.length) by rw [hpreF2])
      sep_step -- seq_assoc
      sep_step from ⟨ℓ, numColors, ψ₂, preF2, sufF, (preBuf ++ [7]) ++ c1, stk, extraStk, rBuf⟩
      sep_apply (show Assn.list pF (preF2 ++ ψ₂.encode ++ sufF) =
          Assn.list pF (preF ++ (8 :: (ψ₁.encode ++ ψ₂.encode)) ++ sufF) by
        rw [← hsplit2, ← hsplit1])
      sep_apply (show (pFCur ↦ preF2.length + ψ₂.encode.length) =
          (pFCur ↦ preF.length + (8 :: (ψ₁.encode ++ ψ₂.encode)).length) by
        congr 1; simp [preF2, preF1]; wr_omega)
      sep_apply (show Assn.list pBuf (((preBuf ++ [7]) ++ c1) ++ c2) =
          Assn.list pBuf (preBuf ++ (7 :: (c1 ++ c2))) by simp [List.append_assoc])
      have hblk_and : Assn.block (pBuf + (((preBuf ++ [7]) ++ c1) ++ c2).length) rBuf =
          Assn.block (pBuf + (preBuf ++ (7 :: (c1 ++ c2))).length) rBuf := by simp [List.append_assoc]
      sep_apply hblk_and
      sep_step
    | existsV x ψ =>
      wr_set code := (msoToTaggedTF ℓ numColors ((0, x) :: stk) ψ).encode
      have henc : (msoToTaggedTF ℓ numColors stk (MSO2Formula.existsV x ψ)).encode =
          [8, 7, 3, 0, 7, 2, 3, 0, 0] ++ code := by
        simp [msoToTaggedTF, TaggedTF.encode, code]
      rw [henc] at hws ⊢
      dsimp only [msoSize, msoMaxPush, msoEmitCost, MSO2Formula.encode, List.headD] at hmeas hpush hws hflen hget0 hwords_1 ⊢
      have hget1 : (preF ++ (9 :: x :: ψ.encode) ++ sufF)[preF.length + 1]'(by simp) = x :=
        getElem_pre_mid_suf_rec (mid := 9 :: x :: ψ.encode) (i := 1) (by simp)
      have hx_ws : x < 2 ^ ws := hwords_1 x (by simp)
      have hsplitF : preF ++ (9 :: x :: ψ.encode) ++ sufF = (preF ++ [9, x]) ++ ψ.encode ++ sufF := by
        simp [List.append_assoc]
      wr_set preF1 : List ℕ := preF ++ [9, x]
      have hpreF1 : preF1.length = preF.length + 2 := by simp [preF1]
      have hlenF1 : (preF1 ++ ψ.encode ++ sufF).length = (preF ++ (9 :: x :: ψ.encode) ++ sufF).length := by
        rw [← hsplitF]
      have hcode_def : (msoToTaggedTF ℓ numColors ((0, x) :: stk) ψ).encode.length = code.length := rfl
      have hlen_ev0 : (preBuf ++ [8, 7, 3, 0]).length = preBuf.length + 4 := by simp
      have hlen_ev0b : ((preBuf ++ [8, 7, 3, 0]) ++ [7, 2, 3, 0]).length = preBuf.length + 8 := by simp
      have hlen_ev1 : (((preBuf ++ [8, 7, 3, 0]) ++ [7, 2, 3, 0]) ++ [0]).length = preBuf.length + 9 := by simp
      have hlen_ev2 : ([8, 7, 3, 0, 7, 2, 3, 0, 0] ++ code).length = 9 + code.length := by simp; wr_omega
      have hws_ev : pBuf + preBuf.length + (9 + code.length) + rBuf +
          3 ^ (ℓ + 1) + 2 ^ numColors + numColors + (stk.length + extraStk) + 64 < 2 ^ ws := by
        rwa [hlen_ev2] at hws
      have hws_ev_buf : pBuf + preBuf.length + (9 + code.length) + rBuf + 64 < 2 ^ ws := by
        have := Nat.zero_le (3 ^ (ℓ + 1)); have := Nat.zero_le (2 ^ numColors); wr_linarith
      have hstk_split : Assn.block (pStk + 2 * stk.length) (2 * extraStk) =
          Assn.block (pStk + 2 * stk.length) 2 *
          Assn.block (pStk + 2 * (stk.length + 1)) (2 * (extraStk - 1)) := by
        rw [show 2 * extraStk = 2 + 2 * (extraStk - 1) by wr_omega, Assn.block_add,
          show pStk + 2 * stk.length + 2 = pStk + 2 * (stk.length + 1) by wr_omega]
      sep_apply hstk_split
      sep_apply (block_two_pts_rec (pStk + 2 * stk.length))
      repeat sep_step
      have hblk_ev0 : Assn.block (pBuf + preBuf.length) (([8, 7, 3, 0, 7, 2, 3, 0, 0] ++ code).length + rBuf) =
          Assn.block (pBuf + preBuf.length) (4 + (5 + (code.length + rBuf))) := by
        congr 1; simp; wr_omega
      sep_apply hblk_ev0
      sep_step from (preBuf, 8, 7, 3, 0, 5 + (code.length + rBuf))
      have hblk_ev1 : Assn.block (pBuf + (preBuf ++ [8, 7, 3, 0]).length) (5 + (code.length + rBuf)) =
          Assn.block (pBuf + (preBuf ++ [8, 7, 3, 0]).length) (4 + (1 + (code.length + rBuf))) := by
        congr 1; wr_omega
      sep_apply hblk_ev1
      sep_step -- seq_assoc
      sep_step from (preBuf ++ [8, 7, 3, 0], 7, 2, 3, 0, 1 + (code.length + rBuf))
      sep_step from ((preBuf ++ [8, 7, 3, 0]) ++ [7, 2, 3, 0], 0, code.length + rBuf)
      repeat sep_step
      sep_apply (show Assn.list pStk (encodeStk stk) *
          ((pStk + 2 * stk.length) ↦ 0) * ((pStk + 2 * stk.length + 1) ↦ x) =
          Assn.list pStk (encodeStk ((0, x) :: stk)) by
        rw [encodeStk_cons, Assn.list_append, encodeStk_length, Assn.list_cons, Assn.list_cons,
          Assn.list_nil, mul_one, mul_assoc])
      sep_apply (show Assn.list pF (preF ++ (9 :: x :: ψ.encode) ++ sufF) =
          Assn.list pF (preF1 ++ ψ.encode ++ sufF) by rw [hsplitF])
      sep_apply (show (pFCur ↦ preF.length + 2) = (pFCur ↦ preF1.length) by rw [hpreF1])
      sep_step from ⟨ℓ, numColors, ψ, preF1, sufF, ((preBuf ++ [8, 7, 3, 0]) ++ [7, 2, 3, 0]) ++ [0],
        (0, x) :: stk, extraStk - 1, rBuf⟩
      sep_apply (show Assn.list pStk (encodeStk ((0, x) :: stk)) =
          Assn.list pStk (encodeStk stk) * Assn.list (pStk + 2 * stk.length) [0, x] by
        rw [encodeStk_cons, Assn.list_append, encodeStk_length])
      sep_apply (Assn.list_le_block (a := pStk + 2 * stk.length) (l := [0, x]) (n := 2) rfl)
      sep_apply hstk_split.symm
      sep_apply (show Assn.list pF (preF1 ++ ψ.encode ++ sufF) =
          Assn.list pF (preF ++ (9 :: x :: ψ.encode) ++ sufF) by rw [hsplitF])
      sep_apply (show (pFCur ↦ preF1.length + ψ.encode.length) =
          (pFCur ↦ preF.length + (9 :: x :: ψ.encode).length) by congr 1; simp [preF1]; wr_omega)
      have hlist_ev : Assn.list pBuf ((((preBuf ++ [8, 7, 3, 0]) ++ [7, 2, 3, 0]) ++ [0]) ++ code) =
          Assn.list pBuf (preBuf ++ ([8, 7, 3, 0, 7, 2, 3, 0, 0] ++ code)) := by
        simp [List.append_assoc]
      have hblk_ev2 : Assn.block (pBuf + ((((preBuf ++ [8, 7, 3, 0]) ++ [7, 2, 3, 0]) ++ [0]) ++ code).length) rBuf =
          Assn.block (pBuf + (preBuf ++ ([8, 7, 3, 0, 7, 2, 3, 0, 0] ++ code)).length) rBuf := by
        simp [List.append_assoc]
      sep_apply hlist_ev
      sep_apply hblk_ev2
      sep_step
    | existsE e ψ =>
      wr_set code := (msoToTaggedTF ℓ numColors ((1, e) :: stk) ψ).encode
      have henc : (msoToTaggedTF ℓ numColors stk (MSO2Formula.existsE e ψ)).encode =
          [8, 7, 3, 0, 7, 2, 4, 0, 0] ++ code := by
        simp [msoToTaggedTF, TaggedTF.encode, code]
      rw [henc] at hws ⊢
      dsimp only [msoSize, msoMaxPush, msoEmitCost, MSO2Formula.encode, List.headD] at hmeas hpush hws hflen hget0 hwords_1 ⊢
      have hget1 : (preF ++ (10 :: e :: ψ.encode) ++ sufF)[preF.length + 1]'(by simp) = e :=
        getElem_pre_mid_suf_rec (mid := 10 :: e :: ψ.encode) (i := 1) (by simp)
      have he_ws : e < 2 ^ ws := hwords_1 e (by simp)
      have hsplitF : preF ++ (10 :: e :: ψ.encode) ++ sufF = (preF ++ [10, e]) ++ ψ.encode ++ sufF := by
        simp [List.append_assoc]
      wr_set preF1 : List ℕ := preF ++ [10, e]
      have hpreF1 : preF1.length = preF.length + 2 := by simp [preF1]
      have hlenF1 : (preF1 ++ ψ.encode ++ sufF).length = (preF ++ (10 :: e :: ψ.encode) ++ sufF).length := by
        rw [← hsplitF]
      have hcode_def : (msoToTaggedTF ℓ numColors ((1, e) :: stk) ψ).encode.length = code.length := rfl
      have hlen_ee0 : (preBuf ++ [8, 7, 3, 0]).length = preBuf.length + 4 := by simp
      have hlen_ee0b : ((preBuf ++ [8, 7, 3, 0]) ++ [7, 2, 4, 0]).length = preBuf.length + 8 := by simp
      have hlen_ee1 : (((preBuf ++ [8, 7, 3, 0]) ++ [7, 2, 4, 0]) ++ [0]).length = preBuf.length + 9 := by simp
      have hlen_ee2 : ([8, 7, 3, 0, 7, 2, 4, 0, 0] ++ code).length = 9 + code.length := by simp; wr_omega
      have hws_ee : pBuf + preBuf.length + (9 + code.length) + rBuf +
          3 ^ (ℓ + 1) + 2 ^ numColors + numColors + (stk.length + extraStk) + 64 < 2 ^ ws := by
        rwa [hlen_ee2] at hws
      have hws_ee_buf : pBuf + preBuf.length + (9 + code.length) + rBuf + 64 < 2 ^ ws := by
        have := Nat.zero_le (3 ^ (ℓ + 1)); have := Nat.zero_le (2 ^ numColors); wr_linarith
      have hstk_split : Assn.block (pStk + 2 * stk.length) (2 * extraStk) =
          Assn.block (pStk + 2 * stk.length) 2 *
          Assn.block (pStk + 2 * (stk.length + 1)) (2 * (extraStk - 1)) := by
        rw [show 2 * extraStk = 2 + 2 * (extraStk - 1) by wr_omega, Assn.block_add,
          show pStk + 2 * stk.length + 2 = pStk + 2 * (stk.length + 1) by wr_omega]
      sep_apply hstk_split
      sep_apply (block_two_pts_rec (pStk + 2 * stk.length))
      repeat sep_step
      have hblk_ee0 : Assn.block (pBuf + preBuf.length) (([8, 7, 3, 0, 7, 2, 4, 0, 0] ++ code).length + rBuf) =
          Assn.block (pBuf + preBuf.length) (4 + (5 + (code.length + rBuf))) := by
        congr 1; simp; wr_omega
      sep_apply hblk_ee0
      sep_step from (preBuf, 8, 7, 3, 0, 5 + (code.length + rBuf))
      have hblk_ee1 : Assn.block (pBuf + (preBuf ++ [8, 7, 3, 0]).length) (5 + (code.length + rBuf)) =
          Assn.block (pBuf + (preBuf ++ [8, 7, 3, 0]).length) (4 + (1 + (code.length + rBuf))) := by
        congr 1; wr_omega
      sep_apply hblk_ee1
      sep_step -- seq_assoc
      sep_step from (preBuf ++ [8, 7, 3, 0], 7, 2, 4, 0, 1 + (code.length + rBuf))
      sep_step from ((preBuf ++ [8, 7, 3, 0]) ++ [7, 2, 4, 0], 0, code.length + rBuf)
      repeat sep_step
      sep_apply (show Assn.list pStk (encodeStk stk) *
          ((pStk + 2 * stk.length) ↦ 1) * ((pStk + 2 * stk.length + 1) ↦ e) =
          Assn.list pStk (encodeStk ((1, e) :: stk)) by
        rw [encodeStk_cons, Assn.list_append, encodeStk_length, Assn.list_cons, Assn.list_cons,
          Assn.list_nil, mul_one, mul_assoc])
      sep_apply (show Assn.list pF (preF ++ (10 :: e :: ψ.encode) ++ sufF) =
          Assn.list pF (preF1 ++ ψ.encode ++ sufF) by rw [hsplitF])
      sep_apply (show (pFCur ↦ preF.length + 2) = (pFCur ↦ preF1.length) by rw [hpreF1])
      sep_step from ⟨ℓ, numColors, ψ, preF1, sufF, ((preBuf ++ [8, 7, 3, 0]) ++ [7, 2, 4, 0]) ++ [0],
        (1, e) :: stk, extraStk - 1, rBuf⟩
      sep_apply (show Assn.list pStk (encodeStk ((1, e) :: stk)) =
          Assn.list pStk (encodeStk stk) * Assn.list (pStk + 2 * stk.length) [1, e] by
        rw [encodeStk_cons, Assn.list_append, encodeStk_length])
      sep_apply (Assn.list_le_block (a := pStk + 2 * stk.length) (l := [1, e]) (n := 2) rfl)
      sep_apply hstk_split.symm
      sep_apply (show Assn.list pF (preF1 ++ ψ.encode ++ sufF) =
          Assn.list pF (preF ++ (10 :: e :: ψ.encode) ++ sufF) by rw [hsplitF])
      sep_apply (show (pFCur ↦ preF1.length + ψ.encode.length) =
          (pFCur ↦ preF.length + (10 :: e :: ψ.encode).length) by congr 1; simp [preF1]; wr_omega)
      have hlist_ee : Assn.list pBuf ((((preBuf ++ [8, 7, 3, 0]) ++ [7, 2, 4, 0]) ++ [0]) ++ code) =
          Assn.list pBuf (preBuf ++ ([8, 7, 3, 0, 7, 2, 4, 0, 0] ++ code)) := by
        simp [List.append_assoc]
      have hblk_ee2 : Assn.block (pBuf + ((((preBuf ++ [8, 7, 3, 0]) ++ [7, 2, 4, 0]) ++ [0]) ++ code).length) rBuf =
          Assn.block (pBuf + (preBuf ++ ([8, 7, 3, 0, 7, 2, 4, 0, 0] ++ code)).length) rBuf := by
        simp [List.append_assoc]
      sep_apply hlist_ee
      sep_apply hblk_ee2
      sep_step
    | existsVS X ψ =>
      wr_set code := (msoToTaggedTF ℓ numColors ((2, X) :: stk) ψ).encode
      have henc : (msoToTaggedTF ℓ numColors stk (MSO2Formula.existsVS X ψ)).encode =
          [8, 7, 2, 3, 0, 0] ++ code := by
        simp [msoToTaggedTF, TaggedTF.encode, code]
      rw [henc] at hws ⊢
      dsimp only [msoSize, msoMaxPush, msoEmitCost, MSO2Formula.encode, List.headD] at hmeas hpush hws hflen hget0 hwords_1 ⊢
      have hget1 : (preF ++ (11 :: X :: ψ.encode) ++ sufF)[preF.length + 1]'(by simp) = X :=
        getElem_pre_mid_suf_rec (mid := 11 :: X :: ψ.encode) (i := 1) (by simp)
      have hX_ws : X < 2 ^ ws := hwords_1 X (by simp)
      have hsplitF : preF ++ (11 :: X :: ψ.encode) ++ sufF = (preF ++ [11, X]) ++ ψ.encode ++ sufF := by
        simp [List.append_assoc]
      wr_set preF1 : List ℕ := preF ++ [11, X]
      have hpreF1 : preF1.length = preF.length + 2 := by simp [preF1]
      have hlenF1 : (preF1 ++ ψ.encode ++ sufF).length = (preF ++ (11 :: X :: ψ.encode) ++ sufF).length := by
        rw [← hsplitF]
      have hcode_def : (msoToTaggedTF ℓ numColors ((2, X) :: stk) ψ).encode.length = code.length := rfl
      have hlen_vs0 : (preBuf ++ [8, 7, 2, 3]).length = preBuf.length + 4 := by simp
      have hlen_vs1 : ((preBuf ++ [8, 7, 2, 3]) ++ [0, 0]).length = preBuf.length + 6 := by simp
      have hlen_vs2 : ([8, 7, 2, 3, 0, 0] ++ code).length = 6 + code.length := by simp; wr_omega
      have hws_vs : pBuf + preBuf.length + (6 + code.length) + rBuf +
          3 ^ (ℓ + 1) + 2 ^ numColors + numColors + (stk.length + extraStk) + 64 < 2 ^ ws := by
        rwa [hlen_vs2] at hws
      have hws_vs_buf : pBuf + preBuf.length + (6 + code.length) + rBuf + 64 < 2 ^ ws := by
        have := Nat.zero_le (3 ^ (ℓ + 1)); have := Nat.zero_le (2 ^ numColors); wr_linarith
      have hstk_split : Assn.block (pStk + 2 * stk.length) (2 * extraStk) =
          Assn.block (pStk + 2 * stk.length) 2 *
          Assn.block (pStk + 2 * (stk.length + 1)) (2 * (extraStk - 1)) := by
        rw [show 2 * extraStk = 2 + 2 * (extraStk - 1) by wr_omega, Assn.block_add,
          show pStk + 2 * stk.length + 2 = pStk + 2 * (stk.length + 1) by wr_omega]
      sep_apply hstk_split
      sep_apply (block_two_pts_rec (pStk + 2 * stk.length))
      repeat sep_step
      have hblk_vs0 : Assn.block (pBuf + preBuf.length) (([8, 7, 2, 3, 0, 0] ++ code).length + rBuf) =
          Assn.block (pBuf + preBuf.length) (4 + (2 + (code.length + rBuf))) := by
        congr 1; simp; wr_omega
      sep_apply hblk_vs0
      sep_step from (preBuf, 8, 7, 2, 3, 2 + (code.length + rBuf))
      sep_step from (preBuf ++ [8, 7, 2, 3], 0, 0, code.length + rBuf)
      repeat sep_step
      sep_apply (show Assn.list pStk (encodeStk stk) *
          ((pStk + 2 * stk.length) ↦ 2) * ((pStk + 2 * stk.length + 1) ↦ X) =
          Assn.list pStk (encodeStk ((2, X) :: stk)) by
        rw [encodeStk_cons, Assn.list_append, encodeStk_length, Assn.list_cons, Assn.list_cons,
          Assn.list_nil, mul_one, mul_assoc])
      sep_apply (show Assn.list pF (preF ++ (11 :: X :: ψ.encode) ++ sufF) =
          Assn.list pF (preF1 ++ ψ.encode ++ sufF) by rw [hsplitF])
      sep_apply (show (pFCur ↦ preF.length + 2) = (pFCur ↦ preF1.length) by rw [hpreF1])
      sep_step from ⟨ℓ, numColors, ψ, preF1, sufF, (preBuf ++ [8, 7, 2, 3]) ++ [0, 0],
        (2, X) :: stk, extraStk - 1, rBuf⟩
      sep_apply (show Assn.list pStk (encodeStk ((2, X) :: stk)) =
          Assn.list pStk (encodeStk stk) * Assn.list (pStk + 2 * stk.length) [2, X] by
        rw [encodeStk_cons, Assn.list_append, encodeStk_length])
      sep_apply (Assn.list_le_block (a := pStk + 2 * stk.length) (l := [2, X]) (n := 2) rfl)
      sep_apply hstk_split.symm
      sep_apply (show Assn.list pF (preF1 ++ ψ.encode ++ sufF) =
          Assn.list pF (preF ++ (11 :: X :: ψ.encode) ++ sufF) by rw [hsplitF])
      sep_apply (show (pFCur ↦ preF1.length + ψ.encode.length) =
          (pFCur ↦ preF.length + (11 :: X :: ψ.encode).length) by congr 1; simp [preF1]; wr_omega)
      have hlist_vs : Assn.list pBuf (((preBuf ++ [8, 7, 2, 3]) ++ [0, 0]) ++ code) =
          Assn.list pBuf (preBuf ++ ([8, 7, 2, 3, 0, 0] ++ code)) := by
        simp [List.append_assoc]
      have hblk_vs2 : Assn.block (pBuf + (((preBuf ++ [8, 7, 2, 3]) ++ [0, 0]) ++ code).length) rBuf =
          Assn.block (pBuf + (preBuf ++ ([8, 7, 2, 3, 0, 0] ++ code)).length) rBuf := by
        simp [List.append_assoc]
      sep_apply hlist_vs
      sep_apply hblk_vs2
      sep_step
    | existsES Y ψ =>
      wr_set code := (msoToTaggedTF ℓ numColors ((3, Y) :: stk) ψ).encode
      have henc : (msoToTaggedTF ℓ numColors stk (MSO2Formula.existsES Y ψ)).encode =
          [8, 7, 2, 4, 0, 0] ++ code := by
        simp [msoToTaggedTF, TaggedTF.encode, code]
      rw [henc] at hws ⊢
      dsimp only [msoSize, msoMaxPush, msoEmitCost, MSO2Formula.encode, List.headD] at hmeas hpush hws hflen hget0 hwords_1 ⊢
      have hget1 : (preF ++ (12 :: Y :: ψ.encode) ++ sufF)[preF.length + 1]'(by simp) = Y :=
        getElem_pre_mid_suf_rec (mid := 12 :: Y :: ψ.encode) (i := 1) (by simp)
      have hY_ws : Y < 2 ^ ws := hwords_1 Y (by simp)
      have hsplitF : preF ++ (12 :: Y :: ψ.encode) ++ sufF = (preF ++ [12, Y]) ++ ψ.encode ++ sufF := by
        simp [List.append_assoc]
      wr_set preF1 : List ℕ := preF ++ [12, Y]
      have hpreF1 : preF1.length = preF.length + 2 := by simp [preF1]
      have hlenF1 : (preF1 ++ ψ.encode ++ sufF).length = (preF ++ (12 :: Y :: ψ.encode) ++ sufF).length := by
        rw [← hsplitF]
      have hcode_def : (msoToTaggedTF ℓ numColors ((3, Y) :: stk) ψ).encode.length = code.length := rfl
      have hlen_es0 : (preBuf ++ [8, 7, 2, 4]).length = preBuf.length + 4 := by simp
      have hlen_es1 : ((preBuf ++ [8, 7, 2, 4]) ++ [0, 0]).length = preBuf.length + 6 := by simp
      have hlen_es2 : ([8, 7, 2, 4, 0, 0] ++ code).length = 6 + code.length := by simp; wr_omega
      have hws_es : pBuf + preBuf.length + (6 + code.length) + rBuf +
          3 ^ (ℓ + 1) + 2 ^ numColors + numColors + (stk.length + extraStk) + 64 < 2 ^ ws := by
        rwa [hlen_es2] at hws
      have hws_es_buf : pBuf + preBuf.length + (6 + code.length) + rBuf + 64 < 2 ^ ws := by
        have := Nat.zero_le (3 ^ (ℓ + 1)); have := Nat.zero_le (2 ^ numColors); wr_linarith
      have hstk_split : Assn.block (pStk + 2 * stk.length) (2 * extraStk) =
          Assn.block (pStk + 2 * stk.length) 2 *
          Assn.block (pStk + 2 * (stk.length + 1)) (2 * (extraStk - 1)) := by
        rw [show 2 * extraStk = 2 + 2 * (extraStk - 1) by wr_omega, Assn.block_add,
          show pStk + 2 * stk.length + 2 = pStk + 2 * (stk.length + 1) by wr_omega]
      sep_apply hstk_split
      sep_apply (block_two_pts_rec (pStk + 2 * stk.length))
      repeat sep_step
      have hblk_es0 : Assn.block (pBuf + preBuf.length) (([8, 7, 2, 4, 0, 0] ++ code).length + rBuf) =
          Assn.block (pBuf + preBuf.length) (4 + (2 + (code.length + rBuf))) := by
        congr 1; simp; wr_omega
      sep_apply hblk_es0
      sep_step from (preBuf, 8, 7, 2, 4, 2 + (code.length + rBuf))
      sep_step from (preBuf ++ [8, 7, 2, 4], 0, 0, code.length + rBuf)
      repeat sep_step
      sep_apply (show Assn.list pStk (encodeStk stk) *
          ((pStk + 2 * stk.length) ↦ 3) * ((pStk + 2 * stk.length + 1) ↦ Y) =
          Assn.list pStk (encodeStk ((3, Y) :: stk)) by
        rw [encodeStk_cons, Assn.list_append, encodeStk_length, Assn.list_cons, Assn.list_cons,
          Assn.list_nil, mul_one, mul_assoc])
      sep_apply (show Assn.list pF (preF ++ (12 :: Y :: ψ.encode) ++ sufF) =
          Assn.list pF (preF1 ++ ψ.encode ++ sufF) by rw [hsplitF])
      sep_apply (show (pFCur ↦ preF.length + 2) = (pFCur ↦ preF1.length) by rw [hpreF1])
      sep_step from ⟨ℓ, numColors, ψ, preF1, sufF, (preBuf ++ [8, 7, 2, 4]) ++ [0, 0],
        (3, Y) :: stk, extraStk - 1, rBuf⟩
      sep_apply (show Assn.list pStk (encodeStk ((3, Y) :: stk)) =
          Assn.list pStk (encodeStk stk) * Assn.list (pStk + 2 * stk.length) [3, Y] by
        rw [encodeStk_cons, Assn.list_append, encodeStk_length])
      sep_apply (Assn.list_le_block (a := pStk + 2 * stk.length) (l := [3, Y]) (n := 2) rfl)
      sep_apply hstk_split.symm
      sep_apply (show Assn.list pF (preF1 ++ ψ.encode ++ sufF) =
          Assn.list pF (preF ++ (12 :: Y :: ψ.encode) ++ sufF) by rw [hsplitF])
      sep_apply (show (pFCur ↦ preF1.length + ψ.encode.length) =
          (pFCur ↦ preF.length + (12 :: Y :: ψ.encode).length) by congr 1; simp [preF1]; wr_omega)
      have hlist_es : Assn.list pBuf (((preBuf ++ [8, 7, 2, 4]) ++ [0, 0]) ++ code) =
          Assn.list pBuf (preBuf ++ ([8, 7, 2, 4, 0, 0] ++ code)) := by
        simp [List.append_assoc]
      have hblk_es2 : Assn.block (pBuf + (((preBuf ++ [8, 7, 2, 4]) ++ [0, 0]) ++ code).length) rBuf =
          Assn.block (pBuf + (preBuf ++ ([8, 7, 2, 4, 0, 0] ++ code)).length) rBuf := by
        simp [List.append_assoc]
      sep_apply hlist_es
      sep_apply hblk_es2
      sep_step

end WramEmitMSO2Rec

/-! ## Section 3: Top-Level `emitQuery`, `compileWitnessDTA`, and `dtaCompileMod` -/

section WramCompileWitnessDTA

/-- Emits the complete `(queryToTaggedTF ℓ numColors φ).encode` bytecode starting at `pBuf[0]`,
using `pStk` (size `2 * (2 + extraStk)`) and 1-word cursor `pFCur`. -/
wram_def emitQuery (e3 e4 recP : ℕ) (pF, pBuf, pStk, pFCur, B, pow2C) {
  mem[pFCur] := 0
  mem[pStk] := 4
  mem[pStk + 1] := 0
  mem[pStk + 2] := 0
  mem[pStk + 3] := 0
  pos := e4(pBuf, 0, 7, 7, 2, 3)
  pos := e4(pBuf, pos, 0, 0, 6, 0)
  pos := e4(pBuf, pos, 7, 6, 0, 8)
  pos := e4(pBuf, pos, 7, 3, 0, 7)
  pos := e4(pBuf, pos, 2, 3, 0, 0)
  pos := e4(pBuf, pos, 7, 7, 1, 0)
  pos := e4(pBuf, pos, 1, 6, 8, 7)
  pos := e4(pBuf, pos, 3, 0, 7, 2)
  pos := e4(pBuf, pos, 3, 0, 0, 6)
  pos := e4(pBuf, pos, 6, 7, 6, 6)
  pos := e4(pBuf, pos, 1, 0, 2, 6)
  pos := e3(pBuf, pos, 1, 0, 1)
  pos := recP(pF, pFCur, pBuf, pos, pStk, 2, B, pow2C)
  return pos
}

def emitQuerySpec (ws : ℕ) : Spec (Σ numColors : ℕ, ℕ × MSO2Formula numColors × ℕ × ℕ) where
  pre := fun ⟨numColors, ℓ, φ, extraStk, rBuf⟩ args =>
    ⨆ (pF : ℕ) (pBuf : ℕ) (pStk : ℕ) (pFCur : ℕ),
      let code := (queryToTaggedTF ℓ numColors φ).encode
      ⌜args = [pF, pBuf, pStk, pFCur, ℓ + 1, 2 ^ numColors] ∧
        msoMaxPush φ ≤ extraStk ∧
        pBuf + code.length + rBuf +
          3 ^ (ℓ + 1) + 2 ^ numColors + numColors + (2 + extraStk) + 64 < 2 ^ ws ∧
        pStk + 2 * (2 + extraStk) + 16 < 2 ^ ws ∧
        φ.encode.length + 16 < 2 ^ ws⌝ *
      Assn.list pF φ.encode *
      Assn.block pBuf (code.length + rBuf) *
      Assn.block pStk (2 * (2 + extraStk)) *
      Assn.block pFCur 1
  post := fun ⟨numColors, ℓ, φ, extraStk, rBuf⟩ args pos1 =>
    ⨆ (pF : ℕ) (pBuf : ℕ) (pStk : ℕ) (pFCur : ℕ),
      let code := (queryToTaggedTF ℓ numColors φ).encode
      ⌜args = [pF, pBuf, pStk, pFCur, ℓ + 1, 2 ^ numColors] ∧
        pos1 = code.length⌝ *
      Assn.list pF φ.encode *
      Assn.list pBuf code *
      Assn.block (pBuf + code.length) rBuf *
      Assn.block pStk (2 * (2 + extraStk)) *
      Assn.block pFCur 1

private def cEmitRec (d : MSOEmitIn) : ℕ :=
  msoEmitCost d.ℓ d.numColors d.stk.length d.φ + 60

set_option maxHeartbeats 1200000 in
theorem emitQuery_meets {ws : ℕ} {prog : Program} {f e3 e4 recP : ℕ}
    (hp_proc : prog.procs[f]? = some (emitQuery e3 e4 recP))
    (he3 : Meets ws prog e3 ((emit3Spec ws).withCost fun _ _ => 45))
    (he4 : Meets ws prog e4 ((emit4Spec ws).withCost fun _ _ => 55))
    (hrec : Meets ws prog recP ((emitMSO2RecSpec ws).withCost fun d _ =>
      msoEmitCost d.ℓ d.numColors d.stk.length d.φ + 60)) :
    Meets ws prog f ((emitQuerySpec ws).withCost fun ⟨numColors, ℓ, φ, _, _⟩ _ =>
      msoEmitCost ℓ numColors 2 φ + 1200) := by
  change Meets ws prog recP ((emitMSO2RecSpec ws).withCost fun d _ => cEmitRec d) at hrec
  sep_enter ⟨numColors, ℓ, φ, extraStk, rBuf⟩ with hpush hws hstk_ws hflen
  rw [encode_queryToTaggedTF] at hws ⊢
  sep_words
  wr_set body := (msoToTaggedTF ℓ numColors [(0, 0), (4, 0)] φ).encode
  have hqh : queryHeader.length = 47 := rfl
  have hq_len : (queryHeader ++ body).length = 47 + body.length := by simp [hqh]
  have hbody_def : (msoToTaggedTF ℓ numColors [(0, 0), (4, 0)] φ).encode.length = body.length := rfl
  have htot_len : (queryToTaggedTF ℓ numColors φ).encode.length = 47 + body.length := by
    rw [encode_queryToTaggedTF, hq_len]
  have hws' : pBuf + (47 + body.length) + rBuf +
      3 ^ (ℓ + 1) + 2 ^ numColors + numColors + (2 + extraStk) + 64 < 2 ^ ws := by
    rwa [hq_len] at hws
  have hws_buf : pBuf + (47 + body.length) + rBuf + 64 < 2 ^ ws := by
    have := Nat.zero_le (3 ^ (ℓ + 1)); have := Nat.zero_le (2 ^ numColors); wr_linarith
  have h64 : 64 < 2 ^ ws := by
    have := Nat.zero_le (3 ^ (ℓ + 1)); have := Nat.zero_le (2 ^ numColors); wr_linarith
  have h1 : 1 < 2 ^ ws := by wr_omega
  have h2 : 2 < 2 ^ ws := by wr_omega
  have h3 : 3 < 2 ^ ws := by wr_omega
  have h4 : 4 < 2 ^ ws := by wr_omega
  have h6 : 6 < 2 ^ ws := by wr_omega
  have h7 : 7 < 2 ^ ws := by wr_omega
  have h8 : 8 < 2 ^ ws := by wr_omega
  have hstk_split : Assn.block pStk (2 * (2 + extraStk)) =
      Assn.block pStk 4 * Assn.block (pStk + 4) (2 * extraStk) := by
    rw [show 2 * (2 + extraStk) = 4 + 2 * extraStk by wr_omega, Assn.block_add]
  have hcur_pts : Assn.block pFCur 1 = ⨆ v : ℕ, (pFCur ↦ v) := by
    simp only [Assn.block]; apply le_antisymm
    · rw [iSup_le_iff]; intro l
      by_cases hl : l.length = 1
      · match l, hl with | [v], _ => simp; exact le_iSup (fun v' => (pFCur ↦ v')) v
      · simp [hl, Assn.pure_false_mul]
    · rw [iSup_le_iff]; intro v
      exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list pFCur l) [v])
  sep_apply hstk_split
  sep_apply (block_four_pts pStk)
  sep_apply hcur_pts
  repeat sep_step
  have htk : ∀ k ≤ 47, (queryHeader.take k).length = k := fun k hk => by
    simp [hqh, hk]
  have step4 : ∀ (k k2 a b c d : ℕ),
      queryHeader.take k ++ [a, b, c, d] = queryHeader.take k2 →
      ∀ (rem1 rem2 : ℕ), rem1 = 4 + rem2 →
        Assn.list pBuf (queryHeader.take k ++ [a, b, c, d]) *
          Assn.block (pBuf + (queryHeader.take k ++ [a, b, c, d]).length) rem1 =
        Assn.list pBuf (queryHeader.take k2) *
          Assn.block (pBuf + (queryHeader.take k2).length) (4 + rem2) := by
    intro k k2 a b c d heq rem1 rem2 hrem; rw [heq, hrem]
  have step3 : ∀ (k k2 a b c d : ℕ),
      queryHeader.take k ++ [a, b, c, d] = queryHeader.take k2 →
      ∀ (rem1 rem2 : ℕ), rem1 = 3 + rem2 →
        Assn.list pBuf (queryHeader.take k ++ [a, b, c, d]) *
          Assn.block (pBuf + (queryHeader.take k ++ [a, b, c, d]).length) rem1 =
        Assn.list pBuf (queryHeader.take k2) *
          Assn.block (pBuf + (queryHeader.take k2).length) (3 + rem2) := by
    intro k k2 a b c d heq rem1 rem2 hrem; rw [heq, hrem]
  have hbuf0 : Assn.block pBuf ((queryHeader ++ body).length + rBuf) =
      Assn.list pBuf (queryHeader.take 0) *
      Assn.block (pBuf + (queryHeader.take 0).length) (4 + (43 + (body.length + rBuf))) := by
    simp only [List.take_zero, Assn.list_nil, one_mul, List.length_nil, Nat.add_zero,
      List.length_append, hqh]
    congr 1; wr_omega
  sep_apply hbuf0
  have _ := htk 0 (by wr_omega); sep_step from (queryHeader.take 0, 7, 7, 2, 3, 43 + (body.length + rBuf))
  sep_apply (step4 0 4 7 7 2 3 rfl (43 + (body.length + rBuf)) (39 + (body.length + rBuf)) (by wr_omega))
  have _ := htk 4 (by wr_omega); sep_step from (queryHeader.take 4, 0, 0, 6, 0, 39 + (body.length + rBuf))
  sep_apply (step4 4 8 0 0 6 0 rfl (39 + (body.length + rBuf)) (35 + (body.length + rBuf)) (by wr_omega))
  have _ := htk 8 (by wr_omega); sep_step from (queryHeader.take 8, 7, 6, 0, 8, 35 + (body.length + rBuf))
  sep_apply (step4 8 12 7 6 0 8 rfl (35 + (body.length + rBuf)) (31 + (body.length + rBuf)) (by wr_omega))
  have _ := htk 12 (by wr_omega); sep_step from (queryHeader.take 12, 7, 3, 0, 7, 31 + (body.length + rBuf))
  sep_apply (step4 12 16 7 3 0 7 rfl (31 + (body.length + rBuf)) (27 + (body.length + rBuf)) (by wr_omega))
  have _ := htk 16 (by wr_omega); sep_step from (queryHeader.take 16, 2, 3, 0, 0, 27 + (body.length + rBuf))
  sep_apply (step4 16 20 2 3 0 0 rfl (27 + (body.length + rBuf)) (23 + (body.length + rBuf)) (by wr_omega))
  have _ := htk 20 (by wr_omega); sep_step from (queryHeader.take 20, 7, 7, 1, 0, 23 + (body.length + rBuf))
  sep_apply (step4 20 24 7 7 1 0 rfl (23 + (body.length + rBuf)) (19 + (body.length + rBuf)) (by wr_omega))
  have _ := htk 24 (by wr_omega); sep_step from (queryHeader.take 24, 1, 6, 8, 7, 19 + (body.length + rBuf))
  sep_apply (step4 24 28 1 6 8 7 rfl (19 + (body.length + rBuf)) (15 + (body.length + rBuf)) (by wr_omega))
  have _ := htk 28 (by wr_omega); sep_step from (queryHeader.take 28, 3, 0, 7, 2, 15 + (body.length + rBuf))
  sep_apply (step4 28 32 3 0 7 2 rfl (15 + (body.length + rBuf)) (11 + (body.length + rBuf)) (by wr_omega))
  have _ := htk 32 (by wr_omega); sep_step from (queryHeader.take 32, 3, 0, 0, 6, 11 + (body.length + rBuf))
  sep_apply (step4 32 36 3 0 0 6 rfl (11 + (body.length + rBuf)) (7 + (body.length + rBuf)) (by wr_omega))
  have _ := htk 36 (by wr_omega); sep_step from (queryHeader.take 36, 6, 7, 6, 6, 7 + (body.length + rBuf))
  sep_apply (step4 36 40 6 7 6 6 rfl (7 + (body.length + rBuf)) (3 + (body.length + rBuf)) (by wr_omega))
  have _ := htk 40 (by wr_omega); sep_step from (queryHeader.take 40, 1, 0, 2, 6, 3 + (body.length + rBuf))
  sep_apply (step3 40 44 1 0 2 6 rfl (3 + (body.length + rBuf)) (body.length + rBuf) (by wr_omega))
  have _ := htk 44 (by wr_omega); sep_step from (queryHeader.take 44, 1, 0, 1, body.length + rBuf)
  have hhdr_eq : queryHeader.take 44 ++ [1, 0, 1] = queryHeader := rfl
  sep_apply (congrArg (Assn.list pBuf) hhdr_eq)
  sep_apply (congrArg (fun l => Assn.block (pBuf + l.length) (body.length + rBuf)) hhdr_eq)
  sep_apply (show ((pStk ↦ 4) * ((pStk + 1) ↦ 0) * ((pStk + 2) ↦ 0) * ((pStk + 3) ↦ 0)) =
      Assn.list pStk (encodeStk [(0, 0), (4, 0)]) by
    simp [encodeStk, Assn.list_cons, Assn.list_nil, mul_assoc])
  sep_apply (show Assn.list pF φ.encode = Assn.list pF ([] ++ φ.encode ++ []) by simp)
  sep_apply (show (pFCur ↦ 0) = (pFCur ↦ ([] : List ℕ).length) from rfl)
  sep_apply (show Assn.block (pStk + 4) (2 * extraStk) =
      Assn.block (pStk + 2 * [(0, 0), (4, 0)].length) (2 * extraStk) from rfl)
  have hcRec : cEmitRec ⟨ℓ, numColors, φ, [], [], queryHeader, [(0, 0), (4, 0)], extraStk, rBuf⟩ =
      msoEmitCost ℓ numColors 2 φ + 60 := rfl
  sep_step from ⟨ℓ, numColors, φ, [], [], queryHeader, [(0, 0), (4, 0)], extraStk, rBuf⟩
  sep_apply (show Assn.block (pStk + 2 * [(0, 0), (4, 0)].length) (2 * extraStk) =
      Assn.block (pStk + 4) (2 * extraStk) from rfl)
  sep_apply (show Assn.list pF ([] ++ φ.encode ++ []) = Assn.list pF φ.encode by simp)
  sep_apply (Assn.list_le_block (a := pStk) (l := encodeStk [(0, 0), (4, 0)]) (n := 4) rfl)
  sep_apply hstk_split.symm
  sep_apply (show (pFCur ↦ ([] : List ℕ).length + φ.encode.length) ≤ Assn.block pFCur 1 by
    rw [hcur_pts]; exact le_iSup (fun v => (pFCur ↦ v)) _)
  have hblk_end : Assn.block (pBuf + (queryHeader ++ body).length) rBuf =
      Assn.block (pBuf + (queryToTaggedTF ℓ numColors φ).encode.length) rBuf := by
    rw [encode_queryToTaggedTF]
  sep_apply hblk_end
  sep_step

/-- Helper that allocates the formula cursor/stack/bytecode buffer in bump-heap `[hp, hp1)`,
emits `(queryToTaggedTF ℓ numColors φ).encode`, and resets `mem[hp] := 0`. -/
wram_def compileWitPrep (emitQP : ℕ) (pF, lenF, B, pow2C, hp) {
  stkWords := 2 * (2 + lenF)
  bufCap := 47 + lenF * (230 * B + 8 * pow2C + 20)
  pFCur := hp
  pStk := hp + 1
  pBuf := pStk + stkWords
  hp1 := pBuf + bufCap
  posEnd := emitQP(pF, pBuf, pStk, pFCur, B, pow2C)
  mem[pFCur] := 0
  return hp1
}

/-- Top-level runtime compiler from `(pF, lenF, pOut, ℓ, numColors, hp)` to the flat DTA tables
of `witnessDTA ℓ numColors φ` in bump-heap `[hp, hp')`. -/
wram_def compileWitnessDTA (powP prepP tfCompP : ℕ)
    (pF, lenF, pOut, ell, numColors, hp) {
  B := ell + 1
  pow2C := powP(2, numColors)
  pow3 := powP(3, B)
  sig := 1 + pow3 + B * pow2C + B * B
  hp1 := prepP(pF, lenF, B, pow2C, hp)
  pBuf := hp + 1 + 2 * (2 + lenF)
  hp2 := tfCompP(pBuf, hp, pOut, sig, 2, pow3, B, pow2C, hp1)
  return hp2
}

/-- Scratch words consumed by `compileWitPrep` (cursor + stack + bytecode buffer). -/
def compileWitPrepWords (ℓ numColors : ℕ) (φ : MSO2Formula numColors) : ℕ :=
  let B := ℓ + 1
  let pow2C := 2 ^ numColors
  1 + 2 * (2 + φ.encode.length) + (47 + φ.encode.length * (230 * B + 8 * pow2C + 20))

/-- Total bump-heap words required by `compileWitnessDTA` for `(ℓ, numColors, φ)`. -/
def compileWitHeapNeed (ℓ numColors : ℕ) (φ : MSO2Formula numColors) : ℕ :=
  compileWitPrepWords ℓ numColors φ + (queryToTaggedTF ℓ numColors φ).heapNeed ℓ (2 ^ numColors)

/-- Extra word-size headroom required by `compileWitnessDTA`. -/
def compileWitWsNeed (ℓ numColors : ℕ) (φ : MSO2Formula numColors) : ℕ :=
  let B := ℓ + 1
  let pow2C := 2 ^ numColors
  let t := queryToTaggedTF ℓ numColors φ
  t.wsNeed ℓ pow2C + treeAlphabetSize ℓ pow2C 1 + 3 ^ B + pow2C + numColors + φ.encode.length + 256

/-- Explicit computable time bound of `compileWitnessDTA`. -/
def compileWitTimeNeed (Tfill Tcopy : ℕ → ℕ) (ℓ numColors : ℕ) (φ : MSO2Formula numColors) : ℕ :=
  40 * numColors + 40 * (ℓ + 1) + msoEmitCost ℓ numColors 2 φ +
    (queryToTaggedTF ℓ numColors φ).timeNeed Tfill Tcopy ℓ (2 ^ numColors) + 1900

def compileWitPrepSpec (ws : ℕ) : Spec (Σ numColors : ℕ, ℕ × MSO2Formula numColors) where
  pre := fun ⟨numColors, ℓ, φ⟩ args =>
    ⨆ (pF : ℕ) (hp : ℕ),
      ⌜args = [pF, φ.encode.length, ℓ + 1, 2 ^ numColors, hp] ∧
        hp + compileWitPrepWords ℓ numColors φ +
          3 ^ (ℓ + 1) + 2 ^ numColors + numColors + φ.encode.length + 128 < 2 ^ ws ∧
        φ.encode.length + 16 < 2 ^ ws⌝ *
      Assn.list pF φ.encode *
      Assn.free hp (compileWitPrepWords ℓ numColors φ)
  post := fun ⟨numColors, ℓ, φ⟩ args hp1 =>
    ⨆ (pF : ℕ) (hp : ℕ),
      let stkWords := 2 * (2 + φ.encode.length)
      let bufCap := 47 + φ.encode.length * (230 * (ℓ + 1) + 8 * 2 ^ numColors + 20)
      let code := (queryToTaggedTF ℓ numColors φ).encode
      ⌜args = [pF, φ.encode.length, ℓ + 1, 2 ^ numColors, hp] ∧
        hp1 = hp + compileWitPrepWords ℓ numColors φ⌝ *
      Assn.list pF φ.encode *
      (hp ↦ 0) *
      Assn.block (hp + 1) stkWords *
      Assn.list (hp + 1 + stkWords) code *
      Assn.block (hp + 1 + stkWords + code.length) (bufCap - code.length)

def compileWitnessDTASpec (ws : ℕ) : Spec (Σ numColors : ℕ, ℕ × MSO2Formula numColors × ℕ) where
  pre := fun ⟨numColors, ℓ, φ, r⟩ args =>
    ⨆ (pF : ℕ) (pOut : ℕ) (hp : ℕ),
      ⌜args = [pF, φ.encode.length, pOut, ℓ, numColors, hp] ∧
        hp + compileWitHeapNeed ℓ numColors φ + r + compileWitWsNeed ℓ numColors φ < 2 ^ ws ∧
        pOut + 4 < 2 ^ ws ∧ φ.encode.length + 16 < 2 ^ ws⌝ *
      Assn.list pF φ.encode *
      Assn.block pOut 4 *
      Assn.free hp (compileWitHeapNeed ℓ numColors φ + r)
  post := fun ⟨numColors, ℓ, φ, r⟩ args hp2 =>
    ⨆ (pF : ℕ) (pOut : ℕ) (hp : ℕ) (pAccOut : ℕ),
      let A := witnessDTA ℓ numColors φ
      let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
      ⌜args = [pF, φ.encode.length, pOut, ℓ, numColors, hp] ∧
        hp ≤ pAccOut ∧ hp2 = pAccOut + dtaTableWords σ 1 A.numStates ∧
        hp2 = hp + compileWitHeapNeed ℓ numColors φ⌝ *
      Assn.list pF φ.encode *
      Assn.list pOut [A.numStates, A.init.1, pAccOut, pAccOut + A.numStates] *
      Assn.block hp (pAccOut - hp) *
      Assn.list pAccOut (acceptTableList A) *
      Assn.list (pAccOut + A.numStates) (encodeWitDelta A) *
      Assn.free hp2 r

private def cEmitQ (x : Σ numColors : ℕ, ℕ × MSO2Formula numColors × ℕ × ℕ) : ℕ :=
  msoEmitCost x.2.1 x.1 2 x.2.2.1 + 1200

private def cWitPrep (x : Σ numColors : ℕ, ℕ × MSO2Formula numColors) : ℕ :=
  msoEmitCost x.2.1 x.1 2 x.2.2 + 1350

private def cTFComp (Tfill Tcopy : ℕ → ℕ) (d : TFAtomIn) : ℕ :=
  d.t.timeNeed Tfill Tcopy d.ℓ d.lv + 80

private lemma free_split_compile (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b :=
  Assn.free_add p a b

private lemma free_le_block_compile (p n : ℕ) : Assn.free p n ≤ Assn.block p n := by
  unfold Assn.free Assn.block
  exact le_trans (by simp [List.length_replicate])
    (le_iSup (fun l : List ℕ => ⌜l.length = n⌝ * Assn.list p l) (List.replicate n 0))

private lemma block_one_pts_compile (p : ℕ) : Assn.block p 1 = ⨆ v : ℕ, (p ↦ v) := by
  simp only [Assn.block]; apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · match l, hl with | [v], _ => simp; exact le_iSup (fun v' => (p ↦ v')) v
    · simp [hl, Assn.pure_false_mul]
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

set_option maxHeartbeats 1000000 in
theorem compileWitPrep_meets {ws : ℕ} {prog : Program} {f emitQP : ℕ}
    (hp_proc : prog.procs[f]? = some (compileWitPrep emitQP))
    (hemitQ : Meets ws prog emitQP ((emitQuerySpec ws).withCost fun ⟨numColors, ℓ, φ, _, _⟩ _ =>
      msoEmitCost ℓ numColors 2 φ + 1200)) :
    Meets ws prog f ((compileWitPrepSpec ws).withCost fun ⟨numColors, ℓ, φ⟩ _ =>
      msoEmitCost ℓ numColors 2 φ + 1350) := by
  change Meets ws prog emitQP ((emitQuerySpec ws).withCost fun x _ => cEmitQ x) at hemitQ
  sep_enter ⟨numColors, ℓ, φ⟩ with hws hflen
  unfold compileWitPrepWords at hws ⊢
  dsimp only at hws ⊢
  sep_words
  wr_set B := ℓ + 1
  wr_set pow2C := 2 ^ numColors
  wr_set stkWords := 2 * (2 + φ.encode.length)
  wr_set bufCap := 47 + φ.encode.length * (230 * B + 8 * pow2C + 20)
  have hcode_le : (queryToTaggedTF ℓ numColors φ).encode.length ≤ bufCap :=
    queryToTaggedTF_encode_length_le ℓ numColors φ
  wr_set rBuf := bufCap - (queryToTaggedTF ℓ numColors φ).encode.length
  have hbuf_eq : (queryToTaggedTF ℓ numColors φ).encode.length + rBuf = bufCap := by wr_omega
  have hpush_le : msoMaxPush φ ≤ φ.encode.length := msoMaxPush_le_encode_length φ
  have h128 : 128 < 2 ^ ws := by
    have := Nat.zero_le (3 ^ B); have := Nat.zero_le pow2C; wr_linarith
  have h230 : 230 * B + 8 * pow2C + 20 < 2 ^ ws := by
    have hlen_pos : 1 ≤ φ.encode.length := List.length_pos_of_ne_nil (mso_encode_ne_nil φ)
    have hmul : 230 * B + 8 * pow2C + 20 ≤ φ.encode.length * (230 * B + 8 * pow2C + 20) :=
      Nat.le_mul_of_pos_left _ hlen_pos
    have hbc : 47 + φ.encode.length * (230 * B + 8 * pow2C + 20) = bufCap := rfl
    have := Nat.zero_le (3 ^ B); have := Nat.zero_le pow2C
    wr_linarith
  have hbufCap_ws : 47 + φ.encode.length * (230 * B + 8 * pow2C + 20) < 2 ^ ws := by
    change bufCap < 2 ^ ws
    have := Nat.zero_le (3 ^ B); have := Nat.zero_le pow2C; wr_linarith
  have hbufMul_ws : φ.encode.length * (230 * B + 8 * pow2C + 20) < 2 ^ ws := by wr_omega
  have h230a_ws : 230 * B + 8 * pow2C < 2 ^ ws := by wr_omega
  have h230b_ws : 230 * B < 2 ^ ws := by wr_omega
  have h8p_ws : 8 * pow2C < 2 ^ ws := by wr_omega
  have hsplit_hp : Assn.free hp (1 + stkWords + bufCap) =
      Assn.free hp 1 * Assn.free (hp + 1) stkWords * Assn.free (hp + 1 + stkWords) bufCap := by
    rw [show 1 + stkWords + bufCap = 1 + (stkWords + bufCap) by wr_omega,
      free_split_compile, free_split_compile]
    simp only [Nat.add_assoc, mul_assoc]
  sep_apply hsplit_hp
  sep_apply (free_le_block_compile hp 1)
  sep_apply (free_le_block_compile (hp + 1) stkWords)
  sep_apply (free_le_block_compile (hp + 1 + stkWords) bufCap)
  sep_step -- stkWords
  sep_step -- bufCap
  sep_step -- pFCur
  sep_step -- pStk
  sep_step -- pBuf
  have hpBuf_eq : pBuf = hp + 1 + stkWords := by dsimp only [stkWords]; wr_omega
  have hbufC_eq : bufCap_1 = bufCap := by dsimp only [bufCap, B, pow2C]; wr_omega
  subst hpBuf_eq; subst hbufC_eq
  have hhp1_ws : hp + 1 + stkWords + bufCap < 2 ^ ws := by
    have := Nat.zero_le (3 ^ B); have := Nat.zero_le pow2C; wr_linarith
  sep_step -- hp1
  subst hhp1
  have heq_ws : hp + 1 + stkWords + (queryToTaggedTF ℓ numColors φ).encode.length + rBuf +
      3 ^ (ℓ + 1) + 2 ^ numColors + numColors + (2 + φ.encode.length) + 64 < 2 ^ ws := by
    have h1' : (queryToTaggedTF ℓ numColors φ).encode.length + rBuf = bufCap := hbuf_eq
    have h2' : (3 ^ (ℓ + 1) : ℕ) = 3 ^ B := rfl
    have h3' : (2 ^ numColors : ℕ) = pow2C := rfl
    wr_linarith
  have hstk_emit_ws : hp + 1 + 2 * (2 + φ.encode.length) + 16 < 2 ^ ws := by
    have h1' : 2 * (2 + φ.encode.length) = stkWords := rfl
    have := Nat.zero_le (3 ^ B); have := Nat.zero_le pow2C; wr_linarith
  have hcEQ : cEmitQ ⟨numColors, ℓ, φ, φ.encode.length, rBuf⟩ = msoEmitCost ℓ numColors 2 φ + 1200 := rfl
  sep_apply (show Assn.block (hp + 1 + stkWords) bufCap =
      Assn.block (hp + 1 + stkWords) ((queryToTaggedTF ℓ numColors φ).encode.length + rBuf) by rw [hbuf_eq])
  sep_step from ⟨numColors, ℓ, φ, φ.encode.length, rBuf⟩
  sep_apply (block_one_pts_compile hp)
  sep_step -- mem[pFCur] := 0
  have hprep_eq : hp + 1 + stkWords + bufCap = hp + compileWitPrepWords ℓ numColors φ := by
    unfold compileWitPrepWords; dsimp only [stkWords, bufCap, B, pow2C]; wr_omega
  sep_step -- return hp1

private structure CompileWitGenIn where
  numColors : ℕ
  ℓ : ℕ
  φ : MSO2Formula numColors
  r : ℕ
  t : TaggedTF 1
  A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool))

private def compileWitGenSpec (ws : ℕ) : Spec CompileWitGenIn where
  pre := fun d args =>
    ⨆ (pF : ℕ) (pOut : ℕ) (hp : ℕ),
      let wPrep := compileWitPrepWords d.ℓ d.numColors d.φ
      let pow2C := 2 ^ d.numColors
      let σ := treeAlphabetSize d.ℓ pow2C 1
      ⌜args = [pF, d.φ.encode.length, pOut, d.ℓ, d.numColors, hp] ∧
        d.t.encode = (queryToTaggedTF d.ℓ d.numColors d.φ).encode ∧
        d.t.encode.length ≤ 47 + d.φ.encode.length * (230 * (d.ℓ + 1) + 8 * pow2C + 20) ∧
        d.t.Valid d.ℓ pow2C ∧
        d.t.toDTA d.ℓ pow2C = d.A ∧
        hp + (wPrep + d.t.heapNeed d.ℓ pow2C) + d.r +
          (d.t.wsNeed d.ℓ pow2C + σ + 3 ^ (d.ℓ + 1) + pow2C + d.numColors + d.φ.encode.length + 256) < 2 ^ ws ∧
        pOut + 4 < 2 ^ ws ∧ d.φ.encode.length + 16 < 2 ^ ws⌝ *
      Assn.list pF d.φ.encode *
      Assn.block pOut 4 *
      Assn.free hp (wPrep + d.t.heapNeed d.ℓ pow2C + d.r)
  post := fun d args hp2 =>
    ⨆ (pF : ℕ) (pOut : ℕ) (hp : ℕ) (pAccOut : ℕ),
      let wPrep := compileWitPrepWords d.ℓ d.numColors d.φ
      let σ := treeAlphabetSize d.ℓ (2 ^ d.numColors) 1
      ⌜args = [pF, d.φ.encode.length, pOut, d.ℓ, d.numColors, hp] ∧
        hp ≤ pAccOut ∧ hp2 = pAccOut + dtaTableWords σ 1 d.A.numStates ∧
        hp2 = hp + (wPrep + d.t.heapNeed d.ℓ (2 ^ d.numColors))⌝ *
      Assn.list pF d.φ.encode *
      Assn.list pOut [d.A.numStates, d.A.init.1, pAccOut, pAccOut + d.A.numStates] *
      Assn.block hp (pAccOut - hp) *
      Assn.list pAccOut (acceptTableList d.A) *
      Assn.list (pAccOut + d.A.numStates) (encodeWitDelta d.A) *
      Assn.free hp2 d.r

private lemma lt_of_witGen_ws {a b c d e f g h i j M : ℕ}
    (hws : a + (b + c) + d + (e + f + g + h + i + j + 256) < M) :
    256 < M ∧ h + i + 16 < M ∧ f < M ∧
    a + b + g + h + i + j + 128 < M ∧ a + b + c + d + e < M ∧ b + 16 < M ∧
    a + b < M ∧ g + f + 16 < M := by wr_omega

set_option maxHeartbeats 1200000 in
private theorem compileWitnessDTA_gen_meets {ws : ℕ} {prog : Program} {f powP prepP tfCompP : ℕ}
    {Tfill Tcopy : ℕ → ℕ}
    (hp_proc : prog.procs[f]? = some (compileWitnessDTA powP prepP tfCompP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, exp) _ => 40 * exp + 30))
    (hprep : Meets ws prog prepP ((compileWitPrepSpec ws).withCost fun ⟨numColors, ℓ, φ⟩ _ =>
      msoEmitCost ℓ numColors 2 φ + 1350))
    (htf : Meets ws prog tfCompP ((dtaCompileTFSpec ws).withCost fun d _ =>
      d.t.timeNeed Tfill Tcopy d.ℓ d.lv + 80)) :
    Meets ws prog f ((compileWitGenSpec ws).withCost fun d _ =>
      40 * d.numColors + 40 * (d.ℓ + 1) + msoEmitCost d.ℓ d.numColors 2 d.φ +
        d.t.timeNeed Tfill Tcopy d.ℓ (2 ^ d.numColors) + 1900) := by
  change Meets ws prog prepP ((compileWitPrepSpec ws).withCost fun x _ => cWitPrep x) at hprep
  change Meets ws prog tfCompP ((dtaCompileTFSpec ws).withCost fun d _ => cTFComp Tfill Tcopy d) at htf
  sep_enter ⟨numColors, ℓ, φ, r, t, A⟩ with ht_enc hcode_le hval hDTA_eq hws hpO_ws hflen
  sep_words
  let B := ℓ + 1
  let pow2C := 2 ^ numColors
  let pow3 := 3 ^ B
  let σ := treeAlphabetSize ℓ pow2C 1
  let stkWords := 2 * (2 + φ.encode.length)
  let bufCap := 47 + φ.encode.length * (230 * B + 8 * pow2C + 20)
  let wPrep := compileWitPrepWords ℓ numColors φ
  let wTF := t.heapNeed ℓ pow2C
  have hwPrep_eq : wPrep = 1 + stkWords + bufCap := rfl
  have hsig_eq : 1 + pow3 + B * pow2C + B * B = σ := by
    unfold σ treeAlphabetSize pow3 B; ring
  let rBuf := bufCap - t.encode.length
  have hbuf_eq : t.encode.length + rBuf = bufCap := Nat.add_sub_of_le hcode_le
  obtain ⟨h256, hpow2C_ws, hsig_lt_ws, hprep_ws, htf_ws, hwPrep16, hhp_wPrep, hpow3sig⟩ :=
    lt_of_witGen_ws hws
  have h1 : 1 < 2 ^ ws := by wr_omega
  have h2 : 2 < 2 ^ ws := by wr_omega
  have h3 : 3 < 2 ^ ws := by wr_omega
  have hB_le_sig : B ≤ σ := by
    rw [← hsig_eq]
    have h1' : 1 ≤ pow2C := Nat.two_pow_pos numColors
    have h2' : B ≤ B * pow2C := Nat.le_mul_of_pos_right B h1'
    exact le_trans h2' (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hpow3_ws : 3 ^ B + B + 16 < 2 ^ ws :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hB_le_sig _) 16) hpow3sig
  have hB_ws : B < 2 ^ ws := lt_of_le_of_lt hB_le_sig hsig_lt_ws
  have hsig_sum_ws : 1 + 3 ^ B + (ℓ + 1) * 2 ^ numColors + (ℓ + 1) * (ℓ + 1) < 2 ^ ws := by
    rw [show 1 + 3 ^ B + (ℓ + 1) * 2 ^ numColors + (ℓ + 1) * (ℓ + 1) = σ from hsig_eq]
    exact hsig_lt_ws
  have h1p3m_ws : 1 + 3 ^ B + (ℓ + 1) * 2 ^ numColors < 2 ^ ws :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hsig_sum_ws
  have h1p3_ws : 1 + 3 ^ B < 2 ^ ws :=
    lt_of_le_of_lt (Nat.le_add_right _ _) h1p3m_ws
  have hBpow_ws : (ℓ + 1) * 2 ^ numColors < 2 ^ ws :=
    lt_of_le_of_lt (Nat.le_add_left _ _) h1p3m_ws
  have hBB_ws : (ℓ + 1) * (ℓ + 1) < 2 ^ ws :=
    lt_of_le_of_lt (Nat.le_add_left _ _) hsig_sum_ws
  have hsplit_hp : Assn.free hp (wPrep + wTF + r) =
      Assn.free hp wPrep * Assn.free (hp + wPrep) (wTF + r) := by
    rw [show wPrep + wTF + r = wPrep + (wTF + r) by wr_omega, free_split_compile]
  sep_apply hsplit_hp
  sep_step -- B := ell + 1
  sep_step from (2, numColors)
  sep_step from (3, B)
  sep_step -- sig
  have hsig_val : sig = σ := hsig.trans hsig_eq
  subst hsig_val
  have hcPrep : cWitPrep ⟨numColors, ℓ, φ⟩ = msoEmitCost ℓ numColors 2 φ + 1350 := rfl
  sep_step from ⟨numColors, ℓ, φ⟩
  have hpBuf_ws : hp + 1 + stkWords < 2 ^ ws :=
    lt_of_le_of_lt (by change hp + 1 + stkWords ≤ hp + (1 + stkWords + bufCap); wr_omega) hhp_wPrep
  sep_step -- pBuf := hp + 1 + 2 * (2 + lenF)
  subst hhp1
  have ht_enc_ws : (t.encode ++ []).length + 16 < 2 ^ ws := by
    simp only [List.append_nil]
    have h1' : t.encode.length ≤ wPrep :=
      le_trans hcode_le (by rw [hwPrep_eq]; exact Nat.le_add_left _ _)
    wr_omega
  sep_apply (show (hp ↦ 0) = (hp ↦ ([] : List ℕ).length) from rfl)
  sep_apply (show Assn.list (hp + 1 + stkWords) (queryToTaggedTF ℓ numColors φ).encode =
      Assn.list (hp + 1 + stkWords) ([] ++ t.encode ++ []) by rw [← ht_enc]; simp)
  sep_apply (show Assn.block (hp + 1 + stkWords + (queryToTaggedTF ℓ numColors φ).encode.length)
        (bufCap - (queryToTaggedTF ℓ numColors φ).encode.length) =
      Assn.block (hp + 1 + stkWords + t.encode.length) rBuf by rw [← ht_enc])
  have hpow2_1 : (2 : ℕ) = 2 ^ 1 := rfl
  have hcTF : cTFComp Tfill Tcopy ⟨ℓ, pow2C, 1, t, [], [], r⟩ =
      t.timeNeed Tfill Tcopy ℓ (2 ^ numColors) + 80 := rfl
  sep_step from ⟨ℓ, pow2C, 1, t, [], [], r⟩
  -- Collapse scratch (`hp`, `stkWords`, `bufCap`, and `dtaCompileTF`'s internal `hp1..pAccOut`)
  sep_apply (show (hp ↦ ([] : List ℕ).length + t.encode.length) ≤ Assn.block hp 1 by
    rw [block_one_pts_compile]; exact le_iSup (fun v => (hp ↦ v)) _)
  sep_apply (show Assn.list (hp + 1 + stkWords) ([] ++ t.encode ++ []) ≤
      Assn.block (hp + 1 + stkWords) t.encode.length by
    exact Assn.list_le_block (a := hp + 1 + stkWords) (l := [] ++ t.encode ++ []) (by simp))
  have hcollapse : Assn.block hp 1 * Assn.block (hp + 1) stkWords *
      Assn.block (hp + 1 + stkWords) t.encode.length *
      Assn.block (hp + 1 + stkWords + t.encode.length) rBuf *
      Assn.block (hp + wPrep) (pAccOut - (hp + wPrep)) =
      Assn.block hp (pAccOut - hp) := by
    have h1 : Assn.block (hp + 1 + stkWords) t.encode.length *
        Assn.block (hp + 1 + stkWords + t.encode.length) rBuf =
        Assn.block (hp + 1 + stkWords) bufCap := by
      rw [← Assn.block_add, hbuf_eq]
    have h2 : Assn.block hp 1 * Assn.block (hp + 1) stkWords = Assn.block hp (1 + stkWords) := by
      rw [← Assn.block_add]
    have h3 : Assn.block hp (1 + stkWords) * Assn.block (hp + 1 + stkWords) bufCap =
        Assn.block hp wPrep := by
      rw [show hp + 1 + stkWords = hp + (1 + stkWords) by wr_omega, ← Assn.block_add, hwPrep_eq]
    calc Assn.block hp 1 * Assn.block (hp + 1) stkWords *
          Assn.block (hp + 1 + stkWords) t.encode.length *
          Assn.block (hp + 1 + stkWords + t.encode.length) rBuf *
          Assn.block (hp + wPrep) (pAccOut - (hp + wPrep))
        = (Assn.block hp 1 * Assn.block (hp + 1) stkWords) *
          (Assn.block (hp + 1 + stkWords) t.encode.length *
           Assn.block (hp + 1 + stkWords + t.encode.length) rBuf) *
          Assn.block (hp + wPrep) (pAccOut - (hp + wPrep)) := by ac_rfl
      _ = Assn.block hp (1 + stkWords) * Assn.block (hp + 1 + stkWords) bufCap *
          Assn.block (hp + wPrep) (pAccOut - (hp + wPrep)) := by rw [h1, h2]
      _ = Assn.block hp wPrep * Assn.block (hp + wPrep) (pAccOut - (hp + wPrep)) := by rw [h3]
      _ = Assn.block hp (wPrep + (pAccOut - (hp + wPrep))) := by rw [← Assn.block_add]
      _ = Assn.block hp (pAccOut - hp) := by congr 1; wr_omega
  sep_apply hcollapse
  sep_apply (show Assn.list pOut [(t.toDTA ℓ pow2C).numStates, (t.toDTA ℓ pow2C).init.1,
        pAccOut, pAccOut + (t.toDTA ℓ pow2C).numStates] =
      Assn.list pOut [A.numStates, A.init.1, pAccOut, pAccOut + A.numStates] by rw [hDTA_eq])
  sep_apply (show Assn.list pAccOut (acceptTableList (t.toDTA ℓ pow2C)) =
      Assn.list pAccOut (acceptTableList A) by rw [hDTA_eq])
  sep_apply (show Assn.list (pAccOut + (t.toDTA ℓ pow2C).numStates) (deltaTableList (t.toDTA ℓ pow2C)) =
      Assn.list (pAccOut + A.numStates) (encodeWitDelta A) by
    rw [hDTA_eq, deltaTableList_eq_encodeWitDelta])
  have hQeq : (t.toDTA ℓ pow2C).numStates = A.numStates :=
    congrArg Mso.DTA.numStates hDTA_eq
  have hhp2_eq : hp2 = hp + (wPrep + wTF) := by
    rw [hhp2, h_2]; wr_omega
  rw [hQeq] at hhp2
  sep_apply (show Assn.free (pAccOut + dtaTableWords (treeAlphabetSize ℓ pow2C 1) 1 (t.toDTA ℓ pow2C).numStates) r =
      Assn.free hp2 r by rw [hQeq, ← hhp2])
  have hBeq : B = ℓ + 1 := rfl
  have hcPrep' : cWitPrep ⟨numColors, ℓ, φ⟩ = msoEmitCost ℓ numColors 2 φ + 1350 := rfl
  have hcTF' : cTFComp Tfill Tcopy ⟨ℓ, pow2C, 1, t, [], [], r⟩ =
      t.timeNeed Tfill Tcopy ℓ (2 ^ numColors) + 80 := rfl
  sep_step -- return hp2

theorem compileWitnessDTA_meets {ws : ℕ} {prog : Program} {f powP prepP tfCompP : ℕ}
    {Tfill Tcopy : ℕ → ℕ}
    (hp_proc : prog.procs[f]? = some (compileWitnessDTA powP prepP tfCompP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, exp) _ => 40 * exp + 30))
    (hprep : Meets ws prog prepP ((compileWitPrepSpec ws).withCost fun ⟨numColors, ℓ, φ⟩ _ =>
      msoEmitCost ℓ numColors 2 φ + 1350))
    (htf : Meets ws prog tfCompP ((dtaCompileTFSpec ws).withCost fun d _ =>
      d.t.timeNeed Tfill Tcopy d.ℓ d.lv + 80)) :
    Meets ws prog f ((compileWitnessDTASpec ws).withCost fun ⟨numColors, ℓ, φ, _⟩ _ =>
      compileWitTimeNeed Tfill Tcopy ℓ numColors φ) := by
  obtain ⟨body, hbody, htri⟩ := compileWitnessDTA_gen_meets hp_proc hpow hprep htf
  refine ⟨body, hbody, fun ⟨numColors, ℓ, φ, r⟩ args => ?_⟩
  refine ((htri ⟨numColors, ℓ, φ, r, queryToTaggedTF ℓ numColors φ, witnessDTA ℓ numColors φ⟩ args).mono_pre ?_).mono_post ?_
  · intro ρ
    simp only [Spec.withCost, compileWitnessDTASpec, compileWitGenSpec, compileWitHeapNeed,
      compileWitWsNeed, compileWitTimeNeed]
    refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
    refine iSup_le fun pF => le_trans ?_ (le_iSup _ pF)
    refine iSup_le fun pOut => le_trans ?_ (le_iSup _ pOut)
    refine iSup_le fun hp => le_trans ?_ (le_iSup _ hp)
    simp only [mul_assoc]
    rw [Assn.pure_mul_le]
    rintro ⟨hargs, hws, hpO, hfl⟩
    exact Assn.le_pure_mul
      ⟨hargs, trivial, queryToTaggedTF_encode_length_le ℓ numColors φ,
       valid_queryToTaggedTF ℓ numColors φ, toDTA_queryToTaggedTF ℓ numColors φ, hws, hpO, hfl⟩
      le_rfl
  · intro o ρ
    simp only [Spec.withCost, compileWitnessDTASpec, compileWitGenSpec, compileWitHeapNeed]
    exact le_rfl

/-- Complete deterministic, parameter-free Word-RAM module for the runtime MSO₂-to-`witnessDTA`
compiler (`compileWitnessDTA` plus all DTA builders, allocators, and bytecode emitters). -/
def dtaCompileMod : Module String :=
  ⟨[
    ("fill", fun _ => fill),
    ("copy", fun _ => copy),
    ("dtaPow", fun _ => dtaPow),
    ("dtaEvalPred", fun _ => dtaEvalPred),
    ("dtaFillPred", fun idx => dtaFillPred (idx "dtaEvalPred")),
    ("dtaBuildBot", fun idx => dtaBuildBot (idx "fill")),
    ("dtaBuildSub", fun _ => dtaBuildSub),
    ("dtaBuildLabPred", fun _ => dtaBuildLabPred),
    ("dtaBuildIsSingleton", fun _ => dtaBuildIsSingleton),
    ("dtaChildStep", fun _ => dtaChildStep),
    ("dtaBuildChildRel", fun idx => dtaBuildChildRel (idx "dtaChildStep")),
    ("dtaBuildNeg", fun idx => dtaBuildNeg (idx "copy")),
    ("dtaBuildAndAccFlat", fun _ => dtaBuildAndAccFlat),
    ("dtaBuildAndDelta", fun _ => dtaBuildAndDelta),
    ("dtaMaskAccepts", fun _ => dtaMaskAccepts),
    ("dtaBuildProjAcc", fun idx => dtaBuildProjAcc (idx "dtaMaskAccepts")),
    ("dtaProjMarkRow", fun _ => dtaProjMarkRow),
    ("dtaPackAndClearHit", fun _ => dtaPackAndClearHit),
    ("dtaProjStep", fun idx => dtaProjStep (idx "dtaProjMarkRow") (idx "dtaPackAndClearHit")),
    ("dtaBuildProjDelta", fun idx => dtaBuildProjDelta (idx "dtaProjStep")),
    ("dtaAllocBot", fun idx => dtaAllocBot (idx "dtaBuildBot")),
    ("dtaAllocSub", fun idx => dtaAllocSub (idx "dtaPow") (idx "dtaBuildSub")),
    ("dtaAllocLabPred", fun idx => dtaAllocLabPred (idx "dtaPow") (idx "dtaFillPred") (idx "dtaBuildLabPred")),
    ("dtaAllocIsSingleton", fun idx => dtaAllocIsSingleton (idx "dtaPow") (idx "dtaBuildIsSingleton")),
    ("dtaAllocChildRel", fun idx => dtaAllocChildRel (idx "dtaPow") (idx "dtaBuildChildRel")),
    ("dtaAllocNeg", fun idx => dtaAllocNeg (idx "dtaBuildNeg")),
    ("dtaAllocAnd", fun idx => dtaAllocAnd (idx "dtaBuildAndAccFlat") (idx "dtaBuildAndDelta")),
    ("dtaAllocProject", fun idx => dtaAllocProject (idx "dtaPow") (idx "dtaBuildProjAcc") (idx "dtaBuildProjDelta")),
    ("dtaCompileTFAtom", fun idx => dtaCompileTFAtom
      (idx "dtaAllocBot") (idx "dtaAllocSub") (idx "dtaAllocLabPred")
      (idx "dtaAllocIsSingleton") (idx "dtaAllocChildRel")),
    ("dtaCompileTF", fun idx => dtaCompileTF
      (idx "dtaCompileTF") (idx "dtaCompileTFAtom")
      (idx "dtaAllocNeg") (idx "dtaAllocAnd") (idx "dtaAllocProject")),
    ("emit1", fun _ => emit1),
    ("emit2", fun _ => emit2),
    ("emit3", fun _ => emit3),
    ("emit4", fun _ => emit4),
    ("emitOwnerBagA", fun idx => emitOwnerBagA (idx "emit4")),
    ("emitOwnerBagB", fun idx => emitOwnerBagB (idx "emit4")),
    ("emitOwnerBag", fun idx => emitOwnerBag (idx "emitOwnerBagA") (idx "emitOwnerBagB")),
    ("emitBagAliveA", fun idx => emitBagAliveA (idx "emit4")),
    ("emitBagAliveB", fun idx => emitBagAliveB (idx "emit4")),
    ("emitBagAliveC", fun idx => emitBagAliveC (idx "emit3") (idx "emit4")),
    ("emitBagAlive", fun idx => emitBagAlive
      (idx "emitBagAliveA") (idx "emitBagAliveB") (idx "emitBagAliveC")),
    ("emitIncHdr", fun idx => emitIncHdr (idx "emit2") (idx "emit4")),
    ("emitIncBranch", fun idx => emitIncBranch
      (idx "emitIncHdr") (idx "emit1") (idx "emit3") (idx "emit4")
      (idx "emitOwnerBag") (idx "emitBagAlive")),
    ("emitInc", fun idx => emitInc (idx "emit1") (idx "emitIncBranch")),
    ("emitCol", fun idx => emitCol (idx "emit1") (idx "emit4") (idx "dtaPow")),
    ("dtaStkLookup", fun _ => dtaStkLookup),
    ("emitMSO2Atom", fun idx => emitMSO2Atom
      (idx "emit1") (idx "emit3") (idx "emitInc") (idx "emitCol") (idx "dtaStkLookup")),
    ("emitMSO2Rec", fun idx => emitMSO2Rec
      (idx "emitMSO2Rec") (idx "emitMSO2Atom") (idx "emit1") (idx "emit2") (idx "emit4")),
    ("emitQuery", fun idx => emitQuery (idx "emit3") (idx "emit4") (idx "emitMSO2Rec")),
    ("compileWitPrep", fun idx => compileWitPrep (idx "emitQuery")),
    ("compileWitnessDTA", fun idx => compileWitnessDTA
      (idx "dtaPow") (idx "compileWitPrep") (idx "dtaCompileTF"))
  ]⟩

theorem dtaCompileMod_noRand : dtaCompileMod.NoRand := by
  wram_no_rand

end WramCompileWitnessDTA

end MinorDecomp.Dyn
