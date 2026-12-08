module

public import MinorDecomp.Dyn.WramWitnessAut
public import MinorDecomp.Mso.RuntimeCompile
public import WordRAM.Std.Array

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Runtime Compiler from `MSO2Formula.encode` to `witnessDTA` via `Mso.bagQueryCompileDta`

Translates a prefix-encoded one-free-vertex `Dyn.MSO2Formula numColors` (`φ.encode`) directly into
`(φ.toMsoQuery).encode` and delegates RPN/DTA compilation to `MinorDecomp.Mso.bagQueryCompileDta`,
copying the resulting `acceptTableList` and `deltaTableList (= encodeWitDelta)` tables into the
layout expected by `dynInit`:

* `dtaTableWords`, `dtaPow`, `deltaTableList_eq_encodeWitDelta`: shared utilities;
* `emitMsoLookup`, `emitMsoCol`, `emitMsoAtom`, `emitMsoRec`, `emitMsoQuery`: compact runtime
  translator emitting `(φ.toMsoQuery).encode` in `O(|φ| · (|φ| + 2^numColors))` steps;
* `compileWitnessDTA`: calls `dtaPow`, `emitMsoQuery`, `Mso.bagQueryCompileDta`, and `copy` to
  produce `[Q, qInit, pAccOut, pAccOut + Q]` with exact `acceptTableList (witnessDTA ℓ numColors φ)`
  and `encodeWitDelta (witnessDTA ℓ numColors φ)`;
* `dtaCompileMod`: single parameter-free `Module String` reusing `Mso.rpnCompileMod`,
  `Mso.dtaCompileMod`, and `Mso.bagQueryCompileDta`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

/-! ## Section 1: Shared Utilities (`dtaTableWords`, `dtaPow`, `deltaTableList_eq_encodeWitDelta`) -/

section CompileUtils

/-- Exact word count of a DTA's `acceptTableList` + `deltaTableList`. -/
def dtaTableWords (σ n Q : ℕ) : ℕ :=
  Q + σ * 2 ^ n * Q * Q

/-- Computes `base ^ exp` in `O(exp + 1)` steps. -/
wram_def dtaPow (base, exp) {
  acc := 1
  i := 0
  while i < exp {
    acc := acc * base
    i := i + 1
  }
  return acc
}

def dtaPowSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (base, exp) args =>
    ⌜args = [base, exp] ∧ 1 ≤ base ∧ base ^ exp + exp + 16 < 2 ^ ws⌝
  post := fun (base, exp) args o =>
    ⌜args = [base, exp] ∧ o = base ^ exp⌝

theorem dtaPow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaPow) :
    Meets ws prog f ((dtaPowSpec ws).withCost fun (_, exp) _ => 40 * exp + 30) := by
  sep_enter ⟨base, exp⟩ with hbase hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step -- acc := 1
  sep_step -- i := 0
  sep_while (fun st : ℕ =>
    (⟨[base, exp, base ^ st, st],
      st ≤ exp,
      40 * (exp - st) + 12,
      []⟩ : SInv))
    (fun st => exp - st)
    from 0 with k
  · have hpow_le : base ^ (k + 1) ≤ base ^ exp := Nat.pow_le_pow_right hbase hcond
    have hmul_ws : base ^ k * base < 2 ^ ws := by
      rw [← Nat.pow_succ]; change base ^ (k + 1) < 2 ^ ws; wr_omega
    sep_step -- acc := acc * base
    have hnext : base ^ k * base = base ^ (k + 1) := (Nat.pow_succ base k).symm
    sep_step -- i := i + 1
  · have hk_eq : k = exp := by wr_omega
    subst hk_eq
    sep_step -- return acc

lemma deltaTableList_eq_encodeWitDelta {σ : ℕ} (A : Mso.DTA (Fin σ × (Fin 1 → Bool))) :
    deltaTableList A = encodeWitDelta A := by
  have hlen : (deltaTableList A).length = (encodeWitDelta A).length := by
    rw [length_deltaTableList, encodeWitDelta_length]; simp; ring
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hi_lt : i < σ * (2 ^ 1 * A.numStates * A.numStates) := by
    rw [length_deltaTableList] at hi1; exact hi1
  obtain ⟨hcode, hbit, hql, hqr⟩ := deltaTableList_decomp_lt A.init.pos hi_lt
  let Q := A.numStates
  let tot := 2 ^ 1 * Q * Q
  let code := i / tot
  let rem1 := i % tot
  let bit := rem1 / (Q * Q)
  let rem2 := rem1 % (Q * Q)
  let ql := rem2 / Q
  let qr := rem2 % Q
  have hi_eq : i = dtaDeltaIdx Q code bit ql qr := by
    unfold dtaDeltaIdx
    have h1 : i = tot * code + rem1 := (Nat.div_add_mod i tot).symm
    have h2 : rem1 = (Q * Q) * bit + rem2 := (Nat.div_add_mod rem1 (Q * Q)).symm
    have h3 : rem2 = Q * ql + qr := (Nat.div_add_mod rem2 Q).symm
    have htot_eq : tot = 2 * Q * Q := by dsimp only [tot]; ring
    rw [h1, h2, h3, htot_eq]; ring
  have hbit2 : bit < 2 := Nat.pow_one 2 ▸ hbit
  have hbit_cases : bit = 0 ∨ bit = 1 := by
    rcases Nat.eq_zero_or_pos bit with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (Nat.le_antisymm (Nat.lt_succ_iff.mp hbit2) hpos)
  have hbit_ite : (if decide (bit = 1) = true then 1 else 0) = bit := by
    rcases hbit_cases with h0 | h1
    · simp [h0]
    · simp [h1]
  have hdec : decodeBits 1 ⟨bit, hbit⟩ = fun _ : Fin 1 => decide (bit = 1) := by
    funext j
    have hj : j = ⟨0, by wr_omega⟩ := Fin.ext (by wr_omega)
    subst hj
    rcases hbit_cases with h0 | h1
    · simp [decodeBits, h0]
    · simp [decodeBits, h1]
  have hlhs := deltaTableList_getElem_decomp A i hi_lt hcode hbit hql hqr
  have hrhs := encodeWitDelta_getElem A ⟨code, hcode⟩ (decide (bit = 1)) ⟨ql, hql⟩ ⟨qr, hqr⟩
  have hget_eq : (encodeWitDelta A)[i]'hi2 =
      (encodeWitDelta A)[dtaDeltaIdx Q code (if decide (bit = 1) = true then 1 else 0) ql qr]'(by
        rw [hbit_ite, ← hi_eq]; exact hi2) := by
    congr 1; rw [hbit_ite, ← hi_eq]
  rw [hlhs, hdec, hget_eq, hrhs]

private lemma free_le_block_c (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block List.length_replicate

private lemma block_one_pts_c (p : ℕ) : Assn.block p 1 = ⨆ v : ℕ, (p ↦ v) := by
  simp only [Assn.block]; apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · match l, hl with | [v], _ => simp; exact le_iSup (fun v' => (p ↦ v')) v
    · simp [hl, Assn.pure_false_mul]
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

private lemma block_two_pts_c (p : ℕ) :
    Assn.block p 2 = ⨆ a : ℕ, ⨆ b : ℕ, (p ↦ a) * ((p + 1) ↦ b) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Assn.block_add, block_one_pts_c, block_one_pts_c]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  exact iSup_comm

private lemma block_split_1 (p n : ℕ) (hn : 1 ≤ n) :
    Assn.block p n = ⨆ v : ℕ, (p ↦ v) * Assn.block (p + 1) (n - 1) := by
  rw [← Assn.iSup_mul, ← block_one_pts_c, ← Assn.block_add, show 1 + (n - 1) = n by wr_omega]

private lemma block_split_3 (p n : ℕ) (hn : 3 ≤ n) :
    Assn.block p n =
      ⨆ v0 : ℕ, ⨆ v1 : ℕ, ⨆ v2 : ℕ,
        (p ↦ v0) * ((p + 1) ↦ v1) * ((p + 2) ↦ v2) * Assn.block (p + 3) (n - 3) := by
  rw [block_split_1 p n (by wr_omega)]
  congr 1; funext v0
  rw [block_split_1 (p + 1) (n - 1) (by wr_omega), Assn.mul_iSup]
  congr 1; funext v1
  rw [block_split_1 (p + 1 + 1) (n - 1 - 1) (by wr_omega), Assn.mul_iSup, Assn.mul_iSup]
  congr 1; funext v2
  rw [show p + 1 + 1 = p + 2 by wr_omega, show p + 2 + 1 = p + 3 by wr_omega,
    show n - 1 - 1 - 1 = n - 3 by wr_omega]
  ac_rfl

private lemma block_split_7 (p n : ℕ) (hn : 7 ≤ n) :
    Assn.block p n =
      ⨆ v0 : ℕ, ⨆ v1 : ℕ, ⨆ v2 : ℕ, ⨆ v3 : ℕ, ⨆ v4 : ℕ, ⨆ v5 : ℕ, ⨆ v6 : ℕ,
        (p ↦ v0) * ((p + 1) ↦ v1) * ((p + 2) ↦ v2) * ((p + 3) ↦ v3) *
        ((p + 4) ↦ v4) * ((p + 5) ↦ v5) * ((p + 6) ↦ v6) * Assn.block (p + 7) (n - 7) := by
  rw [block_split_3 p n (by wr_omega)]
  congr 1; funext v0; congr 1; funext v1; congr 1; funext v2
  rw [block_split_3 (p + 3) (n - 3) (by wr_omega)]
  simp only [Assn.mul_iSup]
  congr 1; funext v3; congr 1; funext v4; congr 1; funext v5
  rw [block_split_1 (p + 3 + 3) (n - 3 - 3) (by wr_omega)]
  simp only [Assn.mul_iSup]
  congr 1; funext v6
  rw [show p + 3 + 1 = p + 4 by wr_omega, show p + 3 + 2 = p + 5 by wr_omega,
    show p + 3 + 3 = p + 6 by wr_omega, show p + 6 + 1 = p + 7 by wr_omega,
    show n - 3 - 3 - 1 = n - 7 by wr_omega]
  ac_rfl

private lemma list_append_one (p : ℕ) (xs : List ℕ) (v : ℕ) :
    Assn.list p xs * ((p + xs.length) ↦ v) = Assn.list p (xs ++ [v]) := by
  rw [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one]

end CompileUtils

/-! ## Section 2: Variable Stack Model & `emitMsoLookup` -/

section EmitLookup

/-- Encode a variable stack `stk` (head = top of stack) bottom-up as pairs `[kind, name]`. -/
def encodeVarStk (stk : List (ℕ × ℕ)) : List ℕ :=
  stk.reverse.flatMap fun p => [p.1, p.2]

private lemma flatMap_pair_length (L : List (ℕ × ℕ)) :
    (L.flatMap fun p => [p.1, p.2]).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons p ps ih => simp [List.flatMap_cons, ih]; wr_omega

lemma encodeVarStk_length (stk : List (ℕ × ℕ)) : (encodeVarStk stk).length = 2 * stk.length := by
  rw [encodeVarStk, flatMap_pair_length, List.length_reverse]

lemma encodeVarStk_cons (k nm : ℕ) (stk : List (ℕ × ℕ)) :
    encodeVarStk ((k, nm) :: stk) = encodeVarStk stk ++ [k, nm] := by
  simp [encodeVarStk, List.reverse_cons, List.flatMap_append]

private lemma flatMap_pair_getElem (L : List (ℕ × ℕ)) :
    ∀ (j : ℕ) (hj : j < L.length),
      (L.flatMap fun p => [p.1, p.2])[2 * j]'(by rw [flatMap_pair_length]; wr_omega) = (L[j]'hj).1 ∧
      (L.flatMap fun p => [p.1, p.2])[2 * j + 1]'(by rw [flatMap_pair_length]; wr_omega) = (L[j]'hj).2 := by
  induction L with
  | nil => intro _ hj; simp at hj
  | cons p ps ih =>
    intro j hj
    cases j with
    | zero => simp [List.flatMap_cons]
    | succ j' =>
      have hj' : j' < ps.length := by simp at hj; wr_omega
      obtain ⟨h1, h2⟩ := ih j' hj'
      have e0 : 2 * (j' + 1) = (2 * j' + 1) + 1 := by wr_omega
      have e1 : 2 * (j' + 1) + 1 = ((2 * j' + 1) + 1) + 1 := by wr_omega
      constructor
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, e0, List.getElem_cons_succ]
        exact h1
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, e1, List.getElem_cons_succ]
        exact h2

lemma encodeVarStk_getElem {stk : List (ℕ × ℕ)} {i : ℕ} (hi : i < stk.length) :
    (encodeVarStk stk)[2 * i]'(by rw [encodeVarStk_length]; wr_omega) =
      (stk[stk.length - 1 - i]'(by wr_omega)).1 ∧
    (encodeVarStk stk)[2 * i + 1]'(by rw [encodeVarStk_length]; wr_omega) =
      (stk[stk.length - 1 - i]'(by wr_omega)).2 := by
  have hrev : stk.reverse[i]'(by simp [hi]) = stk[stk.length - 1 - i]'(by wr_omega) :=
    List.getElem_reverse (by simp [hi])
  have h := flatMap_pair_getElem stk.reverse i (by simp [hi])
  simpa only [encodeVarStk, hrev] using h

/-- Number of entries in `stk` occupying de Bruijn slots of `targetKind` (including unnamed
vertex-set marker `kind = 4` when `targetKind = 2`). -/
def varStkCount (targetKind : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _) :: rest =>
    (if k = targetKind ∨ (targetKind = 2 ∧ k = 4) then 1 else 0) + varStkCount targetKind rest

lemma varStkCount_le_length (targetKind : ℕ) (stk : List (ℕ × ℕ)) :
    varStkCount targetKind stk ≤ stk.length := by
  induction stk with
  | nil => simp [varStkCount]
  | cons p ps ih =>
    simp only [varStkCount, List.length_cons]
    split_ifs <;> wr_omega

/-- De Bruijn lookup of `(targetKind, name)` in `stk` (head = innermost binder). -/
def varStkLookup (targetKind name : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | (k, nm) :: rest =>
    if k = targetKind then
      if nm = name then some 0 else (varStkLookup targetKind name rest).map (· + 1)
    else if targetKind = 2 ∧ k = 4 then
      (varStkLookup targetKind name rest).map (· + 1)
    else
      varStkLookup targetKind name rest

lemma varStkLookup_lt {targetKind name idx : ℕ} {stk : List (ℕ × ℕ)}
    (h : varStkLookup targetKind name stk = some idx) : idx < stk.length := by
  induction stk generalizing idx with
  | nil => simp [varStkLookup] at h
  | cons p ps ih =>
    rcases p with ⟨k, nm⟩
    simp only [varStkLookup] at h
    split_ifs at h with h1 h2 h3
    · simp at h; subst h; simp
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨r, hr, rfl⟩
      have := ih hr; simp; wr_omega
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨r, hr, rfl⟩
      have := ih hr; simp; wr_omega
    · have := ih h; simp; wr_omega

lemma varStkCount_append (targetKind : ℕ) (xs ys : List (ℕ × ℕ)) :
    varStkCount targetKind (xs ++ ys) = varStkCount targetKind xs + varStkCount targetKind ys := by
  induction xs with
  | nil => simp [varStkCount]
  | cons p ps ih =>
    rcases p with ⟨k, nm⟩
    simp only [List.cons_append, varStkCount, ih]; wr_omega

lemma varStkLookup_append (targetKind name : ℕ) (xs : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    varStkLookup targetKind name (xs ++ [p]) =
      match varStkLookup targetKind name xs with
      | some r => some r
      | none =>
        if p.1 = targetKind ∧ p.2 = name then some (varStkCount targetKind xs) else none := by
  induction xs with
  | nil =>
    rcases p with ⟨k, nm⟩
    simp only [List.nil_append, varStkLookup, varStkCount]
    by_cases h1 : k = targetKind
    · by_cases h2 : nm = name <;> simp [h1, h2]
    · by_cases h3 : targetKind = 2 ∧ k = 4 <;> simp [h1, h3]
  | cons q qs ih =>
    rcases q with ⟨k, nm⟩
    simp only [List.cons_append, varStkLookup, varStkCount, ih]
    by_cases h1 : k = targetKind
    · by_cases h2 : nm = name
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte, true_or]
        cases hq : varStkLookup targetKind name qs with
        | some r => simp
        | none =>
          by_cases hp : p.1 = targetKind ∧ p.2 = name
          · simp [hp, Nat.add_comm]
          · simp [hp]
    · by_cases h3 : targetKind = 2 ∧ k = 4
      · rcases h3 with ⟨rfl, rfl⟩
        simp only [h1, ↓reduceIte, or_true, and_self]
        cases hq : varStkLookup 2 name qs with
        | some r => simp
        | none =>
          by_cases hp : p.1 = 2 ∧ p.2 = name
          · simp [hp, Nat.add_comm]
          · simp [hp]
      · simp only [h1, h3, ↓reduceIte, or_self, zero_add]

/-- Exact correspondence between a typed `VarCtx` and the runtime variable stack `stk`. -/
def CtxMatchesStk {nv ne nV nE : ℕ} (ctx : VarCtx nv ne nV nE) (stk : List (ℕ × ℕ)) : Prop :=
  (∀ x, (VarCtx.findNat ctx.vName x).map Fin.val = varStkLookup 0 x stk) ∧
  (∀ e, (VarCtx.findNat ctx.eName e).map Fin.val = varStkLookup 1 e stk) ∧
  (∀ X, (VarCtx.findOptNat ctx.vsName X).map Fin.val = varStkLookup 2 X stk) ∧
  (∀ Y, (VarCtx.findOptNat ctx.esName Y).map Fin.val = varStkLookup 3 Y stk)

lemma ctxMatchesStk_init :
    CtxMatchesStk
      ({ vName := fun _ => 0, eName := Fin.elim0,
         vsName := fun _ => none, esName := Fin.elim0 } : VarCtx 1 0 1 0)
      [(0, 0), (4, 0)] := by
  refine ⟨fun x => ?_, fun e => ?_, fun X => ?_, fun Y => ?_⟩
  · by_cases h : 0 = x <;> simp [VarCtx.findNat, varStkLookup, List.finRange_succ, h]
  · simp [VarCtx.findNat, varStkLookup]
  · simp [VarCtx.findOptNat, varStkLookup, List.finRange_succ]
  · simp [VarCtx.findOptNat, varStkLookup]

lemma ctxMatchesStk_pushV {nv ne nV nE : ℕ} {ctx : VarCtx nv ne nV nE} {stk : List (ℕ × ℕ)}
    (h : CtxMatchesStk ctx stk) (x : ℕ) :
    CtxMatchesStk (ctx.pushV x) ((0, x) :: stk) := by
  refine ⟨fun y => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  simp only [VarCtx.pushV, VarCtx.findNat_cons, varStkLookup, ↓reduceIte]
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ↓reduceIte, Option.map_map]
    rw [← h.1 y, Option.map_map]; rfl

lemma ctxMatchesStk_pushE {nv ne nV nE : ℕ} {ctx : VarCtx nv ne nV nE} {stk : List (ℕ × ℕ)}
    (h : CtxMatchesStk ctx stk) (e : ℕ) :
    CtxMatchesStk (ctx.pushE e) ((1, e) :: stk) := by
  refine ⟨h.1, fun y => ?_, h.2.2.1, h.2.2.2⟩
  simp only [VarCtx.pushE, VarCtx.findNat_cons, varStkLookup, ↓reduceIte]
  by_cases hey : e = y
  · simp [hey]
  · simp only [hey, ↓reduceIte, Option.map_map]
    rw [← h.2.1 y, Option.map_map]; rfl

lemma ctxMatchesStk_pushVS {nv ne nV nE : ℕ} {ctx : VarCtx nv ne nV nE} {stk : List (ℕ × ℕ)}
    (h : CtxMatchesStk ctx stk) (X : ℕ) :
    CtxMatchesStk (ctx.pushVS X) ((2, X) :: stk) := by
  refine ⟨h.1, h.2.1, fun Y => ?_, h.2.2.2⟩
  simp only [VarCtx.pushVS, VarCtx.findOptNat_cons, varStkLookup, ↓reduceIte]
  by_cases hXY : X = Y
  · simp [hXY]
  · have hne : (some X : Option ℕ) ≠ some Y := fun hc => hXY (Option.some.inj hc)
    simp only [hXY, hne, ↓reduceIte, Option.map_map]
    rw [← h.2.2.1 Y, Option.map_map]; rfl

lemma ctxMatchesStk_pushES {nv ne nV nE : ℕ} {ctx : VarCtx nv ne nV nE} {stk : List (ℕ × ℕ)}
    (h : CtxMatchesStk ctx stk) (Y : ℕ) :
    CtxMatchesStk (ctx.pushES Y) ((3, Y) :: stk) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun Z => ?_⟩
  simp only [VarCtx.pushES, VarCtx.findOptNat_cons, varStkLookup, ↓reduceIte]
  by_cases hYZ : Y = Z
  · simp [hYZ]
  · have hne : (some Y : Option ℕ) ≠ some Z := fun hc => hYZ (Option.some.inj hc)
    simp only [hYZ, hne, ↓reduceIte, Option.map_map]
    rw [← h.2.2.2 Z, Option.map_map]; rfl

/-- Scans `stk` at `pStk` (length `depth`) from top (`depth - 1`) down to `0`, returning the de
Bruijn index of `(targetKind, name)` or `depth` if absent. -/
wram_def emitMsoLookup (pStk, depth, targetKind, name) {
  i := depth
  idx := 0
  found := 0
  res := depth
  while i > 0 {
    i := i - 1
    if found == 0 {
      k := mem[pStk + 2 * i]
      nm := mem[pStk + 2 * i + 1]
      if k == targetKind {
        if nm == name {
          res := idx
          found := 1
        } else {
          idx := idx + 1
        }
      } else {
        if targetKind == 2 {
          if k == 4 {
            idx := idx + 1
          }
        }
      }
    }
  }
  return res
}

def emitMsoLookupSpec (ws : ℕ) : Spec (List (ℕ × ℕ) × ℕ × ℕ) where
  pre := fun (stk, targetKind, name) args =>
    ⨆ (pStk : ℕ),
      ⌜args = [pStk, stk.length, targetKind, name] ∧
        pStk + 2 * stk.length + 16 < 2 ^ ws ∧ name < 2 ^ ws ∧ targetKind < 8⌝ *
      Assn.list pStk (encodeVarStk stk)
  post := fun (stk, targetKind, name) args o =>
    ⨆ (pStk : ℕ),
      ⌜args = [pStk, stk.length, targetKind, name] ∧
        o = (varStkLookup targetKind name stk).getD stk.length⌝ *
      Assn.list pStk (encodeVarStk stk)

private lemma take_succ_eq_append {α : Type*} {xs : List α} {k : ℕ} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]'hk] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]

private def LookupInv (stk : List (ℕ × ℕ)) (tk nm i idx found res : ℕ) : Prop :=
  i ≤ stk.length ∧ idx ≤ stk.length ∧ found ≤ 1 ∧ res ≤ stk.length ∧
    (found = 0 → varStkLookup tk nm (stk.take (stk.length - i)) = none ∧
      idx = varStkCount tk (stk.take (stk.length - i)) ∧ res = stk.length) ∧
    (found = 1 → varStkLookup tk nm (stk.take (stk.length - i)) = some res ∧ res < stk.length)

theorem emitMsoLookup_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some emitMsoLookup) :
    Meets ws prog f ((emitMsoLookupSpec ws).withCost fun (stk, _, _) _ =>
      80 * stk.length + 40) := by
  sep_enter ⟨stk, tk, nm⟩ with hws hnm htk
  sep_words
  have h16 : 16 < 2 ^ ws := by wr_omega
  have hlen_enc : (encodeVarStk stk).length = 2 * stk.length := encodeVarStk_length stk
  sep_step; sep_step; sep_step; sep_step
  have hinv_init : LookupInv stk tk nm stk.length 0 0 stk.length :=
    ⟨le_rfl, Nat.zero_le _, by wr_omega, le_rfl,
     fun _ => by simp [varStkLookup, varStkCount], fun h => by wr_omega⟩
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    let i := st.1
    let idx := st.2.1
    let found := st.2.2.1
    let res := st.2.2.2.1
    let k := st.2.2.2.2.1
    let nmv := st.2.2.2.2.2
    (⟨[pStk, stk.length, tk, nm, i, idx, found, res, k, nmv],
      LookupInv stk tk nm i idx found res,
      80 * i + 12,
      [Assn.list pStk (encodeVarStk stk)]⟩ : SInv))
    (fun st => st.1)
    from (stk.length, 0, 0, stk.length, 0, 0) with ⟨i, idx, found, res, k, nmv⟩
  · obtain ⟨hi_le, hidx_le, hfound_le, hres_le, hinv0, hinv1⟩ := hinv
    have hi_pos : 0 < i := hcond
    have hi1_lt : i - 1 < stk.length := by wr_omega
    have hidx_rev : stk.length - i < stk.length := by wr_omega
    have htake_eq : stk.take (stk.length - (i - 1)) = stk.take (stk.length - i) ++ [stk[stk.length - i]'hidx_rev] := by
      rw [show stk.length - (i - 1) = (stk.length - i) + 1 by wr_omega]
      exact take_succ_eq_append hidx_rev
    have hget := encodeVarStk_getElem (stk := stk) hi1_lt
    have hrev_idx : stk.length - 1 - (i - 1) = stk.length - i := by wr_omega
    have hget0 : (encodeVarStk stk)[2 * (i - 1)]'(by rw [hlen_enc]; wr_omega) =
        (stk[stk.length - i]'hidx_rev).1 := by simpa only [hrev_idx] using hget.1
    have hget1 : (encodeVarStk stk)[2 * (i - 1) + 1]'(by rw [hlen_enc]; wr_omega) =
        (stk[stk.length - i]'hidx_rev).2 := by simpa only [hrev_idx] using hget.2
    have hcnt_le : varStkCount tk (stk.take (stk.length - i)) ≤ stk.length - i := by
      have := varStkCount_le_length tk (stk.take (stk.length - i))
      simp at this; wr_omega
    sep_step -- i := i - 1
    sep_step -- if found == 0
    · obtain ⟨hlk0, hidx0, hres0⟩ := hinv0 hcond_1
      have hidx_lt : idx < stk.length := by wr_omega
      sep_step -- k := mem[pStk + 2 * i]
      sep_step -- nm := mem[pStk + 2 * i + 1]
      rw [hget0] at hk_1; rw [hget1] at hnm_1
      have hlk_next := varStkLookup_append tk nm (stk.take (stk.length - i)) (stk[stk.length - i]'hidx_rev)
      rw [← htake_eq, hlk0] at hlk_next
      have hcnt_next := varStkCount_append tk (stk.take (stk.length - i)) [stk[stk.length - i]'hidx_rev]
      rw [← htake_eq] at hcnt_next
      sep_step -- if k == tk
      · sep_step -- if nm == nm
        · sep_step; sep_step
          · refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, fun h => by wr_omega, fun _ => ?_⟩
            refine ⟨?_, by wr_omega⟩
            rw [hlk_next]; simp [hk_1.symm, hcond_2, hnm_1.symm, hcond_3, hidx0]
        · sep_step
          · refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, fun _ => ?_, fun h => by wr_omega⟩
            refine ⟨?_, ?_, by wr_omega⟩
            · rw [hlk_next]; simp [hk_1.symm, hcond_2, hnm_1.symm, hcond_3]
            · rw [hcnt_next, hidx0]; simp [varStkCount, hk_1.symm, hcond_2]
      · sep_step -- if tk == 2
        · sep_step -- if k == 4
          · sep_step
            · refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, fun _ => ?_, fun h => by wr_omega⟩
              refine ⟨?_, ?_, by wr_omega⟩
              · rw [hlk_next]; simp [hk_1.symm, hcond_2]
              · rw [hcnt_next, hidx0]; simp [varStkCount, hk_1.symm, hcond_3, hcond_4]
          · sep_step
            · refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, fun _ => ?_, fun h => by wr_omega⟩
              refine ⟨?_, ?_, by wr_omega⟩
              · rw [hlk_next]; simp [hk_1.symm, hcond_2]
              · rw [hcnt_next, hidx0]; simp [varStkCount, hk_1.symm, hcond_2, hcond_4]
        · sep_step
          · refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, fun _ => ?_, fun h => by wr_omega⟩
            refine ⟨?_, ?_, by wr_omega⟩
            · rw [hlk_next]; simp [hk_1.symm, hcond_2]
            · rw [hcnt_next, hidx0]; simp [varStkCount, hk_1.symm, hcond_2, hcond_3]
    · have hf1 : found = 1 := by wr_omega
      obtain ⟨hlk1, hres1⟩ := hinv1 hf1
      have hlk_next := varStkLookup_append tk nm (stk.take (stk.length - i)) (stk[stk.length - i]'hidx_rev)
      rw [← htake_eq, hlk1] at hlk_next
      sep_step
      · refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, fun h => by wr_omega, fun _ => ⟨hlk_next, hres1⟩⟩
  · obtain ⟨hi_le, hidx_le, hfound_le, hres_le, hinv0, hinv1⟩ := hinv
    have hi0 : i = 0 := by wr_omega
    have htake_all : stk.take (stk.length - i) = stk := by
      rw [hi0, Nat.sub_zero]; exact List.take_length
    have hres_eq : res = (varStkLookup tk nm stk).getD stk.length := by
      rcases Nat.eq_zero_or_pos found with hf0 | hfpos
      · obtain ⟨hlk0, _, hres0⟩ := hinv0 hf0
        rw [htake_all] at hlk0; rw [hlk0, hres0]; rfl
      · have hf1 : found = 1 := by wr_omega
        obtain ⟨hlk1, _⟩ := hinv1 hf1
        rw [htake_all] at hlk1; rw [hlk1]; rfl
    sep_step

end EmitLookup

/-! ## Section 3: Color Disjunction Emitter (`emitMsoCol`) -/

section EmitCol

/-- Exact `encodeBody` list emitted for `formulaBigOr` over all `lbl < 2 ^ numColors` with
`lbl.testBit c = true`. -/
def colBitsPrefix (k c ix : ℕ) : List ℕ :=
  ((List.range k).filter fun lbl => lbl.testBit c).flatMap
    (fun lbl => [8, 9, 8, 3, lbl, ix, 8])

def colBitsList (numColors c ix : ℕ) : List ℕ :=
  colBitsPrefix (2 ^ numColors) c ix ++ [7]

lemma colBitsPrefix_zero (c ix : ℕ) : colBitsPrefix 0 c ix = [] := rfl

lemma colBitsPrefix_succ (k c ix : ℕ) :
    colBitsPrefix (k + 1) c ix =
      colBitsPrefix k c ix ++ (if k.testBit c then [8, 9, 8, 3, k, ix, 8] else []) := by
  unfold colBitsPrefix
  rw [List.range_succ, List.filter_append, List.flatMap_append]
  simp only [List.filter_cons, List.filter_nil]
  cases k.testBit c <;> simp

lemma colBitsPrefix_length_le (k c ix : ℕ) : (colBitsPrefix k c ix).length ≤ 7 * k := by
  induction k with
  | zero => simp [colBitsPrefix]
  | succ k ih =>
    rw [colBitsPrefix_succ, List.length_append]
    split_ifs <;> simp <;> wr_omega

lemma colBitsList_length_le (numColors c ix : ℕ) :
    (colBitsList numColors c ix).length ≤ 7 * 2 ^ numColors + 1 := by
  unfold colBitsList
  have := colBitsPrefix_length_le (2 ^ numColors) c ix
  simp; wr_omega

private lemma encodeBody_formulaBigOr_vLab {numColors nv ne nV nE : ℕ}
    (c : ℕ) (ix : Fin nv) (ls : List (Fin (2 ^ numColors))) :
    (formulaBigOr (ls.filterMap fun lbl =>
      if lbl.1.testBit c then some (Mso.Formula.vLab (le := 1) (ne := ne) (nV := nV) (nE := nE) lbl ix)
      else none)).encodeBody =
    ((ls.map Fin.val).filter fun lbl => lbl.testBit c).flatMap
      (fun lbl => [8, 9, 8, 3, lbl, ix.1, 8]) ++ [7] := by
  induction ls with
  | nil => simp [formulaBigOr, Mso.Formula.encodeBody]
  | cons lbl rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
    cases hb : lbl.1.testBit c with
    | false => simpa [hb] using ih
    | true =>
      simp only [↓reduceIte, formulaBigOr, Mso.Formula.or, Mso.Formula.encodeBody,
        List.flatMap_cons, List.cons_append, List.nil_append, ih]

private lemma map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

lemma encodeBody_col {numColors nv ne nV nE : ℕ} (c : Fin numColors) (ix : Fin nv) :
    (formulaBigOr ((List.finRange (2 ^ numColors)).filterMap fun lbl =>
      if lbl.1.testBit c.1 then
        some (Mso.Formula.vLab (le := 1) (ne := ne) (nV := nV) (nE := nE) lbl ix)
      else none)).encodeBody = colBitsList numColors c.1 ix.1 := by
  rw [encodeBody_formulaBigOr_vLab, map_val_finRange]; rfl

/-- Emits `colBitsList numColors c ix` at `pBuf + pos` and returns `pos + len`. -/
wram_def emitMsoCol (powP : ℕ) (pBuf, pos, pow2C, c, ix) {
  pow2c := powP(2, c)
  lbl := 0
  while lbl < pow2C {
    bit := (lbl / pow2c) % 2
    if bit == 1 {
      mem[pBuf + pos] := 8
      mem[pBuf + pos + 1] := 9
      mem[pBuf + pos + 2] := 8
      mem[pBuf + pos + 3] := 3
      mem[pBuf + pos + 4] := lbl
      mem[pBuf + pos + 5] := ix
      mem[pBuf + pos + 6] := 8
      pos := pos + 7
    }
    lbl := lbl + 1
  }
  mem[pBuf + pos] := 7
  return pos + 1
}

def emitMsoColSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (numColors, c, ix, preBuf, rBuf) args =>
    ⨆ (pBuf : ℕ),
      let code := colBitsList numColors c ix
      ⌜args = [pBuf, preBuf.length, 2 ^ numColors, c, ix] ∧
        c < numColors ∧
        pBuf + preBuf.length + code.length + rBuf + 16 < 2 ^ ws ∧
        2 ^ numColors + numColors + ix + 32 < 2 ^ ws⌝ *
      Assn.list pBuf preBuf *
      Assn.block (pBuf + preBuf.length) (code.length + rBuf)
  post := fun (numColors, c, ix, preBuf, rBuf) args pos1 =>
    ⨆ (pBuf : ℕ),
      let code := colBitsList numColors c ix
      ⌜args = [pBuf, preBuf.length, 2 ^ numColors, c, ix] ∧
        pos1 = preBuf.length + code.length⌝ *
      Assn.list pBuf (preBuf ++ code) *
      Assn.block (pBuf + (preBuf ++ code).length) rBuf

private lemma div_pow2_mod2_eq_one_iff (lbl c : ℕ) :
    (lbl / 2 ^ c) % 2 = 1 ↔ lbl.testBit c = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

theorem emitMsoCol_meets {ws : ℕ} {prog : Program} {f powP : ℕ}
    (hp : prog.procs[f]? = some (emitMsoCol powP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, e) _ => 40 * e + 30)) :
    Meets ws prog f ((emitMsoColSpec ws).withCost fun (numColors, c, _, _, _) _ =>
      40 * c + 100 * 2 ^ numColors + 80) := by
  sep_enter ⟨numColors, c, ix, preBuf, rBuf⟩ with hc hbuf_ws hmisc_ws
  sep_words
  have hcode_len : (colBitsList numColors c ix).length = (colBitsPrefix (2 ^ numColors) c ix).length + 1 := by
    simp [colBitsList]
  have hpowc_le : 2 ^ c ≤ 2 ^ numColors := Nat.pow_le_pow_right (by norm_num) (le_of_lt hc)
  have hpowc_pos : 0 < 2 ^ c := Nat.two_pow_pos c
  have hpow_ws : 2 ^ c + c + 16 < 2 ^ ws := by wr_omega
  sep_step from (2, c)
  sep_step -- lbl := 0
  have hzero_le : (colBitsPrefix 0 c ix).length ≤ (colBitsPrefix (2 ^ numColors) c ix).length :=
    Nat.zero_le _
  sep_apply (show Assn.list pBuf preBuf = Assn.list pBuf (preBuf ++ colBitsPrefix 0 c ix) by
    simp [colBitsPrefix_zero])
  sep_apply (show Assn.block (pBuf + preBuf.length) ((colBitsList numColors c ix).length + rBuf) =
      Assn.block (pBuf + (preBuf ++ colBitsPrefix 0 c ix).length)
        ((colBitsList numColors c ix).length - (colBitsPrefix 0 c ix).length + rBuf) by
    simp [colBitsPrefix_zero])
  sep_while (fun st : ℕ × ℕ =>
    let lbl := st.1
    let bit := st.2
    let pref := colBitsPrefix lbl c ix
    (⟨[pBuf, preBuf.length + pref.length, 2 ^ numColors, c, ix, 2 ^ c, lbl, bit],
      lbl ≤ 2 ^ numColors ∧ pref.length ≤ (colBitsPrefix (2 ^ numColors) c ix).length,
      100 * (2 ^ numColors - lbl) + 25,
      [Assn.list pBuf (preBuf ++ pref),
       Assn.block (pBuf + (preBuf ++ pref).length) ((colBitsList numColors c ix).length - pref.length + rBuf)]⟩ : SInv))
    (fun st => 2 ^ numColors - st.1)
    from (0, 0) with ⟨lbl, bit⟩
  · have hlbl_lt : lbl < 2 ^ numColors := hcond
    have hlbl_w : lbl < 2 ^ ws := by wr_omega
    have hnext_pref : colBitsPrefix (lbl + 1) c ix =
        colBitsPrefix lbl c ix ++ (if lbl.testBit c then [8, 9, 8, 3, lbl, ix, 8] else []) :=
      colBitsPrefix_succ lbl c ix
    have hpref_next_le : (colBitsPrefix (lbl + 1) c ix).length ≤ (colBitsPrefix (2 ^ numColors) c ix).length := by
      have hmono : ∀ a b, a ≤ b → (colBitsPrefix a c ix).length ≤ (colBitsPrefix b c ix).length := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ih =>
          rw [colBitsPrefix_succ, List.length_append]
          exact le_trans ih (Nat.le_add_right _ _)
      exact hmono (lbl + 1) (2 ^ numColors) hlbl_lt
    sep_step -- bit := (lbl / pow2c) % 2
    sep_step -- if bit == 1
    · have htb : lbl.testBit c = true :=
        (div_pow2_mod2_eq_one_iff lbl c).mp (by rwa [← hbit_1])
      have hnext_eq : colBitsPrefix (lbl + 1) c ix = colBitsPrefix lbl c ix ++ [8, 9, 8, 3, lbl, ix, 8] := by
        rw [hnext_pref, htb]; simp
      have hlen7 : (colBitsPrefix (lbl + 1) c ix).length = (colBitsPrefix lbl c ix).length + 7 := by
        rw [hnext_eq]; simp
      have hrem7 : 7 ≤ (colBitsList numColors c ix).length - (colBitsPrefix lbl c ix).length + rBuf := by
        wr_omega
      sep_apply (block_split_7 (pBuf + (preBuf ++ colBitsPrefix lbl c ix).length)
        ((colBitsList numColors c ix).length - (colBitsPrefix lbl c ix).length + rBuf) hrem7)
      have hlen_eq : (preBuf ++ colBitsPrefix lbl c ix).length =
          preBuf.length + (colBitsPrefix lbl c ix).length := List.length_append
      rw [hlen_eq]
      iterate 15 sep_step -- 7 stores + pos := pos + 7
      sep_apply (show Assn.list pBuf (preBuf ++ colBitsPrefix lbl c ix) *
          ((pBuf + (preBuf.length + (colBitsPrefix lbl c ix).length)) ↦ 8) *
          ((pBuf + (preBuf.length + (colBitsPrefix lbl c ix).length) + 1) ↦ 9) *
          ((pBuf + (preBuf.length + (colBitsPrefix lbl c ix).length) + 2) ↦ 8) *
          ((pBuf + (preBuf.length + (colBitsPrefix lbl c ix).length) + 3) ↦ 3) *
          ((pBuf + (preBuf.length + (colBitsPrefix lbl c ix).length) + 4) ↦ lbl) *
          ((pBuf + (preBuf.length + (colBitsPrefix lbl c ix).length) + 5) ↦ ix) *
          ((pBuf + (preBuf.length + (colBitsPrefix lbl c ix).length) + 6) ↦ 8) =
        Assn.list pBuf (preBuf ++ colBitsPrefix (lbl + 1) c ix) by
        rw [hnext_eq, ← List.append_assoc,
          Assn.list_append (a := pBuf) (l₁ := preBuf ++ colBitsPrefix lbl c ix), hlen_eq]
        simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, mul_assoc])
      sep_apply (show Assn.block (pBuf + (preBuf.length + (colBitsPrefix lbl c ix).length) + 7)
          ((colBitsList numColors c ix).length - (colBitsPrefix lbl c ix).length + rBuf - 7) =
        Assn.block (pBuf + (preBuf ++ colBitsPrefix (lbl + 1) c ix).length)
          ((colBitsList numColors c ix).length - (colBitsPrefix (lbl + 1) c ix).length + rBuf) by
        simp only [List.length_append]
        congr 1 <;> wr_omega)
      have hpos_next : preBuf.length + (colBitsPrefix lbl c ix).length + 7 =
          preBuf.length + (colBitsPrefix (lbl + 1) c ix).length := by wr_omega
      rw [hpos_next] at hpos
      subst pos
      sep_run -- lbl := lbl + 1 + loopPost
    · have htb : lbl.testBit c = false := by
        cases h : lbl.testBit c with
        | false => rfl
        | true =>
          have := (div_pow2_mod2_eq_one_iff lbl c).mpr h
          rw [← hbit_1] at this; exact absurd this hcond_1
      have hnext_eq : colBitsPrefix (lbl + 1) c ix = colBitsPrefix lbl c ix := by
        rw [hnext_pref, htb]; simp
      have hpos_next : preBuf.length + (colBitsPrefix lbl c ix).length =
          preBuf.length + (colBitsPrefix (lbl + 1) c ix).length := by rw [hnext_eq]
      sep_apply (show Assn.list pBuf (preBuf ++ colBitsPrefix lbl c ix) =
          Assn.list pBuf (preBuf ++ colBitsPrefix (lbl + 1) c ix) by rw [hnext_eq])
      sep_apply (show Assn.block (pBuf + (preBuf ++ colBitsPrefix lbl c ix).length)
            ((colBitsList numColors c ix).length - (colBitsPrefix lbl c ix).length + rBuf) =
          Assn.block (pBuf + (preBuf ++ colBitsPrefix (lbl + 1) c ix).length)
            ((colBitsList numColors c ix).length - (colBitsPrefix (lbl + 1) c ix).length + rBuf) by rw [hnext_eq])
      rw [hpos_next]
      sep_run -- lbl := lbl + 1 + loopPost
  · have hlbl_eq : lbl = 2 ^ numColors := by wr_omega
    subst hlbl_eq
    have hrem1 : 1 ≤ (colBitsList numColors c ix).length - (colBitsPrefix (2 ^ numColors) c ix).length + rBuf := by wr_omega
    sep_apply (block_split_1 (pBuf + (preBuf ++ colBitsPrefix (2 ^ numColors) c ix).length)
      ((colBitsList numColors c ix).length - (colBitsPrefix (2 ^ numColors) c ix).length + rBuf) hrem1)
    have hlen_eq : (preBuf ++ colBitsPrefix (2 ^ numColors) c ix).length =
        preBuf.length + (colBitsPrefix (2 ^ numColors) c ix).length := List.length_append
    rw [hlen_eq]
    sep_step -- mem[pBuf + pos] := 7
    sep_apply (show Assn.list pBuf (preBuf ++ colBitsPrefix (2 ^ numColors) c ix) *
        ((pBuf + (preBuf.length + (colBitsPrefix (2 ^ numColors) c ix).length)) ↦ 7) =
        Assn.list pBuf (preBuf ++ colBitsList numColors c ix) by
      rw [← hlen_eq, list_append_one, List.append_assoc]; rfl)
    sep_apply (show Assn.block (pBuf + (preBuf.length + (colBitsPrefix (2 ^ numColors) c ix).length) + 1)
        ((colBitsList numColors c ix).length - (colBitsPrefix (2 ^ numColors) c ix).length + rBuf - 1) =
        Assn.block (pBuf + (preBuf ++ colBitsList numColors c ix).length) rBuf by
      rw [List.length_append]
      congr 1 <;> wr_omega)
    sep_step -- return pos + 1

end EmitCol

/-! ## Section 4: Formula Body Translator (`emitMsoAtom`, `emitMsoRec`, `emitMsoQuery`) -/

section EmitFormula

/-- Structural AST size of `MSO2Formula` (strictly decreases on subformulas). -/
def MSO2Formula.msoAstSize {numColors : ℕ} : MSO2Formula numColors → ℕ
  | .bot | .vEq _ _ | .eEq _ _ | .inc _ _ | .vMem _ _ | .eMem _ _ | .col _ _ => 1
  | .neg φ | .existsV _ φ | .existsE _ φ | .existsVS _ φ | .existsES _ φ => φ.msoAstSize + 1
  | .and φ ψ => φ.msoAstSize + ψ.msoAstSize + 1

/-- Maximum quantifier nesting push depth of `MSO2Formula`. -/
def MSO2Formula.msoMaxDepth {numColors : ℕ} : MSO2Formula numColors → ℕ
  | .bot | .vEq _ _ | .eEq _ _ | .inc _ _ | .vMem _ _ | .eMem _ _ | .col _ _ => 0
  | .neg φ => φ.msoMaxDepth
  | .and φ ψ => max φ.msoMaxDepth ψ.msoMaxDepth
  | .existsV _ φ | .existsE _ φ | .existsVS _ φ | .existsES _ φ => φ.msoMaxDepth + 1

lemma msoMaxDepth_le_encode_length {numColors : ℕ} (φ : MSO2Formula numColors) :
    φ.msoMaxDepth ≤ φ.encode.length := by
  induction φ with
  | bot | vEq _ _ | eEq _ _ | inc _ _ | vMem _ _ | eMem _ _ | col _ _ =>
    simp [MSO2Formula.msoMaxDepth]
  | neg _ ih => simp [MSO2Formula.msoMaxDepth, MSO2Formula.encode]; wr_omega
  | and _ _ ih1 ih2 => simp [MSO2Formula.msoMaxDepth, MSO2Formula.encode]; wr_omega
  | existsV _ _ ih | existsE _ _ ih | existsVS _ _ ih | existsES _ _ ih =>
    simp [MSO2Formula.msoMaxDepth, MSO2Formula.encode]; wr_omega

lemma mso_encode_ne_nil {numColors : ℕ} (φ : MSO2Formula numColors) : φ.encode ≠ [] := by
  cases φ <;> simp [MSO2Formula.encode]

/-- Upper bound on `(toMsoFormula ctx φ).encodeBody.length`. -/
lemma toMsoFormula_encodeBody_length_le {numColors nv ne nV nE : ℕ}
    (ctx : VarCtx nv ne nV nE) (φ : MSO2Formula numColors) :
    (MSO2Formula.toMsoFormula ctx φ).encodeBody.length ≤
      φ.encode.length * (7 * 2 ^ numColors + 2) := by
  induction φ generalizing nv ne nV nE with
  | bot => simp [MSO2Formula.toMsoFormula, Mso.Formula.encodeBody, MSO2Formula.encode]
  | vEq _ _ | eEq _ _ | inc _ _ | vMem _ _ | eMem _ _ =>
    simp only [MSO2Formula.toMsoFormula, MSO2Formula.encode, List.length_cons, List.length_nil]
    split <;> (simp [Mso.Formula.encodeBody]; try wr_omega)
  | col c x =>
    simp only [MSO2Formula.toMsoFormula, MSO2Formula.encode, List.length_cons, List.length_nil]
    split
    · rename_i ix _
      rw [encodeBody_col]
      have := colBitsList_length_le numColors c.1 ix.1
      wr_omega
    · simp [Mso.Formula.encodeBody]; wr_omega
  | neg ψ ih =>
    have h := ih ctx
    simp only [MSO2Formula.toMsoFormula, Mso.Formula.encodeBody, MSO2Formula.encode, List.length_cons]
    have : (ψ.encode.length + 1) * (7 * 2 ^ numColors + 2) =
        ψ.encode.length * (7 * 2 ^ numColors + 2) + (7 * 2 ^ numColors + 2) := by ring
    wr_omega
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have h1 := ih₁ ctx; have h2 := ih₂ ctx
    simp only [MSO2Formula.toMsoFormula, Mso.Formula.encodeBody, MSO2Formula.encode,
      List.length_cons, List.length_append]
    have : (ψ₁.encode.length + ψ₂.encode.length + 1) * (7 * 2 ^ numColors + 2) =
        ψ₁.encode.length * (7 * 2 ^ numColors + 2) +
        ψ₂.encode.length * (7 * 2 ^ numColors + 2) + (7 * 2 ^ numColors + 2) := by ring
    wr_omega
  | existsV x ψ ih =>
    have h := ih (ctx.pushV x)
    simp only [MSO2Formula.toMsoFormula, Mso.Formula.encodeBody, MSO2Formula.encode, List.length_cons]
    have : (ψ.encode.length + 1 + 1) * (7 * 2 ^ numColors + 2) =
        ψ.encode.length * (7 * 2 ^ numColors + 2) + 2 * (7 * 2 ^ numColors + 2) := by ring
    wr_omega
  | existsE e ψ ih =>
    have h := ih (ctx.pushE e)
    simp only [MSO2Formula.toMsoFormula, Mso.Formula.encodeBody, MSO2Formula.encode, List.length_cons]
    have : (ψ.encode.length + 1 + 1) * (7 * 2 ^ numColors + 2) =
        ψ.encode.length * (7 * 2 ^ numColors + 2) + 2 * (7 * 2 ^ numColors + 2) := by ring
    wr_omega
  | existsVS X ψ ih =>
    have h := ih (ctx.pushVS X)
    simp only [MSO2Formula.toMsoFormula, Mso.Formula.encodeBody, MSO2Formula.encode, List.length_cons]
    have : (ψ.encode.length + 1 + 1) * (7 * 2 ^ numColors + 2) =
        ψ.encode.length * (7 * 2 ^ numColors + 2) + 2 * (7 * 2 ^ numColors + 2) := by ring
    wr_omega
  | existsES Y ψ ih =>
    have h := ih (ctx.pushES Y)
    simp only [MSO2Formula.toMsoFormula, Mso.Formula.encodeBody, MSO2Formula.encode, List.length_cons]
    have : (ψ.encode.length + 1 + 1) * (7 * 2 ^ numColors + 2) =
        ψ.encode.length * (7 * 2 ^ numColors + 2) + 2 * (7 * 2 ^ numColors + 2) := by ring
    wr_omega

/-- The fixed 26-word prefix of `(φ.toMsoQuery).encode` before `(toMsoFormula ctx₀ φ).encodeBody`. -/
def msoQueryPrefix (numColors : ℕ) : List ℕ :=
  [2 ^ numColors, 1, 0, 0, 1, 0,
   10, 9, 9, 5, 0, 0, 8, 10, 8, 8, 9, 8, 8, 5, 0, 0, 8, 0, 0, 1]

lemma toMsoQuery_encode_eq {numColors : ℕ} (φ : MSO2Formula numColors) :
    (φ.toMsoQuery).encode =
      msoQueryPrefix numColors ++
        (MSO2Formula.toMsoFormula
          ({ vName := fun _ => 0, eName := Fin.elim0,
             vsName := fun _ => none, esName := Fin.elim0 } : VarCtx 1 0 1 0) φ).encodeBody := by
  rfl

lemma toMsoQuery_encode_length_le {numColors : ℕ} (φ : MSO2Formula numColors) :
    (φ.toMsoQuery).encode.length ≤ 26 + φ.encode.length * (7 * 2 ^ numColors + 2) := by
  rw [toMsoQuery_encode_eq, List.length_append]
  have h1 := toMsoFormula_encodeBody_length_le
    ({ vName := fun _ => 0, eName := Fin.elim0,
       vsName := fun _ => none, esName := Fin.elim0 } : VarCtx 1 0 1 0) φ
  have h2 : (msoQueryPrefix numColors).length = 26 := rfl
  wr_omega

/-- Step cost of `emitMsoAtom` / `emitMsoRec` on `φ` at stack depth `d`. -/
def emitMsoCost (numColors d : ℕ) : MSO2Formula numColors → ℕ
  | .bot => 80
  | .vEq _ _ | .eEq _ _ | .inc _ _ | .vMem _ _ | .eMem _ _ => 160 * d + 320
  | .col _ _ => 80 * d + 40 * numColors + 100 * 2 ^ numColors + 240
  | .neg φ => emitMsoCost numColors d φ + 120
  | .and φ ψ => emitMsoCost numColors d φ + emitMsoCost numColors d ψ + 160
  | .existsV _ φ | .existsE _ φ | .existsVS _ φ | .existsES _ φ =>
      emitMsoCost numColors (d + 1) φ + 140

lemma emitMsoCost_le (numColors : ℕ) (φ : MSO2Formula numColors) :
    ∀ d, emitMsoCost numColors d φ ≤
      φ.encode.length * (160 * (d + φ.encode.length) + 40 * numColors + 100 * 2 ^ numColors + 320) := by
  induction φ with
  | bot => intro d; simp [emitMsoCost, MSO2Formula.encode]
  | vEq _ _ | eEq _ _ | inc _ _ | vMem _ _ | eMem _ _ | col _ _ =>
    intro d; simp [emitMsoCost, MSO2Formula.encode]; generalize 2 ^ numColors = P; wr_omega
  | neg ψ ih =>
    intro d; have h := ih d; simp only [emitMsoCost, MSO2Formula.encode, List.length_cons]
    generalize 2 ^ numColors = P at *; generalize ψ.encode.length = l at *; wr_nlinarith
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro d; have h1 := ih₁ d; have h2 := ih₂ d
    simp only [emitMsoCost, MSO2Formula.encode, List.length_cons, List.length_append]
    generalize 2 ^ numColors = P at *
    generalize ψ₁.encode.length = l₁ at *; generalize ψ₂.encode.length = l₂ at *; wr_nlinarith
  | existsV _ ψ ih | existsE _ ψ ih | existsVS _ ψ ih | existsES _ ψ ih =>
    intro d; have h := ih (d + 1); simp only [emitMsoCost, MSO2Formula.encode, List.length_cons]
    generalize 2 ^ numColors = P at *; generalize ψ.encode.length = l at *; wr_nlinarith

/-- Predicate identifying atomic `MSO2Formula` constructors (tags `< 7`). -/
def msoIsAtom {numColors : ℕ} : MSO2Formula numColors → Prop
  | .bot | .vEq _ _ | .eEq _ _ | .inc _ _ | .vMem _ _ | .eMem _ _ | .col _ _ => True
  | _ => False

/-- Input bundle for `emitMsoAtomSpec` and `emitMsoRecSpec`. -/
structure MsoEmitIn where
  numColors : ℕ
  nv : ℕ
  ne : ℕ
  nV : ℕ
  nE : ℕ
  ctx : VarCtx nv ne nV nE
  φ : MSO2Formula numColors
  preF : List ℕ
  sufF : List ℕ
  preBuf : List ℕ
  stk : List (ℕ × ℕ)
  extraStk : ℕ
  rBuf : ℕ

/-- Emits a binary atomic formula (`[outTag, i1, i2]` if both variables exist in `stk`, else `[7]`). -/
wram_def emitMsoBinAtom (lookupP : ℕ) (pBuf, pos, pStk, depth, k1, a, k2, b, outTag) {
  i1 := lookupP(pStk, depth, k1, a)
  i2 := lookupP(pStk, depth, k2, b)
  if i1 < depth {
    if i2 < depth {
      mem[pBuf + pos] := outTag
      mem[pBuf + pos + 1] := i1
      mem[pBuf + pos + 2] := i2
      pos := pos + 3
    } else {
      mem[pBuf + pos] := 7
      pos := pos + 1
    }
  } else {
    mem[pBuf + pos] := 7
    pos := pos + 1
  }
  return pos
}

def binAtomCode (stk : List (ℕ × ℕ)) (k1 a k2 b outTag : ℕ) : List ℕ :=
  match varStkLookup k1 a stk, varStkLookup k2 b stk with
  | some i1, some i2 => [outTag, i1, i2]
  | _, _ => [7]

def emitMsoBinAtomSpec (ws : ℕ) :
    Spec (List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (stk, k1, a, k2, b, outTag, preBuf, rBuf) args =>
    ⨆ (pBuf : ℕ) (pStk : ℕ),
      let code := binAtomCode stk k1 a k2 b outTag
      ⌜args = [pBuf, preBuf.length, pStk, stk.length, k1, a, k2, b, outTag] ∧
        k1 < 8 ∧ k2 < 8 ∧ outTag < 8 ∧ a < 2 ^ ws ∧ b < 2 ^ ws ∧
        pBuf + preBuf.length + code.length + rBuf + 16 < 2 ^ ws ∧
        pStk + 2 * stk.length + 16 < 2 ^ ws⌝ *
      Assn.list pBuf preBuf *
      Assn.block (pBuf + preBuf.length) (code.length + rBuf) *
      Assn.list pStk (encodeVarStk stk)
  post := fun (stk, k1, a, k2, b, outTag, preBuf, rBuf) args pos1 =>
    ⨆ (pBuf : ℕ) (pStk : ℕ),
      let code := binAtomCode stk k1 a k2 b outTag
      ⌜args = [pBuf, preBuf.length, pStk, stk.length, k1, a, k2, b, outTag] ∧
        pos1 = preBuf.length + code.length⌝ *
      Assn.list pBuf (preBuf ++ code) *
      Assn.block (pBuf + (preBuf ++ code).length) rBuf *
      Assn.list pStk (encodeVarStk stk)

private lemma option_getD_lt_iff {o : Option ℕ} {d : ℕ} (hlt : ∀ x, o = some x → x < d) :
    (o.getD d < d) ↔ o.isSome := by
  cases o with
  | none => simp
  | some x => simp [hlt x rfl]

theorem emitMsoBinAtom_meets {ws : ℕ} {prog : Program} {f lookupP : ℕ}
    (hp : prog.procs[f]? = some (emitMsoBinAtom lookupP))
    (hlookup : Meets ws prog lookupP ((emitMsoLookupSpec ws).withCost fun (s, _, _) _ =>
      80 * s.length + 40)) :
    Meets ws prog f ((emitMsoBinAtomSpec ws).withCost fun (stk, _, _, _, _, _, _, _) _ =>
      160 * stk.length + 200) := by
  sep_enter ⟨stk, k1, a, k2, b, outTag, preBuf, rBuf⟩ with hk1 hk2 hout ha_w hb_w hbuf_w hstk_w
  sep_words
  have h16 : 16 < 2 ^ ws := by wr_omega
  sep_step from (stk, k1, a)
  sep_step from (stk, k2, b)
  sep_step -- if i1 < depth
  · have hi1_some : (varStkLookup k1 a stk).isSome := by
      have hlt : (varStkLookup k1 a stk).getD stk.length < stk.length := by rwa [← hi1]
      exact (option_getD_lt_iff fun _ hx => varStkLookup_lt hx).mp hlt
    rcases Option.isSome_iff_exists.mp hi1_some with ⟨v1, hv1⟩
    have hv1_eq : i1 = v1 := by rw [hi1, hv1]; rfl
    sep_step -- if i2 < depth
    · have hi2_some : (varStkLookup k2 b stk).isSome := by
        have hlt : (varStkLookup k2 b stk).getD stk.length < stk.length := by rwa [← hi2]
        exact (option_getD_lt_iff fun _ hx => varStkLookup_lt hx).mp hlt
      rcases Option.isSome_iff_exists.mp hi2_some with ⟨v2, hv2⟩
      have hv2_eq : i2 = v2 := by rw [hi2, hv2]; rfl
      have hcode_eq : binAtomCode stk k1 a k2 b outTag = [outTag, v1, v2] := by
        simp [binAtomCode, hv1, hv2]
      have hclen : (binAtomCode stk k1 a k2 b outTag).length = 3 := by rw [hcode_eq]; rfl
      sep_apply (block_split_3 (pBuf + preBuf.length) ((binAtomCode stk k1 a k2 b outTag).length + rBuf) (by wr_omega))
      iterate 7 sep_step
      sep_apply (show Assn.list pBuf preBuf * ((pBuf + preBuf.length) ↦ outTag) *
          ((pBuf + preBuf.length + 1) ↦ i1) * ((pBuf + preBuf.length + 2) ↦ i2) =
          Assn.list pBuf (preBuf ++ binAtomCode stk k1 a k2 b outTag) by
        rw [hv1_eq, hv2_eq, hcode_eq, Assn.list_append]
        simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, mul_assoc])
      sep_apply (show Assn.block (pBuf + preBuf.length + 3) ((binAtomCode stk k1 a k2 b outTag).length + rBuf - 3) =
          Assn.block (pBuf + (preBuf ++ binAtomCode stk k1 a k2 b outTag).length) rBuf by
        simp only [List.length_append]; congr 1 <;> wr_omega)
      sep_step
    · have hi2_none : varStkLookup k2 b stk = none := by
        cases h2 : varStkLookup k2 b stk with
        | none => rfl
        | some v2 =>
          have hv2_lt := varStkLookup_lt h2
          rw [h2] at hi2; simp only [Option.getD_some] at hi2; wr_omega
      have hcode_eq : binAtomCode stk k1 a k2 b outTag = [7] := by simp [binAtomCode, hv1, hi2_none]
      have hclen : (binAtomCode stk k1 a k2 b outTag).length = 1 := by rw [hcode_eq]; rfl
      sep_apply (block_split_1 (pBuf + preBuf.length) ((binAtomCode stk k1 a k2 b outTag).length + rBuf) (by wr_omega))
      iterate 3 sep_step
      sep_apply (show Assn.list pBuf preBuf * ((pBuf + preBuf.length) ↦ 7) =
          Assn.list pBuf (preBuf ++ binAtomCode stk k1 a k2 b outTag) by rw [hcode_eq, list_append_one])
      sep_apply (show Assn.block (pBuf + preBuf.length + 1) ((binAtomCode stk k1 a k2 b outTag).length + rBuf - 1) =
          Assn.block (pBuf + (preBuf ++ binAtomCode stk k1 a k2 b outTag).length) rBuf by
        simp only [List.length_append]; congr 1 <;> wr_omega)
      sep_step
  · have hi1_none : varStkLookup k1 a stk = none := by
      cases h1 : varStkLookup k1 a stk with
      | none => rfl
      | some v1 =>
        have hv1_lt := varStkLookup_lt h1
        rw [h1] at hi1; simp only [Option.getD_some] at hi1; wr_omega
    have hcode_eq : binAtomCode stk k1 a k2 b outTag = [7] := by simp [binAtomCode, hi1_none]
    have hclen : (binAtomCode stk k1 a k2 b outTag).length = 1 := by rw [hcode_eq]; rfl
    sep_apply (block_split_1 (pBuf + preBuf.length) ((binAtomCode stk k1 a k2 b outTag).length + rBuf) (by wr_omega))
    iterate 3 sep_step
    sep_apply (show Assn.list pBuf preBuf * ((pBuf + preBuf.length) ↦ 7) =
        Assn.list pBuf (preBuf ++ binAtomCode stk k1 a k2 b outTag) by rw [hcode_eq, list_append_one])
    sep_apply (show Assn.block (pBuf + preBuf.length + 1) ((binAtomCode stk k1 a k2 b outTag).length + rBuf - 1) =
        Assn.block (pBuf + (preBuf ++ binAtomCode stk k1 a k2 b outTag).length) rBuf by
      simp only [List.length_append]; congr 1 <;> wr_omega)
    sep_step

/-- Translates any atomic `MSO2Formula` (`tag < 7`) into `(toMsoFormula ctx φ).encodeBody`. -/
wram_def emitMsoAtom (lookupP colP binP : ℕ) (pF, pFCur, pBuf, pos, pStk, depth, pow2C) {
  fPos := mem[pFCur]
  tag := mem[pF + fPos]
  if tag == 0 {
    mem[pBuf + pos] := 7
    mem[pFCur] := fPos + 1
    pos := pos + 1
  } else {
    a := mem[pF + fPos + 1]
    b := mem[pF + fPos + 2]
    mem[pFCur] := fPos + 3
    if tag == 6 {
      ix := lookupP(pStk, depth, 0, b)
      if ix < depth {
        pos := colP(pBuf, pos, pow2C, a, ix)
      } else {
        mem[pBuf + pos] := 7
        pos := pos + 1
      }
    } else {
      k1 := 0
      k2 := 0
      outTag := 0
      if tag == 2 { k1 := 1; k2 := 1; outTag := 1 }
      if tag == 3 { k1 := 0; k2 := 1; outTag := 2 }
      if tag == 4 { k1 := 0; k2 := 2; outTag := 5 }
      if tag == 5 { k1 := 1; k2 := 3; outTag := 6 }
      pos := binP(pBuf, pos, pStk, depth, k1, a, k2, b, outTag)
    }
  }
  return pos
}

def emitMsoAtomSpec (ws : ℕ) : Spec MsoEmitIn where
  pre := fun d args =>
    ⨆ (pF : ℕ) (pFCur : ℕ) (pBuf : ℕ) (pStk : ℕ),
      let code := (MSO2Formula.toMsoFormula d.ctx d.φ).encodeBody
      let fullF := d.preF ++ d.φ.encode ++ d.sufF
      ⌜args = [pF, pFCur, pBuf, d.preBuf.length, pStk, d.stk.length, 2 ^ d.numColors] ∧
        msoIsAtom d.φ ∧
        CtxMatchesStk d.ctx d.stk ∧
        pBuf + d.preBuf.length + code.length + d.rBuf + 16 < 2 ^ ws ∧
        pStk + 2 * (d.stk.length + d.extraStk) + 16 < 2 ^ ws ∧
        2 ^ d.numColors + d.numColors + (d.stk.length + d.extraStk) + 32 < 2 ^ ws ∧
        fullF.length + 16 < 2 ^ ws⌝ *
      Assn.list pF fullF *
      (pFCur ↦ d.preF.length) *
      Assn.list pBuf d.preBuf *
      Assn.block (pBuf + d.preBuf.length) (code.length + d.rBuf) *
      Assn.list pStk (encodeVarStk d.stk) *
      Assn.block (pStk + 2 * d.stk.length) (2 * d.extraStk)
  post := fun d args pos1 =>
    ⨆ (pF : ℕ) (pFCur : ℕ) (pBuf : ℕ) (pStk : ℕ),
      let code := (MSO2Formula.toMsoFormula d.ctx d.φ).encodeBody
      let fullF := d.preF ++ d.φ.encode ++ d.sufF
      ⌜args = [pF, pFCur, pBuf, d.preBuf.length, pStk, d.stk.length, 2 ^ d.numColors] ∧
        pos1 = d.preBuf.length + code.length⌝ *
      Assn.list pF fullF *
      (pFCur ↦ d.preF.length + d.φ.encode.length) *
      Assn.list pBuf (d.preBuf ++ code) *
      Assn.block (pBuf + (d.preBuf ++ code).length) d.rBuf *
      Assn.list pStk (encodeVarStk d.stk) *
      Assn.block (pStk + 2 * d.stk.length) (2 * d.extraStk)

private lemma getElem_mid {pre mid suf : List ℕ} {i : ℕ} (hi : i < mid.length) :
    (pre ++ mid ++ suf)[pre.length + i]'(by simp; wr_omega) = mid[i]'hi := by
  simp only [List.append_assoc, List.getElem_append_right (Nat.le_add_right pre.length i),
    Nat.add_sub_cancel_left, List.getElem_append_left hi]

set_option maxHeartbeats 600000 in
theorem emitMsoAtom_meets {ws : ℕ} {prog : Program} {f lookupP colP binP : ℕ}
    (hp : prog.procs[f]? = some (emitMsoAtom lookupP colP binP))
    (hlookup : Meets ws prog lookupP ((emitMsoLookupSpec ws).withCost fun (s, _, _) _ =>
      80 * s.length + 40))
    (hcol : Meets ws prog colP ((emitMsoColSpec ws).withCost fun (nc, c, _, _, _) _ =>
      40 * c + 100 * 2 ^ nc + 80))
    (hbin : Meets ws prog binP ((emitMsoBinAtomSpec ws).withCost fun (s, _, _, _, _, _, _, _) _ =>
      160 * s.length + 200)) :
    Meets ws prog f ((emitMsoAtomSpec ws).withCost fun d _ =>
      emitMsoCost d.numColors d.stk.length d.φ) := by
  sep_enter d with hatom hmatch hbuf_w hstk_w hmisc_w hflen
  sep_words
  rcases d with ⟨numColors, nv, ne, nV, nE, ctx, φ, preF, sufF, preBuf, stk, extraStk, rBuf⟩
  dsimp only at hatom hmatch hbuf_w hstk_w hmisc_w hflen hwords hwords_1 ⊢
  have h16 : 16 < 2 ^ ws := by wr_omega
  have hne : φ.encode ≠ [] := mso_encode_ne_nil φ
  have hpos_lt : preF.length < (preF ++ φ.encode ++ sufF).length := by
    have := List.length_pos_of_ne_nil hne; simp; wr_omega
  have hpF_w : pF + (preF ++ φ.encode ++ sufF).length ≤ 2 ^ ws := hwords (by simp [hne])
  have hget0 : (preF ++ φ.encode ++ sufF)[preF.length]'hpos_lt =
      φ.encode[0]'(List.length_pos_of_ne_nil hne) := by
    simpa only [Nat.add_zero] using getElem_mid (pre := preF) (mid := φ.encode) (suf := sufF) (i := 0)
      (List.length_pos_of_ne_nil hne)
  sep_step -- fPos := mem[pFCur]
  sep_step -- tag := mem[pF + fPos]
  rw [hget0] at htag
  cases φ with
  | neg _ | and _ _ | existsV _ _ | existsE _ _ | existsVS _ _ | existsES _ _ =>
    exact False.elim hatom
  | bot =>
    simp only [MSO2Formula.encode, List.getElem_cons_zero] at htag
    subst tag
    dsimp only [MSO2Formula.encode, MSO2Formula.toMsoFormula, Mso.Formula.encodeBody,
      emitMsoCost] at hbuf_w ⊢
    have hlen_bot : ([0] : List ℕ).length = 1 := rfl
    have hlen_7 : ([7] : List ℕ).length = 1 := rfl
    sep_step -- if tag == 0
    sep_apply (block_split_1 (pBuf + preBuf.length) (([7] : List ℕ).length + rBuf) (by wr_omega))
    iterate 5 sep_step
    subst pos
    sep_apply (show Assn.list pBuf preBuf * ((pBuf + preBuf.length) ↦ 7) =
        Assn.list pBuf (preBuf ++ [7]) from list_append_one pBuf preBuf 7)
    sep_apply (show (pFCur ↦ preF.length + 1) = (pFCur ↦ preF.length + ([0] : List ℕ).length) from rfl)
    have hblen : pBuf + preBuf.length + 1 = pBuf + (preBuf ++ [7]).length := by simp; wr_omega
    have hrem_eq : ([7] : List ℕ).length + rBuf - 1 = rBuf := by simp
    rw [hblen, hrem_eq]
    sep_step
  | col c x =>
    simp only [MSO2Formula.encode, List.getElem_cons_zero] at htag
    subst tag
    dsimp only [MSO2Formula.encode, emitMsoCost] at hbuf_w hflen hpF_w hwords_1 ⊢
    have hget1 := getElem_mid (pre := preF) (mid := [6, c.1, x]) (suf := sufF) (i := 1) (by simp)
    have hget2 := getElem_mid (pre := preF) (mid := [6, c.1, x]) (suf := sufF) (i := 2) (by simp)
    have hx_w : x < 2 ^ ws := hwords_1 x (by simp)
    iterate 7 sep_step
    rw [hget1] at ha; rw [hget2] at hb
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha hb
    subst a b
    sep_apply (show (pFCur ↦ preF.length + 3) = (pFCur ↦ preF.length + ([6, c.1, x] : List ℕ).length) from rfl)
    sep_step -- if tag == 6 (then)
    sep_step -- seq_assoc before lookupP
    sep_step from (stk, 0, x)
    have hix_eq : ix = (VarCtx.findNat ctx.vName x |>.map Fin.val).getD stk.length := by
      rw [hix, hmatch.1 x]
    sep_step -- if ix < depth
    · cases hfx : VarCtx.findNat ctx.vName x with
      | none => rw [hfx] at hix_eq; simp at hix_eq; wr_omega
      | some iv =>
        have hiv_eq : ix = iv.1 := by rw [hix_eq, hfx]; rfl
        have hc_lt : c.1 < numColors := c.isLt
        have hcode_eq : (MSO2Formula.toMsoFormula ctx (.col c x)).encodeBody =
            colBitsList numColors c.1 iv.1 := by
          unfold MSO2Formula.toMsoFormula; rw [hfx, encodeBody_col]
        rw [hcode_eq] at hbuf_w ⊢
        subst ix
        sep_step from (numColors, c.1, iv.1, preBuf, rBuf)
        sep_step
    · cases hfx : VarCtx.findNat ctx.vName x with
      | some iv =>
        have hlt : iv.1 < stk.length := by
          have := hmatch.1 x; rw [hfx] at this; exact varStkLookup_lt this.symm
        rw [hfx] at hix_eq; simp at hix_eq; wr_omega
      | none =>
        have hcode_eq : (MSO2Formula.toMsoFormula ctx (.col c x)).encodeBody = [7] := by
          unfold MSO2Formula.toMsoFormula; rw [hfx]; rfl
        rw [hcode_eq] at hbuf_w ⊢
        sep_apply (block_split_1 (pBuf + preBuf.length) (([7] : List ℕ).length + rBuf) (by simp))
        iterate 3 sep_step
        sep_apply (show Assn.list pBuf preBuf * ((pBuf + preBuf.length) ↦ 7) =
            Assn.list pBuf (preBuf ++ [7]) from list_append_one pBuf preBuf 7)
        have hblen : pBuf + preBuf.length + 1 = pBuf + (preBuf ++ [7]).length := by simp; wr_omega
        have hrem_eq : ([7] : List ℕ).length + rBuf - 1 = rBuf := by simp
        have hlen_7 : ([7] : List ℕ).length = 1 := rfl
        rw [hblen, hrem_eq]
        sep_step
  | vEq x y =>
    simp only [MSO2Formula.encode, List.getElem_cons_zero] at htag
    subst tag
    have hcode : (MSO2Formula.toMsoFormula ctx (.vEq x y : MSO2Formula numColors)).encodeBody = binAtomCode stk 0 x 0 y 0 := by
      unfold MSO2Formula.toMsoFormula binAtomCode; rw [← hmatch.1 x, ← hmatch.1 y]
      cases VarCtx.findNat ctx.vName x <;> cases VarCtx.findNat ctx.vName y <;> rfl
    rw [hcode] at hbuf_w ⊢
    dsimp only [MSO2Formula.encode, emitMsoCost] at hflen hpF_w hwords_1 ⊢
    have hget1 := getElem_mid (pre := preF) (mid := [1, x, y]) (suf := sufF) (i := 1) (by simp)
    have hget2 := getElem_mid (pre := preF) (mid := [1, x, y]) (suf := sufF) (i := 2) (by simp)
    have hx_w : x < 2 ^ ws := hwords_1 x (by simp)
    have hy_w : y < 2 ^ ws := hwords_1 y (by simp)
    iterate 7 sep_step
    rw [hget1] at ha; rw [hget2] at hb
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha hb
    subst a b
    sep_apply (show (pFCur ↦ preF.length + 3) = (pFCur ↦ preF.length + ([1, x, y] : List ℕ).length) from rfl)
    iterate 19 sep_step
    sep_step from (stk, 0, x, 0, y, 0, preBuf, rBuf)
    sep_step
  | eEq e1 e2 =>
    simp only [MSO2Formula.encode, List.getElem_cons_zero] at htag
    subst tag
    have hcode : (MSO2Formula.toMsoFormula ctx (.eEq e1 e2 : MSO2Formula numColors)).encodeBody = binAtomCode stk 1 e1 1 e2 1 := by
      unfold MSO2Formula.toMsoFormula binAtomCode; rw [← hmatch.2.1 e1, ← hmatch.2.1 e2]
      cases VarCtx.findNat ctx.eName e1 <;> cases VarCtx.findNat ctx.eName e2 <;> rfl
    rw [hcode] at hbuf_w ⊢
    dsimp only [MSO2Formula.encode, emitMsoCost] at hflen hpF_w hwords_1 ⊢
    have hget1 := getElem_mid (pre := preF) (mid := [2, e1, e2]) (suf := sufF) (i := 1) (by simp)
    have hget2 := getElem_mid (pre := preF) (mid := [2, e1, e2]) (suf := sufF) (i := 2) (by simp)
    have h1_w : e1 < 2 ^ ws := hwords_1 e1 (by simp)
    have h2_w : e2 < 2 ^ ws := hwords_1 e2 (by simp)
    iterate 7 sep_step
    rw [hget1] at ha; rw [hget2] at hb
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha hb
    subst a b
    sep_apply (show (pFCur ↦ preF.length + 3) = (pFCur ↦ preF.length + ([2, e1, e2] : List ℕ).length) from rfl)
    iterate 23 sep_step
    sep_step from (stk, 1, e1, 1, e2, 1, preBuf, rBuf)
    sep_step
  | inc x e =>
    simp only [MSO2Formula.encode, List.getElem_cons_zero] at htag
    subst tag
    have hcode : (MSO2Formula.toMsoFormula ctx (.inc x e : MSO2Formula numColors)).encodeBody = binAtomCode stk 0 x 1 e 2 := by
      unfold MSO2Formula.toMsoFormula binAtomCode; rw [← hmatch.1 x, ← hmatch.2.1 e]
      cases VarCtx.findNat ctx.vName x <;> cases VarCtx.findNat ctx.eName e <;> rfl
    rw [hcode] at hbuf_w ⊢
    dsimp only [MSO2Formula.encode, emitMsoCost] at hflen hpF_w hwords_1 ⊢
    have hget1 := getElem_mid (pre := preF) (mid := [3, x, e]) (suf := sufF) (i := 1) (by simp)
    have hget2 := getElem_mid (pre := preF) (mid := [3, x, e]) (suf := sufF) (i := 2) (by simp)
    have h1_w : x < 2 ^ ws := hwords_1 x (by simp)
    have h2_w : e < 2 ^ ws := hwords_1 e (by simp)
    iterate 7 sep_step
    rw [hget1] at ha; rw [hget2] at hb
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha hb
    subst a b
    sep_apply (show (pFCur ↦ preF.length + 3) = (pFCur ↦ preF.length + ([3, x, e] : List ℕ).length) from rfl)
    iterate 23 sep_step
    sep_step from (stk, 0, x, 1, e, 2, preBuf, rBuf)
    sep_step
  | vMem x X =>
    simp only [MSO2Formula.encode, List.getElem_cons_zero] at htag
    subst tag
    have hcode : (MSO2Formula.toMsoFormula ctx (.vMem x X : MSO2Formula numColors)).encodeBody = binAtomCode stk 0 x 2 X 5 := by
      unfold MSO2Formula.toMsoFormula binAtomCode; rw [← hmatch.1 x, ← hmatch.2.2.1 X]
      cases VarCtx.findNat ctx.vName x <;> cases VarCtx.findOptNat ctx.vsName X <;> rfl
    rw [hcode] at hbuf_w ⊢
    dsimp only [MSO2Formula.encode, emitMsoCost] at hflen hpF_w hwords_1 ⊢
    have hget1 := getElem_mid (pre := preF) (mid := [4, x, X]) (suf := sufF) (i := 1) (by simp)
    have hget2 := getElem_mid (pre := preF) (mid := [4, x, X]) (suf := sufF) (i := 2) (by simp)
    have h1_w : x < 2 ^ ws := hwords_1 x (by simp)
    have h2_w : X < 2 ^ ws := hwords_1 X (by simp)
    iterate 7 sep_step
    rw [hget1] at ha; rw [hget2] at hb
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha hb
    subst a b
    sep_apply (show (pFCur ↦ preF.length + 3) = (pFCur ↦ preF.length + ([4, x, X] : List ℕ).length) from rfl)
    iterate 23 sep_step
    sep_step from (stk, 0, x, 2, X, 5, preBuf, rBuf)
    sep_step
  | eMem e Y =>
    simp only [MSO2Formula.encode, List.getElem_cons_zero] at htag
    subst tag
    have hcode : (MSO2Formula.toMsoFormula ctx (.eMem e Y : MSO2Formula numColors)).encodeBody = binAtomCode stk 1 e 3 Y 6 := by
      unfold MSO2Formula.toMsoFormula binAtomCode; rw [← hmatch.2.1 e, ← hmatch.2.2.2 Y]
      cases VarCtx.findNat ctx.eName e <;> cases VarCtx.findOptNat ctx.esName Y <;> rfl
    rw [hcode] at hbuf_w ⊢
    dsimp only [MSO2Formula.encode, emitMsoCost] at hflen hpF_w hwords_1 ⊢
    have hget1 := getElem_mid (pre := preF) (mid := [5, e, Y]) (suf := sufF) (i := 1) (by simp)
    have hget2 := getElem_mid (pre := preF) (mid := [5, e, Y]) (suf := sufF) (i := 2) (by simp)
    have h1_w : e < 2 ^ ws := hwords_1 e (by simp)
    have h2_w : Y < 2 ^ ws := hwords_1 Y (by simp)
    iterate 7 sep_step
    rw [hget1] at ha; rw [hget2] at hb
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha hb
    subst a b
    sep_apply (show (pFCur ↦ preF.length + 3) = (pFCur ↦ preF.length + ([5, e, Y] : List ℕ).length) from rfl)
    iterate 23 sep_step
    sep_step from (stk, 1, e, 3, Y, 6, preBuf, rBuf)
    sep_step

/-- Recursively translates any prefix-encoded `MSO2Formula` into `(toMsoFormula ctx φ).encodeBody`. -/
wram_def emitMsoRec (self atomP : ℕ) (pF, pFCur, pBuf, pos, pStk, depth, pow2C) {
  fPos := mem[pFCur]
  tag := mem[pF + fPos]
  if tag < 7 {
    pos := atomP(pF, pFCur, pBuf, pos, pStk, depth, pow2C)
  } else {
    if tag == 7 {
      mem[pBuf + pos] := 8
      mem[pFCur] := fPos + 1
      pos := self(pF, pFCur, pBuf, pos + 1, pStk, depth, pow2C)
    } else {
      if tag == 8 {
        mem[pBuf + pos] := 9
        mem[pFCur] := fPos + 1
        pos := self(pF, pFCur, pBuf, pos + 1, pStk, depth, pow2C)
        pos := self(pF, pFCur, pBuf, pos, pStk, depth, pow2C)
      } else {
        nm := mem[pF + fPos + 1]
        mem[pBuf + pos] := tag + 1
        mem[pFCur] := fPos + 2
        mem[pStk + 2 * depth] := tag - 9
        mem[pStk + 2 * depth + 1] := nm
        pos := self(pF, pFCur, pBuf, pos + 1, pStk, depth + 1, pow2C)
      }
    }
  }
  return pos
}

def emitMsoRecSpec (ws : ℕ) : Spec MsoEmitIn where
  pre := fun d args =>
    ⨆ (pF : ℕ) (pFCur : ℕ) (pBuf : ℕ) (pStk : ℕ),
      let code := (MSO2Formula.toMsoFormula d.ctx d.φ).encodeBody
      let fullF := d.preF ++ d.φ.encode ++ d.sufF
      ⌜args = [pF, pFCur, pBuf, d.preBuf.length, pStk, d.stk.length, 2 ^ d.numColors] ∧
        d.φ.msoMaxDepth ≤ d.extraStk ∧
        CtxMatchesStk d.ctx d.stk ∧
        pBuf + d.preBuf.length + code.length + d.rBuf + 16 < 2 ^ ws ∧
        pStk + 2 * (d.stk.length + d.extraStk) + 16 < 2 ^ ws ∧
        2 ^ d.numColors + d.numColors + (d.stk.length + d.extraStk) + 32 < 2 ^ ws ∧
        fullF.length + 16 < 2 ^ ws⌝ *
      Assn.list pF fullF *
      (pFCur ↦ d.preF.length) *
      Assn.list pBuf d.preBuf *
      Assn.block (pBuf + d.preBuf.length) (code.length + d.rBuf) *
      Assn.list pStk (encodeVarStk d.stk) *
      Assn.block (pStk + 2 * d.stk.length) (2 * d.extraStk)
  post := fun d args pos1 =>
    ⨆ (pF : ℕ) (pFCur : ℕ) (pBuf : ℕ) (pStk : ℕ),
      let code := (MSO2Formula.toMsoFormula d.ctx d.φ).encodeBody
      let fullF := d.preF ++ d.φ.encode ++ d.sufF
      ⌜args = [pF, pFCur, pBuf, d.preBuf.length, pStk, d.stk.length, 2 ^ d.numColors] ∧
        pos1 = d.preBuf.length + code.length⌝ *
      Assn.list pF fullF *
      (pFCur ↦ d.preF.length + d.φ.encode.length) *
      Assn.list pBuf (d.preBuf ++ code) *
      Assn.block (pBuf + (d.preBuf ++ code).length) d.rBuf *
      Assn.list pStk (encodeVarStk d.stk) *
      Assn.block (pStk + 2 * d.stk.length) (2 * d.extraStk)

private lemma mso_head_lt_7 {numColors : ℕ} {φ : MSO2Formula numColors} (h : msoIsAtom φ) :
    φ.encode[0]'(List.length_pos_of_ne_nil (mso_encode_ne_nil φ)) < 7 := by
  cases φ <;> simp [msoIsAtom, MSO2Formula.encode] at h ⊢

/-- Uniform unpacking of all 4 quantifier constructors (`existsV`, `existsE`, `existsVS`, `existsES`)
so `emitMsoRec_meets` handles all four in a single branch. -/
private lemma msoQuant_unpack {numColors nv ne nV nE : ℕ} (ctx : VarCtx nv ne nV nE)
    (stk : List (ℕ × ℕ)) (hmatch : CtxMatchesStk ctx stk) (φ : MSO2Formula numColors)
    (hnotAtom : ¬ msoIsAtom φ) (hnotNeg : ∀ ψ, φ ≠ .neg ψ) (hnotAnd : ∀ ψ₁ ψ₂, φ ≠ .and ψ₁ ψ₂) :
    ∃ (tag nm : ℕ) (ψ : MSO2Formula numColors) (nv' ne' nV' nE' : ℕ) (ctx' : VarCtx nv' ne' nV' nE'),
      9 ≤ tag ∧ tag ≤ 12 ∧
      φ.encode = tag :: nm :: ψ.encode ∧
      φ.msoAstSize = ψ.msoAstSize + 1 ∧
      φ.msoMaxDepth = ψ.msoMaxDepth + 1 ∧
      emitMsoCost numColors stk.length φ = emitMsoCost numColors (stk.length + 1) ψ + 140 ∧
      (MSO2Formula.toMsoFormula ctx φ).encodeBody =
        (tag + 1) :: (MSO2Formula.toMsoFormula ctx' ψ).encodeBody ∧
      CtxMatchesStk ctx' ((tag - 9, nm) :: stk) := by
  cases φ with
  | bot | vEq _ _ | eEq _ _ | inc _ _ | vMem _ _ | eMem _ _ | col _ _ =>
    exact False.elim (hnotAtom trivial)
  | neg ψ => exact False.elim (hnotNeg ψ rfl)
  | and ψ₁ ψ₂ => exact False.elim (hnotAnd ψ₁ ψ₂ rfl)
  | existsV x ψ =>
    exact ⟨9, x, ψ, nv + 1, ne, nV, nE, ctx.pushV x, by wr_omega, by wr_omega, rfl, rfl, rfl, rfl,
      rfl, ctxMatchesStk_pushV hmatch x⟩
  | existsE e ψ =>
    exact ⟨10, e, ψ, nv, ne + 1, nV, nE, ctx.pushE e, by wr_omega, by wr_omega, rfl, rfl, rfl, rfl,
      rfl, ctxMatchesStk_pushE hmatch e⟩
  | existsVS X ψ =>
    exact ⟨11, X, ψ, nv, ne, nV + 1, nE, ctx.pushVS X, by wr_omega, by wr_omega, rfl, rfl, rfl, rfl,
      rfl, ctxMatchesStk_pushVS hmatch X⟩
  | existsES Y ψ =>
    exact ⟨12, Y, ψ, nv, ne, nV, nE + 1, ctx.pushES Y, by wr_omega, by wr_omega, rfl, rfl, rfl, rfl,
      rfl, ctxMatchesStk_pushES hmatch Y⟩

set_option maxHeartbeats 600000 in
theorem emitMsoRec_meets {ws : ℕ} {prog : Program} {f atomP : ℕ}
    (hp_proc : prog.procs[f]? = some (emitMsoRec f atomP))
    (hatom : Meets ws prog atomP ((emitMsoAtomSpec ws).withCost fun d _ =>
      emitMsoCost d.numColors d.stk.length d.φ)) :
    Meets ws prog f ((emitMsoRecSpec ws).withCost fun d _ =>
      emitMsoCost d.numColors d.stk.length d.φ + 40) := by
  refine meets_of_below (fun d _ => d.φ.msoAstSize) hp_proc fun N hrec => ?_
  sep_enter d with hmeas hdep hmatch hbuf_w hstk_w hmisc_w hflen
  sep_words
  rcases d with ⟨numColors, nv, ne, nV, nE, ctx, φ, preF, sufF, preBuf, stk, extraStk, rBuf⟩
  dsimp only at hmeas hdep hmatch hbuf_w hstk_w hmisc_w hflen hwords hwords_1 ⊢
  have hne : φ.encode ≠ [] := mso_encode_ne_nil φ
  have hpos_lt : preF.length < (preF ++ φ.encode ++ sufF).length := by
    have := List.length_pos_of_ne_nil hne; simp; wr_omega
  have hpF_w : pF + (preF ++ φ.encode ++ sufF).length ≤ 2 ^ ws := hwords (by simp [hne])
  have hget0 : (preF ++ φ.encode ++ sufF)[preF.length]'hpos_lt =
      φ.encode[0]'(List.length_pos_of_ne_nil hne) := by
    simpa only [Nat.add_zero] using getElem_mid (pre := preF) (mid := φ.encode) (suf := sufF) (i := 0)
      (List.length_pos_of_ne_nil hne)
  sep_step -- fPos
  sep_step -- tag
  rw [hget0] at htag
  by_cases hat : msoIsAtom φ
  · have hlt7 := mso_head_lt_7 hat
    sep_step -- if tag < 7 (then)
    sep_step from ⟨numColors, nv, ne, nV, nE, ctx, φ, preF, sufF, preBuf, stk, extraStk, rBuf⟩
    sep_step -- return pos
  · by_cases hneg : ∃ ψ, φ = .neg ψ
    · rcases hneg with ⟨ψ, rfl⟩
      simp only [MSO2Formula.encode, List.getElem_cons_zero] at htag
      subst tag
      dsimp only [MSO2Formula.msoAstSize, MSO2Formula.msoMaxDepth, emitMsoCost, MSO2Formula.encode,
        MSO2Formula.toMsoFormula, Mso.Formula.encodeBody] at hmeas hdep hbuf_w hflen hpF_w ⊢
      let code := (MSO2Formula.toMsoFormula ctx ψ).encodeBody
      let preF1 := preF ++ [7]
      have hsplitF : preF ++ (7 :: ψ.encode) ++ sufF = preF1 ++ ψ.encode ++ sufF := by
        simp [preF1, List.append_assoc]
      sep_step; sep_step
      sep_apply (block_split_1 (pBuf + preBuf.length) ((8 :: code).length + rBuf) (by simp; wr_omega))
      iterate 4 sep_step
      sep_apply (show Assn.list pBuf preBuf * ((pBuf + preBuf.length) ↦ 8) =
          Assn.list pBuf (preBuf ++ [8]) from list_append_one pBuf preBuf 8)
      sep_apply (show Assn.block (pBuf + preBuf.length + 1) ((8 :: code).length + rBuf - 1) =
          Assn.block (pBuf + (preBuf ++ [8]).length) (code.length + rBuf) by
        simp only [List.length_append, List.length_cons, List.length_nil]; congr 1; wr_omega)
      sep_apply (show Assn.list pF (preF ++ (7 :: ψ.encode) ++ sufF) =
          Assn.list pF (preF1 ++ ψ.encode ++ sufF) by rw [hsplitF])
      sep_apply (show (pFCur ↦ preF.length + 1) = (pFCur ↦ preF1.length) by simp [preF1])
      have hlen1 : (preF1 ++ ψ.encode ++ sufF).length + 16 < 2 ^ ws := by rwa [← hsplitF]
      have hbuf1 : pBuf + (preBuf ++ [8]).length + code.length + rBuf + 16 < 2 ^ ws := by
        dsimp only [code]; simp only [List.length_append, List.length_cons, List.length_nil] at hbuf_w ⊢; wr_omega
      sep_step from ⟨numColors, nv, ne, nV, nE, ctx, ψ, preF1, sufF, preBuf ++ [8],
        stk, extraStk, rBuf⟩
      sep_apply (show Assn.list pF (preF1 ++ ψ.encode ++ sufF) =
          Assn.list pF (preF ++ (7 :: ψ.encode) ++ sufF) by rw [hsplitF])
      sep_apply (show (pFCur ↦ preF1.length + ψ.encode.length) =
          (pFCur ↦ preF.length + (7 :: ψ.encode).length) by congr 1; simp [preF1]; wr_omega)
      sep_apply (show Assn.list pBuf ((preBuf ++ [8]) ++ code) =
          Assn.list pBuf (preBuf ++ (8 :: code)) by
        simp only [List.append_assoc, List.cons_append, List.nil_append])
      have hblen : ((preBuf ++ [8]) ++ code).length = (preBuf ++ (8 :: code)).length := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hblen]
      sep_step
    · by_cases hand : ∃ ψ₁ ψ₂, φ = .and ψ₁ ψ₂
      · rcases hand with ⟨ψ₁, ψ₂, rfl⟩
        simp only [MSO2Formula.encode, List.getElem_cons_zero] at htag
        subst tag
        dsimp only [MSO2Formula.msoAstSize, MSO2Formula.msoMaxDepth, emitMsoCost, MSO2Formula.encode,
          MSO2Formula.toMsoFormula, Mso.Formula.encodeBody] at hmeas hdep hbuf_w hflen hpF_w ⊢
        let c1 := (MSO2Formula.toMsoFormula ctx ψ₁).encodeBody
        let c2 := (MSO2Formula.toMsoFormula ctx ψ₂).encodeBody
        let preF1 := preF ++ [8]
        let sufF1 := ψ₂.encode ++ sufF
        let preF2 := preF1 ++ ψ₁.encode
        have hsplit1 : preF ++ (8 :: (ψ₁.encode ++ ψ₂.encode)) ++ sufF = preF1 ++ ψ₁.encode ++ sufF1 := by
          simp [preF1, sufF1, List.append_assoc]
        have hsplit2 : preF1 ++ ψ₁.encode ++ sufF1 = preF2 ++ ψ₂.encode ++ sufF := by
          simp [preF2, sufF1, List.append_assoc]
        sep_step; sep_step; sep_step
        sep_apply (block_split_1 (pBuf + preBuf.length) ((9 :: (c1 ++ c2)).length + rBuf) (by simp; wr_omega))
        iterate 4 sep_step
        sep_apply (show Assn.list pBuf preBuf * ((pBuf + preBuf.length) ↦ 9) =
            Assn.list pBuf (preBuf ++ [9]) from list_append_one pBuf preBuf 9)
        sep_apply (show Assn.block (pBuf + preBuf.length + 1) ((9 :: (c1 ++ c2)).length + rBuf - 1) =
            Assn.block (pBuf + (preBuf ++ [9]).length) (c1.length + (c2.length + rBuf)) by
          simp only [List.length_append, List.length_cons, List.length_nil]; congr 1; wr_omega)
        sep_apply (show Assn.list pF (preF ++ (8 :: (ψ₁.encode ++ ψ₂.encode)) ++ sufF) =
            Assn.list pF (preF1 ++ ψ₁.encode ++ sufF1) by rw [hsplit1])
        sep_apply (show (pFCur ↦ preF.length + 1) = (pFCur ↦ preF1.length) by simp [preF1])
        have hlen1 : (preF1 ++ ψ₁.encode ++ sufF1).length + 16 < 2 ^ ws := by rwa [← hsplit1]
        have hbuf1 : pBuf + (preBuf ++ [9]).length + c1.length + (c2.length + rBuf) + 16 < 2 ^ ws := by
          dsimp only [c1, c2]; simp only [List.length_append, List.length_cons, List.length_nil] at hbuf_w ⊢; wr_omega
        have hdep1 : ψ₁.msoMaxDepth ≤ extraStk := le_trans (le_max_left _ _) hdep
        have hdep2 : ψ₂.msoMaxDepth ≤ extraStk := le_trans (le_max_right _ _) hdep
        have hlen_p9 : (preBuf ++ [9]).length = preBuf.length + 1 := by simp
        have hlen_c1 : ((preBuf ++ [9]) ++ c1).length = (preBuf ++ [9]).length + c1.length := List.length_append
        sep_step -- seq_assoc before first self call
        sep_step from ⟨numColors, nv, ne, nV, nE, ctx, ψ₁, preF1, sufF1, preBuf ++ [9],
          stk, extraStk, c2.length + rBuf⟩
        rw [← hlen_c1] at hpos
        sep_apply (show Assn.list pF (preF1 ++ ψ₁.encode ++ sufF1) =
            Assn.list pF (preF2 ++ ψ₂.encode ++ sufF) by rw [hsplit2])
        sep_apply (show (pFCur ↦ preF1.length + ψ₁.encode.length) = (pFCur ↦ preF2.length) by
          simp [preF2])
        have hlen2 : (preF2 ++ ψ₂.encode ++ sufF).length + 16 < 2 ^ ws := by rwa [← hsplit2]
        have hbuf2 : pBuf + ((preBuf ++ [9]) ++ c1).length + c2.length + rBuf + 16 < 2 ^ ws := by
          dsimp only [c1, c2]; simp only [List.length_append, List.length_cons, List.length_nil] at hbuf_w ⊢; wr_omega
        sep_step from ⟨numColors, nv, ne, nV, nE, ctx, ψ₂, preF2, sufF, (preBuf ++ [9]) ++ c1,
          stk, extraStk, rBuf⟩
        sep_apply (show Assn.list pF (preF2 ++ ψ₂.encode ++ sufF) =
            Assn.list pF (preF ++ (8 :: (ψ₁.encode ++ ψ₂.encode)) ++ sufF) by rw [← hsplit2, ← hsplit1])
        sep_apply (show (pFCur ↦ preF2.length + ψ₂.encode.length) =
            (pFCur ↦ preF.length + (8 :: (ψ₁.encode ++ ψ₂.encode)).length) by
          congr 1; simp [preF2, preF1]; wr_omega)
        sep_apply (show Assn.list pBuf (((preBuf ++ [9]) ++ c1) ++ c2) =
            Assn.list pBuf (preBuf ++ (9 :: (c1 ++ c2))) by
          simp only [List.append_assoc, List.cons_append, List.nil_append])
        have hblen : (((preBuf ++ [9]) ++ c1) ++ c2).length = (preBuf ++ (9 :: (c1 ++ c2))).length := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hpos_final : pos_1 = preBuf.length + (9 :: (c1 ++ c2)).length := by
          rw [hpos_1]; dsimp only [c1, c2]; simp; wr_omega
        rw [hblen]
        sep_step
      · obtain ⟨qTag, qNm, ψ, nv', ne', nV', nE', ctx', hlo, hhi, henc, hsz, hdp, hcost, hcode, hmatch'⟩ :=
          msoQuant_unpack ctx stk hmatch φ hat (fun ψ h => hneg ⟨ψ, h⟩) (fun ψ₁ ψ₂ h => hand ⟨ψ₁, ψ₂, h⟩)
        have htag_eq : tag = qTag := by
          have : φ.encode[0]'(List.length_pos_of_ne_nil hne) = qTag := by simp [henc]
          rw [htag, this]
        subst tag
        let code := (MSO2Formula.toMsoFormula ctx' ψ).encodeBody
        let preF1 := preF ++ [qTag, qNm]
        have hsplitF : preF ++ φ.encode ++ sufF = preF1 ++ ψ.encode ++ sufF := by
          rw [henc]; simp [preF1, List.append_assoc]
        have hget1 : (preF ++ φ.encode ++ sufF)[preF.length + 1]'(by rw [henc]; simp) = qNm := by
          rw [getElem_mid (pre := preF) (mid := φ.encode) (suf := sufF) (i := 1) (by rw [henc]; simp)]
          simp [henc]
        have hstk_split : Assn.block (pStk + 2 * stk.length) (2 * extraStk) =
            Assn.block (pStk + 2 * stk.length) 2 *
            Assn.block (pStk + 2 * (stk.length + 1)) (2 * (extraStk - 1)) := by
          rw [show 2 * extraStk = 2 + 2 * (extraStk - 1) by wr_omega, Assn.block_add,
            show pStk + 2 * stk.length + 2 = pStk + 2 * (stk.length + 1) by wr_omega]
        have hlt1 : preF.length + 1 < (preF ++ φ.encode ++ sufF).length := by
          rw [henc]; simp
        sep_step; sep_step; sep_step
        sep_apply (show Assn.block (pBuf + preBuf.length) ((MSO2Formula.toMsoFormula ctx φ).encodeBody.length + rBuf) =
            Assn.block (pBuf + preBuf.length) (((qTag + 1) :: code).length + rBuf) by rw [hcode])
        sep_apply (block_split_1 (pBuf + preBuf.length) (((qTag + 1) :: code).length + rBuf) (by simp; wr_omega))
        sep_apply hstk_split
        sep_apply (block_two_pts_c (pStk + 2 * stk.length))
        sep_step; sep_step -- reassoc + nm := mem[pF + fPos + 1]
        rw [hget1] at hnm
        subst nm
        iterate 8 sep_step -- 4 stores (reassoc + store each)
        sep_apply (show Assn.list pBuf preBuf * ((pBuf + preBuf.length) ↦ qTag + 1) =
            Assn.list pBuf (preBuf ++ [qTag + 1]) from list_append_one pBuf preBuf (qTag + 1))
        sep_apply (show Assn.block (pBuf + preBuf.length + 1) (((qTag + 1) :: code).length + rBuf - 1) =
            Assn.block (pBuf + (preBuf ++ [qTag + 1]).length) (code.length + rBuf) by
          simp only [List.length_append, List.length_cons, List.length_nil]; congr 1; wr_omega)
        sep_apply (show Assn.list pStk (encodeVarStk stk) *
            ((pStk + 2 * stk.length) ↦ qTag - 9) * ((pStk + 2 * stk.length + 1) ↦ qNm) =
            Assn.list pStk (encodeVarStk ((qTag - 9, qNm) :: stk)) by
          rw [encodeVarStk_cons, Assn.list_append, encodeVarStk_length,
            Assn.list_cons, Assn.list_cons, Assn.list_nil, mul_one, mul_assoc])
        sep_apply (show Assn.list pF (preF ++ φ.encode ++ sufF) =
            Assn.list pF (preF1 ++ ψ.encode ++ sufF) by rw [hsplitF])
        sep_apply (show (pFCur ↦ preF.length + 2) = (pFCur ↦ preF1.length) by simp [preF1])
        have hlen1 : (preF1 ++ ψ.encode ++ sufF).length + 16 < 2 ^ ws := by rwa [← hsplitF]
        have hstk1 : pStk + 2 * (((qTag - 9, qNm) :: stk).length + (extraStk - 1)) + 16 < 2 ^ ws := by
          simp; wr_omega
        have hmisc1 : 2 ^ numColors + numColors + (((qTag - 9, qNm) :: stk).length + (extraStk - 1)) + 32 < 2 ^ ws := by
          simp; wr_omega
        have hbuf1 : pBuf + (preBuf ++ [qTag + 1]).length + code.length + rBuf + 16 < 2 ^ ws := by
          rw [hcode] at hbuf_w
          dsimp only [code]; simp only [List.length_append, List.length_cons, List.length_nil] at hbuf_w ⊢; wr_omega
        have hlen_p1 : (preBuf ++ [qTag + 1]).length = preBuf.length + 1 := by simp
        have hstk_len : ((qTag - 9, qNm) :: stk).length = stk.length + 1 := rfl
        have hnm_w : qNm < 2 ^ ws := hwords_1 qNm (by rw [henc]; simp)
        have hcost' : emitMsoCost numColors stk.length φ =
            emitMsoCost numColors ((qTag - 9, qNm) :: stk).length ψ + 140 := hcost
        sep_step from ⟨numColors, nv', ne', nV', nE', ctx', ψ, preF1, sufF, preBuf ++ [qTag + 1],
          (qTag - 9, qNm) :: stk, extraStk - 1, rBuf⟩
        sep_apply (show Assn.list pStk (encodeVarStk ((qTag - 9, qNm) :: stk)) =
            Assn.list pStk (encodeVarStk stk) * Assn.list (pStk + 2 * stk.length) [qTag - 9, qNm] by
          rw [encodeVarStk_cons, Assn.list_append, encodeVarStk_length])
        sep_apply (Assn.list_le_block (a := pStk + 2 * stk.length) (l := [qTag - 9, qNm]) (n := 2) rfl)
        sep_apply hstk_split.symm
        sep_apply (show Assn.list pF (preF1 ++ ψ.encode ++ sufF) =
            Assn.list pF (preF ++ φ.encode ++ sufF) by rw [hsplitF])
        sep_apply (show (pFCur ↦ preF1.length + ψ.encode.length) =
            (pFCur ↦ preF.length + φ.encode.length) by
          congr 1; rw [henc]; simp [preF1]; wr_omega)
        sep_apply (show Assn.list pBuf ((preBuf ++ [qTag + 1]) ++ code) =
            Assn.list pBuf (preBuf ++ (MSO2Formula.toMsoFormula ctx φ).encodeBody) by
          rw [hcode]; dsimp only [code]; simp only [List.append_assoc, List.cons_append, List.nil_append])
        have hblen : ((preBuf ++ [qTag + 1]) ++ code).length =
            (preBuf ++ (MSO2Formula.toMsoFormula ctx φ).encodeBody).length := by
          rw [hcode]; dsimp only [code]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hpos_final : pos = preBuf.length + (MSO2Formula.toMsoFormula ctx φ).encodeBody.length := by
          rw [hpos, hcode]; simp; wr_omega
        rw [hblen]
        sep_step

/-- Emits the complete `(φ.toMsoQuery).encode` into `pBuf`, using `pFCur` (1 word) and `pStk`
(`2 * (2 + extraStk)` words), returning `(φ.toMsoQuery).encode.length`. -/
wram_def emitMsoQuery (recP : ℕ) (pF, pFCur, pBuf, pStk, pow2C) {
  mem[pFCur] := 0
  mem[pStk] := 4
  mem[pStk + 1] := 0
  mem[pStk + 2] := 0
  mem[pStk + 3] := 0
  mem[pBuf] := pow2C
  mem[pBuf + 1] := 1
  mem[pBuf + 2] := 0
  mem[pBuf + 3] := 0
  mem[pBuf + 4] := 1
  mem[pBuf + 5] := 0
  mem[pBuf + 6] := 10
  mem[pBuf + 7] := 9
  mem[pBuf + 8] := 9
  mem[pBuf + 9] := 5
  mem[pBuf + 10] := 0
  mem[pBuf + 11] := 0
  mem[pBuf + 12] := 8
  mem[pBuf + 13] := 10
  mem[pBuf + 14] := 8
  mem[pBuf + 15] := 8
  mem[pBuf + 16] := 9
  mem[pBuf + 17] := 8
  mem[pBuf + 18] := 8
  mem[pBuf + 19] := 5
  mem[pBuf + 20] := 0
  mem[pBuf + 21] := 0
  mem[pBuf + 22] := 8
  mem[pBuf + 23] := 0
  mem[pBuf + 24] := 0
  mem[pBuf + 25] := 1
  pos := recP(pF, pFCur, pBuf, 26, pStk, 2, pow2C)
  return pos
}

def emitMsoQuerySpec (ws : ℕ) : Spec (Σ numColors : ℕ, MSO2Formula numColors × ℕ × ℕ) where
  pre := fun ⟨numColors, φ, extraStk, rBuf⟩ args =>
    ⨆ (pF : ℕ) (pFCur : ℕ) (pBuf : ℕ) (pStk : ℕ),
      ⌜args = [pF, pFCur, pBuf, pStk, 2 ^ numColors] ∧
        φ.msoMaxDepth ≤ extraStk ∧
        pBuf + (φ.toMsoQuery).encode.length + rBuf + 16 < 2 ^ ws ∧
        pStk + 2 * (2 + extraStk) + 16 < 2 ^ ws ∧
        2 ^ numColors + numColors + (2 + extraStk) + 32 < 2 ^ ws ∧
        φ.encode.length + 16 < 2 ^ ws⌝ *
      Assn.list pF φ.encode *
      Assn.free pFCur 1 *
      Assn.free pBuf ((φ.toMsoQuery).encode.length + rBuf) *
      Assn.free pStk (2 * (2 + extraStk))
  post := fun ⟨numColors, φ, extraStk, rBuf⟩ args lenOut =>
    ⨆ (pF : ℕ) (pFCur : ℕ) (pBuf : ℕ) (pStk : ℕ),
      ⌜args = [pF, pFCur, pBuf, pStk, 2 ^ numColors] ∧
        lenOut = (φ.toMsoQuery).encode.length⌝ *
      Assn.list pF φ.encode *
      Assn.block pFCur 1 *
      Assn.list pBuf (φ.toMsoQuery).encode *
      Assn.block (pBuf + (φ.toMsoQuery).encode.length) rBuf *
      Assn.block pStk (2 * (2 + extraStk))

theorem emitMsoQuery_meets {ws : ℕ} {prog : Program} {f recP : ℕ}
    (hp_proc : prog.procs[f]? = some (emitMsoQuery recP))
    (hrec : Meets ws prog recP ((emitMsoRecSpec ws).withCost fun d _ =>
      emitMsoCost d.numColors d.stk.length d.φ + 40)) :
    Meets ws prog f ((emitMsoQuerySpec ws).withCost fun ⟨numColors, φ, _, _⟩ _ =>
      emitMsoCost numColors 2 φ + 400) := by
  sep_enter ⟨numColors, φ, extraStk, rBuf⟩ with hdep hbuf_w hstk_w hmisc_w hflen
  sep_words
  let ctx₀ : VarCtx 1 0 1 0 :=
    { vName := fun _ => 0, eName := Fin.elim0, vsName := fun _ => none, esName := Fin.elim0 }
  wr_set body := (MSO2Formula.toMsoFormula ctx₀ φ).encodeBody
  have hq_eq : (φ.toMsoQuery).encode = msoQueryPrefix numColors ++ body := rfl
  have hq_len : (φ.toMsoQuery).encode.length = 26 + body.length := by
    rw [hq_eq, List.length_append]; rfl
  have hcur_eq : Assn.free pFCur 1 = (pFCur ↦ 0) := by
    simp [Assn.free, Assn.list_cons, Assn.list_nil]
  have hstk_split : Assn.free pStk (2 * (2 + extraStk)) =
      Assn.list pStk [0, 0, 0, 0] * Assn.free (pStk + 4) (2 * extraStk) := by
    rw [show 2 * (2 + extraStk) = 4 + 2 * extraStk by wr_omega, Assn.free_add]
    rfl
  have hbuf_split : Assn.free pBuf ((φ.toMsoQuery).encode.length + rBuf) =
      Assn.list pBuf [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] *
      Assn.free (pBuf + 26) (body.length + rBuf) := by
    rw [show (φ.toMsoQuery).encode.length + rBuf = 26 + (body.length + rBuf) by wr_omega,
      Assn.free_add]
    rfl
  sep_apply hcur_eq
  sep_apply hstk_split
  sep_apply hbuf_split
  sep_apply (free_le_block_c (pStk + 4) (2 * extraStk))
  sep_apply (free_le_block_c (pBuf + 26) (body.length + rBuf))
  sep_step -- mem[pFCur] := 0
  -- 4 stack init stores
  sep_step; simp only [List.set_cons_zero]
  sep_step; simp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; simp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; simp only [List.set_cons_succ, List.set_cons_zero]
  -- 26 header stores
  sep_step; simp only [List.set_cons_zero]
  iterate 25 (sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  sep_apply (show (pFCur ↦ 0) = (pFCur ↦ ([] : List ℕ).length) from rfl)
  sep_apply (show Assn.list pStk [4, 0, 0, 0] = Assn.list pStk (encodeVarStk [(0, 0), (4, 0)]) from rfl)
  sep_apply (show Assn.block (pStk + 4) (2 * extraStk) =
      Assn.block (pStk + 2 * [(0, 0), (4, 0)].length) (2 * extraStk) from rfl)
  sep_apply (show Assn.list pBuf
      [2 ^ numColors, 1, 0, 0, 1, 0, 10, 9, 9, 5, 0, 0, 8, 10, 8, 8, 9, 8, 8, 5, 0, 0, 8, 0, 0, 1] =
      Assn.list pBuf (msoQueryPrefix numColors) from rfl)
  sep_apply (show Assn.block (pBuf + 26) (body.length + rBuf) =
      Assn.block (pBuf + (msoQueryPrefix numColors).length)
        ((MSO2Formula.toMsoFormula ctx₀ φ).encodeBody.length + rBuf) from rfl)
  sep_apply (show Assn.list pF φ.encode = Assn.list pF ([] ++ φ.encode ++ []) by simp)
  have hmatch0 : CtxMatchesStk ctx₀ [(0, 0), (4, 0)] := ctxMatchesStk_init
  have hmlen : (msoQueryPrefix numColors).length = 26 := rfl
  have hbuf_q : pBuf + (msoQueryPrefix numColors).length +
      (MSO2Formula.toMsoFormula ctx₀ φ).encodeBody.length + rBuf + 16 < 2 ^ ws := by
    change pBuf + 26 + body.length + rBuf + 16 < 2 ^ ws; wr_omega
  sep_step from ⟨numColors, 1, 0, 1, 0, ctx₀, φ, [], [], msoQueryPrefix numColors,
    [(0, 0), (4, 0)], extraStk, rBuf⟩
  sep_apply (show Assn.list pF ([] ++ φ.encode ++ []) = Assn.list pF φ.encode by simp)
  sep_apply (show (pFCur ↦ ([] : List ℕ).length + φ.encode.length) ≤ Assn.block pFCur 1 by
    rw [block_one_pts_c]; exact le_iSup (fun v => (pFCur ↦ v)) _)
  sep_apply (show Assn.list pStk (encodeVarStk [(0, 0), (4, 0)]) *
      Assn.block (pStk + 2 * 2) (2 * extraStk) ≤ Assn.block pStk (2 * (2 + extraStk)) by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.list_le_block (n := 4) rfl) le_rfl) (le_of_eq ?_)
    rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show Assn.list pBuf (msoQueryPrefix numColors ++ body) =
      Assn.list pBuf (φ.toMsoQuery).encode from rfl)
  sep_apply (show Assn.block (pBuf + (msoQueryPrefix numColors ++ body).length) rBuf =
      Assn.block (pBuf + (φ.toMsoQuery).encode.length) rBuf from rfl)
  have hpos_eq : pos = (φ.toMsoQuery).encode.length := by
    rw [hpos, hq_len]; exact congrArg (· + body.length) hmlen
  have hcost_eq : emitMsoCost numColors [(0, 0), (4, 0)].length φ = emitMsoCost numColors 2 φ := rfl
  rw [hcost_eq]
  sep_step -- return pos

end EmitFormula

/-! ## Section 5: Top-Level `compileWitnessDTA` and `dtaCompileMod` -/

section WramCompileWitnessDTA

/-- Scratch words reserved for translating `φ.encode` into `(φ.toMsoQuery).encode`. -/
def compileWitEmitWords (numColors lenF : ℕ) : ℕ :=
  1 + 2 * (2 + lenF) + (26 + lenF * (7 * 2 ^ numColors + 2))

/-- Total bump-heap words required by `compileWitnessDTA` on `(ℓ, numColors, φ)`. -/
def compileWitHeapNeed (ℓ numColors : ℕ) (φ : MSO2Formula numColors) : ℕ :=
  compileWitEmitWords numColors φ.encode.length +
    1 + runtimeCompileMem ℓ φ.toMsoQuery +
    dtaTableWords (treeAlphabetSize ℓ (2 ^ numColors) 1) 1 (witnessDTA ℓ numColors φ).numStates

/-- Extra word-size headroom required by `compileWitnessDTA`. -/
def compileWitWsNeed (ℓ numColors : ℕ) (φ : MSO2Formula numColors) : ℕ :=
  treeAlphabetSize ℓ (2 ^ numColors) 1 + 3 ^ (ℓ + 1) + 2 ^ numColors + numColors +
    φ.encode.length + 256

/-- Total step-cost bound for `compileWitnessDTA`. -/
def compileWitTimeNeed (_Tfill Tcopy : ℕ → ℕ) (ℓ numColors : ℕ) (φ : MSO2Formula numColors) : ℕ :=
  let A := witnessDTA ℓ numColors φ
  let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
  (40 * numColors + 30) +
    (emitMsoCost numColors 2 φ + 400) +
    runtimeCompileCost ℓ φ.toMsoQuery +
    Tcopy A.numStates +
    Tcopy (σ * 2 * A.numStates * A.numStates) +
    300

/-- Runtime compiler from `φ.encode` (`MSO2Formula numColors`) to the flat DTA tables of
`witnessDTA ℓ numColors φ`, delegating RPN/DTA compilation to `Mso.bagQueryCompileDta`. -/
wram_def compileWitnessDTA (powP emitQP compDtaP copyP : ℕ)
    (pF, lenF, pOut, ell, numColors, hp) {
  pow2C := powP(2, numColors)
  stkWords := 2 * (2 + lenF)
  bufCap := 26 + lenF * (7 * pow2C + 2)
  pFCur := hp
  pStk := hp + 1
  pBuf := pStk + stkWords
  msoLen := emitQP(pF, pFCur, pBuf, pStk, pow2C)
  hpComp := pBuf + bufCap
  resAddr := compDtaP(ell, pBuf, msoLen, hpComp)
  Q := mem[resAddr]
  initQ := mem[resAddr + 1]
  deltaLen := mem[resAddr + 3]
  tblPtr := mem[resAddr + 4]
  endArena := mem[resAddr + 5]
  pAccOut := endArena
  pDelOut := endArena + Q
  _r := copyP(tblPtr + deltaLen, pAccOut, Q)
  _r := copyP(tblPtr, pDelOut, deltaLen)
  mem[pOut] := Q
  mem[pOut + 1] := initQ
  mem[pOut + 2] := pAccOut
  mem[pOut + 3] := pDelOut
  hp2 := pDelOut + deltaLen
  return hp2
}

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
        hp2 ≤ hp + compileWitHeapNeed ℓ numColors φ⌝ *
      Assn.list pF φ.encode *
      Assn.list pOut [A.numStates, A.init.1, pAccOut, pAccOut + A.numStates] *
      Assn.block hp (pAccOut - hp) *
      Assn.list pAccOut (acceptTableList A) *
      Assn.list (pAccOut + A.numStates) (encodeWitDelta A) *
      Assn.free hp2 ((hp + compileWitHeapNeed ℓ numColors φ - hp2) + r)

private lemma block_four_pts_c (p : ℕ) :
    Assn.block p 4 = ⨆ a : ℕ, ⨆ b : ℕ, ⨆ c : ℕ, ⨆ d : ℕ,
      (p ↦ a) * ((p + 1) ↦ b) * ((p + 2) ↦ c) * ((p + 3) ↦ d) := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, Assn.block_add, block_two_pts_c, block_two_pts_c]
  simp only [Assn.iSup_mul, Assn.mul_iSup, Nat.add_assoc, mul_assoc]
  apply le_antisymm
  · refine iSup_le fun c => iSup_le fun d => iSup_le fun a => iSup_le fun b => ?_
    exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le c (le_iSup_of_le d (le_of_eq (by ac_rfl)))))
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun c => iSup_le fun d => ?_
    exact le_iSup_of_le c (le_iSup_of_le d (le_iSup_of_le a (le_iSup_of_le b (le_of_eq (by ac_rfl)))))

private lemma collapse_compile_blocks
    {hp stkW bufCap hdr tblPtr deltaLen Q deadAfter bump : ℕ}
    {msoEnc res6 delL accL : List ℕ}
    (hres : res6.length = 6)
    (hdel : delL.length = deltaLen)
    (hacc : accL.length = Q)
    (hmso : msoEnc.length ≤ bufCap)
    (htbl_lo : hp + (1 + stkW + bufCap) + 1 + hdr + 6 ≤ tblPtr)
    (htbl_hi : tblPtr + (deltaLen + Q) + deadAfter = hp + (1 + stkW + bufCap) + 1 + hdr + 6 + bump) :
    let hpComp := hp + (1 + stkW + bufCap)
    let endArena := hpComp + 1 + hdr + 6 + bump
    Assn.block hp 1 *
      Assn.block (hp + 1) stkW *
      Assn.list (hp + 1 + stkW) msoEnc *
      Assn.block (hp + 1 + stkW + msoEnc.length) (bufCap - msoEnc.length) *
      Assn.free hpComp 1 *
      Assn.block (hpComp + 1) hdr *
      Assn.list (hpComp + 1 + hdr) res6 *
      Assn.block (hpComp + 1 + hdr + 6) (tblPtr - (hpComp + 1 + hdr + 6)) *
      Assn.list tblPtr delL *
      Assn.list (tblPtr + deltaLen) accL *
      Assn.block (tblPtr + deltaLen + Q) deadAfter ≤
      Assn.block hp (endArena - hp) := by
  intro hpComp endArena
  have hb_buf : Assn.list (hp + 1 + stkW) msoEnc *
      Assn.block (hp + 1 + stkW + msoEnc.length) (bufCap - msoEnc.length) ≤
      Assn.block (hp + 1 + stkW) bufCap := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl) (le_of_eq ?_)
    rw [← Assn.block_add, Nat.add_sub_of_le hmso]
  have hb_emit : Assn.block hp 1 * Assn.block (hp + 1) stkW * Assn.block (hp + 1 + stkW) bufCap =
      Assn.block hp (1 + stkW + bufCap) := by
    rw [← Assn.block_add, show hp + 1 + stkW = hp + (1 + stkW) by wr_omega, ← Assn.block_add]
  have hb_res : Assn.free hpComp 1 * Assn.block (hpComp + 1) hdr *
      Assn.list (hpComp + 1 + hdr) res6 ≤ Assn.block hpComp (1 + hdr + 6) := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (free_le_block_c hpComp 1) le_rfl)
      (Assn.list_le_block hres)) (le_of_eq ?_)
    rw [← Assn.block_add, show hpComp + 1 + hdr = hpComp + (1 + hdr) by wr_omega, ← Assn.block_add]
  have hb_arena : Assn.block (hpComp + 1 + hdr + 6) (tblPtr - (hpComp + 1 + hdr + 6)) *
      Assn.list tblPtr delL * Assn.list (tblPtr + deltaLen) accL *
      Assn.block (tblPtr + deltaLen + Q) deadAfter ≤
      Assn.block (hpComp + 1 + hdr + 6) bump := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
      (Assn.list_le_block hdel)) (Assn.list_le_block hacc)) le_rfl) (le_of_eq ?_)
    have h1 : Assn.block (hpComp + 1 + hdr + 6) (tblPtr - (hpComp + 1 + hdr + 6)) *
        Assn.block tblPtr deltaLen =
        Assn.block (hpComp + 1 + hdr + 6) (tblPtr - (hpComp + 1 + hdr + 6) + deltaLen) := by
      rw [Assn.block_add, Nat.add_sub_of_le (by wr_omega)]
    have h2 : Assn.block (hpComp + 1 + hdr + 6) (tblPtr - (hpComp + 1 + hdr + 6) + deltaLen) *
        Assn.block (tblPtr + deltaLen) Q =
        Assn.block (hpComp + 1 + hdr + 6) (tblPtr - (hpComp + 1 + hdr + 6) + deltaLen + Q) := by
      conv_rhs => rw [Assn.block_add]
      congr 2; wr_omega
    have h3 : Assn.block (hpComp + 1 + hdr + 6) (tblPtr - (hpComp + 1 + hdr + 6) + deltaLen + Q) *
        Assn.block (tblPtr + deltaLen + Q) deadAfter =
        Assn.block (hpComp + 1 + hdr + 6) (tblPtr - (hpComp + 1 + hdr + 6) + deltaLen + Q + deadAfter) := by
      conv_rhs => rw [Assn.block_add]
      congr 2; wr_omega
    rw [h1, h2, h3]
    congr 1; wr_omega
  have h1 : Assn.block hp 1 * Assn.block (hp + 1) stkW *
      Assn.list (hp + 1 + stkW) msoEnc *
      Assn.block (hp + 1 + stkW + msoEnc.length) (bufCap - msoEnc.length) *
      Assn.free hpComp 1 * Assn.block (hpComp + 1) hdr * Assn.list (hpComp + 1 + hdr) res6 *
      Assn.block (hpComp + 1 + hdr + 6) (tblPtr - (hpComp + 1 + hdr + 6)) *
      Assn.list tblPtr delL * Assn.list (tblPtr + deltaLen) accL *
      Assn.block (tblPtr + deltaLen + Q) deadAfter =
      (Assn.block hp 1 * Assn.block (hp + 1) stkW *
        (Assn.list (hp + 1 + stkW) msoEnc *
         Assn.block (hp + 1 + stkW + msoEnc.length) (bufCap - msoEnc.length))) *
      (Assn.free hpComp 1 * Assn.block (hpComp + 1) hdr * Assn.list (hpComp + 1 + hdr) res6) *
      (Assn.block (hpComp + 1 + hdr + 6) (tblPtr - (hpComp + 1 + hdr + 6)) *
        Assn.list tblPtr delL * Assn.list (tblPtr + deltaLen) accL *
        Assn.block (tblPtr + deltaLen + Q) deadAfter) := by ac_rfl
  rw [h1]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le le_rfl hb_buf) hb_res) hb_arena) (le_of_eq ?_)
  rw [hb_emit, ← Assn.block_add,
    show hpComp + 1 + hdr + 6 = hp + (1 + stkW + bufCap + (1 + hdr + 6)) by dsimp only [hpComp]; wr_omega,
    ← Assn.block_add]
  congr 1; dsimp only [endArena, hpComp]; wr_omega

set_option maxHeartbeats 800000 in
theorem compileWitnessDTA_meets {ws : ℕ} {prog : Program} {f powP emitQP compDtaP copyP : ℕ}
    {Tfill Tcopy : ℕ → ℕ}
    (hp_proc : prog.procs[f]? = some (compileWitnessDTA powP emitQP compDtaP copyP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, exp) _ => 40 * exp + 30))
    (hemitQ : Meets ws prog emitQP ((emitMsoQuerySpec ws).withCost fun ⟨numColors, φ, _, _⟩ _ =>
      emitMsoCost numColors 2 φ + 400))
    (hcomp : Meets ws prog compDtaP (bagQueryCompileDtaSpec ws))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Tcopy x.1.length)) :
    Meets ws prog f ((compileWitnessDTASpec ws).withCost fun ⟨numColors, ℓ, φ, _⟩ _ =>
      compileWitTimeNeed Tfill Tcopy ℓ numColors φ) := by
  sep_enter ⟨numColors, ℓ, φ, r⟩ with hws hpO_w hflen
  sep_words
  let pow2C := 2 ^ numColors
  let ψ := φ.toMsoQuery
  let A := witnessDTA ℓ numColors φ
  let σ := treeAlphabetSize ℓ pow2C 1
  let stkW := 2 * (2 + φ.encode.length)
  let bufCap := 26 + φ.encode.length * (7 * pow2C + 2)
  let emitW := compileWitEmitWords numColors φ.encode.length
  let compMem := runtimeCompileMem ℓ ψ
  let tabW := dtaTableWords σ 1 A.numStates
  let hdr0 := runtimeCompileHdr ℓ pow2C 1 1 0 ψ.encodeBody.length
  let ac0 := runtimeArenaCap ℓ ψ
  have hemitW_eq : emitW = 1 + stkW + bufCap := rfl
  have hheap_eq : compileWitHeapNeed ℓ numColors φ = emitW + 1 + compMem + tabW := rfl
  have hws_eq : compileWitWsNeed ℓ numColors φ =
      σ + 3 ^ (ℓ + 1) + pow2C + numColors + φ.encode.length + 256 := rfl
  have hcompMem_orig : compMem = runtimeCompileMem ℓ ψ := rfl
  have hhdr_orig : runtimeCompileHdr ℓ pow2C 1 1 0 ψ.encodeBody.length = hdr0 := rfl
  have hac_orig : runtimeArenaCap ℓ ψ = ac0 := rfl
  have hA_orig : witnessDTA ℓ numColors φ = A := rfl
  have hσ_orig : treeAlphabetSize ℓ pow2C 1 = σ := rfl
  have htab_orig : dtaTableWords σ 1 A.numStates = tabW := rfl
  have hcompMem_def : compMem = hdr0 + 6 + ac0 := rfl
  have hmso_le : ψ.encode.length ≤ bufCap := toMsoQuery_encode_length_le φ
  have hdep_le : φ.msoMaxDepth ≤ φ.encode.length := msoMaxDepth_le_encode_length φ
  have hlen_pos : 1 ≤ φ.encode.length := List.length_pos_of_ne_nil (mso_encode_ne_nil φ)
  have h7p_le : 7 * pow2C + 2 ≤ φ.encode.length * (7 * pow2C + 2) :=
    Nat.le_mul_of_pos_left _ hlen_pos
  have hA_eq : queryDTA ℓ ψ = A := rfl
  have htot_eq : 2 ^ (1 + 0) * A.numStates * A.numStates = 2 * A.numStates * A.numStates := by
    simp
  have hdel_eq : σ * (2 ^ (1 + 0) * A.numStates * A.numStates) = σ * 2 * A.numStates * A.numStates := by
    ring
  have htab_eq : tabW = A.numStates + σ * (2 ^ (1 + 0) * A.numStates * A.numStates) := by
    dsimp only [tabW, dtaTableWords]; rw [htot_eq]; ring
  have hacc_len : (acceptTableList A).length = A.numStates := by simp [acceptTableList]
  have hdel_len : (deltaTableList A).length = σ * (2 ^ (1 + 0) * A.numStates * A.numStates) := by
    rw [length_deltaTableList]
  have hdel_eq_enc : deltaTableList A = encodeWitDelta A := deltaTableList_eq_encodeWitDelta A
  let compCost := runtimeCompileCost ℓ ψ
  have hcost_orig : runtimeCompileCost ℓ ψ = compCost := rfl
  have htime_eq : compileWitTimeNeed Tfill Tcopy ℓ numColors φ =
      (40 * numColors + 30) + (emitMsoCost numColors 2 φ + 400) +
      compCost + Tcopy A.numStates + Tcopy (σ * 2 * A.numStates * A.numStates) + 300 := rfl
  have hmul_le_emit : φ.encode.length * (7 * pow2C + 2) ≤ emitW := by
    dsimp only [emitW, compileWitEmitWords, pow2C]; wr_omega
  let rBuf := bufCap - ψ.encode.length
  have hbuf_eq : ψ.encode.length + rBuf = bufCap := Nat.add_sub_of_le hmso_le
  clear_value hdr0 ac0 compMem tabW σ A compCost
  have hws' : hp + (emitW + 1 + compMem + tabW) + r +
      (σ + 3 ^ (ℓ + 1) + pow2C + numColors + φ.encode.length + 256) < 2 ^ ws := by
    rwa [hheap_eq, hws_eq] at hws
  have h256 : 256 < 2 ^ ws :=
    lt_of_le_of_lt (le_trans (Nat.le_add_left 256 _) (Nat.le_add_left _ _)) hws'
  have hpow2C_ws : pow2C + numColors + 16 < 2 ^ ws := by
    have h1 : pow2C + numColors + 16 ≤ σ + 3 ^ (ℓ + 1) + pow2C + numColors + φ.encode.length + 256 := by
      generalize pow2C = p2; generalize 3 ^ (ℓ + 1) = p3; omega
    exact lt_of_le_of_lt (le_trans h1 (Nat.le_add_left _ _)) hws'
  have hmisc_q : 2 ^ numColors + numColors + (2 + φ.encode.length) + 32 < 2 ^ ws := by
    have h1 : pow2C + numColors + (2 + φ.encode.length) + 32 ≤
        σ + 3 ^ (ℓ + 1) + pow2C + numColors + φ.encode.length + 256 := by
      generalize pow2C = p2; generalize 3 ^ (ℓ + 1) = p3; omega
    exact lt_of_le_of_lt (le_trans h1 (Nat.le_add_left _ _)) hws'
  have hmul_ws : φ.encode.length * (7 * pow2C + 2) < 2 ^ ws := by
    have h1 : emitW ≤ hp + (emitW + 1 + compMem + tabW) + r +
        (σ + 3 ^ (ℓ + 1) + pow2C + numColors + φ.encode.length + 256) := by
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans ?_ (Nat.le_add_left _ _)
      exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    exact lt_of_le_of_lt (le_trans hmul_le_emit h1) hws'
  have h7p_ws : 7 * pow2C + 2 < 2 ^ ws := lt_of_le_of_lt h7p_le hmul_ws
  have hbufCap_ws : 26 + φ.encode.length * (7 * 2 ^ numColors + 2) < 2 ^ ws := by
    have : bufCap ≤ emitW := by dsimp only [bufCap, emitW, compileWitEmitWords, pow2C]; wr_omega
    change bufCap < 2 ^ ws; wr_omega
  have hsplit_hp : Assn.free hp (compileWitHeapNeed ℓ numColors φ + r) =
      Assn.free hp 1 *
      Assn.free (hp + 1) stkW *
      Assn.free (hp + 1 + stkW) (ψ.encode.length + rBuf) *
      Assn.free (hp + emitW) 1 *
      Assn.free (hp + emitW + 1) compMem *
      Assn.free (hp + emitW + 1 + compMem) (tabW + r) := by
    rw [hheap_eq,
      show emitW + 1 + compMem + tabW + r =
        1 + (stkW + (bufCap + (1 + (compMem + (tabW + r))))) by wr_omega,
      Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add]
    have e1 : hp + 1 + stkW + bufCap = hp + emitW := by wr_omega
    rw [e1, ← hbuf_eq]
    simp only [Assn.free, Nat.add_assoc]
    ac_rfl
  sep_apply hsplit_hp
  sep_step from (2, numColors) -- pow2C := powP(2, numColors)
  sep_step; sep_step; sep_step; sep_step; sep_step -- stkWords, bufCap, pFCur, pStk, pBuf
  have hpBuf_eq : pBuf = hp + 1 + stkW := by rw [hpBuf, hstkWords]
  have hpEmit_ws : hp + emitW + 16 < 2 ^ ws := by
    have h2 : hp + emitW + 16 ≤ hp + (emitW + 1 + compMem + tabW) + r +
        (σ + 3 ^ (ℓ + 1) + pow2C + numColors + φ.encode.length + 256) := by
      generalize pow2C = p2; generalize 3 ^ (ℓ + 1) = p3; omega
    exact lt_of_le_of_lt h2 hws'
  have hpBuf_q_ws : pBuf + φ.toMsoQuery.encode.length + rBuf + 16 < 2 ^ ws := by
    have h1 : pBuf + ψ.encode.length + rBuf = hp + emitW := by
      rw [hpBuf_eq, Nat.add_assoc, hbuf_eq, hemitW_eq]; wr_omega
    change pBuf + ψ.encode.length + rBuf + 16 < 2 ^ ws
    rw [h1]; exact hpEmit_ws
  have hpBuf_cap_ws : pBuf + bufCap_1 < 2 ^ ws := by
    rw [hpBuf_eq, hbufCap_1]
    have : hp + 1 + stkW + bufCap = hp + emitW := by rw [hemitW_eq]; wr_omega
    rw [this]; exact lt_of_le_of_lt (by omega) hpEmit_ws
  sep_step from ⟨numColors, φ, φ.encode.length, rBuf⟩ -- emitQP
  sep_step -- hpComp := pBuf + bufCap
  rw [show pBuf + bufCap_1 = hp + emitW by
    rw [hpBuf, hstkWords, hbufCap_1]; dsimp only [emitW, compileWitEmitWords]; wr_omega]
  sep_apply (show Assn.free (hp + emitW + 1) compMem = Assn.free (hp + emitW + 1) (runtimeCompileMem ℓ ψ) by
    rw [hcompMem_orig])
  have hcomp_ws : hp + emitW + 1 + runtimeCompileMem ℓ ψ < 2 ^ ws := by
    rw [← hcompMem_orig]; wr_omega
  have hcomp_s3 : treeAlphabetSize ℓ pow2C 1 + 3 ^ (ℓ + 1) + 16 < 2 ^ ws := by
    rw [hσ_orig]; wr_omega
  sep_step from ⟨ℓ, pow2C, 1, 1, 0, ψ⟩ -- compDtaP
  have hinit_eq : (queryDTA ℓ ψ).init.1 = A.init.1 := by rw [hA_eq]
  simp only [hhdr_orig, hac_orig, hA_eq, hinit_eq, hσ_orig, hcost_orig] at h_1 h_3 h_4 hresAddr ⊢
  subst resAddr
  have hhdr_end : hp + emitW + 1 + hdr0 + 6 + ac0 = hp + emitW + 1 + compMem := by wr_omega
  have hres_w : hp + emitW + 1 + hdr0 + 6 ≤ 2 ^ ws := by wr_omega
  have hinit_lt : A.init.1 < A.numStates := A.init.isLt
  sep_step; sep_step; sep_step; sep_step; sep_step -- load Q, initQ, deltaLen, tblPtr, endArena
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hQ hinitQ hdeltaLen htblPtr_1 hendArena
  subst Q initQ deltaLen tblPtr_1 endArena
  sep_step -- pAccOut := endArena
  sep_step -- pDelOut := endArena + Q
  subst pAccOut pDelOut
  -- Merge unused arena tail with the reserved `tabW + r` tail and split off `Q` and `deltaLen`
  let endA := hp + emitW + 1 + hdr0 + 6 + bump
  let unused := ac0 - bump
  have hmerge_free : Assn.free endA unused * Assn.free (hp + emitW + 1 + compMem) (tabW + r) =
      Assn.list endA (List.replicate A.numStates 0) *
      Assn.list (endA + A.numStates) (List.replicate (σ * (2 ^ (1 + 0) * A.numStates * A.numStates)) 0) *
      Assn.free (endA + tabW) (unused + r) := by
    have hcont : endA + unused = hp + emitW + 1 + compMem := by
      dsimp only [endA, unused]; wr_omega
    rw [← hcont, ← Assn.free_add' endA unused (tabW + r),
      show unused + (tabW + r) = A.numStates + (σ * (2 ^ (1 + 0) * A.numStates * A.numStates) + (unused + r)) by
        wr_omega,
      Assn.free_add, Assn.free_add,
      show endA + A.numStates + σ * (2 ^ (1 + 0) * A.numStates * A.numStates) = endA + tabW by
        rw [htab_eq]; wr_omega]
    simp only [mul_assoc]
  sep_apply hmerge_free
  sep_step from (acceptTableList A, List.replicate A.numStates 0) -- copy acceptTableList
  sep_step from (deltaTableList A, List.replicate (σ * (2 ^ (1 + 0) * A.numStates * A.numStates)) 0) -- copy deltaTableList
  sep_apply (block_four_pts_c pOut)
  sep_step; sep_step; sep_step; sep_step -- write pOut[0..3]
  sep_step -- hp2 := pDelOut + deltaLen
  have hhp2_eq : hp2 = endA + tabW := by
    rw [hhp2, htab_eq]; wr_omega
  have hunused_eq : unused = hp + compileWitHeapNeed ℓ numColors φ - hp2 := by
    rw [hhp2_eq, hheap_eq]; dsimp only [unused, endA]; wr_omega
  rw [show pBuf = hp + 1 + stkW by wr_omega]
  have hcol := collapse_compile_blocks (hp := hp) (stkW := stkW) (bufCap := bufCap)
    (hdr := hdr0)
    (tblPtr := tblPtr) (deltaLen := σ * (2 ^ (1 + 0) * A.numStates * A.numStates))
    (Q := A.numStates) (deadAfter := deadAfter) (bump := bump)
    (msoEnc := ψ.encode)
    (res6 := [A.numStates, A.init.1, 2 ^ (1 + 0) * A.numStates * A.numStates,
              σ * (2 ^ (1 + 0) * A.numStates * A.numStates), tblPtr, endA])
    (delL := deltaTableList A) (accL := acceptTableList A)
    rfl hdel_len hacc_len hmso_le (by wr_omega) (by wr_omega)
  rw [show 1 + stkW + bufCap = emitW from hemitW_eq.symm] at hcol
  sep_apply hcol
  sep_apply (show (pOut ↦ A.numStates) * ((pOut + 1) ↦ A.init.1) *
      ((pOut + 2) ↦ endA) * ((pOut + 3) ↦ endA + A.numStates) =
      Assn.list pOut [A.numStates, A.init.1, endA, endA + A.numStates] by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, mul_assoc])
  sep_apply (show Assn.list (endA + A.numStates) (deltaTableList A) =
      Assn.list (endA + A.numStates) (encodeWitDelta A) by rw [hdel_eq_enc])
  sep_apply (show Assn.free (endA + tabW) (unused + r) =
      Assn.free hp2 ((hp + compileWitHeapNeed ℓ numColors φ - hp2) + r) by
    rw [← hhp2_eq, hunused_eq])
  have hcopy_eq : Tcopy (deltaTableList A).length = Tcopy (σ * 2 * A.numStates * A.numStates) := by
    rw [hdel_len, hdel_eq]
  have hcopy_acc : Tcopy (acceptTableList A).length = Tcopy A.numStates := by
    rw [hacc_len]
  have hhp2_orig : hp2 = endA + dtaTableWords (treeAlphabetSize ℓ (2 ^ numColors) 1) 1
      (witnessDTA ℓ numColors φ).numStates := by
    rw [hhp2_eq, ← htab_orig, ← hA_orig, ← hσ_orig]
  rw [htime_eq, hcopy_eq, hcopy_acc, ← hA_orig, ← hσ_orig]
  sep_step -- return hp2

/-- Complete deterministic, parameter-free Word-RAM module for the runtime MSO₂-to-`witnessDTA`
compiler, reusing `Mso.rpnCompileMod`, `Mso.dtaCompileMod`, and `Mso.bagQueryCompileDta`. -/
def dtaCompileMod : Module String :=
  ⟨[
    ("fill", fun _ => fill),
    ("copy", fun _ => copy),
    ("dtaPow", fun _ => dtaPow),
    ("emitMsoLookup", fun _ => emitMsoLookup),
    ("emitMsoCol", fun idx => emitMsoCol (idx "dtaPow")),
    ("emitMsoBinAtom", fun idx => emitMsoBinAtom (idx "emitMsoLookup")),
    ("emitMsoAtom", fun idx => emitMsoAtom (idx "emitMsoLookup") (idx "emitMsoCol") (idx "emitMsoBinAtom")),
    ("emitMsoRec", fun idx => emitMsoRec (idx "emitMsoRec") (idx "emitMsoAtom")),
    ("emitMsoQuery", fun idx => emitMsoQuery (idx "emitMsoRec"))
  ] ++ Mso.rpnCompileMod.procs ++ Mso.dtaCompileMod.procs ++ [
    ("bagQueryCompileDta", fun idx =>
      Mso.bagQueryCompileDta (idx "pow3Proc") (idx "formulaToRpn") (idx "evalRpnWram")),
    ("compileWitnessDTA", fun idx =>
      compileWitnessDTA (idx "dtaPow") (idx "emitMsoQuery")
        (idx "bagQueryCompileDta") (idx "copy"))
  ]⟩

theorem dtaCompileMod_noRand : dtaCompileMod.NoRand := by
  have hPre : (⟨[
    ("fill", fun _ => fill),
    ("copy", fun _ => copy),
    ("dtaPow", fun _ => dtaPow),
    ("emitMsoLookup", fun _ => emitMsoLookup),
    ("emitMsoCol", fun idx => emitMsoCol (idx "dtaPow")),
    ("emitMsoBinAtom", fun idx => emitMsoBinAtom (idx "emitMsoLookup")),
    ("emitMsoAtom", fun idx => emitMsoAtom (idx "emitMsoLookup") (idx "emitMsoCol") (idx "emitMsoBinAtom")),
    ("emitMsoRec", fun idx => emitMsoRec (idx "emitMsoRec") (idx "emitMsoAtom")),
    ("emitMsoQuery", fun idx => emitMsoQuery (idx "emitMsoRec"))
  ]⟩ : Module String).NoRand := by wram_no_rand
  have hPost : (⟨[
    ("bagQueryCompileDta", fun idx =>
      Mso.bagQueryCompileDta (idx "pow3Proc") (idx "formulaToRpn") (idx "evalRpnWram")),
    ("compileWitnessDTA", fun idx =>
      compileWitnessDTA (idx "dtaPow") (idx "emitMsoQuery")
        (idx "bagQueryCompileDta") (idx "copy"))
  ]⟩ : Module String).NoRand := by wram_no_rand
  intro e he idx
  simp only [dtaCompileMod, List.mem_append] at he
  rcases he with ((h | h) | h) | h
  · exact hPre e h idx
  · exact Mso.rpnCompileMod_noRand e h idx
  · exact Mso.dtaCompileMod_noRand e h idx
  · exact hPost e h idx

end WramCompileWitnessDTA

end MinorDecomp.Dyn
