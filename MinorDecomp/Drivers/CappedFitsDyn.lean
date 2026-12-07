/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Dyn.Contract
import MinorDecomp.Folio.FolioApexCodeEval
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Size
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Capped-Evaluation Threshold Tester for `Dyn.dynFitsSpec`

Provides `exists_dynFits_of_computable`, the capped-evaluation threshold tester for the Layer-2
dynamic MSO₂ module contract (`MinorDecomp.Dyn.DynMSO2Contract`, `MinorDecomp/Dyn/Contract.lean`),
in the exact form of the three testers in `MinorDecomp/Drivers/CappedFits.lean`.

For every computable threshold `θ : ℕ × ℕ × List ℕ → ℕ`, this file builds:
1. a computable dominating threshold `θ' ≥ θ` (`max (codeBase c) (minCodeCap c hc (encodeDynParam q))`),
2. fixed space exponent `dFits = 1` (`dynFitsSpace 1 k numColors codeLen N = (k + numColors + codeLen + N + 2) ^ 2`),
3. an `AlmostLinear` time bound `T_f : ℕ × ℕ × List ℕ → ℕ → ℕ`, and
4. one deterministic linkable `Module String` whose entry meets `Dyn.dynFitsSpec w θ' 1 T_f` for
   every word size `w`, using `folioApexCodeEvalMod` (`MinorDecomp/Folio/FolioApexCodeEval.lean`).

This file publicly imports only `MinorDecomp/Dyn/Contract.lean` and privately imports only
`MinorDecomp/Folio/FolioApexCodeEval.lean` (none of the dynamic MSO₂ implementation or driver
files), so dynamic MSO₂ assembly files can import it directly.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.FolioApexCodeEval

/-! ## Section 1: Pure encoding, `minCodeCap`, `codeBase`, and `AlmostLinear` helpers -/

/-- Explicit Cantor-pairing encoding of `(k, numColors, code) : ℕ × ℕ × List ℕ` into `ℕ`. -/
private def encodeDynParam (q : ℕ × ℕ × List ℕ) : ℕ :=
  Nat.pair q.1 (Nat.pair q.2.1 (Encodable.encode q.2.2))

/-- Inverse decoding of `encodeDynParam` from `ℕ`. -/
private def decodeDynParam (z : ℕ) : Option (ℕ × ℕ × List ℕ) :=
  let a := z.unpair
  let b := a.2.unpair
  (Encodable.decode (α := List ℕ) b.2).map fun l => (a.1, b.1, l)

private lemma decodeDynParam_encodeDynParam (q : ℕ × ℕ × List ℕ) :
    decodeDynParam (encodeDynParam q) = some q := by
  rcases q with ⟨k, numColors, code⟩
  simp [decodeDynParam, encodeDynParam, Nat.unpair_pair]

private lemma computable_encodeDynParam : Computable encodeDynParam := by
  have hpair : Primrec (fun q : ℕ × ℕ => Nat.pair q.1 q.2) :=
    Primrec₂.unpaired'.1 (Nat.Primrec.pair Nat.Primrec.left Nat.Primrec.right)
  have hinner : Primrec (fun q : ℕ × ℕ × List ℕ => Nat.pair q.2.1 (Encodable.encode q.2.2)) :=
    hpair.comp ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))
  have hall : Primrec (fun q : ℕ × ℕ × List ℕ => Nat.pair q.1 (Nat.pair q.2.1 (Encodable.encode q.2.2))) :=
    hpair.comp (Primrec.fst.pair hinner)
  exact hall.to_comp.of_eq fun _ => rfl

private lemma computable_dynFn {θ : ℕ × ℕ × List ℕ → ℕ} (hθ : Computable θ) :
    Computable (fun z : ℕ => ((decodeDynParam z).map θ).getD 0) := by
  have hunp : Computable (fun z : ℕ => z.unpair) := Primrec.unpair.to_comp
  have hdec : Computable (fun z : ℕ => Encodable.decode (α := List ℕ) z.unpair.2.unpair.2) :=
    Computable.decode.comp (Computable.snd.comp (hunp.comp (Computable.snd.comp hunp)))
  have hbody : Computable (fun p : ℕ × List ℕ => θ (p.1.unpair.1, p.1.unpair.2.unpair.1, p.2)) :=
    hθ.comp
      (Computable.pair
        (Computable.fst.comp (hunp.comp Computable.fst))
        (Computable.pair
          (Computable.fst.comp (hunp.comp (Computable.snd.comp (hunp.comp Computable.fst))))
          Computable.snd))
  have hmap : Computable (fun z : ℕ =>
      ((Encodable.decode (α := List ℕ) z.unpair.2.unpair.2).map
        (fun l => θ (z.unpair.1, z.unpair.2.unpair.1, l))).getD 0) :=
    Computable.option_getD (Computable.option_map hdec hbody) (Computable.const 0)
  refine hmap.of_eq fun z => ?_
  simp only [decodeDynParam, Option.map_map, Function.comp_def]

private lemma dynFn_encode (θ : ℕ × ℕ × List ℕ → ℕ) (q : ℕ × ℕ × List ℕ) :
    ((decodeDynParam (encodeDynParam q)).map θ).getD 0 = θ q := by
  rw [decodeDynParam_encodeDynParam]; rfl

private def codeBase (c : Nat.Partrec.Code) : ℕ :=
  max 20 (3 * codeSize c + 10)

private lemma codeBase_bounds (c : Nat.Partrec.Code) :
    20 ≤ codeBase c ∧
    (codeArr c).length + 10 ≤ codeBase c ∧
    (∀ v ∈ codeArr c, v < codeBase c) := by
  have hlen := codeArr_length c
  have hent := codeArr_entries_lt c
  unfold codeBase
  refine ⟨le_max_left _ _, ?_, fun v hv => ?_⟩
  · have : (codeArr c).length + 10 = 3 * codeSize c + 10 := by wr_omega
    rw [this]; exact le_max_right _ _
  · have h1 := hent v hv
    have h2 : max 8 (codeSize c) ≤ max 20 (3 * codeSize c + 10) := by wr_omega
    wr_omega

private lemma le_minCodeCap_input (c : Nat.Partrec.Code) {f : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (f x)) (x : ℕ) :
    x ≤ minCodeCap c hc x := by
  have hrun := (runMachine_eq_some_iff c hc (minCodeCap c hc x) x).mpr le_rfl
  unfold runMachine at hrun
  split_ifs at hrun with h1
  exact h1.2

private lemma le_minCodeCap_output (c : Nat.Partrec.Code) {f : ℕ → ℕ}
    (hc : ∀ x, c.eval x = Part.some (f x)) (x : ℕ) :
    f x ≤ minCodeCap c hc x := by
  wr_set cap := minCodeCap c hc x
  have hrun := (runMachine_eq_some_iff c hc cap x).mpr le_rfl
  have hxle : x ≤ cap := le_minCodeCap_input c hc x
  have hcap1 : 1 ≤ cap := minCodeCap_pos c hc x
  have hinitB : MStateBounded ((codeArr c).length / 3) cap (initMState x) := by
    have hnd : 0 < (codeArr c).length / 3 := by
      rw [codeArr_length]; have := codeSize_pos c; wr_omega
    unfold MStateBounded initMState
    exact ⟨by simp, by simp, by simp; exact hcap1, fun fr hfr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfr
      subst hfr; exact ⟨hnd, by simp, hxle, by simp, by simp⟩⟩
  have hiterB : ∀ k, MStateBounded ((codeArr c).length / 3) cap
      ((stepMachine (codeArr c) cap)^[k] (initMState x)) := fun k => by
    induction k with
    | zero => exact hinitB
    | succ j ih => rw [Function.iterate_succ_apply']; exact stepMachine_bounded (codeArr_valid c) ih
  have hfinB := hiterB cap
  unfold runMachine at hrun
  dsimp only at hrun
  split_ifs at hrun with h1 h2
  simp only [Option.some.injEq] at hrun
  rw [← hrun]
  exact hfinB.2.1

private lemma primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ) := by
  have heq : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
    funext ⟨a, b⟩; exact max_def a b
  rw [Primrec₂, heq]
  exact Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst

private lemma almostLinear_mul_size {α : Type*} [Primcodable α] :
    AlmostLinear (fun (_ : α) N => N * (Nat.size N + 1)) := by
  refine ⟨fun _ k => 4 * (k + 1) + 1, ?_, fun _ N k => ?_⟩
  · exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 4)
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)))
      (Computable.const 1)
  · have h2pow : ((2 : ℝ) ^ (Nat.size N : ℝ)) ≤ 2 * ((N : ℝ) + 2) := by
      have hnat : 2 ^ Nat.size N ≤ 2 * (N + 2) := by
        cases hN : N with
        | zero => simp [Nat.size_zero]
        | succ m =>
          have hpos : 0 < Nat.size (m + 1) := Nat.size_pos.mpr (by wr_omega)
          have hle : 2 ^ (Nat.size (m + 1) - 1) ≤ m + 1 := by
            by_contra hlt2; push Not at hlt2
            have := Nat.size_le.mpr hlt2; wr_omega
          have hpow : 2 ^ Nat.size (m + 1) = 2 * 2 ^ (Nat.size (m + 1) - 1) := by
            conv_lhs => rw [show Nat.size (m + 1) = (Nat.size (m + 1) - 1) + 1 by wr_omega, pow_succ]
            ring
          wr_omega
      rw [Real.rpow_natCast]
      exact_mod_cast hnat
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hx_le_2pow : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (2 : ℝ) ^ x := fun x hx => by
      have hexp : x * Real.log 2 + 1 ≤ Real.exp (x * Real.log 2) :=
        Real.add_one_le_exp (x * Real.log 2)
      have hrw : Real.exp (x * Real.log 2) = (2 : ℝ) ^ x := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [hrw] at hexp
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; wr_linarith
      wr_nlinarith
    have hsz : (Nat.size N : ℝ) ≤ (4 * ((k : ℝ) + 1)) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
      have hx := hx_le_2pow ((Nat.size N : ℝ) / ((k : ℝ) + 1)) (by positivity)
      have hmul : (Nat.size N : ℝ) ≤
          (2 * ((k : ℝ) + 1)) * (2 : ℝ) ^ ((Nat.size N : ℝ) / ((k : ℝ) + 1)) := by
        have h1 := mul_le_mul_of_nonneg_right hx (le_of_lt hk1)
        rw [div_mul_cancel₀ _ (ne_of_gt hk1)] at h1
        wr_linarith
      have hrp : (2 : ℝ) ^ ((Nat.size N : ℝ) / ((k : ℝ) + 1)) ≤
          2 * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
        calc (2 : ℝ) ^ ((Nat.size N : ℝ) / ((k : ℝ) + 1))
            = ((2 : ℝ) ^ (Nat.size N : ℝ)) ^ (1 / ((k : ℝ) + 1)) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
          _ ≤ (2 * ((N : ℝ) + 2)) ^ (1 / ((k : ℝ) + 1)) :=
              Real.rpow_le_rpow (by positivity) h2pow (by positivity)
          _ = (2 : ℝ) ^ (1 / ((k : ℝ) + 1)) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ 2 * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
              have h2r : (2 : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ 2 := by
                have hexp1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
                  rw [div_le_one hk1]; wr_linarith [Nat.cast_nonneg (α := ℝ) k]
                calc (2 : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
                  _ = 2 := Real.rpow_one _
              exact mul_le_mul_of_nonneg_right h2r (by positivity)
      wr_nlinarith
    have hrpow1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) :=
      Real.one_le_rpow (by wr_linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    have hsplit : ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) =
        ((N : ℝ) + 2) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
      rw [Real.rpow_add (by wr_linarith [Nat.cast_nonneg (α := ℝ) N]), Real.rpow_one]
    rw [hsplit]
    push_cast
    have hNle : (N : ℝ) ≤ (N : ℝ) + 2 := by wr_linarith
    have h1 : (Nat.size N : ℝ) + 1 ≤
        (4 * ((k : ℝ) + 1) + 1) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
      wr_nlinarith
    calc (N : ℝ) * ((Nat.size N : ℝ) + 1)
        ≤ ((N : ℝ) + 2) * ((4 * ((k : ℝ) + 1) + 1) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1))) :=
          mul_le_mul hNle h1 (by positivity) (by positivity)
      _ = (4 * ((k : ℝ) + 1) + 1) * (((N : ℝ) + 2) * ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 1))) := by
          ring

private lemma almostLinear_evalCodeCappedCost {α : Type*} [Primcodable α] :
    AlmostLinear (fun (_ : α) N => evalCodeCappedCost N) := by
  have h1 : AlmostLinear (fun (_ : α) N => 510 * (N * (Nat.size N + 1)) + 120) :=
    (almostLinear_mul_size.const_mul 510).add (AlmostLinear.const 120)
  refine h1.of_le fun _ N => ?_
  unfold evalCodeCappedCost evalStepCost
  have hle : 110 * (Nat.size N + 1) + 320 + 75 ≤ 510 * (Nat.size N + 1) := by wr_omega
  calc N * (110 * (Nat.size N + 1) + 320 + 75) + 120
      ≤ N * (510 * (Nat.size N + 1)) + 120 := Nat.add_le_add_right (Nat.mul_le_mul_left N hle) 120
    _ = 510 * (N * (Nat.size N + 1)) + 120 := by ring

/-! ## Section 2: Overflow-free constant comparison `checkGeConstAux` -/

private def checkGeConstAux (k : ℕ) : Stmt :=
  if _h : k = 0 then
    .ret (.const 1)
  else if k % 2 = 0 then
    .seq (.assign 0 (.bin .div (.reg 0) (.const 2))) (checkGeConstAux (k / 2))
  else
    .cond (.bin .eq (.reg 0) (.const 0))
      (.ret (.const 0))
      (.seq (.assign 0 (.bin .div (.bin .sub (.reg 0) (.const 1)) (.const 2)))
        (checkGeConstAux (k / 2)))
termination_by k
decreasing_by all_goals wr_omega

private lemma checkGeConstAux_noRand (k : ℕ) : (checkGeConstAux k).NoRand := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    unfold checkGeConstAux
    split_ifs with h0 hev
    · trivial
    · exact ⟨trivial, ih (k / 2) (by wr_omega)⟩
    · exact ⟨trivial, trivial, ih (k / 2) (by wr_omega)⟩

private def checkGeConstCost (k : ℕ) : ℕ :=
  20 * (Nat.size k + 1) + 10

private def checkGeConstSpec (w k : ℕ) : Spec ℕ where
  pre := fun x args =>
    ⌜args = [x] ∧ x < 2 ^ w ∧ 2 < 2 ^ w⌝ * $ (checkGeConstCost k : ℤ)
  post := fun x args v =>
    ⌜args = [x] ∧ v = if k ≤ x then 1 else 0⌝

private lemma size_div_two_lt' {k : ℕ} (hk : 0 < k) : Nat.size (k / 2) < Nat.size k := by
  have hs : 0 < Nat.size k := Nat.size_pos.mpr hk
  have h1 : k / 2 < 2 ^ (Nat.size k - 1) := by
    have hlt : k < 2 ^ Nat.size k := Nat.lt_size_self k
    have hpow : 2 ^ Nat.size k = 2 * 2 ^ (Nat.size k - 1) := by
      have : Nat.size k = (Nat.size k - 1) + 1 := by wr_omega
      conv_lhs => rw [this, pow_succ']
    wr_omega
  have hle : Nat.size (k / 2) ≤ Nat.size k - 1 := Nat.size_le.mpr h1
  wr_omega

private lemma update_argRegs_zero (x y : ℕ) :
    Function.update (argRegs [x]) 0 y = argRegs [y] := by
  funext r
  cases r with
  | zero => simp [argRegs]
  | succ r => simp [argRegs]

private lemma checkGeConstAux_tri {w : ℕ} {prog : Program} :
    ∀ (k x : ℕ) (c : ℤ),
      x < 2 ^ w → 2 < 2 ^ w → (checkGeConstCost k : ℤ) ≤ c →
      Tri w prog
        (fun ρ => ⌜ρ = argRegs [x]⌝ * $ c * (1 : Assn))
        (checkGeConstAux k)
        (fun o _ => ⌜o = .returned (if k ≤ x then 1 else 0)⌝) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x c hx hw2 hc
    rw [checkGeConstAux]
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceDIte]
      have hret := Tri.ret (w := w) (p := prog) (ρ := argRegs [x]) (c := c) (H := 1)
        (EvalsTo.const (by wr_omega : 1 < 2 ^ w))
      refine hret.conseq (fun _ => Assn.le_mul_gc _) fun o ρ => ?_
      rw [mul_assoc, Assn.pure_mul_le]
      rintro ⟨rfl, _⟩
      simp only [Nat.zero_le, ↓reduceIte, mul_one, Assn.pure_true, one_mul]
      have hc0 : (0 : ℤ) ≤ c - ((Expr.const 1).size + 1) := by
        unfold checkGeConstCost at hc; simp [Expr.size]; wr_omega
      exact Assn.credits_le_gc hc0
    · simp only [h0, ↓reduceDIte]
      by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hkpos : 0 < k := by wr_omega
        have hsz : Nat.size (k / 2) < Nat.size k := size_div_two_lt' hkpos
        have hdiv_lt : x / 2 < 2 ^ w := (Nat.div_le_self x 2).trans_lt hx
        have heval : EvalsTo w (argRegs [x]) 1 (.bin .div (.reg 0) (.const 2)) (x / 2) := by
          refine EvalsTo.bin (EvalsTo.reg 0) (EvalsTo.const hw2) ?_
          simp [BinOp.eval, hdiv_lt]
        have hass := Tri.assign (w := w) (p := prog) (ρ := argRegs [x]) (c := c - 1) (H := 1)
          (r := 0) heval
        have hrec := ih (k / 2) (by wr_omega) (x / 2)
          (c - 1 - ((Expr.bin .div (.reg 0) (.const 2)).size + 1))
          hdiv_lt hw2 (by unfold checkGeConstCost at hc ⊢; simp [Expr.size]; wr_omega)
        have hiff : (k / 2 ≤ x / 2) ↔ (k ≤ x) := by wr_omega
        have hseq := Tri.seq_normal
          (h₁ := hass.mono_post fun o ρ => by
            rw [mul_assoc, Assn.pure_mul_le]
            rintro ⟨ho, hρ⟩
            rw [ho, hρ, update_argRegs_zero, eq_true rfl, Assn.pure_true, one_mul,
              eq_true rfl, Assn.pure_true, one_mul])
          (h₂ := hrec)
        refine hseq.conseq (fun ρ => ?_) fun o ρ => ?_
        · rw [mul_assoc, Assn.pure_mul_le]
          rintro rfl
          rw [eq_true rfl, Assn.pure_true, one_mul, ← mul_assoc, ← Assn.credits_add,
            show (1 : ℤ) + (c - 1) = c by wr_omega]
          exact Assn.le_mul_gc _
        · rw [if_congr hiff rfl rfl]
          exact Assn.le_mul_gc _
      · simp only [hev, ↓reduceIte]
        have hkpos : 0 < k := by wr_omega
        have hsz : Nat.size (k / 2) < Nat.size k := size_div_two_lt' hkpos
        have heq_eval : EvalsTo w (argRegs [x]) 1 (.bin .eq (.reg 0) (.const 0))
            (if x = 0 then 1 else 0) := by
          refine EvalsTo.bin (EvalsTo.reg 0) (EvalsTo.const (by wr_omega : 0 < 2 ^ w)) ?_
          simp only [BinOp.eval]
          split_ifs <;> simp [show 1 < 2 ^ w by wr_omega, show 0 < 2 ^ w by wr_omega]
        refine Tri.cond heq_eval (fun hv => ?_) (fun hv => ?_)
        · have hx0 : x = 0 := by split_ifs at hv with h; exact h; exact absurd rfl hv
          subst hx0
          have hret := Tri.ret (w := w) (p := prog) (ρ := argRegs [0])
            (c := c - ((Expr.bin .eq (.reg 0) (.const 0)).size + 1)) (H := 1)
            (EvalsTo.const (by wr_omega : 0 < 2 ^ w))
          refine hret.conseq (fun _ => Assn.le_mul_gc _) fun o ρ => ?_
          rw [mul_assoc, Assn.pure_mul_le]
          rintro ⟨rfl, _⟩
          have hnot : ¬ k ≤ 0 := by wr_omega
          simp only [hnot, ↓reduceIte, mul_one, Assn.pure_true, one_mul]
          have hc0 : (0 : ℤ) ≤ c - ((Expr.bin .eq (.reg 0) (.const 0)).size + 1) -
              ((Expr.const 0).size + 1) := by
            unfold checkGeConstCost at hc; simp [Expr.size]; wr_omega
          exact Assn.credits_le_gc hc0
        · have hxne : x ≠ 0 := by intro h; subst h; simp at hv
          have hsub_lt : x - 1 < 2 ^ w := by wr_omega
          have hdiv_lt : (x - 1) / 2 < 2 ^ w := (Nat.div_le_self (x - 1) 2).trans_lt hsub_lt
          have heval : EvalsTo w (argRegs [x]) 1
              (.bin .div (.bin .sub (.reg 0) (.const 1)) (.const 2)) ((x - 1) / 2) := by
            refine EvalsTo.bin
              (EvalsTo.bin (EvalsTo.reg 0) (EvalsTo.const (by wr_omega : 1 < 2 ^ w))
                (by simp [BinOp.eval, hsub_lt]))
              (EvalsTo.const hw2)
              (by simp [BinOp.eval, hdiv_lt])
          wr_set c1 : ℤ := c - ((Expr.bin .eq (.reg 0) (.const 0)).size + 1)
          have hass := Tri.assign (w := w) (p := prog) (ρ := argRegs [x]) (c := c1 - 1) (H := 1)
            (r := 0) heval
          have hrec := ih (k / 2) (by wr_omega) ((x - 1) / 2)
            (c1 - 1 - ((Expr.bin .div (.bin .sub (.reg 0) (.const 1)) (.const 2)).size + 1))
            hdiv_lt hw2 (by
              unfold checkGeConstCost at hc ⊢
              have hs1 : ((Expr.bin .eq (.reg 0) (.const 0)).size : ℤ) = 3 := rfl
              have hs2 : ((Expr.bin .div (.bin .sub (.reg 0) (.const 1)) (.const 2)).size : ℤ) = 5 := rfl
              dsimp only [c1]
              rw [hs1, hs2]
              wr_omega)
          have hiff : (k / 2 ≤ (x - 1) / 2) ↔ (k ≤ x) := by wr_omega
          have hseq := Tri.seq_normal
            (h₁ := hass.mono_post fun o ρ => by
              rw [mul_assoc, Assn.pure_mul_le]
              rintro ⟨ho, hρ⟩
              rw [ho, hρ, update_argRegs_zero, eq_true rfl, Assn.pure_true, one_mul,
                eq_true rfl, Assn.pure_true, one_mul])
            (h₂ := hrec)
          refine hseq.conseq (fun ρ => ?_) fun o ρ => ?_
          · rw [mul_assoc, Assn.pure_mul_le]
            rintro rfl
            rw [eq_true rfl, Assn.pure_true, one_mul, ← mul_assoc, ← Assn.credits_add,
              show (1 : ℤ) + (c1 - 1) = c1 by wr_omega]
            exact Assn.le_mul_gc _
          · rw [if_congr hiff rfl rfl]
            exact Assn.le_mul_gc _

private lemma checkGeConst_meets {w k : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some (checkGeConstAux k)) :
    Meets w prog f (checkGeConstSpec w k) := by
  refine ⟨checkGeConstAux k, hp, fun x args => ?_⟩
  dsimp only [checkGeConstSpec]
  refine Tri.conseq
    (P := fun ρ => ⌜args = [x] ∧ x < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      (⌜ρ = argRegs [x]⌝ * $ (checkGeConstCost k : ℤ) * (1 : Assn)))
    (Q := fun o _ => ⌜args = [x] ∧ o = .returned (if k ≤ x then 1 else 0)⌝) ?_
    (fun ρ => by
      refine Assn.pure_mul_le.mpr fun hρ => ?_
      rw [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨hargs, hx, hw2⟩ => ?_
      rw [show (args = [x] ∧ x < 2 ^ w ∧ 2 < 2 ^ w) = True from eq_true ⟨hargs, hx, hw2⟩,
        Assn.pure_true, one_mul,
        show (ρ = argRegs [x]) = True from eq_true (hargs ▸ hρ),
        Assn.pure_true, one_mul, mul_one]
      exact Assn.le_mul_gc _)
    (fun o _ => by
      rw [← mul_one ⌜args = [x] ∧ o = .returned (if k ≤ x then 1 else 0)⌝]
      refine Assn.pure_mul_le.mpr fun ⟨hargs, ho⟩ => ?_
      rw [ho]
      simp only [Outcome.value, hargs, and_self, Assn.pure_true]
      exact Assn.le_mul_gc 1)
  refine Tri.pure_pre fun ⟨hargs, hx, hw2⟩ => ?_
  refine (checkGeConstAux_tri (w := w) (prog := prog) k x (checkGeConstCost k : ℤ) hx hw2 le_rfl).mono_post
    fun o _ => ?_
  rw [← mul_one ⌜o = .returned (if k ≤ x then 1 else 0)⌝]
  refine Assn.pure_mul_le.mpr fun ho => ?_
  rw [show (args = [x] ∧ o = .returned (if k ≤ x then 1 else 0)) = True from eq_true ⟨hargs, ho⟩,
    Assn.pure_true]

/-! ## Section 3: Capped list encoder `encodeListCapped` -/

wram_def encodeListCapped (pairCapP : ℕ) (a, len, cap) {
  acc := 0
  ok := 1
  for k in 0 .. len {
    if ok == 1 {
      idx := len - 1 - k
      v := mem[a + idx]
      if cap < v {
        ok := 0
      } else {
        p1 := pairCapP(v, acc, cap)
        if p1 == 0 {
          ok := 0
        } else {
          if cap < p1 {
            ok := 0
          } else {
            acc := p1
          }
        }
      }
    }
  }
  if ok == 1 {
    return acc + 1
  } else {
    return 0
  }
}

private def encodeListCappedCost (len : ℕ) : ℕ :=
  160 * len + 80

private def encodeListCappedSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (l, cap) args => ⨆ a : ℕ,
    ⌜args = [a, l.length, cap] ∧ a + l.length < 2 ^ w ∧ cap + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list a l * $ (encodeListCappedCost l.length : ℤ)
  post := fun (l, cap) args v => ⨆ a : ℕ,
    ⌜args = [a, l.length, cap] ∧
      v = if Encodable.encode l ≤ cap then Encodable.encode l + 1 else 0⌝ *
    Assn.list a l

private lemma drop_sub_succ_eq {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    l.drop (l.length - (k + 1)) = l[l.length - 1 - k]'(by wr_omega) :: l.drop (l.length - k) := by
  have h1 : l.length - (k + 1) < l.length := by wr_omega
  have h2 : l.length - (k + 1) + 1 = l.length - k := by wr_omega
  have h3 : l.length - (k + 1) = l.length - 1 - k := by wr_omega
  rw [← h2, List.drop_eq_getElem_cons h1]
  simp only [h3]

private lemma encodeListCapped_meets {w : ℕ} {prog : Program} {f pairCapP : ℕ}
    (hp : prog.procs[f]? = some (encodeListCapped pairCapP))
    (hPair : Meets w prog pairCapP (wramPairCappedSpec w)) :
    Meets w prog f (encodeListCappedSpec w) := by
  sep_enter ⟨l, cap⟩ with ha_fit hcap_fit hw2
  have hlen_fit : l.length < 2 ^ w := by wr_omega
  have hcost_def : encodeListCappedCost l.length = 160 * l.length + 80 := rfl
  sep_step -- acc := 0
  sep_step -- ok := 1
  have hinv0 : (Encodable.encode (l.drop (l.length - 0)) ≤ cap →
      1 = 1 ∧ 0 = Encodable.encode (l.drop (l.length - 0))) ∧
      (¬ Encodable.encode (l.drop (l.length - 0)) ≤ cap → 1 = 0 ∧ 0 ≤ cap) := by
    simp [List.drop_length]
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let acc := st.1; let ok := st.2.1; let idx := st.2.2.1; let v := st.2.2.2.1; let p1 := st.2.2.2.2
    let suf := l.drop (l.length - k)
    ⟨[a, l.length, cap, acc, ok, k, idx, v, p1],
      k ≤ l.length ∧ acc ≤ cap ∧
      (Encodable.encode suf ≤ cap → ok = 1 ∧ acc = Encodable.encode suf) ∧
      (¬ Encodable.encode suf ≤ cap → ok = 0),
      150 * (l.length - k) + 40,
      [Assn.list a l]⟩) with ⟨acc, ok, idx_t, v_t, p1_t⟩
  · have hstep_drop := drop_sub_succ_eq (l := l) (k := k) (by wr_omega)
    wr_set v0 := l[l.length - 1 - k]'(by wr_omega)
    wr_set s0 := l.drop (l.length - k)
    wr_set s1 := l.drop (l.length - (k + 1))
    have hs1_eq : s1 = v0 :: s0 := hstep_drop
    have henc1 : Encodable.encode s1 = Nat.pair v0 (Encodable.encode s0) + 1 := by
      rw [hs1_eq, Encodable.encode_list_cons]; rfl
    have hv0_lt_enc1 : v0 < Encodable.encode s1 := by
      rw [henc1]; exact Nat.lt_succ_of_le (Nat.left_le_pair v0 (Encodable.encode s0))
    have hs0_lt_enc1 : Encodable.encode s0 < Encodable.encode s1 := by
      rw [henc1]; exact Nat.lt_succ_of_le (Nat.right_le_pair v0 (Encodable.encode s0))
    sep_step -- if ok == 1
    · sep_step -- idx := len - 1 - k
      subst hidx
      sep_step -- v := mem[a + idx]
      subst hv
      sep_step -- if cap < v
      · have hnot1 : ¬ Encodable.encode s1 ≤ cap := by wr_omega
        sep_run
      · have hv_le : v0 ≤ cap := by wr_omega
        sep_step from (v0, acc, cap) -- p1 := pairCapP(v, acc, cap)
        subst hp1
        sep_step -- if p1 == 0
        · have hnot1 : ¬ Encodable.encode s1 ≤ cap := by
            intro hle
            have hs0_le : Encodable.encode s0 ≤ cap := by wr_omega
            have hacc_eq : acc = Encodable.encode s0 := (hinv_2 hs0_le).2
            have hp_le : Nat.pair v0 acc ≤ cap := by rw [hacc_eq]; wr_omega
            rw [ite_eq_left hp_le] at hcond_2
            wr_omega
          sep_run
        · have hp_le : Nat.pair v0 acc ≤ cap := by
            by_contra hgt; rw [ite_eq_right hgt] at hcond_2; wr_omega
          rw [ite_eq_left hp_le]
          sep_step -- if cap < p1
          · have hnot1 : ¬ Encodable.encode s1 ≤ cap := by
              intro hle
              have hs0_le : Encodable.encode s0 ≤ cap := by wr_omega
              have hacc_eq : acc = Encodable.encode s0 := (hinv_2 hs0_le).2
              rw [hacc_eq] at hcond_3; wr_omega
            sep_run
          · have hp1_le : Nat.pair v0 acc + 1 ≤ cap := by wr_omega
            have hok_yes : Encodable.encode s1 ≤ cap →
                1 = 1 ∧ Nat.pair v0 acc + 1 = Encodable.encode s1 := fun hle => by
              have hs0_le : Encodable.encode s0 ≤ cap := by wr_omega
              have hacc_eq : acc = Encodable.encode s0 := (hinv_2 hs0_le).2
              exact ⟨rfl, by rw [hacc_eq, henc1]⟩
            have hok_no : ¬ Encodable.encode s1 ≤ cap → 1 = 0 := fun hgt => by
              exfalso
              by_cases hs0_le : Encodable.encode s0 ≤ cap
              · have hacc_eq : acc = Encodable.encode s0 := (hinv_2 hs0_le).2
                rw [hacc_eq] at hp1_le; wr_omega
              · have := hinv_3 hs0_le; wr_omega
            sep_run
    · have hnot1 : ¬ Encodable.encode s1 ≤ cap := by
        intro hle
        have hs0_le : Encodable.encode s0 ≤ cap := by wr_omega
        have := (hinv_2 hs0_le).1
        wr_omega
      sep_run
  · have hdrop0 : l.drop (l.length - l.length) = l := by simp
    rw [hdrop0] at hinv_2 hinv_3
    sep_step -- if ok == 1
    · have hle : Encodable.encode l ≤ cap := by
        by_contra hgt; have := hinv_3 hgt; wr_omega
      have hacc_eq : acc = Encodable.encode l := (hinv_2 hle).2
      have hout : acc + 1 = if Encodable.encode l ≤ cap then Encodable.encode l + 1 else 0 := by
        rw [ite_eq_left hle, hacc_eq]
      sep_run
    · have hnot : ¬ Encodable.encode l ≤ cap := by
        intro hle; have := (hinv_2 hle).1; wr_omega
      have hout : (0 : ℕ) = if Encodable.encode l ≤ cap then Encodable.encode l + 1 else 0 := by
        rw [ite_eq_right hnot]
      sep_run

/-! ## Section 4: Capped-evaluation threshold tester for `Dyn.dynFitsSpec` -/

private lemma free_le_block_cfd (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.free_le_block a n

private lemma dynFitsSpace1_ge_sixN {k numColors codeLen N : ℕ} (hN : 20 ≤ N) :
    6 * N ≤ Dyn.dynFitsSpace 1 k numColors codeLen N := by
  unfold Dyn.dynFitsSpace
  have h1 : (N + 2) ^ 2 ≤ (k + numColors + codeLen + N + 2) ^ 2 :=
    Nat.pow_le_pow_left (by wr_omega) 2
  have h2 : 6 * N ≤ (N + 2) ^ 2 := by wr_nlinarith
  exact h2.trans h1

/-- Capped-evaluation threshold tester procedure for `Dyn.dynFitsSpec`. -/
wram_def cappedFitsDynProc (geBaseP encListP pairCapP loadCodeP evalCapP : ℕ)
    (k, numColors, phiAddr, codeLen, N, hp) {
  ok := geBaseP(N)
  if ok == 0 {
    mem[hp] := 0
    return hp + 1
  } else {
    if N < k {
      mem[hp] := 0
      return hp + 1
    } else {
      if N < numColors {
        mem[hp] := 0
        return hp + 1
      } else {
        l1 := encListP(phiAddr, codeLen, N)
        if l1 == 0 {
          mem[hp] := 0
          return hp + 1
        } else {
          l := l1 - 1
          p1 := pairCapP(numColors, l, N)
          if p1 == 0 {
            mem[hp] := 0
            return hp + 1
          } else {
            p := p1 - 1
            x1 := pairCapP(k, p, N)
            if x1 == 0 {
              mem[hp] := 0
              return hp + 1
            } else {
              x := x1 - 1
              progPtr := hp + 1
              codeLenC := loadCodeP(progPtr)
              buf := progPtr + codeLenC
              res := evalCapP(progPtr, x, N, buf)
              if res == 0 {
                mem[hp] := 0
              } else {
                mem[hp] := 1
              }
              return buf + 3 + 5 * N
            }
          }
        }
      }
    }
  }
}

private def cappedFitsDynCost (c : Nat.Partrec.Code) : ℕ × ℕ × List ℕ → ℕ → ℕ :=
  fun q N =>
    evalCodeCappedCost N + encodeListCappedCost q.2.2.length +
      checkGeConstCost (codeBase c) + 7 * (codeArr c).length + 600

private lemma cappedFitsDynCost_almostLinear (c : Nat.Partrec.Code) :
    AlmostLinear (cappedFitsDynCost c) := by
  have hlen : Computable (fun q : ℕ × ℕ × List ℕ =>
      160 * q.2.2.length + (80 + checkGeConstCost (codeBase c) + 7 * (codeArr c).length + 600)) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 160)
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd)))
      (Computable.const (80 + checkGeConstCost (codeBase c) + 7 * (codeArr c).length + 600))
  exact (almostLinear_evalCodeCappedCost.add (AlmostLinear.of_computable_const hlen)).of_le
    fun q N => by unfold cappedFitsDynCost encodeListCappedCost; wr_omega

/-- Polynomial upper bound on `cappedFitsDynCost c`: absorbs the code-dependent constants into a
fixed exponent `dT` depending only on `c`. -/
private lemma cappedFitsDynCost_le_dynFitsSpace (c : Nat.Partrec.Code) :
    ∃ dT : ℕ, ∀ k numColors code N,
      cappedFitsDynCost c (k, numColors, code) N ≤ Dyn.dynFitsSpace dT k numColors code.length N := by
  let K : ℕ := checkGeConstCost (codeBase c) + 7 * (codeArr c).length + 1470
  refine ⟨Nat.size K + 1, fun k numColors code N => ?_⟩
  unfold cappedFitsDynCost evalCodeCappedCost evalStepCost encodeListCappedCost Dyn.dynFitsSpace
  dsimp only
  wr_set X := k + numColors + code.length + N + 2
  have hX2 : 2 ≤ X := by dsimp only [X]; wr_omega
  have hsz : Nat.size N ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  have hstep : 110 * (Nat.size N + 1) + 320 + 75 ≤ 510 * (N + 1) := by wr_omega
  have heval : N * (110 * (Nat.size N + 1) + 320 + 75) ≤ 510 * (X * X) := by
    calc N * (110 * (Nat.size N + 1) + 320 + 75)
        ≤ N * (510 * (N + 1)) := Nat.mul_le_mul_left N hstep
      _ = 510 * (N * (N + 1)) := by ring
      _ ≤ 510 * (X * X) := Nat.mul_le_mul_left 510 (Nat.mul_le_mul (by dsimp only [X]; wr_omega) (by dsimp only [X]; wr_omega))
  have hlen : 160 * code.length ≤ 160 * (X * X) := by
    have h1 : code.length ≤ X := by dsimp only [X]; wr_omega
    exact Nat.mul_le_mul_left 160 (h1.trans (Nat.le_mul_self X))
  have h1X2 : 1 ≤ X * X := by have := Nat.mul_le_mul hX2 hX2; wr_omega
  have hKlt : K ≤ X ^ Nat.size K :=
    (Nat.le_of_lt (Nat.lt_size_self K)).trans (Nat.pow_le_pow_left hX2 _)
  have hsum : N * (110 * (Nat.size N + 1) + 320 + 75) + 120 + (160 * code.length + 80) +
      checkGeConstCost (codeBase c) + 7 * (codeArr c).length + 600 ≤ K * (X * X) := by
    dsimp only [K]
    have h670 : 670 * (X * X) + (checkGeConstCost (codeBase c) + 7 * (codeArr c).length + 800) * (X * X) =
        (checkGeConstCost (codeBase c) + 7 * (codeArr c).length + 1470) * (X * X) := by ring
    have hconst : checkGeConstCost (codeBase c) + 7 * (codeArr c).length + 800 ≤
        (checkGeConstCost (codeBase c) + 7 * (codeArr c).length + 800) * (X * X) :=
      Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  calc _ ≤ K * (X * X) := hsum
    _ ≤ X ^ Nat.size K * (X * X) := Nat.mul_le_mul_right _ hKlt
    _ = X ^ (Nat.size K + 1 + 1) := by rw [pow_succ, pow_succ, mul_assoc]

private lemma cappedFitsDyn_meets {w : ℕ} {prog : Program}
    {f geBaseP encListP pairCapP loadCodeP evalCapP : ℕ}
    (c : Nat.Partrec.Code) {θ : ℕ × ℕ × List ℕ → ℕ}
    (hc : ∀ z, c.eval z = Part.some (((decodeDynParam z).map θ).getD 0))
    (hp : prog.procs[f]? =
      some (cappedFitsDynProc geBaseP encListP pairCapP loadCodeP evalCapP))
    (hGe : Meets w prog geBaseP (checkGeConstSpec w (codeBase c)))
    (hEnc : Meets w prog encListP (encodeListCappedSpec w))
    (hPair : Meets w prog pairCapP (wramPairCappedSpec w))
    (hLoad : Meets w prog loadCodeP (writeConstListSpec w (codeArr c)))
    (hEval : Meets w prog evalCapP (evalCodeCappedSpec w)) :
    Meets w prog f (Dyn.dynFitsSpec w
      (fun q => max (codeBase c) (minCodeCap c hc (encodeDynParam q))) 1
      (cappedFitsDynCost c)) := by
  sep_enter ⟨k, numColors, code, N, r⟩ with hphi_fit hfit
  wr_set big := Dyn.dynFitsSpace 1 k numColors code.length N
  wr_set L := codeArr c
  have hcb := codeBase_bounds c
  have hLlen : L.length = (codeArr c).length := rfl
  have hbig_ge4 : 4 ≤ big := by
    dsimp [big, Dyn.dynFitsSpace]
    calc 4 = 2 ^ 2 := by decide
      _ ≤ (k + numColors + code.length + N + 2) ^ 2 := Nat.pow_le_pow_left (by wr_omega) 2
  have hN_lt_big : N + 1 < big := by
    dsimp [big, Dyn.dynFitsSpace]
    have : N + 1 < (N + 2) ^ 2 := by wr_nlinarith
    have : (N + 2) ^ 2 ≤ (k + numColors + code.length + N + 2) ^ 2 :=
      Nat.pow_le_pow_left (by wr_omega) 2
    wr_omega
  have hk_lt_big : k < big := by
    dsimp [big, Dyn.dynFitsSpace]
    have : k < (k + 2) ^ 2 := by wr_nlinarith
    have : (k + 2) ^ 2 ≤ (k + numColors + code.length + N + 2) ^ 2 :=
      Nat.pow_le_pow_left (by wr_omega) 2
    wr_omega
  have hnc_lt_big : numColors < big := by
    dsimp [big, Dyn.dynFitsSpace]
    have : numColors < (numColors + 2) ^ 2 := by wr_nlinarith
    have : (numColors + 2) ^ 2 ≤ (k + numColors + code.length + N + 2) ^ 2 :=
      Nat.pow_le_pow_left (by wr_omega) 2
    wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have henc_le_cap := le_minCodeCap_input c hc (encodeDynParam (k, numColors, code))
  have hk_le_enc : k ≤ encodeDynParam (k, numColors, code) :=
    Nat.left_le_pair k (Nat.pair numColors (Encodable.encode code))
  have hp_le_enc : Nat.pair numColors (Encodable.encode code) ≤ encodeDynParam (k, numColors, code) :=
    Nat.right_le_pair k (Nat.pair numColors (Encodable.encode code))
  have hnc_le_enc : numColors ≤ encodeDynParam (k, numColors, code) :=
    (Nat.left_le_pair numColors (Encodable.encode code)).trans hp_le_enc
  have hl_le_enc : Encodable.encode code ≤ encodeDynParam (k, numColors, code) :=
    (Nat.right_le_pair numColors (Encodable.encode code)).trans hp_le_enc
  sep_step -- ok := geBaseP(N)
  subst hok
  sep_step -- if ok == 0
  · have hNlt : ¬ codeBase c ≤ N := by
      by_contra hle; rw [ite_eq_left hle] at hcond; wr_omega
    have hnot : ¬ max (codeBase c) (minCodeCap c hc (encodeDynParam (k, numColors, code))) ≤ N := by
      wr_omega
    rw [show big + r = 1 + (r + (big - 1)) by wr_omega]
    sep_apply Assn.free_add' h 1 (r + (big - 1))
    sep_apply Assn.free_add' (h + 1) r (big - 1)
    sep_step -- mem[hp] := 0
    sep_run
    rw [ite_eq_right hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
    simp only [Nat.sub_self, Assn.block_zero, mul_one]
    sep_entail
    unfold cappedFitsDynCost; dsimp only; wr_omega
  · have hNge : codeBase c ≤ N := by
      by_contra hlt; rw [ite_eq_right hlt] at hcond; wr_omega
    sep_step -- if N < k
    · have hnot : ¬ max (codeBase c) (minCodeCap c hc (encodeDynParam (k, numColors, code))) ≤ N := by
        wr_omega
      rw [show big + r = 1 + (r + (big - 1)) by wr_omega]
      sep_apply Assn.free_add' h 1 (r + (big - 1))
      sep_apply Assn.free_add' (h + 1) r (big - 1)
      sep_step -- mem[hp] := 0
      sep_run
      rw [ite_eq_right hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
      simp only [Nat.sub_self, Assn.block_zero, mul_one]
      sep_entail
      unfold cappedFitsDynCost; dsimp only; wr_omega
    · sep_step -- if N < numColors
      · have hnot : ¬ max (codeBase c) (minCodeCap c hc (encodeDynParam (k, numColors, code))) ≤ N := by
          wr_omega
        rw [show big + r = 1 + (r + (big - 1)) by wr_omega]
        sep_apply Assn.free_add' h 1 (r + (big - 1))
        sep_apply Assn.free_add' (h + 1) r (big - 1)
        sep_step -- mem[hp] := 0
        sep_run
        rw [ite_eq_right hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
        simp only [Nat.sub_self, Assn.block_zero, mul_one]
        sep_entail
        unfold cappedFitsDynCost; dsimp only; wr_omega
      · sep_step from (code, N) -- l1 := encListP(phiAddr, codeLen, N)
        subst hl1
        sep_step -- if l1 == 0
        · have hnotL : ¬ Encodable.encode code ≤ N := by
            by_contra hle; rw [ite_eq_left hle] at hcond_3; wr_omega
          have hnot : ¬ max (codeBase c) (minCodeCap c hc (encodeDynParam (k, numColors, code))) ≤ N := by
            wr_omega
          rw [show big + r = 1 + (r + (big - 1)) by wr_omega]
          sep_apply Assn.free_add' h 1 (r + (big - 1))
          sep_apply Assn.free_add' (h + 1) r (big - 1)
          sep_step -- mem[hp] := 0
          sep_run
          rw [ite_eq_right hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
          simp only [Nat.sub_self, Assn.block_zero, mul_one]
          sep_entail
          unfold cappedFitsDynCost; dsimp only; wr_omega
        · have hL_le : Encodable.encode code ≤ N := by
            by_contra hgt; rw [ite_eq_right hgt] at hcond_3; wr_omega
          rw [ite_eq_left hL_le]
          sep_step -- l := l1 - 1
          sep_step from (numColors, Encodable.encode code, N) -- p1 := pairCapP(numColors, l, N)
          subst hp1
          sep_step -- if p1 == 0
          · have hnotP : ¬ Nat.pair numColors (Encodable.encode code) ≤ N := by
              by_contra hle; rw [ite_eq_left hle] at hcond_4; wr_omega
            have hnot : ¬ max (codeBase c) (minCodeCap c hc (encodeDynParam (k, numColors, code))) ≤ N := by
              wr_omega
            rw [show big + r = 1 + (r + (big - 1)) by wr_omega]
            sep_apply Assn.free_add' h 1 (r + (big - 1))
            sep_apply Assn.free_add' (h + 1) r (big - 1)
            sep_step -- mem[hp] := 0
            sep_run
            rw [ite_eq_right hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
            simp only [Nat.sub_self, Assn.block_zero, mul_one]
            sep_entail
            unfold cappedFitsDynCost; dsimp only; wr_omega
          · have hP_le : Nat.pair numColors (Encodable.encode code) ≤ N := by
              by_contra hgt; rw [ite_eq_right hgt] at hcond_4; wr_omega
            rw [ite_eq_left hP_le]
            sep_step -- p := p1 - 1
            sep_step from (k, Nat.pair numColors (Encodable.encode code), N) -- x1 := pairCapP(k, p, N)
            subst hx1
            sep_step -- if x1 == 0
            · have hnotX : ¬ encodeDynParam (k, numColors, code) ≤ N := by
                by_contra hle
                have hle' : Nat.pair k (Nat.pair numColors (Encodable.encode code)) ≤ N := hle
                rw [ite_eq_left hle'] at hcond_5; wr_omega
              have hnot : ¬ max (codeBase c) (minCodeCap c hc (encodeDynParam (k, numColors, code))) ≤ N := by
                wr_omega
              rw [show big + r = 1 + (r + (big - 1)) by wr_omega]
              sep_apply Assn.free_add' h 1 (r + (big - 1))
              sep_apply Assn.free_add' (h + 1) r (big - 1)
              sep_step -- mem[hp] := 0
              sep_run
              rw [ite_eq_right hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton]
              simp only [Nat.sub_self, Assn.block_zero, mul_one]
              sep_entail
              unfold cappedFitsDynCost; dsimp only; wr_omega
            · have hX_le : Nat.pair k (Nat.pair numColors (Encodable.encode code)) ≤ N := by
                by_contra hgt; rw [ite_eq_right hgt] at hcond_5; wr_omega
              rw [ite_eq_left hX_le]
              have h6N : 6 * N ≤ big := dynFitsSpace1_ge_sixN (by wr_omega)
              have hused : 1 + L.length + (3 + 5 * N) ≤ big := by wr_omega
              have hL_w : ∀ v ∈ L, v < 2 ^ w := fun v hv => lt_of_lt_of_le (hcb.2.2 v hv) (by wr_omega)
              rw [show big + r = 1 + (L.length + ((3 + 5 * N) + (r + (big - (1 + L.length + (3 + 5 * N)))))) by wr_omega]
              sep_apply Assn.free_add' h 1 (L.length + ((3 + 5 * N) + (r + (big - (1 + L.length + (3 + 5 * N))))))
              sep_apply Assn.free_add' (h + 1) L.length ((3 + 5 * N) + (r + (big - (1 + L.length + (3 + 5 * N)))))
              sep_apply Assn.free_add' (h + 1 + L.length) (3 + 5 * N) (r + (big - (1 + L.length + (3 + 5 * N))))
              sep_apply Assn.free_add' (h + 1 + L.length + (3 + 5 * N)) r (big - (1 + L.length + (3 + 5 * N)))
              sep_step -- x := x1 - 1
              sep_step -- progPtr := hp + 1
              sep_step from (h + 1) -- codeLenC := loadCodeP(progPtr)
              sep_step -- buf := progPtr + codeLenC
              subst hbuf
              sep_apply free_le_block_cfd (h + 1 + L.length) (3 + 5 * N)
              have hvalL : CodeProgValid L := codeArr_valid c
              -- encoded parameter fits in a word
              have hX_w : encodeDynParam (k, numColors, code) < 2 ^ w := by
                change Nat.pair k (Nat.pair numColors (Encodable.encode code)) < 2 ^ w; wr_omega
              sep_step from (L, encodeDynParam (k, numColors, code), N) -- res := evalCapP(progPtr, x, N, buf)
              have hres_iff : res = 0 ↔ ¬ minCodeCap c hc (encodeDynParam (k, numColors, code)) ≤ N := by
                rw [hres]
                cases hrm : runMachine L N (encodeDynParam (k, numColors, code)) with
                | none =>
                  have hlt := (runMachine_eq_none_iff c hc N (encodeDynParam (k, numColors, code))).mp hrm
                  exact ⟨fun _ => by wr_omega, fun _ => rfl⟩
                | some y =>
                  have hy := runMachine_sound hc hrm
                  subst hy
                  have hle := (runMachine_eq_some_iff c hc N (encodeDynParam (k, numColors, code))).mp hrm
                  exact ⟨fun h0 => (Nat.succ_ne_zero _ h0).elim, fun hnot => absurd hle hnot⟩
              have hfold :
                  Assn.list (h + 1) L * Assn.block (h + 1 + L.length) (3 + 5 * N) ≤
                  Assn.block (h + 1) (h + 1 + L.length + 3 + 5 * N - (h + 1)) := by
                calc _ ≤ Assn.block (h + 1) L.length * Assn.block (h + 1 + L.length) (3 + 5 * N) :=
                      Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
                  _ = Assn.block (h + 1) (h + 1 + L.length + 3 + 5 * N - (h + 1)) := by
                      rw [← Assn.block_add]; congr 1; wr_omega
              sep_step -- if res == 0
              · have hnot : ¬ max (codeBase c) (minCodeCap c hc (encodeDynParam (k, numColors, code))) ≤ N := by
                  have := hres_iff.mp hcond_6; wr_omega
                sep_step -- mem[hp] := 0
                sep_run
                rw [ite_eq_right hnot, show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
                  show h + 1 + L.length + (3 + 5 * N) = h + 1 + L.length + 3 + 5 * N by wr_omega]
                sep_apply hfold
                sep_entail
                unfold cappedFitsDynCost; dsimp only; wr_omega
              · have hok_th : max (codeBase c) (minCodeCap c hc (encodeDynParam (k, numColors, code))) ≤ N := by
                  have hle : minCodeCap c hc (encodeDynParam (k, numColors, code)) ≤ N := by
                    by_contra hgt; exact hcond_6 (hres_iff.mpr hgt)
                  wr_omega
                sep_step -- mem[hp] := 1
                sep_run
                rw [ite_eq_left hok_th, show ((List.replicate 1 0).set 0 1) = [1] by rfl, Assn.list_singleton,
                  show h + 1 + L.length + (3 + 5 * N) = h + 1 + L.length + 3 + 5 * N by wr_omega]
                sep_apply hfold
                sep_entail
                unfold cappedFitsDynCost; dsimp only; wr_omega

/-! ## Section 5: Linkable module and public existence theorem -/

private def cappedFitsDynMod (c : Nat.Partrec.Code) : Module String :=
  ⟨folioApexCodeEvalMod.procs ++
    [("cfDynGeBase", fun _ => checkGeConstAux (codeBase c)),
     ("cfDynEncList", fun idx => encodeListCapped (idx "folioApexWramPairCapped")),
     ("cfDynLoadCode", fun _ => writeConstListProc (codeArr c)),
     ("cfDynFits", fun idx =>
       cappedFitsDynProc (idx "cfDynGeBase") (idx "cfDynEncList")
         (idx "folioApexWramPairCapped") (idx "cfDynLoadCode") (idx "folioApexEvalCodeCapped"))]⟩

private lemma cappedFitsDynMod_noRand (c : Nat.Partrec.Code) : (cappedFitsDynMod c).NoRand := by
  intro q hq idx
  simp only [cappedFitsDynMod, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | rfl | rfl | rfl | rfl
  · exact folioApexCodeEvalMod_noRand q h idx
  · exact checkGeConstAux_noRand (codeBase c)
  · unfold encodeListCapped; wram_no_rand
  · exact writeConstListProc_noRand (codeArr c)
  · unfold cappedFitsDynProc; wram_no_rand

private lemma cappedFitsDynMod_names_nodup (c : Nat.Partrec.Code) :
    (cappedFitsDynMod c).names.Nodup := by
  have heq : (cappedFitsDynMod c).names =
      folioApexCodeEvalMod.names ++ ["cfDynGeBase", "cfDynEncList", "cfDynLoadCode", "cfDynFits"] := by
    simp [cappedFitsDynMod, Module.names]
  rw [heq]; unfold folioApexCodeEvalMod Module.names; decide

/-- **Capped-evaluation threshold tester for the dynamic MSO₂ contract (`Dyn.dynFitsSpec`).**

For every computable threshold `θ : ℕ × ℕ × List ℕ → ℕ`, there exist a computable threshold
`θ' : ℕ × ℕ × List ℕ → ℕ` dominating `θ`
(`max (codeBase c) (minCodeCap c hc (encodeDynParam q))`), a fixed space exponent `dFits = 1`
(`Dyn.dynFitsSpace 1 k numColors codeLen N = (k + numColors + codeLen + N + 2) ^ 2`), an
`AlmostLinear` time bound `T_f : ℕ × ℕ × List ℕ → ℕ → ℕ`, and one deterministic linkable
`Module String` with entry `fitsEntry` meeting `Dyn.dynFitsSpec w θ' dFits T_f` at every word
size `w`. -/
public theorem exists_dynFits_of_computable {θ : ℕ × ℕ × List ℕ → ℕ} (hθ : Computable θ) :
    ∃ (θ' : ℕ × ℕ × List ℕ → ℕ) (dFits dT : ℕ) (T_f : ℕ × ℕ × List ℕ → ℕ → ℕ)
      (m : Module String) (fitsEntry : String),
      Computable θ' ∧ (∀ q, θ q ≤ θ' q) ∧ AlmostLinear T_f ∧
      (∀ k numColors code N, T_f (k, numColors, code) N ≤ Dyn.dynFitsSpace dT k numColors code.length N) ∧
      m.NoRand ∧ m.names.Nodup ∧ fitsEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx fitsEntry) (Dyn.dynFitsSpec w θ' dFits T_f) := by
  have hfn : Computable (fun z : ℕ => ((decodeDynParam z).map θ).getD 0) :=
    computable_dynFn hθ
  obtain ⟨c, hc0⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hfn.partrec)
  have hc : ∀ z, c.eval z = Part.some (((decodeDynParam z).map θ).getD 0) :=
    fun z => congrFun hc0 z
  let θ' : ℕ × ℕ × List ℕ → ℕ :=
    fun q => max (codeBase c) (minCodeCap c hc (encodeDynParam q))
  have hθ'_comp : Computable θ' :=
    primrec_max.to_comp.comp (Computable.const (codeBase c))
      ((computable_minCodeCap c hc).comp computable_encodeDynParam)
  have hθ_le : ∀ q, θ q ≤ θ' q := fun q => by
    dsimp [θ']
    calc θ q = ((decodeDynParam (encodeDynParam q)).map θ).getD 0 := (dynFn_encode θ q).symm
      _ ≤ minCodeCap c hc (encodeDynParam q) := le_minCodeCap_output c hc (encodeDynParam q)
      _ ≤ max (codeBase c) (minCodeCap c hc (encodeDynParam q)) := le_max_right _ _
  obtain ⟨dT, hdT⟩ := cappedFitsDynCost_le_dynFitsSpace c
  refine ⟨θ', 1, dT, cappedFitsDynCost c, cappedFitsDynMod c, "cfDynFits",
    hθ'_comp, hθ_le, cappedFitsDynCost_almostLinear c, hdT,
    cappedFitsDynMod_noRand c, cappedFitsDynMod_names_nodup c,
    by simp [cappedFitsDynMod, Module.names], fun w prog idx hPl => ?_⟩
  have hEvalMod := folioApexCodeEvalMod_meets (w := w)
    (fun n b hb => hPl n b (by simp [cappedFitsDynMod, hb]))
  have hGe := checkGeConst_meets (w := w)
    (hPl "cfDynGeBase" (fun _ => checkGeConstAux (codeBase c)) (by simp [cappedFitsDynMod]))
  have hEnc := encodeListCapped_meets (w := w)
    (hPl "cfDynEncList" (fun i => encodeListCapped (i "folioApexWramPairCapped"))
      (by simp [cappedFitsDynMod])) hEvalMod.1
  have hLoad := writeConstListProc_meets (w := w) (codeArr c)
    (hPl "cfDynLoadCode" (fun _ => writeConstListProc (codeArr c)) (by simp [cappedFitsDynMod]))
  exact cappedFitsDyn_meets c hc
    (hPl "cfDynFits" (fun i => cappedFitsDynProc (i "cfDynGeBase") (i "cfDynEncList")
      (i "folioApexWramPairCapped") (i "cfDynLoadCode") (i "folioApexEvalCodeCapped"))
      (by simp [cappedFitsDynMod]))
    hGe hEnc hEvalMod.1 hLoad hEvalMod.2.2.1

end MinorDecomp
