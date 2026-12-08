module

public import MinorDecomp.Drivers.DecomposeTop
import WordRAM.Exec
import WordRAM.Sep.Entry
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Core driver theorem for Theorem 2.1 (`Decompose(G, H)`)

This file proves `decomposeProg_runs_at_wordSize`, which verifies the linked deterministic word-RAM
program `decomposeProg` at every word size `w ≥ wordSize c (H.encode ++ G.encode)` for one fixed
constant `c` independent of `H` and `G`, together with its almost-linear time bound, linear output
size bound, and call-stack depth bound (`RunsToD`). `MinorDecomp/Drivers/DecomposeNonRec.lean`
compiles this program without recursion to prove `theorem_2_1_of_widthContract` and
`theorem_2_1_of_contracts`.

Procedure `0` (`decomposeTop`) calls `"dec:main"` (`decomposeMain`) and, if it returns `0` (the
threshold tests fail), calls `"dec:small"` (`decomposeSmall`) directly. All structural (`β`),
output-size (`D`), and time (`C`) bounds are explicit computable functions of `H.encode` (and `k`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Planarity
open scoped Classical

/-! ## Determinism of `RunsTo` and entry bridge for `decomposeMain` -/

/-- For fixed `(w, p, input, ω)`, `RunsTo` determines the output and step count uniquely. -/
theorem runsTo_unique {w : ℕ} {p : Program} {input : List ℕ} {ω : ℕ → Bool}
    {out₁ out₂ : List ℕ} {cost₁ cost₂ : ℕ}
    (h₁ : RunsTo w p input ω out₁ cost₁) (h₂ : RunsTo w p input ω out₂ cost₂) :
    out₁ = out₂ ∧ cost₁ = cost₂ := by
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  have hmono : ∀ {f f' r}, run w p ω input f = some r → f ≤ f' → run w p ω input f' = some r := by
    intro f f' r h hle
    unfold run at h ⊢
    cases he : exec w p ω f (.call 0 0 [.const input.length])
        { mem := initMem input, regs := fun _ => 0, pos := 0 } with
    | none => simp [he] at h
    | some v => rw [exec_fuel_mono he hle]; simpa [he] using h
  have h1 := hmono hf₁ (le_max_left f₁ f₂)
  have h2 := hmono hf₂ (le_max_right f₁ f₂)
  rw [h1] at h2
  injection h2 with hpair
  exact Prod.mk.inj hpair

/-- Operational bridge for `"dec:main"` (`decomposeMain`): from
`Meets w p f (decomposeMainSpec w β Fit Fails Time OutLen)`, on `H.encode ++ G.encode`, the body
of `f` runs from `startState [inp.length] (initMem inp) 0`, returns `0` if and only if
`Fails H G`, preserves `inp` at address `0` when `Fails H G`, writes the answer at address `0`
otherwise, and costs at most `Time H G + 2`. -/
theorem runs_of_meets_decomposeMain {w f : ℕ} {p : Program} {β : List ℕ → ℕ}
    {Fit Fails : Graph → Graph → Prop} {Time OutLen : Graph → Graph → ℕ}
    (hp : Meets w p f (decomposeMainSpec w β Fit Fails Time OutLen))
    {H G : Graph} (hH : H.IsSimple) (hG : G.IsSimple) (hFit : Fit H G)
    (hlen : (H.encode ++ G.encode).length < 2 ^ w)
    (hwords : ∀ x ∈ H.encode ++ G.encode, x < 2 ^ w)
    (ω : ℕ → Bool) :
    let inp := H.encode ++ G.encode
    ∃ body o st' cost,
      p.procs[f]? = some body ∧
      Runs w p ω body (startState [inp.length] (initMem inp) 0) o st' cost ∧
      (o.value = 0 ↔ Fails H G) ∧
      (Fails H G → ListAt st'.mem 0 inp) ∧
      (¬ Fails H G → ∃ out, o.value = out.length ∧ 1 ≤ o.value ∧
        out.length ≤ OutLen H G ∧ IsDecompositionAnswer H G (β H.encode) out ∧
        ListAt st'.mem 0 out) ∧
      cost ≤ Time H G + 2 := by
  obtain ⟨body, hproc, ht⟩ := hp
  let inp := H.encode ++ G.encode
  have hlist : ListAt (initMem inp) 0 (inp ++ List.replicate (2 ^ w - inp.length) 0) :=
    listAt_append.mpr ⟨listAt_initMem inp, (zeroFrom_initMem inp).listAt_replicate (by wr_omega)⟩
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by
    simp only [List.length_append, List.length_replicate, inp]
    rw [List.length_append] at hlen; wr_omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem inp a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a inp.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [inp.length] = argRegs [inp.length]⌝ *
      (decomposeMainSpec w β Fit Fails Time OutLen).pre (H, G) [inp.length]) h (Time H G) :=
    Assn.pure_mul_apply.mpr
      ⟨rfl, Assn.pure_credits_apply.mpr ⟨⟨rfl, hH, hG, hFit⟩, by rw [sub_self]; exact hl⟩⟩
  obtain ⟨o, st', k, h', hrun, ⟨c', hq'⟩, hin', -, -, -, hk⟩ :=
    (ht (H, G) [inp.length]).runs
      (fun _ _ => Assn.noDebt_iSup fun res => by
        cases res
        · exact ((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_block _ _)
        · exact (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [inp.length] (initMem inp) 0) hpre hin hok
      (wordsOk_startState (by simpa [inp] using hlen) hmem) ω
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq'
  obtain ⟨res, hres⟩ := (Assn.iSup_apply _ _ _).mp hpost
  cases res with
  | none =>
    obtain ⟨h1a, h1b, c1a, c1b, hd1ab, rfl, -, hp1, -⟩ := hres
    obtain ⟨⟨hv0, hFails⟩, hlinp⟩ := Assn.pure_mul_apply.mp hp1
    have hat : ListAt st'.mem 0 inp :=
      Assn.listAt_of_list hlinp ((Heap.in_union hd1ab).mp ((Heap.in_union hd).mp hin').1).1
    exact ⟨body, o, st', k, hproc, hrun, ⟨fun _ => hFails, fun _ => hv0⟩,
      fun _ => hat, fun hnf => (hnf hFails).elim, by wr_omega⟩
  | some out =>
    obtain ⟨⟨hv, hvpos, hnf, hlen_out, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hres
    have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
    exact ⟨body, o, st', k, hproc, hrun,
      ⟨fun hv0 => by wr_omega, fun hf => (hnf hf).elim⟩,
      fun hf => (hnf hf).elim,
      fun _ => ⟨out, hv, hvpos, hlen_out, hgood, hat⟩,
      by wr_omega⟩

/-- From `Meets w p 0 (decomposeEntrySpec w β Fit Time OutLen)` to `RunsTo` on `H.encode ++ G.encode`. -/
theorem runsTo_of_meets_decomposeEntry {w : ℕ} {p : Program} {β : List ℕ → ℕ}
    {Fit : Graph → Graph → Prop} {Time OutLen : Graph → Graph → ℕ}
    (hp : Meets w p 0 (decomposeEntrySpec w β Fit Time OutLen))
    {H G : Graph} (hH : H.IsSimple) (hG : G.IsSimple) (hFit : Fit H G)
    (hlen : (H.encode ++ G.encode).length < 2 ^ w)
    (hwords : ∀ x ∈ H.encode ++ G.encode, x < 2 ^ w)
    (ω : ℕ → Bool) :
    ∃ out cost, RunsTo w p (H.encode ++ G.encode) ω out cost ∧
      IsDecompositionAnswer H G (β H.encode) out ∧
      out.length ≤ OutLen H G ∧
      cost ≤ Time H G + 2 := by
  obtain ⟨body, hproc, ht⟩ := hp
  let inp := H.encode ++ G.encode
  have hlist : ListAt (initMem inp) 0 (inp ++ List.replicate (2 ^ w - inp.length) 0) :=
    listAt_append.mpr ⟨listAt_initMem inp, (zeroFrom_initMem inp).listAt_replicate (by wr_omega)⟩
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by
    simp only [List.length_append, List.length_replicate, inp]
    rw [List.length_append] at hlen; wr_omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem inp a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a inp.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [inp.length] = argRegs [inp.length]⌝ *
      (decomposeEntrySpec w β Fit Time OutLen).pre (H, G) [inp.length]) h (Time H G) :=
    Assn.pure_mul_apply.mpr
      ⟨rfl, Assn.pure_credits_apply.mpr ⟨⟨rfl, hH, hG, hFit⟩, by rw [sub_self]; exact hl⟩⟩
  obtain ⟨o, st', k, h', hrun, ⟨c', hq'⟩, hin', -, -, -, hk⟩ :=
    (ht (H, G) [inp.length]).runs
      (fun _ _ => Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [inp.length] (initMem inp) 0) hpre hin hok
      (wordsOk_startState (by simpa [inp] using hlen) hmem) ω
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq'
  obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨hv, hlen_out, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  refine ⟨out, argsSize [.const inp.length] + k + 1, ?_, hgood, hlen_out, ?_⟩
  · refine runsTo_iff_exists_runs.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      runs_call_iff.mpr ⟨[inp.length], body, o, st', k,
        by
          simp only [evalArgs, Expr.eval, inp, List.length_append]
          rw [ite_eq_left (by simpa [List.length_append] using hlen)],
        hproc, hrun, rfl, rfl, rfl⟩, ?_⟩
    simp only [Function.update_self]
    refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    simpa using hat i (by simp at hi; wr_omega)
  · simp only [argsSize, Expr.size]
    wr_omega

/-! ## Elementary real-power bounds for the logarithmic `Grow` depth factor -/

private theorem natLog_add_one_le_rpow (n m : ℕ) (hm : 0 < m) :
    ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) * ((n : ℝ) + 2) ^ (1 / (m : ℝ)) := by
  let q := Nat.log 2 (n + 2) / m
  have hmul_le : m * q ≤ Nat.log 2 (n + 2) := Nat.mul_div_le (Nat.log 2 (n + 2)) m
  have hpow_nat : (2 ^ q) ^ m ≤ n + 2 := by
    rw [← Nat.pow_mul, Nat.mul_comm q m]
    exact (Nat.pow_le_pow_right (by decide) hmul_le).trans (Nat.pow_log_le_self 2 (by wr_omega))
  have hpow_real : ((2 ^ q : ℕ) : ℝ) ^ (m : ℝ) ≤ (n : ℝ) + 2 := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow_nat
  have h2q_le : ((2 ^ q : ℕ) : ℝ) ≤ ((n : ℝ) + 2) ^ (1 / (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hinv_nonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    have h1 := Real.rpow_le_rpow (by positivity) hpow_real hinv_nonneg
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h1
    exact h1
  have hlog_lt : Nat.log 2 (n + 2) < m * (q + 1) := by
    have := Nat.lt_mul_div_succ (Nat.log 2 (n + 2)) hm
    rw [Nat.mul_add, Nat.mul_one]
    exact this
  have hq_le_2q : q + 1 ≤ 2 * (2 ^ q) := by
    have h1 : q < 2 ^ q := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    wr_omega
  have hnat : Nat.log 2 (n + 2) + 1 ≤ 2 * m * 2 ^ q := by
    have : m * (q + 1) ≤ m * (2 * 2 ^ q) := Nat.mul_le_mul_left m hq_le_2q
    have : m * (2 * 2 ^ q) = 2 * m * 2 ^ q := by ring
    wr_omega
  calc ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ)
      ≤ ((2 * m * 2 ^ q : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = 2 * (m : ℝ) * ((2 ^ q : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 2 * (m : ℝ) * ((n : ℝ) + 2) ^ (1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left h2q_le (by positivity)

private theorem growCreditRank_add_one_le_rpow (R N k : ℕ) :
    ((growCreditRank (N * (3 * R)) + 1 : ℕ) : ℝ) ≤
      12 * ((3 * R + 3 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        ((N : ℝ) + 2) ^ (1 / (2 * ((k : ℝ) + 1))) := by
  have hrank : growCreditRank (N * (3 * R)) + 1 ≤ 3 * (Nat.log 2 (N * (3 * R)) + 1) :=
    growCreditRank_add_one_le _
  have hlog_prod : Nat.log 2 (N * (3 * R)) + 1 ≤ (3 * R + 3) * (Nat.log 2 (N + 2) + 1) := by
    by_cases h0 : N * (3 * R) = 0
    · rw [h0, Nat.log_zero_right]
      have : 1 ≤ Nat.log 2 (N + 2) + 1 := Nat.succ_pos _
      wr_nlinarith
    · have h1 : N * (3 * R) < (3 * R + 1) * (N + 2) := by wr_nlinarith
      have h2 : 3 * R + 1 < 2 ^ (3 * R + 1) := Nat.lt_two_pow_self
      have h3 : N + 2 < 2 ^ (Nat.log 2 (N + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have h4 : N * (3 * R) < 2 ^ (3 * R + 1 + (Nat.log 2 (N + 2) + 1)) := by
        rw [Nat.pow_add]
        exact h1.trans (Nat.mul_lt_mul'' h2 h3)
      have h5 : Nat.log 2 (N * (3 * R)) < 3 * R + 1 + (Nat.log 2 (N + 2) + 1) :=
        Nat.log_lt_of_lt_pow h0 h4
      have h6 : 1 ≤ Nat.log 2 (N + 2) + 1 := Nat.succ_pos _
      wr_nlinarith
  have hnat : growCreditRank (N * (3 * R)) + 1 ≤
      3 * (3 * R + 3) * (Nat.log 2 (N + 2) + 1) := by
    calc growCreditRank (N * (3 * R)) + 1
        ≤ 3 * (Nat.log 2 (N * (3 * R)) + 1) := hrank
      _ ≤ 3 * ((3 * R + 3) * (Nat.log 2 (N + 2) + 1)) := Nat.mul_le_mul_left 3 hlog_prod
      _ = 3 * (3 * R + 3) * (Nat.log 2 (N + 2) + 1) := by ring
  have hlog_r := natLog_add_one_le_rpow N (2 * (k + 1)) (by wr_omega)
  have hm_cast : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
  rw [hm_cast] at hlog_r
  calc ((growCreditRank (N * (3 * R)) + 1 : ℕ) : ℝ)
      ≤ ((3 * (3 * R + 3) * (Nat.log 2 (N + 2) + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = 3 * ((3 * R + 3 : ℕ) : ℝ) * ((Nat.log 2 (N + 2) + 1 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 3 * ((3 * R + 3 : ℕ) : ℝ) *
          (2 * (2 * ((k : ℝ) + 1)) * ((N : ℝ) + 2) ^ (1 / (2 * ((k : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left hlog_r (by positivity)
    _ = 12 * ((3 * R + 3 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          ((N : ℝ) + 2) ^ (1 / (2 * ((k : ℝ) + 1))) := by push_cast; ring

/-! ## Envelope helper for converting a family of `k`-indexed bounds to `AlmostLinear` -/

private noncomputable def costEnvelope (C : List ℕ → ℕ → ℕ) (target : List ℕ) (N : ℕ) : ℕ :=
  sSup {t : ℕ | ∀ k : ℕ, (t : ℝ) ≤ (C target k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))}

private theorem costEnvelope_bddAbove (C : List ℕ → ℕ → ℕ) (target : List ℕ) (N : ℕ) :
    BddAbove {t : ℕ | ∀ k : ℕ, (t : ℝ) ≤ (C target k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))} := by
  refine ⟨C target 0 * (N + 2) ^ 2, fun t ht => ?_⟩
  have h0 := ht 0
  simp only [Nat.cast_zero, zero_add, div_one] at h0
  have hr : ((N : ℝ) + 2) ^ ((1 : ℝ) + 1) = (((N + 2) ^ 2 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    push_cast; rfl
  rw [hr] at h0
  exact_mod_cast h0

private theorem costEnvelope_almostLinear {C : List ℕ → ℕ → ℕ} (hC : Computable₂ C) :
    AlmostLinear (costEnvelope C) := by
  refine ⟨C, hC, fun target N k => ?_⟩
  let S := {t : ℕ | ∀ j : ℕ, (t : ℝ) ≤ (C target j : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1))}
  have hne : S.Nonempty := ⟨0, fun j => by simp only [Nat.cast_zero]; positivity⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hne (costEnvelope_bddAbove C target N)
  exact hmem k

private theorem le_costEnvelope {C : List ℕ → ℕ → ℕ} {target : List ℕ} {N cost : ℕ}
    (h : ∀ k : ℕ, (cost : ℝ) ≤ (C target k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))) :
    cost ≤ costEnvelope C target N :=
  le_csSup (costEnvelope_bddAbove C target N) h

/-! ## Computability helpers -/

private theorem computable_targetN : Computable (fun t : List ℕ => t.getD 0 0) :=
  (Primrec.list_getD 0).to_comp.comp Computable.id (Computable.const 0)

private theorem computable_widthTestBound : Computable widthTestBound := by
  unfold widthTestBound
  exact Primrec.nat_mul.to_comp.comp (Computable.const 3)
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1))

private theorem computable_growOutputCoeff {R L : List ℕ → ℕ}
    (hR : Computable R) (hL : Computable L) :
    Computable (fun t => growOutputCoeff (R t) (L t)) := by
  unfold growOutputCoeff
  have hR2 : Computable (fun t => 36 * R t * R t) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 36) hR) hR
  have h6R : Computable (fun t => 6 * R t) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 6) hR
  have hL1 : Computable (fun t => L t + 1) :=
    Primrec.nat_add.to_comp.comp hL (Computable.const 1)
  have hmid : Computable (fun t => 36 * R t * R t + 6 * R t + 6) :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hR2 h6R) (Computable.const 6)
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp hL1 hmid) (Computable.const 10)

private theorem computable_decomposeBeta {R β_sp β_sm : List ℕ → ℕ}
    (hR : Computable R) (hβ_sp : Computable β_sp) (hβ_sm : Computable β_sm) :
    Computable (decomposeBeta R β_sp β_sm) := by
  unfold decomposeBeta
  have h1 : Computable (fun t => max (6 * R t) (β_sp t)) :=
    Primrec.nat_max.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 6) hR) hβ_sp
  have h2 : Computable (fun t : List ℕ => widthTestBound (planarForcingBound (t.getD 0 0))) :=
    computable_widthTestBound.comp (computable_planarForcingBound.comp computable_targetN)
  exact Primrec.nat_max.to_comp.comp h1 (Primrec.nat_max.to_comp.comp h2 hβ_sm)

/-! ## Word-size / polynomial capacity helpers -/

private theorem le_foldr_max_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

private theorem pow_le_pow_of_le_base_sq {x M d : ℕ} (_hM : 2 ≤ M) (hx : x ≤ M ^ 2) :
    x ^ d ≤ M ^ (2 * d) := by
  calc x ^ d ≤ (M ^ 2) ^ d := Nat.pow_le_pow_left hx d
    _ = M ^ (2 * d) := (pow_mul M 2 d).symm

private theorem growForest_poly_space {R d_sp : ℕ} {G : Graph}
    (hR : R ≤ (G.size + 2) ^ d_sp) :
    let B := G.size + 2
    6 + 2 * growForestHeapBudget R (B ^ d_sp) G ≤ B ^ (2 * d_sp + 16) ∧
    growForestSpace R (B ^ d_sp) G ≤ B ^ (2 * d_sp + 17) := by
  intro B
  have hB2 : 2 ≤ B := by dsimp only [B]; wr_omega
  have hBpos : 0 < B := by wr_omega
  have hBd : 1 ≤ B ^ d_sp := Nat.one_le_pow _ _ hBpos
  have hR' : R ≤ B ^ d_sp := hR
  have hsc : growSpaceCoeff R (B ^ d_sp) ≤ B ^ (d_sp + 8) := by
    unfold growSpaceCoeff
    have h1 : 17 * (6 * R + 1) + 20 + 2 * B ^ d_sp ≤ 141 * B ^ d_sp := by wr_omega
    have h2 : 141 ≤ B ^ 8 :=
      (by decide : 141 ≤ 2 ^ 8).trans (Nat.pow_le_pow_left hB2 8)
    calc 17 * (6 * R + 1) + 20 + 2 * B ^ d_sp
        ≤ 141 * B ^ d_sp := h1
      _ ≤ B ^ 8 * B ^ d_sp := Nat.mul_le_mul_right _ h2
      _ = B ^ (d_sp + 8) := by rw [← Nat.pow_add, Nat.add_comm 8]
  have hrank : growCreditRank (G.n * (3 * R)) + 1 ≤ B ^ (d_sp + 5) := by
    have h1 := growCreditRank_add_one_le (G.n * (3 * R))
    have hlog : Nat.log 2 (G.n * (3 * R)) ≤ G.n * (3 * R) := Nat.log_le_self 2 _
    have hGn : G.n ≤ B := by dsimp only [B, Graph.size]; wr_omega
    have hprod : G.n * (3 * R) ≤ 3 * B ^ (d_sp + 1) := by
      have : G.n * R ≤ B * B ^ d_sp := Nat.mul_le_mul hGn hR'
      rw [pow_succ']
      wr_nlinarith
    have hBd1 : 1 ≤ B ^ (d_sp + 1) := Nat.one_le_pow _ _ hBpos
    have hlin : 3 * (Nat.log 2 (G.n * (3 * R)) + 1) ≤ 12 * B ^ (d_sp + 1) := by wr_nlinarith
    have h12 : 12 ≤ B ^ 4 :=
      (by decide : 12 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB2 4)
    calc growCreditRank (G.n * (3 * R)) + 1
        ≤ 12 * B ^ (d_sp + 1) := h1.trans hlin
      _ ≤ B ^ 4 * B ^ (d_sp + 1) := Nat.mul_le_mul_right _ h12
      _ = B ^ (d_sp + 5) := by rw [← Nat.pow_add, show 4 + (d_sp + 1) = d_sp + 5 by wr_omega]
  have hbud : growForestHeapBudget R (B ^ d_sp) G ≤ B ^ (2 * d_sp + 14) := by
    unfold growForestHeapBudget
    have hsz : G.size ≤ B := by dsimp only [B]; wr_omega
    calc growSpaceCoeff R (B ^ d_sp) * G.size * (growCreditRank (G.n * (3 * R)) + 1)
        ≤ B ^ (d_sp + 8) * B * B ^ (d_sp + 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul hsc hsz) hrank
      _ = B ^ (2 * d_sp + 14) := by
          rw [← pow_succ, ← Nat.pow_add, show d_sp + 8 + 1 + (d_sp + 5) = 2 * d_sp + 14 by wr_omega]
  have h6_2 : 6 + 2 * growForestHeapBudget R (B ^ d_sp) G ≤ B ^ (2 * d_sp + 16) := by
    have h6 : 6 ≤ 2 * B ^ (2 * d_sp + 14) := by
      have : 4 ≤ B ^ (2 * d_sp + 14) :=
        (by decide : 4 ≤ 2 ^ 2).trans
          ((Nat.pow_le_pow_left hB2 2).trans (Nat.pow_le_pow_right hBpos (by wr_omega)))
      wr_omega
    have h4 : 4 ≤ B ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hB2 2)
    calc 6 + 2 * growForestHeapBudget R (B ^ d_sp) G
        ≤ 4 * B ^ (2 * d_sp + 14) := by wr_omega
      _ ≤ B ^ 2 * B ^ (2 * d_sp + 14) := Nat.mul_le_mul_right _ h4
      _ = B ^ (2 * d_sp + 16) := by
          rw [← Nat.pow_add, show 2 + (2 * d_sp + 14) = 2 * d_sp + 16 by wr_omega]
  have hsp : growForestSpace R (B ^ d_sp) G ≤ B ^ (2 * d_sp + 17) := by
    unfold growForestSpace
    have h16 : 16 * G.n + 12 * G.m + 40 ≤ 56 * B := by
      dsimp only [B, Graph.size]; wr_omega
    have h56 : 56 * B ≤ B ^ (2 * d_sp + 14) := by
      have h64 : 56 ≤ B ^ 6 := (by decide : 56 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left hB2 6)
      calc 56 * B ≤ B ^ 6 * B := Nat.mul_le_mul_right B h64
        _ = B ^ 7 := by rw [← pow_succ]
        _ ≤ B ^ (2 * d_sp + 14) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have h8 : 8 ≤ B ^ 3 := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hB2 3)
    calc 16 * G.n + 12 * G.m + 3 * growForestHeapBudget R (B ^ d_sp) G + 40
        ≤ 4 * B ^ (2 * d_sp + 14) := by wr_omega
      _ ≤ 8 * B ^ (2 * d_sp + 14) := by wr_omega
      _ ≤ B ^ 3 * B ^ (2 * d_sp + 14) := Nat.mul_le_mul_right _ h8
      _ = B ^ (2 * d_sp + 17) := by
          rw [← Nat.pow_add, show 3 + (2 * d_sp + 14) = 2 * d_sp + 17 by wr_omega]
  exact ⟨h6_2, hsp⟩

/-! ## Proof of Theorem 2.1 from module contracts -/

/-- Fixed scratch-space exponent `E` used by `decomposeProg`, depending only on the polynomial
contract exponents `d_sp`, `d_wt`, and `d_rm`. -/
def decomposeScratchExp (d_sp d_wt d_rm : ℕ) : ℕ :=
  max (2 * d_sp + 16) (max (max d_wt 1 + 4) (max (3 * d_rm) 5))

set_option maxHeartbeats 1200000 in
/-- Core driver theorem for Theorem 2.1 at every word size `w ≥ wordSize c (H.encode ++ G.encode)`,
taking the unpacked components of `SplitContract`, `WidthTestContract`, and `RootedMinorContract`.
In addition to the halting run, answer validity, almost-linear time bound, and linear output bound,
it provides the call-stack depth bound `RunsToD` via `decomposeProg_runsToD`. -/
theorem decomposeProg_runs_at_wordSize
    (R β_sp L θ_sp : List ℕ → ℕ) (d_sp dF_sp : ℕ) (T_sp T_fsp T_bsp : List ℕ → ℕ → ℕ)
    (hR_comp : Computable R) (hβsp_comp : Computable β_sp) (hL_comp : Computable L)
    (hθsp_comp : Computable θ_sp)
    (hTsp_al : AlmostLinear T_sp) (hTfsp_al : AlmostLinear T_fsp) (hTbsp_al : AlmostLinear T_bsp)
    (hR_pos : ∀ target, 0 < R target)
    (hSp_poly : ∀ target N, θ_sp target ≤ N →
      R target ≤ (N + 2) ^ d_sp ∧ β_sp target ≤ (N + 2) ^ d_sp ∧
      (∀ n ≤ N, T_sp target n ≤ (N + 2) ^ d_sp) ∧ T_bsp target N ≤ (N + 2) ^ d_sp)
    (mSp : Module String) (spEntry spFits spBound : String)
    (hSp_nr : mSp.NoRand) (hSp_nd : mSp.names.Nodup)
    (hSp_meets : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mSp.Placed p idx →
      Meets w p (idx spEntry) (splitSpec w R β_sp L T_sp) ∧
      Meets w p (idx spFits) (splitFitsSpec w θ_sp dF_sp T_fsp) ∧
      Meets w p (idx spBound) (splitBoundSpec w R β_sp T_bsp))
    (C_wt θ_wt : ℕ → ℕ) (d_wt dF_wt : ℕ) (T_fwt : ℕ → ℕ → ℕ)
    (hCwt_comp : Computable C_wt) (hθwt_comp : Computable θ_wt) (hTfwt_al : AlmostLinear T_fwt)
    (hWT_poly : ∀ k N, θ_wt k ≤ N → C_wt k * (N + 1) ≤ (N + 2) ^ d_wt)
    (mWT : Module String) (wtEntry wtFits : String)
    (hWT_nr : mWT.NoRand) (hWT_nd : mWT.names.Nodup)
    (hWT_meets : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mWT.Placed p idx →
      Meets w p (idx wtEntry) (widthTestSpec w C_wt) ∧
      Meets w p (idx wtFits) (thresholdFitsSpec w θ_wt dF_wt T_fwt))
    (T_rm : ℕ × ℕ → ℕ → ℕ) (m_rm T_m_rm : ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ)
    (d_rm dF_rm : ℕ) (T_frm : ℕ × ℕ → ℕ → ℕ)
    (hTrm_al : AlmostLinear T_rm) (hθrm_comp : Computable θ_rm) (hTfrm_al : AlmostLinear T_frm)
    (hRM_poly : ∀ a d N, θ_rm (a, d) ≤ N →
      (∀ n ≤ N, T_rm (a, d) n ≤ (N + 2) ^ d_rm) ∧ m_rm a ≤ (N + 2) ^ d_rm ∧
      T_m_rm a ≤ (N + 2) ^ d_rm)
    (mRM : Module String) (rmFolio rmQuery rmGraph rmBound rmFits : String)
    (hRM_nr : mRM.NoRand) (hRM_nd : mRM.names.Nodup)
    (hRM_meets : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mRM.Placed p idx →
      Meets w p (idx rmFolio) (rootedFolioSpec w T_rm) ∧
      Meets w p (idx rmQuery) (rootedQuerySpec w T_rm) ∧
      Meets w p (idx rmGraph) (rootedGraphSpec w m_rm T_rm) ∧
      Meets w p (idx rmBound) (rootedBoundSpec w m_rm T_m_rm) ∧
      Meets w p (idx rmFits) (thresholdFitsSpec2 w θ_rm dF_rm T_frm)) :
    ∃ (c : ℕ) (β D_out : List ℕ → ℕ) (T_tot : List ℕ → ℕ → ℕ) (P : Program),
      Computable β ∧ Computable D_out ∧ AlmostLinear T_tot ∧ P.IsDeterministic ∧
      ∀ (H G : Graph), H.IsSimple → G.IsSimple →
        ∀ (ω : ℕ → Bool) (w : ℕ), wordSize c (H.encode ++ G.encode) ≤ w →
          ∃ out cost,
            RunsTo w P (H.encode ++ G.encode) ω out cost ∧
            RunsToD w P
              (decomposeMainTime (decomposeScratchExp d_sp d_wt d_rm) dF_wt R L
                θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                ((G.size + 2) ^ d_sp) H G + 19)
              (H.encode ++ G.encode) ω out cost ∧
            IsDecompositionAnswer H G (β H.encode) out ∧
            cost ≤ T_tot H.encode G.size ∧
            out.length ≤ D_out H.encode * (G.size + 1) := by
  -- Fixed exponents `E` (scratch space) and `c` (word size), independent of `H` and `G`.
  let E : ℕ := decomposeScratchExp d_sp d_wt d_rm
  let D_pow : ℕ :=
    max (2 * E)
      (max (4 * (dF_rm + 1))
        (max (4 * (dF_wt + 1))
          (max (4 * (dF_sp + 1))
            (max (2 * (2 * d_sp + 17))
              (max (2 * (max d_wt 1 + 4))
                (max (6 * d_rm) (2 * d_sp + 12)))))))
  let c : ℕ := D_pow + 3
  -- Computable joint threshold `θ_tot` for the small-input fallback.
  let targetN : List ℕ → ℕ := fun t => t.getD 0 0
  let forcingOf : List ℕ → ℕ := fun t => planarForcingBound (targetN t)
  have hforcing_comp : Computable forcingOf :=
    computable_planarForcingBound.comp computable_targetN
  let θ_tot : List ℕ → ℕ := decomposeThreshold θ_rm θ_wt θ_sp
  have hθtot_comp : Computable θ_tot := by
    unfold θ_tot decomposeThreshold
    exact Primrec.nat_max.to_comp.comp
      (hθrm_comp.comp (Computable.pair (Computable.const 0) computable_targetN))
      (Primrec.nat_max.to_comp.comp
        (Primrec.nat_max.to_comp.comp hforcing_comp (hθwt_comp.comp hforcing_comp))
        hθsp_comp)
  -- Computable structural bound `β`.
  let β : List ℕ → ℕ := decomposeBeta R β_sp θ_tot
  have hβ_comp : Computable β := computable_decomposeBeta hR_comp hβsp_comp hθtot_comp
  -- Computable linear output-size constant `D`.
  let D_out : List ℕ → ℕ := fun t =>
    max 3 (max (encodedTargetSize t + 3)
      (max (2 * C_wt (forcingOf t) + 2)
        (max (growOutputCoeff (R t) (L t))
          (2 * encodedTargetSize t + 15))))
  have hDout_comp : Computable D_out := by
    have h1 : Computable (fun t => encodedTargetSize t + 3) :=
      Primrec.nat_add.to_comp.comp computable_encodedTargetSize (Computable.const 3)
    have h2 : Computable (fun t => 2 * C_wt (forcingOf t) + 2) :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) (hCwt_comp.comp hforcing_comp))
        (Computable.const 2)
    have h3 : Computable (fun t => growOutputCoeff (R t) (L t)) :=
      computable_growOutputCoeff hR_comp hL_comp
    have h4 : Computable (fun t => 2 * encodedTargetSize t + 15) :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) computable_encodedTargetSize)
        (Computable.const 15)
    exact Primrec.nat_max.to_comp.comp (Computable.const 3)
      (Primrec.nat_max.to_comp.comp h1
        (Primrec.nat_max.to_comp.comp h2 (Primrec.nat_max.to_comp.comp h3 h4)))
  -- Build computable time constant `C_tot = C_nonGrow + C_grow`.
  let rowsOf : List ℕ → ℕ := fun t => t.length + targetN t + 2
  have hrows_comp : Computable rowsOf :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Primrec.list_length.to_comp computable_targetN)
      (Computable.const 2)
  let rmPair : List ℕ → ℕ × ℕ := fun t => (0, targetN t)
  have hrmPair_comp : Computable rmPair :=
    Computable.pair (Computable.const 0) computable_targetN
  let T_nonGrow : List ℕ → ℕ → ℕ := fun t N =>
    (20 * E + 20) + (20 * (dF_wt + 1) + 20) +
    (80 * (encodedTargetSize t + 2)) + 8300 * (encodedTargetSize t + 1) +
    T_frm (rmPair t) (1 * N + rowsOf t) + 500 +
    (1150 * targetN t + T_fwt (forcingOf t) N + 200) +
    T_fsp t N +
    (118 * T_rm (rmPair t) (1 * N + rowsOf t) + 17 * t.length + 350) +
    ((18 * C_wt (forcingOf t) + 160 + 17 * (2 * C_wt (forcingOf t) + 2)) * (N + 1) + 100) +
    (T_bsp t N + (178 * (6 * R t + 1) + 234 * growOutputCoeff (R t) (L t) + 2500) * (N + 1) + 2100) +
    (smallFallbackTimeCap θ_tot t + 150) + 2
  have hT_nonGrow_al : AlmostLinear T_nonGrow := by
    have ha1 : AlmostLinear (fun t _ =>
        (20 * E + 20) + (20 * (dF_wt + 1) + 20) +
        80 * (encodedTargetSize t + 2) + 8300 * (encodedTargetSize t + 1) + 500 +
        (1150 * targetN t + 200) + (17 * t.length + 350) + 100 + 2100 +
        (smallFallbackTimeCap θ_tot t + 150) + 2) := by
      apply AlmostLinear.of_computable_const
      have hsz := computable_encodedTargetSize
      have hsm := computable_smallFallbackTimeCap hθtot_comp
      exact Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp
            (Primrec.nat_add.to_comp.comp
              (Primrec.nat_add.to_comp.comp
                (Primrec.nat_add.to_comp.comp
                  (Primrec.nat_add.to_comp.comp
                    (Primrec.nat_add.to_comp.comp
                      (Primrec.nat_add.to_comp.comp
                        (Primrec.nat_add.to_comp.comp
                          (Computable.const (20 * E + 20))
                          (Computable.const (20 * (dF_wt + 1) + 20)))
                        (Primrec.nat_mul.to_comp.comp (Computable.const 80)
                          (Primrec.nat_add.to_comp.comp hsz (Computable.const 2))))
                      (Primrec.nat_mul.to_comp.comp (Computable.const 8300)
                        (Primrec.nat_add.to_comp.comp hsz (Computable.const 1))))
                    (Computable.const 500))
                  (Primrec.nat_add.to_comp.comp
                    (Primrec.nat_mul.to_comp.comp (Computable.const 1150) computable_targetN)
                    (Computable.const 200)))
                (Primrec.nat_add.to_comp.comp
                  (Primrec.nat_mul.to_comp.comp (Computable.const 17) Primrec.list_length.to_comp)
                  (Computable.const 350)))
              (Computable.const 100))
            (Computable.const 2100))
          (Primrec.nat_add.to_comp.comp hsm (Computable.const 150)))
        (Computable.const 2)
    have ha2 : AlmostLinear (fun t N => T_frm (rmPair t) (1 * N + rowsOf t)) :=
      (hTfrm_al.comp_param hrmPair_comp).comp_size_linear (Computable.const 1) hrows_comp
    have ha3 : AlmostLinear (fun t N => T_fwt (forcingOf t) N) :=
      hTfwt_al.comp_param hforcing_comp
    have ha4 : AlmostLinear T_fsp := hTfsp_al
    have ha5 : AlmostLinear (fun t N => 118 * T_rm (rmPair t) (1 * N + rowsOf t)) :=
      ((hTrm_al.comp_param hrmPair_comp).comp_size_linear (Computable.const 1) hrows_comp).const_mul 118
    have ha6 : AlmostLinear T_bsp := hTbsp_al
    have hcoeff_lin : Computable (fun t =>
        (18 * C_wt (forcingOf t) + 160 + 17 * (2 * C_wt (forcingOf t) + 2)) +
        (178 * (6 * R t + 1) + 234 * growOutputCoeff (R t) (L t) + 2500)) := by
      have hA : Computable (fun t => 18 * C_wt (forcingOf t) + 160 + 17 * (2 * C_wt (forcingOf t) + 2)) :=
        Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp
            (Primrec.nat_mul.to_comp.comp (Computable.const 18) (hCwt_comp.comp hforcing_comp))
            (Computable.const 160))
          (Primrec.nat_mul.to_comp.comp (Computable.const 17)
            (Primrec.nat_add.to_comp.comp
              (Primrec.nat_mul.to_comp.comp (Computable.const 2) (hCwt_comp.comp hforcing_comp))
              (Computable.const 2)))
      have hB : Computable (fun t => 178 * (6 * R t + 1) + 234 * growOutputCoeff (R t) (L t) + 2500) :=
        Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp
            (Primrec.nat_mul.to_comp.comp (Computable.const 178)
              (Primrec.nat_add.to_comp.comp
                (Primrec.nat_mul.to_comp.comp (Computable.const 6) hR_comp) (Computable.const 1)))
            (Primrec.nat_mul.to_comp.comp (Computable.const 234)
              (computable_growOutputCoeff hR_comp hL_comp)))
          (Computable.const 2500)
      exact Primrec.nat_add.to_comp.comp hA hB
    have ha7 : AlmostLinear (fun t N =>
        ((18 * C_wt (forcingOf t) + 160 + 17 * (2 * C_wt (forcingOf t) + 2)) +
          (178 * (6 * R t + 1) + 234 * growOutputCoeff (R t) (L t) + 2500)) * N +
        ((18 * C_wt (forcingOf t) + 160 + 17 * (2 * C_wt (forcingOf t) + 2)) +
          (178 * (6 * R t + 1) + 234 * growOutputCoeff (R t) (L t) + 2500))) :=
      AlmostLinear.linear hcoeff_lin hcoeff_lin
    refine AlmostLinear.of_le (fun t N => ?_) ((((((ha1.add ha2).add ha3).add ha4).add ha5).add ha6).add ha7)
    dsimp only [T_nonGrow]
    have hmul : (18 * C_wt (forcingOf t) + 160 + 17 * (2 * C_wt (forcingOf t) + 2)) * (N + 1) +
        (178 * (6 * R t + 1) + 234 * growOutputCoeff (R t) (L t) + 2500) * (N + 1) =
        ((18 * C_wt (forcingOf t) + 160 + 17 * (2 * C_wt (forcingOf t) + 2)) +
          (178 * (6 * R t + 1) + 234 * growOutputCoeff (R t) (L t) + 2500)) * N +
        ((18 * C_wt (forcingOf t) + 160 + 17 * (2 * C_wt (forcingOf t) + 2)) +
          (178 * (6 * R t + 1) + 234 * growOutputCoeff (R t) (L t) + 2500)) := by ring
    wr_omega
  obtain ⟨C_ng, hCng_comp, hCng_bound⟩ := hT_nonGrow_al
  obtain ⟨C_sp, hCsp_comp, hCsp_bound⟩ := hTsp_al
  -- Computable constant `C_grow` for the recursive `Grow` term.
  let C_grow : List ℕ → ℕ → ℕ := fun t k =>
    (428 * (C_sp t (2 * k + 1) * (6 * R t + 3) + 1) +
      (178 * (6 * R t + 1) + 2400) * (6 * R t + 1) + 3010) *
    (12 * (3 * R t + 3) * (k + 1))
  have hCgrow_comp : Computable₂ C_grow := by
    have h2k1 : Computable₂ (fun (_ : List ℕ) (k : ℕ) => 2 * k + 1) :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)
        (Computable.const 1)
    have hCsp2 : Computable₂ (fun t k => C_sp t (2 * k + 1)) :=
      hCsp_comp.comp Computable.fst h2k1
    have hRt : Computable₂ (fun (t : List ℕ) (_ : ℕ) => R t) := hR_comp.comp Computable.fst
    have h6R3 : Computable₂ (fun (t : List ℕ) (_ : ℕ) => 6 * R t + 3) :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 6) hRt) (Computable.const 3)
    have h6R1 : Computable₂ (fun (t : List ℕ) (_ : ℕ) => 6 * R t + 1) :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 6) hRt) (Computable.const 1)
    have hA : Computable₂ (fun t k =>
        428 * (C_sp t (2 * k + 1) * (6 * R t + 3) + 1) +
          (178 * (6 * R t + 1) + 2400) * (6 * R t + 1) + 3010) :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 428)
            (Primrec.nat_add.to_comp.comp
              (Primrec.nat_mul.to_comp.comp hCsp2 h6R3) (Computable.const 1)))
          (Primrec.nat_mul.to_comp.comp
            (Primrec.nat_add.to_comp.comp
              (Primrec.nat_mul.to_comp.comp (Computable.const 178) h6R1)
              (Computable.const 2400))
            h6R1))
        (Computable.const 3010)
    have hB : Computable₂ (fun t k => 12 * (3 * R t + 3) * (k + 1)) :=
      Primrec.nat_mul.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 12)
          (Primrec.nat_add.to_comp.comp
            (Primrec.nat_mul.to_comp.comp (Computable.const 3) hRt) (Computable.const 3)))
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1))
    exact Primrec.nat_mul.to_comp.comp hA hB
  let C_tot : List ℕ → ℕ → ℕ := fun t k => C_ng t k + C_grow t k
  have hCtot_comp : Computable₂ C_tot :=
    Primrec.nat_add.to_comp.comp hCng_comp hCgrow_comp
  have hEnv_al : AlmostLinear (costEnvelope C_tot) := costEnvelope_almostLinear hCtot_comp
  -- The single deterministic program `P`.
  let mods := decomposeMods E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound
    mRM mWT mSp
  let P := decomposeProg E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound
    mRM mWT mSp
  have hP_det : P.IsDeterministic :=
    decomposeProg_isDeterministic E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound
      hRM_nr hWT_nr hSp_nr
  have hnd : (linkNames mods).Nodup :=
    decomposeMods_names_nodup E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound
      hRM_nd hWT_nd hSp_nd
  -- Placement of every sub-module in `P`.
  have hpl_dec : (decomposeMod E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound).Placed
      P (linkIndex mods) :=
    link_placed hnd (by first | mem_step | simp [mods, decomposeMods])
  have hpl_smMod : smallMinorMod.Placed P (linkIndex mods) :=
    link_placed hnd (by first | mem_step | simp [mods, decomposeMods])
  have hpl_chkMod : smallMinorCheckMod.Placed P (linkIndex mods) :=
    link_placed hnd (by first | mem_step | simp [mods, decomposeMods])
  have hpl_gr : ∀ m ∈ growForestModules ("sp:" ++ spEntry), m.Placed P (linkIndex mods) :=
    fun m hm => link_placed hnd (by
      simp only [mods, decomposeMods, List.mem_cons, List.mem_append]
      exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hm)))))
  have hpl_arr : arrayMod.Placed P (linkIndex mods) :=
    hpl_gr arrayMod (by first | mem_step | simp [growForestModules, growProcedureModules])
  have hpl_pl : ∀ m ∈ planarTargetModules, m.Placed P (linkIndex mods ∘ ("pl:" ++ ·)) :=
    fun m hm => placed_of_renameModule (link_placed hnd (by
      simp only [mods, decomposeMods, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨m, hm, rfl⟩)))
  have hpl_rm : mRM.Placed P (linkIndex mods ∘ ("rm:" ++ ·)) :=
    placed_of_renameModule (link_placed hnd (by first | mem_step | simp [mods, decomposeMods]))
  have hpl_wt : mWT.Placed P (linkIndex mods ∘ ("wt:" ++ ·)) :=
    placed_of_renameModule (link_placed hnd (by first | mem_step | simp [mods, decomposeMods]))
  have hpl_sp : mSp.Placed P (linkIndex mods ∘ ("sp:" ++ ·)) :=
    placed_of_renameModule (link_placed hnd (by first | mem_step | simp [mods, decomposeMods]))
  -- Main statement witness.
  refine ⟨c, β, D_out, costEnvelope C_tot, P, hβ_comp, hDout_comp, hEnv_al, hP_det,
    fun H G hH hG ω w hw => ?_⟩
  let inp : List ℕ := H.encode ++ G.encode
  have hc_pos : 1 ≤ c := by wr_omega
  let M : ℕ := inp.length + inp.foldr max 0 + 2
  have hM_ge6 : 6 ≤ M := by
    have hlen : inp.length = 4 + 2 * H.m + 2 * G.m := by
      simp only [inp, List.length_append, graph_encode_length]; wr_omega
    dsimp only [M]; wr_omega
  have hM_ge2 : 2 ≤ M := by wr_omega
  have hM_pos : 0 < M := by wr_omega
  have hM_pow_lt : M ^ c < 2 ^ w :=
    lt_of_lt_of_le (pow_lt_two_pow_wordSize hc_pos inp) (Nat.pow_le_pow_right (by decide) hw)
  have hHn_le : H.n ≤ inp.foldr max 0 :=
    le_foldr_max_mem (List.mem_append_left _ (by simp [Graph.encode]))
  have hGn_le : G.n ≤ inp.foldr max 0 :=
    le_foldr_max_mem (List.mem_append_right _ (by simp [Graph.encode]))
  have hlen_inp : inp.length = 4 + 2 * H.m + 2 * G.m := by
    simp only [inp, List.length_append, graph_encode_length]; wr_omega
  have hbase_le_2M : H.size + G.size + 2 ≤ 2 * M := by
    dsimp only [M, Graph.size]; wr_omega
  have hbase_le_M2 : H.size + G.size + 2 ≤ M ^ 2 := by
    calc H.size + G.size + 2 ≤ 2 * M := hbase_le_2M
      _ ≤ M * M := Nat.mul_le_mul_right M hM_ge2
      _ = M ^ 2 := (sq M).symm
  let base := H.size + G.size + 2
  have hbase_ge2 : 2 ≤ base := by dsimp only [base]; wr_omega
  have hbase_pos : 0 < base := by wr_omega
  let rows := H.encode.length + H.n + 2
  have hrows_le : rows ≤ 2 * base := by
    have : H.encode.length = 2 + 2 * H.m := graph_encode_length H
    dsimp only [rows, base, Graph.size]; wr_omega
  have hGrows_le : G.size + rows + 2 ≤ 3 * base := by
    dsimp only [base]; wr_omega
  have hGrows_le_base3 : G.size + rows + 2 ≤ base ^ 3 := by
    have h1 : 3 * base ≤ base * base * base := by
      have : 4 ≤ base * base := by wr_nlinarith
      wr_nlinarith
    calc G.size + rows + 2 ≤ 3 * base := hGrows_le
      _ ≤ base * base * base := h1
      _ = base ^ 3 := by ring
  -- Now prove `DecomposeTopFit` for `splitSpaceCoeff := (G.size + 2) ^ d_sp` and any valid `splitTimeCoeff`.
  let splitSpaceCoeff : ℕ := (G.size + 2) ^ d_sp
  have hFit_of : ∀ splitTimeCoeff : ℕ,
      (¬ H.EmbedsIn 2 True → θ_sp H.encode ≤ G.size →
        ∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
          T_sp H.encode n ≤ splitTimeCoeff * (u + m)) →
      DecomposeTopFit w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff
        R θ_rm T_rm C_wt θ_wt θ_sp T_sp T_bsp H G := by
    intro splitTimeCoeff hst_ok
    have hE_ge5 : 5 ≤ E :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hD_ge2 : 2 ≤ D_pow := by
      have : 2 * E ≤ D_pow := le_max_left _ _
      wr_omega
    have hpow_M : ∀ k ≤ D_pow, M ^ k ≤ M ^ D_pow := fun k hk =>
      Nat.pow_le_pow_right hM_pos hk
    have hw6 : 6 < 2 ^ w := by
      have h1 : 6 ≤ M := hM_ge6
      have h2 : M ≤ M ^ c := (by simp : M ≤ M ^ 1).trans (Nat.pow_le_pow_right hM_pos hc_pos)
      wr_omega
    have hw5 : 5 < 2 ^ w := by wr_omega
    have hE_lt : E < 2 ^ w := by
      have h1 : E < 2 ^ E := Nat.lt_two_pow_self
      have h2 : 2 ^ E ≤ M ^ E := Nat.pow_le_pow_left hM_ge2 E
      have h3 : M ^ E ≤ M ^ c := Nat.pow_le_pow_right hM_pos (by
        have : 2 * E ≤ D_pow := le_max_left _ _; wr_omega)
      wr_omega
    have hdFwt_lt : dF_wt + 1 < 2 ^ w := by
      have h1 : dF_wt + 1 < 2 ^ (dF_wt + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (dF_wt + 1) ≤ M ^ (dF_wt + 1) := Nat.pow_le_pow_left hM_ge2 _
      have h3 : M ^ (dF_wt + 1) ≤ M ^ c := Nat.pow_le_pow_right hM_pos (by
        have : 4 * (dF_wt + 1) ≤ D_pow :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        wr_omega)
      wr_omega
    have h15H : 15 * H.n < 2 ^ w := by
      have h1 : 15 * H.n ≤ 15 * M := Nat.mul_le_mul_left 15 (by wr_omega)
      have h2 : 15 * M ≤ M ^ 3 := by
        have : 15 ≤ M ^ 2 := by wr_nlinarith
        calc 15 * M ≤ M ^ 2 * M := Nat.mul_le_mul_right M this
          _ = M ^ 3 := by ring
      have h3 : M ^ 3 ≤ M ^ c := Nat.pow_le_pow_right hM_pos (by wr_omega)
      wr_omega
    have hin_le_sc : inp.length ≤ base ^ E := by
      have h1 : inp.length ≤ 2 * base := by
        dsimp only [base, Graph.size]; wr_omega
      have h2 : 2 * base ≤ base ^ 2 := by wr_nlinarith
      exact (h1.trans h2).trans (Nat.pow_le_pow_right hbase_pos (by wr_omega))
    have hrm_le_sc : θ_rm (0, H.n) ≤ G.size + rows → T_rm (0, H.n) (G.size + rows) ≤ base ^ E := by
      intro hthr
      have h1 := (hRM_poly 0 H.n (G.size + rows) hthr).1 (G.size + rows) le_rfl
      have h2 : (G.size + rows + 2) ^ d_rm ≤ base ^ (3 * d_rm) := by
        calc (G.size + rows + 2) ^ d_rm ≤ (base ^ 3) ^ d_rm := Nat.pow_le_pow_left hGrows_le_base3 d_rm
          _ = base ^ (3 * d_rm) := (pow_mul base 3 d_rm).symm
      exact h1.trans (h2.trans (Nat.pow_le_pow_right hbase_pos
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have hpl_le_sc : H.EmbedsIn 2 True → planarForcingBound H.n ≤ G.size →
        θ_wt (planarForcingBound H.n) ≤ G.size →
        decomposePlanarOutputSpace C_wt (planarForcingBound H.n) G.size ≤ base ^ E := by
      intro _ _ hthr
      have h1 := hWT_poly (planarForcingBound H.n) G.size hthr
      unfold decomposePlanarOutputSpace
      have h2 : (2 * C_wt (planarForcingBound H.n) + 2) * (G.size + 1) ≤
          4 * base ^ (max d_wt 1) := by
        have hA : C_wt (planarForcingBound H.n) * (G.size + 1) ≤ base ^ max d_wt 1 :=
          h1.trans ((Nat.pow_le_pow_left (by dsimp only [base]; wr_omega) d_wt).trans
            (Nat.pow_le_pow_right hbase_pos (le_max_left _ _)))
        have hB : G.size + 1 ≤ base ^ max d_wt 1 :=
          (show G.size + 1 ≤ base by dsimp only [base]; wr_omega).trans
            ((by simp : base ≤ base ^ 1).trans (Nat.pow_le_pow_right hbase_pos (le_max_right _ _)))
        have hring : (2 * C_wt (planarForcingBound H.n) + 2) * (G.size + 1) =
            2 * (C_wt (planarForcingBound H.n) * (G.size + 1)) + 2 * (G.size + 1) := by ring
        wr_omega
      have h4 : 4 ≤ base ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hbase_ge2 2)
      have h3 : 4 * base ^ max d_wt 1 ≤ base ^ (max d_wt 1 + 4) := by
        calc 4 * base ^ max d_wt 1 ≤ base ^ 2 * base ^ max d_wt 1 := Nat.mul_le_mul_right _ h4
          _ = base ^ (max d_wt 1 + 2) := by rw [← Nat.pow_add, Nat.add_comm 2]
          _ ≤ base ^ (max d_wt 1 + 4) := Nat.pow_le_pow_right hbase_pos (by wr_omega)
      exact (h2.trans h3).trans (Nat.pow_le_pow_right hbase_pos
        (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hgr_fit : ¬ H.EmbedsIn 2 True → θ_sp H.encode ≤ G.size →
        4 * R H.encode < 2 ^ w ∧ G.n * (10 * R H.encode) < 2 ^ w ∧
        R H.encode < 2 ^ w ∧
        6 + 2 * growForestHeapBudget (R H.encode) splitSpaceCoeff G ≤ base ^ E ∧
        (∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
          T_sp H.encode n ≤ splitSpaceCoeff * (u + m)) ∧
        (∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
          T_sp H.encode n ≤ splitTimeCoeff * (u + m)) := by
      intro hnp hthr
      obtain ⟨hR_bd, _, hTsp_bd, _⟩ := hSp_poly H.encode G.size hthr
      have hB_le : G.size + 2 ≤ base := by dsimp only [base]; wr_omega
      have hR_base : R H.encode ≤ base ^ d_sp := hR_bd.trans (Nat.pow_le_pow_left hB_le d_sp)
      have hR_M : R H.encode ≤ M ^ (2 * d_sp) :=
        hR_base.trans (pow_le_pow_of_le_base_sq hM_ge2 hbase_le_M2)
      have h2dsp_le : 2 * d_sp + 12 ≤ D_pow :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
      have h10R : G.n * (10 * R H.encode) < 2 ^ w := by
        have h1 : G.n * (10 * R H.encode) ≤ 10 * M * M ^ (2 * d_sp) := by
          have : G.n ≤ M := by wr_omega
          wr_nlinarith
        have h10 : 10 ≤ M ^ 2 := by wr_nlinarith
        have h2 : 10 * M * M ^ (2 * d_sp) ≤ M ^ (2 * d_sp + 3) := by
          calc 10 * M * M ^ (2 * d_sp) ≤ M ^ 2 * M * M ^ (2 * d_sp) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right M h10)
            _ = M ^ (2 * d_sp + 3) := by ring
        have h3 : M ^ (2 * d_sp + 3) ≤ M ^ c := Nat.pow_le_pow_right hM_pos (by wr_omega)
        wr_omega
      have h4R : 4 * R H.encode < 2 ^ w := by
        have h1 : 4 * R H.encode ≤ M ^ (2 * d_sp + 1) := by
          calc 4 * R H.encode ≤ M * M ^ (2 * d_sp) := Nat.mul_le_mul (by wr_omega) hR_M
            _ = M ^ (2 * d_sp + 1) := by rw [pow_succ']
        have h2 : M ^ (2 * d_sp + 1) ≤ M ^ c := Nat.pow_le_pow_right hM_pos (by wr_omega)
        wr_omega
      have hbud6 := (growForest_poly_space (G := G) hR_bd).1
      have hbud_base : 6 + 2 * growForestHeapBudget (R H.encode) splitSpaceCoeff G ≤ base ^ E :=
        hbud6.trans ((Nat.pow_le_pow_left hB_le _).trans (Nat.pow_le_pow_right hbase_pos (le_max_left _ _)))
      have hss_ok : ∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
          T_sp H.encode n ≤ splitSpaceCoeff * (u + m) := fun n hn u m hu _ =>
        (hTsp_bd n hn).trans (Nat.le_mul_of_pos_right _ (by wr_omega))
      exact ⟨h4R, h10R, by wr_omega, hbud_base, hss_ok, hst_ok hnp hthr⟩
    -- Finally bound `decomposeTotalSpace ... < 2 ^ w` by bounding each summand by `M ^ D_pow`.
    have hsc_MD : base ^ E ≤ M ^ D_pow :=
      (pow_le_pow_of_le_base_sq hM_ge2 hbase_le_M2).trans (hpow_M (2 * E) (le_max_left _ _))
    have hplan_MD : planarIncidenceSpace H.n H.m + planaritySpace H.n H.m ≤ M ^ D_pow := by
      unfold planarIncidenceSpace planaritySpace
      have h1 : 8 * H.m + (H.n + 1 + 2 * H.m) + (H.n + 1 + 2 * H.m) + 64 * (H.n + H.m + 2) ≤ 80 * base := by
        dsimp only [base, Graph.size]; wr_omega
      have h2 : 80 * base ≤ M ^ 4 := by
        have : 80 * base ≤ 160 * M := by wr_omega
        have : 160 ≤ M ^ 3 := by wr_nlinarith
        calc 80 * base ≤ 160 * M := ‹_›
          _ ≤ M ^ 3 * M := Nat.mul_le_mul_right M ‹_›
          _ = M ^ 4 := by ring
      have hD4 : 4 ≤ D_pow := by
        have : 2 * E ≤ D_pow := le_max_left _ _; wr_omega
      exact (h1.trans h2).trans (hpow_M 4 hD4)
    have hrmFits_MD : fitsSpace2 dF_rm 0 H.n (G.size + rows) ≤ M ^ D_pow := by
      unfold fitsSpace2
      have h1 : 0 + H.n + (G.size + rows) + 2 ≤ M ^ 2 := by
        have : 0 + H.n + (G.size + rows) + 2 ≤ 6 * M := by
          have := graph_encode_length H
          have hHsz : H.size = H.n + H.m := rfl
          dsimp only [rows, base] at *
          wr_omega
        calc _ ≤ 6 * M := this
          _ ≤ M * M := Nat.mul_le_mul_right M hM_ge6
          _ = M ^ 2 := (sq M).symm
      have h2 : (0 + H.n + (G.size + rows) + 2) ^ (dF_rm + 1) ≤ M ^ (2 * (dF_rm + 1)) :=
        pow_le_pow_of_le_base_sq hM_ge2 h1
      exact h2.trans (hpow_M _ (by
        have : 4 * (dF_rm + 1) ≤ D_pow := le_trans (le_max_left _ _) (le_max_right _ _)
        wr_omega))
    have hbrFits_MD : max (fitsSpace dF_wt G.size G.size) (fitsSpace dF_sp H.encode.length G.size) ≤ M ^ D_pow := by
      refine max_le ?_ ?_
      · unfold fitsSpace
        have h1 : G.size + G.size + 2 ≤ M ^ 2 := by
          have : G.size + G.size + 2 ≤ 4 * M := by wr_omega
          calc _ ≤ 4 * M := this
            _ ≤ M * M := Nat.mul_le_mul_right M (by wr_omega)
            _ = M ^ 2 := (sq M).symm
        exact (pow_le_pow_of_le_base_sq hM_ge2 h1).trans (hpow_M _ (by
          have : 4 * (dF_wt + 1) ≤ D_pow :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          wr_omega))
      · unfold fitsSpace
        have h1 : H.encode.length + G.size + 2 ≤ M ^ 2 := by
          have : H.encode.length + G.size + 2 ≤ 4 * M := by
            have := graph_encode_length H; wr_omega
          calc _ ≤ 4 * M := this
            _ ≤ M * M := Nat.mul_le_mul_right M (by wr_omega)
            _ = M ^ 2 := (sq M).symm
        exact (pow_le_pow_of_le_base_sq hM_ge2 h1).trans (hpow_M _ (by
          have : 4 * (dF_sp + 1) ≤ D_pow :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))
          wr_omega))
    have hbrSp_MD : decomposeBranchSpace R θ_rm T_rm C_wt θ_wt θ_sp T_bsp splitSpaceCoeff H G ≤
        4 * M ^ D_pow := by
      unfold decomposeBranchSpace
      dsimp only
      have hrows_MD : rows ≤ M ^ D_pow := by
        have h1 : rows ≤ 4 * M := by wr_omega
        have h2 : 4 * M ≤ M ^ 2 := by wr_nlinarith
        exact (h1.trans h2).trans (hpow_M 2 hD_ge2)
      by_cases hP : H.EmbedsIn 2 True
      · rw [ite_eq_left hP]
        by_cases h1 : θ_rm (0, H.n) ≤ G.size + rows ∧ planarForcingBound H.n ≤ G.size ∧
            θ_wt (planarForcingBound H.n) ≤ G.size
        · rw [ite_eq_left h1]
          have hrm_MD : T_rm (0, H.n) (G.size + rows) ≤ M ^ D_pow :=
            (hrm_le_sc h1.1).trans hsc_MD
          have hpl_MD : C_wt (planarForcingBound H.n) * (G.size + 1) +
              decomposePlanarOutputSpace C_wt (planarForcingBound H.n) G.size ≤ 2 * M ^ D_pow := by
            have hA := hWT_poly (planarForcingBound H.n) G.size h1.2.2
            have hA_MD : C_wt (planarForcingBound H.n) * (G.size + 1) ≤ M ^ D_pow :=
              hA.trans ((Nat.pow_le_pow_left (by wr_omega : G.size + 2 ≤ base) d_wt).trans
                ((pow_le_pow_of_le_base_sq hM_ge2 hbase_le_M2).trans (hpow_M (2 * d_wt) (by
                  have : 2 * (max d_wt 1 + 4) ≤ D_pow :=
                    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
                      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                        (le_trans (le_max_right _ _) (le_max_right _ _)))))
                  have : d_wt ≤ max d_wt 1 := le_max_left _ _
                  wr_omega))))
            have hB_MD : decomposePlanarOutputSpace C_wt (planarForcingBound H.n) G.size ≤ M ^ D_pow :=
              (hpl_le_sc hP h1.2.1 h1.2.2).trans hsc_MD
            wr_omega
          dsimp only [rows] at hrows_MD hrm_MD
          wr_omega
        · rw [ite_eq_right h1]; wr_omega
      · rw [ite_eq_right hP]
        by_cases h2 : θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size
        · rw [ite_eq_left h2]
          have hrm_MD : T_rm (0, H.n) (G.size + rows) ≤ M ^ D_pow :=
            (hrm_le_sc h2.1).trans hsc_MD
          obtain ⟨hR_bd, _, _, hTb_bd⟩ := hSp_poly H.encode G.size h2.2
          have hB_le : G.size + 2 ≤ base := by dsimp only [base]; wr_omega
          have hTb_MD : T_bsp H.encode G.size ≤ M ^ D_pow :=
            hTb_bd.trans ((Nat.pow_le_pow_left hB_le d_sp).trans
              ((pow_le_pow_of_le_base_sq hM_ge2 hbase_le_M2).trans (hpow_M (2 * d_sp) (by
                have : 2 * d_sp + 12 ≤ D_pow :=
                  le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
                wr_omega))))
          have hgf_MD : growForestSpace (R H.encode) splitSpaceCoeff G ≤ M ^ D_pow :=
            ((growForest_poly_space (G := G) hR_bd).2).trans
              ((Nat.pow_le_pow_left hB_le _).trans
                ((pow_le_pow_of_le_base_sq hM_ge2 hbase_le_M2).trans
                  (hpow_M (2 * (2 * d_sp + 17)) (by
                    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
                      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))))
          dsimp only [rows] at hrows_MD hrm_MD
          wr_omega
        · rw [ite_eq_right h2]; wr_omega
    have htot_lt : decomposeTotalSpace E dF_rm dF_wt dF_sp
        (decomposeBranchSpace R θ_rm T_rm C_wt θ_wt θ_sp T_bsp splitSpaceCoeff H G) H G < 2 ^ w := by
      unfold decomposeTotalSpace
      dsimp only
      have h10 : 10 ≤ M ^ D_pow :=
        (by wr_nlinarith : 10 ≤ M ^ 2).trans (hpow_M 2 hD_ge2)
      have hsum : base ^ E + (planarIncidenceSpace H.n H.m + planaritySpace H.n H.m) +
          fitsSpace2 dF_rm 0 H.n (G.size + rows) +
          max (fitsSpace dF_wt G.size G.size) (fitsSpace dF_sp H.encode.length G.size) +
          decomposeBranchSpace R θ_rm T_rm C_wt θ_wt θ_sp T_bsp splitSpaceCoeff H G + 10 ≤
          9 * M ^ D_pow := by
        dsimp only [base, rows] at hsc_MD hplan_MD hrmFits_MD hbrFits_MD hbrSp_MD ⊢
        wr_omega
      have h9 : 9 * M ^ D_pow ≤ M ^ c := by
        have : 9 ≤ M ^ 3 := by wr_nlinarith
        calc 9 * M ^ D_pow ≤ M ^ 3 * M ^ D_pow := Nat.mul_le_mul_right _ this
          _ = M ^ c := by rw [← Nat.pow_add]; congr 1; wr_omega
      exact lt_of_le_of_lt (hsum.trans h9) hM_pow_lt
    have hsmall_fit : inp.length + smallMinorFallbackSpace H.size G.size + 1 < 2 ^ w := by
      have hsp_le : inp.length + smallMinorFallbackSpace H.size G.size + 1 ≤ base ^ E := by
        have h1 : inp.length + smallMinorFallbackSpace H.size G.size + 1 ≤ 10 * base := by
          unfold smallMinorFallbackSpace hasMinorSearchSpace
          dsimp only [base, Graph.size]
          wr_omega
        have h2 : 10 * base ≤ base ^ 5 := by
          have hb4 : 16 ≤ base ^ 4 :=
            (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hbase_ge2 4)
          calc 10 * base ≤ 16 * base := by wr_omega
            _ ≤ base ^ 4 * base := Nat.mul_le_mul_right base hb4
            _ = base ^ 5 := (pow_succ base 4).symm
        exact (h1.trans h2).trans (Nat.pow_le_pow_right hbase_pos hE_ge5)
      unfold decomposeTotalSpace at htot_lt
      dsimp only at htot_lt
      dsimp only [base] at hsp_le
      wr_omega
    exact ⟨⟨hw5, hE_lt, hdFwt_lt, h15H, hin_le_sc, hrm_le_sc, hpl_le_sc, hgr_fit, htot_lt⟩,
      hw6, hsmall_fit⟩
  -- Input word and length bounds below `2 ^ w`.
  have hlen_lt : inp.length < 2 ^ w := by
    have h1 : inp.length ≤ M := by dsimp only [M]; wr_omega
    have h2 : M ≤ M ^ c := (by simp : M ≤ M ^ 1).trans (Nat.pow_le_pow_right hM_pos hc_pos)
    exact lt_of_le_of_lt (h1.trans h2) hM_pow_lt
  have hwords_lt : ∀ x ∈ inp, x < 2 ^ w := fun x hx => by
    have h1 : x ≤ M := (le_foldr_max_mem hx).trans (by dsimp only [M]; wr_omega)
    have h2 : M ≤ M ^ c := (by simp : M ≤ M ^ 1).trans (Nat.pow_le_pow_right hM_pos hc_pos)
    exact lt_of_le_of_lt (h1.trans h2) hM_pow_lt
  -- Instantiate all contract specs at `w`.
  have hrm_w := hRM_meets w P (linkIndex mods ∘ ("rm:" ++ ·)) hpl_rm
  have hwt_w := hWT_meets w P (linkIndex mods ∘ ("wt:" ++ ·)) hpl_wt
  have hsp_w := hSp_meets w P (linkIndex mods ∘ ("sp:" ++ ·)) hpl_sp
  dsimp only [Function.comp] at hrm_w hwt_w hsp_w
  have hdm_len :
      (decomposeMod E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound).procs.length = 16 := rfl
  have hproc0 : P.procs[0]? = some (decomposeTop
      (linkIndex mods "dec:main") (linkIndex mods "dec:small")) := by
    have hidx0 : linkIndex mods "decompose" = 0 := rfl
    rw [← hidx0]
    exact hpl_dec.get (n := "decompose")
      (b := fun i => decomposeTop (i "dec:main") (i "dec:small"))
      (List.mem_of_getElem (i := 0) (h := by rw [hdm_len]; decide) rfl)
  have hproc_main : P.procs[linkIndex mods "dec:main"]? = some (decomposeMain
      (linkIndex mods "dec:powE") (linkIndex mods "dec:powWtFits")
      (linkIndex mods "pl:targetPlanarity") (linkIndex mods ("rm:" ++ rmFits))
      (linkIndex mods "dec:planWidthFits") (linkIndex mods ("sp:" ++ spFits))
      (linkIndex mods "dec:query") (linkIndex mods "dec:writeMinor")
      (linkIndex mods "dec:planDecomp") (linkIndex mods ("sp:" ++ spBound))
      (linkIndex mods "growForest") (linkIndex mods "dec:copy")) :=
    hpl_dec.get (n := "dec:main")
      (b := fun i => decomposeMain (i "dec:powE") (i "dec:powWtFits")
        (i "pl:targetPlanarity") (i ("rm:" ++ rmFits)) (i "dec:planWidthFits")
        (i ("sp:" ++ spFits)) (i "dec:query") (i "dec:writeMinor") (i "dec:planDecomp")
        (i ("sp:" ++ spBound)) (i "growForest") (i "dec:copy"))
      (List.mem_of_getElem (i := 1) (h := by rw [hdm_len]; decide) rfl)
  have hproc_small : P.procs[linkIndex mods "dec:small"]? = some (decomposeSmall
      (linkIndex mods "sm:fallback") (linkIndex mods "dec:copy")) :=
    hpl_dec.get (n := "dec:small")
      (b := fun i => decomposeSmall (i "sm:fallback") (i "dec:copy"))
      (List.mem_of_getElem (i := 2) (h := by rw [hdm_len]; decide) rfl)
  have hpowE_m := powConst_meets (w := w) (e := E)
    (hpl_dec.get (n := "dec:powE") (b := fun _ => powConst E)
      (List.mem_of_getElem (i := 3) (h := by rw [hdm_len]; decide) rfl))
  have hpowWt_m := powConst_meets (w := w) (e := dF_wt + 1)
    (hpl_dec.get (n := "dec:powWtFits") (b := fun _ => powConst (dF_wt + 1))
      (List.mem_of_getElem (i := 4) (h := by rw [hdm_len]; decide) rfl))
  have hcopy_proc : P.procs[linkIndex mods "dec:copy"]? = some WordRAM.Std.copy :=
    hpl_dec.get (n := "dec:copy") (b := fun _ => WordRAM.Std.copy)
      (List.mem_of_getElem (i := 5) (h := by rw [hdm_len]; decide) rfl)
  have hcopy_m := copyToBlock_meets (w := w) hcopy_proc
  have hcopyLeft_m := copyLeft_meets (w := w) hcopy_proc
  have hfall_m := (smallMinorMod_placed_meets (w := w) hpl_smMod hpl_chkMod hpl_arr).2
  have hsmall_m := decomposeSmall_meets hproc_small hfall_m hcopyLeft_m
  have hplanar_m := planarTargetModule_meets (w := w) (by
    have : 5 < M ^ c := lt_of_lt_of_le (by wr_omega) (Nat.le_self_pow (by wr_omega) M)
    wr_omega) hpl_pl
  dsimp only [Function.comp] at hplanar_m
  have hforcing_m := cappedForcingBound_meets (w := w)
    (hpl_dec.get (n := "dec:forcingBound") (b := fun i => cappedForcingBound (i "dec:forcingPow"))
      (List.mem_of_getElem (i := 7) (h := by rw [hdm_len]; decide) rfl))
    (hpl_dec.get (n := "dec:forcingPow") (b := fun _ => forcingMulPow)
      (List.mem_of_getElem (i := 6) (h := by rw [hdm_len]; decide) rfl))
  have hplanWidthFits_m := fittingPlanarWidth_meets
    (hpl_dec.get (n := "dec:planWidthFits")
      (b := fun i => fittingPlanarWidth (i "dec:forcingBound") (i ("wt:" ++ wtFits)))
      (List.mem_of_getElem (i := 8) (h := by rw [hdm_len]; decide) rfl))
    hforcing_m hwt_w.2
  have hprep_m := prepareUnrooted_meets (w := w)
    (hpl_dec.get (n := "dec:prepareUnrooted") (b := fun i => prepareUnrooted (i "dec:copy"))
      (List.mem_of_getElem (i := 9) (h := by rw [hdm_len]; decide) rfl))
    hcopy_proc
  have htest_m := testUnrooted_meets
    (hpl_dec.get (n := "dec:testUnrooted")
      (b := fun i => testUnrooted (i "dec:prepareUnrooted") (i ("rm:" ++ rmQuery)))
      (List.mem_of_getElem (i := 10) (h := by rw [hdm_len]; decide) rfl))
    hprep_m hrm_w.2.1
  have hquery_m := decomposeQuery_meets
    (hpl_dec.get (n := "dec:query") (b := fun i => decomposeQuery (i "dec:testUnrooted"))
      (List.mem_of_getElem (i := 11) (h := by rw [hdm_len]; decide) rfl))
    htest_m
  have hwriteMinor_m := writeUnrootedAnswer_meets (w := w)
    (hpl_dec.get (n := "dec:writeMinor")
      (b := fun i => writeUnrootedAnswer (i "dec:skipLists") (i "dec:copy"))
      (List.mem_of_getElem (i := 13) (h := by rw [hdm_len]; decide) rfl))
    (hpl_dec.get (n := "dec:skipLists") (b := fun i => skipEncodedLists (i "dec:skipLists"))
      (List.mem_of_getElem (i := 12) (h := by rw [hdm_len]; decide) rfl))
    hcopy_proc
  have hwritePlanar_m := writePlanarAnswer_meets (w := w)
    (hpl_dec.get (n := "dec:writePlanar") (b := fun i => writePlanarAnswer (i "dec:copy"))
      (List.mem_of_getElem (i := 14) (h := by rw [hdm_len]; decide) rfl))
    hcopy_proc
  have hplanDecomp_m := decomposePlanar_meets
    (hpl_dec.get (n := "dec:planDecomp")
      (b := fun i => decomposePlanar (i ("wt:" ++ wtEntry)) (i "dec:writePlanar"))
      (List.mem_of_getElem (i := 15) (h := by rw [hdm_len]; decide) rfl))
    hwt_w.1 hwritePlanar_m
  have hspBetaFit : ∀ splitTimeCoeff : ℕ, ∀ H' G' : Graph, ¬ H'.EmbedsIn 2 True → θ_sp H'.encode ≤ G'.size →
      DecomposeMainFit w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff
        R θ_rm T_rm C_wt θ_wt θ_sp T_sp T_bsp H' G' →
      β_sp H'.encode < 2 ^ w := by
    intro splitTimeCoeff H' G' _ hthr hF'
    have hβ_le := (hSp_poly H'.encode G'.size hthr).2.1
    have hbase'_le : G'.size + 2 ≤ H'.size + G'.size + 2 := by wr_omega
    have h1 : β_sp H'.encode ≤ (H'.size + G'.size + 2) ^ E :=
      hβ_le.trans ((Nat.pow_le_pow_left hbase'_le d_sp).trans
        (Nat.pow_le_pow_right (by wr_omega) (by
          have : 2 * d_sp + 16 ≤ E := le_max_left _ _; wr_omega)))
    have h2 := hF'.2.2.2.2.2.2.2.2
    unfold decomposeTotalSpace at h2
    dsimp only at h2
    wr_omega
  -- Output-length bound `decomposeOutBound ... H G ≤ D_out H.encode * (G.size + 1)`.
  have hout_le_D : decomposeOutBound R L θ_rm C_wt θ_wt θ_sp H G ≤
      D_out H.encode * (G.size + 1) := by
    have h3 : 3 ≤ D_out H.encode := le_max_left _ _
    have hH3 : H.size + 3 ≤ D_out H.encode :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hCwt : 2 * C_wt (planarForcingBound H.n) + 2 ≤ D_out H.encode :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hGr : growOutputCoeff (R H.encode) (L H.encode) ≤ D_out H.encode :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hSmC : 2 * H.size + 15 ≤ D_out H.encode :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    unfold decomposeOutBound
    by_cases hF : DecomposeThresholdFails θ_rm θ_wt θ_sp H G
    · rw [ite_eq_left hF]
      exact (smallMinorFallbackSpace_le_linear H.size G.size).trans (Nat.mul_le_mul_right _ hSmC)
    · rw [ite_eq_right hF]
      unfold decomposeMainOutBound
      dsimp only
      by_cases h0 : H.n = 0
      · rw [ite_eq_left h0]
        have : 1 ≤ G.size + 1 := Nat.succ_pos _; wr_nlinarith
      · rw [ite_eq_right h0]
        by_cases hP : H.EmbedsIn 2 True
        · rw [ite_eq_left hP]
          by_cases h1 : θ_rm (0, H.n) ≤ G.size + (H.encode.length + H.n + 2) ∧
              planarForcingBound H.n ≤ G.size ∧ θ_wt (planarForcingBound H.n) ≤ G.size
          · rw [ite_eq_left h1]
            refine max_le (Nat.mul_le_mul_right _ hH3) ?_
            unfold decomposePlanarOutputSpace
            exact Nat.mul_le_mul_right _ hCwt
          · rw [ite_eq_right h1]; exact Nat.zero_le _
        · rw [ite_eq_right hP]
          by_cases h2 : θ_rm (0, H.n) ≤ G.size + (H.encode.length + H.n + 2) ∧ θ_sp H.encode ≤ G.size
          · rw [ite_eq_left h2]
            exact max_le (Nat.mul_le_mul_right _ hH3) (Nat.mul_le_mul_right _ hGr)
          · rw [ite_eq_right h2]; exact Nat.zero_le _
  -- For every `k : ℕ`, instantiate `decomposeTop_meets` with `splitTimeCoeff(k)` to get a run
  -- bounded by `C_tot H.encode k * (G.size + 2) ^ (1 + 1 / (k + 1))`.
  have hrun_for_k : ∀ k : ℕ, ∃ out cost,
      RunsTo w P inp ω out cost ∧
      IsDecompositionAnswer H G (β H.encode) out ∧
      out.length ≤ D_out H.encode * (G.size + 1) ∧
      (cost : ℝ) ≤ (C_tot H.encode k : ℝ) * ((G.size : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    intro k
    let rPowHalf : ℝ := ((G.size : ℝ) + 2) ^ (1 / (2 * ((k : ℝ) + 1)))
    have hrPow_ge1 : (1 : ℝ) ≤ rPowHalf :=
      Real.one_le_rpow (by wr_linarith [Nat.cast_nonneg (α := ℝ) G.size]) (by positivity)
    let splitTimeCoeff : ℕ :=
      Nat.ceil ((C_sp H.encode (2 * k + 1) : ℝ) * ((6 * R H.encode + 3 : ℕ) : ℝ) * rPowHalf)
    have hst_ok : ∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
        T_sp H.encode n ≤ splitTimeCoeff * (u + m) := by
      intro n hn u m hu hnum
      have hsp_b := hCsp_bound H.encode n (2 * k + 1)
      have hexp_eq : (1 : ℝ) + 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) =
          1 + 1 / (2 * ((k : ℝ) + 1)) := by push_cast; ring
      rw [hexp_eq] at hsp_b
      have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hrpow_split : ((n : ℝ) + 2) ^ ((1 : ℝ) + 1 / (2 * ((k : ℝ) + 1))) =
          ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ (1 / (2 * ((k : ℝ) + 1))) := by
        rw [Real.rpow_add hn2_pos, Real.rpow_one]
      have hn2_le_um : (n : ℝ) + 2 ≤ ((6 * R H.encode + 3 : ℕ) : ℝ) * ((u + m : ℕ) : ℝ) := by
        have h1 : n + 2 ≤ (6 * R H.encode + 3) * (u + m) := by
          have : 1 ≤ u + m := by wr_omega
          wr_nlinarith
        exact_mod_cast h1
      have hn2_pow_le : ((n : ℝ) + 2) ^ (1 / (2 * ((k : ℝ) + 1))) ≤ rPowHalf :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by wr_omega : n + 2 ≤ G.size + 2))
          (by positivity)
      have hceil : (C_sp H.encode (2 * k + 1) : ℝ) * ((6 * R H.encode + 3 : ℕ) : ℝ) * rPowHalf ≤
          (splitTimeCoeff : ℝ) := Nat.le_ceil _
      have hreal : (T_sp H.encode n : ℝ) ≤ (splitTimeCoeff : ℝ) * ((u + m : ℕ) : ℝ) := by
        calc (T_sp H.encode n : ℝ)
            ≤ (C_sp H.encode (2 * k + 1) : ℝ) *
                (((n : ℝ) + 2) * ((n : ℝ) + 2) ^ (1 / (2 * ((k : ℝ) + 1)))) := by
                  rw [← hrpow_split]; exact hsp_b
          _ ≤ (C_sp H.encode (2 * k + 1) : ℝ) *
                ((((6 * R H.encode + 3 : ℕ) : ℝ) * ((u + m : ℕ) : ℝ)) * rPowHalf) := by
                  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
                  exact mul_le_mul hn2_le_um hn2_pow_le (by positivity) (by positivity)
          _ = ((C_sp H.encode (2 * k + 1) : ℝ) * ((6 * R H.encode + 3 : ℕ) : ℝ) * rPowHalf) *
                ((u + m : ℕ) : ℝ) := by ring
          _ ≤ (splitTimeCoeff : ℝ) * ((u + m : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg _)
      exact_mod_cast hreal
    have hFit_k := hFit_of splitTimeCoeff (fun _ _ => hst_ok)
    have hgf_m := runGrowForest_meets (w := w) (p := P) (idx := linkIndex mods)
      (splitEntry := "sp:" ++ spEntry) (R := R) (β := β_sp) (L := L) (T := T_sp)
      (splitSpaceCoeff := splitSpaceCoeff) (splitTimeCoeff := splitTimeCoeff)
      hR_pos hpl_gr hsp_w.1
    have hmain_m := decomposeMain_meets (w := w) (E := E) (dF_rm := dF_rm) (dF_wt := dF_wt)
      (dF_sp := dF_sp) (splitSpaceCoeff := splitSpaceCoeff) (splitTimeCoeff := splitTimeCoeff)
      (θ_tot := θ_tot)
      hproc_main hpowE_m hpowWt_m hplanar_m hrm_w.2.2.2.2 hplanWidthFits_m hsp_w.2.1
      hquery_m hwriteMinor_m hplanDecomp_m hsp_w.2.2 (hspBetaFit splitTimeCoeff) hgf_m hcopy_m
    have htop_m := decomposeTop_meets hproc0 hmain_m hsmall_m
    obtain ⟨out, cost, hrun, hans, hout_bd, hcost_bd⟩ :=
      runsTo_of_meets_decomposeEntry htop_m hH hG hFit_k hlen_lt hwords_lt ω
    -- Split `cost ≤ T_nonGrow H.encode G.size + growRecTerm` and bound both parts at `k`.
    have hsplit_cost : cost ≤ T_nonGrow H.encode G.size +
        growTimeCoeff (R H.encode) splitTimeCoeff * G.size *
          (growCreditRank (G.n * (3 * R H.encode)) + 1) := by
      have hplanSp_le : planarIncidenceSpace H.n H.m + planaritySpace H.n H.m ≤
          80 * (H.size + 2) := by
        unfold planarIncidenceSpace planaritySpace Graph.size; wr_omega
      have hHsz_eq : H.size = H.n + H.m := rfl
      have hH0 : targetN H.encode = H.n := rfl
      have hrows_eq : rowsOf H.encode = H.encode.length + H.n + 2 := rfl
      have hrmPair_eq : rmPair H.encode = (0, H.n) := rfl
      have hforc_eq : forcingOf H.encode = planarForcingBound H.n := rfl
      have hfb_ite : (if DecomposeThresholdFails θ_rm θ_wt θ_sp H G then
          decomposeSmallTime H.size G.size else 0) ≤ smallFallbackTimeCap θ_tot H.encode := by
        split_ifs with hF
        · exact decomposeSmallTime_le_cap (graph_size_lt_decomposeThreshold_of_fails hF)
        · exact Nat.zero_le _
      have htime_le : decomposeTopTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt
          θ_sp T_fsp T_bsp splitTimeCoeff H G + 2 ≤
          T_nonGrow H.encode G.size +
          growTimeCoeff (R H.encode) splitTimeCoeff * G.size *
            (growCreditRank (G.n * (3 * R H.encode)) + 1) := by
        unfold decomposeTopTime decomposeMainTime T_nonGrow
        dsimp only
        rw [hH0, hrows_eq, hrmPair_eq, hforc_eq, encodedTargetSize_encode, Nat.one_mul]
        dsimp only [decomposePlanarOutputSpace, growForestTime]
        by_cases hP : H.EmbedsIn 2 True
        · rw [ite_eq_left hP]
          have hwt_ite : (if planarForcingBound H.n ≤ G.size then
              T_fwt (planarForcingBound H.n) G.size else 0) ≤
              T_fwt (planarForcingBound H.n) G.size := by
            split_ifs <;> wr_omega
          by_cases h2 : θ_rm (0, H.n) ≤ G.size + (H.encode.length + H.n + 2) ∧
              planarForcingBound H.n ≤ G.size ∧ θ_wt (planarForcingBound H.n) ≤ G.size
          · rw [ite_eq_left h2]
            have hle1 : (18 * C_wt (planarForcingBound H.n) + 160) * (G.size + 1) +
                17 * ((2 * C_wt (planarForcingBound H.n) + 2) * (G.size + 1)) =
                (18 * C_wt (planarForcingBound H.n) + 160 +
                  17 * (2 * C_wt (planarForcingBound H.n) + 2)) * (G.size + 1) := by ring
            wr_omega
          · rw [ite_eq_right h2]
            wr_omega
        · rw [ite_eq_right hP]
          by_cases h3 : θ_rm (0, H.n) ≤ G.size + (H.encode.length + H.n + 2) ∧ θ_sp H.encode ≤ G.size
          · rw [ite_eq_left h3]
            have hlin_eq : (178 * (6 * R H.encode + 1) + 217 * growOutputCoeff (R H.encode) (L H.encode) + 2500) *
                (G.size + 1) + 17 * growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) =
                (178 * (6 * R H.encode + 1) + 234 * growOutputCoeff (R H.encode) (L H.encode) + 2500) *
                  (G.size + 1) := by ring
            wr_omega
          · rw [ite_eq_right h3]
            wr_omega
      exact hcost_bd.trans htime_le
    -- Bound the recursive `Grow` term by `C_grow H.encode k * (G.size + 2) ^ (1 + 1 / (k + 1))`.
    have hgrow_real :
        ((growTimeCoeff (R H.encode) splitTimeCoeff * G.size *
          (growCreditRank (G.n * (3 * R H.encode)) + 1) : ℕ) : ℝ) ≤
        (C_grow H.encode k : ℝ) * ((G.size : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
      have hceil_lt : (splitTimeCoeff : ℝ) ≤
          ((C_sp H.encode (2 * k + 1) * (6 * R H.encode + 3) + 1 : ℕ) : ℝ) * rPowHalf := by
        have hlt := Nat.ceil_lt_add_one (a := (C_sp H.encode (2 * k + 1) : ℝ) *
          ((6 * R H.encode + 3 : ℕ) : ℝ) * rPowHalf) (by positivity)
        change (splitTimeCoeff : ℝ) < _ at hlt
        push_cast at hlt ⊢
        wr_nlinarith [hrPow_ge1]
      have hgtc_le : (growTimeCoeff (R H.encode) splitTimeCoeff : ℝ) ≤
          ((428 * (C_sp H.encode (2 * k + 1) * (6 * R H.encode + 3) + 1) +
            (178 * (6 * R H.encode + 1) + 2400) * (6 * R H.encode + 1) + 3010 : ℕ) : ℝ) * rPowHalf := by
        unfold growTimeCoeff
        have hB_nn : (0 : ℝ) ≤ (178 * (6 * (R H.encode : ℝ) + 1) + 2400) * (6 * (R H.encode : ℝ) + 1) + 3010 := by
          positivity
        push_cast at hceil_lt ⊢
        wr_nlinarith [hrPow_ge1, hB_nn]
      have hrank_le : ((growCreditRank (G.n * (3 * R H.encode)) + 1 : ℕ) : ℝ) ≤
          ((12 * (3 * R H.encode + 3) * (k + 1) : ℕ) : ℝ) * rPowHalf := by
        have h1 : growCreditRank (G.n * (3 * R H.encode)) + 1 ≤
            growCreditRank (G.size * (3 * R H.encode)) + 1 :=
          Nat.succ_le_succ (Nat.log_mono_right
            (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_add_right G.n G.m)) 3))
        have h2 := growCreditRank_add_one_le_rpow (R H.encode) G.size k
        calc ((growCreditRank (G.n * (3 * R H.encode)) + 1 : ℕ) : ℝ)
            ≤ ((growCreditRank (G.size * (3 * R H.encode)) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
          _ ≤ 12 * ((3 * R H.encode + 3 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * rPowHalf := h2
          _ = ((12 * (3 * R H.encode + 3) * (k + 1) : ℕ) : ℝ) * rPowHalf := by push_cast; ring
      have hGsz_le : (G.size : ℝ) ≤ (G.size : ℝ) + 2 := by wr_linarith
      have hrpow_mul : ((G.size : ℝ) + 2) * rPowHalf * rPowHalf =
          ((G.size : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
        have hpos : (0 : ℝ) < (G.size : ℝ) + 2 := by positivity
        dsimp only [rPowHalf]
        calc ((G.size : ℝ) + 2) * ((G.size : ℝ) + 2) ^ (1 / (2 * ((k : ℝ) + 1))) *
              ((G.size : ℝ) + 2) ^ (1 / (2 * ((k : ℝ) + 1)))
            = ((G.size : ℝ) + 2) ^ (1 : ℝ) *
              (((G.size : ℝ) + 2) ^ (1 / (2 * ((k : ℝ) + 1))) *
                ((G.size : ℝ) + 2) ^ (1 / (2 * ((k : ℝ) + 1)))) := by
                  rw [Real.rpow_one, mul_assoc]
          _ = ((G.size : ℝ) + 2) ^ (1 : ℝ) *
              ((G.size : ℝ) + 2) ^ (1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1))) := by
                  rw [← Real.rpow_add hpos]
          _ = ((G.size : ℝ) + 2) ^ (1 + (1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)))) := by
                  rw [← Real.rpow_add hpos]
          _ = ((G.size : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by congr 1; field_simp; ring
      calc ((growTimeCoeff (R H.encode) splitTimeCoeff * G.size *
            (growCreditRank (G.n * (3 * R H.encode)) + 1) : ℕ) : ℝ)
          = (growTimeCoeff (R H.encode) splitTimeCoeff : ℝ) * (G.size : ℝ) *
              ((growCreditRank (G.n * (3 * R H.encode)) + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (((428 * (C_sp H.encode (2 * k + 1) * (6 * R H.encode + 3) + 1) +
              (178 * (6 * R H.encode + 1) + 2400) * (6 * R H.encode + 1) + 3010 : ℕ) : ℝ) * rPowHalf) *
            ((G.size : ℝ) + 2) *
            (((12 * (3 * R H.encode + 3) * (k + 1) : ℕ) : ℝ) * rPowHalf) := by
              apply mul_le_mul _ hrank_le (by positivity) (by positivity)
              exact mul_le_mul hgtc_le hGsz_le (by positivity) (by positivity)
        _ = (C_grow H.encode k : ℝ) * (((G.size : ℝ) + 2) * rPowHalf * rPowHalf) := by
              dsimp only [C_grow]; push_cast; ring
        _ = (C_grow H.encode k : ℝ) * ((G.size : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
              rw [hrpow_mul]
    have hcost_real : (cost : ℝ) ≤
        (C_tot H.encode k : ℝ) * ((G.size : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
      have hng := hCng_bound H.encode G.size k
      have hcast : (cost : ℝ) ≤ (T_nonGrow H.encode G.size : ℝ) +
          ((growTimeCoeff (R H.encode) splitTimeCoeff * G.size *
            (growCreditRank (G.n * (3 * R H.encode)) + 1) : ℕ) : ℝ) := by
        exact_mod_cast hsplit_cost
      dsimp only [C_tot]
      push_cast
      wr_linarith
    exact ⟨out, cost, hrun, hans, hout_bd.trans hout_le_D, hcost_real⟩
  obtain ⟨out, cost, hrun, hans, hout_le, _⟩ := hrun_for_k 0
  have hcost_all : ∀ k : ℕ,
      (cost : ℝ) ≤ (C_tot H.encode k : ℝ) * ((G.size : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨out_k, cost_k, hrun_k, _, _, hck⟩ := hrun_for_k k
    obtain ⟨_, rfl⟩ := runsTo_unique hrun hrun_k
    exact hck
  have hcost_env : cost ≤ costEnvelope C_tot H.encode G.size := le_costEnvelope hcost_all
  -- Call-stack depth bound via `decomposeMain_meets` at `splitTimeCoeff := splitSpaceCoeff`.
  have hFit_poly := hFit_of splitSpaceCoeff fun _ hthr n hn u m hu _ =>
    ((hSp_poly H.encode G.size hthr).2.2.1 n hn).trans (Nat.le_mul_of_pos_right _ (by wr_omega))
  have hgf_poly := runGrowForest_meets (w := w) (p := P) (idx := linkIndex mods)
    (splitEntry := "sp:" ++ spEntry) (R := R) (β := β_sp) (L := L) (T := T_sp)
    (splitSpaceCoeff := splitSpaceCoeff) (splitTimeCoeff := splitSpaceCoeff)
    hR_pos hpl_gr hsp_w.1
  have hmain_poly := decomposeMain_meets (w := w) (E := E) (dF_rm := dF_rm) (dF_wt := dF_wt)
    (dF_sp := dF_sp) (splitSpaceCoeff := splitSpaceCoeff) (splitTimeCoeff := splitSpaceCoeff)
    (θ_tot := θ_tot)
    hproc_main hpowE_m hpowWt_m hplanar_m hrm_w.2.2.2.2 hplanWidthFits_m hsp_w.2.1
    hquery_m hwriteMinor_m hplanDecomp_m hsp_w.2.2 (hspBetaFit splitSpaceCoeff) hgf_poly hcopy_m
  obtain ⟨bodyMain, oMain, stMain, cMain, hbodyMain_proc, hbodyMain_run, _, _, _, hcMain⟩ :=
    runs_of_meets_decomposeMain hmain_poly hH hG hFit_poly.1 hlen_lt hwords_lt ω
  have hrunD : RunsToD w P
      (decomposeMainTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
        ((G.size + 2) ^ d_sp) H G + 19)
      inp ω out cost :=
    decomposeProg_runsToD hproc0 hbodyMain_proc hbodyMain_run hcMain
      (decomposeSmallPartMod_placed hpl_dec) hpl_smMod hpl_chkMod hpl_arr hrun
  exact ⟨out, cost, hrun, hrunD, hans, hcost_env, hout_le⟩

end MinorDecomp
