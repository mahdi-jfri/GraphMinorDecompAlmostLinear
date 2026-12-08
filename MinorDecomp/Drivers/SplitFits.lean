module

public import MinorDecomp.Drivers.SplitBound
public import MinorDecomp.Lean.Contract
public import MinorDecomp.Folio.Contract
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Capped threshold tester for Lemma 5.1 (`SplitFits`)

Tests whether `N ≥ splitThreshold σ Q θ_s θ_lean θ_rm H.encode` in polynomial space
`fitsSpace dFits H.encode.length N` (with a fixed exponent `dFits` independent of `H` and `N`)
and `AlmostLinear` time, using capped evaluation via `forcingMulPow` and `cappedForcingBound`
so that no intermediate product ever overflows a word.

When `splitThreshold ≤ N`, every parameter of Lemma 5.1 fits below `N`:
* `θ_s H.encode ≤ N` (`SurfaceContract` bounds and budget fit `(N + 2) ^ d_s`),
* `splitBeta (σ H.encode) (Q H.encode) ≤ N` (so `σ, Q, g, a, a^2, b_pl(a^2), h, R, β ≤ N`),
* `(g^2 + 1) ^ R ≤ N` (so `topRowGridAllowed g R` has size `O(N^2)`),
* `θ_lean h ≤ N` (`LeanContract` budget fits `(N + 2) ^ d_lean`), and
* `θ_rm (R, g^2 - g) ≤ N` (`RootedMinorContract` budget fits `(N + 2) ^ (5 * d_rm)`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Joint threshold, space exponent, and cost function -/

/-- Joint outer threshold for **Lemma 5.1 (`Split`)**. -/
def splitThreshold (σ Q θ_s : List ℕ → ℕ) (θ_lean : ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ)
    (target : List ℕ) : ℕ :=
  let s := σ target
  let q := Q target
  let g := splitG q
  let h := splitH s q
  let R := splitR s q
  let β := splitBeta s q
  max (θ_s target)
    (max (max β ((g * g + 1) ^ R))
      (max (θ_lean h) (θ_rm (R, g * g - g))))

/-- Fixed space exponent for `splitFits`. -/
def splitFitsDegree (d_s dFits_s dFits_l dFits_rm : ℕ) : ℕ :=
  max (max d_s dFits_s) (max (2 * dFits_l + 4) (2 * dFits_rm + 4)) + 3

/-- Time bound for `splitFits` (almost-linear in `N` for every fixed `target`, and polynomial in
`(target.length, N)` uniformly over all `target` and `N`). Guards each stage by the early-exit
checks that precede it in `splitFits`. -/
def splitFitsCost (σ Q θ_s : List ℕ → ℕ) (T_sf T_sb : List ℕ → ℕ → ℕ)
    (T_fl : ℕ → ℕ → ℕ) (T_frm : ℕ × ℕ → ℕ → ℕ) (target : List ℕ) (N : ℕ) : ℕ :=
  let s := σ target
  let q := Q target
  let g := splitG q
  let h := splitH s q
  let R := splitR s q
  let β := splitBeta s q
  T_sf target N +
    (if θ_s target ≤ N then T_sb target N + 1260 * N else 0) +
    (if θ_s target ≤ N ∧ β ≤ N ∧ (g * g + 1) ^ R ≤ N then
      T_fl h N + T_frm (R, g * g - g) N
     else 0) +
    1000

theorem computable_splitThreshold {σ Q θ_s : List ℕ → ℕ} {θ_lean : ℕ → ℕ} {θ_rm : ℕ × ℕ → ℕ}
    (hσ : Computable σ) (hQ : Computable Q) (hθs : Computable θ_s)
    (hθl : Computable θ_lean) (hθrm : Computable θ_rm) :
    Computable (splitThreshold σ Q θ_s θ_lean θ_rm) := by
  unfold splitThreshold splitG
  have hh := computable_splitHOf hσ hQ
  have hR := computable_splitROf hσ hQ
  have hβ := computable_splitBetaOf hσ hQ
  have hg : Computable (fun t => 2 * Q t) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) hQ
  have hg2 : Computable (fun t => (2 * Q t) * (2 * Q t)) :=
    Primrec.nat_mul.to_comp.comp hg hg
  have hpow : Computable (fun t => ((2 * Q t) * (2 * Q t) + 1) ^ splitR (σ t) (Q t)) := by
    have hpr : Primrec₂ (fun a b : ℕ => a ^ b) := by
      have h1 : Primrec (Nat.unpaired (· ^ ·)) := Primrec.nat_iff.mpr Nat.Primrec.pow
      exact (h1.comp Primrec.encode).of_eq fun ⟨a, b⟩ => by
        simp [Nat.unpaired, Encodable.encode, Encodable.encodeSigma]
    exact hpr.to_comp.comp (Primrec.nat_add.to_comp.comp hg2 (Computable.const 1)) hR
  have hdet : Computable (fun t => (2 * Q t) * (2 * Q t) - 2 * Q t) :=
    Primrec.nat_sub.to_comp.comp hg2 hg
  exact Primrec.nat_max.to_comp.comp hθs
    (Primrec.nat_max.to_comp.comp
      (Primrec.nat_max.to_comp.comp hβ hpow)
      (Primrec.nat_max.to_comp.comp (hθl.comp hh) (hθrm.comp (Computable.pair hR hdet))))

theorem almostLinear_splitFitsCost {σ Q θ_s : List ℕ → ℕ} {T_sf T_sb : List ℕ → ℕ → ℕ}
    {T_fl : ℕ → ℕ → ℕ} {T_frm : ℕ × ℕ → ℕ → ℕ}
    (hσ : Computable σ) (hQ : Computable Q)
    (hTsf : AlmostLinear T_sf) (hTsb : AlmostLinear T_sb)
    (hTfl : AlmostLinear T_fl) (hTfrm : AlmostLinear T_frm) :
    AlmostLinear (splitFitsCost σ Q θ_s T_sf T_sb T_fl T_frm) := by
  unfold splitFitsCost splitG
  have hh := computable_splitHOf hσ hQ
  have hR := computable_splitROf hσ hQ
  have hg : Computable (fun t => 2 * Q t) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) hQ
  have hg2 : Computable (fun t => (2 * Q t) * (2 * Q t)) :=
    Primrec.nat_mul.to_comp.comp hg hg
  have hdet : Computable (fun t => (2 * Q t) * (2 * Q t) - 2 * Q t) :=
    Primrec.nat_sub.to_comp.comp hg2 hg
  have hlin : AlmostLinear (fun (_ : List ℕ) N => 1260 * N + 1000) :=
    AlmostLinear.linear_nat 1260 1000
  have h1 := ((hTsf.add hTsb).add hlin).add
    ((hTfl.comp_param hh).add (hTfrm.comp_param (Computable.pair hR hdet)))
  refine AlmostLinear.of_le (fun t N => ?_) h1
  dsimp only [splitHOf, splitROf]
  split_ifs <;> wr_omega

/-! ## Capped parameter checker `splitCheckParams` -/

/-- Pure-register capped test checking `splitBeta s q ≤ N ∧ (g * g + 1) ^ R ≤ N`, returning
`1` (and writing `hVal` at `outH`, `rVal` at `outH + 1`, `g * g - g` at `outH + 2`) if both
hold, or `0` otherwise. Runs with ZERO overflows whenever `10 ≤ s`, `3 * s + 5 ≤ q`, and
`N + 2 < 2 ^ w`. -/
wram_def splitCheckParams (powP capForcingP : ℕ) (s, q, N, outH) {
  if N < q { return 0 }
  if N / 2 < q { return 0 }
  g := q + q
  g4 := powP(1, g, 4, N)
  if g4 == 0 { return 0 }
  if N / 6144 < g4 { return 0 }
  a0 := 6144 * g4
  aSq := powP(a0, a0, 1, N)
  if aSq == 0 { return 0 }
  if N / 15 < aSq { return 0 }
  bpl := capForcingP(aSq, N)
  if bpl == 0 { return 0 }
  if N / 30 < bpl { return 0 }
  r2 := 30 * bpl
  if N < r2 + 3 { return 0 }
  r2 := r2 + 3
  r1 := s + s + s + 4
  if r1 < r2 {
    hVal := r2
  } else {
    hVal := r1
  }
  if N / 3 < hVal { return 0 }
  rVal := hVal + hVal + hVal
  if N / 7 < rVal { return 0 }
  if N < 4 * s + 3 { return 0 }
  if (N - (4 * s + 3)) / 6 < rVal { return 0 }
  aMax := 4 * s + 3 + 6 * rVal
  if N < aMax + 3 * s { return 0 }
  rem := N - aMax
  if rem / (s + s + 1) < aMax + 3 * s { return 0 }
  g2 := g * g
  if N < g2 + 1 { return 0 }
  pw := powP(1, g2 + 1, rVal, N)
  if pw == 0 { return 0 }
  mem[outH] := hVal
  mem[outH + 1] := rVal
  mem[outH + 2] := g2 - g
  return 1
}

/-- Specification of `splitCheckParams`. -/
def splitCheckParamsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (s, q, N) args => ⨆ outH : ℕ,
    ⌜args = [s, q, N, outH] ∧ 10 ≤ s ∧ 3 * s + 5 ≤ q ∧
      s < 2 ^ w ∧ q < 2 ^ w ∧ N + 4 < 2 ^ w ∧ outH + 3 < 2 ^ w⌝ *
    Assn.block outH 3
  post := fun (s, q, N) args ok => ⨆ outH : ℕ,
    let g := splitG q
    let h := splitH s q
    let R := splitR s q
    let β := splitBeta s q
    ⌜args = [s, q, N, outH] ∧
      ok = (if β ≤ N ∧ (g * g + 1) ^ R ≤ N then 1 else 0)⌝ *
    if β ≤ N ∧ (g * g + 1) ^ R ≤ N then
      (outH ↦ h) * (outH + 1 ↦ R) * (outH + 2 ↦ g * g - g)
    else Assn.block outH 3

set_option maxHeartbeats 1600000 in
theorem splitCheckParams_meets {w : ℕ} {p : Program} {f powP capForcingP : ℕ}
    (hp : p.procs[f]? = some (splitCheckParams powP capForcingP))
    (hpow : Meets w p powP ((forcingMulPowSpec w).withCost fun x _ => 50 * x.2.2.1 + 25))
    (hcap : Meets w p capForcingP ((cappedForcingBoundSpec w).withCost fun x _ => 1150 * x.1 + 110)) :
    Meets w p f ((splitCheckParamsSpec w).withCost fun (_, _, N) _ =>
      1260 * N + 500) := by
  sep_enter ⟨s, q, N⟩ with hs hq hsFit hqFit hNFit houtFit
  wr_set g := splitG q
  wr_set a0 := splitA q
  wr_set aSq := a0 * a0
  wr_set bpl := planarForcingBound aSq
  wr_set hVal := splitH s q
  wr_set rVal := splitR s q
  wr_set β := splitBeta s q
  have hch := split_param_chain hs hq
  change 0 < aSq ∧ 15 * aSq < 2 ^ (15 * aSq) ∧ 2 ^ (15 * aSq) ≤ bpl ∧
    g < a0 ∧ a0 < aSq ∧ 15 * aSq < bpl ∧ bpl < hVal ∧ hVal < rVal ∧ rVal < β ∧ s < q ∧ q < g at hch
  have hw1 : 1 < 2 ^ w := by wr_omega
  -- 1. `if N < q`
  sep_step
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N); wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  -- 2. `if N / 2 < q`
  sep_step
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N)
      have : g = 2 * q := rfl; wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  have h2q_le : 2 * q ≤ N := by wr_omega
  have hg_eq : q + q = g := by unfold g splitG; wr_omega
  sep_step; rw [hg_eq]
  -- 3. `g4 := powP(1, g, 4, N)`
  have hg_pos : 0 < g := by wr_omega
  have h1leN : 1 ≤ N := by wr_omega
  sep_step from (1, g, 4, N) with hg4_eq
  rw [Nat.one_mul] at hg4_eq
  sep_step -- `if g4 == 0`
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N)
      have hg4pos : 0 < g ^ 4 := Nat.pow_pos hg_pos
      have : ¬ g ^ 4 ≤ N := by
        intro hle; rw [ite_eq_left hle] at hg4_eq; wr_omega
      have : g ^ 4 ≤ a0 := by unfold a0 splitA; wr_nlinarith
      wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  have hg4_le : g ^ 4 ≤ N := by
    by_contra hlt; rw [ite_eq_right hlt] at hg4_eq; exact hcond_2 hg4_eq
  have hg4_val : g4 = g ^ 4 := by rw [ite_eq_left hg4_le] at hg4_eq; exact hg4_eq
  subst hg4_val
  have h6144_lt : 6144 < 2 ^ w := by
    have h70 : 70 ≤ g := by unfold g splitG; wr_omega
    have hpow70 : 70 ^ 4 ≤ g ^ 4 := Nat.pow_le_pow_left h70 4
    wr_omega
  -- 4. `if N / 6144 < g ^ 4`
  sep_step
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N)
      have : a0 = 6144 * g ^ 4 := rfl; wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  have ha0_le : a0 ≤ N := by
    have : a0 = 6144 * g ^ 4 := rfl; wr_omega
  have ha0_eq : 6144 * g ^ 4 = a0 := rfl
  sep_step with ha0_s; rw [ha0_eq] at ha0_s; subst ha0_s
  -- 5. `aSq := powP(a0, a0, 1, N)`
  sep_step from (a0, a0, 1, N) with haSq_eq
  rw [pow_one] at haSq_eq
  sep_step -- `if aSq == 0`
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N)
      have : ¬ aSq ≤ N := by intro hle; rw [ite_eq_left hle] at haSq_eq; wr_omega
      wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  have haSq_le : aSq ≤ N := by
    by_contra hlt; rw [ite_eq_right hlt] at haSq_eq; exact hcond_4 haSq_eq
  have haSq_val : aSq_1 = aSq := by rw [ite_eq_left haSq_le] at haSq_eq; exact haSq_eq
  subst haSq_val
  -- 6. `if N / 15 < aSq`
  sep_step
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N); wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  -- 7. `bpl := capForcingP(aSq, N)`
  sep_step from (aSq, N) with hbpl_eq
  sep_step -- `if bpl == 0`
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N)
      have : ¬ bpl ≤ N := by intro hle; rw [ite_eq_left hle] at hbpl_eq; wr_omega
      wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  have hbpl_le : bpl ≤ N := by
    by_contra hlt; rw [ite_eq_right hlt] at hbpl_eq; exact hcond_6 hbpl_eq
  have hbpl_val : bpl_1 = bpl := by rw [ite_eq_left hbpl_le] at hbpl_eq; exact hbpl_eq
  subst hbpl_val
  -- 8. `if N / 30 < bpl`
  sep_step
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N)
      have : 30 * bpl + 3 ≤ hVal := by unfold hVal splitH; dsimp only [bpl, aSq, a0]; wr_omega
      wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  sep_step
  -- 9. `if N < 30 * bpl + 3`
  sep_step
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N)
      have : 30 * bpl + 3 ≤ hVal := by unfold hVal splitH; dsimp only [bpl, aSq, a0]; wr_omega
      wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  sep_step with hr2_b; subst hr2_b
  have hr1_eq : s + s + s + 4 = splitRho s + 1 := by unfold splitRho; wr_omega
  sep_step with hr1_s; rw [hr1_eq] at hr1_s; subst hr1_s
  -- Compute `hVal`
  have hr1_lt_r2 : splitRho s + 1 < 30 * bpl + 3 := by unfold splitRho; wr_omega
  sep_step
  sep_step with hh_s
  have hh_eq : 30 * bpl + 3 = hVal := by
    unfold hVal splitH; dsimp only [bpl, aSq, a0] at hr1_lt_r2 ⊢; wr_omega
  rw [hh_eq] at hh_s; subst hh_s
  -- 10. `if N / 3 < hVal`
  sep_step
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N)
      have : rVal = 3 * hVal := rfl; wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  have hrVal_eq : hVal + hVal + hVal = rVal := by unfold rVal splitR; wr_omega
  sep_step with hrV_s; rw [hrVal_eq] at hrV_s; subst hrV_s
  -- 11. `if N / 7 < rVal`
  sep_step
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N)
      have : 7 * rVal ≤ β := le_max_left _ _; wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  have hrVal_le_N : rVal ≤ N := by wr_omega
  -- 12. `if N < 4 * s + 3` (impossible since `7 * rVal ≤ N` and `s < rVal`, auto-closed by `sep_step`)
  sep_step
  sep_step -- nop
  -- 13. `if (N - (4 * s + 3)) / 6 < rVal` (impossible since `7 * rVal ≤ N` and `4 * s + 3 < rVal`, auto-closed)
  sep_step
  sep_step -- nop
  wr_set aMax := 4 * s + 3 + 6 * rVal
  sep_step with ham_s; subst ham_s
  -- 14. `if N < aMax + 3 * s` (impossible since `7 * rVal ≤ N` and `aMax + 3 * s < 7 * rVal`, auto-closed)
  sep_step
  sep_step -- nop
  sep_step with hrem_s; subst hrem_s
  -- 15. `if (N - aMax) / (s + s + 1) < aMax + 3 * s`
  sep_step
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N)
      have hlt_prod : N - aMax < (aMax + 3 * s) * (s + s + 1) := by
        have := (Nat.div_lt_iff_lt_mul (by wr_omega : 0 < s + s + 1)).mp hcond_15
        dsimp only [aMax] at *; wr_nlinarith
      have hβ_ge : aMax + (aMax + 3 * s) * (2 * s + 1) ≤ β := le_max_right _ _
      rw [show s + s + 1 = 2 * s + 1 by wr_omega] at hlt_prod
      wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  have hβ_le_N : splitBeta s q ≤ N := by
    have hge_prod : (aMax + 3 * s) * (s + s + 1) ≤ N - aMax := by
      have := (Nat.le_div_iff_mul_le (by wr_omega : 0 < s + s + 1)).mp hcond_15
      dsimp only [aMax] at *; wr_nlinarith
    rw [show s + s + 1 = 2 * s + 1 by wr_omega] at hge_prod
    unfold splitBeta
    dsimp only [aMax, rVal] at hge_prod ⊢
    wr_omega
  -- 16. `g2 := g * g`; `if N < g2 + 1`
  have hg2_le : g * g ≤ N := by
    have : g * g ≤ g ^ 4 := by
      have h4 : g ^ 4 = (g * g) * (g * g) := by ring
      wr_nlinarith
    wr_omega
  sep_step
  sep_step
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N)
      have : g * g + 1 ≤ (g * g + 1) ^ rVal := Nat.le_self_pow (by wr_omega) _
      wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  -- 17. `pw := powP(1, g * g + 1, rVal, N)`
  sep_step from (1, g * g + 1, rVal, N) with hpw_eq
  rw [Nat.one_mul] at hpw_eq
  sep_step -- `if pw == 0`
  · have hnot : ¬ (splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N) := by
      change ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N)
      have hpos : 0 < (g * g + 1) ^ rVal := Nat.pow_pos (by wr_omega)
      intro hok; rw [ite_eq_left hok.2] at hpw_eq; wr_omega
    simp only [Spec.withCost, splitCheckParamsSpec, hnot, ↓reduceIte]; sep_run
  sep_step -- nop
  have hpow_le : (splitG q * splitG q + 1) ^ splitR s q ≤ N := by
    by_contra hlt; rw [ite_eq_right hlt] at hpw_eq; wr_omega
  have hok : splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N := ⟨hβ_le_N, hpow_le⟩
  simp only [Spec.withCost, splitCheckParamsSpec, hok.1, hok.2, and_self, ↓reduceIte]
  sep_apply (show Assn.block outH 3 = ⨆ l : List ℕ, ⌜l.length = 3⌝ * Assn.list outH l from rfl)
  obtain ⟨z0, z1, z2, rfl⟩ : ∃ a b c, l = [a, b, c] := by
    have hl3 : l.length = 3 := by assumption
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    all_goals simp at hl3
    exact ⟨a, b, c, rfl⟩
  sep_apply (show Assn.list outH [z0, z1, z2] =
      (outH ↦ z0) * (outH + 1 ↦ z1) * (outH + 2 ↦ z2) by simp [Assn.list_cons, mul_assoc])
  sep_run

/-! ## Top-level `splitFits` meeting `splitFitsSpec` -/

/-- Capped threshold tester for **Lemma 5.1 (`Split`)**. Runs each sub-tester sequentially on the
heap so intermediate blocks simply concatenate with zero free-list reclamation. -/
wram_def splitFits (surfFitsP surfBoundP checkParamsP leanFitsP rmFitsP : ℕ) (a, aLen, N, h) {
  v1 := surfFitsP(a, aLen, N, h)
  if mem[h] == 0 { return v1 }
  v2 := surfBoundP(a, aLen, N, v1)
  s := mem[v1]
  q := mem[v1 + 1]
  ok := checkParamsP(s, q, N, v2)
  if ok == 0 {
    mem[h] := 0
    return v2 + 3
  }
  hVal := mem[v2]
  rVal := mem[v2 + 1]
  det := mem[v2 + 2]
  v3 := leanFitsP(hVal, N, v2 + 3)
  if mem[v2 + 3] == 0 {
    mem[h] := 0
    return v3
  }
  v4 := rmFitsP(rVal, det, N, v3)
  mem[h] := mem[v3]
  return v4
}

private lemma fitsSpace_le_div8 {d₁ d₂ aLen N : ℕ} (hd : d₁ + 3 ≤ d₂) :
    8 * fitsSpace d₁ aLen N ≤ fitsSpace d₂ aLen N := by
  unfold fitsSpace
  have h8 : 8 ≤ (aLen + N + 2) ^ 3 :=
    (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left (by wr_omega) 3)
  calc 8 * (aLen + N + 2) ^ (d₁ + 1)
      ≤ (aLen + N + 2) ^ 3 * (aLen + N + 2) ^ (d₁ + 1) := Nat.mul_le_mul_right _ h8
    _ = (aLen + N + 2) ^ (d₁ + 4) := by rw [← Nat.pow_add]; congr 1; wr_omega
    _ ≤ (aLen + N + 2) ^ (d₂ + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)

private lemma fitsSpace_pow_le {d_s dF aLen N : ℕ} (hd : d_s + 3 ≤ dF) :
    8 * (N + 2) ^ d_s ≤ fitsSpace dF aLen N := by
  have h1 : (N + 2) ^ d_s ≤ fitsSpace d_s aLen N := by
    unfold fitsSpace
    calc (N + 2) ^ d_s ≤ (aLen + N + 2) ^ d_s := Nat.pow_le_pow_left (by wr_omega) d_s
      _ ≤ (aLen + N + 2) ^ (d_s + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  exact (Nat.mul_le_mul_left 8 h1).trans (fitsSpace_le_div8 hd)

private lemma fitsSpace_mul_param_le {d k aLen N : ℕ} (hk : k ≤ 2 * N) :
    fitsSpace d k N ≤ fitsSpace (2 * d + 4) aLen N := by
  unfold fitsSpace
  by_cases h0 : aLen + N = 0
  · have hN0 : N = 0 := by wr_omega
    have hk0 : k = 0 := by wr_omega
    have ha0 : aLen = 0 := by wr_omega
    rw [hN0, hk0, ha0]; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  · have h3 : 3 ≤ aLen + N + 2 := by wr_omega
    have hsq : k + N + 2 ≤ (aLen + N + 2) ^ 2 := by
      have : 3 * (aLen + N + 2) ≤ (aLen + N + 2) * (aLen + N + 2) :=
        Nat.mul_le_mul_right _ h3
      rw [sq]; wr_omega
    calc (k + N + 2) ^ (d + 1)
        ≤ ((aLen + N + 2) ^ 2) ^ (d + 1) := Nat.pow_le_pow_left hsq (d + 1)
      _ = (aLen + N + 2) ^ (2 * d + 2) := by rw [← Nat.pow_mul, Nat.mul_add]
      _ ≤ (aLen + N + 2) ^ (2 * d + 4 + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)

private lemma pt_le_block_sf (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa [Assn.list_singleton] using Assn.list_le_block (a := a) (l := [v]) rfl

private lemma block_add_eq_sf {a b k m : ℕ} (h : b = a + k) :
    Assn.block a k * Assn.block b m = Assn.block a (k + m) := by
  subst h; exact (Assn.block_add a k m).symm

set_option maxHeartbeats 2400000 in
/-- Verification of `splitFits` meeting `splitFitsSpec`. -/
theorem splitFits_meets {w : ℕ} {p : Program}
    {f surfFitsP surfBoundP checkParamsP leanFitsP rmFitsP d_s dFits_s dFits_l dFits_rm : ℕ}
    {σ Q θ_s : List ℕ → ℕ} {T_sf T_sb : List ℕ → ℕ → ℕ}
    {θ_lean : ℕ → ℕ} {T_fl : ℕ → ℕ → ℕ}
    {θ_rm : ℕ × ℕ → ℕ} {T_frm : ℕ × ℕ → ℕ → ℕ}
    (hσ10 : ∀ t, 10 ≤ σ t)
    (hQge : ∀ t, 3 * σ t + 5 ≤ Q t)
    (hSurfPoly : ∀ t N, θ_s t ≤ N →
      σ t ≤ (N + 2) ^ d_s ∧ Q t ≤ (N + 2) ^ d_s ∧ T_sb t N ≤ (N + 2) ^ d_s)
    (hp : p.procs[f]? = some (splitFits surfFitsP surfBoundP checkParamsP leanFitsP rmFitsP))
    (hsf : Meets w p surfFitsP (surfaceFitsSpec w θ_s dFits_s T_sf))
    (hsb : Meets w p surfBoundP (surfaceBoundSpec w σ Q T_sb))
    (hchk : Meets w p checkParamsP ((splitCheckParamsSpec w).withCost fun (_, _, N) _ =>
      1260 * N + 500))
    (hlf : Meets w p leanFitsP (thresholdFitsSpec w θ_lean dFits_l T_fl))
    (hrmf : Meets w p rmFitsP (thresholdFitsSpec2 w θ_rm dFits_rm T_frm)) :
    Meets w p f (splitFitsSpec w (splitThreshold σ Q θ_s θ_lean θ_rm)
      (splitFitsDegree d_s dFits_s dFits_l dFits_rm)
      (splitFitsCost σ Q θ_s T_sf T_sb T_fl T_frm)) := by
  sep_enter ⟨H, N, r⟩ with hH haFit hspFit
  wr_set dF := splitFitsDegree d_s dFits_s dFits_l dFits_rm
  wr_set big := fitsSpace dF H.encode.length N
  wr_set θ := splitThreshold σ Q θ_s θ_lean θ_rm
  wr_set s := σ H.encode
  wr_set q := Q H.encode
  wr_set g := splitG q
  wr_set hVal := splitH s q
  wr_set rVal := splitR s q
  wr_set β := splitBeta s q
  have hbig_ge : 8 * (H.encode.length + N + 2) ≤ big := by
    have h1 : 8 * fitsSpace 0 H.encode.length N ≤ big :=
      fitsSpace_le_div8 (by unfold dF splitFitsDegree; wr_omega)
    unfold fitsSpace at h1; simpa using h1
  have hN4 : N + 4 < 2 ^ w := by wr_omega
  -- Space slices: each of the 4 sub-calls plus 3 cells uses at most `big / 8`, so total ≤ `big`!
  wr_set sp1 := fitsSpace dFits_s H.encode.length N
  have hsp1_le : 8 * sp1 ≤ big := fitsSpace_le_div8 (by unfold dF splitFitsDegree; wr_omega)
  -- Step 1: `v1 := surfFitsP(a, aLen, N, h)`
  rw [show big + r = sp1 + (r + (big - sp1)) by wr_omega]
  sep_step from (H, N, r + (big - sp1)) with hv1_lo hv1_hi
  sep_step -- `if mem[h] == 0`
  · have hneg_s : ¬ θ_s H.encode ≤ N := by
      intro hle; rw [ite_eq_left hle] at hcond; wr_omega
    have hneg : ¬ θ H.encode ≤ N := fun h => hneg_s ((le_max_left _ _).trans h)
    dsimp only [splitFitsSpec]
    rw [ite_eq_right hneg_s, ite_eq_right hneg]
    sep_apply Assn.free_add' v1 r (big - sp1)
    sep_run
    unfold splitFitsCost; dsimp only [s, q, hVal, rVal, β, g]; wr_omega
  sep_step -- nop
  have hθs_le : θ_s H.encode ≤ N := by
    by_contra hlt; rw [ite_eq_right hlt] at hcond; exact hcond rfl
  obtain ⟨hs_poly, hq_poly, hTsb_poly⟩ := hSurfPoly H.encode N hθs_le
  have hsp2_le : 8 * (N + 2) ^ d_s ≤ big := fitsSpace_pow_le (by unfold dF splitFitsDegree; wr_omega)
  have hTsb_le : 8 * T_sb H.encode N ≤ big := by wr_omega
  -- Step 2: `v2 := surfBoundP(a, aLen, N, v1)`
  wr_set rem1 := big - sp1 - T_sb H.encode N
  have hrem1_eq : r + (big - sp1) = T_sb H.encode N + (r + rem1) := by dsimp [rem1]; wr_omega
  rw [hrem1_eq]
  sep_step from (H, N, r + rem1) with hv2_lo hv2_hi
  sep_step with hs_eq; subst hs_eq
  sep_step with hq_eq; subst hq_eq
  -- Step 3: `ok := checkParamsP(s, q, N, v2)`
  wr_set rem2 := rem1 - 3
  have hrem2_eq : r + rem1 = 3 + (r + rem2) := by dsimp [rem2, rem1]; wr_omega
  rw [hrem2_eq]
  sep_apply Assn.free_add' v2 3 (r + rem2)
  sep_apply Assn.free_le_block (a := v2) (n := 3)
  have hs10_p : 10 ≤ s := hσ10 H.encode
  have hqge_p : 3 * s + 5 ≤ q := hQge H.encode
  sep_step from (s, q, N) with hok_eq
  subst hok_eq
  sep_step -- `if ok == 0`
  · have hneg_p : ¬ (β ≤ N ∧ (g * g + 1) ^ rVal ≤ N) := by
      intro hok; rw [ite_eq_left hok] at hcond_1; wr_omega
    have hneg : ¬ θ H.encode ≤ N := by
      intro hle; apply hneg_p
      have h1 : max β ((g * g + 1) ^ rVal) ≤ N :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hle)
      exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩
    dsimp only [β, g, rVal] at hneg_p
    simp only [splitFitsSpec, hneg_p, hneg, ↓reduceIte]
    sep_step -- mem[h] := 0
    sep_apply pt_le_block_sf v1 s
    sep_apply pt_le_block_sf (v1 + 1) q
    sep_apply block_add_eq_sf (a := h + 1) (b := v1) (k := v1 - (h + 1)) (m := 1) (by wr_omega)
    sep_apply block_add_eq_sf (a := h + 1) (b := v1 + 1) (k := v1 - (h + 1) + 1) (m := 1) (by wr_omega)
    sep_apply block_add_eq_sf (a := h + 1) (b := v1 + 2) (k := v1 - (h + 1) + 1 + 1) (m := v2 - (v1 + 2)) (by wr_omega)
    sep_apply block_add_eq_sf (a := h + 1) (b := v2) (k := v1 - (h + 1) + 1 + 1 + (v2 - (v1 + 2))) (m := 3) (by wr_omega)
    rw [show v1 - (h + 1) + 1 + 1 + (v2 - (v1 + 2)) + 3 = v2 + 3 - (h + 1) by wr_omega]
    sep_apply Assn.free_add' (v2 + 3) r rem2
    sep_run
    unfold splitFitsCost; dsimp only [s, q, hVal, rVal, β, g]; rw [ite_eq_left hθs_le]; wr_omega
  sep_step -- nop
  have hok_p : β ≤ N ∧ (g * g + 1) ^ rVal ≤ N := by
    by_contra hnot; rw [ite_eq_right hnot] at hcond_1; exact hcond_1 rfl
  have hok_p' : splitBeta s q ≤ N ∧ (splitG q * splitG q + 1) ^ splitR s q ≤ N := hok_p
  simp only [hok_p'.1, hok_p'.2, and_self, ↓reduceIte]
  have hch := split_param_chain (hσ10 H.encode) (hQge H.encode)
  have hh_le_N : hVal ≤ N := by
    have h1 : splitH (σ H.encode) (Q H.encode) < splitR (σ H.encode) (Q H.encode) := hch.2.2.2.2.2.2.2.1
    have h2 : splitR (σ H.encode) (Q H.encode) < splitBeta (σ H.encode) (Q H.encode) := hch.2.2.2.2.2.2.2.2.1
    have h3 : splitBeta (σ H.encode) (Q H.encode) ≤ N := hok_p'.1
    change splitH (σ H.encode) (Q H.encode) ≤ N; wr_omega
  have hr_le_N : rVal ≤ N := by
    have h2 : splitR (σ H.encode) (Q H.encode) < splitBeta (σ H.encode) (Q H.encode) := hch.2.2.2.2.2.2.2.2.1
    have h3 : splitBeta (σ H.encode) (Q H.encode) ≤ N := hok_p'.1
    change splitR (σ H.encode) (Q H.encode) ≤ N; wr_omega
  have hdet_le_N : g * g - g ≤ N := by
    have hpow := hok_p'.2
    have hrpos : 1 ≤ splitR (σ H.encode) (Q H.encode) := by
      have := hch.2.2.2.2.2.2.2.1; wr_omega
    have hle : splitG (Q H.encode) * splitG (Q H.encode) + 1 ≤
        (splitG (Q H.encode) * splitG (Q H.encode) + 1) ^ splitR (σ H.encode) (Q H.encode) :=
      Nat.le_self_pow (by wr_omega) _
    change splitG (Q H.encode) * splitG (Q H.encode) - splitG (Q H.encode) ≤ N
    dsimp only [s, q] at hpow; wr_omega
  sep_step
  sep_step
  sep_step
  -- Step 4: `v3 := leanFitsP(hVal, N, v2 + 3)`
  wr_set sp3 := fitsSpace dFits_l hVal N
  have hsp3_le : 8 * sp3 ≤ big := by
    have h1 : sp3 ≤ fitsSpace (2 * dFits_l + 4) H.encode.length N :=
      fitsSpace_mul_param_le (by wr_omega)
    have h2 : 8 * fitsSpace (2 * dFits_l + 4) H.encode.length N ≤ big :=
      fitsSpace_le_div8 (by unfold dF splitFitsDegree; wr_omega)
    exact (Nat.mul_le_mul_left 8 h1).trans h2
  wr_set rem3 := rem2 - sp3
  have hrem3_eq : r + rem2 = sp3 + (r + rem3) := by dsimp [rem3, rem2, rem1]; wr_omega
  rw [hrem3_eq]
  sep_step from (hVal, N, r + rem3) with hv3_lo hv3_hi
  sep_step -- `if mem[v2 + 3] == 0`
  · have hneg_l : ¬ θ_lean hVal ≤ N := by
      intro hle; rw [ite_eq_left hle] at hcond_2; wr_omega
    have hneg : ¬ θ H.encode ≤ N := by
      intro hle; apply hneg_l
      exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hle))
    dsimp only [splitFitsSpec]
    rw [ite_eq_right hneg]
    sep_step -- mem[h] := 0
    sep_apply pt_le_block_sf v1 s
    sep_apply pt_le_block_sf (v1 + 1) q
    sep_apply pt_le_block_sf v2 hVal
    sep_apply pt_le_block_sf (v2 + 1) rVal
    sep_apply pt_le_block_sf (v2 + 2) (g * g - g)
    sep_apply pt_le_block_sf (v2 + 3) (if θ_lean hVal ≤ N then 1 else 0)
    have hmerge3 :
        Assn.block (h + 1) (v1 - (h + 1)) * Assn.block v1 1 * Assn.block (v1 + 1) 1 *
        Assn.block (v1 + 2) (v2 - (v1 + 2)) * Assn.block v2 1 * Assn.block (v2 + 1) 1 *
        Assn.block (v2 + 2) 1 * Assn.block (v2 + 3) 1 * Assn.block (v2 + 3 + 1) (v3 - (v2 + 3 + 1)) =
        Assn.block (h + 1) (v3 - (h + 1)) := by
      repeat' rw [block_add_eq_sf (by wr_omega)]
      congr 1; wr_omega
    sep_apply hmerge3
    sep_apply Assn.free_add' v3 r rem3
    sep_run
    unfold splitFitsCost; dsimp only [s, q, hVal, rVal, β, g]
    rw [ite_eq_left hθs_le, ite_eq_left ⟨hθs_le, hok_p'.1, hok_p'.2⟩]; wr_omega
  sep_step -- nop
  have hθl_le : θ_lean hVal ≤ N := by
    by_contra hlt; rw [ite_eq_right hlt] at hcond_2; exact hcond_2 rfl
  -- Step 5: `v4 := rmFitsP(rVal, det, N, v3)`
  wr_set sp4 := fitsSpace2 dFits_rm rVal (g * g - g) N
  have hsp4_le : 8 * sp4 ≤ big := by
    have h1 : sp4 ≤ fitsSpace (2 * dFits_rm + 4) H.encode.length N :=
      fitsSpace_mul_param_le (by wr_omega)
    have h2 : 8 * fitsSpace (2 * dFits_rm + 4) H.encode.length N ≤ big :=
      fitsSpace_le_div8 (by unfold dF splitFitsDegree; wr_omega)
    exact (Nat.mul_le_mul_left 8 h1).trans h2
  wr_set rem4 := rem3 - sp4
  have hrem4_eq : r + rem3 = sp4 + (r + rem4) := by dsimp [rem4, rem3, rem2, rem1]; wr_omega
  rw [hrem4_eq]
  sep_step from (rVal, g * g - g, N, r + rem4) with hv4_lo hv4_hi
  sep_step -- mem[h] := mem[v3]
  have hbit_eq : (if θ_rm (rVal, g * g - g) ≤ N then (1 : ℕ) else 0) =
      (if θ H.encode ≤ N then 1 else 0) := by
    refine if_congr ⟨fun hrm => ?_, fun hle => ?_⟩ rfl rfl
    · unfold θ splitThreshold
      exact max_le hθs_le (max_le (max_le hok_p.1 hok_p.2) (max_le hθl_le hrm))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hle))
  rw [hbit_eq]
  sep_apply pt_le_block_sf v1 s
  sep_apply pt_le_block_sf (v1 + 1) q
  sep_apply pt_le_block_sf v2 hVal
  sep_apply pt_le_block_sf (v2 + 1) rVal
  sep_apply pt_le_block_sf (v2 + 2) (g * g - g)
  sep_apply pt_le_block_sf (v2 + 3) (if θ_lean hVal ≤ N then 1 else 0)
  sep_apply pt_le_block_sf v3 (if θ_rm (rVal, g * g - g) ≤ N then 1 else 0)
  have hmerge4 :
      Assn.block (h + 1) (v1 - (h + 1)) * Assn.block v1 1 * Assn.block (v1 + 1) 1 *
      Assn.block (v1 + 2) (v2 - (v1 + 2)) * Assn.block v2 1 * Assn.block (v2 + 1) 1 *
      Assn.block (v2 + 2) 1 * Assn.block (v2 + 3) 1 * Assn.block (v2 + 3 + 1) (v3 - (v2 + 3 + 1)) *
      Assn.block v3 1 * Assn.block (v3 + 1) (v4 - (v3 + 1)) =
      Assn.block (h + 1) (v4 - (h + 1)) := by
    repeat' rw [block_add_eq_sf (by wr_omega)]
    congr 1; wr_omega
  sep_apply hmerge4
  sep_apply Assn.free_add' v4 r rem4
  sep_run
  unfold splitFitsCost; dsimp only [s, q, hVal, rVal, β, g]
  rw [ite_eq_left hθs_le, ite_eq_left ⟨hθs_le, hok_p'.1, hok_p'.2⟩]; wr_omega

/-- Fixed polynomial time exponent for `splitFitsCost`. -/
def splitFitsTimeDegree (d_s dT_s dT_l dT_rm : ℕ) : ℕ :=
  max (splitFitsDegree d_s dT_s dT_l dT_rm) 12 + 3

/-- Polynomial upper bound on `splitFitsCost`: lifts polynomial bounds on the three sub-testers
and `Surface`'s bound-evaluator capacity to `fitsSpace (splitFitsTimeDegree ...) target.length N`
for all `target` and `N`. -/
theorem splitFitsCost_le_fitsSpace
    {σ Q θ_s : List ℕ → ℕ} {T_sf T_sb : List ℕ → ℕ → ℕ}
    {T_fl : ℕ → ℕ → ℕ} {T_frm : ℕ × ℕ → ℕ → ℕ}
    {d_s dT_s dT_l dT_rm : ℕ}
    (hσ10 : ∀ t, 10 ≤ σ t)
    (hQge : ∀ t, 3 * σ t + 5 ≤ Q t)
    (hSurfPoly : ∀ t N, θ_s t ≤ N → T_sb t N ≤ (N + 2) ^ d_s)
    (hTsf : ∀ t N, T_sf t N ≤ fitsSpace dT_s t.length N)
    (hTfl : ∀ h N, T_fl h N ≤ fitsSpace dT_l h N)
    (hTfrm : ∀ a d N, T_frm (a, d) N ≤ fitsSpace2 dT_rm a d N)
    (target : List ℕ) (N : ℕ) :
    splitFitsCost σ Q θ_s T_sf T_sb T_fl T_frm target N ≤
      fitsSpace (splitFitsTimeDegree d_s dT_s dT_l dT_rm) target.length N := by
  unfold splitFitsCost
  dsimp only
  wr_set dF := splitFitsDegree d_s dT_s dT_l dT_rm
  wr_set E := max dF 12
  wr_set X := target.length + N + 2
  have hX2 : 2 ≤ X := by dsimp only [X]; wr_omega
  have hbig_E : fitsSpace dF target.length N ≤ fitsSpace E target.length N := by
    unfold fitsSpace; exact Nat.pow_le_pow_right (by wr_omega) (by dsimp only [E]; wr_omega)
  have h1 : T_sf target N ≤ fitsSpace E target.length N := by
    have ha := hTsf target N
    have hb : 8 * fitsSpace dT_s target.length N ≤ fitsSpace dF target.length N :=
      fitsSpace_le_div8 (by unfold dF splitFitsDegree; wr_omega)
    wr_omega
  have h2 : (if θ_s target ≤ N then T_sb target N + 1260 * N else 0) + 1000 ≤
      2 * fitsSpace E target.length N := by
    have hlin : 1260 * N + 1000 ≤ fitsSpace E target.length N := by
      have h1' : 1260 * N + 1000 ≤ 1800 * X := by dsimp only [X]; wr_omega
      have h2' : 1800 ≤ X ^ 11 := (by decide : 1800 ≤ 2 ^ 11).trans (Nat.pow_le_pow_left hX2 11)
      have h3' : 1800 * X ≤ X ^ 12 := by
        calc 1800 * X ≤ X ^ 11 * X := Nat.mul_le_mul_right X h2'
          _ = X ^ 12 := (pow_succ X 11).symm
      have h4' : X ^ 12 ≤ fitsSpace E target.length N := by
        unfold fitsSpace; exact Nat.pow_le_pow_right (by wr_omega) (by dsimp only [E]; wr_omega)
      wr_omega
    split_ifs with hθ
    · have hsb : T_sb target N ≤ fitsSpace E target.length N := by
        have hpow := hSurfPoly target N hθ
        have h8 : 8 * (N + 2) ^ d_s ≤ fitsSpace dF target.length N :=
          fitsSpace_pow_le (by unfold dF splitFitsDegree; wr_omega)
        wr_omega
      wr_omega
    · wr_omega
  have h3 : (if θ_s target ≤ N ∧ splitBeta (σ target) (Q target) ≤ N ∧
        (splitG (Q target) * splitG (Q target) + 1) ^ splitR (σ target) (Q target) ≤ N then
      T_fl (splitH (σ target) (Q target)) N +
        T_frm (splitR (σ target) (Q target), splitG (Q target) * splitG (Q target) - splitG (Q target)) N
      else 0) ≤ 2 * fitsSpace E target.length N := by
    split_ifs with hok
    · obtain ⟨_, hβN, hpowN⟩ := hok
      have hch := split_param_chain (hσ10 target) (hQge target)
      have hhN : splitH (σ target) (Q target) ≤ N := by
        have h1' := hch.2.2.2.2.2.2.2.1
        have h2' := hch.2.2.2.2.2.2.2.2.1
        wr_omega
      have hRN : splitR (σ target) (Q target) ≤ N := by
        have h2' := hch.2.2.2.2.2.2.2.2.1
        wr_omega
      have hdetN : splitG (Q target) * splitG (Q target) - splitG (Q target) ≤ N := by
        have hrpos : 1 ≤ splitR (σ target) (Q target) := by
          have := hch.2.2.2.2.2.2.2.1; wr_omega
        have hle := Nat.le_self_pow (by wr_omega : splitR (σ target) (Q target) ≠ 0)
          (splitG (Q target) * splitG (Q target) + 1)
        wr_omega
      have hfl : T_fl (splitH (σ target) (Q target)) N ≤ fitsSpace E target.length N := by
        have ha := hTfl (splitH (σ target) (Q target)) N
        have hb : fitsSpace dT_l (splitH (σ target) (Q target)) N ≤
            fitsSpace (2 * dT_l + 4) target.length N :=
          fitsSpace_mul_param_le (by wr_omega)
        have hc : 8 * fitsSpace (2 * dT_l + 4) target.length N ≤ fitsSpace dF target.length N :=
          fitsSpace_le_div8 (by unfold dF splitFitsDegree; wr_omega)
        wr_omega
      have hfrm : T_frm (splitR (σ target) (Q target),
            splitG (Q target) * splitG (Q target) - splitG (Q target)) N ≤
          fitsSpace E target.length N := by
        have ha := hTfrm (splitR (σ target) (Q target))
          (splitG (Q target) * splitG (Q target) - splitG (Q target)) N
        have hb : fitsSpace2 dT_rm (splitR (σ target) (Q target))
            (splitG (Q target) * splitG (Q target) - splitG (Q target)) N ≤
            fitsSpace (2 * dT_rm + 4) target.length N :=
          fitsSpace_mul_param_le (by wr_omega)
        have hc : 8 * fitsSpace (2 * dT_rm + 4) target.length N ≤ fitsSpace dF target.length N :=
          fitsSpace_le_div8 (by unfold dF splitFitsDegree; wr_omega)
        wr_omega
      wr_omega
    · exact Nat.zero_le _
  have h8 : 8 * fitsSpace E target.length N ≤
      fitsSpace (splitFitsTimeDegree d_s dT_s dT_l dT_rm) target.length N :=
    fitsSpace_le_div8 (by unfold splitFitsTimeDegree E dF; wr_omega)
  wr_omega

end MinorDecomp
