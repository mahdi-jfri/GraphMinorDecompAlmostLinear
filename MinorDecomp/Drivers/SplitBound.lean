module

public import MinorDecomp.Drivers.ForcingBound
public import MinorDecomp.Drivers.SurfaceContract
public import MinorDecomp.Drivers.DecomposeContracts
public import MinorDecomp.Torso.Lemma51
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime bound evaluator for Lemma 5.1 (`SplitBound`)

Evaluates the exact constants `(R, β)` of **Lemma 5.1 (Balanced split)** (Section 5) from
`SurfaceContract`'s runtime evaluator `(σ, Q)`:
* `ρ = 3σ + 3`
* `g = 2Q`
* `a = 6144 g^4`
* `h = max (ρ + 1) (30 · b_pl(a^2) + 3)`
* `R = 3h`
* `β = max (7R) (aMax + (aMax + 3σ)(2σ + 1))` where `aMax = 4σ + 3 + 6R`.

Because `splitBoundSpec`'s precondition guarantees `R H.encode < 2 ^ w` and `β H.encode < 2 ^ w`,
every intermediate value (including `planarForcingBound (a^2)`) fits below `2 ^ w`, so the
uncapped power loop `splitMulPow` computes `planarForcingBound (a^2)` in `O(a^2)` word operations
with zero overflow.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Target-indexed parameter functions and computability -/

/-- `R(H) = splitR (σ H) (Q H)`. -/
def splitROf (σ Q : List ℕ → ℕ) (target : List ℕ) : ℕ :=
  splitR (σ target) (Q target)

/-- `β(H) = splitBeta (σ H) (Q H)`. -/
def splitBetaOf (σ Q : List ℕ → ℕ) (target : List ℕ) : ℕ :=
  splitBeta (σ target) (Q target)

/-- `h(H) = splitH (σ H) (Q H)`. -/
def splitHOf (σ Q : List ℕ → ℕ) (target : List ℕ) : ℕ :=
  splitH (σ target) (Q target)

/-- Time/space budget of `splitBound`. -/
def splitBoundCost (Q : List ℕ → ℕ) (T_sb : List ℕ → ℕ → ℕ) (target : List ℕ) (N : ℕ) : ℕ :=
  T_sb target N + 1200 * (splitA (Q target) * splitA (Q target)) + 300

theorem splitROf_pos (σ Q : List ℕ → ℕ) (target : List ℕ) : 0 < splitROf σ Q target := by
  unfold splitROf splitR splitH splitRho; wr_omega

theorem computable_splitA : Computable splitA := by
  unfold splitA splitG
  have h2 : Computable (fun q : ℕ => 2 * q) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id
  have hsq : Computable (fun q : ℕ => (2 * q) * (2 * q)) :=
    Primrec.nat_mul.to_comp.comp h2 h2
  have hpow : Computable (fun q : ℕ => (2 * q) ^ 4) := by
    have h4 : Computable (fun q : ℕ => ((2 * q) * (2 * q)) * ((2 * q) * (2 * q))) :=
      Primrec.nat_mul.to_comp.comp hsq hsq
    refine h4.of_eq fun q => by ring
  exact Primrec.nat_mul.to_comp.comp (Computable.const 6144) hpow

theorem computable_splitHOf {σ Q : List ℕ → ℕ} (hσ : Computable σ) (hQ : Computable Q) :
    Computable (splitHOf σ Q) := by
  unfold splitHOf splitH splitRho
  have h1 : Computable (fun t => 3 * σ t + 3 + 1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 3) hσ) (Computable.const 3))
      (Computable.const 1)
  have ha : Computable (fun t => splitA (Q t)) := computable_splitA.comp hQ
  have ha2 : Computable (fun t => splitA (Q t) * splitA (Q t)) :=
    Primrec.nat_mul.to_comp.comp ha ha
  have h2 : Computable (fun t => 30 * planarForcingBound (splitA (Q t) * splitA (Q t)) + 3) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 30) (computable_planarForcingBound.comp ha2))
      (Computable.const 3)
  exact Primrec.nat_max.to_comp.comp h1 h2

theorem computable_splitROf {σ Q : List ℕ → ℕ} (hσ : Computable σ) (hQ : Computable Q) :
    Computable (splitROf σ Q) := by
  unfold splitROf splitR
  exact Primrec.nat_mul.to_comp.comp (Computable.const 3) (computable_splitHOf hσ hQ)

theorem computable_splitBetaOf {σ Q : List ℕ → ℕ} (hσ : Computable σ) (hQ : Computable Q) :
    Computable (splitBetaOf σ Q) := by
  unfold splitBetaOf splitBeta
  have hR := computable_splitROf hσ hQ
  have haMax : Computable (fun t => 4 * σ t + 3 + 6 * splitR (σ t) (Q t)) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 4) hσ) (Computable.const 3))
      (Primrec.nat_mul.to_comp.comp (Computable.const 6) hR)
  have hb1 : Computable (fun t => 7 * splitR (σ t) (Q t)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 7) hR
  have hb2 : Computable (fun t =>
      (4 * σ t + 3 + 6 * splitR (σ t) (Q t)) +
      ((4 * σ t + 3 + 6 * splitR (σ t) (Q t)) + 3 * σ t) * (2 * σ t + 1)) :=
    Primrec.nat_add.to_comp.comp haMax
      (Primrec.nat_mul.to_comp.comp
        (Primrec.nat_add.to_comp.comp haMax
          (Primrec.nat_mul.to_comp.comp (Computable.const 3) hσ))
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) hσ) (Computable.const 1)))
  exact Primrec.nat_max.to_comp.comp hb1 hb2

theorem almostLinear_splitBoundCost {Q : List ℕ → ℕ} {T_sb : List ℕ → ℕ → ℕ}
    (hQ : Computable Q) (hT : AlmostLinear T_sb) :
    AlmostLinear (splitBoundCost Q T_sb) := by
  unfold splitBoundCost
  have ha : Computable (fun t => splitA (Q t)) := computable_splitA.comp hQ
  have hc : Computable (fun t => 1200 * (splitA (Q t) * splitA (Q t)) + 300) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 1200) (Primrec.nat_mul.to_comp.comp ha ha))
      (Computable.const 300)
  have h1 := hT.add (AlmostLinear.of_computable_const hc)
  exact AlmostLinear.of_le (fun t N => by wr_omega) h1

/-! ## Elementary monotone bounds on `splitA`, `planarForcingBound`, `splitH`, `splitR`, `splitBeta` -/

theorem split_param_chain {s q : ℕ} (hs : 10 ≤ s) (hq : 3 * s + 5 ≤ q) :
    let g := splitG q
    let a := splitA q
    let aSq := a * a
    let bpl := planarForcingBound aSq
    let h := splitH s q
    let R := splitR s q
    let β := splitBeta s q
    0 < aSq ∧ 15 * aSq < 2 ^ (15 * aSq) ∧ 2 ^ (15 * aSq) ≤ bpl ∧
    g < a ∧ a < aSq ∧ 15 * aSq < bpl ∧ bpl < h ∧ h < R ∧ R < β ∧
    s < q ∧ q < g := by
  dsimp only [splitG, splitA, splitH, splitR, splitBeta, splitRho]
  have hq35 : 35 ≤ q := by wr_omega
  have hg : 70 ≤ 2 * q := by wr_omega
  have hg4 : 2 * q < (2 * q) ^ 4 := by
    have hsq : 2 * q < (2 * q) * (2 * q) := by wr_nlinarith
    have h4 : (2 * q) ^ 4 = ((2 * q) * (2 * q)) * ((2 * q) * (2 * q)) := by ring
    wr_nlinarith
  have ha_ge : 6144 * (2 * q) ^ 4 ≥ 2 := by wr_nlinarith
  have haSq_gt : 6144 * (2 * q) ^ 4 < (6144 * (2 * q) ^ 4) * (6144 * (2 * q) ^ 4) := by wr_nlinarith
  have hpow_gt : 15 * ((6144 * (2 * q) ^ 4) * (6144 * (2 * q) ^ 4)) <
      2 ^ (15 * ((6144 * (2 * q) ^ 4) * (6144 * (2 * q) ^ 4))) := Nat.lt_two_pow_self
  have hfac : 1 ≤ ((6144 * (2 * q) ^ 4) * (6144 * (2 * q) ^ 4)) ^
      (8 * ((6144 * (2 * q) ^ 4) * (6144 * (2 * q) ^ 4))) :=
    Nat.pow_pos (by wr_nlinarith)
  have hbpl_ge : 2 ^ (15 * ((6144 * (2 * q) ^ 4) * (6144 * (2 * q) ^ 4))) ≤
      planarForcingBound ((6144 * (2 * q) ^ 4) * (6144 * (2 * q) ^ 4)) := by
    unfold planarForcingBound; exact Nat.le_mul_of_pos_right _ hfac
  refine ⟨by wr_nlinarith, hpow_gt, hbpl_ge, by wr_nlinarith, haSq_gt, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega⟩

/-! ## Word-RAM procedures `splitMulPow`, `splitForcingBound`, `splitBound` -/

/-- Uncapped repeated multiplication `a * base ^ exp` assuming the final value fits in a word. -/
wram_def splitMulPow (a, base, exp) {
  i := 0
  while i < exp {
    a := a * base
    i := i + 1
  }
  return a
}

/-- Specification of `splitMulPow`. -/
def splitMulPowSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, base, exp) args =>
    ⌜args = [a, base, exp] ∧ 0 < base ∧ a * base ^ exp < 2 ^ w ∧
      base < 2 ^ w ∧ exp < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun (a, base, exp) _ v => ⌜v = a * base ^ exp⌝

theorem splitMulPow_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some splitMulPow) :
    Meets w p f ((splitMulPowSpec w).withCost fun x _ => 40 * x.2.2 + 20) := by
  sep_enter ⟨a, base, exp⟩ with hb hfit hbFit heFit hw
  sep_step
  sep_while (fun st : ℕ × ℕ =>
      (⟨[st.2, base, exp, st.1],
        st.1 ≤ exp ∧ st.2 = a * base ^ st.1,
        35 * (exp - st.1) + 10, []⟩ : SInv))
      (fun st => exp - st.1) from (0, a) with ⟨i, cur⟩
  · have hmul_fit : cur * base < 2 ^ w := by
      have hp1 : base ^ (i + 1) ≤ base ^ exp := Nat.pow_le_pow_right hb hcond
      have h1 : a * base ^ (i + 1) ≤ a * base ^ exp := Nat.mul_le_mul_left a hp1
      rw [hinv_1, Nat.mul_assoc, ← Nat.pow_succ]; exact lt_of_le_of_lt h1 hfit
    have heq : cur * base = a * base ^ (i + 1) := by rw [hinv_1, Nat.pow_succ, Nat.mul_assoc]
    sep_run
  · have hi : i = exp := by wr_omega
    have heq : cur = a * base ^ exp := hi ▸ hinv_1
    sep_run

/-- Uncapped evaluator for `planarForcingBound n` when `planarForcingBound n < 2 ^ w`. -/
wram_def splitForcingBound (powP : ℕ) (n) {
  p2 := powP(1, 2, 15 * n)
  b := powP(p2, n, 8 * n)
  return b
}

/-- Specification of `splitForcingBound`. -/
def splitForcingBoundSpec (w : ℕ) : Spec ℕ where
  pre := fun n args =>
    ⌜args = [n] ∧ 0 < n ∧ planarForcingBound n < 2 ^ w⌝
  post := fun n _ v => ⌜v = planarForcingBound n⌝

theorem splitForcingBound_meets {w : ℕ} {p : Program} {f powP : ℕ}
    (hp : p.procs[f]? = some (splitForcingBound powP))
    (hpow : Meets w p powP ((splitMulPowSpec w).withCost fun x _ => 40 * x.2.2 + 20)) :
    Meets w p f ((splitForcingBoundSpec w).withCost fun n _ => 1000 * n + 80) := by
  sep_enter n with hn hfit
  have h1 : 1 ≤ n ^ (8 * n) := Nat.pow_pos hn
  have hp2_le : 2 ^ (15 * n) ≤ planarForcingBound n := by
    unfold planarForcingBound; exact Nat.le_mul_of_pos_right _ h1
  have h15_lt : 15 * n < 2 ^ (15 * n) := Nat.lt_two_pow_self
  have hw2 : 2 < 2 ^ w := by
    have : 2 ≤ 2 ^ (15 * n) := le_trans (by wr_omega : 2 ≤ 15 * n) (Nat.le_of_lt h15_lt)
    wr_omega
  sep_step from (1, 2, 15 * n) with hp2_eq
  rw [Nat.one_mul] at hp2_eq
  subst hp2_eq
  sep_step from (2 ^ (15 * n), n, 8 * n) with hb_eq
  subst hb_eq
  sep_run

/-- Runtime evaluator of `(R, β)` for **Lemma 5.1** (`splitBoundSpec`). -/
wram_def splitBound (surfBoundP forcingP : ℕ) (a, aLen, N, h) {
  v := surfBoundP(a, aLen, N, h)
  s := mem[h]
  q := mem[h + 1]
  g := q + q
  g2 := g * g
  g4 := g2 * g2
  a0 := 6144 * g4
  aSq := a0 * a0
  bpl := forcingP(aSq)
  r1 := s + s + s + 4
  r2 := 30 * bpl + 3
  if r1 < r2 {
    hVal := r2
  } else {
    hVal := r1
  }
  rVal := hVal + hVal + hVal
  aMax := 4 * s + 3 + 6 * rVal
  b1 := 7 * rVal
  b2 := aMax + (aMax + 3 * s) * (s + s + 1)
  if b1 < b2 {
    betaVal := b2
  } else {
    betaVal := b1
  }
  mem[h] := rVal
  mem[h + 1] := betaVal
  return v
}

set_option maxHeartbeats 1600000 in
/-- Correctness and cost of `splitBound` (meeting `splitBoundSpec`). -/
theorem splitBound_meets {w : ℕ} {p : Program} {f surfBoundP forcingP : ℕ}
    {σ Q : List ℕ → ℕ} {T_sb : List ℕ → ℕ → ℕ}
    (hσ10 : ∀ t, 10 ≤ σ t)
    (hQge : ∀ t, 3 * σ t + 5 ≤ Q t)
    (hp : p.procs[f]? = some (splitBound surfBoundP forcingP))
    (hsb : Meets w p surfBoundP (surfaceBoundSpec w σ Q T_sb))
    (hforc : Meets w p forcingP ((splitForcingBoundSpec w).withCost fun n _ => 1000 * n + 80)) :
    Meets w p f (splitBoundSpec w (splitROf σ Q) (splitBetaOf σ Q) (splitBoundCost Q T_sb)) := by
  sep_enter ⟨H, N, r⟩ with hH haFit hRFit hβFit hspFit
  wr_set s := σ H.encode
  wr_set q := Q H.encode
  wr_set g := splitG q
  wr_set a0 := splitA q
  wr_set aSq := a0 * a0
  wr_set bpl := planarForcingBound aSq
  wr_set hVal := splitH s q
  wr_set rVal := splitR s q
  wr_set β := splitBeta s q
  unfold splitROf at hRFit
  unfold splitBetaOf at hβFit
  have hchain : 0 < aSq ∧ 15 * aSq < 2 ^ (15 * aSq) ∧ 2 ^ (15 * aSq) ≤ bpl ∧
      g < a0 ∧ a0 < aSq ∧ 15 * aSq < bpl ∧ bpl < hVal ∧ hVal < rVal ∧ rVal < β ∧
      s < q ∧ q < g :=
    split_param_chain (hσ10 H.encode) (hQge H.encode)
  have hβ_lt : β < 2 ^ w := hβFit
  have h6144_lt : 6144 < 2 ^ w := by
    have : 6144 ≤ a0 := by unfold a0 splitA; have : 1 ≤ g ^ 4 := Nat.one_le_pow 4 g (by wr_omega); wr_nlinarith
    wr_omega
  have ha0_lt : a0 < 2 ^ w := by wr_omega
  have haSq_lt : aSq < 2 ^ w := by wr_omega
  have hbpl_lt : bpl < 2 ^ w := by wr_omega
  have h30bpl_le : 30 * bpl + 3 ≤ hVal := by unfold hVal splitH; exact le_max_right _ _
  have h30bpl_lt : 30 * bpl + 3 < 2 ^ w := by wr_omega
  have hs_lt : s < 2 ^ w := by wr_omega
  have hq_lt : q < 2 ^ w := by wr_omega
  have haSq_pos : 0 < aSq := hchain.1
  have h15_bpl : 15 * aSq < bpl := hchain.2.2.2.2.2.1
  have hbpl_lt_h : bpl < hVal := hchain.2.2.2.2.2.2.1
  have hh_lt_R : hVal < rVal := hchain.2.2.2.2.2.2.2.1
  have hR_lt_β : rVal < β := hchain.2.2.2.2.2.2.2.2.1
  have hs_lt_q : s < q := hchain.2.2.2.2.2.2.2.2.2.1
  have hq_lt_g : q < g := hchain.2.2.2.2.2.2.2.2.2.2
  have hg_lt_a : g < a0 := hchain.2.2.2.1
  clear hchain
  have hT_le : T_sb H.encode N ≤ splitBoundCost Q T_sb H.encode N := by
    unfold splitBoundCost; wr_omega
  wr_set extra := splitBoundCost Q T_sb H.encode N - T_sb H.encode N
  have hfree_eq : splitBoundCost Q T_sb H.encode N + r = T_sb H.encode N + (r + extra) := by wr_omega
  rw [hfree_eq]
  sep_step from (H, N, r + extra) with hv_lo hv_hi
  sep_apply Assn.free_add' v r extra
  sep_step with hs_eq; subst hs_eq
  sep_step with hq_eq; subst hq_eq
  have hg_eq : q + q = g := by unfold g splitG; wr_omega
  sep_step with hg_s; rw [hg_eq] at hg_s; subst hg_s
  have hg4_le_a0 : g ^ 4 ≤ a0 := by unfold a0 splitA; change g ^ 4 ≤ 6144 * g ^ 4; wr_omega
  have hg2_fit : g * g < 2 ^ w := by
    have h1 : g * g ≤ g ^ 4 := by
      have : g ^ 4 = (g * g) * (g * g) := by ring
      wr_nlinarith
    wr_omega
  sep_step
  have hg4_eq : (g * g) * (g * g) = g ^ 4 := by ring
  have hg4_fit : (g * g) * (g * g) < 2 ^ w := by
    rw [hg4_eq]; wr_omega
  sep_step with hg4_s; rw [hg4_eq] at hg4_s; subst hg4_s
  have ha0_eq : 6144 * g ^ 4 = a0 := rfl
  sep_step with ha0_s; rw [ha0_eq] at ha0_s; subst ha0_s
  sep_step
  sep_step from aSq
  have h3s5_le_q : 3 * s + 5 ≤ q := hQge H.encode
  have h7r_le_β : 7 * rVal ≤ β := le_max_left _ _
  have hb2_le_β : (4 * s + 3 + 6 * rVal) + ((4 * s + 3 + 6 * rVal) + 3 * s) * (2 * s + 1) ≤ β :=
    le_max_right _ _
  have hr1_eq : s + s + s + 4 = splitRho s + 1 := by unfold splitRho; wr_omega
  have hr1_fit : s + s + s + 4 < 2 ^ w := by wr_omega
  sep_step with hr1; rw [hr1_eq] at hr1; subst hr1
  sep_step with hr2; subst hr2
  -- Branch on `max (splitRho s + 1) (30 * bpl + 3)`
  sep_step
  · sep_step with hh1; subst hh1
    have hh_eq : 30 * bpl + 3 = hVal := by
      unfold hVal splitH; dsimp only [bpl, aSq, a0, g, q, s] at hcond ⊢; wr_omega
    rw [hh_eq]
    have hr_eq : hVal + hVal + hVal = rVal := by unfold rVal splitR; wr_omega
    sep_step with hr_s; rw [hr_eq] at hr_s; subst hr_s
    have h4s6r_fit : 4 * s + 3 + 6 * rVal < 2 ^ w := by wr_omega
    have h7r_fit : 7 * rVal < 2 ^ w := by wr_omega
    sep_step with ham_s; subst ham_s
    sep_step
    have hb2_eq : 4 * s + 3 + 6 * rVal + (4 * s + 3 + 6 * rVal + 3 * s) * (s + s + 1) =
        (4 * s + 3 + 6 * rVal) + ((4 * s + 3 + 6 * rVal) + 3 * s) * (2 * s + 1) := by ring
    have hb2_term_fit : (4 * s + 3 + 6 * rVal + 3 * s) * (s + s + 1) < 2 ^ w := by
      have : (4 * s + 3 + 6 * rVal + 3 * s) * (s + s + 1) =
          (4 * s + 3 + 6 * rVal + 3 * s) * (2 * s + 1) := by ring
      wr_omega
    have hb2_fit : 4 * s + 3 + 6 * rVal + (4 * s + 3 + 6 * rVal + 3 * s) * (s + s + 1) < 2 ^ w := by
      rw [hb2_eq]; exact lt_of_le_of_lt hb2_le_β hβ_lt
    sep_step with hb2_s; rw [hb2_eq] at hb2_s; subst hb2_s
    have hcost_eq : splitBoundCost Q T_sb H.encode N = T_sb H.encode N + 1200 * aSq + 300 := rfl
    have hr_of : rVal = splitROf σ Q H.encode := rfl
    have hβ_of : β = splitBetaOf σ Q H.encode := rfl
    sep_step
    · sep_step with hbv
      have hbe : (4 * s + 3 + 6 * rVal) + ((4 * s + 3 + 6 * rVal) + 3 * s) * (2 * s + 1) = β := by
        change _ = max (7 * rVal) ((4 * s + 3 + 6 * rVal) + ((4 * s + 3 + 6 * rVal) + 3 * s) * (2 * s + 1))
        wr_omega
      rw [hbe] at hbv; subst hbv
      rw [hr_of, hβ_of]
      sep_run
    · sep_step
      have hbe : 7 * rVal = β := by
        change _ = max (7 * rVal) ((4 * s + 3 + 6 * rVal) + ((4 * s + 3 + 6 * rVal) + 3 * s) * (2 * s + 1))
        wr_omega
      rw [hbe, hr_of, hβ_of]
      sep_run
  · exfalso
    have ha0_le_aSq : a0 ≤ aSq := Nat.le_mul_self a0
    have : splitRho s + 1 < 30 * bpl + 3 := by unfold splitRho; wr_omega
    exact absurd hcond (by wr_omega)

end MinorDecomp
