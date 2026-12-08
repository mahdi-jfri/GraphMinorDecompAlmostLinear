module

public import MinorDecomp.Grid.ApexGridSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime parameter computation for `[KPS, Lemma 5.7]`

This file implements and verifies the parameter-free deterministic Word-RAM routines that compute
every derived constant of `[KPS, Lemma 5.7]` (`apexGridOrder h p`, `agMargin h p`, `agSide h p`,
`agSpacing h`, `agNumY h p`, `(grid q q).m`, `agDeg p`, `p ^ 4`, `p * p`, `q - 1 - mgn`) from
runtime arguments `(h, p)`:

* `agMax`: computes `max a b` in `O(1)` steps.
* `agIntSqrt`: computes `Nat.sqrt x` in `O(Nat.sqrt x + 1)` steps using only additions.
* `agComputeParams`: computes all 10 runtime parameters into a 10-word output array in
  `O(agSide h p + 1)` steps.
* `agOrderEntry`: top-level runtime evaluator meeting `apexGridOrderSpec`.
* `agParamsMod`: deterministic linkable `Module String` bundling these four procedures.
* `computable_apexGridOrder`, `computable_apexGridTimeConst`, `computable_apexGridOrderCost`:
  Mathlib `Computable` proofs for the parameter functions of `ApexGridContract`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Computability of `[KPS, Lemma 5.7]` parameter functions -/

theorem primrec_ktw18Margin : Primrec ktw18Margin := by
  unfold ktw18Margin
  exact Primrec.nat_add.comp
    (Primrec.nat_div.comp
      (Primrec.nat_mul.comp Primrec.id (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
      (Primrec.const 2))
    (Primrec.const 3)

theorem primrec_ktw18Spacing : Primrec ktw18Spacing := by
  unfold ktw18Spacing
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_div.comp
        (Primrec.nat_mul.comp Primrec.id (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
        (Primrec.const 2)))
    (Primrec.const 9)

theorem primrec_ktw18MatchingBound : Primrec ktw18MatchingBound := by
  unfold ktw18MatchingBound
  have hr : Primrec fun t : ℕ => max 1 (t * (t - 1) / 2) :=
    Primrec₂.comp Primrec.nat_max (Primrec.const 1)
      (Primrec.nat_div.comp
        (Primrec.nat_mul.comp Primrec.id (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
        (Primrec.const 2))
  have hnBot : Primrec fun t : ℕ => 4 * max 1 (t * (t - 1) / 2) * max 1 (t * (t - 1) / 2) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hr) hr
  have hnTop : Primrec fun t : ℕ =>
      2 * (4 * max 1 (t * (t - 1) / 2) * max 1 (t * (t - 1) / 2)) *
        (4 * max 1 (t * (t - 1) / 2) * max 1 (t * (t - 1) / 2)) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hnBot) hnBot
  have hk2 : Primrec fun t : ℕ =>
      2 * (2 * (4 * max 1 (t * (t - 1) / 2) * max 1 (t * (t - 1) / 2)) *
        (4 * max 1 (t * (t - 1) / 2) * max 1 (t * (t - 1) / 2))) *
        (2 * (4 * max 1 (t * (t - 1) / 2) * max 1 (t * (t - 1) / 2)) *
          (4 * max 1 (t * (t - 1) / 2) * max 1 (t * (t - 1) / 2))) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hnTop) hnTop
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hr) hk2

private theorem primrec_pow4 : Primrec fun p : ℕ => p ^ 4 := by
  have heq : (fun p : ℕ => p ^ 4) = fun p : ℕ => (p * p) * (p * p) := by funext p; ring
  rw [heq]
  have hsq : Primrec fun p : ℕ => p * p := Primrec.nat_mul.comp Primrec.id Primrec.id
  exact Primrec.nat_mul.comp hsq hsq

theorem primrec_agDeg : Primrec agDeg := by
  unfold agDeg
  exact Primrec₂.comp Primrec.nat_max (Primrec.const 2) primrec_pow4

theorem primrec_agSide : Primrec fun x : ℕ × ℕ => agSide x.1 x.2 := by
  unfold agSide
  have hh' : Primrec fun x : ℕ × ℕ => max 2 x.1 :=
    Primrec₂.comp Primrec.nat_max (Primrec.const 2) Primrec.fst
  exact Primrec.nat_add.comp
    (Primrec.nat_sqrt.comp
      (Primrec.nat_mul.comp (primrec_agDeg.comp Primrec.snd)
        (primrec_ktw18MatchingBound.comp hh')))
    (Primrec.const 1)

theorem primrec_agMargin : Primrec fun x : ℕ × ℕ => agMargin x.1 x.2 := by
  unfold agMargin
  have hh' : Primrec fun x : ℕ × ℕ => max 2 x.1 :=
    Primrec₂.comp Primrec.nat_max (Primrec.const 2) Primrec.fst
  exact Primrec₂.comp Primrec.nat_max Primrec.snd (primrec_ktw18Margin.comp hh')

theorem primrec_agSpacing : Primrec agSpacing := by
  unfold agSpacing
  exact primrec_ktw18Spacing.comp (Primrec₂.comp Primrec.nat_max (Primrec.const 2) Primrec.id)

theorem primrec_agNumY : Primrec fun x : ℕ × ℕ => agNumY x.1 x.2 := by
  unfold agNumY
  exact Primrec.nat_mul.comp primrec_agSide primrec_agSide

theorem primrec_apexGridOrder : Primrec fun x : ℕ × ℕ => apexGridOrder x.1 x.2 := by
  have heq : (fun x : ℕ × ℕ => apexGridOrder x.1 x.2) =
      fun x : ℕ × ℕ => 2 * agMargin x.1 x.2 + agSide x.1 x.2 * agSpacing x.1 + 1 := by
    funext x; exact apexGridOrder_eq x.1 x.2
  rw [heq]
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) primrec_agMargin)
      (Primrec.nat_mul.comp primrec_agSide (primrec_agSpacing.comp Primrec.fst)))
    (Primrec.const 1)

theorem computable_apexGridOrder : Computable fun x : ℕ × ℕ => apexGridOrder x.1 x.2 :=
  primrec_apexGridOrder.to_comp

theorem computable_apexGridTimeConst : Computable fun x : ℕ × ℕ => apexGridTimeConst x.1 x.2 := by
  unfold apexGridTimeConst
  refine Primrec.to_comp ?_
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp (Primrec.const 200) primrec_apexGridOrder)
          primrec_apexGridOrder)
        (Primrec.nat_mul.comp (Primrec.const 200) primrec_agNumY))
      (Primrec.nat_mul.comp (Primrec.const 200) (primrec_pow4.comp Primrec.snd)))
    (Primrec.const 2000)

theorem computable_apexGridOrderCost : Computable fun x : ℕ × ℕ => apexGridOrderCost x.1 x.2 := by
  unfold apexGridOrderCost
  refine Primrec.to_comp ?_
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4) primrec_agNumY)
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp (Primrec.const 2) primrec_apexGridOrder)
          primrec_apexGridOrder))
      (Primrec.nat_mul.comp (Primrec.const 40) primrec_agSide))
    (Primrec.const 350)

/-! ## Section 2: `agMax` and integer square root (`agIntSqrt`) -/

/-- Returns `max a b` in `O(1)` steps. -/
wram_def agMax (a, b) {
  if a < b {
    return b
  } else {
    return a
  }
}

def agMaxSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (a, b) args => ⌜args = [a, b] ∧ 1 < 2 ^ w⌝
  post := fun (a, b) args res => ⌜args = [a, b] ∧ res = max a b⌝

theorem agMax_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some agMax) :
    Meets w prog f ((agMaxSpec w).withCost fun _ _ => 10) := by
  sep_enter ⟨a, b⟩ with hw1
  sep_step
  · sep_step
  · sep_step

/-- Computes `Nat.sqrt x` using additions only (`(s + 1)^2` incremented by `2s + 3`). -/
wram_def agIntSqrt (x) {
  s := 0
  sq := 1
  x1 := x + 1
  while sq < x1 {
    s := s + 1
    sq := sq + s + s + 1
  }
  return s
}

def agIntSqrtSpec (w : ℕ) : Spec ℕ where
  pre := fun x args =>
    ⌜args = [x] ∧ (Nat.sqrt x + 2) * (Nat.sqrt x + 2) < 2 ^ w⌝
  post := fun x args res =>
    ⌜args = [x] ∧ res = Nat.sqrt x⌝

def agIntSqrtCost (x : ℕ) : ℕ :=
  40 * Nat.sqrt x + 50

theorem agIntSqrt_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some agIntSqrt) :
    Meets w prog f ((agIntSqrtSpec w).withCost fun x _ => agIntSqrtCost x) := by
  sep_enter x with hfit
  have hsq_lt : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
  have h1w : 1 < 2 ^ w := by wr_nlinarith
  have hx1w : x + 1 < 2 ^ w := by wr_nlinarith
  sep_step; sep_step; sep_step
  sep_while
    (fun (st : ℕ × ℕ) =>
      let s := st.1; let sq := st.2
      ⟨[x, s, sq, x + 1],
       s ≤ Nat.sqrt x ∧ sq = (s + 1) * (s + 1) ∧ s * s ≤ x,
       40 * (Nat.sqrt x - s) + 20,
       []⟩)
    (fun st => Nat.sqrt x - st.1)
    from (0, 1)
    with ⟨s, sq⟩
  · have hsq_le : (s + 1) * (s + 1) ≤ x := by wr_omega
    have hs1_le : s + 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr hsq_le
    have hs1_w : s + 1 < 2 ^ w := by wr_nlinarith
    have hsq1_w : sq + (s + 1) < 2 ^ w := by wr_nlinarith
    have hsq2_w : sq + (s + 1) + (s + 1) < 2 ^ w := by wr_nlinarith
    have hsq3_w : sq + (s + 1) + (s + 1) + 1 < 2 ^ w := by wr_nlinarith
    sep_run
    rw [hinv_1]; ring
  · have hlt : x < (s + 1) * (s + 1) := by wr_omega
    have heq : s = Nat.sqrt x := Nat.eq_sqrt.mpr ⟨by assumption, hlt⟩
    sep_step
  · unfold agIntSqrtCost; push_cast; wr_omega

/-! ## Section 3: Runtime parameter evaluator (`agComputeParams`, `agOrderEntry`) -/

/-- Exact 10-word list of `[KPS, Lemma 5.7]` parameters for `(h, p)`. -/
def agParamList (h p : ℕ) : List ℕ :=
  let q := apexGridOrder h p
  [q, agMargin h p, agSide h p, agSpacing h, agNumY h p, (grid q q).m,
   agDeg p, p ^ 4, p * p, q - 1 - agMargin h p]

/-- Computes `agParamList h p` at run time into `outParams[0..9]`. -/
wram_def agComputeParams (maxP sqrtP : ℕ) (h, p, outParams) {
  h1 := maxP(2, h)
  r0 := (h1 * (h1 - 1)) / 2
  r := maxP(1, r0)
  nBot := 4 * r * r
  nTop := 2 * nBot * nBot
  k2 := 2 * nTop * nTop
  k := 4 * r * k2
  p2 := p * p
  p4 := p2 * p2
  d := maxP(2, p4)
  dk := d * k
  sq := sqrtP(dk)
  side := sq + 1
  numY := side * side
  mgn := maxP(p, r0 + 3)
  spc := r0 + r0 + 9
  q := mgn + mgn + side * spc + 1
  gm := (q + q) * (q - 1)
  c2 := q - 1 - mgn
  mem[outParams] := q
  mem[outParams + 1] := mgn
  mem[outParams + 2] := side
  mem[outParams + 3] := spc
  mem[outParams + 4] := numY
  mem[outParams + 5] := gm
  mem[outParams + 6] := d
  mem[outParams + 7] := p4
  mem[outParams + 8] := p2
  mem[outParams + 9] := c2
  return 0
}

def agComputeParamsSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (h, p) args => ⨆ outParams : ℕ,
    ⌜args = [h, p, outParams] ∧
      outParams + 10 < 2 ^ w ∧
      4 * agNumY h p + 2 * apexGridOrder h p * apexGridOrder h p + 20 < 2 ^ w⌝ *
    Assn.free outParams 10
  post := fun (h, p) args res => ⨆ outParams : ℕ,
    ⌜args = [h, p, outParams] ∧ res = 0⌝ *
    Assn.list outParams (agParamList h p)

def agComputeParamsCost (h p : ℕ) : ℕ :=
  40 * agSide h p + 300

lemma ag_param_bounds {h p w : ℕ}
    (hfit : 4 * agNumY h p + 2 * apexGridOrder h p * apexGridOrder h p + 20 < 2 ^ w) :
    let h' := max 2 h
    let r0 := h' * (h' - 1) / 2
    let r := max 1 r0
    let nBot := 4 * r * r
    let nTop := 2 * nBot * nBot
    let k2 := 2 * nTop * nTop
    let k := 4 * r * k2
    let d := agDeg p
    let side := agSide h p
    let numY := agNumY h p
    let mgn := agMargin h p
    let spc := agSpacing h
    let q := apexGridOrder h p
    h' * (h' - 1) < 2 ^ w ∧
    k ≤ numY ∧
    d * k ≤ numY ∧
    (Nat.sqrt (d * k) + 2) * (Nat.sqrt (d * k) + 2) ≤ 4 * numY ∧
    p * p < q * q ∧
    p ^ 4 ≤ numY ∧
    r0 < mgn ∧
    mgn < q ∧
    2 * mgn + side * spc + 1 = q ∧
    2 * q * (q - 1) ≤ 2 * q * q ∧
    2 < 2 ^ w := by
  dsimp only
  wr_set h' := max 2 h
  wr_set r0 := h' * (h' - 1) / 2
  wr_set r := max 1 r0
  wr_set nBot := 4 * r * r
  wr_set nTop := 2 * nBot * nBot
  wr_set k2 := 2 * nTop * nTop
  wr_set k := 4 * r * k2
  wr_set d := agDeg p
  wr_set side := agSide h p
  wr_set numY := agNumY h p
  wr_set mgn := agMargin h p
  wr_set spc := agSpacing h
  wr_set q := apexGridOrder h p
  have hh'_ge2 : 2 ≤ h' := le_max_left _ _
  have hr0_ge1 : 1 ≤ r0 := by
    have hh1 : 1 ≤ h' - 1 := by wr_omega
    have h2 : 2 ≤ h' * (h' - 1) := by wr_nlinarith
    exact (Nat.le_div_iff_mul_le (by wr_omega)).mpr (by wr_omega)
  have hr_ge1 : 1 ≤ r := le_max_left _ _
  have hdk_le : d * k ≤ numY := agSide_sq_ge h p
  have hd_ge2 : 2 ≤ d := agDeg_ge_two p
  have hk_le : k ≤ numY := le_trans (Nat.le_mul_of_pos_left k (by wr_omega)) hdk_le
  have hsq2_le : (Nat.sqrt (d * k) + 2) * (Nat.sqrt (d * k) + 2) ≤ 4 * numY := by
    have hside_def : side = Nat.sqrt (d * k) + 1 := rfl
    have hside_ge1 : 1 ≤ side := agSide_pos h p
    have hnumY_def : numY = side * side := rfl
    wr_nlinarith
  have hmgn_def : mgn = max p (r0 + 3) := rfl
  have hr0_lt_mgn : r0 < mgn := by wr_omega
  have hq_eq : 2 * mgn + side * spc + 1 = q := (apexGridOrder_eq h p).symm
  have hmgn_lt_q : mgn < q := by wr_omega
  have hp_lt_q : p < q := by wr_omega
  have hp2_lt : p * p < q * q := Nat.mul_lt_mul'' hp_lt_q hp_lt_q
  have hk_ge1 : 1 ≤ k := by
    have : 1 ≤ nBot := by dsimp only [nBot]; wr_nlinarith
    have : 1 ≤ nTop := by dsimp only [nTop]; wr_nlinarith
    have : 1 ≤ k2 := by dsimp only [k2]; wr_nlinarith
    dsimp only [k]; wr_nlinarith
  have hp4_le : p ^ 4 ≤ numY :=
    le_trans (agDeg_ge_p4 p) (le_trans (Nat.le_mul_of_pos_right d hk_ge1) hdk_le)
  have h2q2 : 2 * q * q = 2 * (q * q) := by ring
  have hq_le_q2 : q ≤ q * q := Nat.le_mul_of_pos_right q (apexGridOrder_pos h p)
  have hh'prod_lt : h' * (h' - 1) < 2 ^ w := by
    have hdiv : h' * (h' - 1) ≤ 2 * r0 + 1 := by
      have := Nat.div_add_mod (h' * (h' - 1)) 2
      have := Nat.mod_lt (h' * (h' - 1)) (by wr_omega : 0 < 2)
      dsimp only [r0]; wr_omega
    wr_omega
  have hgm_le : 2 * q * (q - 1) ≤ 2 * q * q := Nat.mul_le_mul_left (2 * q) (Nat.sub_le q 1)
  exact ⟨hh'prod_lt, hk_le, hdk_le, hsq2_le, hp2_lt, hp4_le, hr0_lt_mgn, hmgn_lt_q, hq_eq, hgm_le, by wr_omega⟩

private lemma free_10_eq_list (a : ℕ) :
    Assn.free a 10 = Assn.list a [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

private theorem agComputeParams_meets_vars {w h p h' r0 r nBot nTop k2 k d side numY mgn spc q gm : ℕ}
    {prog : Program} {f maxP sqrtP : ℕ}
    (hh' : h' = max 2 h) (hr0 : r0 = h' * (h' - 1) / 2) (hr : r = max 1 r0)
    (hnBot : nBot = 4 * r * r) (hnTop : nTop = 2 * nBot * nBot) (hk2 : k2 = 2 * nTop * nTop)
    (hk : k = 4 * r * k2) (hd : d = agDeg p) (hside : side = Nat.sqrt (d * k) + 1)
    (hnumY : numY = side * side) (hmgn : mgn = max p (r0 + 3)) (hspc : spc = r0 + r0 + 9)
    (hq : q = mgn + mgn + side * spc + 1) (hgm : gm = (q + q) * (q - 1))
    (hparamEq : agParamList h p = [q, mgn, side, spc, numY, gm, d, p ^ 4, p * p, q - 1 - mgn])
    (hsideEq : agSide h p = side) (hnumYEq : agNumY h p = numY) (hqEq : apexGridOrder h p = q)
    (hp : prog.procs[f]? = some (agComputeParams maxP sqrtP))
    (hmax : Meets w prog maxP ((agMaxSpec w).withCost fun _ _ => 10))
    (hsqrt : Meets w prog sqrtP ((agIntSqrtSpec w).withCost fun x _ => agIntSqrtCost x)) :
    Meets w prog f
      ((Spec.mk
        (fun (_ : Unit) args => ⨆ outParams : ℕ,
          ⌜args = [h, p, outParams] ∧ outParams + 10 < 2 ^ w ∧ 4 * numY + 2 * q * q + 20 < 2 ^ w⌝ *
          Assn.free outParams 10)
        (fun (_ : Unit) args res => ⨆ outParams : ℕ,
          ⌜args = [h, p, outParams] ∧ res = 0⌝ *
          Assn.list outParams (agParamList h p))).withCost fun _ _ => 40 * side + 300) := by
  sep_enter _ with houtW hfit
  have hfit0 : 4 * agNumY h p + 2 * apexGridOrder h p * apexGridOrder h p + 20 < 2 ^ w := by
    rw [hnumYEq, hqEq]; exact hfit
  obtain ⟨hh'prod_lt, hk_le, hdk_le, hsq2_le, hp2_lt, hp4_le, hr0_lt_mgn, hmgn_lt_q, hq_eq, hgm_le, h2w⟩ :=
    ag_param_bounds hfit0
  rw [← hh'] at hh'prod_lt
  have hktw_eq : ktw18MatchingBound (max 2 h) = k := by
    unfold ktw18MatchingBound; dsimp only; rw [← hh', ← hr0, ← hr, ← hnBot, ← hnTop, ← hk2, ← hk]
  have hp4_le' : p ^ 4 ≤ numY := by rwa [hnumYEq] at hp4_le
  have hp2_lt' : p * p < q * q := by rwa [hqEq] at hp2_lt
  have hdk_le' : d * k ≤ numY := by
    have hdk : agDeg p * ktw18MatchingBound (max 2 h) ≤ agNumY h p := agSide_sq_ge h p
    rwa [← hd, hktw_eq, hnumYEq] at hdk
  have hd2 : 2 ≤ d := by rw [hd]; exact agDeg_ge_two p
  have hk_le' : k ≤ numY := le_trans (Nat.le_mul_of_pos_left k (by wr_omega)) hdk_le'
  clear hfit0 hk_le hdk_le hsq2_le hp2_lt hp4_le hr0_lt_mgn hmgn_lt_q hq_eq hgm_le hktw_eq
  have h1w : 1 < 2 ^ w := by wr_omega
  have h2q2 : 2 * q * q = 2 * (q * q) := by ring
  have hq_ge1 : 1 ≤ q := by wr_omega
  have hq_le_q2 : q ≤ q * q := Nat.le_mul_of_pos_right q hq_ge1
  have hr_ge1 : 1 ≤ r := by rw [hr]; exact le_max_left _ _
  have hnBot_ge1 : 1 ≤ nBot := by wr_nlinarith only [hr_ge1, hnBot]
  have hnTop_ge1 : 1 ≤ nTop := by wr_nlinarith only [hnBot_ge1, hnTop]
  have hk2_ge1 : 1 ≤ k2 := by wr_nlinarith only [hnTop_ge1, hk2]
  have h4r_le : 4 * r ≤ nBot := by wr_nlinarith only [hr_ge1, hnBot]
  have hnBot_le : nBot ≤ k := by
    have h1 : nBot ≤ nTop := by wr_nlinarith only [hnBot_ge1, hnTop]
    have h2 : nTop ≤ k2 := by wr_nlinarith only [hnTop_ge1, hk2]
    have h3 : k2 ≤ k := by wr_nlinarith only [hr_ge1, hk2_ge1, hk]
    wr_omega
  have hnTop_le : nTop ≤ k := by
    have h2 : nTop ≤ k2 := by wr_nlinarith only [hnTop_ge1, hk2]
    have h3 : k2 ≤ k := by wr_nlinarith only [hr_ge1, hk2_ge1, hk]
    wr_omega
  have hk2_le : k2 ≤ k := by wr_nlinarith only [hr_ge1, hk2_ge1, hk]
  have h2nBot_le : 2 * nBot ≤ nTop := by wr_nlinarith only [hnBot_ge1, hnTop]
  have h2nTop_le : 2 * nTop ≤ k2 := by wr_nlinarith only [hnTop_ge1, hk2]
  have hsq2_le' : (Nat.sqrt (d * k) + 2) * (Nat.sqrt (d * k) + 2) ≤ 4 * numY := by
    have hs1 : 1 ≤ side := by wr_omega
    wr_nlinarith only [hnumY, hside, hs1]
  have hp4_eq : p * p * (p * p) = p ^ 4 := by ring
  have hmax_d : max 2 (p * p * (p * p)) = d := by rw [hp4_eq, hd]; rfl
  have hside_le : side ≤ numY := by rw [hnumY]; exact Nat.le_mul_of_pos_right _ (by wr_omega)
  have hspc_le_prod : spc ≤ side * spc := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hgm_lt : (q + q) * (q - 1) < 2 ^ w := by
    have : (q + q) * (q - 1) = 2 * q * (q - 1) := by ring
    have hle : 2 * q * (q - 1) ≤ 2 * q * q := Nat.mul_le_mul_left (2 * q) (Nat.sub_le q 1)
    wr_omega
  have h4r_lt : 4 * r < 2 ^ w := by wr_omega
  have hnBot_lt : nBot < 2 ^ w := by wr_omega
  have h2nBot_lt : 2 * nBot < 2 ^ w := by wr_omega
  have hnTop_lt : nTop < 2 ^ w := by wr_omega
  have h2nTop_lt : 2 * nTop < 2 ^ w := by wr_omega
  have hk2_lt : k2 < 2 ^ w := by wr_omega
  have hk_lt : k < 2 ^ w := by wr_omega
  have hp2_lt_w : p * p < 2 ^ w := by wr_omega
  have hp4_lt_w : p * p * (p * p) < 2 ^ w := by rw [hp4_eq]; wr_omega
  have hdk_lt_w : d * k < 2 ^ w := by wr_omega
  have h2q_lt : q + q < 2 ^ w := by wr_omega
  have hr0_lt_mgn' : r0 < mgn := by wr_omega
  have hmgn_lt_q' : mgn < q := by wr_omega
  sep_step from (2, h) -- h1 := maxP(2, h)
  rw [← hh']
  sep_step -- r0
  rw [hr0_1.trans hr0.symm]; clear hr0_1 r0_1
  sep_step from (1, r0) -- r := maxP(1, r0)
  rw [← hr]
  sep_step -- nBot
  rw [hnBot_1.trans hnBot.symm]; clear hnBot_1 nBot_1
  sep_step -- nTop
  rw [hnTop_1.trans hnTop.symm]; clear hnTop_1 nTop_1
  sep_step -- k2
  rw [hk2_1.trans hk2.symm]; clear hk2_1 k2_1
  sep_step -- k
  rw [hk_1.trans hk.symm]; clear hk_1 k_1
  sep_step; sep_step -- p2, p4
  sep_step from (2, p * p * (p * p)) -- d := maxP(2, p4)
  rw [hd_1.trans hmax_d]; clear hd_1 d_1
  sep_step -- dk
  sep_step from (d * k) -- sq := sqrtP(dk)
  sep_step -- side
  rw [hsq, ← hside]
  sep_step -- numY
  rw [← hnumY]
  sep_step from (p, r0 + 3) -- mgn := maxP(p, r0 + 3)
  rw [hmgn_1.trans hmgn.symm]; clear hmgn_1 mgn_1
  sep_step -- spc
  rw [hspc_1.trans hspc.symm]; clear hspc_1 spc_1
  sep_step -- q
  rw [hq_1.trans hq.symm]; clear hq_1 q_1
  sep_step -- gm
  rw [hgm_1.trans hgm.symm]; clear hgm_1 gm_1
  sep_step -- c2
  sep_apply free_10_eq_list outParams
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step -- return 0
  unfold agIntSqrtCost; push_cast; wr_omega

theorem agComputeParams_meets {w : ℕ} {prog : Program} {f maxP sqrtP : ℕ}
    (hp : prog.procs[f]? = some (agComputeParams maxP sqrtP))
    (hmax : Meets w prog maxP ((agMaxSpec w).withCost fun _ _ => 10))
    (hsqrt : Meets w prog sqrtP ((agIntSqrtSpec w).withCost fun x _ => agIntSqrtCost x)) :
    Meets w prog f ((agComputeParamsSpec w).withCost fun x _ => agComputeParamsCost x.1 x.2) := by
  refine ⟨_, hp, fun ⟨h, p⟩ args => ?_⟩
  let h' := max 2 h
  let r0 := h' * (h' - 1) / 2
  let r := max 1 r0
  let nBot := 4 * r * r
  let nTop := 2 * nBot * nBot
  let k2 := 2 * nTop * nTop
  let k := 4 * r * k2
  let d := agDeg p
  let side := Nat.sqrt (d * k) + 1
  let numY := side * side
  let mgn := max p (r0 + 3)
  let spc := r0 + r0 + 9
  let q := mgn + mgn + side * spc + 1
  let gm := (q + q) * (q - 1)
  have hsideEq : agSide h p = side := rfl
  have hnumYEq : agNumY h p = numY := rfl
  have hmgnEq : agMargin h p = mgn := rfl
  have hspcEq : agSpacing h = spc := by unfold agSpacing ktw18Spacing; dsimp only [spc, r0, h']; wr_omega
  have hqEq : apexGridOrder h p = q := by
    rw [apexGridOrder_eq, hmgnEq, hsideEq, hspcEq]; dsimp only [q]; wr_omega
  have hgmEq : (grid q q).m = gm := by rw [grid_m_eq]; dsimp only [gm]; ring
  have hparamEq : agParamList h p = [q, mgn, side, spc, numY, gm, d, p ^ 4, p * p, q - 1 - mgn] := by
    unfold agParamList; dsimp only; rw [hqEq, hmgnEq, hsideEq, hspcEq, hnumYEq, hgmEq]
  obtain ⟨body, hbody, htri⟩ := agComputeParams_meets_vars (w := w) (h := h) (p := p)
    (h' := h') (r0 := r0) (r := r) (nBot := nBot) (nTop := nTop) (k2 := k2) (k := k)
    (d := d) (side := side) (numY := numY) (mgn := mgn) (spc := spc) (q := q) (gm := gm)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hparamEq hsideEq hnumYEq hqEq hp hmax hsqrt
  have hbeq : body = agComputeParams maxP sqrtP := Option.some.inj (hbody.symm.trans hp)
  subst hbeq
  simpa only [agComputeParamsSpec, agComputeParamsCost, Spec.withCost, hsideEq, hnumYEq, hqEq] using htri () args

/-- Runtime evaluator for `apexGridOrder h p`: writes `apexGridOrder h p` at `hp` and returns
`hp + 11 ≤ hp + apexGridOrderCost h p`. -/
wram_def agOrderEntry (compP : ℕ) (h, p, hp) {
  x := compP(h, p, hp + 1)
  q := mem[hp + 1]
  mem[hp] := q
  return hp + 11
}

private lemma free_split_order (hp bud r : ℕ) (h11 : 11 ≤ bud) :
    Assn.free hp (bud + r) =
      (hp ↦ 0) * Assn.free (hp + 1) 10 * Assn.free (hp + 11) r *
        Assn.free (hp + 11 + r) (bud - 11) := by
  have hsum : bud + r = 1 + (10 + (r + (bud - 11))) := by wr_omega
  have h1 : Assn.list hp (List.replicate 1 0) = (hp ↦ 0) := by simp [Assn.list]
  rw [hsum, Assn.free_add, Assn.free_add, Assn.free_add, h1]
  change (hp ↦ 0) * (Assn.free (hp + 1) 10 * (Assn.free (hp + 1 + 10) r * Assn.free (hp + 1 + 10 + r) (bud - 11))) = _
  rw [show hp + 1 + 10 = hp + 11 by wr_omega]
  ac_rfl

theorem agOrderEntry_meets {w : ℕ} {prog : Program} {f compP : ℕ}
    (hp : prog.procs[f]? = some (agOrderEntry compP))
    (hcomp : Meets w prog compP ((agComputeParamsSpec w).withCost fun x _ => agComputeParamsCost x.1 x.2)) :
    Meets w prog f (apexGridOrderSpec w fun x => apexGridOrderCost x.1 x.2) := by
  sep_enter ⟨h, p, r⟩ with hfit
  have h11 : 11 ≤ apexGridOrderCost h p := by unfold apexGridOrderCost; wr_omega
  have hfit_c : 4 * agNumY h p + 2 * apexGridOrder h p * apexGridOrder h p + 20 < 2 ^ w := by
    unfold apexGridOrderCost at hfit; wr_omega
  have hp11_w : hp_1 + 11 < 2 ^ w := by wr_omega
  have hlen10 : (agParamList h p).length = 10 := rfl
  sep_apply free_split_order hp_1 (apexGridOrderCost h p) r h11
  sep_step from (h, p) -- compP(h, p, hp + 1)
  sep_step -- q := mem[hp + 1]
  sep_step -- mem[hp] := q
  sep_apply (Assn.list_le_block (a := hp_1 + 1) (n := 10) hlen10)
  sep_step -- return hp + 11
  · have hq_eq : q = apexGridOrder h p := by rw [hq]; rfl
    have hgc1 : Assn.free (hp_1 + 11 + r) (apexGridOrderCost h p - 11) ≤ Assn.gc :=
      (Assn.noDebt_list (hp_1 + 11 + r) _).le_gc
    have hcost_nat : agComputeParamsCost h p + 21 ≤ apexGridOrderCost h p := by
      unfold apexGridOrderCost agComputeParamsCost; wr_omega
    have hgc2 : $ ((apexGridOrderCost h p : ℤ) - (agComputeParamsCost h p : ℤ) - 21) ≤ Assn.gc :=
      Assn.credits_le_gc (by wr_omega)
    rw [hq_eq]
    calc $ ((apexGridOrderCost h p : ℤ) - (agComputeParamsCost h p : ℤ) - 21) *
          ((hp_1 ↦ apexGridOrder h p) * Assn.free (hp_1 + 11 + r) (apexGridOrderCost h p - 11))
        ≤ Assn.gc * ((hp_1 ↦ apexGridOrder h p) * Assn.gc) := by gcongr
      _ = (hp_1 ↦ apexGridOrder h p) * Assn.gc := by
          rw [mul_comm Assn.gc _, mul_assoc, Assn.gc_mul_gc]

/-- Deterministic parameter-free module for computing `[KPS, Lemma 5.7]` constants at run time. -/
def agParamsMod : Module String :=
  ⟨[("agMax", fun _ => agMax),
    ("agIntSqrt", fun _ => agIntSqrt),
    ("agComputeParams", fun idx => agComputeParams (idx "agMax") (idx "agIntSqrt")),
    ("apexGridOrder", fun idx => agOrderEntry (idx "agComputeParams"))]⟩

theorem agParamsMod_noRand : agParamsMod.NoRand := by
  unfold agParamsMod; wram_no_rand

end

end MinorDecomp
