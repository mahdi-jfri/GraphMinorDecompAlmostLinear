module

public import MinorDecomp.Nest.Lemma102Contract
public import MinorDecomp.Surface.Lemma101Sizes
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The sizes of Lemma 10.1 on the machine

The proof of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), computes the sizes of the stages backwards: `s_h = max {M, 10}`, and for `j = h - 1, …, 0`,

  `n = s_{j+1}`, `r = D n`, `B = B_p(r)`, `T = T(p, B)`, `s_j = T + 4p² + (10D + 1) n + 20`.

Then `σ = s_0 + M + h (D + 3) + 10`, with `h = C(p, 2)`. These numbers are the sizes
`surfaceSizeFrom` and `surfaceSigma` of `Lemma101Sizes`. This file computes them on the machine,
for all `p`, `D` and `M` given at run time:

* `surfPow` computes `base ^ exp` by `exp` multiplications;
* `surfStep` computes one step back, `s_j` from `n = s_{j+1}`: `B_p(r) = 37 ^ (36 max(4r, 2p²))`
  (`crossingBudget`), then `m(p, B)` by the entry `mEntry` of the contract of Lemma 10.8
  (`mEntrySpec`), then `T = 2 m ^ (3B - 2)` (`fillOrderBound`);
* `surfSizeFrom` applies `surfStep` `k` times from `max {M, 10}`;
* `surfSigma` computes `σ`.

Each procedure is proved against its spec, with its time (`surfStepTime`, `surfSizeTime`,
`surfSigmaTime`) and its memory (`surfStepSpace`, `surfSizeSpace`, `surfSigmaSpace`). These are
functions of `p`, `D` and `M` alone, so for a fixed `H` the sizes cost a constant.
-/

open WordRAM WordRAM.Sep

namespace MinorDecomp

@[expose] public section

/-! ## The procedures -/

/-- `base ^ exp`, by `exp` multiplications. -/
wram_def surfPow (self : ℕ) (base, exp) {
  if exp == 0 {
    return 1
  } else {
    e1 := exp - 1
    sub := self(base, e1)
    res := sub * base
    return res
  }
}

/-- One step back (Lemma 10.1): from `n = s_{j+1}`, write `s_j` at `hp`. The value
`m(p, B)` of Lemma 10.8 goes to `hp + 1`, and `mEntry` uses the memory after it. -/
wram_def surfStep (powP mP : ℕ) (p, D, n, hp) {
  r := D * n
  a := 4 * r
  pp := p * p
  b := 2 * pp
  ba := b - a
  L := a + ba
  e := 36 * L
  B := powP(37, e)
  hpM := hp + 1
  vM := mP(p, B, hpM)
  mv := mem[hpM]
  b3 := 3 * B
  e2 := b3 - 2
  t := powP(mv, e2)
  T := 2 * t
  q := 4 * pp
  r10 := 10 * r
  dn := r10 + n
  s1 := T + q
  s2 := s1 + dn
  s := s2 + 20
  mem[hp] := s
  return vM
}

/-- The size `k` steps before the last stage (`surfaceSizeFrom`), written at `hp`. -/
wram_def surfSizeFrom (self stepP : ℕ) (p, D, M, k, hp) {
  if k == 0 {
    t := 10 - M
    s := M + t
    mem[hp] := s
    v := hp + 1
    return v
  } else {
    k1 := k - 1
    hp1 := hp + 1
    v1 := self(p, D, M, k1, hp1)
    n := mem[hp1]
    v2 := stepP(p, D, n, v1)
    s := mem[v1]
    mem[hp] := s
    return v2
  }
}

/-- `σ = s_0 + M + h (D + 3) + 10` with `h = C(p, 2)` (Lemma 10.1), written at `hp`. -/
wram_def surfSigma (sizeP : ℕ) (p, D, M, hp) {
  p1 := p - 1
  pq := p * p1
  h := pq / 2
  hp1 := hp + 1
  v := sizeP(p, D, M, h, hp1)
  s0 := mem[hp1]
  d3 := D + 3
  hd := h * d3
  x1 := s0 + M
  x2 := x1 + hd
  x := x2 + 10
  mem[hp] := x
  return v
}

/-! ## Time and memory -/

/-- The exponent `36 max(4r, 2p²)` of `B_p(r)` at `r = D n`. -/
def surfExp (p D n : ℕ) : ℕ :=
  36 * max (4 * (D * n)) (2 * p ^ 2)

/-- The time of `surfStep` at `n`, with `T_m` the time of `mEntry`. -/
def surfStepTime (T_m : ℕ × ℕ → ℕ) (p D n : ℕ) : ℕ :=
  T_m (p, crossingBudget p (D * n)) + 30 * surfExp p D n +
    30 * (3 * crossingBudget p (D * n) - 2) + 200

/-- The memory of `surfStep` at `n`: the cell of `s_j`, then the memory of `mEntry`. -/
def surfStepSpace (T_m : ℕ × ℕ → ℕ) (p D n : ℕ) : ℕ :=
  1 + T_m (p, crossingBudget p (D * n))

/-- The time of `surfSizeFrom` for `k` steps. -/
def surfSizeTime (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) (p D M : ℕ) : ℕ → ℕ
  | 0 => 50
  | k + 1 => surfSizeTime m T_m p D M k + surfStepTime T_m p D (surfaceSizeFrom m p D M k) + 50

/-- The memory of `surfSizeFrom` for `k` steps. -/
def surfSizeSpace (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) (p D M : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + surfSizeSpace m T_m p D M k + surfStepSpace T_m p D (surfaceSizeFrom m p D M k)

/-- The time of `surfSigma`. -/
def surfSigmaTime (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) (p D M : ℕ) : ℕ :=
  surfSizeTime m T_m p D M (p.choose 2) + 100

/-- The memory of `surfSigma`. -/
def surfSigmaSpace (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) (p D M : ℕ) : ℕ :=
  1 + surfSizeSpace m T_m p D M (p.choose 2)

/-! ## The specs -/

/-- Spec of `surfPow`: `base ^ exp` in time `30 exp + 30`, for `1 ≤ base` and
`base ^ exp < 2 ^ w`. -/
def surfPowSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (base, exp) args =>
    ⌜args = [base, exp] ∧ 1 ≤ base ∧ base ^ exp < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    $ ((30 * exp + 30 : ℕ) : ℤ)
  post := fun (base, exp) args v =>
    ⌜args = [base, exp] ∧ v = base ^ exp⌝

/-- Spec of `surfStep`: from `n`, write `surfaceStep m p D n` at `hp`. -/
def surfStepSpec (w : ℕ) (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (p, D, n, rem) args => ⨆ hp : ℕ,
    ⌜args = [p, D, n, hp] ∧ 5 ≤ p ∧ surfaceStep m p D n < 2 ^ w ∧
      hp + surfStepSpace T_m p D n + rem < 2 ^ w⌝ *
    Assn.free hp (surfStepSpace T_m p D n + rem) * $ (surfStepTime T_m p D n : ℤ)
  post := fun (p, D, n, rem) args v => ⨆ hp : ℕ,
    ⌜args = [p, D, n, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + surfStepSpace T_m p D n⌝ *
    (hp ↦ surfaceStep m p D n) * Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v rem

/-- Spec of `surfSizeFrom`: write `surfaceSizeFrom m p D M k` at `hp`. -/
def surfSizeSpec (w : ℕ) (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (p, D, M, k, rem) args => ⨆ hp : ℕ,
    ⌜args = [p, D, M, k, hp] ∧ 5 ≤ p ∧ surfaceSizeFrom m p D M k < 2 ^ w ∧
      hp + surfSizeSpace m T_m p D M k + rem < 2 ^ w⌝ *
    Assn.free hp (surfSizeSpace m T_m p D M k + rem) *
    $ (surfSizeTime m T_m p D M k : ℤ)
  post := fun (p, D, M, k, rem) args v => ⨆ hp : ℕ,
    ⌜args = [p, D, M, k, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + surfSizeSpace m T_m p D M k⌝ *
    (hp ↦ surfaceSizeFrom m p D M k) * Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v rem

/-- Spec of `surfSigma`: write `σ = surfaceSigma m p D M` at `hp`. -/
def surfSigmaSpec (w : ℕ) (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (p, D, M, rem) args => ⨆ hp : ℕ,
    ⌜args = [p, D, M, hp] ∧ 5 ≤ p ∧ surfaceSigma m p D M < 2 ^ w ∧
      hp + surfSigmaSpace m T_m p D M + rem < 2 ^ w⌝ *
    Assn.free hp (surfSigmaSpace m T_m p D M + rem) * $ (surfSigmaTime m T_m p D M : ℤ)
  post := fun (p, D, M, rem) args v => ⨆ hp : ℕ,
    ⌜args = [p, D, M, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + surfSigmaSpace m T_m p D M⌝ *
    (hp ↦ surfaceSigma m p D M) * Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v rem

end

/-! ## Facts about the sizes -/

public section

/-- `B_p(D n)` is `37` to the power `surfExp p D n`. -/
theorem crossingBudget_eq_surfExp (p D n : ℕ) :
    crossingBudget p (D * n) = 37 ^ surfExp p D n := rfl

/-- The exponent is below `B_p(D n)`. -/
theorem surfExp_lt (p D n : ℕ) : surfExp p D n < crossingBudget p (D * n) := by
  rw [crossingBudget_eq_surfExp]
  exact Nat.lt_pow_self (by norm_num)

/-- The values that `surfStep` computes are at most `s_j`. -/
theorem surfStep_bounds {m : ℕ → ℕ → ℕ}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ m p B)
    {p D n : ℕ} (hp : 5 ≤ p) :
    2 ≤ crossingBudget p (D * n) ∧
    3 * crossingBudget p (D * n) ≤ (m p (crossingBudget p (D * n))) ^
      (3 * crossingBudget p (D * n) - 2) ∧
    2 * (m p (crossingBudget p (D * n))) ^ (3 * crossingBudget p (D * n) - 2) ≤
      surfaceStep m p D n ∧
    m p (crossingBudget p (D * n)) ≤
      (m p (crossingBudget p (D * n))) ^ (3 * crossingBudget p (D * n) - 2) := by
  have hB2 : 2 ≤ crossingBudget p (D * n) := two_le_crossingBudget (by wr_omega) _
  wr_set B := crossingBudget p (D * n) with hBdef
  have hm := hm_ge p B hp hB2
  have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) hm
  have hmB : B ≤ m p B := by
    have h1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    wr_omega
  have hpow1 : m p B ≤ (m p B) ^ (3 * B - 2) := by
    calc m p B = (m p B) ^ 1 := (pow_one _).symm
      _ ≤ (m p B) ^ (3 * B - 2) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hpow2 : (m p B) ^ 2 ≤ (m p B) ^ (3 * B - 2) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have h3B : 3 * B ≤ (m p B) ^ 2 := by
    rw [sq]
    calc 3 * B ≤ m p B * B := Nat.mul_le_mul_right _ (by wr_omega)
      _ ≤ m p B * m p B := Nat.mul_le_mul_left _ hmB
  refine ⟨hB2, le_trans h3B hpow2, ?_, hpow1⟩
  show 2 * (m p B) ^ (3 * B - 2) ≤
    fillOrderBound m p (crossingBudget p (D * n)) + 4 * p ^ 2 + (10 * D + 1) * n + 20
  have : fillOrderBound m p (crossingBudget p (D * n)) = 2 * (m p B) ^ (3 * B - 2) := rfl
  wr_omega

end

/-! ## The time and the memory are computable -/

public section

private theorem surfSizeTime_eq_sum (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) (p D M k : ℕ) :
    surfSizeTime m T_m p D M k =
      50 + sumUpTo (fun i => surfStepTime T_m p D (surfaceSizeFrom m p D M i) + 50) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [surfSizeTime, ih, sumUpTo]; wr_omega

private theorem surfSizeSpace_eq_sum (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) (p D M k : ℕ) :
    surfSizeSpace m T_m p D M k =
      1 + sumUpTo (fun i => 1 + surfStepSpace T_m p D (surfaceSizeFrom m p D M i)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [surfSizeSpace, ih, sumUpTo]; wr_omega

private theorem primrec_choose_two : Primrec (fun p : ℕ => p.choose 2) := by
  have h : (fun p : ℕ => p.choose 2) = fun p => p * (p - 1) / 2 := by
    funext p; exact Nat.choose_two_right p
  rw [h]
  exact Primrec.nat_div.comp (Primrec.nat_mul.comp Primrec.id
    (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))) (Primrec.const 2)

/-- The time and the memory of one step are computable in `(p, D, n)`, when `T_m` is. -/
theorem computable_surfStep_cost {T_m : ℕ × ℕ → ℕ} (hT : Computable T_m) :
    Computable (fun x : ℕ × ℕ × ℕ => surfStepTime T_m x.1 x.2.1 x.2.2) ∧
    Computable (fun x : ℕ × ℕ × ℕ => surfStepSpace T_m x.1 x.2.1 x.2.2) := by
  have hDn : Computable (fun x : ℕ × ℕ × ℕ => x.2.1 * x.2.2) :=
    Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
  have hB : Computable (fun x : ℕ × ℕ × ℕ => crossingBudget x.1 (x.2.1 * x.2.2)) :=
    computable_crossingBudget.comp Computable.fst hDn
  have hTm : Computable (fun x : ℕ × ℕ × ℕ => T_m (x.1, crossingBudget x.1 (x.2.1 * x.2.2))) :=
    hT.comp (Computable.pair Computable.fst hB)
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hmax : Primrec₂ (fun a b : ℕ => max a b) := by
    have h : (fun a b : ℕ => max a b) = fun a b => a + (b - a) := by
      funext a b; wr_omega
    rw [h]
    exact Primrec.nat_add.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
  have hE : Computable (fun x : ℕ × ℕ × ℕ => surfExp x.1 x.2.1 x.2.2) := by
    unfold surfExp
    exact Primrec.nat_mul.to_comp.comp (Computable.const 36)
      (hmax.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 4) hDn)
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (hpow.to_comp.comp Computable.fst (Computable.const 2))))
  refine ⟨?_, ?_⟩
  · unfold surfStepTime
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp hTm
          (Primrec.nat_mul.to_comp.comp (Computable.const 30) hE))
        (Primrec.nat_mul.to_comp.comp (Computable.const 30)
          (Primrec.nat_sub.to_comp.comp
            (Primrec.nat_mul.to_comp.comp (Computable.const 3) hB) (Computable.const 2))))
      (Computable.const 200)
  · unfold surfStepSpace
    exact Primrec.nat_add.to_comp.comp (Computable.const 1) hTm

private theorem computable_stepTime_size {m : ℕ → ℕ → ℕ} {T_m : ℕ × ℕ → ℕ}
    (hm : Computable₂ m) (hT : Computable T_m) :
    Computable (fun q : (ℕ × ℕ × ℕ) × ℕ =>
      surfStepTime T_m q.1.1 q.1.2.1 (surfaceSizeFrom m q.1.1 q.1.2.1 q.1.2.2 q.2) + 50) := by
  have hsz : Computable (fun q : (ℕ × ℕ × ℕ) × ℕ =>
      surfaceSizeFrom m q.1.1 q.1.2.1 q.1.2.2 q.2) := computable_surfaceSizeFrom hm
  have hpair : Computable (fun q : (ℕ × ℕ × ℕ) × ℕ =>
      ((q.1.1, q.1.2.1, surfaceSizeFrom m q.1.1 q.1.2.1 q.1.2.2 q.2) : ℕ × ℕ × ℕ)) :=
    Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst)) hsz)
  have h1 := (computable_surfStep_cost hT).1.comp hpair
  have h2 := Primrec.nat_add.to_comp.comp h1 (Computable.const 50)
  exact h2

private theorem computable_stepSpace_size {m : ℕ → ℕ → ℕ} {T_m : ℕ × ℕ → ℕ}
    (hm : Computable₂ m) (hT : Computable T_m) :
    Computable (fun q : (ℕ × ℕ × ℕ) × ℕ =>
      1 + surfStepSpace T_m q.1.1 q.1.2.1 (surfaceSizeFrom m q.1.1 q.1.2.1 q.1.2.2 q.2)) := by
  have hsz : Computable (fun q : (ℕ × ℕ × ℕ) × ℕ =>
      surfaceSizeFrom m q.1.1 q.1.2.1 q.1.2.2 q.2) := computable_surfaceSizeFrom hm
  have hpair : Computable (fun q : (ℕ × ℕ × ℕ) × ℕ =>
      ((q.1.1, q.1.2.1, surfaceSizeFrom m q.1.1 q.1.2.1 q.1.2.2 q.2) : ℕ × ℕ × ℕ)) :=
    Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst)) hsz)
  have h1 := (computable_surfStep_cost hT).2.comp hpair
  have h2 := Primrec.nat_add.to_comp.comp (Computable.const 1) h1
  exact h2

/-- The time and the memory of `surfSigma` are computable in `(p, D, M)`, when `m` and `T_m`
are. -/
theorem computable_surfSigma_cost {m : ℕ → ℕ → ℕ} {T_m : ℕ × ℕ → ℕ} (hm : Computable₂ m)
    (hT : Computable T_m) :
    Computable (fun x : ℕ × ℕ × ℕ => surfSigmaTime m T_m x.1 x.2.1 x.2.2) ∧
    Computable (fun x : ℕ × ℕ × ℕ => surfSigmaSpace m T_m x.1 x.2.1 x.2.2) := by
  have hU : Computable (fun x : ℕ × ℕ × ℕ => x.1.choose 2) :=
    primrec_choose_two.to_comp.comp Computable.fst
  have h1 := computable_sumUpTo (g := fun (x : ℕ × ℕ × ℕ) (i : ℕ) =>
      surfStepTime T_m x.1 x.2.1 (surfaceSizeFrom m x.1 x.2.1 x.2.2 i) + 50)
    (computable_stepTime_size hm hT) hU
  have h2 := computable_sumUpTo (g := fun (x : ℕ × ℕ × ℕ) (i : ℕ) =>
      1 + surfStepSpace T_m x.1 x.2.1 (surfaceSizeFrom m x.1 x.2.1 x.2.2 i))
    (computable_stepSpace_size hm hT) hU
  refine ⟨?_, ?_⟩
  · refine (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const 50) h1) (Computable.const 100)).of_eq
      fun x => ?_
    show 50 + _ + 100 = surfSizeTime m T_m x.1 x.2.1 x.2.2 (x.1.choose 2) + 100
    rw [surfSizeTime_eq_sum]
  · refine (Primrec.nat_add.to_comp.comp (Computable.const 1)
      (Primrec.nat_add.to_comp.comp (Computable.const 1) h2)).of_eq fun x => ?_
    show 1 + (1 + _) = 1 + surfSizeSpace m T_m x.1 x.2.1 x.2.2 (x.1.choose 2)
    rw [surfSizeSpace_eq_sum]

end

/-! ## The proofs -/

public section

private theorem pt_block_le (a x k : ℕ) :
    (a ↦ x) * Assn.block (a + 1) k ≤ Assn.block a (k + 1) := by
  rw [Assn.block_succ]
  exact Assn.le_iSup_of x le_rfl

private theorem pt_block_le' (a x v : ℕ) (hav : a + 1 ≤ v) :
    (a ↦ x) * Assn.block (a + 1) (v - (a + 1)) ≤ Assn.block a (v - a) := by
  have h := pt_block_le a x (v - (a + 1))
  rwa [show v - (a + 1) + 1 = v - a by wr_omega] at h

private theorem block_join (a b v : ℕ) (hab : a ≤ b) (hbv : b ≤ v) :
    Assn.block a (b - a) * Assn.block b (v - b) = Assn.block a (v - a) := by
  have h := (Assn.block_add a (b - a) (v - b)).symm
  rwa [show a + (b - a) = b by wr_omega, show b - a + (v - b) = v - a by wr_omega] at h

/-- `surfPow` meets its spec. -/
theorem surfPow_meets {w : ℕ} {p : Program} {f : ℕ} (hproc : p.procs[f]? = some (surfPow f)) :
    Meets w p f (surfPowSpec w) := by
  refine meets_of_below (fun x _ => x.2) hproc fun N ih => ?_
  sep_enter ⟨base, exp⟩ with hlt hbase hpow hw
  sep_step -- if exp == 0
  · subst hcond
    sep_step -- return 1
  · have hsub_pow : base ^ (exp - 1) ≤ base ^ exp := Nat.pow_le_pow_right hbase (by wr_omega)
    have hsub_fit : base ^ (exp - 1) < 2 ^ w := by wr_omega
    sep_step -- e1 := exp - 1
    sep_step from (base, exp - 1) -- sub := self(base, e1)
    subst hsub
    have hmul_eq : base ^ (exp - 1) * base = base ^ exp := by
      have heq : exp = (exp - 1) + 1 := by wr_omega
      conv_rhs => rw [heq, pow_succ]
    have hmul_fit : base ^ (exp - 1) * base < 2 ^ w := by rw [hmul_eq]; exact hpow
    sep_step -- res := sub * base
    sep_step -- return res

/-- `surfStep` meets its spec. -/
theorem surfStep_meets {w : ℕ} {prog : Program} {f powP mP : ℕ} {m : ℕ → ℕ → ℕ}
    {T_m : ℕ × ℕ → ℕ}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ m p B)
    (hproc : prog.procs[f]? = some (surfStep powP mP))
    (hpow : Meets w prog powP (surfPowSpec w)) (hm : Meets w prog mP (mEntrySpec w m T_m)) :
    Meets w prog f (surfStepSpec w m T_m) := by
  sep_enter ⟨p, D, n, rem⟩ with hp5 hfit hhp
  obtain ⟨hB2, h3B, hT, hmpow⟩ := surfStep_bounds hm_ge (D := D) (n := n) hp5
  have hexp := surfExp_lt p D n
  obtain ⟨Bv, hBv⟩ : ∃ Bv, crossingBudget p (D * n) = Bv := ⟨_, rfl⟩
  obtain ⟨mvv, hmv⟩ : ∃ x, m p Bv = x := ⟨_, rfl⟩
  have hBe : 37 ^ surfExp p D n = Bv := by rw [← hBv]; rfl
  rw [hBv] at hB2 h3B hT hmpow
  rw [hmv] at h3B hT hmpow
  rw [hBv] at hexp
  have hm128 : 128 ≤ mvv := by
    rw [← hmv, ← hBv]; exact le_trans (le_max_left _ _) (hm_ge p _ hp5 (by rw [hBv]; exact hB2))
  have h37 : 37 ≤ Bv := by
    have h1 : 1 ≤ surfExp p D n := by
      unfold surfExp; have := le_max_right (4 * (D * n)) (2 * p ^ 2)
      have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by wr_omega)
      wr_omega
    rw [← hBe]
    calc 37 = 37 ^ 1 := rfl
      _ ≤ 37 ^ surfExp p D n := Nat.pow_le_pow_right (by norm_num) h1
  have hstep : surfaceStep m p D n =
      2 * mvv ^ (3 * Bv - 2) + 4 * p ^ 2 + (10 * D + 1) * n + 20 := by
    show fillOrderBound m p (crossingBudget p (D * n)) + 4 * p ^ 2 + (10 * D + 1) * n + 20 = _
    rw [hBv, ← hmv]; rfl
  have hdn : (10 * D + 1) * n = 10 * (D * n) + n := by ring
  have hpp : p ^ 2 = p * p := sq p
  have hL : 4 * (D * n) + (2 * (p * p) - 4 * (D * n)) = max (4 * (D * n)) (2 * p ^ 2) := by
    rw [hpp]; wr_omega
  have hexp_eq : 36 * (4 * (D * n) + (2 * (p * p) - 4 * (D * n))) = surfExp p D n := by
    rw [hL]; rfl
  have hspace : surfStepSpace T_m p D n = 1 + T_m (p, Bv) := by
    unfold surfStepSpace; rw [hBv]
  have htime : surfStepTime T_m p D n =
      T_m (p, Bv) + 30 * surfExp p D n + 30 * (3 * Bv - 2) + 200 := by
    unfold surfStepTime; rw [hBv]
  rw [hspace] at hhp
  have hfree : Assn.free hp (1 + T_m (p, Bv) + rem) =
      (hp ↦ 0) * Assn.free (hp + 1) (T_m (p, Bv) + rem) := by
    rw [show 1 + T_m (p, Bv) + rem = (T_m (p, Bv) + rem) + 1 by wr_omega]; rfl
  rw [hspace, htime]
  sep_apply hfree
  sep_step -- r := D * n
  sep_step -- a := 4 * r
  sep_step -- pp := p * p
  sep_step -- b := 2 * pp
  sep_step -- ba := b - a
  sep_step -- L := a + ba
  sep_step -- e := 36 * L
  subst hL_1 ha hb
  rw [hexp_eq]
  sep_step from (37, surfExp p D n) -- B := powP(37, e)
  have hBB : B = Bv := by rw [‹B = 37 ^ surfExp p D n›, hBe]
  rw [hBB]
  sep_step -- hpM := hp + 1
  sep_step from (p, Bv, rem) -- vM := mP(p, B, hpM)
  have hvM1 : hp + 1 + 1 ≤ vM := by assumption
  have hvM2 : vM ≤ hp + 1 + T_m (p, Bv) := by assumption
  rw [hmv]
  sep_step -- mv := mem[hpM]
  sep_step -- b3 := 3 * B
  sep_step -- e2 := b3 - 2
  sep_step from (mvv, 3 * Bv - 2) -- t := powP(mv, e2)
  sep_step -- T := 2 * t
  sep_step -- q := 4 * pp
  sep_step -- r10 := 10 * r
  sep_step -- dn := r10 + n
  sep_step -- s1 := T + q
  sep_step -- s2 := s1 + dn
  sep_step -- s := s2 + 20
  sep_step -- mem[hp] := s
  sep_apply (pt_block_le' (hp + 1) mvv vM (by wr_omega))
  sep_step -- return vM

private theorem pt_block_pt_block_le (a x b y v : ℕ) (hab : a + 1 ≤ b) (hbv : b + 1 ≤ v) :
    (a ↦ x) * Assn.block (a + 1) (b - (a + 1)) * ((b ↦ y) * Assn.block (b + 1) (v - (b + 1))) ≤
      Assn.block a (v - a) := by
  calc _ ≤ Assn.block a (b - a) * Assn.block b (v - b) :=
        Assn.mul_le_mul_of_le (pt_block_le' a x b hab) (pt_block_le' b y v hbv)
    _ = Assn.block a (v - a) := block_join a b v (by wr_omega) (by wr_omega)

/-- `surfSizeFrom` meets its spec. -/
theorem surfSizeFrom_meets {w : ℕ} {prog : Program} {f stepP : ℕ} {m : ℕ → ℕ → ℕ}
    {T_m : ℕ × ℕ → ℕ} (hproc : prog.procs[f]? = some (surfSizeFrom f stepP))
    (hstep : Meets w prog stepP (surfStepSpec w m T_m)) :
    Meets w prog f (surfSizeSpec w m T_m) := by
  refine meets_of_below (fun x _ => x.2.2.2.1) hproc fun N ih => ?_
  sep_enter ⟨p, D, M, k, rem⟩ with hlt hp5 hfit hhp
  sep_step -- if k == 0
  · subst hcond
    have hs0 : surfaceSizeFrom m p D M 0 = M + (10 - M) := by
      rw [surfaceSizeFrom_zero]; wr_omega
    have hsp : surfSizeSpace m T_m p D M 0 = 1 := rfl
    have htm : surfSizeTime m T_m p D M 0 = 50 := rfl
    rw [hsp] at hhp
    rw [hsp, htm]
    rw [hs0] at hfit
    have hfree : Assn.free hp (1 + rem) = (hp ↦ 0) * Assn.free (hp + 1) rem := by
      rw [show 1 + rem = rem + 1 by wr_omega]; rfl
    sep_apply hfree
    sep_step -- t := 10 - M
    sep_step -- s := M + t
    sep_step -- mem[hp] := s
    sep_step -- v := hp + 1
    sep_step -- return v
    rw [Nat.sub_self, Assn.block_zero, one_mul]
    exact Assn.credits_le_gc (by norm_num)
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by wr_omega⟩
    obtain ⟨n, hn⟩ : ∃ n, surfaceSizeFrom m p D M k' = n := ⟨_, rfl⟩
    have hsucc : surfaceSizeFrom m p D M (k' + 1) = surfaceStep m p D n := by
      rw [surfaceSizeFrom_succ, hn]
    have hnle : n ≤ surfaceSizeFrom m p D M (k' + 1) := by
      rw [← hn]; exact surfaceSizeFrom_mono m p D M (Nat.le_succ k')
    have hsp : surfSizeSpace m T_m p D M (k' + 1) =
        1 + surfSizeSpace m T_m p D M k' + surfStepSpace T_m p D n := by
      show 1 + _ + surfStepSpace T_m p D (surfaceSizeFrom m p D M k') = _; rw [hn]
    have htm : surfSizeTime m T_m p D M (k' + 1) =
        surfSizeTime m T_m p D M k' + surfStepTime T_m p D n + 50 := by
      show _ + surfStepTime T_m p D (surfaceSizeFrom m p D M k') + 50 = _; rw [hn]
    obtain ⟨S1, hS1⟩ : ∃ x, surfSizeSpace m T_m p D M k' = x := ⟨_, rfl⟩
    obtain ⟨S2, hS2⟩ : ∃ x, surfStepSpace T_m p D n = x := ⟨_, rfl⟩
    rw [hsp, hS1, hS2] at hhp
    rw [hsp, htm, hS1, hS2]
    rw [hsucc] at hfit
    have hfree : Assn.free hp (1 + S1 + S2 + rem) =
        (hp ↦ 0) * Assn.free (hp + 1) (S1 + (S2 + rem)) := by
      rw [show 1 + S1 + S2 + rem = (S1 + (S2 + rem)) + 1 by wr_omega]; rfl
    sep_apply hfree
    sep_step -- k1 := k - 1
    sep_step -- hp1 := hp + 1
    sep_step from (p, D, M, k', S2 + rem) -- v1 := self(...)
    have hv1a : hp + 1 + 1 ≤ v1 := by assumption
    have hv1b : v1 ≤ hp + 1 + S1 := by rwa [← hS1]
    rw [hn]
    sep_step -- n := mem[hp1]
    rw [← hS2]
    sep_step from (p, D, n, rem) -- v2 := stepP(p, D, n, v1)
    have hv2a : v1 + 1 ≤ v2 := by assumption
    have hv2b : v2 ≤ v1 + surfStepSpace T_m p D n := by assumption
    rw [hS2] at hv2b
    sep_step -- s := mem[v1]
    sep_step -- mem[hp] := s
    sep_apply (pt_block_pt_block_le (hp + 1) n v1 (surfaceStep m p D n) v2 (by wr_omega) (by wr_omega))
    sep_step -- return v2

/-- `surfSigma` meets its spec. -/
theorem surfSigma_meets {w : ℕ} {prog : Program} {f sizeP : ℕ} {m : ℕ → ℕ → ℕ}
    {T_m : ℕ × ℕ → ℕ} (hproc : prog.procs[f]? = some (surfSigma sizeP))
    (hsize : Meets w prog sizeP (surfSizeSpec w m T_m)) :
    Meets w prog f (surfSigmaSpec w m T_m) := by
  sep_enter ⟨p, D, M, rem⟩ with hp5 hfit hhp
  obtain ⟨h, hh⟩ : ∃ h, p.choose 2 = h := ⟨_, rfl⟩
  have hh' : p * (p - 1) / 2 = h := by rw [← hh, Nat.choose_two_right]
  have hh2 : 2 * h ≤ p * (p - 1) := by rw [← hh']; exact Nat.mul_div_le _ _
  have hh10 : 10 ≤ h := by
    rw [← hh]
    calc 10 = (5 : ℕ).choose 2 := rfl
      _ ≤ p.choose 2 := Nat.choose_le_choose 2 hp5
  have hpqlt : p * (p - 1) < 2 * h + 2 := by
    rw [← hh']; have := Nat.div_add_mod (p * (p - 1)) 2; have := Nat.mod_lt (p * (p - 1)) two_pos
    wr_omega
  obtain ⟨s0, hs0⟩ : ∃ s0, surfaceSizeFrom m p D M h = s0 := ⟨_, rfl⟩
  have hsig : surfaceSigma m p D M = s0 + M + h * (D + 3) + 10 := by
    show surfaceSize m p (p.choose 2) D M 0 + M + p.choose 2 * (D + 3) + 10 = _
    rw [hh, show surfaceSize m p h D M 0 = s0 by rw [← hs0]; rfl]
  have hD3 : D + 3 ≤ h * (D + 3) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have h3h : h * 3 ≤ h * (D + 3) := Nat.mul_le_mul_left h (by wr_omega)
  have hpqw : p * (p - 1) < 2 ^ w := by rw [hsig] at hfit; wr_omega
  have hsp : surfSigmaSpace m T_m p D M = 1 + surfSizeSpace m T_m p D M h := by
    unfold surfSigmaSpace; rw [hh]
  have htm : surfSigmaTime m T_m p D M = surfSizeTime m T_m p D M h + 100 := by
    unfold surfSigmaTime; rw [hh]
  obtain ⟨S1, hS1⟩ : ∃ x, surfSizeSpace m T_m p D M h = x := ⟨_, rfl⟩
  rw [hsp, hS1] at hhp
  rw [hsig] at hfit
  rw [hsp, htm, hS1]
  have hfree : Assn.free hp (1 + S1 + rem) = (hp ↦ 0) * Assn.free (hp + 1) (S1 + rem) := by
    rw [show 1 + S1 + rem = (S1 + rem) + 1 by wr_omega]; rfl
  sep_apply hfree
  sep_step -- p1 := p - 1
  sep_step -- pq := p * p1
  sep_step -- h := pq / 2
  rw [show pq / 2 = h by rw [‹pq = p * (p - 1)›, hh']]
  sep_step -- hp1 := hp + 1
  rw [← hS1]
  sep_step from (p, D, M, h, rem) -- v := sizeP(p, D, M, h, hp1)
  have hva : hp + 1 + 1 ≤ v := by assumption
  have hvb : v ≤ hp + 1 + S1 := by rwa [← hS1]
  rw [hs0]
  sep_step -- s0 := mem[hp1]
  sep_step -- d3 := D + 3
  sep_step -- hd := h * d3
  sep_step -- x1 := s0 + M
  sep_step -- x2 := x1 + hd
  sep_step -- x := x2 + 10
  sep_step -- mem[hp] := x
  sep_apply (pt_block_le' (hp + 1) s0 v (by wr_omega))
  sep_step -- return v

end

/-! ## The module -/

@[expose] public section

/-- The module of the sizes of Lemma 10.1 (`surf.pow`, `surf.step`, `surf.sizeFrom`,
`surf.sigma`). It calls `mEntry` of the contract of Lemma 10.8 under the name `mName`. -/
def surfSizesMod (mName : String) : Module String :=
  ⟨[("surf.pow", fun idx => surfPow (idx "surf.pow")),
    ("surf.step", fun idx => surfStep (idx "surf.pow") (idx mName)),
    ("surf.sizeFrom", fun idx => surfSizeFrom (idx "surf.sizeFrom") (idx "surf.step")),
    ("surf.sigma", fun idx => surfSigma (idx "surf.sizeFrom"))]⟩

end

public section

/-- The module of the sizes has no random step. -/
theorem surfSizesMod_noRand (mName : String) : (surfSizesMod mName).NoRand := by
  unfold surfSizesMod; wram_no_rand

/-- **The sizes of Lemma 10.1 on the machine.** In a program that places the module of the sizes,
where `mName` meets the spec of `mEntry` (Lemma 10.8), the entry `surf.sigma` computes
`σ = surfaceSigma m p D M` for every `p ≥ 5`, `D` and `M`, in time `surfSigmaTime m T_m p D M` and
memory `surfSigmaSpace m T_m p D M`, and `surf.sizeFrom` computes each size `s_{h-k}`. -/
theorem surfSizesMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ} {mName : String}
    {m : ℕ → ℕ → ℕ} {T_m : ℕ × ℕ → ℕ}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ m p B)
    (hpl : (surfSizesMod mName).Placed prog idx)
    (hm : Meets w prog (idx mName) (mEntrySpec w m T_m)) :
    Meets w prog (idx "surf.step") (surfStepSpec w m T_m) ∧
    Meets w prog (idx "surf.sizeFrom") (surfSizeSpec w m T_m) ∧
    Meets w prog (idx "surf.sigma") (surfSigmaSpec w m T_m) := by
  have hpow := surfPow_meets (w := w)
    (hpl "surf.pow" (fun idx => surfPow (idx "surf.pow")) (by first | mem_step | simp [surfSizesMod]))
  have hstep := surfStep_meets hm_ge
    (hpl "surf.step" (fun idx => surfStep (idx "surf.pow") (idx mName))
      (by first | mem_step | simp [surfSizesMod])) hpow hm
  have hsize := surfSizeFrom_meets
    (hpl "surf.sizeFrom" (fun idx => surfSizeFrom (idx "surf.sizeFrom") (idx "surf.step"))
      (by first | mem_step | simp [surfSizesMod])) hstep
  exact ⟨hstep, hsize, surfSigma_meets
    (hpl "surf.sigma" (fun idx => surfSigma (idx "surf.sizeFrom")) (by first | mem_step | simp [surfSizesMod]))
    hsize⟩

end

end MinorDecomp
