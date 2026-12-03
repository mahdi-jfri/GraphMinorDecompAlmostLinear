module

public import MinorDecomp.Folio.CodeEvalMath
public import MinorDecomp.Folio.Contract
public import MinorDecomp.Drivers.Contracts
public import WordRAM.Sep.CostSpec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fuel-and-value-bounded Word-RAM compiler for `Nat.Partrec.Code`

Compiles any fixed `c : Nat.Partrec.Code` structurally into a deterministic `Module String`
evaluating `beval fuel cap c n` in `O_c(fuel - fuel')` steps and 5 heap cells, and derives:
- `codeEval_boundEntry`: `rootedBoundSpec w m T_m` for any `Computable m : ℕ → ℕ`,
- `codeEval_fitsEntry2`: `thresholdFitsSpec2 w θ 5 T_f` for any `Computable θ_raw : ℕ × ℕ → ℕ`
  with `θ ≥ θ_raw` (`Computable θ`) and linear (hence `AlmostLinear`) `T_f`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep
open Nat.Partrec (Code)

/-! ## Section 1: Pairing and fuel-bounded unpairing procedures -/

/-- Computes `Nat.pair x y = if x < y then y * y + x else x * x + x + y`. -/
wram_def cePairNumProg (x, y) {
  if x < y {
    return y * y + x
  } else {
    return x * x + x + y
  }
}

def cePairNumSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (x, y) args =>
    ⌜args = [x, y] ∧ (max x y + 1) * (max x y + 1) + 4 < 2 ^ w⌝
  post := fun (x, y) args r =>
    ⌜args = [x, y] ∧ r = Nat.pair x y⌝

theorem cePairNum_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some cePairNumProg) :
    Meets w prog f ((cePairNumSpec w).withCost fun _ _ => 30) := by
  sep_enter ⟨x, y⟩ with hW
  have hxy : Nat.pair x y < 2 ^ w := by
    unfold Nat.pair; split_ifs <;> wr_nlinarith [le_max_left x y, le_max_right x y]
  sep_step -- if x < y
  · have : y * y + x = Nat.pair x y := by unfold Nat.pair; simp [show x < y by wr_omega]
    sep_step
  · have : x * x + x + y = Nat.pair x y := by unfold Nat.pair; simp [show ¬ x < y by wr_omega]
    sep_step

/-- Computes `bsqrt fuel n` and `n.unpair` using the 5-cell state `[ok, val, fuel, a, b]` at `st`. -/
wram_def ceUnpairProg (n, st) {
  fuel := mem[st + 2]
  s := 0
  s1 := 1
  sq := 1
  while sq < n + 1 {
    if fuel == 0 {
      mem[st] := 0
      mem[st + 2] := 0
      return 0
    } else {
      fuel := fuel - 1
      s := s + 1
      s1 := s + 1
      sq := s1 * s1
    }
  }
  if fuel == 0 {
    mem[st] := 0
    mem[st + 2] := 0
    return 0
  } else {
    fuel := fuel - 1
    rem := n - s * s
    if rem < s {
      mem[st + 3] := rem
      mem[st + 4] := s
    } else {
      mem[st + 3] := s
      mem[st + 4] := rem - s
    }
    mem[st] := 1
    mem[st + 2] := fuel
    return 1
  }
}

def ceUnpairSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n, ok0, val0, fuel, a0, b0) args => ⨆ st : ℕ,
    ⌜args = [n, st] ∧
      st + 5 < 2 ^ w ∧
      (n + 2) * (n + 2) + 8 < 2 ^ w ∧
      fuel + 8 < 2 ^ w ∧ ok0 < 2 ^ w ∧ val0 < 2 ^ w ∧ a0 < 2 ^ w ∧ b0 < 2 ^ w⌝ *
    Assn.list st [ok0, val0, fuel, a0, b0]
  post := fun (n, _ok0, val0, fuel, _a0, _b0) args r => ⨆ (st : ℕ) (a' : ℕ) (b' : ℕ),
    let res := bsqrt fuel n
    ⌜args = [n, st] ∧ a' < 2 ^ w ∧ b' < 2 ^ w ∧
      ((res.1 = none ∧ r = 0) ∨
       (res.1 = some (Nat.sqrt n) ∧ r = 1 ∧ a' = n.unpair.1 ∧ b' = n.unpair.2))⌝ *
    Assn.list st [r, val0, res.2, a', b']

theorem ceUnpair_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some ceUnpairProg) :
    Meets w prog f ((ceUnpairSpec w).withCost fun x _ =>
      55 * (x.2.2.2.1 - (bsqrt x.2.2.2.1 x.1).2) + 80) := by
  sep_enter ⟨n, ok0, val0, fuel, a0, b0⟩ with hstW hnW hfuelW hokW hvalW haW hbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hn_lt : n + 2 < 2 ^ w := by
    have : n + 2 ≤ (n + 2) * (n + 2) := Nat.le_mul_self (n + 2)
    wr_omega
  have hsq_le : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  sep_step -- fuel
  have hfe : fuel_1 = fuel := by rw [hfuel_1]; rfl
  subst fuel_1
  sep_step -- s := 0
  sep_step -- s1 := 1
  sep_step -- sq := 1
  sep_while
    (fun (s : ℕ) =>
      ⟨[n, st, fuel - s, s, s + 1, (s + 1) * (s + 1), 0],
       s ≤ Nat.sqrt n ∧ s ≤ fuel,
       50 * (min (Nat.sqrt n) fuel - s) + 55,
       [Assn.list st [ok0, val0, fuel, a0, b0]]⟩)
    (fun s => min (Nat.sqrt n) fuel - s)
    from 0
    with s
  · have hs_lt : s < Nat.sqrt n := by
      have h1 : (s + 1) * (s + 1) ≤ n := by wr_omega
      have h2 : s + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr h1
      wr_omega
    sep_step -- if fuel == 0
    · have hfeq : fuel = s := by wr_omega
      have hnone : bsqrt fuel n = (none, 0) := by unfold bsqrt; simp [show ¬ Nat.sqrt n < fuel by wr_omega]
      sep_step -- mem[st] := 0
      sep_step -- mem[st + 2] := 0
      sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (bsqrt fuel n).2, a0, b0] by rw [hnone])
      sep_step -- return 0
      · exact Or.inl ⟨by rw [hnone], rfl⟩
    · have hflt : s < fuel := by wr_omega
      have hs_le_n : s ≤ n := by wr_omega
      have hs1_sq : (s + 1 + 1) * (s + 1 + 1) < 2 ^ w := by
        have : (s + 1 + 1) * (s + 1 + 1) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
        wr_omega
      sep_step -- fuel := fuel - 1
      sep_step -- s := s + 1
      sep_step -- s1 := s + 1
      sep_step -- sq := s1 * s1
  · have hs_eq : s = Nat.sqrt n := by
      have h1 : n < (s + 1) * (s + 1) := by wr_omega
      have h2 : Nat.sqrt n < s + 1 := Nat.sqrt_lt.mpr h1
      wr_omega
    subst hs_eq
    sep_step -- if fuel == 0
    · have hfeq : fuel = Nat.sqrt n := by wr_omega
      have hnone : bsqrt fuel n = (none, 0) := by unfold bsqrt; simp [show ¬ Nat.sqrt n < fuel by wr_omega]
      sep_step -- mem[st] := 0
      sep_step -- mem[st + 2] := 0
      sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (bsqrt fuel n).2, a0, b0] by rw [hnone])
      sep_step -- return 0
      · exact Or.inl ⟨by rw [hnone], rfl⟩
    · have hflt : Nat.sqrt n < fuel := by wr_omega
      have hsome : bsqrt fuel n = (some (Nat.sqrt n), fuel - (Nat.sqrt n + 1)) := by
        unfold bsqrt; simp [hflt]
      have hsq_le_n : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      sep_step -- fuel := fuel - 1
      sep_step -- rem := n - s * s
      sep_step -- if rem < s
      · have hunp : n.unpair = (n - Nat.sqrt n * Nat.sqrt n, Nat.sqrt n) := by
          unfold Nat.unpair; simp [show n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n by wr_omega]
        sep_step -- reassociate seq
        sep_step -- mem[st + 3]
        sep_step -- mem[st + 4]
        sep_step -- mem[st] := 1
        sep_step -- mem[st + 2] := fuel
        sep_apply (show Assn.list st [1, val0, fuel - Nat.sqrt n - 1, n - Nat.sqrt n * Nat.sqrt n, Nat.sqrt n] =
            Assn.list st [1, val0, (bsqrt fuel n).2, n - Nat.sqrt n * Nat.sqrt n, Nat.sqrt n] by
          rw [hsome]; congr 3)
        sep_step -- return 1
        · exact Or.inr ⟨by rw [hsome], rfl, (congrArg Prod.fst hunp).symm, (congrArg Prod.snd hunp).symm⟩
      · have hunp : n.unpair = (Nat.sqrt n, n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n) := by
          unfold Nat.unpair; simp [show ¬ n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n by wr_omega]
        sep_step -- reassociate seq
        sep_step -- mem[st + 3]
        sep_step -- mem[st + 4]
        sep_step -- mem[st] := 1
        sep_step -- mem[st + 2] := fuel
        sep_apply (show Assn.list st [1, val0, fuel - Nat.sqrt n - 1, Nat.sqrt n, n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n] =
            Assn.list st [1, val0, (bsqrt fuel n).2, Nat.sqrt n, n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n] by
          rw [hsome]; congr 3)
        sep_step -- return 1
        · exact Or.inr ⟨by rw [hsome], rfl, (congrArg Prod.fst hunp).symm, (congrArg Prod.snd hunp).symm⟩
  · unfold bsqrt; split_ifs <;> push_cast <;> wr_omega

/-! ## Section 2: Uniform Word-RAM spec and the 8 compiled `Code` constructors -/

private lemma fuel_cost_add_le {c1 c2 f0 f1 f2 : ℕ} (h1 : f1 ≤ f0) (h2 : f2 ≤ f1) :
    c1 * (f0 - f1) + c2 * (f1 - f2) ≤ (c1 + c2) * (f0 - f2) := by
  have h1' : c1 * (f0 - f1) ≤ c1 * (f0 - f2) := Nat.mul_le_mul_left c1 (by wr_omega)
  have h2' : c2 * (f1 - f2) ≤ c2 * (f0 - f2) := Nat.mul_le_mul_left c2 (by wr_omega)
  rw [Nat.add_mul]; wr_omega

private lemma sq_lt_of_lt {x cap w : ℕ} (hx : x < cap)
    (hcap : (cap + 2) * (cap + 2) + 16 < 2 ^ w) :
    (x + 2) * (x + 2) + 8 < 2 ^ w := by
  have : (x + 2) * (x + 2) ≤ (cap + 2) * (cap + 2) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  wr_omega

private lemma max_sq_lt_of_lt {x y cap w : ℕ} (hx : x < cap) (hy : y < cap)
    (hcap : (cap + 2) * (cap + 2) + 16 < 2 ^ w) :
    (max x y + 1) * (max x y + 1) + 4 < 2 ^ w := by
  have hm : max x y < cap := max_lt hx hy
  have : (max x y + 1) * (max x y + 1) ≤ (cap + 2) * (cap + 2) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  wr_omega

private lemma bsqrt_none_fuel_zero {fuel n : ℕ} (h : (bsqrt fuel n).1 = none) :
    (bsqrt fuel n).2 = 0 := by
  unfold bsqrt at h ⊢; split_ifs at h ⊢; all_goals simp_all

private lemma bsqrt_eq_of_fst_some {fuel n s : ℕ} (h : (bsqrt fuel n).1 = some s) :
    bsqrt fuel n = (some s, (bsqrt fuel n).2) := Prod.ext h rfl

private lemma bsqrt_eq_of_fst_none {fuel n : ℕ} (h : (bsqrt fuel n).1 = none) :
    bsqrt fuel n = (none, 0) := Prod.ext h (bsqrt_none_fuel_zero h)

private lemma beval_eq_of_fst_some {fuel cap : ℕ} {c : Code} {n v : ℕ}
    (h : (beval fuel cap c n).1 = some v) :
    beval fuel cap c n = (some v, (beval fuel cap c n).2) := Prod.ext h rfl

private lemma beval_eq_of_fst_none {fuel cap : ℕ} {c : Code} {n : ℕ}
    (h : (beval fuel cap c n).1 = none) :
    beval fuel cap c n = (none, 0) := Prod.ext h (beval_none_fuel_zero c fuel cap n h)

/-- Step-cost multiplier per unit of consumed fuel for a compiled `Code`. -/
def codeCost : Code → ℕ
  | .zero => 120
  | .succ => 120
  | .left => 180
  | .right => 180
  | .pair cf cg => codeCost cf + codeCost cg + 380
  | .comp cf cg => codeCost cf + codeCost cg + 380
  | .prec cf cg => codeCost cf + codeCost cg + 480
  | .rfind' cf => codeCost cf + 420

/-- Uniform Word-RAM specification for a compiled `c : Code` executing `beval fuel cap c n`. -/
def codeEvalSpec (w : ℕ) (c : Code) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cap, n, ok0, val0, fuel, a0, b0) args => ⨆ st : ℕ,
    ⌜args = [cap, n, st] ∧
      st + 5 < 2 ^ w ∧
      (cap + 2) * (cap + 2) + 16 < 2 ^ w ∧
      fuel + 16 < 2 ^ w ∧ n < 2 ^ w ∧
      ok0 < 2 ^ w ∧ val0 < 2 ^ w ∧ a0 < 2 ^ w ∧ b0 < 2 ^ w⌝ *
    Assn.list st [ok0, val0, fuel, a0, b0]
  post := fun (cap, n, _ok0, _val0, fuel, _a0, _b0) args r => ⨆ (st : ℕ) (val' : ℕ) (a' : ℕ) (b' : ℕ),
    let res := beval fuel cap c n
    ⌜args = [cap, n, st] ∧ a' < 2 ^ w ∧ b' < 2 ^ w ∧
      ((res.1 = none ∧ r = 0) ∨ (res.1 = some val' ∧ r = 1))⌝ *
    Assn.list st [r, val', res.2, a', b']

/-- Cost bound for `codeEvalSpec w c`: `codeCost c * (fuel - fuel') + 90`. -/
def codeEvalCost (c : Code) (cap n fuel : ℕ) : ℕ :=
  codeCost c * (fuel - (beval fuel cap c n).2) + 90

wram_def ceZeroProg (cap, n, st) {
  fuel := mem[st + 2]
  if fuel == 0 {
    mem[st] := 0
    mem[st + 2] := 0
    return 0
  } else {
    if n < cap {
      mem[st] := 1
      mem[st + 1] := 0
      mem[st + 2] := fuel - 1
      return 1
    } else {
      mem[st] := 0
      mem[st + 2] := 0
      return 0
    }
  }
}

theorem ceZero_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some ceZeroProg) :
    Meets w prog f ((codeEvalSpec w .zero).withCost fun x _ => codeEvalCost .zero x.1 x.2.1 x.2.2.2.2.1) := by
  sep_enter ⟨cap, n, ok0, val0, fuel, a0, b0⟩ with hstW hcapW hfuelW hnW hokW hvalW haW hbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- fuel
  have hfe : fuel_1 = fuel := by rw [hfuel_1]; rfl
  subst fuel_1
  sep_step -- if fuel == 0
  · have hfz : fuel = 0 := by wr_omega
    subst hfz
    have hbe : beval 0 cap .zero n = (none, 0) := rfl
    sep_step; sep_step
    sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval 0 cap .zero n).2, a0, b0] by rw [hbe])
    sep_step
    all_goals first
      | exact Or.inl ⟨by rw [hbe], rfl⟩
      | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
  · cases fuel with
    | zero => wr_omega
    | succ fk =>
      sep_step -- if n < cap
      · have hbe : beval (fk + 1) cap .zero n = (some 0, fk) := by unfold beval; simp [show n < cap by wr_omega]
        sep_step; sep_step; sep_step
        sep_apply (show Assn.list st [1, 0, fk, a0, b0] = Assn.list st [1, 0, (beval (fk + 1) cap .zero n).2, a0, b0] by rw [hbe])
        sep_step
        all_goals first
          | exact Or.inr ⟨by rw [hbe], rfl⟩
          | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
      · have hbe : beval (fk + 1) cap .zero n = (none, 0) := by unfold beval; simp [show ¬ n < cap by wr_omega]
        sep_step; sep_step
        sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval (fk + 1) cap .zero n).2, a0, b0] by rw [hbe])
        sep_step
        all_goals first
          | exact Or.inl ⟨by rw [hbe], rfl⟩
          | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)

wram_def ceSuccProg (cap, n, st) {
  fuel := mem[st + 2]
  if fuel == 0 {
    mem[st] := 0
    mem[st + 2] := 0
    return 0
  } else {
    if n < cap {
      n1 := n + 1
      if n1 < cap {
        mem[st] := 1
        mem[st + 1] := n1
        mem[st + 2] := fuel - 1
        return 1
      } else {
        mem[st] := 0
        mem[st + 2] := 0
        return 0
      }
    } else {
      mem[st] := 0
      mem[st + 2] := 0
      return 0
    }
  }
}

theorem ceSucc_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some ceSuccProg) :
    Meets w prog f ((codeEvalSpec w .succ).withCost fun x _ => codeEvalCost .succ x.1 x.2.1 x.2.2.2.2.1) := by
  sep_enter ⟨cap, n, ok0, val0, fuel, a0, b0⟩ with hstW hcapW hfuelW hnW hokW hvalW haW hbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- fuel
  have hfe : fuel_1 = fuel := by rw [hfuel_1]; rfl
  subst fuel_1
  sep_step -- if fuel == 0
  · have hfz : fuel = 0 := by wr_omega
    subst hfz
    have hbe : beval 0 cap .succ n = (none, 0) := rfl
    sep_step; sep_step
    sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval 0 cap .succ n).2, a0, b0] by rw [hbe])
    sep_step
    all_goals first
      | exact Or.inl ⟨by rw [hbe], rfl⟩
      | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
  · cases fuel with
    | zero => wr_omega
    | succ fk =>
      sep_step -- if n < cap
      · sep_step -- n1 := n + 1
        sep_step -- if n1 < cap
        · have hbe : beval (fk + 1) cap .succ n = (some (n + 1), fk) := by
            unfold beval; simp [show n < cap by wr_omega, show n + 1 < cap by wr_omega]
          sep_step; sep_step; sep_step
          sep_apply (show Assn.list st [1, n + 1, fk, a0, b0] = Assn.list st [1, n + 1, (beval (fk + 1) cap .succ n).2, a0, b0] by rw [hbe])
          sep_step
          all_goals first
            | exact Or.inr ⟨by rw [hbe], rfl⟩
            | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
        · have hbe : beval (fk + 1) cap .succ n = (none, 0) := by
            unfold beval; simp [show n < cap by wr_omega, show ¬ n + 1 < cap by wr_omega]
          sep_step; sep_step
          sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval (fk + 1) cap .succ n).2, a0, b0] by rw [hbe])
          sep_step
          all_goals first
            | exact Or.inl ⟨by rw [hbe], rfl⟩
            | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
      · have hbe : beval (fk + 1) cap .succ n = (none, 0) := by unfold beval; simp [show ¬ n < cap by wr_omega]
        sep_step; sep_step
        sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval (fk + 1) cap .succ n).2, a0, b0] by rw [hbe])
        sep_step
        all_goals first
          | exact Or.inl ⟨by rw [hbe], rfl⟩
          | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)

wram_def ceLeftProg (unpairP : ℕ) (cap, n, st) {
  fuel := mem[st + 2]
  if fuel == 0 {
    mem[st] := 0
    mem[st + 2] := 0
    return 0
  } else {
    if n < cap {
      mem[st + 2] := fuel - 1
      ok := unpairP(n, st)
      if ok == 1 {
        a := mem[st + 3]
        mem[st + 1] := a
        return 1
      } else {
        return 0
      }
    } else {
      mem[st] := 0
      mem[st + 2] := 0
      return 0
    }
  }
}

theorem ceLeft_meets {w : ℕ} {prog : Program} {f unpairP : ℕ}
    (hp : prog.procs[f]? = some (ceLeftProg unpairP))
    (hunp : Meets w prog unpairP ((ceUnpairSpec w).withCost fun x _ =>
      55 * (x.2.2.2.1 - (bsqrt x.2.2.2.1 x.1).2) + 80)) :
    Meets w prog f ((codeEvalSpec w .left).withCost fun x _ => codeEvalCost .left x.1 x.2.1 x.2.2.2.2.1) := by
  sep_enter ⟨cap, n, ok0, val0, fuel, a0, b0⟩ with hstW hcapW hfuelW hnW hokW hvalW haW hbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- fuel
  have hfe : fuel_1 = fuel := by rw [hfuel_1]; rfl
  subst fuel_1
  sep_step -- if fuel == 0
  · have hfz : fuel = 0 := by wr_omega
    subst hfz
    have hbe : beval 0 cap .left n = (none, 0) := rfl
    sep_step; sep_step
    sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval 0 cap .left n).2, a0, b0] by rw [hbe])
    sep_step
    all_goals first
      | exact Or.inl ⟨by rw [hbe], rfl⟩
      | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
  · cases fuel with
    | zero => wr_omega
    | succ fk =>
      sep_step -- if n < cap
      · have hn_sq : (n + 2) * (n + 2) + 8 < 2 ^ w := sq_lt_of_lt (by wr_omega) hcapW
        sep_step -- mem[st + 2] := fuel - 1
        sep_step from (n, ok0, val0, fk, a0, b0) -- unpairP
        sep_step -- if ok == 1
        · rcases ‹((bsqrt _ _).1 = none ∧ _ = 0) ∨ ((bsqrt _ _).1 = some _ ∧ _ = 1 ∧ _ = (Nat.unpair _).1 ∧ _ = (Nat.unpair _).2)› with ⟨_, h0⟩ | ⟨hsome, _, ha', hb'⟩
          · wr_omega
          · subst ha' hb'
            have hbe : beval (fk + 1) cap .left n = (some n.unpair.1, (bsqrt fk n).2) := by
              unfold beval; rw [bsqrt_eq_of_fst_some hsome]; simp [show n < cap by wr_omega]
            have hle := bsqrt_fuel_le fk n
            have haW' : n.unpair.1 < 2 ^ w := lt_of_le_of_lt (Nat.unpair_left_le n) hnW
            have hbW' : n.unpair.2 < 2 ^ w := lt_of_le_of_lt (Nat.unpair_right_le n) hnW
            sep_step -- a := mem[st + 3]
            sep_step -- mem[st + 1] := a
            sep_apply (show Assn.list st [1, n.unpair.1, (bsqrt fk n).2, n.unpair.1, n.unpair.2] =
                Assn.list st [1, n.unpair.1, (beval (fk + 1) cap .left n).2, n.unpair.1, n.unpair.2] by rw [hbe])
            sep_step -- return 1
            all_goals first
              | exact Or.inr ⟨by rw [hbe], rfl⟩
              | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
        · rcases ‹((bsqrt _ _).1 = none ∧ _ = 0) ∨ ((bsqrt _ _).1 = some _ ∧ _ = 1 ∧ _ = (Nat.unpair _).1 ∧ _ = (Nat.unpair _).2)› with ⟨hnone, _⟩ | ⟨_, h1, _, _⟩
          · have hbe : beval (fk + 1) cap .left n = (none, 0) := by
              unfold beval; rw [bsqrt_eq_of_fst_none hnone]; simp [show n < cap by wr_omega]
            have hzero := bsqrt_none_fuel_zero hnone
            sep_apply (show Assn.list st [0, val0, (bsqrt fk n).2, a', b'] =
                Assn.list st [0, val0, (beval (fk + 1) cap .left n).2, a', b'] by rw [hbe, hzero])
            sep_step -- return 0
            all_goals first
              | exact Or.inl ⟨by rw [hbe], rfl⟩
              | (unfold codeEvalCost codeCost; rw [hbe, hzero]; wr_omega)
          · wr_omega
      · have hbe : beval (fk + 1) cap .left n = (none, 0) := by unfold beval; simp [show ¬ n < cap by wr_omega]
        sep_step; sep_step
        sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval (fk + 1) cap .left n).2, a0, b0] by rw [hbe])
        sep_step
        all_goals first
          | exact Or.inl ⟨by rw [hbe], rfl⟩
          | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)

wram_def ceRightProg (unpairP : ℕ) (cap, n, st) {
  fuel := mem[st + 2]
  if fuel == 0 {
    mem[st] := 0
    mem[st + 2] := 0
    return 0
  } else {
    if n < cap {
      mem[st + 2] := fuel - 1
      ok := unpairP(n, st)
      if ok == 1 {
        b := mem[st + 4]
        mem[st + 1] := b
        return 1
      } else {
        return 0
      }
    } else {
      mem[st] := 0
      mem[st + 2] := 0
      return 0
    }
  }
}

theorem ceRight_meets {w : ℕ} {prog : Program} {f unpairP : ℕ}
    (hp : prog.procs[f]? = some (ceRightProg unpairP))
    (hunp : Meets w prog unpairP ((ceUnpairSpec w).withCost fun x _ =>
      55 * (x.2.2.2.1 - (bsqrt x.2.2.2.1 x.1).2) + 80)) :
    Meets w prog f ((codeEvalSpec w .right).withCost fun x _ => codeEvalCost .right x.1 x.2.1 x.2.2.2.2.1) := by
  sep_enter ⟨cap, n, ok0, val0, fuel, a0, b0⟩ with hstW hcapW hfuelW hnW hokW hvalW haW hbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- fuel
  have hfe : fuel_1 = fuel := by rw [hfuel_1]; rfl
  subst fuel_1
  sep_step -- if fuel == 0
  · have hfz : fuel = 0 := by wr_omega
    subst hfz
    have hbe : beval 0 cap .right n = (none, 0) := rfl
    sep_step; sep_step
    sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval 0 cap .right n).2, a0, b0] by rw [hbe])
    sep_step
    all_goals first
      | exact Or.inl ⟨by rw [hbe], rfl⟩
      | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
  · cases fuel with
    | zero => wr_omega
    | succ fk =>
      sep_step -- if n < cap
      · have hn_sq : (n + 2) * (n + 2) + 8 < 2 ^ w := sq_lt_of_lt (by wr_omega) hcapW
        sep_step -- mem[st + 2] := fuel - 1
        sep_step from (n, ok0, val0, fk, a0, b0) -- unpairP
        sep_step -- if ok == 1
        · rcases ‹((bsqrt _ _).1 = none ∧ _ = 0) ∨ ((bsqrt _ _).1 = some _ ∧ _ = 1 ∧ _ = (Nat.unpair _).1 ∧ _ = (Nat.unpair _).2)› with ⟨_, h0⟩ | ⟨hsome, _, ha', hb'⟩
          · wr_omega
          · subst ha' hb'
            have hbe : beval (fk + 1) cap .right n = (some n.unpair.2, (bsqrt fk n).2) := by
              unfold beval; rw [bsqrt_eq_of_fst_some hsome]; simp [show n < cap by wr_omega]
            have hle := bsqrt_fuel_le fk n
            have haW' : n.unpair.1 < 2 ^ w := lt_of_le_of_lt (Nat.unpair_left_le n) hnW
            have hbW' : n.unpair.2 < 2 ^ w := lt_of_le_of_lt (Nat.unpair_right_le n) hnW
            sep_step -- b := mem[st + 4]
            sep_step -- mem[st + 1] := b
            sep_apply (show Assn.list st [1, n.unpair.2, (bsqrt fk n).2, n.unpair.1, n.unpair.2] =
                Assn.list st [1, n.unpair.2, (beval (fk + 1) cap .right n).2, n.unpair.1, n.unpair.2] by rw [hbe])
            sep_step -- return 1
            all_goals first
              | exact Or.inr ⟨by rw [hbe], rfl⟩
              | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
        · rcases ‹((bsqrt _ _).1 = none ∧ _ = 0) ∨ ((bsqrt _ _).1 = some _ ∧ _ = 1 ∧ _ = (Nat.unpair _).1 ∧ _ = (Nat.unpair _).2)› with ⟨hnone, _⟩ | ⟨_, h1, _, _⟩
          · have hbe : beval (fk + 1) cap .right n = (none, 0) := by
              unfold beval; rw [bsqrt_eq_of_fst_none hnone]; simp [show n < cap by wr_omega]
            have hzero := bsqrt_none_fuel_zero hnone
            sep_apply (show Assn.list st [0, val0, (bsqrt fk n).2, a', b'] =
                Assn.list st [0, val0, (beval (fk + 1) cap .right n).2, a', b'] by rw [hbe, hzero])
            sep_step -- return 0
            all_goals first
              | exact Or.inl ⟨by rw [hbe], rfl⟩
              | (unfold codeEvalCost codeCost; rw [hbe, hzero]; wr_omega)
          · wr_omega
      · have hbe : beval (fk + 1) cap .right n = (none, 0) := by unfold beval; simp [show ¬ n < cap by wr_omega]
        sep_step; sep_step
        sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval (fk + 1) cap .right n).2, a0, b0] by rw [hbe])
        sep_step
        all_goals first
          | exact Or.inl ⟨by rw [hbe], rfl⟩
          | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)

wram_def cePairProg (pairP fP gP : ℕ) (cap, n, st) {
  fuel := mem[st + 2]
  if fuel == 0 {
    mem[st] := 0
    mem[st + 2] := 0
    return 0
  } else {
    if n < cap {
      mem[st + 2] := fuel - 1
      ok1 := fP(cap, n, st)
      if ok1 == 1 {
        vx := mem[st + 1]
        ok2 := gP(cap, n, st)
        if ok2 == 1 {
          vy := mem[st + 1]
          vz := pairP(vx, vy)
          if vz < cap {
            mem[st] := 1
            mem[st + 1] := vz
            return 1
          } else {
            mem[st] := 0
            mem[st + 2] := 0
            return 0
          }
        } else {
          return 0
        }
      } else {
        return 0
      }
    } else {
      mem[st] := 0
      mem[st + 2] := 0
      return 0
    }
  }
}

set_option maxHeartbeats 800000 in
theorem cePair_meets {w : ℕ} {prog : Program} {f pairP fP gP : ℕ} {cf cg : Code}
    (hp : prog.procs[f]? = some (cePairProg pairP fP gP))
    (hpair : Meets w prog pairP ((cePairNumSpec w).withCost fun _ _ => 30))
    (hfP : Meets w prog fP ((codeEvalSpec w cf).withCost fun x _ => codeEvalCost cf x.1 x.2.1 x.2.2.2.2.1))
    (hgP : Meets w prog gP ((codeEvalSpec w cg).withCost fun x _ => codeEvalCost cg x.1 x.2.1 x.2.2.2.2.1)) :
    Meets w prog f ((codeEvalSpec w (.pair cf cg)).withCost fun x _ =>
      codeEvalCost (.pair cf cg) x.1 x.2.1 x.2.2.2.2.1) := by
  sep_enter ⟨cap, n, ok0, val0, fuel, a0, b0⟩ with hstW hcapW hfuelW hnW hokW hvalW haW hbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- fuel
  have hfe : fuel_1 = fuel := by rw [hfuel_1]; rfl
  subst fuel_1
  sep_step -- if fuel == 0
  · have hfz : fuel = 0 := by wr_omega
    subst hfz
    have hbe : beval 0 cap (.pair cf cg) n = (none, 0) := rfl
    sep_step; sep_step
    sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval 0 cap (.pair cf cg) n).2, a0, b0] by rw [hbe])
    sep_step
    all_goals first
      | exact Or.inl ⟨by rw [hbe], rfl⟩
      | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
  · cases fuel with
    | zero => wr_omega
    | succ fk =>
      sep_step -- if n < cap
      · have hle1 := beval_fuel_le cf fk cap n
        sep_step -- mem[st + 2] := fuel - 1
        sep_step from (cap, n, ok0, val0, fk, a0, b0) -- fP
        sep_step -- if ok1 == 1
        · rcases ‹((beval fk cap cf n).1 = none ∧ _ = 0) ∨ ((beval fk cap cf n).1 = some _ ∧ _ = 1)› with ⟨_, h0⟩ | ⟨hsome1, _⟩
          · wr_omega
          · have hvx_lt : val' < cap := beval_val_lt cf fk cap n val' hsome1
            have hle2 := beval_fuel_le cg (beval fk cap cf n).2 cap n
            sep_step -- vx := mem[st + 1]
            sep_step from (cap, n, 1, val', (beval fk cap cf n).2, a', b') -- gP
            sep_step -- if ok2 == 1
            · rcases ‹((beval _ cap cg n).1 = none ∧ _ = 0) ∨ ((beval _ cap cg n).1 = some _ ∧ _ = 1)› with ⟨_, h0⟩ | ⟨hsome2, _⟩
              · wr_omega
              · have hvy_lt : val'_1 < cap := beval_val_lt cg _ cap n val'_1 hsome2
                have hmax_sq : (max val' val'_1 + 1) * (max val' val'_1 + 1) + 4 < 2 ^ w :=
                  max_sq_lt_of_lt hvx_lt hvy_lt hcapW
                sep_step -- vy := mem[st + 1]
                sep_step from (val', val'_1) -- pairP
                sep_step -- if vz < cap
                · have hbe : beval (fk + 1) cap (.pair cf cg) n =
                      (some (Nat.pair val' val'_1), (beval (beval fk cap cf n).2 cap cg n).2) := by
                    conv_lhs => unfold beval
                    simp only [show n < cap by wr_omega, ↓reduceIte]
                    rw [beval_eq_of_fst_some hsome1]; dsimp only
                    rw [beval_eq_of_fst_some hsome2]; dsimp only
                    simp only [show Nat.pair val' val'_1 < cap by wr_omega, ↓reduceIte]
                  sep_step; sep_step
                  sep_apply (show Assn.list st [1, Nat.pair val' val'_1, (beval (beval fk cap cf n).2 cap cg n).2, a'_1, b'_1] =
                      Assn.list st [1, Nat.pair val' val'_1, (beval (fk + 1) cap (.pair cf cg) n).2, a'_1, b'_1] by rw [hbe])
                  sep_step
                  all_goals first
                    | exact Or.inr ⟨by rw [hbe], rfl⟩
                    | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe]
                       have h1 := fuel_cost_add_le (c1 := codeCost cf) (c2 := codeCost cg) hle1 hle2
                       have h2 : (codeCost cf + codeCost cg + 380) * (fk + 1 - (beval (beval fk cap cf n).2 cap cg n).2) =
                           (codeCost cf + codeCost cg) * (fk - (beval (beval fk cap cf n).2 cap cg n).2) +
                           (codeCost cf + codeCost cg) + 380 * (fk + 1 - (beval (beval fk cap cf n).2 cap cg n).2) := by
                         have : fk + 1 - (beval (beval fk cap cf n).2 cap cg n).2 =
                             (fk - (beval (beval fk cap cf n).2 cap cg n).2) + 1 := by wr_omega
                         rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_one]
                       have h3 : 380 ≤ 380 * (fk + 1 - (beval (beval fk cap cf n).2 cap cg n).2) :=
                         Nat.le_mul_of_pos_right 380 (by wr_omega)
                       have htot : (codeCost cf * (fk - (beval fk cap cf n).2) + 90) +
                           (codeCost cg * ((beval fk cap cf n).2 - (beval (beval fk cap cf n).2 cap cg n).2) + 90) + 200 ≤
                           (codeCost cf + codeCost cg + 380) * (fk + 1 - (beval (beval fk cap cf n).2 cap cg n).2) + 90 := by wr_omega
                       have htotZ : (↑(codeCost cf * (fk - (beval fk cap cf n).2) + 90) : ℤ) +
                           ↑(codeCost cg * ((beval fk cap cf n).2 - (beval (beval fk cap cf n).2 cap cg n).2) + 90) + 200 ≤
                           ↑((codeCost cf + codeCost cg + 380) * (fk + 1 - (beval (beval fk cap cf n).2 cap cg n).2) + 90) := by
                         exact_mod_cast htot
                       push_cast at htotZ ⊢; wr_omega)
                · have hbe : beval (fk + 1) cap (.pair cf cg) n = (none, 0) := by
                    unfold beval
                    simp only [show n < cap by wr_omega, ↓reduceIte]
                    rw [beval_eq_of_fst_some hsome1]; dsimp only
                    rw [beval_eq_of_fst_some hsome2]; dsimp only
                    simp only [show ¬ Nat.pair val' val'_1 < cap by wr_omega, ↓reduceIte]
                  sep_step; sep_step
                  sep_apply (show Assn.list st [0, val'_1, 0, a'_1, b'_1] =
                      Assn.list st [0, val'_1, (beval (fk + 1) cap (.pair cf cg) n).2, a'_1, b'_1] by rw [hbe])
                  sep_step
                  all_goals first
                    | exact Or.inl ⟨by rw [hbe], rfl⟩
                    | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe]
                       have h1 := fuel_cost_add_le (c1 := codeCost cf) (c2 := codeCost cg) hle1 hle2
                       have h2 : (codeCost cf + codeCost cg) * (fk - (beval (beval fk cap cf n).2 cap cg n).2) ≤
                           (codeCost cf + codeCost cg) * fk := Nat.mul_le_mul_left _ (by wr_omega)
                       have h3 : (codeCost cf + codeCost cg + 380) * (fk + 1 - 0) =
                           (codeCost cf + codeCost cg) * fk + (codeCost cf + codeCost cg) + 380 * (fk + 1) := by
                         rw [Nat.sub_zero, Nat.add_mul, Nat.mul_add, Nat.mul_one]
                       have h4 : 380 ≤ 380 * (fk + 1) := Nat.le_mul_of_pos_right 380 (by wr_omega)
                       have htot : (codeCost cf * (fk - (beval fk cap cf n).2) + 90) +
                           (codeCost cg * ((beval fk cap cf n).2 - (beval (beval fk cap cf n).2 cap cg n).2) + 90) + 200 ≤
                           (codeCost cf + codeCost cg + 380) * (fk + 1 - 0) + 90 := by wr_omega
                       have htotZ : (↑(codeCost cf * (fk - (beval fk cap cf n).2) + 90) : ℤ) +
                           ↑(codeCost cg * ((beval fk cap cf n).2 - (beval (beval fk cap cf n).2 cap cg n).2) + 90) + 200 ≤
                           ↑((codeCost cf + codeCost cg + 380) * (fk + 1 - 0) + 90) := by exact_mod_cast htot
                       push_cast at htotZ ⊢; wr_omega)
            · rcases ‹((beval _ cap cg n).1 = none ∧ _ = 0) ∨ ((beval _ cap cg n).1 = some _ ∧ _ = 1)› with ⟨hnone2, _⟩ | ⟨_, h1⟩
              · have hbe : beval (fk + 1) cap (.pair cf cg) n = (none, 0) := by
                  unfold beval
                  simp only [show n < cap by wr_omega, ↓reduceIte]
                  rw [beval_eq_of_fst_some hsome1]; dsimp only
                  rw [beval_eq_of_fst_none hnone2]
                have hzero2 : (beval (beval fk cap cf n).2 cap cg n).2 = 0 :=
                  beval_none_fuel_zero cg _ cap n hnone2
                sep_apply (show Assn.list st [0, val'_1, (beval (beval fk cap cf n).2 cap cg n).2, a'_1, b'_1] =
                    Assn.list st [0, val'_1, (beval (fk + 1) cap (.pair cf cg) n).2, a'_1, b'_1] by rw [hbe, hzero2])
                sep_step -- return 0
                all_goals first
                  | exact Or.inl ⟨by rw [hbe], rfl⟩
                  | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe, hzero2]
                     have h1 := fuel_cost_add_le (c1 := codeCost cf) (c2 := codeCost cg) hle1 (Nat.zero_le _)
                     rw [Nat.sub_zero] at h1
                     have h3 : (codeCost cf + codeCost cg + 380) * (fk + 1 - 0) =
                         (codeCost cf + codeCost cg) * fk + (codeCost cf + codeCost cg) + 380 * (fk + 1) := by
                       rw [Nat.sub_zero, Nat.add_mul, Nat.mul_add, Nat.mul_one]
                     have h4 : 380 ≤ 380 * (fk + 1) := Nat.le_mul_of_pos_right 380 (by wr_omega)
                     have htot : (codeCost cf * (fk - (beval fk cap cf n).2) + 90) +
                         (codeCost cg * ((beval fk cap cf n).2 - 0) + 90) + 200 ≤
                         (codeCost cf + codeCost cg + 380) * (fk + 1 - 0) + 90 := by simp only [Nat.sub_zero] at *; wr_omega
                     have htotZ : (↑(codeCost cf * (fk - (beval fk cap cf n).2) + 90) : ℤ) +
                         ↑(codeCost cg * ((beval fk cap cf n).2 - 0) + 90) + 200 ≤
                         ↑((codeCost cf + codeCost cg + 380) * (fk + 1 - 0) + 90) := by exact_mod_cast htot
                     push_cast at htotZ ⊢; wr_omega)
              · wr_omega
        · rcases ‹((beval fk cap cf n).1 = none ∧ _ = 0) ∨ ((beval fk cap cf n).1 = some _ ∧ _ = 1)› with ⟨hnone1, _⟩ | ⟨_, h1⟩
          · have hbe : beval (fk + 1) cap (.pair cf cg) n = (none, 0) := by
              unfold beval
              simp only [show n < cap by wr_omega, ↓reduceIte]
              rw [beval_eq_of_fst_none hnone1]
            have hzero1 : (beval fk cap cf n).2 = 0 := beval_none_fuel_zero cf fk cap n hnone1
            sep_apply (show Assn.list st [0, val', (beval fk cap cf n).2, a', b'] =
                Assn.list st [0, val', (beval (fk + 1) cap (.pair cf cg) n).2, a', b'] by rw [hbe, hzero1])
            sep_step -- return 0
            all_goals first
              | exact Or.inl ⟨by rw [hbe], rfl⟩
              | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe, hzero1]
                 have h2 : (codeCost cf + codeCost cg + 380) * (fk + 1 - 0) =
                     (codeCost cf + codeCost cg + 380) * fk + (codeCost cf + codeCost cg + 380) := by
                   rw [Nat.sub_zero, Nat.mul_add, Nat.mul_one]
                 have h3 : codeCost cf * fk ≤ (codeCost cf + codeCost cg + 380) * fk :=
                   Nat.mul_le_mul_right fk (by wr_omega)
                 have htot : (codeCost cf * (fk - 0) + 90) + 200 ≤ (codeCost cf + codeCost cg + 380) * (fk + 1 - 0) + 90 := by
                   rw [Nat.sub_zero]; wr_omega
                 have htotZ : (↑(codeCost cf * (fk - 0) + 90) : ℤ) + 200 ≤
                     ↑((codeCost cf + codeCost cg + 380) * (fk + 1 - 0) + 90) := by exact_mod_cast htot
                 push_cast at htotZ ⊢; wr_omega)
          · wr_omega
      · have hbe : beval (fk + 1) cap (.pair cf cg) n = (none, 0) := by unfold beval; simp [show ¬ n < cap by wr_omega]
        sep_step; sep_step
        sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval (fk + 1) cap (.pair cf cg) n).2, a0, b0] by rw [hbe])
        sep_step
        all_goals first
          | exact Or.inl ⟨by rw [hbe], rfl⟩
          | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe]
             have : 380 ≤ (codeCost cf + codeCost cg + 380) * (fk + 1 - 0) :=
               le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
             have hZ : (380 : ℤ) ≤ ↑((codeCost cf + codeCost cg + 380) * (fk + 1 - 0)) := by exact_mod_cast this
             push_cast at hZ ⊢; wr_omega)

wram_def ceCompProg (fP gP : ℕ) (cap, n, st) {
  fuel := mem[st + 2]
  if fuel == 0 {
    mem[st] := 0
    mem[st + 2] := 0
    return 0
  } else {
    if n < cap {
      mem[st + 2] := fuel - 1
      ok1 := gP(cap, n, st)
      if ok1 == 1 {
        vx := mem[st + 1]
        ok2 := fP(cap, vx, st)
        return ok2
      } else {
        return 0
      }
    } else {
      mem[st] := 0
      mem[st + 2] := 0
      return 0
    }
  }
}

set_option maxHeartbeats 800000 in
theorem ceComp_meets {w : ℕ} {prog : Program} {f fP gP : ℕ} {cf cg : Code}
    (hp : prog.procs[f]? = some (ceCompProg fP gP))
    (hfP : Meets w prog fP ((codeEvalSpec w cf).withCost fun x _ => codeEvalCost cf x.1 x.2.1 x.2.2.2.2.1))
    (hgP : Meets w prog gP ((codeEvalSpec w cg).withCost fun x _ => codeEvalCost cg x.1 x.2.1 x.2.2.2.2.1)) :
    Meets w prog f ((codeEvalSpec w (.comp cf cg)).withCost fun x _ =>
      codeEvalCost (.comp cf cg) x.1 x.2.1 x.2.2.2.2.1) := by
  sep_enter ⟨cap, n, ok0, val0, fuel, a0, b0⟩ with hstW hcapW hfuelW hnW hokW hvalW haW hbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- fuel
  have hfe : fuel_1 = fuel := by rw [hfuel_1]; rfl
  subst fuel_1
  sep_step -- if fuel == 0
  · have hfz : fuel = 0 := by wr_omega
    subst hfz
    have hbe : beval 0 cap (.comp cf cg) n = (none, 0) := rfl
    sep_step; sep_step
    sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval 0 cap (.comp cf cg) n).2, a0, b0] by rw [hbe])
    sep_step
    all_goals first
      | exact Or.inl ⟨by rw [hbe], rfl⟩
      | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
  · cases fuel with
    | zero => wr_omega
    | succ fk =>
      sep_step -- if n < cap
      · have hle1 := beval_fuel_le cg fk cap n
        sep_step -- mem[st + 2] := fuel - 1
        sep_step from (cap, n, ok0, val0, fk, a0, b0) -- gP
        sep_step -- if ok1 == 1
        · rcases ‹((beval fk cap cg n).1 = none ∧ _ = 0) ∨ ((beval fk cap cg n).1 = some _ ∧ _ = 1)› with ⟨_, h0⟩ | ⟨hsome1, _⟩
          · wr_omega
          · have hvx_lt : val' < cap := beval_val_lt cg fk cap n val' hsome1
            have hle2 := beval_fuel_le cf (beval fk cap cg n).2 cap val'
            have hbe : beval (fk + 1) cap (.comp cf cg) n = beval (beval fk cap cg n).2 cap cf val' := by
              conv_lhs => unfold beval
              simp only [show n < cap by wr_omega, ↓reduceIte]
              rw [beval_eq_of_fst_some hsome1]
            sep_step -- vx := mem[st + 1]
            sep_step from (cap, val', 1, val', (beval fk cap cg n).2, a', b') -- fP
            sep_apply (show Assn.list st [ok2, val'_1, (beval (beval fk cap cg n).2 cap cf val').2, a'_1, b'_1] =
                Assn.list st [ok2, val'_1, (beval (fk + 1) cap (.comp cf cg) n).2, a'_1, b'_1] by rw [hbe])
            sep_step -- return ok2
            all_goals first
              | (rw [hbe]; exact ‹((beval _ cap cf val').1 = none ∧ ok2 = 0) ∨ ((beval _ cap cf val').1 = some val'_1 ∧ ok2 = 1)›)
              | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe]
                 have h1 := fuel_cost_add_le (c1 := codeCost cg) (c2 := codeCost cf) hle1 hle2
                 have h2 : (codeCost cf + codeCost cg + 380) * (fk + 1 - (beval (beval fk cap cg n).2 cap cf val').2) =
                     (codeCost cg + codeCost cf) * (fk - (beval (beval fk cap cg n).2 cap cf val').2) +
                     (codeCost cf + codeCost cg) + 380 * (fk + 1 - (beval (beval fk cap cg n).2 cap cf val').2) := by
                   have : fk + 1 - (beval (beval fk cap cg n).2 cap cf val').2 =
                       (fk - (beval (beval fk cap cg n).2 cap cf val').2) + 1 := by wr_omega
                   rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.add_comm (codeCost cf) (codeCost cg)]
                 have h3 : 380 ≤ 380 * (fk + 1 - (beval (beval fk cap cg n).2 cap cf val').2) :=
                   Nat.le_mul_of_pos_right 380 (by wr_omega)
                 have htot : (codeCost cg * (fk - (beval fk cap cg n).2) + 90) +
                     (codeCost cf * ((beval fk cap cg n).2 - (beval (beval fk cap cg n).2 cap cf val').2) + 90) + 200 ≤
                     (codeCost cf + codeCost cg + 380) * (fk + 1 - (beval (beval fk cap cg n).2 cap cf val').2) + 90 := by wr_omega
                 have htotZ : (↑(codeCost cg * (fk - (beval fk cap cg n).2) + 90) : ℤ) +
                     ↑(codeCost cf * ((beval fk cap cg n).2 - (beval (beval fk cap cg n).2 cap cf val').2) + 90) + 200 ≤
                     ↑((codeCost cf + codeCost cg + 380) * (fk + 1 - (beval (beval fk cap cg n).2 cap cf val').2) + 90) := by
                   exact_mod_cast htot
                 push_cast at htotZ ⊢; wr_omega)
        · rcases ‹((beval fk cap cg n).1 = none ∧ _ = 0) ∨ ((beval fk cap cg n).1 = some _ ∧ _ = 1)› with ⟨hnone1, _⟩ | ⟨_, h1⟩
          · have hbe : beval (fk + 1) cap (.comp cf cg) n = (none, 0) := by
              unfold beval; simp only [show n < cap by wr_omega, ↓reduceIte]; rw [beval_eq_of_fst_none hnone1]
            have hzero1 : (beval fk cap cg n).2 = 0 := beval_none_fuel_zero cg fk cap n hnone1
            sep_apply (show Assn.list st [0, val', (beval fk cap cg n).2, a', b'] =
                Assn.list st [0, val', (beval (fk + 1) cap (.comp cf cg) n).2, a', b'] by rw [hbe, hzero1])
            sep_step -- return 0
            all_goals first
              | exact Or.inl ⟨by rw [hbe], rfl⟩
              | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe, hzero1]
                 have h2 : (codeCost cf + codeCost cg + 380) * (fk + 1 - 0) =
                     (codeCost cf + codeCost cg + 380) * fk + (codeCost cf + codeCost cg + 380) := by
                   rw [Nat.sub_zero, Nat.mul_add, Nat.mul_one]
                 have h3 : codeCost cg * fk ≤ (codeCost cf + codeCost cg + 380) * fk :=
                   Nat.mul_le_mul_right fk (by wr_omega)
                 have htot : (codeCost cg * (fk - 0) + 90) + 200 ≤ (codeCost cf + codeCost cg + 380) * (fk + 1 - 0) + 90 := by
                   rw [Nat.sub_zero]; wr_omega
                 have htotZ : (↑(codeCost cg * (fk - 0) + 90) : ℤ) + 200 ≤
                     ↑((codeCost cf + codeCost cg + 380) * (fk + 1 - 0) + 90) := by exact_mod_cast htot
                 push_cast at htotZ ⊢; wr_omega)
          · wr_omega
      · have hbe : beval (fk + 1) cap (.comp cf cg) n = (none, 0) := by unfold beval; simp [show ¬ n < cap by wr_omega]
        sep_step; sep_step
        sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval (fk + 1) cap (.comp cf cg) n).2, a0, b0] by rw [hbe])
        sep_step
        all_goals first
          | exact Or.inl ⟨by rw [hbe], rfl⟩
          | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe]
             have : 380 ≤ (codeCost cf + codeCost cg + 380) * (fk + 1 - 0) :=
               le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
             have hZ : (380 : ℤ) ≤ ↑((codeCost cf + codeCost cg + 380) * (fk + 1 - 0)) := by exact_mod_cast this
             push_cast at hZ ⊢; wr_omega)

wram_def cePrecProg (unpairP pairP fP gP : ℕ) (cap, n, st) {
  fuel := mem[st + 2]
  if fuel == 0 {
    mem[st] := 0
    mem[st + 2] := 0
    return 0
  } else {
    if n < cap {
      mem[st + 2] := fuel - 1
      ok0 := unpairP(n, st)
      if ok0 == 1 {
        a := mem[st + 3]
        m := mem[st + 4]
        ok1 := fP(cap, a, st)
        if ok1 == 1 {
          acc := mem[st + 1]
          y := 0
          while y < m {
            fcur := mem[st + 2]
            if fcur == 0 {
              mem[st] := 0
              mem[st + 2] := 0
              return 0
            } else {
              p1 := pairP(y, acc)
              if p1 < cap {
                p2 := pairP(a, p1)
                if p2 < cap {
                  mem[st + 2] := fcur - 1
                  ok2 := gP(cap, p2, st)
                  if ok2 == 1 {
                    acc := mem[st + 1]
                    y := y + 1
                  } else {
                    return 0
                  }
                } else {
                  mem[st] := 0
                  mem[st + 2] := 0
                  return 0
                }
              } else {
                mem[st] := 0
                mem[st + 2] := 0
                return 0
              }
            }
          }
          mem[st] := 1
          mem[st + 1] := acc
          return 1
        } else {
          return 0
        }
      } else {
        return 0
      }
    } else {
      mem[st] := 0
      mem[st + 2] := 0
      return 0
    }
  }
}

set_option maxHeartbeats 1200000 in
theorem cePrec_meets {w : ℕ} {prog : Program} {f unpairP pairP fP gP : ℕ} {cf cg : Code}
    (hp : prog.procs[f]? = some (cePrecProg unpairP pairP fP gP))
    (hunp : Meets w prog unpairP ((ceUnpairSpec w).withCost fun x _ =>
      55 * (x.2.2.2.1 - (bsqrt x.2.2.2.1 x.1).2) + 80))
    (hpair : Meets w prog pairP ((cePairNumSpec w).withCost fun _ _ => 30))
    (hfP : Meets w prog fP ((codeEvalSpec w cf).withCost fun x _ => codeEvalCost cf x.1 x.2.1 x.2.2.2.2.1))
    (hgP : Meets w prog gP ((codeEvalSpec w cg).withCost fun x _ => codeEvalCost cg x.1 x.2.1 x.2.2.2.2.1)) :
    Meets w prog f ((codeEvalSpec w (.prec cf cg)).withCost fun x _ =>
      codeEvalCost (.prec cf cg) x.1 x.2.1 x.2.2.2.2.1) := by
  sep_enter ⟨cap, n, ok0, val0, fuel, a0, b0⟩ with hstW hcapW hfuelW hnW hokW hvalW haW hbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- fuel
  have hfe : fuel_1 = fuel := by rw [hfuel_1]; rfl
  subst fuel_1
  sep_step -- if fuel == 0
  · have hfz : fuel = 0 := by wr_omega
    subst hfz
    have hbe : beval 0 cap (.prec cf cg) n = (none, 0) := rfl
    sep_step; sep_step
    sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval 0 cap (.prec cf cg) n).2, a0, b0] by rw [hbe])
    sep_step
    all_goals first
      | exact Or.inl ⟨by rw [hbe], rfl⟩
      | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
  · cases fuel with
    | zero => wr_omega
    | succ fk =>
      sep_step -- if n < cap
      · have hn_sq : (n + 2) * (n + 2) + 8 < 2 ^ w := sq_lt_of_lt (by wr_omega) hcapW
        have hle0 := bsqrt_fuel_le fk n
        sep_step -- mem[st + 2] := fuel - 1
        sep_step from (n, ok0, val0, fk, a0, b0) -- unpairP
        sep_step -- if ok0 == 1
        · rcases ‹((bsqrt _ _).1 = none ∧ _ = 0) ∨ ((bsqrt _ _).1 = some _ ∧ _ = 1 ∧ _ = (Nat.unpair _).1 ∧ _ = (Nat.unpair _).2)› with ⟨_, h0⟩ | ⟨hsome0, _, ha', hb'⟩
          · wr_omega
          · subst ha' hb'
            wr_set f1 := (bsqrt fk n).2
            wr_set a := n.unpair.1
            wr_set m := n.unpair.2
            have ha_lt : a < cap := lt_of_le_of_lt (Nat.unpair_left_le n) (by wr_omega)
            have hm_lt : m < cap := lt_of_le_of_lt (Nat.unpair_right_le n) (by wr_omega)
            have hle1 := beval_fuel_le cf f1 cap a
            sep_step -- a := mem[st + 3]
            sep_step -- m := mem[st + 4]
            sep_step from (cap, a, 1, val0, f1, a, m) -- fP
            sep_step -- if ok1 == 1
            · rcases ‹((beval f1 cap cf a).1 = none ∧ _ = 0) ∨ ((beval f1 cap cf a).1 = some _ ∧ _ = 1)› with ⟨_, h0⟩ | ⟨hsome1, _⟩
              · wr_omega
              · wr_set f2 := (beval f1 cap cf a).2
                have hacc0_lt : val' < cap := beval_val_lt cf f1 cap a val' hsome1
                have hbe_eq : beval (fk + 1) cap (.prec cf cg) n =
                    bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m f2 f2 0 val' := by
                  conv_lhs => unfold beval
                  simp only [show n < cap by wr_omega, ↓reduceIte]
                  rw [bsqrt_eq_of_fst_some hsome0]; dsimp only
                  rw [show (bsqrt fk n).2 = f1 from rfl, show n.unpair.1 = a from rfl, show n.unpair.2 = m from rfl]
                  rw [beval_eq_of_fst_some hsome1]
                wr_set finRes := bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m f2 f2 0 val'
                have hfin_le : finRes.2 ≤ f2 := bevalPrecLoop_fuel_le _ (beval_fuel_le cg) cap a m f2 f2 0 val'
                sep_step -- acc := mem[st + 1]
                sep_step -- y := 0
                sep_while
                  (fun (stL : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
                    let y := stL.1; let acc := stL.2.1; let fcur := stL.2.2.1
                    let p1_ := stL.2.2.2.1; let p2_ := stL.2.2.2.2.1; let ok2_ := stL.2.2.2.2.2.1
                    let okS := stL.2.2.2.2.2.2.1; let valS := stL.2.2.2.2.2.2.2.1
                    let aS := stL.2.2.2.2.2.2.2.2.1; let bS := stL.2.2.2.2.2.2.2.2.2.1
                    let fc_ := stL.2.2.2.2.2.2.2.2.2.2
                    ⟨[cap, n, st, fk + 1, 1, a, m, 1, acc, y, fc_, p1_, p2_, ok2_],
                     y ≤ m ∧ acc < cap ∧ fcur ≤ f2 ∧
                       bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m fcur fcur y acc = finRes ∧
                       okS < 2 ^ w ∧ valS < 2 ^ w ∧ aS < 2 ^ w ∧ bS < 2 ^ w,
                     (codeCost cg + 250) * (fcur - finRes.2) + 60,
                     [Assn.list st [okS, valS, fcur, aS, bS]]⟩)
                  (fun stL => m - stL.1)
                  from (0, val', f2, 0, 0, 0, 1, val', a', b', 0)
                  with ⟨y, acc, fcur, p1_, p2_, ok2_, okS, valS, aS, bS, fc_⟩
                · have hy_lt : y < m := by wr_omega
                  have hylt_cap : y < cap := lt_trans hy_lt hm_lt
                  have hcur_le : finRes.2 ≤ fcur := by
                    rw [← ‹bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m fcur fcur y acc = finRes›]; exact bevalPrecLoop_fuel_le _ (beval_fuel_le cg) cap a m fcur fcur y acc
                  sep_step -- fcur := mem[st + 2]
                  have hfcur_eq : fcur_1 = fcur := by rw [hfcur_1]; rfl
                  subst fcur_1
                  sep_step -- if fcur == 0
                  · have hf0 : fcur = 0 := by wr_omega
                    subst hf0
                    have hfin0 : finRes = (none, 0) := by
                      rw [← ‹bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m 0 0 y acc = finRes›]; unfold bevalPrecLoop; simp [hy_lt]
                    sep_step; sep_step
                    sep_apply (show Assn.list st [0, valS, 0, aS, bS] =
                        Assn.list st [0, valS, (beval (fk + 1) cap (.prec cf cg) n).2, aS, bS] by rw [hbe_eq, hfin0])
                    sep_step
                    all_goals first
                      | exact Or.inl ⟨by rw [hbe_eq, hfin0], rfl⟩
                      | (rw [hfin0]; wr_omega)
                  · cases fcur with
                    | zero => wr_omega
                    | succ f' =>
                      have hmax1 : (max y acc + 1) * (max y acc + 1) + 4 < 2 ^ w :=
                        max_sq_lt_of_lt hylt_cap ‹acc < cap› hcapW
                      sep_step from (y, acc) -- p1 := pairP(y, acc)
                      sep_step -- if p1 < cap
                      · have hmax2 : (max a (Nat.pair y acc) + 1) * (max a (Nat.pair y acc) + 1) + 4 < 2 ^ w :=
                          max_sq_lt_of_lt ha_lt (by wr_omega) hcapW
                        sep_step from (a, Nat.pair y acc) -- p2 := pairP(a, p1)
                        sep_step -- if p2 < cap
                        · have hle_g := beval_fuel_le cg f' cap (Nat.pair a (Nat.pair y acc))
                          sep_step -- mem[st + 2] := fcur - 1
                          sep_step from (cap, Nat.pair a (Nat.pair y acc), okS, valS, f', aS, bS) -- gP
                          sep_step -- if ok2 == 1
                          · rcases ‹((beval f' cap cg _).1 = none ∧ _ = 0) ∨ ((beval f' cap cg _).1 = some _ ∧ _ = 1)› with ⟨_, h0⟩ | ⟨hsome_g, _⟩
                            · wr_omega
                            · have hacc'_lt : val'_1 < cap := beval_val_lt cg f' cap _ val'_1 hsome_g
                              wr_set f'' := (beval f' cap cg (Nat.pair a (Nat.pair y acc))).2
                              have hnext_loop : bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m f'' f'' (y + 1) val'_1 = finRes := by
                                rw [← ‹bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m (f' + 1) (f' + 1) y acc = finRes›]
                                conv_rhs => unfold bevalPrecLoop
                                simp only [hy_lt, show Nat.pair y acc < cap by wr_omega,
                                  show Nat.pair a (Nat.pair y acc) < cap by wr_omega, ↓reduceIte]
                                rw [beval_eq_of_fst_some hsome_g]; dsimp only
                                exact (bevalPrecLoop_steps_indep (fun fk cp v => beval fk cp cg v)
                                  (beval_fuel_le cg) cap a m f' f'' f'' (y + 1) val'_1 hle_g le_rfl).symm
                              have hfin_le'' : finRes.2 ≤ f'' := by
                                rw [← hnext_loop]; exact bevalPrecLoop_fuel_le _ (beval_fuel_le cg) cap a m f'' f'' (y + 1) val'_1
                              sep_step -- acc := mem[st + 1]
                              sep_step -- y := y + 1
                              all_goals first
                                | wr_omega
                                | exact ⟨by wr_omega, hacc'_lt, by wr_omega, hnext_loop, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
                                | (unfold codeEvalCost
                                   have hmul : (codeCost cg + 250) * (f' + 1 - finRes.2) =
                                     (codeCost cg + 250) * (f' - f'') + (codeCost cg + 250) * (f'' - finRes.2) + (codeCost cg + 250) := by
                                     have : f' + 1 - finRes.2 = (f' - f'') + (f'' - finRes.2) + 1 := by wr_omega
                                     rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_one]
                                   have hcg : codeCost cg * (f' - f'') ≤ (codeCost cg + 250) * (f' - f'') :=
                                     Nat.mul_le_mul_right _ (by wr_omega)
                                   have htot : (codeCost cg * (f' - f'') + 90) + ((codeCost cg + 250) * (f'' - finRes.2) + 60) + 160 ≤
                                       (codeCost cg + 250) * (f' + 1 - finRes.2) + 60 := by wr_omega
                                   have htotZ : (↑(codeCost cg * (f' - f'') + 90) : ℤ) +
                                       ↑((codeCost cg + 250) * (f'' - finRes.2) + 60) + 160 ≤
                                       ↑((codeCost cg + 250) * (f' + 1 - finRes.2) + 60) := by exact_mod_cast htot
                                   rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
                                     Nat.cast_sub hfin_le'', Nat.cast_sub hcur_le] at htotZ
                                   dsimp only [f''] at htotZ ⊢
                                   push_cast at htotZ ⊢; wr_omega)
                          · rcases ‹((beval f' cap cg _).1 = none ∧ _ = 0) ∨ ((beval f' cap cg _).1 = some _ ∧ _ = 1)› with ⟨hnone_g, _⟩ | ⟨_, h1⟩
                            · have hfin0 : finRes = (none, 0) := by
                                rw [← ‹bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m (f' + 1) (f' + 1) y acc = finRes›]; unfold bevalPrecLoop
                                simp only [hy_lt, show Nat.pair y acc < cap by wr_omega,
                                  show Nat.pair a (Nat.pair y acc) < cap by wr_omega, ↓reduceIte]
                                rw [beval_eq_of_fst_none hnone_g]
                              have hz_g := beval_none_fuel_zero cg f' cap _ hnone_g
                              sep_apply (show Assn.list st [0, val'_1, (beval f' cap cg (Nat.pair a (Nat.pair y acc))).2, a'_1, b'_1] =
                                  Assn.list st [0, val'_1, (beval (fk + 1) cap (.prec cf cg) n).2, a'_1, b'_1] by rw [hbe_eq, hfin0, hz_g])
                              sep_step -- return 0
                              all_goals first
                                | exact Or.inl ⟨by rw [hbe_eq, hfin0], rfl⟩
                                | (unfold codeEvalCost; rw [hfin0, hz_g]
                                   have hmul : (codeCost cg + 250) * (f' + 1 - 0) = (codeCost cg + 250) * f' + (codeCost cg + 250) := by
                                     rw [Nat.sub_zero, Nat.mul_add, Nat.mul_one]
                                   have hcg : codeCost cg * f' ≤ (codeCost cg + 250) * f' := Nat.mul_le_mul_right _ (by wr_omega)
                                   have htot : (codeCost cg * f' + 90) + 160 ≤ (codeCost cg + 250) * (f' + 1 - 0) + 60 := by
                                     simp only [Nat.sub_zero] at *; wr_omega
                                   have htotZ : (↑(codeCost cg * f' + 90) : ℤ) + 160 ≤ ↑((codeCost cg + 250) * (f' + 1 - 0) + 60) := by
                                     exact_mod_cast htot
                                   rw [Nat.cast_add (m := (codeCost cg + 250) * (f' + 1 - 0)), Nat.cast_mul, Nat.cast_sub (Nat.zero_le _)] at htotZ
                                   simp only [Nat.sub_zero] at htotZ ⊢
                                   push_cast at htotZ ⊢; wr_omega)
                            · wr_omega
                        · have hfin0 : finRes = (none, 0) := by
                            rw [← ‹bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m (f' + 1) (f' + 1) y acc = finRes›]; unfold bevalPrecLoop
                            simp [hy_lt, show Nat.pair y acc < cap by wr_omega,
                              show ¬ Nat.pair a (Nat.pair y acc) < cap by wr_omega]
                          sep_step; sep_step
                          sep_apply (show Assn.list st [0, valS, 0, aS, bS] =
                              Assn.list st [0, valS, (beval (fk + 1) cap (.prec cf cg) n).2, aS, bS] by rw [hbe_eq, hfin0])
                          sep_step
                          all_goals first
                            | exact Or.inl ⟨by rw [hbe_eq, hfin0], rfl⟩
                            | (rw [hfin0]
                               have : 250 ≤ (codeCost cg + 250) * (f' + 1 - 0) :=
                                 le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
                               have hZ : (250 : ℤ) ≤ ↑((codeCost cg + 250) * (f' + 1 - 0)) := by exact_mod_cast this
                               rw [Nat.cast_mul, Nat.cast_sub (Nat.zero_le _)] at hZ
                               push_cast at hZ ⊢; wr_omega)
                      · have hfin0 : finRes = (none, 0) := by
                          rw [← ‹bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m (f' + 1) (f' + 1) y acc = finRes›]; unfold bevalPrecLoop
                          simp [hy_lt, show ¬ Nat.pair y acc < cap by wr_omega]
                        sep_step; sep_step
                        sep_apply (show Assn.list st [0, valS, 0, aS, bS] =
                            Assn.list st [0, valS, (beval (fk + 1) cap (.prec cf cg) n).2, aS, bS] by rw [hbe_eq, hfin0])
                        sep_step
                        all_goals first
                          | exact Or.inl ⟨by rw [hbe_eq, hfin0], rfl⟩
                          | (rw [hfin0]
                             have : 250 ≤ (codeCost cg + 250) * (f' + 1 - 0) :=
                               le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
                             have hZ : (250 : ℤ) ≤ ↑((codeCost cg + 250) * (f' + 1 - 0)) := by exact_mod_cast this
                             rw [Nat.cast_mul, Nat.cast_sub (Nat.zero_le _)] at hZ
                             push_cast at hZ ⊢; wr_omega)
                · have hyeq : y = m := by wr_omega
                  subst hyeq
                  have hfin_some : finRes = (some acc, fcur) := by
                    rw [← ‹bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m fcur fcur m acc = finRes›]; cases fcur <;> unfold bevalPrecLoop <;> simp
                  sep_step -- mem[st] := 1
                  sep_step -- mem[st + 1] := acc
                  sep_apply (show Assn.list st [1, acc, fcur, aS, bS] =
                      Assn.list st [1, acc, (beval (fk + 1) cap (.prec cf cg) n).2, aS, bS] by rw [hbe_eq, hfin_some])
                  sep_step -- return 1
                  all_goals first
                    | exact Or.inr ⟨by rw [hbe_eq, hfin_some], rfl⟩
                    | (rw [hfin_some]; wr_omega)
                · unfold codeEvalCost; dsimp only [codeCost]; rw [hbe_eq]
                  have h1 : 55 * (fk - f1) + codeCost cf * (f1 - f2) ≤ (55 + codeCost cf) * (fk - f2) :=
                    fuel_cost_add_le hle0 hle1
                  have h2 : (55 + codeCost cf) * (fk - f2) + (codeCost cg + 250) * (f2 - finRes.2) ≤
                      (55 + codeCost cf + (codeCost cg + 250)) * (fk - finRes.2) :=
                    fuel_cost_add_le (le_trans hle1 hle0) hfin_le
                  have h3 : (55 + codeCost cf + (codeCost cg + 250)) * (fk - finRes.2) ≤
                      (codeCost cf + codeCost cg + 480) * (fk - finRes.2) :=
                    Nat.mul_le_mul_right _ (by wr_omega)
                  have h4 : (codeCost cf + codeCost cg + 480) * (fk + 1 - finRes.2) =
                      (codeCost cf + codeCost cg + 480) * (fk - finRes.2) + (codeCost cf + codeCost cg + 480) := by
                    have : fk + 1 - finRes.2 = (fk - finRes.2) + 1 := by wr_omega
                    rw [this, Nat.mul_add, Nat.mul_one]
                  have htot : (55 * (fk - f1) + 80) + (codeCost cf * (f1 - f2) + 90) +
                      ((codeCost cg + 250) * (f2 - finRes.2) + 60) + 200 ≤
                      (codeCost cf + codeCost cg + 480) * (fk + 1 - finRes.2) + 90 := by wr_omega
                  have htotZ : (↑(55 * (fk - f1) + 80) : ℤ) + ↑(codeCost cf * (f1 - f2) + 90) +
                      ↑((codeCost cg + 250) * (f2 - finRes.2) + 60) + 200 ≤
                      ↑((codeCost cf + codeCost cg + 480) * (fk + 1 - finRes.2) + 90) := by exact_mod_cast htot
                  rw [Nat.cast_add (m := (codeCost cg + 250) * (f2 - finRes.2)), Nat.cast_mul, Nat.cast_sub hfin_le] at htotZ
                  dsimp only [f1, f2, a] at htotZ ⊢
                  push_cast at htotZ ⊢; wr_omega
            · rcases ‹((beval f1 cap cf a).1 = none ∧ _ = 0) ∨ ((beval f1 cap cf a).1 = some _ ∧ _ = 1)› with ⟨hnone1, _⟩ | ⟨_, h1⟩
              · have hbe : beval (fk + 1) cap (.prec cf cg) n = (none, 0) := by
                  unfold beval; simp only [show n < cap by wr_omega, ↓reduceIte]
                  rw [bsqrt_eq_of_fst_some hsome0]; dsimp only
                  rw [show (bsqrt fk n).2 = f1 from rfl, show n.unpair.1 = a from rfl]
                  rw [beval_eq_of_fst_none hnone1]
                have hzero1 := beval_none_fuel_zero cf f1 cap a hnone1
                sep_apply (show Assn.list st [0, val', (beval f1 cap cf a).2, a', b'] =
                    Assn.list st [0, val', (beval (fk + 1) cap (.prec cf cg) n).2, a', b'] by rw [hbe, hzero1])
                sep_step -- return 0
                all_goals first
                  | exact Or.inl ⟨by rw [hbe], rfl⟩
                  | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe, hzero1]
                     have h1 : 55 * (fk - f1) + codeCost cf * (f1 - 0) ≤ (55 + codeCost cf) * (fk - 0) :=
                       fuel_cost_add_le hle0 (Nat.zero_le _)
                     rw [Nat.sub_zero] at h1
                     have h2 : (55 + codeCost cf) * fk ≤ (codeCost cf + codeCost cg + 480) * fk :=
                       Nat.mul_le_mul_right _ (by wr_omega)
                     have h3 : (codeCost cf + codeCost cg + 480) * (fk + 1 - 0) =
                         (codeCost cf + codeCost cg + 480) * fk + (codeCost cf + codeCost cg + 480) := by
                       rw [Nat.sub_zero, Nat.mul_add, Nat.mul_one]
                     have htot : (55 * (fk - f1) + 80) + (codeCost cf * (f1 - 0) + 90) + 200 ≤
                         (codeCost cf + codeCost cg + 480) * (fk + 1 - 0) + 90 := by simp only [Nat.sub_zero] at *; wr_omega
                     have htotZ : (↑(55 * (fk - f1) + 80) : ℤ) + ↑(codeCost cf * (f1 - 0) + 90) + 200 ≤
                         ↑((codeCost cf + codeCost cg + 480) * (fk + 1 - 0) + 90) := by exact_mod_cast htot
                     push_cast at htotZ ⊢; wr_omega)
              · wr_omega
        · rcases ‹((bsqrt _ _).1 = none ∧ _ = 0) ∨ ((bsqrt _ _).1 = some _ ∧ _ = 1 ∧ _ = (Nat.unpair _).1 ∧ _ = (Nat.unpair _).2)› with ⟨hnone0, _⟩ | ⟨_, h1, _, _⟩
          · have hbe : beval (fk + 1) cap (.prec cf cg) n = (none, 0) := by
              unfold beval; simp only [show n < cap by wr_omega, ↓reduceIte]
              rw [bsqrt_eq_of_fst_none hnone0]
            have hzero0 := bsqrt_none_fuel_zero hnone0
            sep_apply (show Assn.list st [0, val0, (bsqrt fk n).2, a', b'] =
                Assn.list st [0, val0, (beval (fk + 1) cap (.prec cf cg) n).2, a', b'] by rw [hbe, hzero0])
            sep_step -- return 0
            all_goals first
              | exact Or.inl ⟨by rw [hbe], rfl⟩
              | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe, hzero0]
                 have h2 : 55 * fk ≤ (codeCost cf + codeCost cg + 480) * fk := Nat.mul_le_mul_right _ (by wr_omega)
                 have h3 : (codeCost cf + codeCost cg + 480) * (fk + 1 - 0) =
                     (codeCost cf + codeCost cg + 480) * fk + (codeCost cf + codeCost cg + 480) := by
                   rw [Nat.sub_zero, Nat.mul_add, Nat.mul_one]
                 have htot : (55 * (fk - 0) + 80) + 200 ≤ (codeCost cf + codeCost cg + 480) * (fk + 1 - 0) + 90 := by
                   rw [Nat.sub_zero]; wr_omega
                 have htotZ : (↑(55 * (fk - 0) + 80) : ℤ) + 200 ≤
                     ↑((codeCost cf + codeCost cg + 480) * (fk + 1 - 0) + 90) := by exact_mod_cast htot
                 push_cast at htotZ ⊢; wr_omega)
          · wr_omega
      · have hbe : beval (fk + 1) cap (.prec cf cg) n = (none, 0) := by unfold beval; simp [show ¬ n < cap by wr_omega]
        sep_step; sep_step
        sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval (fk + 1) cap (.prec cf cg) n).2, a0, b0] by rw [hbe])
        sep_step
        all_goals first
          | exact Or.inl ⟨by rw [hbe], rfl⟩
          | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe]
             have : 480 ≤ (codeCost cf + codeCost cg + 480) * (fk + 1 - 0) :=
               le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
             have hZ : (480 : ℤ) ≤ ↑((codeCost cf + codeCost cg + 480) * (fk + 1 - 0)) := by exact_mod_cast this
             push_cast at hZ ⊢; wr_omega)

wram_def ceRfindProg (unpairP pairP fP : ℕ) (cap, n, st) {
  fuel := mem[st + 2]
  if fuel == 0 {
    mem[st] := 0
    mem[st + 2] := 0
    return 0
  } else {
    if n < cap {
      mem[st + 2] := fuel - 1
      ok0 := unpairP(n, st)
      if ok0 == 1 {
        a := mem[st + 3]
        m := mem[st + 4]
        fcur := mem[st + 2]
        while 0 < fcur {
          if m < cap {
            p := pairP(a, m)
            if p < cap {
              mem[st + 2] := fcur - 1
              ok1 := fP(cap, p, st)
              if ok1 == 1 {
                vx := mem[st + 1]
                if vx == 0 {
                  mem[st] := 1
                  mem[st + 1] := m
                  return 1
                } else {
                  m := m + 1
                  fcur := mem[st + 2]
                }
              } else {
                return 0
              }
            } else {
              mem[st] := 0
              mem[st + 2] := 0
              return 0
            }
          } else {
            mem[st] := 0
            mem[st + 2] := 0
            return 0
          }
        }
        mem[st] := 0
        mem[st + 2] := 0
        return 0
      } else {
        return 0
      }
    } else {
      mem[st] := 0
      mem[st + 2] := 0
      return 0
    }
  }
}

set_option maxHeartbeats 1200000 in
theorem ceRfind_meets {w : ℕ} {prog : Program} {f unpairP pairP fP : ℕ} {cf : Code}
    (hp : prog.procs[f]? = some (ceRfindProg unpairP pairP fP))
    (hunp : Meets w prog unpairP ((ceUnpairSpec w).withCost fun x _ =>
      55 * (x.2.2.2.1 - (bsqrt x.2.2.2.1 x.1).2) + 80))
    (hpair : Meets w prog pairP ((cePairNumSpec w).withCost fun _ _ => 30))
    (hfP : Meets w prog fP ((codeEvalSpec w cf).withCost fun x _ => codeEvalCost cf x.1 x.2.1 x.2.2.2.2.1)) :
    Meets w prog f ((codeEvalSpec w (.rfind' cf)).withCost fun x _ =>
      codeEvalCost (.rfind' cf) x.1 x.2.1 x.2.2.2.2.1) := by
  sep_enter ⟨cap, n, ok0, val0, fuel, a0, b0⟩ with hstW hcapW hfuelW hnW hokW hvalW haW hbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- fuel
  have hfe : fuel_1 = fuel := by rw [hfuel_1]; rfl
  subst fuel_1
  sep_step -- if fuel == 0
  · have hfz : fuel = 0 := by wr_omega
    subst hfz
    have hbe : beval 0 cap (.rfind' cf) n = (none, 0) := rfl
    sep_step; sep_step
    sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval 0 cap (.rfind' cf) n).2, a0, b0] by rw [hbe])
    sep_step
    all_goals first
      | exact Or.inl ⟨by rw [hbe], rfl⟩
      | (unfold codeEvalCost codeCost; rw [hbe]; wr_omega)
  · cases fuel with
    | zero => wr_omega
    | succ fk =>
      sep_step -- if n < cap
      · have hn_sq : (n + 2) * (n + 2) + 8 < 2 ^ w := sq_lt_of_lt (by wr_omega) hcapW
        have hle0 := bsqrt_fuel_le fk n
        sep_step -- mem[st + 2] := fuel - 1
        sep_step from (n, ok0, val0, fk, a0, b0) -- unpairP
        sep_step -- if ok0 == 1
        · rcases ‹((bsqrt _ _).1 = none ∧ _ = 0) ∨ ((bsqrt _ _).1 = some _ ∧ _ = 1 ∧ _ = (Nat.unpair _).1 ∧ _ = (Nat.unpair _).2)› with ⟨_, h0⟩ | ⟨hsome0, _, ha', hb'⟩
          · wr_omega
          · subst ha' hb'
            wr_set f1 := (bsqrt fk n).2
            wr_set a := n.unpair.1
            wr_set m0 := n.unpair.2
            have ha_lt : a < cap := lt_of_le_of_lt (Nat.unpair_left_le n) (by wr_omega)
            have hm0_lt : m0 < cap := lt_of_le_of_lt (Nat.unpair_right_le n) (by wr_omega)
            have hbe_eq : beval (fk + 1) cap (.rfind' cf) n =
                bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a f1 f1 m0 := by
              conv_lhs => unfold beval
              simp only [show n < cap by wr_omega, ↓reduceIte]
              rw [bsqrt_eq_of_fst_some hsome0]
            wr_set finRes := bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a f1 f1 m0
            have hfin_le : finRes.2 ≤ f1 := bevalRfindLoop_fuel_le _ (beval_fuel_le cf) cap a f1 f1 m0
            sep_step -- a
            sep_step -- m
            sep_step -- fcur
            sep_while
              (fun (stL : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
                let m := stL.1; let fcur := stL.2.1; let p_ := stL.2.2.1
                let ok1_ := stL.2.2.2.1; let vx_ := stL.2.2.2.2.1
                let okS := stL.2.2.2.2.2.1; let valS := stL.2.2.2.2.2.2.1
                let aS := stL.2.2.2.2.2.2.2.1; let bS := stL.2.2.2.2.2.2.2.2
                ⟨[cap, n, st, fk + 1, 1, a, m, fcur, p_, ok1_, vx_],
                 fcur ≤ f1 ∧ m ≤ cap ∧
                   bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a fcur fcur m = finRes ∧
                   okS < 2 ^ w ∧ valS < 2 ^ w ∧ aS < 2 ^ w ∧ bS < 2 ^ w,
                 (codeCost cf + 250) * (fcur - finRes.2) + 60,
                 [Assn.list st [okS, valS, fcur, aS, bS]]⟩)
              (fun stL => stL.2.1)
              from (m0, f1, 0, 0, 0, 1, val0, a, m0)
              with ⟨m, fcur, p_, ok1_, vx_, okS, valS, aS, bS⟩
            · cases fcur with
              | zero => wr_omega
              | succ f' =>
                have hcur_le : finRes.2 ≤ f' + 1 := by
                  rw [← ‹bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a (f' + 1) (f' + 1) m = finRes›]; exact bevalRfindLoop_fuel_le _ (beval_fuel_le cf) cap a (f' + 1) (f' + 1) m
                sep_step -- if m < cap
                · have hmax : (max a m + 1) * (max a m + 1) + 4 < 2 ^ w :=
                    max_sq_lt_of_lt ha_lt (by wr_omega) hcapW
                  sep_step from (a, m) -- p := pairP(a, m)
                  sep_step -- if p < cap
                  · have hle_f := beval_fuel_le cf f' cap (Nat.pair a m)
                    sep_step -- mem[st + 2] := fcur - 1
                    sep_step from (cap, Nat.pair a m, okS, valS, f', aS, bS) -- fP
                    sep_step -- if ok1 == 1
                    · rcases ‹((beval f' cap cf _).1 = none ∧ _ = 0) ∨ ((beval f' cap cf _).1 = some _ ∧ _ = 1)› with ⟨_, h0⟩ | ⟨hsome_f, _⟩
                      · wr_omega
                      · wr_set f'' := (beval f' cap cf (Nat.pair a m)).2
                        sep_step -- vx := mem[st + 1]
                        have hvx_eq : vx = val' := hvx
                        subst vx
                        sep_step -- if vx == 0
                        · have hfin_some : finRes = (some m, f'') := by
                            rw [← ‹bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a (f' + 1) (f' + 1) m = finRes›]; unfold bevalRfindLoop
                            simp only [show m < cap by wr_omega, show Nat.pair a m < cap by wr_omega, ↓reduceIte]
                            rw [beval_eq_of_fst_some hsome_f]; dsimp only
                            simp only [show val' = 0 by wr_omega, ↓reduceIte, f'']
                          sep_step; sep_step
                          sep_apply (show Assn.list st [1, m, f'', a', b'] =
                              Assn.list st [1, m, (beval (fk + 1) cap (.rfind' cf) n).2, a', b'] by rw [hbe_eq, hfin_some])
                          sep_step
                          all_goals first
                            | exact Or.inr ⟨by rw [hbe_eq, hfin_some], rfl⟩
                            | (unfold codeEvalCost; rw [hfin_some]
                               have hmul : (codeCost cf + 250) * (f' + 1 - f'') = (codeCost cf + 250) * (f' - f'') + (codeCost cf + 250) := by
                                 have : f' + 1 - f'' = (f' - f'') + 1 := by wr_omega
                                 rw [this, Nat.mul_add, Nat.mul_one]
                               have hcf : codeCost cf * (f' - f'') ≤ (codeCost cf + 250) * (f' - f'') := Nat.mul_le_mul_right _ (by wr_omega)
                               have htot : (codeCost cf * (f' - f'') + 90) + 160 ≤ (codeCost cf + 250) * (f' + 1 - f'') + 60 := by wr_omega
                               have htotZ : (↑(codeCost cf * (f' - f'') + 90) : ℤ) + 160 ≤ ↑((codeCost cf + 250) * (f' + 1 - f'') + 60) := by
                                 exact_mod_cast htot
                               rw [Nat.cast_add (m := (codeCost cf + 250) * (f' + 1 - f'')), Nat.cast_mul, Nat.cast_sub (by wr_omega)] at htotZ
                               dsimp only [f''] at htotZ ⊢
                               push_cast at htotZ ⊢; wr_omega)
                        · have hnext_loop : bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a f'' f'' (m + 1) = finRes := by
                            rw [← ‹bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a (f' + 1) (f' + 1) m = finRes›]
                            conv_rhs => unfold bevalRfindLoop
                            simp only [show m < cap by wr_omega, show Nat.pair a m < cap by wr_omega, ↓reduceIte]
                            rw [beval_eq_of_fst_some hsome_f]; dsimp only
                            simp only [show val' ≠ 0 by wr_omega, ↓reduceIte]
                            exact (bevalRfindLoop_steps_indep (fun fk cp v => beval fk cp cf v)
                              (beval_fuel_le cf) cap a f' f'' f'' (m + 1) hle_f le_rfl).symm
                          have hfin_le'' : finRes.2 ≤ f'' := by
                            rw [← hnext_loop]; exact bevalRfindLoop_fuel_le _ (beval_fuel_le cf) cap a f'' f'' (m + 1)
                          sep_step -- m := m + 1
                          sep_step -- fcur := mem[st + 2]
                          all_goals first
                            | wr_omega
                            | exact ⟨by wr_omega, by wr_omega, hnext_loop, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
                            | (unfold codeEvalCost
                               have hmul : (codeCost cf + 250) * (f' + 1 - finRes.2) =
                                 (codeCost cf + 250) * (f' - f'') + (codeCost cf + 250) * (f'' - finRes.2) + (codeCost cf + 250) := by
                                 have : f' + 1 - finRes.2 = (f' - f'') + (f'' - finRes.2) + 1 := by wr_omega
                                 rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_one]
                               have hcf : codeCost cf * (f' - f'') ≤ (codeCost cf + 250) * (f' - f'') := Nat.mul_le_mul_right _ (by wr_omega)
                               have htot : (codeCost cf * (f' - f'') + 90) + ((codeCost cf + 250) * (f'' - finRes.2) + 60) + 160 ≤
                                   (codeCost cf + 250) * (f' + 1 - finRes.2) + 60 := by wr_omega
                               have htotZ : (↑(codeCost cf * (f' - f'') + 90) : ℤ) +
                                   ↑((codeCost cf + 250) * (f'' - finRes.2) + 60) + 160 ≤
                                   ↑((codeCost cf + 250) * (f' + 1 - finRes.2) + 60) := by exact_mod_cast htot
                               rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
                                 Nat.cast_sub hfin_le'', Nat.cast_sub hcur_le] at htotZ
                               dsimp only [f''] at htotZ ⊢
                               push_cast at htotZ ⊢; wr_omega)
                    · rcases ‹((beval f' cap cf _).1 = none ∧ _ = 0) ∨ ((beval f' cap cf _).1 = some _ ∧ _ = 1)› with ⟨hnone_f, _⟩ | ⟨_, h1⟩
                      · have hfin0 : finRes = (none, 0) := by
                          rw [← ‹bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a (f' + 1) (f' + 1) m = finRes›]; unfold bevalRfindLoop
                          simp only [show m < cap by wr_omega, show Nat.pair a m < cap by wr_omega, ↓reduceIte]
                          rw [beval_eq_of_fst_none hnone_f]
                        have hz_f := beval_none_fuel_zero cf f' cap _ hnone_f
                        sep_apply (show Assn.list st [0, val', (beval f' cap cf (Nat.pair a m)).2, a', b'] =
                            Assn.list st [0, val', (beval (fk + 1) cap (.rfind' cf) n).2, a', b'] by rw [hbe_eq, hfin0, hz_f])
                        sep_step -- return 0
                        all_goals first
                          | exact Or.inl ⟨by rw [hbe_eq, hfin0], rfl⟩
                          | (unfold codeEvalCost; rw [hfin0, hz_f]
                             have hmul : (codeCost cf + 250) * (f' + 1 - 0) = (codeCost cf + 250) * f' + (codeCost cf + 250) := by
                               rw [Nat.sub_zero, Nat.mul_add, Nat.mul_one]
                             have hcf : codeCost cf * f' ≤ (codeCost cf + 250) * f' := Nat.mul_le_mul_right _ (by wr_omega)
                             have htot : (codeCost cf * f' + 90) + 160 ≤ (codeCost cf + 250) * (f' + 1 - 0) + 60 := by
                               simp only [Nat.sub_zero] at *; wr_omega
                             have htotZ : (↑(codeCost cf * f' + 90) : ℤ) + 160 ≤ ↑((codeCost cf + 250) * (f' + 1 - 0) + 60) := by
                               exact_mod_cast htot
                             rw [Nat.cast_add (m := (codeCost cf + 250) * (f' + 1 - 0)), Nat.cast_mul, Nat.cast_sub (Nat.zero_le _)] at htotZ
                             simp only [Nat.sub_zero] at htotZ ⊢
                             push_cast at htotZ ⊢; wr_omega)
                      · wr_omega
                  · have hfin0 : finRes = (none, 0) := by
                      rw [← ‹bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a (f' + 1) (f' + 1) m = finRes›]; unfold bevalRfindLoop
                      simp [show m < cap by wr_omega, show ¬ Nat.pair a m < cap by wr_omega]
                    sep_step; sep_step
                    sep_apply (show Assn.list st [0, valS, 0, aS, bS] =
                        Assn.list st [0, valS, (beval (fk + 1) cap (.rfind' cf) n).2, aS, bS] by rw [hbe_eq, hfin0])
                    sep_step
                    all_goals first
                      | exact Or.inl ⟨by rw [hbe_eq, hfin0], rfl⟩
                      | (rw [hfin0]
                         have : 250 ≤ (codeCost cf + 250) * (f' + 1 - 0) :=
                           le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
                         have hZ : (250 : ℤ) ≤ ↑((codeCost cf + 250) * (f' + 1 - 0)) := by exact_mod_cast this
                         rw [Nat.cast_mul, Nat.cast_sub (Nat.zero_le _)] at hZ
                         push_cast at hZ ⊢; wr_omega)
                · have hfin0 : finRes = (none, 0) := by
                    rw [← ‹bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a (f' + 1) (f' + 1) m = finRes›]; unfold bevalRfindLoop
                    simp [show ¬ m < cap by wr_omega]
                  sep_step; sep_step
                  sep_apply (show Assn.list st [0, valS, 0, aS, bS] =
                      Assn.list st [0, valS, (beval (fk + 1) cap (.rfind' cf) n).2, aS, bS] by rw [hbe_eq, hfin0])
                  sep_step
                  all_goals first
                    | exact Or.inl ⟨by rw [hbe_eq, hfin0], rfl⟩
                    | (rw [hfin0]
                       have : 250 ≤ (codeCost cf + 250) * (f' + 1 - 0) :=
                         le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
                       have hZ : (250 : ℤ) ≤ ↑((codeCost cf + 250) * (f' + 1 - 0)) := by exact_mod_cast this
                       rw [Nat.cast_mul, Nat.cast_sub (Nat.zero_le _)] at hZ
                       push_cast at hZ ⊢; wr_omega)
            · have hf0 : fcur = 0 := by wr_omega
              subst hf0
              have hfin0 : finRes = (none, 0) := by rw [← ‹bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a 0 0 m = finRes›]; rfl
              sep_step; sep_step
              sep_apply (show Assn.list st [0, valS, 0, aS, bS] =
                  Assn.list st [0, valS, (beval (fk + 1) cap (.rfind' cf) n).2, aS, bS] by rw [hbe_eq, hfin0])
              sep_step
              all_goals first
                | exact Or.inl ⟨by rw [hbe_eq, hfin0], rfl⟩
                | (rw [hfin0]; wr_omega)
            · unfold codeEvalCost; dsimp only [codeCost]; rw [hbe_eq]
              have h1 : 55 * (fk - f1) + (codeCost cf + 250) * (f1 - finRes.2) ≤
                  (55 + (codeCost cf + 250)) * (fk - finRes.2) :=
                fuel_cost_add_le hle0 hfin_le
              have h2 : (55 + (codeCost cf + 250)) * (fk - finRes.2) ≤
                  (codeCost cf + 420) * (fk - finRes.2) :=
                Nat.mul_le_mul_right _ (by wr_omega)
              have h3 : (codeCost cf + 420) * (fk + 1 - finRes.2) =
                  (codeCost cf + 420) * (fk - finRes.2) + (codeCost cf + 420) := by
                have : fk + 1 - finRes.2 = (fk - finRes.2) + 1 := by wr_omega
                rw [this, Nat.mul_add, Nat.mul_one]
              have htot : (55 * (fk - f1) + 80) + ((codeCost cf + 250) * (f1 - finRes.2) + 60) + 200 ≤
                  (codeCost cf + 420) * (fk + 1 - finRes.2) + 90 := by wr_omega
              have htotZ : (↑(55 * (fk - f1) + 80) : ℤ) + ↑((codeCost cf + 250) * (f1 - finRes.2) + 60) + 200 ≤
                  ↑((codeCost cf + 420) * (fk + 1 - finRes.2) + 90) := by exact_mod_cast htot
              rw [Nat.cast_add (m := (codeCost cf + 250) * (f1 - finRes.2)), Nat.cast_mul, Nat.cast_sub hfin_le] at htotZ
              push_cast at htotZ ⊢; wr_omega
        · rcases ‹((bsqrt _ _).1 = none ∧ _ = 0) ∨ ((bsqrt _ _).1 = some _ ∧ _ = 1 ∧ _ = (Nat.unpair _).1 ∧ _ = (Nat.unpair _).2)› with ⟨hnone0, _⟩ | ⟨_, h1, _, _⟩
          · have hbe : beval (fk + 1) cap (.rfind' cf) n = (none, 0) := by
              unfold beval; simp only [show n < cap by wr_omega, ↓reduceIte]; rw [bsqrt_eq_of_fst_none hnone0]
            have hzero0 := bsqrt_none_fuel_zero hnone0
            sep_apply (show Assn.list st [0, val0, (bsqrt fk n).2, a', b'] =
                Assn.list st [0, val0, (beval (fk + 1) cap (.rfind' cf) n).2, a', b'] by rw [hbe, hzero0])
            sep_step -- return 0
            all_goals first
              | exact Or.inl ⟨by rw [hbe], rfl⟩
              | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe, hzero0]
                 have h2 : 55 * fk ≤ (codeCost cf + 420) * fk := Nat.mul_le_mul_right _ (by wr_omega)
                 have h3 : (codeCost cf + 420) * (fk + 1 - 0) =
                     (codeCost cf + 420) * fk + (codeCost cf + 420) := by
                   rw [Nat.sub_zero, Nat.mul_add, Nat.mul_one]
                 have htot : (55 * (fk - 0) + 80) + 200 ≤ (codeCost cf + 420) * (fk + 1 - 0) + 90 := by
                   rw [Nat.sub_zero]; wr_omega
                 have htotZ : (↑(55 * (fk - 0) + 80) : ℤ) + 200 ≤ ↑((codeCost cf + 420) * (fk + 1 - 0) + 90) := by
                   exact_mod_cast htot
                 push_cast at htotZ ⊢; wr_omega)
          · wr_omega
      · have hbe : beval (fk + 1) cap (.rfind' cf) n = (none, 0) := by unfold beval; simp [show ¬ n < cap by wr_omega]
        sep_step; sep_step
        sep_apply (show Assn.list st [0, val0, 0, a0, b0] = Assn.list st [0, val0, (beval (fk + 1) cap (.rfind' cf) n).2, a0, b0] by rw [hbe])
        sep_step
        all_goals first
          | exact Or.inl ⟨by rw [hbe], rfl⟩
          | (unfold codeEvalCost; dsimp only [codeCost]; rw [hbe]
             have : 420 ≤ (codeCost cf + 420) * (fk + 1 - 0) :=
               le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
             have hZ : (420 : ℤ) ≤ ↑((codeCost cf + 420) * (fk + 1 - 0)) := by exact_mod_cast this
             push_cast at hZ ⊢; wr_omega)

/-! ## Section 3: Structural compiler `compileCode` -/

/-- Compile any fixed `c : Code` into a list of named procedures rooted at `pfx` (calling external
helpers `"ce_pairNum"` and `"ce_unpair"`). Every generated name starts with `pfx`. -/
def compileCodeProcs (pfx : String) : Code → List (String × Body String)
  | .zero => [(pfx, fun _ => ceZeroProg)]
  | .succ => [(pfx, fun _ => ceSuccProg)]
  | .left => [(pfx, fun idx => ceLeftProg (idx "ce_unpair"))]
  | .right => [(pfx, fun idx => ceRightProg (idx "ce_unpair"))]
  | .pair cf cg =>
    (pfx, fun idx => cePairProg (idx "ce_pairNum") (idx (pfx ++ "L")) (idx (pfx ++ "R"))) ::
      (compileCodeProcs (pfx ++ "L") cf ++ compileCodeProcs (pfx ++ "R") cg)
  | .comp cf cg =>
    (pfx, fun idx => ceCompProg (idx (pfx ++ "L")) (idx (pfx ++ "R"))) ::
      (compileCodeProcs (pfx ++ "L") cf ++ compileCodeProcs (pfx ++ "R") cg)
  | .prec cf cg =>
    (pfx, fun idx => cePrecProg (idx "ce_unpair") (idx "ce_pairNum") (idx (pfx ++ "L")) (idx (pfx ++ "R"))) ::
      (compileCodeProcs (pfx ++ "L") cf ++ compileCodeProcs (pfx ++ "R") cg)
  | .rfind' cf =>
    (pfx, fun idx => ceRfindProg (idx "ce_unpair") (idx "ce_pairNum") (idx (pfx ++ "L"))) ::
      compileCodeProcs (pfx ++ "L") cf

theorem compileCodeProcs_noRand (pfx : String) (c : Code) :
    (WordRAM.Module.mk (compileCodeProcs pfx c)).NoRand := by
  induction c generalizing pfx with
  | zero => intro q hq idx; simp [compileCodeProcs] at hq; subst hq; wram_no_rand
  | succ => intro q hq idx; simp [compileCodeProcs] at hq; subst hq; wram_no_rand
  | left => intro q hq idx; simp [compileCodeProcs] at hq; subst hq; wram_no_rand
  | right => intro q hq idx; simp [compileCodeProcs] at hq; subst hq; wram_no_rand
  | pair cf cg ihf ihg =>
    intro q hq idx
    simp only [compileCodeProcs, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hL | hR
    · wram_no_rand
    · exact ihf (pfx ++ "L") q hL idx
    · exact ihg (pfx ++ "R") q hR idx
  | comp cf cg ihf ihg =>
    intro q hq idx
    simp only [compileCodeProcs, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hL | hR
    · wram_no_rand
    · exact ihf (pfx ++ "L") q hL idx
    · exact ihg (pfx ++ "R") q hR idx
  | prec cf cg ihf ihg =>
    intro q hq idx
    simp only [compileCodeProcs, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hL | hR
    · wram_no_rand
    · exact ihf (pfx ++ "L") q hL idx
    · exact ihg (pfx ++ "R") q hR idx
  | rfind' cf ihf =>
    intro q hq idx
    simp only [compileCodeProcs, List.mem_cons] at hq
    rcases hq with rfl | hL
    · wram_no_rand
    · exact ihf (pfx ++ "L") q hL idx

theorem compileCodeProcs_prefix (pfx : String) (c : Code) :
    ∀ s ∈ (compileCodeProcs pfx c).map Prod.fst, pfx.toList <+: s.toList := by
  induction c generalizing pfx with
  | zero | succ | left | right =>
    intro s hs; simp [compileCodeProcs] at hs; subst hs; exact List.prefix_rfl
  | pair cf cg ihf ihg | comp cf cg ihf ihg | prec cf cg ihf ihg =>
    intro s hs
    simp only [compileCodeProcs, List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hL | hR
    · exact List.prefix_rfl
    · have h1 := ihf (pfx ++ "L") s hL
      rw [String.toList_append] at h1
      exact List.IsPrefix.trans (List.prefix_append _ _) h1
    · have h1 := ihg (pfx ++ "R") s hR
      rw [String.toList_append] at h1
      exact List.IsPrefix.trans (List.prefix_append _ _) h1
  | rfind' cf ihf =>
    intro s hs
    simp only [compileCodeProcs, List.map_cons, List.mem_cons] at hs
    rcases hs with rfl | hL
    · exact List.prefix_rfl
    · have h1 := ihf (pfx ++ "L") s hL
      rw [String.toList_append] at h1
      exact List.IsPrefix.trans (List.prefix_append _ _) h1

theorem compileCodeProcs_nodup (pfx : String) (c : Code) :
    ((compileCodeProcs pfx c).map Prod.fst).Nodup := by
  have hne_self : ∀ (p : String) {ch : Char} {s : String}, ((p ++ String.singleton ch).toList <+: s.toList) → p ≠ s := by
    intro p ch s h heq; subst heq
    have hlen := List.IsPrefix.length_le h
    simp at hlen
  have hdisj_LR : ∀ (p : String) {s₁ s₂ : String},
      (p ++ "L").toList <+: s₁.toList → (p ++ "R").toList <+: s₂.toList → s₁ ≠ s₂ := by
    intro p s₁ s₂ h1 h2 heq; subst heq
    rw [String.toList_append] at h1 h2
    obtain ⟨t₁, ht₁⟩ := h1
    obtain ⟨t₂, ht₂⟩ := h2
    have hEq := ht₁.trans ht₂.symm
    simp only [List.append_assoc] at hEq
    have hcons := List.append_cancel_left hEq
    simp only [String.toList] at hcons
    injection hcons with hLR
    exact absurd hLR (by decide)
  induction c generalizing pfx with
  | zero | succ | left | right => simp [compileCodeProcs]
  | pair cf cg ihf ihg | comp cf cg ihf ihg | prec cf cg ihf ihg =>
    simp only [compileCodeProcs, List.map_cons, List.map_append, List.nodup_cons, List.mem_append,
      List.nodup_append]
    refine ⟨?_, ihf (pfx ++ "L"), ihg (pfx ++ "R"), fun s₁ h1 s₂ h2 =>
      hdisj_LR pfx (compileCodeProcs_prefix (pfx ++ "L") cf s₁ h1) (compileCodeProcs_prefix (pfx ++ "R") cg s₂ h2)⟩
    rintro (hL | hR)
    · exact hne_self pfx (ch := 'L') (compileCodeProcs_prefix (pfx ++ "L") cf pfx hL) rfl
    · exact hne_self pfx (ch := 'R') (compileCodeProcs_prefix (pfx ++ "R") cg pfx hR) rfl
  | rfind' cf ihf =>
    simp only [compileCodeProcs, List.map_cons, List.nodup_cons]
    exact ⟨fun hL => hne_self pfx (ch := 'L') (compileCodeProcs_prefix (pfx ++ "L") cf pfx hL) rfl, ihf (pfx ++ "L")⟩

theorem compileCode_meets {w : ℕ} {prog : Program} {idx : String → ℕ} (pfx : String) (c : Code)
    (hP : (WordRAM.Module.mk (compileCodeProcs pfx c)).Placed prog idx)
    (hpair : Meets w prog (idx "ce_pairNum") ((cePairNumSpec w).withCost fun _ _ => 30))
    (hunp : Meets w prog (idx "ce_unpair") ((ceUnpairSpec w).withCost fun x _ =>
      55 * (x.2.2.2.1 - (bsqrt x.2.2.2.1 x.1).2) + 80)) :
    Meets w prog (idx pfx) ((codeEvalSpec w c).withCost fun x _ =>
      codeEvalCost c x.1 x.2.1 x.2.2.2.2.1) := by
  induction c generalizing pfx with
  | zero =>
    exact ceZero_meets (hP pfx (fun _ => ceZeroProg) (by simp [compileCodeProcs]))
  | succ =>
    exact ceSucc_meets (hP pfx (fun _ => ceSuccProg) (by simp [compileCodeProcs]))
  | left =>
    exact ceLeft_meets (hP pfx (fun idx => ceLeftProg (idx "ce_unpair")) (by simp [compileCodeProcs])) hunp
  | right =>
    exact ceRight_meets (hP pfx (fun idx => ceRightProg (idx "ce_unpair")) (by simp [compileCodeProcs])) hunp
  | pair cf cg ihf ihg =>
    have hPL : (WordRAM.Module.mk (compileCodeProcs (pfx ++ "L") cf)).Placed prog idx :=
      fun n b hq => hP n b (by simp [compileCodeProcs, hq])
    have hPR : (WordRAM.Module.mk (compileCodeProcs (pfx ++ "R") cg)).Placed prog idx :=
      fun n b hq => hP n b (by simp [compileCodeProcs, hq])
    exact cePair_meets
      (hP pfx (fun idx => cePairProg (idx "ce_pairNum") (idx (pfx ++ "L")) (idx (pfx ++ "R")))
        (by simp [compileCodeProcs]))
      hpair (ihf (pfx ++ "L") hPL) (ihg (pfx ++ "R") hPR)
  | comp cf cg ihf ihg =>
    have hPL : (WordRAM.Module.mk (compileCodeProcs (pfx ++ "L") cf)).Placed prog idx :=
      fun n b hq => hP n b (by simp [compileCodeProcs, hq])
    have hPR : (WordRAM.Module.mk (compileCodeProcs (pfx ++ "R") cg)).Placed prog idx :=
      fun n b hq => hP n b (by simp [compileCodeProcs, hq])
    exact ceComp_meets
      (hP pfx (fun idx => ceCompProg (idx (pfx ++ "L")) (idx (pfx ++ "R"))) (by simp [compileCodeProcs]))
      (ihf (pfx ++ "L") hPL) (ihg (pfx ++ "R") hPR)
  | prec cf cg ihf ihg =>
    have hPL : (WordRAM.Module.mk (compileCodeProcs (pfx ++ "L") cf)).Placed prog idx :=
      fun n b hq => hP n b (by simp [compileCodeProcs, hq])
    have hPR : (WordRAM.Module.mk (compileCodeProcs (pfx ++ "R") cg)).Placed prog idx :=
      fun n b hq => hP n b (by simp [compileCodeProcs, hq])
    exact cePrec_meets
      (hP pfx (fun idx => cePrecProg (idx "ce_unpair") (idx "ce_pairNum") (idx (pfx ++ "L")) (idx (pfx ++ "R")))
        (by simp [compileCodeProcs]))
      hunp hpair (ihf (pfx ++ "L") hPL) (ihg (pfx ++ "R") hPR)
  | rfind' cf ihf =>
    have hPL : (WordRAM.Module.mk (compileCodeProcs (pfx ++ "L") cf)).Placed prog idx :=
      fun n b hq => hP n b (by simp [compileCodeProcs, hq])
    exact ceRfind_meets
      (hP pfx (fun idx => ceRfindProg (idx "ce_unpair") (idx "ce_pairNum") (idx (pfx ++ "L")))
        (by simp [compileCodeProcs]))
      hunp hpair (ihf (pfx ++ "L") hPL)


end MinorDecomp
