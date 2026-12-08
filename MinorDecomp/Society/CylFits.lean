module

public import MinorDecomp.Drivers.Contracts
public import MinorDecomp.Lean.Contract
public import MinorDecomp.Folio.Contract
public import MinorDecomp.Rim.Theorem91
public import MinorDecomp.Society.CylCompactLift
public import MinorDecomp.Society.LiftAlgo
public import MinorDecomp.Society.DiskMain
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.1 (`Cylinder`) — Budget, threshold, polynomial bound, and threshold tester (`cylFits`)

This file defines the `AlmostLinear` time/space budget `cylBudget`, the computable threshold
`cylThreshold`, the fixed polynomial degree `cylPolyDeg`, and the capped-evaluation threshold tester
`cylFits` for **Lemma 8.1 (`Cylinder`)** of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

* Parameters for exclusion order `u ≥ 4`:
  - `cylK u = 6 * u + 16` (linked-bag order `k`),
  - `cylD u = 3 * u + 7` (depth parameter passed to `FindRim`),
  - `cylM m_rm u = compactOrderBound m_rm (cylK u)` (replacement-order bound `M`),
  - `cylB m_rm u = 3 * (2 * cylK u - 2 + cylM m_rm u)` (small-boundary bag-order bound `b` passed to `FindRim`).
* `rimBudgetRange`: supremum of `T_rim (cylD u, cylB m_rm u) n` over `n ∈ [N, 8 * M^2 * N]`,
  covering `FindRim` on the padded clique torso `(padLoops T Ω_T pad, Ω_T)` whose size lies in
  `[G.size, 8 * M^2 * G.size]`.
* `cylBudget`: unified `AlmostLinear` time and space budget covering both the hit branch (`Disk` +
  `cylDistinguish`) and every stage of the miss branch (`LinkedBag`, `cylRelabelSoc`,
  `computeOrderBoundSq`, `cylCompactOnRelab`, `Disk`, `cylTorsoBuild`, `cylEmitPadSociety`,
  `FindRim`, `cylBuildExteriorRendition`, and two `Lift` + `relabelRenditionWram` stages).
* `cylFits`: deterministic word-RAM threshold tester meeting `thresholdFitsSpec w cylThreshold
  cylFitsDeg cylFitsCost` with a fixed space exponent `cylFitsDeg` independent of `u` and `N`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Section 1: Parameters, `rimBudgetRange`, `cylBudget`, and `cylThreshold` -/

/-- Linked-bag order `k = 6 * u + 16` in Lemma 8.1 (`Cylinder`). -/
def cylK (u : ℕ) : ℕ := 6 * u + 16

/-- Depth bound `d = 3 * u + 7` passed to `FindRim` in Lemma 8.1 (`Cylinder`). -/
def cylD (u : ℕ) : ℕ := 3 * u + 7

/-- Replacement-order bound `M = compactOrderBound m_rm (6 * u + 16)`. -/
def cylM (m_rm : ℕ → ℕ) (u : ℕ) : ℕ := compactOrderBound m_rm (cylK u)

/-- Small-boundary bag-order bound `b = 3 * (2 * k - 2 + M)` passed to `FindRim`. -/
def cylB (m_rm : ℕ → ℕ) (u : ℕ) : ℕ := 3 * (2 * cylK u - 2 + cylM m_rm u)

/-- Supremum of `FindRim`'s budget over the padded-torso size range `[N, 8 * M^2 * N]`. -/
def rimBudgetRange (T_rim : ℕ × ℕ → ℕ → ℕ) (m_rm : ℕ → ℕ) (u N : ℕ) : ℕ :=
  let M := cylM m_rm u
  (Finset.Icc N (8 * M * M * N)).sup fun n => T_rim (cylD u, cylB m_rm u) n

/-- Lift multiplier constant for Lemma 8.1's two `Lift` calls and exterior rendition stages. -/
def cylLiftMult (C_disk k : ℕ) : ℕ :=
  2000000 * (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1)

/-- Unified `AlmostLinear` time and space budget for Lemma 8.1 (`Cylinder`). -/
noncomputable def cylBudget (C_lean : ℕ → ℕ) (C'_lean C_disk : ℕ)
    (m_rm T_m : ℕ → ℕ) (T_rm T_rim : ℕ × ℕ → ℕ → ℕ) (u N : ℕ) : ℕ :=
  let k := cylK u
  let M := cylM m_rm u
  let tLb := linkedBagTimeConst C_lean C'_lean k
  let L := cylLiftMult C_disk k
  2 * (tLb * (N + 1) +
    sumBoundCost T_m k +
    cylCompactOnRelabBudget m_rm T_rm k N +
    L * (rimBudgetRange T_rim m_rm u N + (M * M + 1) * (N + 1)))

/-- Computable threshold `θ_cyl u` for Lemma 8.1 (`Cylinder`). -/
def cylThreshold (θ_lean : ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ) (m_rm : ℕ → ℕ)
    (θ_rim : ℕ × ℕ → ℕ) (u : ℕ) : ℕ :=
  let k := cylK u
  max (2 * k)
    (max (θ_lean k)
      (max ((Finset.range (2 * k)).sup fun a => θ_rm (a, 0))
        (θ_rim (cylD u, cylB m_rm u))))

/-- Fixed polynomial degree `d_cyl` such that `cylThreshold u ≤ N → cylBudget u N ≤ (N + 2) ^ d_cyl`. -/
def cylPolyDeg (d_lean dSpace_rm e_rim C_disk : ℕ) : ℕ :=
  let eC := Nat.log 2 (2000000 * (12000 * C_disk + 7000) * (12000 * C_disk + 7000) + 1) + 4
  let eRim := (2 * dSpace_rm + 6) * e_rim
  max (d_lean + 6) (max (2 * dSpace_rm + 7) (eC + 3 + max eRim (2 * dSpace_rm + 4))) + 4

/-- Fixed space exponent for `cylFits`. -/
def cylFitsDeg (dFits_lean dFits_rm dFits_rim dSpace_rm : ℕ) : ℕ :=
  max (2 * dFits_lean + 3)
    (max (2 * dFits_rm + 5)
      (max (dSpace_rm + 4) ((dSpace_rm + 7) * (dFits_rim + 1) + 1))) + 5

/-- Almost-linear and polynomial-in-`(u, N)` time bound for `cylFits`.
Guards the `sumBoundCost` and `T_frim` tail calls by the early-exit checks that precede them. -/
def cylFitsCost (θ_rm : ℕ × ℕ → ℕ) (T_m : ℕ → ℕ) (T_fl : ℕ → ℕ → ℕ)
    (T_frm T_frim : ℕ × ℕ → ℕ → ℕ) (m_rm : ℕ → ℕ) (u N : ℕ) : ℕ :=
  let k := cylK u
  T_fl k N +
  ((List.range (2 * k)).map fun a => T_frm (a, 0) N).sum +
  (if 2 * k ≤ N ∧ (Finset.range (2 * k)).sup (fun a => θ_rm (a, 0)) ≤ N then
    sumBoundCost T_m k + T_frim (cylD u, cylB m_rm u) N
   else 0) +
  300 * k + 600

theorem le_rimBudgetRange {T_rim : ℕ × ℕ → ℕ → ℕ} {m_rm : ℕ → ℕ} {u N sz : ℕ}
    (hlo : N ≤ sz) (hhi : sz ≤ 8 * cylM m_rm u * cylM m_rm u * N) :
    T_rim (cylD u, cylB m_rm u) sz ≤ rimBudgetRange T_rim m_rm u N :=
  Finset.le_sup (f := fun n => T_rim (cylD u, cylB m_rm u) n) (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)

/-! ## Section 2: Computability and `AlmostLinear` proofs -/

theorem computable_cylK : Computable cylK :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 6) Computable.id) (Computable.const 16)

theorem computable_cylD : Computable cylD :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 3) Computable.id) (Computable.const 7)

theorem computable_cylM {m_rm : ℕ → ℕ} (hm : Computable m_rm) :
    Computable (cylM m_rm) :=
  (computable_compactOrderBound hm).comp computable_cylK

theorem computable_cylB {m_rm : ℕ → ℕ} (hm : Computable m_rm) :
    Computable (cylB m_rm) := by
  unfold cylB
  have h2k : Computable (fun u => 2 * cylK u) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) computable_cylK
  have hsub : Computable (fun u => 2 * cylK u - 2) :=
    Primrec.nat_sub.to_comp.comp h2k (Computable.const 2)
  exact Primrec.nat_mul.to_comp.comp (Computable.const 3)
    (Primrec.nat_add.to_comp.comp hsub (computable_cylM hm))

theorem computable_cylLiftMult (C_disk : ℕ) : Computable (cylLiftMult C_disk) := by
  unfold cylLiftMult
  have h1 := Primrec.nat_add.to_comp.comp (computable_liftTimeConst C_disk) (Computable.const 1)
  have h2 := Primrec.nat_mul.to_comp.comp (Computable.const 2000000) h1
  exact Primrec.nat_mul.to_comp.comp h2 (Computable.const (liftTimeConst C_disk 3 + 1))

private lemma computable_range_sup1 {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun r : ℕ => (Finset.range r).sup f) := by
  have hnat := Computable.nat_rec (f := fun r : ℕ => r) (g := fun _ : ℕ => 0)
    (h := fun (_ : ℕ) (q : ℕ × ℕ) => max q.2 (f q.1))
    Computable.id (Computable.const 0)
    (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.snd)))
  have heq : (fun r : ℕ => (Finset.range r).sup f) =
      fun r : ℕ => Nat.rec 0 (fun a acc => max acc (f a)) r := by
    funext r
    induction r with
    | zero => simp
    | succ n ih =>
      simp only [Finset.range_add_one, Finset.sup_insert] at ih ⊢
      rw [ih, max_comm]
  rw [heq]; exact hnat

private lemma computable_range_sum2 {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    Computable₂ (fun r j : ℕ => ((List.range r).map fun a => f a j).sum) := by
  have hnat := Computable.nat_rec (f := fun p : ℕ × ℕ => p.1) (g := fun _ : ℕ × ℕ => 0)
    (h := fun (p : ℕ × ℕ) (q : ℕ × ℕ) => q.2 + f q.1 p.2)
    Computable.fst (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst)))
  have heq : (fun p : ℕ × ℕ => ((List.range p.1).map fun a => f a p.2).sum) =
      fun p : ℕ × ℕ => Nat.rec 0 (fun a acc => acc + f a p.2) p.1 := by
    funext ⟨r, j⟩
    induction r with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih]
  show Computable (fun p : ℕ × ℕ => ((List.range p.1).map fun a => f a p.2).sum)
  rw [heq]; exact hnat

theorem computable_cylThreshold {θ_lean : ℕ → ℕ} {θ_rm : ℕ × ℕ → ℕ} {m_rm : ℕ → ℕ}
    {θ_rim : ℕ × ℕ → ℕ}
    (hθl : Computable θ_lean) (hθrm : Computable θ_rm)
    (hm : Computable m_rm) (hθrim : Computable θ_rim) :
    Computable (cylThreshold θ_lean θ_rm m_rm θ_rim) := by
  unfold cylThreshold
  have h2k : Computable (fun u => 2 * cylK u) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) computable_cylK
  have hrm0 : Computable (fun a => θ_rm (a, 0)) :=
    hθrm.comp (Computable.pair Computable.id (Computable.const 0))
  have hsup : Computable (fun u => (Finset.range (2 * cylK u)).sup fun a => θ_rm (a, 0)) :=
    (computable_range_sup1 hrm0).comp h2k
  have hrim : Computable (fun u => θ_rim (cylD u, cylB m_rm u)) :=
    hθrim.comp (Computable.pair computable_cylD (computable_cylB hm))
  exact Primrec.nat_max.to_comp.comp h2k
    (Primrec.nat_max.to_comp.comp (hθl.comp computable_cylK)
      (Primrec.nat_max.to_comp.comp hsup hrim))

theorem almostLinear_rimBudgetRange {T_rim : ℕ × ℕ → ℕ → ℕ} {m_rm : ℕ → ℕ}
    (hT : AlmostLinear T_rim) (hm : Computable m_rm) :
    AlmostLinear (rimBudgetRange T_rim m_rm) := by
  obtain ⟨C, hC, hb⟩ := hT
  have hdb : Computable (fun u => (cylD u, cylB m_rm u)) :=
    Computable.pair computable_cylD (computable_cylB hm)
  have hK : Computable (fun u => 8 * cylM m_rm u * cylM m_rm u) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 8) (computable_cylM hm))
      (computable_cylM hm)
  have hK2 : Computable (fun u => (8 * cylM m_rm u * cylM m_rm u) * (8 * cylM m_rm u * cylM m_rm u)) :=
    Primrec.nat_mul.to_comp.comp hK hK
  refine ⟨fun u j => C (cylD u, cylB m_rm u) j * ((8 * cylM m_rm u * cylM m_rm u) * (8 * cylM m_rm u * cylM m_rm u)),
    Primrec.nat_mul.to_comp.comp (hC.comp (hdb.comp Computable.fst) Computable.snd)
      (hK2.comp Computable.fst),
    fun u N j => ?_⟩
  wr_set K := 8 * cylM m_rm u * cylM m_rm u
  have hM3 : 3 ≤ cylM m_rm u := three_le_compactOrderBound m_rm (cylK u)
  have hK1 : 1 ≤ K := by dsimp only [K]; wr_nlinarith
  have hne : (Finset.Icc N (K * N)).Nonempty :=
    ⟨N, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_mul_of_pos_left N (by wr_omega)⟩⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_mem_eq_sup (Finset.Icc N (K * N)) hne
    (fun n => T_rim (cylD u, cylB m_rm u) n)
  unfold rimBudgetRange
  change (((Finset.Icc N (K * N)).sup fun n => T_rim (cylD u, cylB m_rm u) n : ℕ) : ℝ) ≤ _
  rw [hmax]
  have hn_le : n ≤ K * N := (Finset.mem_Icc.mp hn).2
  have hbase : ((n : ℝ) + 2) ≤ (K : ℝ) * ((N : ℝ) + 2) := by
    have h1 : n + 2 ≤ K * (N + 2) := by
      have : 2 ≤ 2 * K := by wr_omega
      wr_nlinarith
    exact_mod_cast h1
  have hexp_pos : (0 : ℝ) ≤ 1 + 1 / ((j : ℝ) + 1) := by positivity
  have hexp_le : (1 : ℝ) + 1 / ((j : ℝ) + 1) ≤ 2 := by
    have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; wr_linarith [Nat.cast_nonneg (α := ℝ) j]
    wr_linarith
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hK_rpow : (K : ℝ) ^ (1 + 1 / ((j : ℝ) + 1)) ≤ (K : ℝ) * (K : ℝ) := by
    calc (K : ℝ) ^ (1 + 1 / ((j : ℝ) + 1))
        ≤ (K : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1R hexp_le
      _ = (K : ℝ) * (K : ℝ) := by rw [Real.rpow_two, sq]
  have hpow : ((n : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) ≤
      ((K : ℝ) * (K : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) := by
    calc ((n : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1))
        ≤ ((K : ℝ) * ((N : ℝ) + 2)) ^ (1 + 1 / ((j : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) hbase hexp_pos
      _ = (K : ℝ) ^ (1 + 1 / ((j : ℝ) + 1)) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ ((K : ℝ) * (K : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hK_rpow (by positivity)
  have hstep := hb (cylD u, cylB m_rm u) n j
  push_cast
  calc (T_rim (cylD u, cylB m_rm u) n : ℝ)
      ≤ (C (cylD u, cylB m_rm u) j : ℝ) * ((n : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) := hstep
    _ ≤ (C (cylD u, cylB m_rm u) j : ℝ) * (((K : ℝ) * (K : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = ((C (cylD u, cylB m_rm u) j : ℝ) * ((K : ℝ) * (K : ℝ))) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) := by ring
    _ = _ := by dsimp only [K]; push_cast; ring

theorem almostLinear_cylBudget {C_lean : ℕ → ℕ} {C'_lean C_disk : ℕ}
    {m_rm T_m : ℕ → ℕ} {T_rm T_rim : ℕ × ℕ → ℕ → ℕ}
    (hCl : Computable C_lean) (hm : Computable m_rm) (hTm : Computable T_m)
    (hTrm : AlmostLinear T_rm) (hTrim : AlmostLinear T_rim) :
    AlmostLinear (cylBudget C_lean C'_lean C_disk m_rm T_m T_rm T_rim) := by
  have htLb : Computable (fun u => linkedBagTimeConst C_lean C'_lean (cylK u)) :=
    (computable_linkedBagTimeConst hCl C'_lean).comp computable_cylK
  have h1 : AlmostLinear (fun u N => linkedBagTimeConst C_lean C'_lean (cylK u) * (N + 1)) :=
    AlmostLinear.of_le (fun u N => by rw [Nat.mul_add, Nat.mul_one]) (AlmostLinear.linear htLb htLb)
  have h2 : AlmostLinear (fun u _ => sumBoundCost T_m (cylK u)) :=
    AlmostLinear.of_computable_const ((computable_sumBoundCost hTm).comp computable_cylK)
  have h3 : AlmostLinear (fun u N => cylCompactOnRelabBudget m_rm T_rm (cylK u) N) :=
    (cylCompactOnRelabBudget_almostLinear hm hTrm).comp_param computable_cylK
  have hM2 : Computable (fun u => cylM m_rm u * cylM m_rm u + 1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (computable_cylM hm) (computable_cylM hm))
      (Computable.const 1)
  have h4b : AlmostLinear (fun u N => (cylM m_rm u * cylM m_rm u + 1) * (N + 1)) :=
    AlmostLinear.of_le (fun u N => by rw [Nat.mul_add, Nat.mul_one]) (AlmostLinear.linear hM2 hM2)
  have h4 : AlmostLinear (fun u N => cylLiftMult C_disk (cylK u) *
      (rimBudgetRange T_rim m_rm u N + (cylM m_rm u * cylM m_rm u + 1) * (N + 1))) :=
    AlmostLinear.mul_left ((computable_cylLiftMult C_disk).comp computable_cylK)
      (AlmostLinear.add (almostLinear_rimBudgetRange hTrim hm) h4b)
  exact AlmostLinear.const_mul 2 (AlmostLinear.add (AlmostLinear.add (AlmostLinear.add h1 h2) h3) h4)

theorem almostLinear_cylFitsCost {θ_rm : ℕ × ℕ → ℕ} {T_m : ℕ → ℕ} {T_fl : ℕ → ℕ → ℕ}
    {T_frm T_frim : ℕ × ℕ → ℕ → ℕ} {m_rm : ℕ → ℕ}
    (hTm : Computable T_m) (hm : Computable m_rm)
    (hTfl : AlmostLinear T_fl) (hTfrm : AlmostLinear T_frm) (hTfrim : AlmostLinear T_frim) :
    AlmostLinear (cylFitsCost θ_rm T_m T_fl T_frm T_frim m_rm) := by
  have h1 : AlmostLinear (fun u N => T_fl (cylK u) N) :=
    hTfl.comp_param computable_cylK
  have h2 : AlmostLinear (fun u N => ((List.range (2 * cylK u)).map fun a => T_frm (a, 0) N).sum) := by
    obtain ⟨C, hC, hb⟩ := hTfrm
    have hC0 : Computable₂ (fun a j : ℕ => C (a, 0) j) :=
      hC.comp (Computable.pair Computable.fst (Computable.const 0)) Computable.snd
    have h2k : Computable (fun u => 2 * cylK u) :=
      Primrec.nat_mul.to_comp.comp (Computable.const 2) computable_cylK
    refine ⟨fun u j => ((List.range (2 * cylK u)).map fun a => C (a, 0) j).sum,
      (computable_range_sum2 hC0).comp (h2k.comp Computable.fst) Computable.snd, fun u N j => ?_⟩
    have hsum : ∀ r : ℕ, ((((List.range r).map fun a => T_frm (a, 0) N).sum : ℕ) : ℝ) ≤
        ((((List.range r).map fun a => C (a, 0) j).sum : ℕ) : ℝ) *
          ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) := by
      intro r
      induction r with
      | zero => simp
      | succ n ih =>
        simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Nat.cast_add]
        have ha := hb (n, 0) N j
        wr_linarith
    exact hsum (2 * cylK u)
  have h3 : AlmostLinear (fun u _ => sumBoundCost T_m (cylK u)) :=
    AlmostLinear.of_computable_const ((computable_sumBoundCost hTm).comp computable_cylK)
  have h4 : AlmostLinear (fun u N => T_frim (cylD u, cylB m_rm u) N) :=
    hTfrim.comp_param (Computable.pair computable_cylD (computable_cylB hm))
  have h5 : AlmostLinear (fun u _ => 300 * cylK u + 600) :=
    AlmostLinear.of_computable_const
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 300) computable_cylK)
        (Computable.const 600))
  refine AlmostLinear.of_le (fun u N => ?_)
    (AlmostLinear.add (AlmostLinear.add (AlmostLinear.add (AlmostLinear.add h1 h2) h3) h4) h5)
  unfold cylFitsCost; dsimp only; split_ifs <;> wr_omega

/-! ## Section 3: Polynomial bound on `cylBudget` above `cylThreshold` -/

private lemma nat_le_pow_add_two (c N : ℕ) : c ≤ (N + 2) ^ (Nat.log 2 c + 1) :=
  le_trans (le_of_lt (Nat.lt_pow_succ_log_self (by decide) c)) (Nat.pow_le_pow_left (by wr_omega) _)

private lemma sumBudget_poly_le {T_rm : ℕ × ℕ → ℕ → ℕ} {θ_rm : ℕ × ℕ → ℕ} {dSpace k N : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hrm : ∀ a d N', θ_rm (a, d) ≤ N' → ∀ n ≤ N', T_rm (a, d) n ≤ (N' + 2) ^ dSpace)
    (hθ : ∀ a < 2 * k, θ_rm (a, 0) ≤ N) :
    sumBudget (rmMaxBudget T_rm k) k N ≤ (N + 2) ^ (2 * dSpace + 1) := by
  have hN'_ge : N ≤ k * N := Nat.le_mul_of_pos_left N hk1
  have hmax : ∀ s ≤ k * N, rmMaxBudget T_rm k s ≤ (N + 2) ^ (2 * dSpace) := by
    intro s hs
    unfold rmMaxBudget
    refine Finset.sup_le fun a ha => ?_
    have ha' : a < 2 * k := Finset.mem_range.mp ha
    have h1 := hrm a 0 (k * N) (le_trans (hθ a ha') hN'_ge) s hs
    have h2 : k * N + 2 ≤ (N + 2) ^ 2 := by
      have : k * N ≤ N * N := Nat.mul_le_mul_right N hkN
      wr_nlinarith
    calc T_rm (a, 0) s ≤ (k * N + 2) ^ dSpace := h1
      _ ≤ ((N + 2) ^ 2) ^ dSpace := Nat.pow_le_pow_left h2 dSpace
      _ = (N + 2) ^ (2 * dSpace) := by rw [← Nat.pow_mul]
  unfold sumBudget
  apply csSup_le
  · exact ⟨0, ⟨[], by simp, by simp, by simp⟩⟩
  · rintro _ ⟨ns, hlen, hsum, rfl⟩
    have hlist : (ns.map (rmMaxBudget T_rm k)).sum ≤ ns.length * (N + 2) ^ (2 * dSpace) := by
      have hmem : ∀ s ∈ ns, rmMaxBudget T_rm k s ≤ (N + 2) ^ (2 * dSpace) := fun s hs =>
        hmax s (le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) s hs) hsum)
      clear hlen hsum
      induction ns with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hx := hmem x (by simp)
        have hxs := ih fun y hy => hmem y (by simp [hy])
        rw [Nat.add_mul, Nat.one_mul]; wr_omega
    calc (ns.map (rmMaxBudget T_rm k)).sum
        ≤ ns.length * (N + 2) ^ (2 * dSpace) := hlist
      _ ≤ (N + 2) * (N + 2) ^ (2 * dSpace) := Nat.mul_le_mul_right _ (by wr_omega)
      _ = (N + 2) ^ (2 * dSpace + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem cylBudget_poly_bound {C_lean : ℕ → ℕ} {C'_lean C_disk : ℕ}
    {m_rm T_m : ℕ → ℕ} {T_rm T_rim : ℕ × ℕ → ℕ → ℕ}
    {θ_lean : ℕ → ℕ} {θ_rm θ_rim : ℕ × ℕ → ℕ}
    {d_lean dSpace_rm e_rim : ℕ}
    (hLeanB : ∀ h N, 1 ≤ h → θ_lean h ≤ N → C_lean h * (N + 1) + C'_lean * (N + 1) ≤ (N + 2) ^ d_lean)
    (hRmB : ∀ a d N, θ_rm (a, d) ≤ N →
      (∀ n ≤ N, T_rm (a, d) n ≤ (N + 2) ^ dSpace_rm) ∧
      m_rm a ≤ (N + 2) ^ dSpace_rm ∧ T_m a ≤ (N + 2) ^ dSpace_rm)
    (hRimB : ∀ d b N, θ_rim (d, b) ≤ N → T_rim (d, b) N ≤ (N + 2) ^ e_rim)
    {u N : ℕ} (_hu : 4 ≤ u)
    (hθ : cylThreshold θ_lean θ_rm m_rm θ_rim u ≤ N) :
    cylBudget C_lean C'_lean C_disk m_rm T_m T_rm T_rim u N ≤
      (N + 2) ^ cylPolyDeg d_lean dSpace_rm e_rim C_disk := by
  wr_set k := cylK u
  wr_set M := cylM m_rm u
  have hk1 : 1 ≤ k := by dsimp only [k, cylK]; wr_omega
  have h2kN : 2 * k ≤ N := le_trans (le_max_left _ _) hθ
  have hkN : k ≤ N := by wr_omega
  have hN32 : 32 ≤ N := by dsimp only [k, cylK] at h2kN; wr_omega
  have hθl : θ_lean k ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hθ)
  have hθrm_sup : ((Finset.range (2 * k)).sup fun a => θ_rm (a, 0)) ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hθ))
  have hθrm : ∀ a < 2 * k, θ_rm (a, 0) ≤ N := fun a ha =>
    le_trans (Finset.le_sup (f := fun i => θ_rm (i, 0)) (Finset.mem_range.mpr ha)) hθrm_sup
  have hθrim : θ_rim (cylD u, cylB m_rm u) ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hθ))
  have hN2_ge1 : 1 ≤ N + 2 := by wr_omega
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (N + 2) ^ a ≤ (N + 2) ^ b := fun h =>
    Nat.pow_le_pow_right hN2_ge1 h
  -- 1. `tLb * (N + 1) ≤ (N + 2) ^ (d_lean + 6)`
  have hLeanN := hLeanB k N hk1 hθl
  have hCl_le : C_lean k ≤ (N + 2) ^ d_lean :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos N)) (le_trans (Nat.le_add_right _ _) hLeanN)
  have hC'_le : C'_lean ≤ (N + 2) ^ d_lean :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos N)) (le_trans (Nat.le_add_left _ _) hLeanN)
  have htLb_le : linkedBagTimeConst C_lean C'_lean k * (N + 1) ≤ (N + 2) ^ (d_lean + 6) := by
    have hpow1 : 1 ≤ (N + 2) ^ d_lean := Nat.one_le_pow _ _ hN2_ge1
    have hkk : k * k + k + 1 ≤ (N + 2) ^ 2 := by wr_nlinarith
    have hk1' : k + 1 ≤ (N + 2) ^ 2 := by wr_nlinarith
    have h1 : C_lean k * (k + 1) ≤ (N + 2) ^ d_lean * (N + 2) ^ 2 := Nat.mul_le_mul hCl_le hk1'
    have h2 : C'_lean * (k * k + k + 1) ≤ (N + 2) ^ d_lean * (N + 2) ^ 2 := Nat.mul_le_mul hC'_le hkk
    have h3 : k * k + 3 * k + 4 ≤ 4 * ((N + 2) ^ d_lean * (N + 2) ^ 2) := by
      have : k * k + 3 * k + 4 ≤ 4 * (N + 2) ^ 2 := by wr_nlinarith
      have hmul := Nat.mul_le_mul_right ((N + 2) ^ 2) hpow1
      wr_nlinarith
    have h4 : linkedBagTimeConst C_lean C'_lean k ≤ 1500 * ((N + 2) ^ d_lean * (N + 2) ^ 2) := by
      unfold linkedBagTimeConst
      have hpos : 1 ≤ (N + 2) ^ d_lean * (N + 2) ^ 2 := Nat.mul_pos hpow1 (Nat.pow_pos hN2_ge1)
      wr_nlinarith
    have h1500 : 1500 ≤ (N + 2) ^ 3 := by wr_nlinarith
    calc linkedBagTimeConst C_lean C'_lean k * (N + 1)
        ≤ (1500 * ((N + 2) ^ d_lean * (N + 2) ^ 2)) * (N + 2) := Nat.mul_le_mul h4 (by wr_omega)
      _ ≤ ((N + 2) ^ 3 * ((N + 2) ^ d_lean * (N + 2) ^ 2)) * (N + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1500)
      _ = (N + 2) ^ (d_lean + 6) := by ring
  -- 2. `M ≤ (N + 2) ^ (dSpace_rm + 1)` and `sumBoundCost T_m k ≤ (N + 2) ^ (dSpace_rm + 1)`
  have hM_le : M ≤ (N + 2) ^ (dSpace_rm + 1) := by
    unfold M cylM compactOrderBound
    have h3 : 3 ≤ (N + 2) ^ (dSpace_rm + 1) := le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) _)
    refine max_le h3 (Finset.sup_le fun a ha => ?_)
    exact le_trans (hRmB a 0 N (hθrm a (Finset.mem_range.mp ha))).2.1 (hpow_mono (by wr_omega))
  have hsb_le : sumBoundCost T_m k ≤ (N + 2) ^ (dSpace_rm + 1) := by
    unfold sumBoundCost
    have hsum : ∀ l : List ℕ, (∀ a ∈ l, a < 2 * k) → (l.map T_m).sum ≤ l.length * (N + 2) ^ dSpace_rm := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hx := (hRmB x 0 N (hθrm x (hl x (by simp)))).2.2
        have hxs := ih fun y hy => hl y (by simp [hy])
        rw [Nat.add_mul, Nat.one_mul]; wr_omega
    calc ((List.range (2 * k)).map T_m).sum
        ≤ (List.range (2 * k)).length * (N + 2) ^ dSpace_rm := hsum _ fun a ha => List.mem_range.mp ha
      _ ≤ (N + 2) * (N + 2) ^ dSpace_rm := by rw [List.length_range]; exact Nat.mul_le_mul_right _ (by wr_omega)
      _ = (N + 2) ^ (dSpace_rm + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  -- 3. `cylCompactOnRelabBudget ≤ (N + 2) ^ (2 * dSpace_rm + 7)`
  have hsumB_le : sumBudget (rmMaxBudget T_rm k) k N ≤ (N + 2) ^ (2 * dSpace_rm + 1) :=
    sumBudget_poly_le hk1 hkN (fun a d N' h => (hRmB a d N' h).1) hθrm
  have hM2_le : M * M ≤ (N + 2) ^ (2 * dSpace_rm + 2) := by
    calc M * M ≤ (N + 2) ^ (dSpace_rm + 1) * (N + 2) ^ (dSpace_rm + 1) := Nat.mul_le_mul hM_le hM_le
      _ = (N + 2) ^ (2 * dSpace_rm + 2) := by rw [← Nat.pow_add]; ring_nf
  have hcomp_le : cylCompactOnRelabBudget m_rm T_rm k N ≤ (N + 2) ^ (2 * dSpace_rm + 7) := by
    unfold cylCompactOnRelabBudget
    change sumBudget (rmMaxBudget T_rm k) k N +
      (800 * M * M + 700 * M + 200 * k * k + 900 * k + 4500) * (N + 1) ≤ _
    have hk2_le : k * k ≤ (N + 2) ^ (2 * dSpace_rm + 2) :=
      le_trans (by wr_nlinarith : k * k ≤ (N + 2) ^ 2) (hpow_mono (by wr_omega))
    have hM_le2 : M ≤ (N + 2) ^ (2 * dSpace_rm + 2) := le_trans hM_le (hpow_mono (by wr_omega))
    have hk_le2 : k ≤ (N + 2) ^ (2 * dSpace_rm + 2) := by
      have hk1' : k ≤ (N + 2) ^ 1 := by rw [pow_one]; wr_omega
      exact le_trans hk1' (hpow_mono (by wr_omega))
    have h4500 : 4500 ≤ 100 * (N + 2) ^ (2 * dSpace_rm + 2) := by
      have h45 : 45 ≤ (N + 2) ^ 2 := by
        have hsq : (N + 2) ^ 2 = (N + 2) * (N + 2) := by ring
        wr_nlinarith only [hsq, hN32]
      have h2 := hpow_mono (a := 2) (b := 2 * dSpace_rm + 2) (by wr_omega)
      wr_linarith only [h45, h2]
    have hlin_c : 800 * M * M + 700 * M + 200 * k * k + 900 * k + 4500 ≤
        2700 * (N + 2) ^ (2 * dSpace_rm + 2) := by
      wr_linarith only [hM2_le, hk2_le, hM_le2, hk_le2, h4500]
    have h2700 : 2700 ≤ (N + 2) ^ 3 := by
      have hcu : (N + 2) ^ 3 = (N + 2) * (N + 2) * (N + 2) := by ring
      wr_nlinarith only [hcu, hN32]
    have hlin_all : (800 * M * M + 700 * M + 200 * k * k + 900 * k + 4500) * (N + 1) ≤
        (N + 2) ^ (2 * dSpace_rm + 6) := by
      calc _ ≤ (2700 * (N + 2) ^ (2 * dSpace_rm + 2)) * (N + 2) := Nat.mul_le_mul hlin_c (by wr_omega)
        _ ≤ ((N + 2) ^ 3 * (N + 2) ^ (2 * dSpace_rm + 2)) * (N + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2700)
        _ = (N + 2) ^ (2 * dSpace_rm + 6) := by ring
    have hsumB_le' : sumBudget (rmMaxBudget T_rm k) k N ≤ (N + 2) ^ (2 * dSpace_rm + 6) :=
      le_trans hsumB_le (hpow_mono (by wr_omega))
    calc sumBudget (rmMaxBudget T_rm k) k N + _
        ≤ (N + 2) ^ (2 * dSpace_rm + 6) + (N + 2) ^ (2 * dSpace_rm + 6) := Nat.add_le_add hsumB_le' hlin_all
      _ = 2 * (N + 2) ^ (2 * dSpace_rm + 6) := by ring
      _ ≤ (N + 2) * (N + 2) ^ (2 * dSpace_rm + 6) := Nat.mul_le_mul_right _ (by wr_omega)
      _ = (N + 2) ^ (2 * dSpace_rm + 7) := by ring
  -- 4. `rimBudgetRange ≤ (N + 2) ^ ((2 * dSpace_rm + 6) * e_rim)`
  have hrim_le : rimBudgetRange T_rim m_rm u N ≤ (N + 2) ^ ((2 * dSpace_rm + 6) * e_rim) := by
    unfold rimBudgetRange
    refine Finset.sup_le fun n hn => ?_
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    have h1 := hRimB (cylD u) (cylB m_rm u) n (le_trans hθrim hn_lo)
    have h8 : 8 ≤ (N + 2) ^ 2 := by
      have hsq : (N + 2) ^ 2 = (N + 2) * (N + 2) := by ring
      wr_nlinarith only [hsq, hN32]
    have hbase : n + 2 ≤ (N + 2) ^ (2 * dSpace_rm + 6) := by
      have hmn : 8 * M * M * N ≤ (N + 2) ^ 2 * (N + 2) ^ (2 * dSpace_rm + 2) * (N + 2) := by
        have hm1 : 8 * (M * M) ≤ (N + 2) ^ 2 * (N + 2) ^ (2 * dSpace_rm + 2) := Nat.mul_le_mul h8 hM2_le
        have hm2 := Nat.mul_le_mul hm1 (show N ≤ N + 2 by wr_omega)
        simpa [Nat.mul_assoc] using hm2
      have hpow1 : (N + 2) ^ 2 * (N + 2) ^ (2 * dSpace_rm + 2) * (N + 2) = (N + 2) ^ (2 * dSpace_rm + 5) := by ring
      have h2le : 2 ≤ (N + 2) ^ (2 * dSpace_rm + 5) :=
        le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) _)
      have hn_hi' : n ≤ 8 * M * M * N := hn_hi
      calc n + 2 ≤ 8 * M * M * N + 2 := by wr_omega
        _ ≤ (N + 2) ^ (2 * dSpace_rm + 5) + (N + 2) ^ (2 * dSpace_rm + 5) := by wr_omega
        _ = 2 * (N + 2) ^ (2 * dSpace_rm + 5) := by ring
        _ ≤ (N + 2) * (N + 2) ^ (2 * dSpace_rm + 5) := Nat.mul_le_mul_right _ (by wr_omega)
        _ = (N + 2) ^ (2 * dSpace_rm + 6) := by ring
    calc T_rim (cylD u, cylB m_rm u) n ≤ (n + 2) ^ e_rim := h1
      _ ≤ ((N + 2) ^ (2 * dSpace_rm + 6)) ^ e_rim := Nat.pow_le_pow_left hbase e_rim
      _ = (N + 2) ^ ((2 * dSpace_rm + 6) * e_rim) := by rw [← Nat.pow_mul]
  -- 5. `cylLiftMult C_disk k ≤ (N + 2) ^ (eC + 2)`
  wr_set C0 := 2000000 * (12000 * C_disk + 7000) * (12000 * C_disk + 7000) + 1
  wr_set eC := Nat.log 2 C0 + 4
  have hL_le : cylLiftMult C_disk k ≤ (N + 2) ^ (eC + 2) := by
    have hlt1 : liftTimeConst C_disk k + 1 ≤ (12000 * C_disk + 7000) * (N + 2) := by
      unfold liftTimeConst; wr_nlinarith only [hkN, hN32]
    have hlt3 : liftTimeConst C_disk 3 + 1 ≤ 12000 * C_disk + 7000 := by
      unfold liftTimeConst; wr_omega
    have hL0 : cylLiftMult C_disk k ≤ C0 * (N + 2) := by
      have h1 : (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1) ≤
          ((12000 * C_disk + 7000) * (N + 2)) * (12000 * C_disk + 7000) := Nat.mul_le_mul hlt1 hlt3
      have h2 := Nat.mul_le_mul_left 2000000 h1
      calc cylLiftMult C_disk k
          = 2000000 * ((liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1)) := by unfold cylLiftMult; ring
        _ ≤ 2000000 * (((12000 * C_disk + 7000) * (N + 2)) * (12000 * C_disk + 7000)) := h2
        _ = (2000000 * (12000 * C_disk + 7000) * (12000 * C_disk + 7000)) * (N + 2) := by ring
        _ ≤ C0 * (N + 2) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hC0 : C0 ≤ (N + 2) ^ (Nat.log 2 C0 + 1) := nat_le_pow_add_two C0 N
    calc cylLiftMult C_disk k ≤ C0 * (N + 2) := hL0
      _ ≤ (N + 2) ^ (Nat.log 2 C0 + 1) * (N + 2) := Nat.mul_le_mul_right _ hC0
      _ = (N + 2) ^ (Nat.log 2 C0 + 2) := by ring
      _ ≤ (N + 2) ^ (eC + 2) := hpow_mono (by dsimp only [eC]; wr_omega)
  -- 6. `(M * M + 1) * (N + 1) ≤ (N + 2) ^ (2 * dSpace_rm + 4)`
  have hM2N_le : (M * M + 1) * (N + 1) ≤ (N + 2) ^ (2 * dSpace_rm + 4) := by
    have h1 : 1 ≤ (N + 2) ^ (2 * dSpace_rm + 2) := Nat.one_le_pow _ _ hN2_ge1
    calc (M * M + 1) * (N + 1)
        ≤ (2 * (N + 2) ^ (2 * dSpace_rm + 2)) * (N + 2) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      _ ≤ ((N + 2) * (N + 2) ^ (2 * dSpace_rm + 2)) * (N + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by wr_omega))
      _ = (N + 2) ^ (2 * dSpace_rm + 4) := by ring
  -- 7. Combine all 4 terms
  wr_set eRim := (2 * dSpace_rm + 6) * e_rim
  wr_set E := max (d_lean + 6) (max (2 * dSpace_rm + 7) (eC + 3 + max eRim (2 * dSpace_rm + 4)))
  have hterm4 : cylLiftMult C_disk k * (rimBudgetRange T_rim m_rm u N + (M * M + 1) * (N + 1)) ≤
      (N + 2) ^ (eC + 3 + max eRim (2 * dSpace_rm + 4)) := by
    have ha : rimBudgetRange T_rim m_rm u N ≤ (N + 2) ^ max eRim (2 * dSpace_rm + 4) :=
      le_trans hrim_le (hpow_mono (le_max_left _ _))
    have hb : (M * M + 1) * (N + 1) ≤ (N + 2) ^ max eRim (2 * dSpace_rm + 4) :=
      le_trans hM2N_le (hpow_mono (le_max_right _ _))
    have hsum : rimBudgetRange T_rim m_rm u N + (M * M + 1) * (N + 1) ≤
        (N + 2) ^ (max eRim (2 * dSpace_rm + 4) + 1) := by
      calc _ ≤ 2 * (N + 2) ^ max eRim (2 * dSpace_rm + 4) := by wr_omega
        _ ≤ (N + 2) * (N + 2) ^ max eRim (2 * dSpace_rm + 4) := Nat.mul_le_mul_right _ (by wr_omega)
        _ = (N + 2) ^ (max eRim (2 * dSpace_rm + 4) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    calc _ ≤ (N + 2) ^ (eC + 2) * (N + 2) ^ (max eRim (2 * dSpace_rm + 4) + 1) :=
          Nat.mul_le_mul hL_le hsum
      _ = (N + 2) ^ (eC + 3 + max eRim (2 * dSpace_rm + 4)) := by rw [← Nat.pow_add]; ring_nf
  have hT1 : linkedBagTimeConst C_lean C'_lean k * (N + 1) ≤ (N + 2) ^ E :=
    le_trans htLb_le (hpow_mono (le_max_left _ _))
  have hT2 : sumBoundCost T_m k ≤ (N + 2) ^ E :=
    le_trans hsb_le (hpow_mono (le_trans (by wr_omega) (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hT3 : cylCompactOnRelabBudget m_rm T_rm k N ≤ (N + 2) ^ E :=
    le_trans hcomp_le (hpow_mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hT4 : cylLiftMult C_disk k * (rimBudgetRange T_rim m_rm u N + (M * M + 1) * (N + 1)) ≤ (N + 2) ^ E :=
    le_trans hterm4 (hpow_mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hdeg : cylPolyDeg d_lean dSpace_rm e_rim C_disk = E + 4 := rfl
  rw [hdeg]
  unfold cylBudget
  change 2 * (linkedBagTimeConst C_lean C'_lean k * (N + 1) + sumBoundCost T_m k +
    cylCompactOnRelabBudget m_rm T_rm k N +
    cylLiftMult C_disk k * (rimBudgetRange T_rim m_rm u N + (M * M + 1) * (N + 1))) ≤ _
  have h8le : 8 ≤ (N + 2) ^ 4 := by
    have h4 : 2 ^ 4 ≤ (N + 2) ^ 4 := Nat.pow_le_pow_left (by wr_omega) 4
    wr_omega
  calc _ ≤ 8 * (N + 2) ^ E := by wr_omega
    _ ≤ (N + 2) ^ 4 * (N + 2) ^ E := Nat.mul_le_mul_right _ h8le
    _ = (N + 2) ^ (E + 4) := by rw [← Nat.pow_add]; ring_nf

/-! ## Section 4: Word-RAM threshold tester `cylFits` -/

/-- Remaining `RootedMinor` fits-tester cost over `a, …, 2 * k - 1`. -/
def remRmFitsCost (T_frm : ℕ × ℕ → ℕ → ℕ) (k N a : ℕ) : ℕ :=
  (((List.range (2 * k)).drop a).map fun i => T_frm (i, 0) N).sum

private lemma remRmFitsCost_zero (T_frm : ℕ × ℕ → ℕ → ℕ) (k N : ℕ) :
    remRmFitsCost T_frm k N 0 = ((List.range (2 * k)).map fun i => T_frm (i, 0) N).sum := by
  simp [remRmFitsCost]

private lemma remRmFitsCost_succ (T_frm : ℕ × ℕ → ℕ → ℕ) {k N a : ℕ} (ha : a < 2 * k) :
    remRmFitsCost T_frm k N a = T_frm (a, 0) N + remRmFitsCost T_frm k N (a + 1) := by
  unfold remRmFitsCost
  have hdrop : (List.range (2 * k)).drop a = a :: (List.range (2 * k)).drop (a + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [ha]), List.getElem_range]
  rw [hdrop, List.map_cons, List.sum_cons]

/-- Helper 1 for `cylFits`: test `∀ a < 2 * k, θ_rm (a, 0) ≤ N` by calling `rmFitsP(a, 0, N, cur)`.
Writes `1` at `hp` if all pass, `0` otherwise, collapses `[hp + 1, cur)` to `Assn.block`, and
returns `cur`. -/
wram_def cylFitsRmLoop (rmFitsP : ℕ) (k, N, hp) {
  lim := k + k
  ok := 1
  cur := hp + 1
  a := 0
  while a < lim {
    if ok == 1 {
      nxt := rmFitsP(a, 0, N, cur)
      r := mem[cur]
      if r == 0 {
        ok := 0
      }
      cur := nxt
    }
    a := a + 1
  }
  mem[hp] := ok
  return cur
}

def cylFitsRmLoopSpec (w : ℕ) (θ_rm : ℕ × ℕ → ℕ) (dFits_rm : ℕ) (T_frm : ℕ × ℕ → ℕ → ℕ) :
    Spec (ℕ × ℕ × ℕ) where
  pre := fun (k, N, r) args => ⨆ hp : ℕ,
    let sp := 1 + 2 * k * fitsSpace2 dFits_rm (2 * k) 0 N
    ⌜args = [k, N, hp] ∧ 2 * k < 2 ^ w ∧ 1 < 2 ^ w ∧ hp + sp + r < 2 ^ w⌝ *
    Assn.free hp (sp + r) *
    $ ((((List.range (2 * k)).map fun a => T_frm (a, 0) N).sum + 100 * k + 80 : ℕ) : ℤ)
  post := fun (k, N, r) args v => ⨆ hp : ℕ,
    let sp := 1 + 2 * k * fitsSpace2 dFits_rm (2 * k) 0 N
    ⌜args = [k, N, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + sp⌝ *
    (hp ↦ (if (Finset.range (2 * k)).sup (fun a => θ_rm (a, 0)) ≤ N then 1 else 0)) *
    Assn.block (hp + 1) (v - (hp + 1)) *
    Assn.free v r

private lemma fitsSpace2_mono_a {dFits a₁ a₂ d N : ℕ} (h : a₁ ≤ a₂) :
    fitsSpace2 dFits a₁ d N ≤ fitsSpace2 dFits a₂ d N :=
  Nat.pow_le_pow_left (by wr_omega) _

theorem cylFitsRmLoop_meets {w : ℕ} {θ_rm : ℕ × ℕ → ℕ} {dFits_rm : ℕ} {T_frm : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {f rmFitsP : ℕ}
    (hp_proc : p.procs[f]? = some (cylFitsRmLoop rmFitsP))
    (hrm : Meets w p rmFitsP (thresholdFitsSpec2 w θ_rm dFits_rm T_frm)) :
    Meets w p f (cylFitsRmLoopSpec w θ_rm dFits_rm T_frm) := by
  sep_enter ⟨k, N, r⟩ with h2kW hw1 hfit
  wr_set F := fitsSpace2 dFits_rm (2 * k) 0 N
  have hsp_split : (1 + 2 * k * F) + r = 1 + (2 * k * F + r) := by ring
  sep_apply (congrArg (Assn.free hp) hsp_split)
  sep_apply free_split hp 1 (2 * k * F + r)
  sep_apply (show Assn.free hp 1 = (hp ↦ 0) by simp [Assn.free, Assn.list])
  sep_apply (show Assn.free (hp + 1) (2 * k * F + r) =
      Assn.block (hp + 1) ((hp + 1) - (hp + 1)) * Assn.free (hp + 1) ((2 * k - 0) * F + r) by simp)
  sep_run -- lim, ok, cur, a
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ) =>
    (⟨[k, N, hp, k + k,
        if (Finset.range st.1).sup (fun i => θ_rm (i, 0)) ≤ N then 1 else 0,
        st.2.1, st.1, st.2.2.1, st.2.2.2],
      st.1 ≤ 2 * k ∧ hp + 1 ≤ st.2.1 ∧ st.2.1 ≤ hp + 1 + st.1 * F,
      remRmFitsCost T_frm k N st.1 + 50 * (2 * k - st.1) + 30,
      [(hp ↦ 0),
       Assn.block (hp + 1) (st.2.1 - (hp + 1)),
       Assn.free st.2.1 ((2 * k - st.1) * F + r)]⟩ : SInv))
    (fun st => 2 * k - st.1) from (0, hp + 1, 0, 0) with ⟨a, cur, nxt_old, r_old⟩
  · have ha_lt : a < 2 * k := by wr_omega
    have hrem_c := remRmFitsCost_succ T_frm (N := N) ha_lt
    have hrem_sp : (2 * k - a) * F + r = F + ((2 * k - (a + 1)) * F + r) := by
      have hsub : 2 * k - a = 1 + (2 * k - (a + 1)) := by wr_omega
      rw [hsub, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hFa : fitsSpace2 dFits_rm a 0 N ≤ F := fitsSpace2_mono_a (le_of_lt ha_lt)
    have hsup_succ : ((Finset.range (a + 1)).sup fun i => θ_rm (i, 0)) ≤ N ↔
        ((Finset.range a).sup fun i => θ_rm (i, 0)) ≤ N ∧ θ_rm (a, 0) ≤ N := by
      rw [Finset.range_add_one, Finset.sup_insert, max_le_iff, and_comm]
    sep_step -- if ok == 1
    · have hprev : (Finset.range a).sup (fun i => θ_rm (i, 0)) ≤ N := by
        by_contra h; simp only [h, ↓reduceIte] at hcond_1; wr_omega
      have hsplit2 : (2 * k - a) * F + r =
          fitsSpace2 dFits_rm a 0 N + ((F - fitsSpace2 dFits_rm a 0 N) + ((2 * k - (a + 1)) * F + r)) := by
        have := Nat.add_sub_of_le hFa; wr_omega
      sep_apply (congrArg (Assn.free cur) hsplit2)
      have hcur_fit : cur + fitsSpace2 dFits_rm a 0 N +
          ((F - fitsSpace2 dFits_rm a 0 N) + ((2 * k - (a + 1)) * F + r)) < 2 ^ w := by
        have hm : a * F + (2 * k - a) * F = 2 * k * F := by rw [← Nat.add_mul, Nat.add_sub_of_le hinv]
        wr_omega
      sep_step -- flatten seq
      sep_step from (a, 0, N, (F - fitsSpace2 dFits_rm a 0 N) + ((2 * k - (a + 1)) * F + r))
        with hnxt_lo hnxt_hi -- nxt := rmFitsP(a, 0, N, cur)
      sep_step; sep_step -- flatten seq, r := mem[cur]
      have hblk_cur : Assn.block (hp + 1) (cur - (hp + 1)) *
          (cur ↦ (if θ_rm (a, 0) ≤ N then 1 else 0)) *
          Assn.block (cur + 1) (nxt - (cur + 1)) ≤
          Assn.block (hp + 1) (nxt - (hp + 1)) := by
        calc _ ≤ Assn.block (hp + 1) (cur - (hp + 1)) * Assn.block cur 1 *
                Assn.block (cur + 1) (nxt - (cur + 1)) := by gcongr; exact pt_le_block cur _
          _ = Assn.block (hp + 1) (nxt - (hp + 1)) := by
              rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
              exact congrArg (Assn.block (hp + 1)) (by wr_omega)
      sep_apply hblk_cur
      have hfree_drop : Assn.free nxt ((F - fitsSpace2 dFits_rm a 0 N) + ((2 * k - (a + 1)) * F + r)) ≤
          Assn.free nxt ((2 * k - (a + 1)) * F + r) * Assn.gc := by
        rw [Nat.add_comm, free_split]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
      sep_apply hfree_drop
      have hnxt_le_F : nxt ≤ hp + 1 + (a + 1) * F := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
      by_cases hθ : θ_rm (a, 0) ≤ N
      · have hok' : (if (Finset.range (a + 1)).sup (fun i => θ_rm (i, 0)) ≤ N then 1 else 0) = 1 := by
          simp only [hsup_succ, hprev, hθ, and_self, ↓reduceIte]
        have hok0 : (if (Finset.range a).sup (fun i => θ_rm (i, 0)) ≤ N then 1 else 0) = 1 := by simp [hprev]
        simp only [hθ, ↓reduceIte] at *
        sep_run
      · have hok' : (if (Finset.range (a + 1)).sup (fun i => θ_rm (i, 0)) ≤ N then 1 else 0) = 0 := by
          simp only [hsup_succ, hθ, and_false, ↓reduceIte]
        simp only [hθ, ↓reduceIte] at *
        sep_run
    · have hnot : ¬ (Finset.range a).sup (fun i => θ_rm (i, 0)) ≤ N := by
        by_contra h; simp only [h, ↓reduceIte] at *; wr_omega
      have hok' : (if (Finset.range (a + 1)).sup (fun i => θ_rm (i, 0)) ≤ N then 1 else 0) = 0 := by
        simp only [hsup_succ, hnot, false_and, ↓reduceIte]
      have hfree_drop : Assn.free cur ((2 * k - a) * F + r) ≤
          Assn.free cur ((2 * k - (a + 1)) * F + r) * Assn.gc := by
        rw [hrem_sp, Nat.add_comm, free_split]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
      sep_apply hfree_drop
      sep_run
  · have ha_eq : a = 2 * k := by wr_omega
    subst ha_eq
    simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_add] at *
    have hcur_end : cur ≤ hp + (1 + 2 * k * fitsSpace2 dFits_rm (2 * k) 0 N) := by
      dsimp only [F] at *; wr_omega
    sep_run
  · simp only [remRmFitsCost_zero]; wr_omega

/-- Helper 2 for `cylFits`: compute `compactOrderBound m_rm k` at `hp` by calling `rmBoundP(a, cur)`
for `a = 0 .. 2 * k - 1`, collapsing `[hp + 1, cur)` to `Assn.block` and returning `cur`. -/
wram_def cylFitsComputeM (rmBoundP : ℕ) (k, hp) {
  best := 3
  cur := hp + 1
  lim := k + k
  a := 0
  while a < lim {
    nxt := rmBoundP(a, cur)
    ma := mem[cur]
    if best < ma {
      best := ma
    }
    cur := nxt
    a := a + 1
  }
  mem[hp] := best
  return cur
}

def cylFitsComputeMSpec (w : ℕ) (m_rm T_m : ℕ → ℕ) : Spec (ℕ × ℕ) where
  pre := fun (k, r) args => ⨆ hp : ℕ,
    ⌜args = [k, hp] ∧
      compactOrderBound m_rm k < 2 ^ w ∧
      2 * k < 2 ^ w ∧ 3 < 2 ^ w ∧
      hp + (1 + sumBoundCost T_m k) + r < 2 ^ w⌝ *
    Assn.free hp ((1 + sumBoundCost T_m k) + r) *
    $ ((sumBoundCost T_m k + 80 * k + 60 : ℕ) : ℤ)
  post := fun (k, r) args v => ⨆ hp : ℕ,
    ⌜args = [k, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + (1 + sumBoundCost T_m k)⌝ *
    (hp ↦ compactOrderBound m_rm k) *
    Assn.block (hp + 1) (v - (hp + 1)) *
    Assn.free v r

theorem cylFitsComputeM_meets {w : ℕ} {m_rm T_m : ℕ → ℕ} {p : Program} {f rmBoundP : ℕ}
    (hp_proc : p.procs[f]? = some (cylFitsComputeM rmBoundP))
    (hbound : Meets w p rmBoundP (rootedBoundSpec w m_rm T_m)) :
    Meets w p f (cylFitsComputeMSpec w m_rm T_m) := by
  sep_enter ⟨k, r⟩ with hMlt h2kW hw3 hfit
  have hsp_split : (1 + sumBoundCost T_m k) + r = 1 + (sumBoundCost T_m k + r) := by ring
  sep_apply (congrArg (Assn.free hp) hsp_split)
  sep_apply free_split hp 1 (sumBoundCost T_m k + r)
  sep_apply (show Assn.free hp 1 = (hp ↦ 0) by simp [Assn.free, Assn.list])
  sep_apply (show Assn.free (hp + 1) (sumBoundCost T_m k + r) =
      Assn.block (hp + 1) ((hp + 1) - (hp + 1)) *
      Assn.free (hp + 1) (remBoundCost T_m k 0 + r) by simp [remBoundCost_zero])
  sep_run -- best, cur, lim, a
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ) =>
    (⟨[k, hp, boundPrefix m_rm st.1, st.2.1, k + k, st.1, st.2.2.1, st.2.2.2],
      st.1 ≤ 2 * k ∧ hp + 1 ≤ st.2.1 ∧
        st.2.1 + remBoundCost T_m k st.1 ≤ hp + 1 + sumBoundCost T_m k,
      remBoundCost T_m k st.1 + 30 * (2 * k - st.1) + 20,
      [(hp ↦ 0),
       Assn.block (hp + 1) (st.2.1 - (hp + 1)),
       Assn.free st.2.1 (remBoundCost T_m k st.1 + r)]⟩ : SInv))
    (fun st => 2 * k - st.1) from (0, hp + 1, 0, 0) with ⟨a, cur, nxt_old, ma_old⟩
  · have ha_lt : a < 2 * k := by wr_omega
    have hrem := remBoundCost_succ T_m ha_lt
    have hma_lt : m_rm a < 2 ^ w := by
      have h1 : m_rm a ≤ compactOrderBound m_rm k :=
        le_trans (Finset.le_sup (f := m_rm) (Finset.mem_range.mpr ha_lt)) (le_max_right _ _)
      wr_omega
    sep_apply (congrArg (Assn.free cur) (show remBoundCost T_m k a + r =
      T_m a + (remBoundCost T_m k (a + 1) + r) by wr_omega))
    sep_step from (a, remBoundCost T_m k (a + 1) + r) with hnxt_lo hnxt_hi -- nxt := rmBoundP(a, cur)
    sep_step -- ma := mem[cur]
    have hblk_cur : Assn.block (hp + 1) (cur - (hp + 1)) * (cur ↦ m_rm a) *
        Assn.block (cur + 1) (nxt - (cur + 1)) ≤ Assn.block (hp + 1) (nxt - (hp + 1)) := by
      calc _ ≤ Assn.block (hp + 1) (cur - (hp + 1)) * Assn.block cur 1 *
              Assn.block (cur + 1) (nxt - (cur + 1)) := by gcongr; exact pt_le_block cur (m_rm a)
        _ = Assn.block (hp + 1) (nxt - (hp + 1)) := by
            rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
            exact congrArg (Assn.block (hp + 1)) (by wr_omega)
    sep_apply hblk_cur
    sep_step -- if best < ma
    · sep_run; rw [boundPrefix_succ]; wr_omega
    · sep_run; rw [boundPrefix_succ]; wr_omega
  · have ha_eq : a = 2 * k := by wr_omega
    subst ha_eq
    rw [remBoundCost_end] at hinv_2 ⊢
    rw [Nat.zero_add, boundPrefix_full]
    sep_run
  · simp only [remBoundCost_zero]; wr_omega

/-- Tail stage of `cylFits`: computes `M = compactOrderBound m_rm (cylK u)`, `d = cylD u`,
`b = cylB m_rm u`, calls `rimFitsP(d, b, N, cur3)`, stores `r3` at `cur2`, and returns `cur4`. -/
wram_def cylFitsTail (compMP rimFitsP : ℕ) (u, k, k2, N, cur2) {
  cur3 := compMP(k, cur2)
  mVal := mem[cur2]
  d := 3 * u + 7
  b := 3 * (k2 - 2 + mVal)
  cur4 := rimFitsP(d, b, N, cur3)
  r3 := mem[cur3]
  mem[cur2] := r3
  return cur4
}

def cylFitsTailSpec (w : ℕ) (m_rm T_m : ℕ → ℕ)
    (θ_rim : ℕ × ℕ → ℕ) (dFits_rim : ℕ) (T_frim : ℕ × ℕ → ℕ → ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (u, N, r) args => ⨆ cur2 : ℕ,
    let k := cylK u
    let sp3 := 1 + sumBoundCost T_m k
    let sp4 := fitsSpace2 dFits_rim (cylD u) (cylB m_rm u) N
    ⌜args = [u, k, k + k, N, cur2] ∧
      k + k < 2 ^ w ∧ 3 < 2 ^ w ∧
      cur2 + (sp3 + sp4) + r < 2 ^ w⌝ *
    Assn.free cur2 ((sp3 + sp4) + r) *
    $ ((sumBoundCost T_m k + T_frim (cylD u, cylB m_rm u) N + 100 * k + 200 : ℕ) : ℤ)
  post := fun (u, N, r) args v => ⨆ cur2 : ℕ,
    let k := cylK u
    let sp3 := 1 + sumBoundCost T_m k
    let sp4 := fitsSpace2 dFits_rim (cylD u) (cylB m_rm u) N
    ⌜args = [u, k, k + k, N, cur2] ∧ cur2 + 1 ≤ v ∧ v ≤ cur2 + (sp3 + sp4)⌝ *
    (cur2 ↦ (if θ_rim (cylD u, cylB m_rm u) ≤ N then 1 else 0)) *
    Assn.block (cur2 + 1) (v - (cur2 + 1)) *
    Assn.free v r

/-- Top-level threshold tester for Lemma 8.1 (`Cylinder`): tests `cylThreshold u ≤ N` in
polynomial space `fitsSpace (cylFitsDeg ...) u N` and `AlmostLinear` time `cylFitsCost ... u N`. -/
wram_def cylFits (leanFitsP rmLoopP tailP : ℕ) (u, N, hp) {
  k := 6 * u + 16
  k2 := k + k
  if N < k2 {
    mem[hp] := 0
    return hp + 1
  }
  cur := leanFitsP(k, N, hp)
  r1 := mem[hp]
  if r1 == 0 {
    return cur
  }
  cur2 := rmLoopP(k, N, cur)
  r2 := mem[cur]
  if r2 == 0 {
    mem[hp] := 0
    return cur2
  }
  cur4 := tailP(u, k, k2, N, cur2)
  r3 := mem[cur2]
  mem[hp] := r3
  return cur4
}

private lemma cylFits_space_bounds {dFits_lean dFits_rm dFits_rim dSpace_rm u N : ℕ}
    (h2kN : 2 * cylK u ≤ N)
    {M sb : ℕ}
    (hM : M ≤ (N + 2) ^ (dSpace_rm + 1))
    (hsb : sb ≤ (N + 2) ^ (dSpace_rm + 1)) :
    let dFits := cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm
    let k := cylK u
    let sp1 := fitsSpace dFits_lean k N
    let sp2 := 1 + 2 * k * fitsSpace2 dFits_rm (2 * k) 0 N
    let sp3 := 1 + sb
    let sp4 := fitsSpace2 dFits_rim (cylD u) (3 * (2 * k - 2 + M)) N
    sp1 + sp2 + sp3 + sp4 ≤ fitsSpace dFits u N := by
  dsimp only
  wr_set k := cylK u
  wr_set B := u + N + 2
  have hB_ge1 : 1 ≤ B := by dsimp only [B]; wr_omega
  have hB_ge34 : 34 ≤ B := by dsimp only [B, k, cylK] at h2kN ⊢; wr_omega
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → B ^ a ≤ B ^ b := fun h => Nat.pow_le_pow_right hB_ge1 h
  have hN2B : N + 2 ≤ B := by dsimp only [B]; wr_omega
  wr_set E := max (2 * dFits_lean + 3)
    (max (2 * dFits_rm + 5) (max (dSpace_rm + 4) ((dSpace_rm + 7) * (dFits_rim + 1) + 1)))
  -- sp1 ≤ B ^ E
  have hsp1 : fitsSpace dFits_lean k N ≤ B ^ E := by
    unfold fitsSpace
    have hbase : k + N + 2 ≤ B ^ 2 := by
      have : k + N + 2 ≤ 2 * B := by dsimp only [B]; wr_omega
      wr_nlinarith
    calc (k + N + 2) ^ (dFits_lean + 1)
        ≤ (B ^ 2) ^ (dFits_lean + 1) := Nat.pow_le_pow_left hbase _
      _ = B ^ (2 * dFits_lean + 2) := by rw [← Nat.pow_mul]; ring_nf
      _ ≤ B ^ E := hpow_mono (le_trans (by wr_omega) (le_max_left _ _))
  -- sp2 ≤ B ^ E
  have hsp2 : 1 + 2 * k * fitsSpace2 dFits_rm (2 * k) 0 N ≤ B ^ E := by
    unfold fitsSpace2
    have hbase : 2 * k + 0 + N + 2 ≤ B ^ 2 := by
      have : 2 * k + N + 2 ≤ 2 * B := by dsimp only [B]; wr_omega
      wr_nlinarith
    have hf : (2 * k + 0 + N + 2) ^ (dFits_rm + 1) ≤ B ^ (2 * dFits_rm + 2) := by
      calc _ ≤ (B ^ 2) ^ (dFits_rm + 1) := Nat.pow_le_pow_left hbase _
        _ = B ^ (2 * dFits_rm + 2) := by rw [← Nat.pow_mul]; ring_nf
    have h1 : 1 ≤ B ^ (2 * dFits_rm + 3) := Nat.one_le_pow _ _ hB_ge1
    calc 1 + 2 * k * (2 * k + 0 + N + 2) ^ (dFits_rm + 1)
        ≤ 1 + B * B ^ (2 * dFits_rm + 2) := by
          have := Nat.mul_le_mul (show 2 * k ≤ B by dsimp only [B]; wr_omega) hf; wr_omega
      _ = 1 + B ^ (2 * dFits_rm + 3) := by rw [← Nat.pow_succ']
      _ ≤ 2 * B ^ (2 * dFits_rm + 3) := by wr_omega
      _ ≤ B * B ^ (2 * dFits_rm + 3) := Nat.mul_le_mul_right _ (by wr_omega)
      _ = B ^ (2 * dFits_rm + 4) := by rw [← Nat.pow_succ']
      _ ≤ B ^ E := hpow_mono (le_trans (by wr_omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
  -- sp3 ≤ B ^ E
  have hsp3 : 1 + sb ≤ B ^ E := by
    have hsbB : sb ≤ B ^ (dSpace_rm + 1) := le_trans hsb (Nat.pow_le_pow_left hN2B _)
    have h1 : 1 ≤ B ^ (dSpace_rm + 1) := Nat.one_le_pow _ _ hB_ge1
    calc 1 + sb ≤ 2 * B ^ (dSpace_rm + 1) := by wr_omega
      _ ≤ B * B ^ (dSpace_rm + 1) := Nat.mul_le_mul_right _ (by wr_omega)
      _ = B ^ (dSpace_rm + 2) := by rw [← Nat.pow_succ']
      _ ≤ B ^ E := hpow_mono (le_trans (by wr_omega)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  -- sp4 ≤ B ^ E
  have hsp4 : fitsSpace2 dFits_rim (cylD u) (3 * (2 * k - 2 + M)) N ≤ B ^ E := by
    unfold fitsSpace2
    have hMB : M ≤ B ^ (dSpace_rm + 1) := le_trans hM (Nat.pow_le_pow_left hN2B _)
    have hdB : cylD u ≤ B := by dsimp only [cylD, B, k, cylK] at h2kN ⊢; wr_omega
    have hbase : cylD u + 3 * (2 * k - 2 + M) + N + 2 ≤ B ^ (dSpace_rm + 7) := by
      have hB1 : B ≤ B ^ (dSpace_rm + 1) := Nat.le_self_pow (by wr_omega) _
      have hsum : cylD u + 3 * (2 * k - 2 + M) + N + 2 ≤ 8 * B ^ (dSpace_rm + 1) := by
        have : 2 * k - 2 ≤ B := by dsimp only [B]; wr_omega
        have : N + 2 ≤ B := hN2B
        wr_omega
      have h8 : 8 ≤ B ^ 6 := by
        have : 8 ≤ B := by wr_omega
        exact le_trans this (Nat.le_self_pow (by wr_omega) _)
      calc _ ≤ 8 * B ^ (dSpace_rm + 1) := hsum
        _ ≤ B ^ 6 * B ^ (dSpace_rm + 1) := Nat.mul_le_mul_right _ h8
        _ = B ^ (dSpace_rm + 7) := by rw [← Nat.pow_add]; ring_nf
    calc (cylD u + 3 * (2 * k - 2 + M) + N + 2) ^ (dFits_rim + 1)
        ≤ (B ^ (dSpace_rm + 7)) ^ (dFits_rim + 1) := Nat.pow_le_pow_left hbase _
      _ = B ^ ((dSpace_rm + 7) * (dFits_rim + 1)) := by rw [← Nat.pow_mul]
      _ ≤ B ^ E := hpow_mono (le_trans (by wr_omega)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hdeg : cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm + 1 = E + 6 := rfl
  unfold fitsSpace
  change fitsSpace dFits_lean k N + (1 + 2 * k * fitsSpace2 dFits_rm (2 * k) 0 N) + (1 + sb) +
    fitsSpace2 dFits_rim (cylD u) (3 * (2 * k - 2 + M)) N ≤ B ^ (cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm + 1)
  rw [hdeg]
  have h4le : 4 ≤ B ^ 6 := le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) _)
  calc _ ≤ 4 * B ^ E := by wr_omega
    _ ≤ B ^ 6 * B ^ E := Nat.mul_le_mul_right _ h4le
    _ = B ^ (E + 6) := by rw [← Nat.pow_add]; ring_nf

private lemma cylFits_early_space {dFits_lean dFits_rm dFits_rim dSpace_rm u N : ℕ} :
    12 * u + 32 < fitsSpace (cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm) u N := by
  unfold fitsSpace
  wr_set B := u + N + 2
  have hdeg : 6 ≤ cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm + 1 := by
    unfold cylFitsDeg; wr_omega
  have hB2 : 2 ≤ B := by dsimp only [B]; wr_omega
  have h1 : 12 * u + 32 < B ^ 6 := by
    have h16 : 12 * u + 32 ≤ 16 * B := by dsimp only [B]; wr_omega
    have h32 : 32 ≤ B ^ 5 := Nat.pow_le_pow_left hB2 5
    have hmul : 16 * B < B ^ 5 * B := by wr_nlinarith only [hB2, h32]
    have hpow : B ^ 5 * B = B ^ 6 := by ring
    wr_omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by wr_omega) hdeg)

private lemma blk_pt_merge {a b c v : ℕ} (h1 : a ≤ b) (h2 : b + 1 ≤ c) :
    Assn.block a (b - a) * (b ↦ v) * Assn.block (b + 1) (c - (b + 1)) ≤ Assn.block a (c - a) := by
  calc _ ≤ Assn.block a (b - a) * Assn.block b 1 * Assn.block (b + 1) (c - (b + 1)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (pt_le_block b v)) le_rfl
    _ = Assn.block a (c - a) := by
        rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
        exact congrArg (Assn.block a) (by wr_omega)

private lemma free_drop_left {a m r : ℕ} :
    Assn.free a (m + r) ≤ Assn.free a r * Assn.gc := by
  rw [Nat.add_comm, free_split]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc

section
attribute [local irreducible] compactOrderBound sumBoundCost

theorem cylFitsTail_meets {w : ℕ} {m_rm T_m : ℕ → ℕ}
    {θ_rim : ℕ × ℕ → ℕ} {dFits_rim : ℕ} {T_frim : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {f compMP rimFitsP : ℕ}
    (hp_proc : p.procs[f]? = some (cylFitsTail compMP rimFitsP))
    (hcompM : Meets w p compMP (cylFitsComputeMSpec w m_rm T_m))
    (hrimF : Meets w p rimFitsP (thresholdFitsSpec2 w θ_rim dFits_rim T_frim)) :
    Meets w p f (cylFitsTailSpec w m_rm T_m θ_rim dFits_rim T_frim) := by
  sep_enter ⟨u, N, r⟩ with h2kW hw3 hfit
  have hMlt : compactOrderBound m_rm (cylK u) < 2 ^ w := by
    have h1 : cylM m_rm u < cylD u + 3 * (2 * cylK u - 2 + cylM m_rm u) + N + 2 := by wr_omega
    have h2 : cylM m_rm u < fitsSpace2 dFits_rim (cylD u) (cylB m_rm u) N :=
      lt_of_lt_of_le h1 (Nat.le_self_pow (by wr_omega) _)
    change cylM m_rm u < 2 ^ w; wr_omega
  have hb_lt : cylB m_rm u < 2 ^ w := by
    have h1 : cylB m_rm u < fitsSpace2 dFits_rim (cylD u) (cylB m_rm u) N :=
      lt_of_lt_of_le (by wr_omega) (Nat.le_self_pow (by wr_omega) _)
    wr_omega
  have hd_lt : 3 * u + 7 < 2 ^ w := by unfold cylK at h2kW; wr_omega
  have hb_expr_lt : 3 * (cylK u + cylK u - 2 + compactOrderBound m_rm (cylK u)) < 2 ^ w := by
    unfold cylB cylM at hb_lt; wr_omega
  generalize hS4 : fitsSpace2 dFits_rim (cylD u) (cylB m_rm u) N = S4 at hfit ⊢
  sep_apply (congrArg (Assn.free cur2)
    (show (1 + sumBoundCost T_m (cylK u) + S4) + r =
      (1 + sumBoundCost T_m (cylK u)) + (S4 + r) by ring))
  sep_step from (cylK u, S4 + r) with hcur3_lo hcur3_hi -- cur3 := compMP(k, cur2)
  sep_step -- mVal := mem[cur2]
  sep_step -- d := 3 * u + 7
  sep_step -- b := 3 * (k2 - 2 + mVal)
  have hd_def : d = cylD u := by unfold cylD; wr_omega
  have hb_def : b = cylB m_rm u := by unfold cylB cylM; wr_omega
  subst hd_def hb_def
  sep_apply (congrArg (fun x => Assn.free cur3 (x + r)) hS4.symm)
  sep_step from (cylD u, cylB m_rm u, N, r) with hcur4_lo hcur4_hi -- cur4 := rimFitsP(d, b, N, cur3)
  sep_step -- r3 := mem[cur3]
  sep_apply (blk_pt_merge (a := cur2 + 1) (b := cur3) (c := cur4) hcur3_lo hcur4_lo)
  subst hr3
  sep_step -- mem[cur2] := r3
  sep_step -- return cur4

end

theorem cylFits_meets {w : ℕ}
    {θ_lean : ℕ → ℕ} {dFits_lean : ℕ} {T_fl : ℕ → ℕ → ℕ}
    {m_rm T_m : ℕ → ℕ} {θ_rm : ℕ × ℕ → ℕ} {dSpace_rm dFits_rm : ℕ} {T_frm : ℕ × ℕ → ℕ → ℕ}
    {θ_rim : ℕ × ℕ → ℕ} {dFits_rim : ℕ} {T_frim : ℕ × ℕ → ℕ → ℕ}
    (hRmB : ∀ a d N, θ_rm (a, d) ≤ N → m_rm a ≤ (N + 2) ^ dSpace_rm ∧ T_m a ≤ (N + 2) ^ dSpace_rm)
    {p : Program} {f leanFitsP rmLoopP tailP : ℕ}
    (hp_proc : p.procs[f]? = some (cylFits leanFitsP rmLoopP tailP))
    (hleanF : Meets w p leanFitsP (thresholdFitsSpec w θ_lean dFits_lean T_fl))
    (hrmLoop : Meets w p rmLoopP (cylFitsRmLoopSpec w θ_rm dFits_rm T_frm))
    (htail : Meets w p tailP (cylFitsTailSpec w m_rm T_m θ_rim dFits_rim T_frim)) :
    Meets w p f (thresholdFitsSpec w (cylThreshold θ_lean θ_rm m_rm θ_rim)
      (cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm)
      (cylFitsCost θ_rm T_m T_fl T_frm T_frim m_rm)) := by
  sep_enter ⟨u, N, r⟩ with hfit
  have h12lt : 12 * u + 32 < fitsSpace (cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm) u N := cylFits_early_space
  have hFtot_pos : 1 ≤ fitsSpace (cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm) u N := one_le_fitsSpace _ u N
  have hsp_bound : ∀ (h2kN : 2 * cylK u ≤ N) {M sb : ℕ},
      M ≤ (N + 2) ^ (dSpace_rm + 1) → sb ≤ (N + 2) ^ (dSpace_rm + 1) →
      fitsSpace dFits_lean (cylK u) N + (1 + 2 * cylK u * fitsSpace2 dFits_rm (2 * cylK u) 0 N) +
        (1 + sb) + fitsSpace2 dFits_rim (cylD u) (3 * (2 * cylK u - 2 + M)) N ≤
        fitsSpace (cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm) u N :=
    fun h2kN {M sb} hM hsb => cylFits_space_bounds h2kN hM hsb
  generalize hFtot_def : fitsSpace (cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm) u N = Ftot at hfit h12lt hFtot_pos hsp_bound ⊢
  have h2w : 12 * u + 32 < 2 ^ w := by wr_omega
  sep_step; sep_step -- k := 6 * u + 16; k2 := k + k
  have hk_def : k = cylK u := by unfold cylK; wr_omega
  subst hk_def
  sep_step -- if N < k2
  · -- Early exit: `N < 2 * cylK u`
    have hnot : ¬ cylThreshold θ_lean θ_rm m_rm θ_rim u ≤ N := by
      unfold cylThreshold cylK; dsimp only; wr_omega
    have hsp1 : Ftot + r = 1 + ((Ftot - 1) + r) := by wr_omega
    sep_apply (congrArg (Assn.free hp) hsp1)
    sep_apply free_split hp 1 ((Ftot - 1) + r)
    sep_apply (show Assn.free hp 1 = (hp ↦ 0) by simp [Assn.free, Assn.list])
    sep_apply (free_drop_left (a := hp + 1) (m := Ftot - 1) (r := r))
    sep_apply (show Assn.free (hp + 1) r ≤ Assn.block (hp + 1) ((hp + 1) - (hp + 1)) * Assn.free (hp + 1) r by simp)
    sep_run -- mem[hp] := 0; return hp + 1
    simp only [hnot, ↓reduceIte]
    exact le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by unfold cylFitsCost; dsimp only; wr_omega)) le_rfl) (le_of_eq (by ac_rfl))
  · -- `2 * cylK u ≤ N`
    sep_step -- skip nop from `if`
    have h2kN : 2 * cylK u ≤ N := by unfold cylK; wr_omega
    wr_set sp1 := fitsSpace dFits_lean (cylK u) N
    wr_set sp2 := 1 + 2 * cylK u * fitsSpace2 dFits_rm (2 * cylK u) 0 N
    have hsp12_le : sp1 + sp2 ≤ Ftot := by
      have h := hsp_bound h2kN (M := 0) (sb := 0) (Nat.zero_le _) (Nat.zero_le _)
      dsimp only [sp1, sp2]; wr_omega
    sep_apply (congrArg (Assn.free hp) (show Ftot + r = sp1 + ((Ftot - sp1) + r) by wr_omega))
    sep_step from (cylK u, N, (Ftot - sp1) + r) with hcur_lo hcur_hi -- cur := leanFitsP(k, N, hp)
    sep_step -- r1 := mem[hp]
    sep_step -- if r1 = 0
    · have hnotL : ¬ θ_lean (cylK u) ≤ N := by by_contra h; simp only [h, ↓reduceIte] at *; wr_omega
      have hnot : ¬ cylThreshold θ_lean θ_rm m_rm θ_rim u ≤ N := by unfold cylThreshold; dsimp only; wr_omega
      sep_apply (free_drop_left (a := cur) (m := Ftot - sp1) (r := r))
      sep_run -- return cur
      simp only [hnotL, hnot, ↓reduceIte]
      exact le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by unfold cylFitsCost; dsimp only; wr_omega)) le_rfl) (le_of_eq (by ac_rfl))
    · sep_step -- skip nop from `if`
      have hokL : θ_lean (cylK u) ≤ N := by by_contra h; simp only [h, ↓reduceIte] at *; wr_omega
      sep_apply (congrArg (Assn.free cur) (show (Ftot - sp1) + r = sp2 + ((Ftot - sp1 - sp2) + r) by wr_omega))
      sep_step from (cylK u, N, (Ftot - sp1 - sp2) + r) with hcur2_lo hcur2_hi -- cur2 := rmLoopP(k, N, cur)
      sep_step -- r2 := mem[cur]
      sep_apply (blk_pt_merge (a := hp + 1) (b := cur) (c := cur2) hcur_lo hcur2_lo)
      sep_step -- if r2 = 0
      · have hnotRm : ¬ (Finset.range (2 * cylK u)).sup (fun a => θ_rm (a, 0)) ≤ N := by
          by_contra h; simp only [h, ↓reduceIte] at *; wr_omega
        have hnot : ¬ cylThreshold θ_lean θ_rm m_rm θ_rim u ≤ N := by unfold cylThreshold; dsimp only; wr_omega
        sep_apply (free_drop_left (a := cur2) (m := Ftot - sp1 - sp2) (r := r))
        sep_run -- mem[hp] := 0; return cur2
        simp only [hnot, ↓reduceIte]
        exact le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by unfold cylFitsCost; dsimp only; wr_omega)) le_rfl) (le_of_eq (by ac_rfl))
      · -- All `θ_rm (a, 0) ≤ N` for `a < 2 * cylK u`!
        sep_step -- skip nop from `if`
        have hokRm : (Finset.range (2 * cylK u)).sup (fun a => θ_rm (a, 0)) ≤ N := by
          by_contra h; simp only [h, ↓reduceIte] at *; wr_omega
        have hθrm : ∀ a < 2 * cylK u, θ_rm (a, 0) ≤ N := fun a ha =>
          le_trans (Finset.le_sup (f := fun i => θ_rm (i, 0)) (Finset.mem_range.mpr ha)) hokRm
        have hM_le : cylM m_rm u ≤ (N + 2) ^ (dSpace_rm + 1) := by
          unfold cylM compactOrderBound
          have h3 : 3 ≤ (N + 2) ^ (dSpace_rm + 1) := le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) _)
          refine max_le h3 (Finset.sup_le fun a ha => ?_)
          exact le_trans (hRmB a 0 N (hθrm a (Finset.mem_range.mp ha))).1
            (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
        have hsb_le : sumBoundCost T_m (cylK u) ≤ (N + 2) ^ (dSpace_rm + 1) := by
          unfold sumBoundCost
          have hsum : ∀ l : List ℕ, (∀ a ∈ l, a < 2 * cylK u) →
              (l.map T_m).sum ≤ l.length * (N + 2) ^ dSpace_rm := by
            intro l hl
            induction l with
            | nil => simp
            | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have hx := (hRmB x 0 N (hθrm x (hl x (by simp)))).2
              have hxs := ih fun y hy => hl y (by simp [hy])
              rw [Nat.add_mul, Nat.one_mul]; wr_omega
          calc ((List.range (2 * cylK u)).map T_m).sum
              ≤ (List.range (2 * cylK u)).length * (N + 2) ^ dSpace_rm :=
                hsum _ fun a ha => List.mem_range.mp ha
            _ ≤ (N + 2) * (N + 2) ^ dSpace_rm := by
                rw [List.length_range]; exact Nat.mul_le_mul_right _ (by wr_omega)
            _ = (N + 2) ^ (dSpace_rm + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        wr_set sp3 := 1 + sumBoundCost T_m (cylK u)
        wr_set sp4 := fitsSpace2 dFits_rim (cylD u) (cylB m_rm u) N
        have hall_le : sp1 + sp2 + sp3 + sp4 ≤ Ftot := by
          have h := hsp_bound h2kN hM_le hsb_le
          dsimp only [sp1, sp2, sp3, sp4, cylB]
          exact h
        have hcur2_split : (Ftot - sp1 - sp2) + r = ((1 + sumBoundCost T_m (cylK u)) +
            fitsSpace2 dFits_rim (cylD u) (cylB m_rm u) N) + ((Ftot - sp1 - sp2 - sp3 - sp4) + r) := by
          dsimp only [sp3, sp4]; wr_omega
        sep_apply (congrArg (Assn.free cur2) hcur2_split)
        sep_step from (u, N, (Ftot - sp1 - sp2 - sp3 - sp4) + r)
          with hcur4_lo hcur4_hi -- cur4 := tailP(u, k, k2, N, cur2)
        sep_step -- r3 := mem[cur2]
        sep_apply (blk_pt_merge (a := hp + 1) (b := cur2) (c := cur4) (by wr_omega) hcur4_lo)
        sep_apply (free_drop_left (a := cur4) (m := Ftot - sp1 - sp2 - sp3 - sp4) (r := r))
        have hiff : (cylThreshold θ_lean θ_rm m_rm θ_rim u ≤ N) ↔ θ_rim (cylD u, cylB m_rm u) ≤ N := by
          unfold cylThreshold; dsimp only; wr_omega
        sep_run -- mem[hp] := r3; return cur4
        simp only [hiff, hr3]
        exact le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
          unfold cylFitsCost; dsimp only; rw [ite_eq_left ⟨h2kN, hokRm⟩]; wr_omega)) le_rfl)
          (le_of_eq (by ac_rfl))

/-- Fixed polynomial time exponent for `cylFitsCost`. -/
def cylFitsTimeDeg (dT_lean dT_rm dT_rim dSpace_rm : ℕ) : ℕ :=
  max (cylFitsDeg dT_lean dT_rm dT_rim dSpace_rm)
    (max (5 * dT_lean + 5) (max (6 * dT_rm + 11) 13)) + 2

/-- Polynomial upper bound on `cylFitsCost`: lifts polynomial bounds on the three sub-testers
and `RootedMinor`'s bound/evaluator polynomial capacity to `fitsSpace (cylFitsTimeDeg ...) u N`. -/
theorem cylFitsCost_le_fitsSpace
    {θ_rm : ℕ × ℕ → ℕ} {m_rm T_m : ℕ → ℕ} {dSpace_rm : ℕ}
    {T_fl : ℕ → ℕ → ℕ} {T_frm T_frim : ℕ × ℕ → ℕ → ℕ}
    {dT_lean dT_rm dT_rim : ℕ}
    (hRmB : ∀ a d N, θ_rm (a, d) ≤ N → m_rm a ≤ (N + 2) ^ dSpace_rm ∧ T_m a ≤ (N + 2) ^ dSpace_rm)
    (hTfl : ∀ h N, T_fl h N ≤ fitsSpace dT_lean h N)
    (hTfrm : ∀ a d N, T_frm (a, d) N ≤ fitsSpace2 dT_rm a d N)
    (hTfrim : ∀ d b N, T_frim (d, b) N ≤ fitsSpace2 dT_rim d b N)
    (u N : ℕ) :
    cylFitsCost θ_rm T_m T_fl T_frm T_frim m_rm u N ≤
      fitsSpace (cylFitsTimeDeg dT_lean dT_rm dT_rim dSpace_rm) u N := by
  unfold cylFitsCost
  dsimp only
  wr_set B := u + N + 2
  have hB2 : 2 ≤ B := by dsimp only [B]; wr_omega
  have hB1 : 1 ≤ B := by wr_omega
  wr_set E := max (cylFitsDeg dT_lean dT_rm dT_rim dSpace_rm)
    (max (5 * dT_lean + 5) (max (6 * dT_rm + 11) 13))
  have h1 : T_fl (cylK u) N ≤ B ^ (E + 1) := by
    have ht := hTfl (cylK u) N
    unfold fitsSpace at ht
    have hbase : cylK u + N + 2 ≤ B ^ 5 := by
      have h9 : cylK u + N + 2 ≤ 9 * B := by unfold cylK; dsimp only [B]; wr_omega
      have h16 : 9 ≤ B ^ 4 := (by decide : 9 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB2 4)
      calc cylK u + N + 2 ≤ 9 * B := h9
        _ ≤ B ^ 4 * B := Nat.mul_le_mul_right B h16
        _ = B ^ 5 := (pow_succ B 4).symm
    calc T_fl (cylK u) N
        ≤ (cylK u + N + 2) ^ (dT_lean + 1) := ht
      _ ≤ (B ^ 5) ^ (dT_lean + 1) := Nat.pow_le_pow_left hbase _
      _ = B ^ (5 * dT_lean + 5) := by rw [← Nat.pow_mul]; ring_nf
      _ ≤ B ^ (E + 1) := Nat.pow_le_pow_right hB1 (by dsimp only [E]; wr_omega)
  have h2 : ((List.range (2 * cylK u)).map fun a => T_frm (a, 0) N).sum ≤ B ^ (E + 1) := by
    have hsum : ∀ l : List ℕ, (∀ a ∈ l, a ≤ 2 * cylK u) →
        (l.map fun a => T_frm (a, 0) N).sum ≤ l.length * fitsSpace2 dT_rm (2 * cylK u) 0 N := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hx : T_frm (x, 0) N ≤ fitsSpace2 dT_rm (2 * cylK u) 0 N :=
          (hTfrm x 0 N).trans (fitsSpace2_mono_a (hl x (by simp)))
        have hxs := ih fun y hy => hl y (by simp [hy])
        rw [Nat.add_mul, Nat.one_mul]; wr_omega
    have hle := hsum (List.range (2 * cylK u)) fun a ha => le_of_lt (List.mem_range.mp ha)
    rw [List.length_range] at hle
    have h2k : 2 * cylK u ≤ B ^ 5 := by
      have h16 : 2 * cylK u ≤ 16 * B := by unfold cylK; dsimp only [B]; wr_omega
      have hB4 : 16 ≤ B ^ 4 := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB2 4)
      calc 2 * cylK u ≤ 16 * B := h16
        _ ≤ B ^ 4 * B := Nat.mul_le_mul_right B hB4
        _ = B ^ 5 := (pow_succ B 4).symm
    have hbase : 2 * cylK u + 0 + N + 2 ≤ B ^ 6 := by
      have h17 : 2 * cylK u + 0 + N + 2 ≤ 17 * B := by unfold cylK; dsimp only [B]; wr_omega
      have hB5 : 17 ≤ B ^ 5 := (by decide : 17 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left hB2 5)
      calc 2 * cylK u + 0 + N + 2 ≤ 17 * B := h17
        _ ≤ B ^ 5 * B := Nat.mul_le_mul_right B hB5
        _ = B ^ 6 := (pow_succ B 5).symm
    have hf : fitsSpace2 dT_rm (2 * cylK u) 0 N ≤ B ^ (6 * dT_rm + 6) := by
      unfold fitsSpace2
      calc (2 * cylK u + 0 + N + 2) ^ (dT_rm + 1)
          ≤ (B ^ 6) ^ (dT_rm + 1) := Nat.pow_le_pow_left hbase _
        _ = B ^ (6 * dT_rm + 6) := by rw [← Nat.pow_mul]; ring_nf
    calc ((List.range (2 * cylK u)).map fun a => T_frm (a, 0) N).sum
        ≤ 2 * cylK u * fitsSpace2 dT_rm (2 * cylK u) 0 N := hle
      _ ≤ B ^ 5 * B ^ (6 * dT_rm + 6) := Nat.mul_le_mul h2k hf
      _ = B ^ (6 * dT_rm + 11) := by rw [← Nat.pow_add]; congr 1; wr_omega
      _ ≤ B ^ (E + 1) := Nat.pow_le_pow_right hB1 (by dsimp only [E]; wr_omega)
  have h3 : (if 2 * cylK u ≤ N ∧ (Finset.range (2 * cylK u)).sup (fun a => θ_rm (a, 0)) ≤ N then
      sumBoundCost T_m (cylK u) + T_frim (cylD u, cylB m_rm u) N else 0) ≤ B ^ (E + 1) := by
    split_ifs with hg
    · obtain ⟨h2kN, hokRm⟩ := hg
      have hθrm : ∀ a < 2 * cylK u, θ_rm (a, 0) ≤ N := fun a ha =>
        le_trans (Finset.le_sup (f := fun i => θ_rm (i, 0)) (Finset.mem_range.mpr ha)) hokRm
      have hM_le : cylM m_rm u ≤ (N + 2) ^ (dSpace_rm + 1) := by
        unfold cylM compactOrderBound
        have h3' : 3 ≤ (N + 2) ^ (dSpace_rm + 1) :=
          le_trans (show 3 ≤ N + 2 by unfold cylK at h2kN; wr_omega) (Nat.le_self_pow (by wr_omega) _)
        refine max_le h3' (Finset.sup_le fun a ha => ?_)
        exact le_trans (hRmB a 0 N (hθrm a (Finset.mem_range.mp ha))).1
          (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
      have hsb_le : sumBoundCost T_m (cylK u) ≤ (N + 2) ^ (dSpace_rm + 1) := by
        unfold sumBoundCost
        have hsum : ∀ l : List ℕ, (∀ a ∈ l, a < 2 * cylK u) →
            (l.map T_m).sum ≤ l.length * (N + 2) ^ dSpace_rm := by
          intro l hl
          induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hx := (hRmB x 0 N (hθrm x (hl x (by simp)))).2
            have hxs := ih fun y hy => hl y (by simp [hy])
            rw [Nat.add_mul, Nat.one_mul]; wr_omega
        calc ((List.range (2 * cylK u)).map T_m).sum
            ≤ (List.range (2 * cylK u)).length * (N + 2) ^ dSpace_rm :=
              hsum _ fun a ha => List.mem_range.mp ha
          _ ≤ (N + 2) * (N + 2) ^ dSpace_rm := by
              rw [List.length_range]; exact Nat.mul_le_mul_right _ (by wr_omega)
          _ = (N + 2) ^ (dSpace_rm + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsp := cylFits_space_bounds (dFits_lean := dT_lean) (dFits_rm := dT_rm)
        (dFits_rim := dT_rim) (dSpace_rm := dSpace_rm) h2kN hM_le hsb_le
      have hfr := hTfrim (cylD u) (cylB m_rm u) N
      have hE : fitsSpace (cylFitsDeg dT_lean dT_rm dT_rim dSpace_rm) u N ≤ B ^ (E + 1) := by
        unfold fitsSpace; exact Nat.pow_le_pow_right hB1 (by dsimp only [E]; wr_omega)
      dsimp only [cylB] at hfr hsp ⊢
      wr_omega
    · exact Nat.zero_le _
  have h4 : 300 * cylK u + 600 ≤ B ^ (E + 1) := by
    have hlin : 300 * cylK u + 600 ≤ 2700 * B := by unfold cylK; dsimp only [B]; wr_omega
    have h2700 : 2700 ≤ B ^ 12 := (by decide : 2700 ≤ 2 ^ 12).trans (Nat.pow_le_pow_left hB2 12)
    calc 300 * cylK u + 600
        ≤ 2700 * B := hlin
      _ ≤ B ^ 12 * B := Nat.mul_le_mul_right B h2700
      _ = B ^ 13 := (pow_succ B 12).symm
      _ ≤ B ^ (E + 1) := Nat.pow_le_pow_right hB1 (by dsimp only [E]; wr_omega)
  have htot : 4 * B ^ (E + 1) ≤ fitsSpace (cylFitsTimeDeg dT_lean dT_rm dT_rim dSpace_rm) u N := by
    unfold fitsSpace cylFitsTimeDeg
    have h4le : 4 ≤ B ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hB2 2)
    calc 4 * B ^ (E + 1)
        ≤ B ^ 2 * B ^ (E + 1) := Nat.mul_le_mul_right _ h4le
      _ = B ^ (E + 2 + 1) := by rw [← Nat.pow_add]; congr 1; wr_omega
  wr_omega

end MinorDecomp
