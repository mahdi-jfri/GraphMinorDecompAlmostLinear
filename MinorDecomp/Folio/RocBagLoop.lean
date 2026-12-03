module

public import MinorDecomp.Folio.RocBagApex
public import MinorDecomp.Folio.RocRowQueryFolio
public import MinorDecomp.Grid.ApexGridAlgo
import Mathlib.Computability.Primrec.List

/-!
# Per-bag `Y`-peeling loop for the rows-or-clique step of Lemma 14.1 (`RocBagLoop`)

This file implements and verifies the deterministic Word-RAM per-bag `Y`-peeling loop of
**the rows-or-clique step of Lemma 14.1** (Section 14) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. **Structural preconditions and almost-linear budget:**
   - `RocBagPeelCond h m e J B S`: bundles the bag hypotheses (`2 ≤ h`, `S ⊆ B ⊆ V(J)`,
     `|S| < m`, `r(h) + ⌊(m - 1)/2⌋ < m`, components of `J - B` of size `≤ e`, `addCliqueGraph J S`
     `m`-linked on `B`).
   - `rocBagStepBud` / `rocProcessBagBud`: explicit step/space budgets summed over the at most
     `t = rowsOrCliqueT h` peeling iterations, with `almostLinear_rocProcessBagBud` proving
     `AlmostLinear`.
2. **`rocBagStep`:** one peeling iteration calling the apex-or-folio step of Lemma 14.1
   (`FolioApexContract.mainEntry`), then either `FolioApexContract.boundEntry` + `rocQueryFolio`
   (returning the full folio table on `S`, in value or model mode) or `rocBagTryApex` (returning
   `K_h ≤_m J` or a new top-apex `u ∈ V(J) \ Y`).
3. **`rocProcessBag`:** initializes `Y := S` in a buffer of size `|S| + t`, runs at most `t`
   iterations of `rocBagStep`, and if all `t` iterations peel a new apex, concludes
   `(completeGraph h).HasMinor J` via `grid_apices_in_torso_apexSet`.
4. **`rocProcessBag_of_contracts`:** packages `FolioApexContract`, `Mso.BagQueryContract` (via
   `rocQueryFolio_of_bagQuery`), `apexGrid_contract`, and all helpers into one deterministic
   parameter-free `Module String` with an `AlmostLinear` budget.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Structural preconditions, budgets, and `AlmostLinear` closure -/

/-- Structural hypotheses on a bag graph `J`, bag `B`, and parent separator `S` ensuring that
peeling `t = rowsOrCliqueT h` big grid apices outside `S` certifies `(completeGraph h).HasMinor J`
(the rows-or-clique step of Lemma 14.1). -/
def RocBagPeelCond (h m e : ℕ) (J : Graph) (B S : Finset ℕ) : Prop :=
  2 ≤ h ∧ B ⊆ Finset.range J.n ∧ S ⊆ B ∧ S.card < m ∧
  rowsOrCliqueR h + (m - 1) / 2 < m ∧
  (∀ C : Finset ℕ, C ⊆ Finset.range J.n \ B → J.IsConnectedSet (C : Set ℕ) → C.card ≤ e) ∧
  (∀ Z₁ Z₂ : Finset ℕ, Z₁ ⊆ B → Z₂ ⊆ B → Z₁.card = m → Z₂.card = m →
    (addCliqueGraph J S).HasDisjointPaths Z₁ Z₂ m)

/-- Output soundness of `rocProcessBag`:
* `tag = 0`: `tbl` satisfies `IsRocQueryOutput mode J S d' tbl` (value or model mode folio on `S`);
* `tag = 1`: `tbl = []` and `(completeGraph h).HasMinor J`. -/
def IsRocBagOutput (mode h : ℕ) (J : Graph) (S : List ℕ) (d' tag : ℕ) (tbl : List ℕ) : Prop :=
  (tag = 0 ∧ IsRocQueryOutput mode J S d' tbl) ∨
  (tag = 1 ∧ tbl = [] ∧ (completeGraph h).HasMinor J)

/-- Output soundness of a single peeling iteration `rocBagStep`:
* `status = 0`: folio table on `S` computed (`IsRocQueryOutput mode J S d' tbl`);
* `status = 1`: `K_h`-minor certified (`(completeGraph h).HasMinor J`);
* `status = 2`: new top-apex `val1 ∈ V(J) \ Y` found (`IsTopApexGrid J p val1 M'`). -/
def IsRocBagStepResult (mode h p : ℕ) (J : Graph) (S Y : List ℕ) (d' status val1 : ℕ)
    (tbl : List ℕ) : Prop :=
  (status = 0 ∧ IsRocQueryOutput mode J S d' tbl) ∨
  (status = 1 ∧ tbl = [] ∧ (completeGraph h).HasMinor J) ∨
  (status = 2 ∧ tbl = [] ∧ val1 < J.n ∧ val1 ∉ Y ∧ ∃ M' : MinorModel, IsTopApexGrid J p val1 M')

/-- Explicit time/space budget of one `rocBagStep` call on a graph of size `N` with `|Y| = yLen`. -/
def rocBagStepBud (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h p a d' yLen N : ℕ) : ℕ :=
  let q := apexGridOrder h p
  let faBud := T_fa (q, yLen, d') N
  let bVal := b (q, yLen, d')
  let bBud := T_b (q, yLen, d')
  let rqBud := C_rq (bVal, a, d') * (N + faBud + 1)
  let taBud := rocTryApexBud C_ag h p N yLen faBud
  faBud + max (bBud + rqBud + bVal) taBud + 200

/-- Opaque wrapper for `rocBagStepBud` so `sep_step` never unfolds parameter functions. -/
@[irreducible] def rocBagStepBudOp (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h p a d' yLen N : ℕ) : ℕ :=
  rocBagStepBud T_fa b T_b C_rq C_ag h p a d' yLen N

lemma rocBagStepBudOp_eq (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h p a d' yLen N : ℕ) :
    rocBagStepBudOp T_fa b T_b C_rq C_ag h p a d' yLen N =
      rocBagStepBud T_fa b T_b C_rq C_ag h p a d' yLen N := by
  unfold rocBagStepBudOp; rfl

/-- Sum of `rocBagStepBud` over remaining iterations `i, i + 1, ..., t - 1`. -/
def rocBagStepsRemBud (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h p a d' t i N : ℕ) : ℕ :=
  ((List.range (t - i)).map fun j => rocBagStepBud T_fa b T_b C_rq C_ag h p a d' (a + (i + j)) N).sum

lemma rocBagStepsRemBud_end (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h p a d' t N : ℕ) :
    rocBagStepsRemBud T_fa b T_b C_rq C_ag h p a d' t t N = 0 := by
  simp [rocBagStepsRemBud]

lemma rocBagStepsRemBud_step (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h p a d' t i N : ℕ) (hi : i < t) :
    rocBagStepsRemBud T_fa b T_b C_rq C_ag h p a d' t i N =
      rocBagStepBud T_fa b T_b C_rq C_ag h p a d' (a + i) N +
        rocBagStepsRemBud T_fa b T_b C_rq C_ag h p a d' t (i + 1) N := by
  unfold rocBagStepsRemBud
  have hsub : t - i = (t - (i + 1)) + 1 := by wr_omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_def]
  have : a + (i + (j + 1)) = a + (i + 1 + j) := by wr_omega
  rw [this]

/-- Explicit time/space budget of `rocProcessBag` on a bag graph of size `N`. -/
def rocProcessBagBud (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h m e a d' N : ℕ) : ℕ :=
  let t := rowsOrCliqueT h
  let p := t * t * max m (e + 1)
  rocBagStepsRemBud T_fa b T_b C_rq C_ag h p a d' t 0 N + 160 * (a + t) + 350

/-- Opaque wrapper for `rocProcessBagBud`. -/
@[irreducible] def rocProcessBagBudOp (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h m e a d' N : ℕ) : ℕ :=
  rocProcessBagBud T_fa b T_b C_rq C_ag h m e a d' N

lemma rocProcessBagBudOp_eq (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h m e a d' N : ℕ) :
    rocProcessBagBudOp T_fa b T_b C_rq C_ag h m e a d' N =
      rocProcessBagBud T_fa b T_b C_rq C_ag h m e a d' N := by
  unfold rocProcessBagBudOp; rfl

/-- A computable-length finite sum of `AlmostLinear` functions is `AlmostLinear`. -/
theorem almostLinear_range_sum {α β : Type} [Primcodable α] [Primcodable β]
    {L : α → ℕ} {g : α × ℕ → β} {T : β → ℕ → ℕ}
    (hL : Computable L) (hg : Computable g) (hT : AlmostLinear T) :
    AlmostLinear (fun x N => ((List.range (L x)).map fun i => T (g (x, i)) N).sum) := by
  obtain ⟨C, hC, hbound⟩ := hT
  refine ⟨fun x k => ((List.range (L x)).map fun i => C (g (x, i)) k).sum, ?_, ?_⟩
  · have hF : Computable (fun q : (α × ℕ) × ℕ => C (g (q.1.1, q.2)) q.1.2) :=
      hC.comp (hg.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
        (Computable.snd.comp Computable.fst)
    exact computable_sum_range (hL.comp Computable.fst) hF
  · intro x N k
    wr_set R : ℝ := ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))
    suffices ∀ n : ℕ,
        ((((List.range n).map fun i => T (g (x, i)) N).sum : ℕ) : ℝ) ≤
        ((((List.range n).map fun i => C (g (x, i)) k).sum : ℕ) : ℝ) * R from this (L x)
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Nat.cast_add]
      have hstep := hbound (g (x, n)) N k
      wr_linarith

private lemma comp_add {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x + g x) :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma comp_mul {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x * g x) :=
  Primrec.nat_mul.to_comp.comp hf hg

private lemma comp_sub {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x - g x) :=
  Primrec.nat_sub.to_comp.comp hf hg

private lemma rpow_ge_add_two (N k : ℕ) :
    ((N : ℝ) + 2) ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) + 2 := by wr_linarith [Nat.cast_nonneg (α := ℝ) N]
  have hexp : (1 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by
    have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    wr_linarith
  calc ((N : ℝ) + 2) = ((N : ℝ) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := Real.rpow_le_rpow_of_exponent_le h1 hexp

/-- `rocBagStepBud` is `AlmostLinear` in `(h, p, a, d', yLen)`. -/
theorem almostLinear_rocBagStepBud {T_fa : ℕ × ℕ × ℕ → ℕ → ℕ} {b T_b C_rq : ℕ × ℕ × ℕ → ℕ}
    {C_ag : ℕ × ℕ → ℕ}
    (hTfa : AlmostLinear T_fa) (hb : Computable b) (hTb : Computable T_b)
    (hCrq : Computable C_rq) (hCag : Computable C_ag) :
    AlmostLinear (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => fun N =>
      rocBagStepBud T_fa b T_b C_rq C_ag x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 N) := by
  obtain ⟨C_fa, hCfa, hbfa⟩ := hTfa
  let fC : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ := fun x k =>
    let q := apexGridOrder x.1 x.2.1
    let cfa := C_fa (q, x.2.2.2.2, x.2.2.2.1) k
    let bVal := b (q, x.2.2.2.2, x.2.2.2.1)
    let bBud := T_b (q, x.2.2.2.2, x.2.2.2.1)
    let crq := C_rq (bVal, x.2.2.1, x.2.2.2.1)
    let cag := C_ag (x.1, x.2.1)
    let kk := q * q + 1
    let eLen := 2 * (q * (q - 1)) + q * q
    cfa + bBud + bVal + crq * (cfa + 1) + (cag + 95 * cfa) +
      250 * (x.2.2.2.2 + kk + eLen + 11) + 200
  have hfC : Computable₂ fC := by
    have h1 : Computable (fun z : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.1) :=
      Computable.fst.comp Computable.fst
    have h2 : Computable (fun z : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    have h3 : Computable (fun z : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
    have h4 : Computable (fun z : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.2.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
    have h5 : Computable (fun z : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.2.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
    have hk : Computable (fun z : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => z.2) := Computable.snd
    have hq := computable_apexGridOrder.comp (Computable.pair h1 h2)
    have hfaP := Computable.pair hq (Computable.pair h5 h4)
    have hcfa := hCfa.comp hfaP hk
    have hbVal := hb.comp hfaP
    have hbBud := hTb.comp hfaP
    have hcrq := hCrq.comp (Computable.pair hbVal (Computable.pair h3 h4))
    have hcag := hCag.comp (Computable.pair h1 h2)
    have hq2 := comp_mul hq hq
    have hkk := comp_add hq2 (Computable.const 1)
    have heLen := comp_add (comp_mul (Computable.const 2) (comp_mul hq (comp_sub hq (Computable.const 1)))) hq2
    have ht1 := comp_add (comp_add hcfa hbBud) hbVal
    have ht2 := comp_mul hcrq (comp_add hcfa (Computable.const 1))
    have ht3 := comp_add hcag (comp_mul (Computable.const 95) hcfa)
    have ht4 := comp_mul (Computable.const 250) (comp_add (comp_add (comp_add h5 hkk) heLen) (Computable.const 11))
    exact comp_add (comp_add (comp_add (comp_add ht1 ht2) ht3) ht4) (Computable.const 200)
  refine ⟨fC, hfC, fun x N k => ?_⟩
  wr_set R : ℝ := ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))
  have hR_ge : (N : ℝ) + 2 ≤ R := rpow_ge_add_two N k
  have hR1 : (1 : ℝ) ≤ R := by wr_linarith [Nat.cast_nonneg (α := ℝ) N]
  have hR_N1 : (N : ℝ) + 1 ≤ R := by wr_linarith
  wr_set q := apexGridOrder x.1 x.2.1
  wr_set fa := T_fa (q, x.2.2.2.2, x.2.2.2.1) N
  wr_set cfa := C_fa (q, x.2.2.2.2, x.2.2.2.1) k
  wr_set bVal := b (q, x.2.2.2.2, x.2.2.2.1)
  wr_set bBud := T_b (q, x.2.2.2.2, x.2.2.2.1)
  wr_set crq := C_rq (bVal, x.2.2.1, x.2.2.2.1)
  wr_set cag := C_ag (x.1, x.2.1)
  wr_set tail := x.2.2.2.2 + (q * q + 1) + (2 * (q * (q - 1)) + q * q) + 10
  have hfa : (fa : ℝ) ≤ (cfa : ℝ) * R := hbfa (q, x.2.2.2.2, x.2.2.2.1) N k
  have hstep_le : rocBagStepBud T_fa b T_b C_rq C_ag x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 N ≤
      fa + bBud + bVal + crq * (N + fa + 1) + cag * (N + 1) + 95 * fa + 250 * (N + tail) + 200 := by
    unfold rocBagStepBud rocTryApexBud
    dsimp only [q, fa, bVal, bBud, crq, cag, tail]; wr_omega
  have h1 : (fa : ℝ) ≤ (cfa : ℝ) * R := hfa
  have h2 : (bBud : ℝ) ≤ (bBud : ℝ) * R := le_mul_of_one_le_right (Nat.cast_nonneg _) hR1
  have h3 : (bVal : ℝ) ≤ (bVal : ℝ) * R := le_mul_of_one_le_right (Nat.cast_nonneg _) hR1
  have h4 : (crq : ℝ) * ((N : ℝ) + (fa : ℝ) + 1) ≤ (crq : ℝ) * ((cfa : ℝ) + 1) * R := by
    have : (N : ℝ) + (fa : ℝ) + 1 ≤ ((cfa : ℝ) + 1) * R := by wr_linarith
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) crq)
    wr_linarith
  have h5 : (cag : ℝ) * ((N : ℝ) + 1) ≤ (cag : ℝ) * R := by
    have := mul_le_mul_of_nonneg_left hR_N1 (Nat.cast_nonneg (α := ℝ) cag)
    wr_linarith
  have h6 : (250 : ℝ) * ((N : ℝ) + (tail : ℝ)) ≤ (250 : ℝ) * ((tail : ℝ) + 1) * R := by
    have htail0 : (0 : ℝ) ≤ (tail : ℝ) := Nat.cast_nonneg _
    have hN : (N : ℝ) ≤ R := by wr_linarith
    have hT : (tail : ℝ) ≤ (tail : ℝ) * R := le_mul_of_one_le_right htail0 hR1
    wr_linarith
  have h7 : (200 : ℝ) ≤ (200 : ℝ) * R := by wr_linarith
  have hcast : (rocBagStepBud T_fa b T_b C_rq C_ag x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 N : ℝ) ≤
      (fa : ℝ) + (bBud : ℝ) + (bVal : ℝ) + (crq : ℝ) * ((N : ℝ) + (fa : ℝ) + 1) +
      (cag : ℝ) * ((N : ℝ) + 1) + 95 * (fa : ℝ) + 250 * ((N : ℝ) + (tail : ℝ)) + 200 := by
    exact_mod_cast hstep_le
  have hfC_eq : (fC x k : ℝ) =
      (cfa : ℝ) + (bBud : ℝ) + (bVal : ℝ) + (crq : ℝ) * ((cfa : ℝ) + 1) +
      ((cag : ℝ) + 95 * (cfa : ℝ)) + 250 * ((tail : ℝ) + 1) + 200 := by
    have htail1 : x.2.2.2.2 + (q * q + 1) + (2 * (q * (q - 1)) + q * q) + 11 = tail + 1 := rfl
    dsimp only [fC, q, cfa, bVal, bBud, crq, cag]
    rw [htail1]; push_cast; rfl
  rw [hfC_eq]
  wr_linarith

private lemma computable_rocProcessBag_hg :
    Computable (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ =>
      (q.1.1, rowsOrCliqueT q.1.1 * rowsOrCliqueT q.1.1 * max q.1.2.1 (q.1.2.2.1 + 1),
       q.1.2.2.2.1, q.1.2.2.2.2, q.1.2.2.2.1 + (0 + q.2))) := by
  have h1 : Computable (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.1) :=
    Computable.fst.comp Computable.fst
  have h2 : Computable (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have h3 : Computable (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have h4 : Computable (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have h5 : Computable (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have hi : Computable (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => q.2) := Computable.snd
  have ht : Computable (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => rowsOrCliqueT q.1.1) :=
    computable_rowsOrCliqueT.comp h1
  have hmax : Computable (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => max q.1.2.1 (q.1.2.2.1 + 1)) := by
    have heq : (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => max q.1.2.1 (q.1.2.2.1 + 1)) =
        fun q => q.1.2.1 + ((q.1.2.2.1 + 1) - q.1.2.1) := by funext q; wr_omega
    rw [heq]; exact comp_add h2 (comp_sub (comp_add h3 (Computable.const 1)) h2)
  have hp : Computable (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ =>
      rowsOrCliqueT q.1.1 * rowsOrCliqueT q.1.1 * max q.1.2.1 (q.1.2.2.1 + 1)) :=
    comp_mul (comp_mul ht ht) hmax
  have hy : Computable (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.2.2.2.1 + (0 + q.2)) :=
    comp_add h4 (comp_add (Computable.const 0) hi)
  exact Computable.pair h1 (Computable.pair hp (Computable.pair h4 (Computable.pair h5 hy)))

/-- `rocProcessBagBud` is `AlmostLinear` in `(h, m, e, a, d')`. -/
theorem almostLinear_rocProcessBagBud {T_fa : ℕ × ℕ × ℕ → ℕ → ℕ} {b T_b C_rq : ℕ × ℕ × ℕ → ℕ}
    {C_ag : ℕ × ℕ → ℕ}
    (hTfa : AlmostLinear T_fa) (hb : Computable b) (hTb : Computable T_b)
    (hCrq : Computable C_rq) (hCag : Computable C_ag) :
    AlmostLinear (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => fun N =>
      rocProcessBagBud T_fa b T_b C_rq C_ag x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 N) := by
  have ht : Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => rowsOrCliqueT x.1) :=
    computable_rowsOrCliqueT.comp Computable.fst
  have h4 : Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hsum := almostLinear_range_sum ht computable_rocProcessBag_hg
    (almostLinear_rocBagStepBud hTfa hb hTb hCrq hCag)
  have htail : AlmostLinear (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => fun _ => 160 * (x.2.2.2.1 + rowsOrCliqueT x.1) + 350) :=
    AlmostLinear.of_computable_const (comp_add (comp_mul (Computable.const 160) (comp_add h4 ht)) (Computable.const 350))
  refine AlmostLinear.of_le (fun x N => ?_) (hsum.add htail)
  unfold rocProcessBagBud rocBagStepsRemBud
  simp only [Nat.sub_zero]
  wr_omega

/-! ## Section 2: Single peeling iteration (`rocBagStep`) -/

/-- One peeling iteration on `(J, S, Y)`:
calls the apex-or-folio step of Lemma 14.1 (`faMainP`); on a bounded-width induced subgraph,
evaluates its width bound (`faBoundP`) and queries the full folio on `S` (`rqFolioP`), writing
`(0, rqOut, rqLen)`; on an `apexGrid q`-minor off `Y`, runs `tryApexP`, writing `(1, hp + 3, 0)` on
`K_h ≤_m J` or `(2, u, 0)` on a new top-apex `u ∈ V(J) \ Y`. -/
wram_def rocBagStep (faMainP faBoundP rqFolioP tryApexP : ℕ)
    (mode, h, p, q, d', jPtr, sPtr, a, yBuf, yLen, hp) {
  cur0 := hp + 3
  cur1 := faMainP(q, d', jPtr, yBuf, yLen, cur0)
  faOut := mem[cur0]
  faLen := mem[cur0 + 1]
  faTag := mem[faOut]
  if faTag == 0 {
    cur2 := faBoundP(q, yLen, d', cur1)
    bVal := mem[cur1]
    endHp := rqFolioP(mode, bVal, d', jPtr, sPtr, a, faOut + 1, faLen - 1, cur2)
    rqOut := mem[cur2]
    rqLen := mem[cur2 + 1]
    mem[hp] := 0
    mem[hp + 1] := rqOut
    mem[hp + 2] := rqLen
    return endHp
  } else {
    endHp := tryApexP(h, p, q, jPtr, yBuf, yLen, faOut + 1, cur1)
    taTag := mem[cur1]
    taVal := mem[cur1 + 1]
    if taTag == 0 {
      mem[hp] := 1
      mem[hp + 1] := cur0
      mem[hp + 2] := 0
      return endHp
    } else {
      mem[hp] := 2
      mem[hp + 1] := taVal
      mem[hp + 2] := 0
      return endHp
    }
  }
}

/-- Named input for `rocBagStepSpec`. -/
structure RocBagStepInput where
  mode : ℕ
  h : ℕ
  p : ℕ
  d' : ℕ
  J : Graph
  S : List ℕ
  Y : List ℕ
  r : ℕ

/-- Specification of `rocBagStep`. -/
def rocBagStepSpec (w : ℕ) (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) : Spec RocBagStepInput where
  pre := fun inp args =>
    let q := apexGridOrder inp.h inp.p
    let bud := rocBagStepBudOp T_fa b T_b C_rq C_ag inp.h inp.p inp.S.length inp.d' inp.Y.length inp.J.size
    ⨆ (jPtr : ℕ) (sPtr : ℕ) (yBuf : ℕ) (hp : ℕ),
    ⌜args = [inp.mode, inp.h, inp.p, q, inp.d', jPtr, sPtr, inp.S.length, yBuf, inp.Y.length, hp] ∧
      inp.J.IsValid ∧ inp.S.Nodup ∧ inp.Y.Nodup ∧
      (∀ v ∈ inp.Y, v < inp.J.n) ∧ inp.S.toFinset ⊆ inp.Y.toFinset ∧
      jPtr + inp.J.encode.length < 2 ^ w ∧
      sPtr + inp.S.length < 2 ^ w ∧
      yBuf + inp.Y.length < 2 ^ w ∧
      inp.mode < 2 ^ w ∧ inp.h < 2 ^ w ∧ inp.p < 2 ^ w ∧ inp.d' < 2 ^ w ∧
      hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list sPtr inp.S *
    Assn.list yBuf inp.Y *
    Assn.free hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v =>
    let q := apexGridOrder inp.h inp.p
    let bud := rocBagStepBudOp T_fa b T_b C_rq C_ag inp.h inp.p inp.S.length inp.d' inp.Y.length inp.J.size
    ⨆ (jPtr : ℕ) (sPtr : ℕ) (yBuf : ℕ) (hp : ℕ)
      (status : ℕ) (val1 : ℕ) (outPtr : ℕ) (tbl : List ℕ),
    ⌜args = [inp.mode, inp.h, inp.p, q, inp.d', jPtr, sPtr, inp.S.length, yBuf, inp.Y.length, hp] ∧
      hp + 3 ≤ outPtr ∧ outPtr + tbl.length ≤ v ∧ v ≤ hp + bud ∧
      (status = 0 → val1 = outPtr) ∧
      IsRocBagStepResult inp.mode inp.h inp.p inp.J inp.S inp.Y inp.d' status val1 tbl⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list sPtr inp.S *
    Assn.list yBuf inp.Y *
    (hp ↦ status) * (hp + 1 ↦ val1) * (hp + 2 ↦ tbl.length) *
    Assn.block (hp + 3) (outPtr - (hp + 3)) *
    Assn.list outPtr tbl *
    Assn.block (outPtr + tbl.length) (v - (outPtr + tbl.length)) *
    Assn.free v inp.r

/-- Opaque wrappers for the 4 callees of `rocBagStep` so `sep_step` stays lightweight. -/
@[irreducible] private def rocStepQOp (h p : ℕ) : ℕ := apexGridOrder h p

private lemma rocStepQOp_eq (h p : ℕ) : rocStepQOp h p = apexGridOrder h p := by
  unfold rocStepQOp; rfl

@[irreducible] private def rocStepRqBudOp (C_rq : ℕ × ℕ × ℕ → ℕ) (bVal a d' S_in : ℕ) : ℕ :=
  C_rq (bVal, a, d') * S_in

private lemma rocStepRqBudOp_eq (C_rq : ℕ × ℕ × ℕ → ℕ) (bVal a d' S_in : ℕ) :
    rocStepRqBudOp C_rq bVal a d' S_in = C_rq (bVal, a, d') * S_in := by
  unfold rocStepRqBudOp; rfl

private def rocStepRqOpaqueSpec (w : ℕ) (C_rq : ℕ × ℕ × ℕ → ℕ) : Spec RocQueryFolioInput where
  pre := fun inp args =>
    ⨆ (jPtr : ℕ) (sPtr : ℕ) (udPtr : ℕ) (hp : ℕ),
    let ud := encList inp.U ++ inp.D.encode
    let bud := rocStepRqBudOp C_rq inp.b inp.S.length inp.d' (inp.J.size + ud.length + 1)
    ⌜args = [inp.mode, inp.b, inp.d', jPtr, sPtr, inp.S.length, udPtr, ud.length, hp] ∧
      inp.J.IsValid ∧ inp.S.Nodup ∧ inp.U.Nodup ∧
      (∀ v ∈ inp.U, v < inp.J.n) ∧ inp.S.toFinset ⊆ inp.U.toFinset ∧
      inp.D.IsInducedTreeDecomp inp.J inp.U.toFinset ∧
      inp.D.WidthAtMost inp.b ∧
      folioOn inp.J inp.U.toFinset inp.S.toFinset inp.d' = folio inp.J inp.S.toFinset inp.d' ∧
      jPtr + inp.J.encode.length < 2 ^ w ∧
      sPtr + inp.S.length < 2 ^ w ∧
      udPtr + ud.length < 2 ^ w ∧
      inp.mode < 2 ^ w ∧ inp.b < 2 ^ w ∧ inp.d' < 2 ^ w ∧
      hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list sPtr inp.S *
    Assn.list udPtr ud *
    Assn.free hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v =>
    ⨆ (jPtr : ℕ) (sPtr : ℕ) (udPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    let ud := encList inp.U ++ inp.D.encode
    let bud := rocStepRqBudOp C_rq inp.b inp.S.length inp.d' (inp.J.size + ud.length + 1)
    ⌜args = [inp.mode, inp.b, inp.d', jPtr, sPtr, inp.S.length, udPtr, ud.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + bud ∧
      IsRocQueryOutput inp.mode inp.J inp.S inp.d' out⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list sPtr inp.S *
    Assn.list udPtr ud *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v inp.r

private theorem rocStepRq_meets_opaque {w : ℕ} {prog : Program} {f : ℕ} {C_rq : ℕ × ℕ × ℕ → ℕ}
    (h : Meets w prog f (rocQueryFolioSpec w C_rq)) :
    Meets w prog f (rocStepRqOpaqueSpec w C_rq) := by
  obtain ⟨body, hbody, htri⟩ := h
  refine ⟨body, hbody, fun inp args => ?_⟩
  refine Tri.mono_post (Tri.mono_pre (htri inp args) (fun ρ => ?_)) (fun v ρ => ?_)
  · simp only [rocStepRqOpaqueSpec, rocQueryFolioSpec, rocStepRqBudOp_eq]; exact le_rfl
  · simp only [rocStepRqOpaqueSpec, rocQueryFolioSpec, rocStepRqBudOp_eq]; exact le_rfl

private def rocStepTaOpaqueSpec (w : ℕ) (C_ag : ℕ × ℕ → ℕ) : Spec RocBagTryApexInput where
  pre := fun inp args =>
    let q := rocStepQOp inp.h inp.p
    let bud := rocTryApexBudOp C_ag inp.h inp.p inp.J.size inp.Y.length inp.M.encode.length
    ⨆ (jPtr : ℕ) (yPtr : ℕ) (mPtr : ℕ) (hp : ℕ),
    ⌜args = [inp.h, inp.p, q, jPtr, yPtr, inp.Y.length, mPtr, hp] ∧
      inp.J.IsValid ∧ (∀ v ∈ inp.Y, v < inp.J.n) ∧
      inp.M.IsModel (apexGrid q) inp.J ∧
      (∀ x < (apexGrid q).n, Disjoint (inp.M.branchSet x) (inp.Y.toFinset : Set ℕ)) ∧
      jPtr + inp.J.encode.length < 2 ^ w ∧
      yPtr + inp.Y.length < 2 ^ w ∧
      mPtr + inp.M.encode.length < 2 ^ w ∧
      inp.h < 2 ^ w ∧ inp.p < 2 ^ w ∧
      hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list yPtr inp.Y *
    Assn.list mPtr inp.M.encode *
    Assn.free hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v =>
    let q := rocStepQOp inp.h inp.p
    let bud := rocTryApexBudOp C_ag inp.h inp.p inp.J.size inp.Y.length inp.M.encode.length
    ⨆ (jPtr : ℕ) (yPtr : ℕ) (mPtr : ℕ) (hp : ℕ) (tag : ℕ) (u : ℕ),
    ⌜args = [inp.h, inp.p, q, jPtr, yPtr, inp.Y.length, mPtr, hp] ∧
      hp + 2 ≤ v ∧ v ≤ hp + bud ∧
      IsRocTryApexResult inp.h inp.p inp.J inp.Y tag u⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list yPtr inp.Y *
    Assn.list mPtr inp.M.encode *
    (hp ↦ tag) * (hp + 1 ↦ u) *
    Assn.block (hp + 2) (v - (hp + 2)) *
    Assn.free v inp.r

private theorem rocStepTa_meets_opaque {w : ℕ} {prog : Program} {f : ℕ} {C_ag : ℕ × ℕ → ℕ}
    (h : Meets w prog f (rocBagTryApexSpec w C_ag)) :
    Meets w prog f (rocStepTaOpaqueSpec w C_ag) := by
  obtain ⟨body, hbody, htri⟩ := h
  refine ⟨body, hbody, fun inp args => ?_⟩
  refine Tri.mono_post (Tri.mono_pre (htri inp args) (fun ρ => ?_)) (fun v ρ => ?_)
  · simp only [rocStepTaOpaqueSpec, rocBagTryApexSpec, rocStepQOp_eq]; exact le_rfl
  · simp only [rocStepTaOpaqueSpec, rocBagTryApexSpec, rocStepQOp_eq]; exact le_rfl

/-- Collapse the `[cur0, cur1)` region returned by `faMainP` into `Assn.block cur0 (cur1 - cur0)`. -/
private lemma rocStep_fa_blk {cur0 faOut cur1 hd : ℕ} {tl : List ℕ}
    (hLo : cur0 + 2 ≤ faOut) (hHi : faOut + (hd :: tl).length ≤ cur1) :
    (cur0 ↦ faOut) * ((cur0 + 1) ↦ (hd :: tl).length) *
      Assn.block (cur0 + 2) (faOut - (cur0 + 2)) *
      (faOut ↦ hd) * Assn.list (faOut + 1) tl *
      Assn.block (faOut + (hd :: tl).length) (cur1 - (faOut + (hd :: tl).length)) ≤
    Assn.block cur0 (cur1 - cur0) := by
  have h2 : (cur0 ↦ faOut) * ((cur0 + 1) ↦ (hd :: tl).length) ≤ Assn.block cur0 2 := by
    have hlist : (cur0 ↦ faOut) * ((cur0 + 1) ↦ (hd :: tl).length) =
        Assn.list cur0 [faOut, (hd :: tl).length] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one]
    rw [hlist]; exact list_le_block_of_len rfl
  have ho : (faOut ↦ hd) * Assn.list (faOut + 1) tl ≤ Assn.block faOut (hd :: tl).length := by
    rw [← Assn.list_cons]; exact list_le_block_of_len rfl
  calc _ = ((cur0 ↦ faOut) * ((cur0 + 1) ↦ (hd :: tl).length)) *
        Assn.block (cur0 + 2) (faOut - (cur0 + 2)) *
        ((faOut ↦ hd) * Assn.list (faOut + 1) tl) *
        Assn.block (faOut + (hd :: tl).length) (cur1 - (faOut + (hd :: tl).length)) := by ac_rfl
    _ ≤ Assn.block cur0 2 *
        Assn.block (cur0 + 2) (faOut - (cur0 + 2)) *
        Assn.block faOut (hd :: tl).length *
        Assn.block (faOut + (hd :: tl).length) (cur1 - (faOut + (hd :: tl).length)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h2 le_rfl) ho) le_rfl
    _ = Assn.block cur0 (cur1 - cur0) := by
        rw [block_chain rfl rfl, block_chain (by wr_omega) rfl, block_chain (by wr_omega) rfl]
        congr 1; wr_omega

/-- Collapse the prefix `[cur0, rqOut)` on branch `faTag == 0`. -/
private lemma rocStep_folio_prefix_blk {cur0 cur1 cur2 rqOut bVal rqLen : ℕ}
    (h01 : cur0 ≤ cur1) (h12 : cur1 + 1 ≤ cur2) (h2r : cur2 + 2 ≤ rqOut) :
    Assn.block cur0 (cur1 - cur0) *
      (cur1 ↦ bVal) * Assn.block (cur1 + 1) (cur2 - (cur1 + 1)) *
      (cur2 ↦ rqOut) * ((cur2 + 1) ↦ rqLen) *
      Assn.block (cur2 + 2) (rqOut - (cur2 + 2)) ≤
    Assn.block cur0 (rqOut - cur0) := by
  have hb1 : (cur1 ↦ bVal) ≤ Assn.block cur1 1 := by
    have : (cur1 ↦ bVal) = Assn.list cur1 [bVal] := by simp
    rw [this]; exact list_le_block_of_len rfl
  have hb2 : (cur2 ↦ rqOut) * ((cur2 + 1) ↦ rqLen) ≤ Assn.block cur2 2 := by
    have : (cur2 ↦ rqOut) * ((cur2 + 1) ↦ rqLen) = Assn.list cur2 [rqOut, rqLen] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one]
    rw [this]; exact list_le_block_of_len rfl
  calc _ = Assn.block cur0 (cur1 - cur0) *
        (cur1 ↦ bVal) * Assn.block (cur1 + 1) (cur2 - (cur1 + 1)) *
        ((cur2 ↦ rqOut) * ((cur2 + 1) ↦ rqLen)) *
        Assn.block (cur2 + 2) (rqOut - (cur2 + 2)) := by ac_rfl
    _ ≤ Assn.block cur0 (cur1 - cur0) *
        Assn.block cur1 1 * Assn.block (cur1 + 1) (cur2 - (cur1 + 1)) *
        Assn.block cur2 2 * Assn.block (cur2 + 2) (rqOut - (cur2 + 2)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le le_rfl hb1) le_rfl) hb2) le_rfl
    _ = Assn.block cur0 (rqOut - cur0) := by
        rw [block_chain (by wr_omega) rfl, block_chain (by wr_omega) rfl,
          block_chain (by wr_omega) rfl, block_chain (by wr_omega) rfl]
        congr 1; wr_omega

/-- Collapse `[cur0, endHp)` on branch `faTag ≠ 0`. -/
private lemma rocStep_apex_blk {cur0 cur1 endHp taTag taVal : ℕ}
    (h01 : cur0 ≤ cur1) (h1e : cur1 + 2 ≤ endHp) :
    Assn.block cur0 (cur1 - cur0) *
      (cur1 ↦ taTag) * ((cur1 + 1) ↦ taVal) *
      Assn.block (cur1 + 2) (endHp - (cur1 + 2)) ≤
    Assn.block cur0 (endHp - cur0) := by
  have h2 : (cur1 ↦ taTag) * ((cur1 + 1) ↦ taVal) ≤ Assn.block cur1 2 := by
    have : (cur1 ↦ taTag) * ((cur1 + 1) ↦ taVal) = Assn.list cur1 [taTag, taVal] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one]
    rw [this]; exact list_le_block_of_len rfl
  calc _ = Assn.block cur0 (cur1 - cur0) *
        ((cur1 ↦ taTag) * ((cur1 + 1) ↦ taVal)) *
        Assn.block (cur1 + 2) (endHp - (cur1 + 2)) := by ac_rfl
    _ ≤ Assn.block cur0 (cur1 - cur0) *
        Assn.block cur1 2 * Assn.block (cur1 + 2) (endHp - (cur1 + 2)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h2) le_rfl
    _ = Assn.block cur0 (endHp - cur0) := by
        rw [block_chain (by wr_omega) rfl, block_chain (by wr_omega) rfl]
        congr 1; wr_omega

private lemma rocStep_budget_split {T_fa : ℕ × ℕ × ℕ → ℕ → ℕ} {b T_b C_rq : ℕ × ℕ × ℕ → ℕ}
    {C_ag : ℕ × ℕ → ℕ} {h p a d' yLen N : ℕ} :
    let q := apexGridOrder h p
    let bud := rocBagStepBud T_fa b T_b C_rq C_ag h p a d' yLen N
    let faBud := T_fa (q, yLen, d') N
    let bVal := b (q, yLen, d')
    let bBud := T_b (q, yLen, d')
    let rqBudMax := C_rq (bVal, a, d') * (N + faBud + 1)
    let taBudMax := rocTryApexBud C_ag h p N yLen faBud
    3 + faBud + max (bBud + rqBudMax + bVal) taBudMax + 150 ≤ bud := by
  intro q bud faBud bVal bBud rqBudMax taBudMax
  dsimp only [bud, rocBagStepBud, faBud, bVal, bBud, rqBudMax, taBudMax, q]
  wr_omega

theorem rocBagStep_meets {w : ℕ} {prog : Program}
    {f faMainP faBoundP rqFolioP tryApexP : ℕ}
    {T_fa : ℕ × ℕ × ℕ → ℕ → ℕ} {b T_b C_rq : ℕ × ℕ × ℕ → ℕ} {C_ag : ℕ × ℕ → ℕ}
    (hproc : prog.procs[f]? = some (rocBagStep faMainP faBoundP rqFolioP tryApexP))
    (hfaMain : Meets w prog faMainP (folioApexSpec w b T_fa))
    (hfaBound : Meets w prog faBoundP (folioApexBoundSpec w b T_b))
    (hrq : Meets w prog rqFolioP (rocQueryFolioSpec w C_rq))
    (hta : Meets w prog tryApexP (rocBagTryApexSpec w C_ag)) :
    Meets w prog f (rocBagStepSpec w T_fa b T_b C_rq C_ag) := by
  have hrqOp := rocStepRq_meets_opaque hrq
  have htaOp := rocStepTa_meets_opaque hta
  clear hrq hta
  sep_enter ⟨mode, h, p, d', J, S, Y, r⟩
    with hJ hSnd hYnd hYlt hSY hjW hsW hyW hmodeW hhW hpW hdW hhpW
  rw [← rocStepQOp_eq h p]
  wr_set q := rocStepQOp h p
  wr_set a := S.length
  wr_set bud := rocBagStepBudOp T_fa b T_b C_rq C_ag h p a d' Y.length J.size
  wr_set faBud := T_fa (q, Y.length, d') J.size
  wr_set bVal := b (q, Y.length, d')
  wr_set bBud := T_b (q, Y.length, d')
  wr_set rqBudMax := C_rq (bVal, a, d') * (J.size + faBud + 1)
  wr_set taBudMax := rocTryApexBudOp C_ag h p J.size Y.length faBud
  have hbud_ge : 3 + faBud + max (bBud + rqBudMax + bVal) taBudMax + 150 ≤ bud := by
    have hb := rocStep_budget_split (T_fa := T_fa) (b := b) (T_b := T_b) (C_rq := C_rq)
      (C_ag := C_ag) (h := h) (p := p) (a := a) (d' := d') (yLen := Y.length) (N := J.size)
    simpa [bud, rocBagStepBudOp_eq, faBud, bVal, bBud, rqBudMax, taBudMax,
      rocTryApexBudOp_eq, q, rocStepQOp_eq] using hb
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hq2 : 2 ≤ q := by rw [show q = apexGridOrder h p from rocStepQOp_eq h p]; exact two_le_apexGridOrder h p
  -- Split `Assn.free hp (bud + r)` into 3-word header + `faBud` + `restBud + r`
  wr_set pCur0 := hp + 3
  wr_set restBud := bud - (3 + faBud)
  have hfree_split : Assn.free hp (bud + r) =
      (hp ↦ 0) * ((hp + 1) ↦ 0) * ((hp + 2) ↦ 0) *
      Assn.free pCur0 (faBud + (restBud + r)) := by
    have hsum : bud + r = 3 + (faBud + (restBud + r)) := by dsimp only [restBud]; wr_omega
    rw [hsum, Assn.free_add']
    have h3 : Assn.free hp 3 = (hp ↦ 0) * ((hp + 1) ↦ 0) * ((hp + 2) ↦ 0) := by
      simp only [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, Assn.free_succ, Assn.free_succ, Assn.free_succ,
        Assn.free_zero, mul_one, mul_assoc]
    rw [h3]
  sep_apply hfree_split
  clear hfree_split
  sep_step -- cur0 := hp + 3
  have hfa_w : pCur0 + faBud + (restBud + r) < 2 ^ w := by dsimp only [pCur0, restBud]; wr_omega
  sep_step from (J, Y, d', q, restBud + r)
    with hfaLo hfaHi hcur1Hi hfaAns -- cur1 := faMainP(...)
  clear hfa_w
  sep_step -- faOut := mem[cur0]
  sep_step -- faLen := mem[cur0 + 1]
  have hout_ne : out ≠ [] := by
    rcases hfaAns with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp
  cases hout_eq : out with
  | nil => exact absurd hout_eq hout_ne
  | cons hd tl =>
    rw [hout_eq] at hfaHi hfaAns
    sep_apply (Assn.list_cons outPtr hd tl)
    sep_step -- faTag := mem[faOut]
    have htl_le_faBud : tl.length ≤ faBud := by
      simp only [List.length_cons] at hfaHi; wr_omega
    sep_step -- if faTag == 0
    · -- Branch `faTag == 0`: bounded-width induced subgraph `(U, D)` → `faBoundP` + `rqFolioP`
      have hUD_ex : ∃ (U : List ℕ) (D : TreeDecomp),
          hd = 0 ∧ tl = encList U ++ D.encode ∧
          U.Nodup ∧ (∀ v ∈ U, v < J.n) ∧ Y.toFinset ⊆ U.toFinset ∧
          D.IsInducedTreeDecomp J U.toFinset ∧ D.WidthAtMost bVal ∧
          folioOn J U.toFinset Y.toFinset d' = folio J Y.toFinset d' := by
        rcases hfaAns with ⟨U, D, hEq, hUnd, hUlt, hYU, hD, hDw, hfol⟩ | ⟨M, hEq, _⟩
        · exact ⟨U, D, (List.cons.inj hEq).1, (List.cons.inj hEq).2, hUnd, hUlt, hYU, hD, hDw, hfol⟩
        · have := congrArg List.head? hEq; simp at this; wr_omega
      obtain ⟨U, D, rfl, rfl, hUnd, hUlt, hYU, hD, hDw, hfolY⟩ := hUD_ex
      wr_set ud := encList U ++ D.encode
      wr_set rqBud := rocStepRqBudOp C_rq bVal a d' (J.size + ud.length + 1)
      have hrqBud_le : rqBud ≤ rqBudMax := by
        dsimp only [rqBud, rqBudMax]
        rw [rocStepRqBudOp_eq]
        exact Nat.mul_le_mul_left _ (by wr_omega)
      have hrest_ge : bBud + rqBud + bVal ≤ restBud := by dsimp only [restBud]; wr_omega
      wr_set slack0 := restBud - (bBud + rqBud)
      have hfree_b : Assn.free cur1 (restBud + r) =
          Assn.free cur1 (bBud + (rqBud + (slack0 + r))) := by
        congr 1; dsimp only [slack0]; wr_omega
      sep_apply hfree_b
      clear hfree_b
      have hbVal_w : bVal < 2 ^ w := by wr_omega
      have hcur1_w : cur1 + bBud + (rqBud + (slack0 + r)) < 2 ^ w := by
        dsimp only [pCur0, restBud, slack0] at *; wr_omega
      sep_step from (q, Y.length, d', rqBud + (slack0 + r))
        with hcur2Lo hcur2Hi -- cur2 := faBoundP(...)
      clear hbVal_w hcur1_w
      sep_step -- bVal := mem[cur1]
      have hU_sub : U.toFinset ⊆ Finset.range J.n := fun v hv =>
        Finset.mem_range.mpr (hUlt v (List.mem_toFinset.mp hv))
      have hfolS : folioOn J U.toFinset S.toFinset d' = folio J S.toFinset d' :=
        folioOn_eq_of_subset hJ hU_sub hYU hSY hfolY
      have hSU : S.toFinset ⊆ U.toFinset := hSY.trans hYU
      have hud_w : outPtr + 1 + ud.length < 2 ^ w := by
        simp only [List.length_cons] at hfaHi
        dsimp only [pCur0, restBud] at *; wr_omega
      have hb_w : bVal < 2 ^ w := by wr_omega
      have hrq_w : cur2 + rqBud + (slack0 + r) < 2 ^ w := by
        dsimp only [pCur0, restBud, slack0] at *; wr_omega
      have hfaLen_sub : (0 :: ud).length - 1 = ud.length := by simp
      sep_step from (⟨mode, bVal, d', J, S, U, D, slack0 + r⟩ : RocQueryFolioInput)
        with _ hrqLo hrqHi hendHi hrqOut_ok -- endHp := rqFolioP(...)
      clear hud_w hb_w hrq_w hfaLen_sub
      sep_step -- rqOut := mem[cur2]
      sep_step -- rqLen := mem[cur2 + 1]
      sep_step -- mem[hp] := 0
      sep_step -- mem[hp + 1] := rqOut
      sep_step -- mem[hp + 2] := rqLen
      sep_apply (rocStep_fa_blk hfaLo hfaHi)
      sep_apply (rocStep_folio_prefix_blk (by wr_omega) hcur2Lo hrqLo)
      have hfree_end : Assn.free endHp (slack0 + r) ≤ Assn.free endHp r * Assn.gc := by
        rw [show slack0 + r = r + slack0 by wr_omega, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_list _ _).le_gc
      sep_apply hfree_end
      dsimp only [q]; rw [rocStepQOp_eq]
      sep_step -- return endHp
      · dsimp only [q, a, ud, faBud, bVal, bBud, rqBud, restBud, pCur0] at hbud_ge hrqBud_le ⊢
        rw [rocStepQOp_eq] at hbud_ge hrqBud_le ⊢; wr_omega
      · dsimp only [pCur0, restBud, bud, a, ud, rqBud] at *; wr_omega
    · -- Branch `faTag ≠ 0`: `apexGrid q`-minor model `M` off `Y` → `tryApexP`
      have hM_ex : ∃ M : MinorModel,
          hd = 1 ∧ tl = M.encode ∧ M.IsModel (apexGrid q) J ∧
          ∀ x < (apexGrid q).n, Disjoint (M.branchSet x) (Y.toFinset : Set ℕ) := by
        rcases hfaAns with ⟨_, _, hEq, _⟩ | ⟨M, hEq, hMmod, hMdisj⟩
        · have := congrArg List.head? hEq; simp at this; wr_omega
        · exact ⟨M, (List.cons.inj hEq).1, (List.cons.inj hEq).2, hMmod, hMdisj⟩
      obtain ⟨M, rfl, rfl, hMmod, hMdisj⟩ := hM_ex
      wr_set taBud := rocTryApexBudOp C_ag h p J.size Y.length M.encode.length
      have htaBud_le : taBud ≤ taBudMax := by
        dsimp only [taBud, taBudMax]
        rw [rocTryApexBudOp_eq, rocTryApexBudOp_eq]
        unfold rocTryApexBud; dsimp only; wr_omega
      have hrest_ge : taBud ≤ restBud := by dsimp only [restBud]; wr_omega
      wr_set slack1 := restBud - taBud
      have hfree_ta : Assn.free cur1 (restBud + r) =
          Assn.free cur1 (taBud + (slack1 + r)) := by
        congr 1; dsimp only [slack1]; wr_omega
      sep_apply hfree_ta
      clear hfree_ta
      have hm_w : outPtr + 1 + M.encode.length < 2 ^ w := by
        simp only [List.length_cons] at hfaHi
        dsimp only [pCur0, restBud] at *; wr_omega
      have hta_w : cur1 + taBud + (slack1 + r) < 2 ^ w := by
        dsimp only [pCur0, restBud, slack1] at *; wr_omega
      sep_step from (⟨h, p, J, Y, M, slack1 + r⟩ : RocBagTryApexInput)
        with htaLo htaHi htaRes -- endHp := tryApexP(...)
      clear hm_w hta_w
      sep_step -- taTag := mem[cur1]
      sep_step -- taVal := mem[cur1 + 1]
      have hfree_end : Assn.free endHp (slack1 + r) ≤ Assn.free endHp r * Assn.gc := by
        rw [show slack1 + r = r + slack1 by wr_omega, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_list _ _).le_gc
      have hnil_blk : Assn.block pCur0 (endHp - pCur0) =
          Assn.block pCur0 (pCur0 - pCur0) * Assn.list pCur0 [] * Assn.block (pCur0 + ([] : List ℕ).length) (endHp - (pCur0 + ([] : List ℕ).length)) := by
        simp [Assn.block_zero]
      sep_step -- if taTag == 0
      · -- Subbranch `taTag == 0`: `(completeGraph h).HasMinor J`
        have hKh : (completeGraph h).HasMinor J := by
          rcases htaRes with ⟨_, hKh⟩ | ⟨hEq, _⟩
          · exact hKh
          · wr_omega
        sep_step -- mem[hp] := 1
        sep_step -- mem[hp + 1] := cur0
        sep_step -- mem[hp + 2] := 0
        sep_apply (show ((hp + 2) ↦ 0) = ((hp + 2) ↦ ([] : List ℕ).length) from rfl)
        sep_apply (rocStep_fa_blk hfaLo hfaHi)
        sep_apply (rocStep_apex_blk (by wr_omega) htaLo)
        sep_apply hnil_blk
        sep_apply hfree_end
        dsimp only [q]; rw [rocStepQOp_eq]
        sep_step -- return endHp
        · dsimp only [q, a, faBud, taBud, restBud, pCur0] at hbud_ge htaBud_le ⊢
          rw [rocStepQOp_eq] at hbud_ge; wr_omega
        · dsimp only [pCur0, restBud, bud, a, taBud] at *; wr_omega
      · -- Subbranch `taTag ≠ 0`: new top-apex `u`
        have hu_ok : u < J.n ∧ u ∉ Y ∧ ∃ M' : MinorModel, IsTopApexGrid J p u M' := by
          rcases htaRes with ⟨hEq, _⟩ | ⟨_, h1, h2, h3⟩
          · wr_omega
          · exact ⟨h1, h2, h3⟩
        sep_step -- mem[hp] := 2
        sep_step -- mem[hp + 1] := taVal
        sep_step -- mem[hp + 2] := 0
        sep_apply (show ((hp + 2) ↦ 0) = ((hp + 2) ↦ ([] : List ℕ).length) from rfl)
        sep_apply (rocStep_fa_blk hfaLo hfaHi)
        sep_apply (rocStep_apex_blk (by wr_omega) htaLo)
        sep_apply hnil_blk
        sep_apply hfree_end
        dsimp only [q]; rw [rocStepQOp_eq]
        sep_step -- return endHp
        · dsimp only [q, a, faBud, taBud, restBud, pCur0] at hbud_ge htaBud_le ⊢
          rw [rocStepQOp_eq] at hbud_ge; wr_omega
        · dsimp only [pCur0, restBud, bud, a, taBud] at *; wr_omega

/-! ## Section 3: Loop iteration (`rocProcessBagIter`) and peeling loop (`rocProcessBag`) -/

/-- One iteration of the `for i in 0 .. t` peeling loop, reading/updating the 5-word loop state
`[yLen, cur, status, outPtr, outLen]` at `stPtr`. -/
wram_def rocProcessBagIter (stepP : ℕ)
    (mode, h, p, q, d', jPtr, sPtr, a, yBuf, stPtr) {
  status := mem[stPtr + 2]
  if status == 2 {
    yLen := mem[stPtr]
    cur := mem[stPtr + 1]
    nextCur := stepP(mode, h, p, q, d', jPtr, sPtr, a, yBuf, yLen, cur)
    nStat := mem[cur]
    v1 := mem[cur + 1]
    v2 := mem[cur + 2]
    mem[stPtr + 1] := nextCur
    mem[stPtr + 2] := nStat
    if nStat == 2 {
      mem[yBuf + yLen] := v1
      mem[stPtr] := yLen + 1
      mem[stPtr + 3] := nextCur
      return 0
    } else {
      if nStat == 0 {
        mem[stPtr + 3] := v1
        mem[stPtr + 4] := v2
        return 0
      } else {
        mem[stPtr + 3] := nextCur
        return 0
      }
    }
  } else {
    return 0
  }
}

/-- Full per-bag peeling loop (the rows-or-clique step of Lemma 14.1):
copies `S` into `yBuf`, runs `t` iterations of `iterP`, and writes `(0, outPtr, outLen)`
on the folio branch or `(1, cur, 0)` on the `K_h`-minor branch at `hp, hp + 1, hp + 2`. -/
wram_def rocProcessBag (copyP iterP : ℕ)
    (mode, h, t, p, q, d', jPtr, sPtr, a, hp) {
  stPtr := hp + 3
  yBuf := hp + 8
  ign := copyP(sPtr, yBuf, a)
  baseCur := yBuf + a + t
  mem[stPtr] := a
  mem[stPtr + 1] := baseCur
  mem[stPtr + 2] := 2
  mem[stPtr + 3] := baseCur
  mem[stPtr + 4] := 0
  for i in 0 .. t {
    ign := iterP(mode, h, p, q, d', jPtr, sPtr, a, yBuf, stPtr)
  }
  cur := mem[stPtr + 1]
  status := mem[stPtr + 2]
  outPtr := mem[stPtr + 3]
  outLen := mem[stPtr + 4]
  if status == 0 {
    mem[hp] := 0
    mem[hp + 1] := outPtr
    mem[hp + 2] := outLen
    return cur
  } else {
    mem[hp] := 1
    mem[hp + 1] := cur
    mem[hp + 2] := 0
    return cur
  }
}

/-- Named input for `rocProcessBagSpec`. -/
structure RocProcessBagInput where
  mode : ℕ
  h : ℕ
  m : ℕ
  e : ℕ
  d' : ℕ
  J : Graph
  B : Finset ℕ
  S : List ℕ
  r : ℕ

/-- Specification of `rocProcessBag` with budget `T_bag (h, m, e, |S|, d') J.size`. -/
def rocProcessBagSpec (w : ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RocProcessBagInput where
  pre := fun inp args =>
    let t := rowsOrCliqueT inp.h
    let p := t * t * max inp.m (inp.e + 1)
    let q := apexGridOrder inp.h p
    let bud := T_bag (inp.h, inp.m, inp.e, inp.S.length, inp.d') inp.J.size
    ⨆ (jPtr : ℕ) (sPtr : ℕ) (hp : ℕ),
    ⌜args = [inp.mode, inp.h, t, p, q, inp.d', jPtr, sPtr, inp.S.length, hp] ∧
      inp.J.IsValid ∧ inp.S.Nodup ∧
      RocBagPeelCond inp.h inp.m inp.e inp.J inp.B inp.S.toFinset ∧
      jPtr + inp.J.encode.length < 2 ^ w ∧
      sPtr + inp.S.length < 2 ^ w ∧
      inp.mode < 2 ^ w ∧ inp.h < 2 ^ w ∧ p < 2 ^ w ∧ inp.d' < 2 ^ w ∧
      hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list sPtr inp.S *
    Assn.free hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v =>
    let t := rowsOrCliqueT inp.h
    let p := t * t * max inp.m (inp.e + 1)
    let q := apexGridOrder inp.h p
    let bud := T_bag (inp.h, inp.m, inp.e, inp.S.length, inp.d') inp.J.size
    ⨆ (jPtr : ℕ) (sPtr : ℕ) (hp : ℕ) (tag : ℕ) (outPtr : ℕ) (tbl : List ℕ),
    ⌜args = [inp.mode, inp.h, t, p, q, inp.d', jPtr, sPtr, inp.S.length, hp] ∧
      hp + 3 ≤ outPtr ∧ outPtr + tbl.length ≤ v ∧ v ≤ hp + bud ∧
      IsRocBagOutput inp.mode inp.h inp.J inp.S inp.d' tag tbl⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list sPtr inp.S *
    (hp ↦ tag) * (hp + 1 ↦ outPtr) * (hp + 2 ↦ tbl.length) *
    Assn.block (hp + 3) (outPtr - (hp + 3)) *
    Assn.list outPtr tbl *
    Assn.block (outPtr + tbl.length) (v - (outPtr + tbl.length)) *
    Assn.free v inp.r

/-- Pure loop state tracked across the `t` peeling iterations. -/
private structure RocIterState where
  cur : ℕ
  status : ℕ
  outPtr : ℕ
  tbl : List ℕ
  Y : List ℕ

/-- Pure invariant proposition at iteration `i ≤ t` of `rocProcessBag`. -/
private def RocLoopInv (mode h m t : ℕ) (J : Graph) (B : Finset ℕ) (S : List ℕ) (d' : ℕ)
    (baseCur maxCur : ℕ) (remBud : ℕ) (i : ℕ) (st : RocIterState) : Prop :=
  i ≤ t ∧
  baseCur ≤ st.outPtr ∧ st.outPtr + st.tbl.length ≤ st.cur ∧
  st.cur + remBud ≤ maxCur ∧
  st.Y.Nodup ∧ (∀ v ∈ st.Y, v < J.n) ∧ S.toFinset ⊆ st.Y.toFinset ∧
  st.Y.length ≤ S.length + t ∧
  (∀ u ∈ st.Y.toFinset \ S.toFinset, IsBigGridApex J B t m u) ∧
  (st.status = 0 → IsRocQueryOutput mode J S d' st.tbl) ∧
  (st.status = 1 → st.tbl = [] ∧ st.outPtr = st.cur ∧ (completeGraph h).HasMinor J) ∧
  (st.status = 2 → st.tbl = [] ∧ st.outPtr = st.cur ∧ st.Y.length = S.length + i) ∧
  (st.status = 0 ∨ st.status = 1 ∨ st.status = 2)

/-- If `Y` has `|Y| = |S| + t` (`S ⊆ Y`, both nodup) and every `u ∈ Y \ S` is a `(t, m)`-grid apex
on `B`, then `(completeGraph h).HasMinor J` by `grid_apices_in_torso_apexSet`. -/
private lemma completeGraph_hasMinor_of_peeled {h m e : ℕ} {J : Graph} {B : Finset ℕ} {S Y : List ℕ}
    (hJ : J.IsValid) (hSnd : S.Nodup) (hYnd : Y.Nodup)
    (hcond : RocBagPeelCond h m e J B S.toFinset)
    (hSY : S.toFinset ⊆ Y.toFinset)
    (hYlen : Y.length = S.length + rowsOrCliqueT h)
    (hAp : ∀ u ∈ Y.toFinset \ S.toFinset, IsBigGridApex J B (rowsOrCliqueT h) m u) :
    (completeGraph h).HasMinor J := by
  classical
  obtain ⟨_, hB, hSB, hSm, hm_gap, _, hlink⟩ := hcond
  by_contra hnoKh
  obtain ⟨A, _, hAcard, hAcont⟩ :=
    grid_apices_in_torso_apexSet hJ hB (hSB.trans hB) hSm hm_gap hnoKh hlink
  have hsub : Y.toFinset \ S.toFinset ⊆ A := fun u hu => hAcont u (hAp u hu)
  have hle := Finset.card_le_card hsub
  have hcard_sdiff : (Y.toFinset \ S.toFinset).card = rowsOrCliqueT h := by
    have h1 := Finset.card_sdiff_add_card_inter Y.toFinset S.toFinset
    rw [Finset.inter_eq_right.mpr hSY, List.toFinset_card_of_nodup hYnd,
      List.toFinset_card_of_nodup hSnd] at h1
    wr_omega
  have hAt := rowsOrCliqueA_lt_T h
  wr_omega

/-- Opaque wrapper for `rocBagStepsRemBud` inside `rocProcessBagIter_meets` and `rocProcessBag_meets`. -/
@[irreducible] private def rocRemBudOp (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h p a d' t i N : ℕ) : ℕ :=
  rocBagStepsRemBud T_fa b T_b C_rq C_ag h p a d' t i N

private lemma rocRemBudOp_eq (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h p a d' t i N : ℕ) :
    rocRemBudOp T_fa b T_b C_rq C_ag h p a d' t i N =
      rocBagStepsRemBud T_fa b T_b C_rq C_ag h p a d' t i N := by
  unfold rocRemBudOp; rfl

private lemma rocRemBudOp_end (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h p a d' t N : ℕ) :
    rocRemBudOp T_fa b T_b C_rq C_ag h p a d' t t N = 0 := by
  rw [rocRemBudOp_eq, rocBagStepsRemBud_end]

private lemma rocRemBudOp_step (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) (h p a d' t i N : ℕ) (hi : i < t) :
    rocRemBudOp T_fa b T_b C_rq C_ag h p a d' t i N =
      rocBagStepBudOp T_fa b T_b C_rq C_ag h p a d' (a + i) N +
        rocRemBudOp T_fa b T_b C_rq C_ag h p a d' t (i + 1) N := by
  rw [rocRemBudOp_eq, rocBagStepBudOp_eq, rocRemBudOp_eq]
  exact rocBagStepsRemBud_step T_fa b T_b C_rq C_ag h p a d' t i N hi

/-- Opaque step spec wrapper using `rocStepQOp` for `rocProcessBagIter_meets`. -/
private def rocLoopStepOpaqueSpec (w : ℕ) (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) : Spec RocBagStepInput where
  pre := fun inp args =>
    let q := rocStepQOp inp.h inp.p
    let bud := rocBagStepBudOp T_fa b T_b C_rq C_ag inp.h inp.p inp.S.length inp.d' inp.Y.length inp.J.size
    ⨆ (jPtr : ℕ) (sPtr : ℕ) (yBuf : ℕ) (hp : ℕ),
    ⌜args = [inp.mode, inp.h, inp.p, q, inp.d', jPtr, sPtr, inp.S.length, yBuf, inp.Y.length, hp] ∧
      inp.J.IsValid ∧ inp.S.Nodup ∧ inp.Y.Nodup ∧
      (∀ v ∈ inp.Y, v < inp.J.n) ∧ inp.S.toFinset ⊆ inp.Y.toFinset ∧
      jPtr + inp.J.encode.length < 2 ^ w ∧
      sPtr + inp.S.length < 2 ^ w ∧
      yBuf + inp.Y.length < 2 ^ w ∧
      inp.mode < 2 ^ w ∧ inp.h < 2 ^ w ∧ inp.p < 2 ^ w ∧ inp.d' < 2 ^ w ∧
      hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list sPtr inp.S *
    Assn.list yBuf inp.Y *
    Assn.free hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v =>
    let q := rocStepQOp inp.h inp.p
    let bud := rocBagStepBudOp T_fa b T_b C_rq C_ag inp.h inp.p inp.S.length inp.d' inp.Y.length inp.J.size
    ⨆ (jPtr : ℕ) (sPtr : ℕ) (yBuf : ℕ) (hp : ℕ)
      (status : ℕ) (val1 : ℕ) (outPtr : ℕ) (tbl : List ℕ),
    ⌜args = [inp.mode, inp.h, inp.p, q, inp.d', jPtr, sPtr, inp.S.length, yBuf, inp.Y.length, hp] ∧
      hp + 3 ≤ outPtr ∧ outPtr + tbl.length ≤ v ∧ v ≤ hp + bud ∧
      (status = 0 → val1 = outPtr) ∧
      IsRocBagStepResult inp.mode inp.h inp.p inp.J inp.S inp.Y inp.d' status val1 tbl⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list sPtr inp.S *
    Assn.list yBuf inp.Y *
    (hp ↦ status) * (hp + 1 ↦ val1) * (hp + 2 ↦ tbl.length) *
    Assn.block (hp + 3) (outPtr - (hp + 3)) *
    Assn.list outPtr tbl *
    Assn.block (outPtr + tbl.length) (v - (outPtr + tbl.length)) *
    Assn.free v inp.r

private theorem rocLoopStep_meets_opaque {w : ℕ} {prog : Program} {f : ℕ}
    {T_fa : ℕ × ℕ × ℕ → ℕ → ℕ} {b T_b C_rq : ℕ × ℕ × ℕ → ℕ} {C_ag : ℕ × ℕ → ℕ}
    (h : Meets w prog f (rocBagStepSpec w T_fa b T_b C_rq C_ag)) :
    Meets w prog f (rocLoopStepOpaqueSpec w T_fa b T_b C_rq C_ag) := by
  obtain ⟨body, hbody, htri⟩ := h
  refine ⟨body, hbody, fun inp args => ?_⟩
  refine Tri.mono_post (Tri.mono_pre (htri inp args) (fun ρ => ?_)) (fun v ρ => ?_)
  · simp only [rocLoopStepOpaqueSpec, rocBagStepSpec, rocStepQOp_eq]; exact le_rfl
  · simp only [rocLoopStepOpaqueSpec, rocBagStepSpec, rocStepQOp_eq]; exact le_rfl

/-- Merge `[baseCur, cur)` + 3-word header at `cur` + `[cur + 3, outPtr)` into
`Assn.block baseCur (outPtr - baseCur)`. -/
private lemma rocLoop_merge_prefix {baseCur cur outPtr s0 v1 v2 : ℕ}
    (hbc : baseCur ≤ cur) (hco : cur + 3 ≤ outPtr) :
    Assn.block baseCur (cur - baseCur) *
      (cur ↦ s0) * ((cur + 1) ↦ v1) * ((cur + 2) ↦ v2) *
      Assn.block (cur + 3) (outPtr - (cur + 3)) ≤
    Assn.block baseCur (outPtr - baseCur) := by
  have h3 : (cur ↦ s0) * ((cur + 1) ↦ v1) * ((cur + 2) ↦ v2) ≤ Assn.block cur 3 := by
    have : (cur ↦ s0) * ((cur + 1) ↦ v1) * ((cur + 2) ↦ v2) = Assn.list cur [s0, v1, v2] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, mul_assoc]
    rw [this]; exact list_le_block_of_len rfl
  calc _ = Assn.block baseCur (cur - baseCur) *
        ((cur ↦ s0) * ((cur + 1) ↦ v1) * ((cur + 2) ↦ v2)) *
        Assn.block (cur + 3) (outPtr - (cur + 3)) := by ac_rfl
    _ ≤ Assn.block baseCur (cur - baseCur) * Assn.block cur 3 *
        Assn.block (cur + 3) (outPtr - (cur + 3)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h3) le_rfl
    _ = Assn.block baseCur (outPtr - baseCur) := by
        rw [block_chain (by wr_omega) rfl, block_chain (by wr_omega) rfl]; congr 1; wr_omega

/-- Merge `[baseCur, cur)` + 3-word header at `cur` + `[cur + 3, outPtr)` + `[]` + `[outPtr, nextCur)`
into `Assn.block baseCur (nextCur - baseCur)`. -/
private lemma rocLoop_merge_all {baseCur cur outPtr nextCur s0 v1 : ℕ}
    (hbc : baseCur ≤ cur) (hco : cur + 3 ≤ outPtr) (hon : outPtr ≤ nextCur) :
    Assn.block baseCur (cur - baseCur) *
      (cur ↦ s0) * ((cur + 1) ↦ v1) * ((cur + 2) ↦ 0) *
      Assn.block (cur + 3) (outPtr - (cur + 3)) *
      Assn.list outPtr [] *
      Assn.block (outPtr + ([] : List ℕ).length) (nextCur - (outPtr + ([] : List ℕ).length)) ≤
    Assn.block baseCur (nextCur - baseCur) := by
  simp only [Assn.list_nil, List.length_nil, Nat.add_zero, mul_one]
  calc _ = (Assn.block baseCur (cur - baseCur) *
        (cur ↦ s0) * ((cur + 1) ↦ v1) * ((cur + 2) ↦ 0) *
        Assn.block (cur + 3) (outPtr - (cur + 3))) *
        Assn.block outPtr (nextCur - outPtr) := by ac_rfl
    _ ≤ Assn.block baseCur (outPtr - baseCur) * Assn.block outPtr (nextCur - outPtr) :=
        Assn.mul_le_mul_of_le (rocLoop_merge_prefix hbc hco) le_rfl
    _ = Assn.block baseCur (nextCur - baseCur) := by
        rw [block_chain (by wr_omega) rfl]; congr 1; wr_omega

/-- Named input for `rocProcessBagIterSpec`. -/
private structure RocIterInput where
  mode : ℕ
  h : ℕ
  m : ℕ
  e : ℕ
  d' : ℕ
  J : Graph
  B : Finset ℕ
  S : List ℕ
  i : ℕ
  jPtr : ℕ
  sPtr : ℕ
  yBuf : ℕ
  stPtr : ℕ
  baseCur : ℕ
  maxCur : ℕ
  tailR : ℕ
  st : RocIterState

/-- Opaque bundle for the working region `[baseCur, st.cur)` with output slice `st.tbl` at `st.outPtr`. -/
@[irreducible] private def rocLoopWork (baseCur : ℕ) (st : RocIterState) : Assn :=
  Assn.block baseCur (st.outPtr - baseCur) *
  Assn.list st.outPtr st.tbl *
  Assn.block (st.outPtr + st.tbl.length) (st.cur - (st.outPtr + st.tbl.length))

private lemma rocLoopWork_eq (baseCur : ℕ) (st : RocIterState) :
    rocLoopWork baseCur st =
      Assn.block baseCur (st.outPtr - baseCur) *
      Assn.list st.outPtr st.tbl *
      Assn.block (st.outPtr + st.tbl.length) (st.cur - (st.outPtr + st.tbl.length)) := by
  unfold rocLoopWork; rfl

/-- Opaque frame pad hiding the untouched atoms across `stepP` inside `rocProcessBagIter`. -/
@[irreducible] private def rocIterStepPad (yBuf a t yLen baseCur cur stPtr : ℕ) : Assn :=
  Assn.list (yBuf + yLen) (List.replicate (a + t - yLen) 0) *
  Assn.list stPtr [yLen, cur, 2, cur, 0] *
  Assn.block baseCur (cur - baseCur)

private lemma rocIterStepPad_eq (yBuf a t yLen baseCur cur stPtr : ℕ) :
    rocIterStepPad yBuf a t yLen baseCur cur stPtr =
      Assn.list (yBuf + yLen) (List.replicate (a + t - yLen) 0) *
      Assn.list stPtr [yLen, cur, 2, cur, 0] *
      Assn.block baseCur (cur - baseCur) := by
  unfold rocIterStepPad; rfl

/-- Opaque wrappers for `rowsOrCliqueT h` and `p = t * t * max m (e + 1)` so `sep_step` / `sep_for`
never unfold `rowsOrCliqueT`. -/
@[irreducible] private def rocBagTOp (h : ℕ) : ℕ := rowsOrCliqueT h

private lemma rocBagTOp_eq (h : ℕ) : rocBagTOp h = rowsOrCliqueT h := by
  unfold rocBagTOp; rfl

@[irreducible] private def rocBagPOp (h m e : ℕ) : ℕ :=
  rowsOrCliqueT h * rowsOrCliqueT h * max m (e + 1)

private lemma rocBagPOp_eq (h m e : ℕ) :
    rocBagPOp h m e = rowsOrCliqueT h * rowsOrCliqueT h * max m (e + 1) := by
  unfold rocBagPOp; rfl

/-- Specification of one iteration `rocProcessBagIter` advancing `i` to `i + 1` (`i < t`). -/
private def rocProcessBagIterSpec (w : ℕ) (T_fa : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b C_rq : ℕ × ℕ × ℕ → ℕ)
    (C_ag : ℕ × ℕ → ℕ) : Spec RocIterInput where
  pre := fun inp args =>
    let t := rocBagTOp inp.h
    let p := rocBagPOp inp.h inp.m inp.e
    let q := rocStepQOp inp.h p
    let a := inp.S.length
    let remBud := rocRemBudOp T_fa b T_b C_rq C_ag inp.h p a inp.d' t inp.i inp.J.size
    let stepBud := rocBagStepBudOp T_fa b T_b C_rq C_ag inp.h p a inp.d' (a + inp.i) inp.J.size
    ⌜args = [inp.mode, inp.h, p, q, inp.d', inp.jPtr, inp.sPtr, a, inp.yBuf, inp.stPtr] ∧
      inp.i < t ∧ inp.J.IsValid ∧ inp.S.Nodup ∧
      RocBagPeelCond inp.h inp.m inp.e inp.J inp.B inp.S.toFinset ∧
      RocLoopInv inp.mode inp.h inp.m t inp.J inp.B inp.S inp.d' inp.baseCur inp.maxCur remBud inp.i inp.st ∧
      inp.jPtr + inp.J.encode.length < 2 ^ w ∧
      inp.sPtr + a < 2 ^ w ∧
      inp.yBuf + a + t < 2 ^ w ∧
      inp.stPtr + 5 < 2 ^ w ∧
      inp.mode < 2 ^ w ∧ inp.h < 2 ^ w ∧ p < 2 ^ w ∧ inp.d' < 2 ^ w ∧
      inp.maxCur + inp.tailR < 2 ^ w ∧
      2 < 2 ^ w⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.sPtr inp.S *
    Assn.list inp.yBuf (inp.st.Y ++ List.replicate (a + t - inp.st.Y.length) 0) *
    Assn.list inp.stPtr [inp.st.Y.length, inp.st.cur, inp.st.status, inp.st.outPtr, inp.st.tbl.length] *
    rocLoopWork inp.baseCur inp.st *
    Assn.free inp.st.cur (remBud + inp.tailR) *
    $ ((stepBud + 100 : ℕ) : ℤ)
  post := fun inp args r =>
    ⨆ st' : RocIterState,
    let t := rocBagTOp inp.h
    let p := rocBagPOp inp.h inp.m inp.e
    let q := rocStepQOp inp.h p
    let a := inp.S.length
    let remNext := rocRemBudOp T_fa b T_b C_rq C_ag inp.h p a inp.d' t (inp.i + 1) inp.J.size
    ⌜args = [inp.mode, inp.h, p, q, inp.d', inp.jPtr, inp.sPtr, a, inp.yBuf, inp.stPtr] ∧
      r = 0 ∧
      RocLoopInv inp.mode inp.h inp.m t inp.J inp.B inp.S inp.d' inp.baseCur inp.maxCur remNext (inp.i + 1) st'⌝ *
    rocLoopWork inp.baseCur st' *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.sPtr inp.S *
    Assn.list inp.yBuf (st'.Y ++ List.replicate (a + t - st'.Y.length) 0) *
    Assn.list inp.stPtr [st'.Y.length, st'.cur, st'.status, st'.outPtr, st'.tbl.length] *
    Assn.free st'.cur (remNext + inp.tailR)

private theorem rocProcessBagIter_meets {w : ℕ} {prog : Program} {f stepP : ℕ}
    {T_fa : ℕ × ℕ × ℕ → ℕ → ℕ} {b T_b C_rq : ℕ × ℕ × ℕ → ℕ} {C_ag : ℕ × ℕ → ℕ}
    (hproc : prog.procs[f]? = some (rocProcessBagIter stepP))
    (hstep : Meets w prog stepP (rocBagStepSpec w T_fa b T_b C_rq C_ag)) :
    Meets w prog f (rocProcessBagIterSpec w T_fa b T_b C_rq C_ag) := by
  have hstepOp := rocLoopStep_meets_opaque hstep
  clear hstep
  sep_enter ⟨mode, h, m, e, d', J, B, S, i, jPtr, sPtr, yBuf, stPtr, baseCur, maxCur, tailR, st⟩
    with hi hJ hSnd hcond hinv hjW hsW hyBufW hstW hmodeW hhW hpW hdW hmaxW hw2
  obtain ⟨_, hout_lo, hout_hi, hcur_hi, hYnd, hYlt, hSY, hYle, hAp, hs0, hs1, hs2, hstat_cases⟩ := hinv
  wr_set t := rocBagTOp h
  wr_set p := rocBagPOp h m e
  wr_set q := rocStepQOp h p
  wr_set a := S.length
  wr_set remBud := rocRemBudOp T_fa b T_b C_rq C_ag h p a d' t i J.size
  wr_set remNext := rocRemBudOp T_fa b T_b C_rq C_ag h p a d' t (i + 1) J.size
  wr_set stepBud := rocBagStepBudOp T_fa b T_b C_rq C_ag h p a d' (a + i) J.size
  have hrem_split : remBud = stepBud + remNext :=
    rocRemBudOp_step T_fa b T_b C_rq C_ag h p a d' t i J.size hi
  have ht2 : 2 ≤ t := by dsimp only [t]; rw [rocBagTOp_eq]; exact two_le_rowsOrCliqueT h
  have hst_split : Assn.list stPtr [st.Y.length, st.cur, st.status, st.outPtr, st.tbl.length] =
      (stPtr ↦ st.Y.length) * ((stPtr + 1) ↦ st.cur) * ((stPtr + 2) ↦ st.status) *
      ((stPtr + 3) ↦ st.outPtr) * ((stPtr + 4) ↦ st.tbl.length) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, mul_assoc]
  sep_apply hst_split
  sep_step -- status := mem[stPtr + 2]
  sep_step -- if status == 2
  · -- Active iteration (`st.status = 2`): call `stepP`
    obtain ⟨htbl_nil, hout_cur, hYlen_eq⟩ := hs2 (by wr_omega)
    have hwork_eq : rocLoopWork baseCur st = Assn.block baseCur (st.cur - baseCur) := by
      rw [rocLoopWork_eq, htbl_nil, hout_cur]; simp [Assn.block_zero]
    sep_apply hwork_eq
    sep_step -- yLen := mem[stPtr]
    sep_step -- cur := mem[stPtr + 1]
    have hY_split : Assn.list yBuf (st.Y ++ List.replicate (a + t - st.Y.length) 0) =
        Assn.list yBuf st.Y *
        Assn.list (yBuf + st.Y.length) (List.replicate (a + t - st.Y.length) 0) :=
      Assn.list_append yBuf st.Y _
    sep_apply hY_split
    sep_apply hst_split.symm
    have hst_pad_eq : Assn.list stPtr [st.Y.length, st.cur, st.status, st.outPtr, st.tbl.length] =
        Assn.list stPtr [st.Y.length, st.cur, 2, st.cur, 0] := by
      rw [show st.status = 2 by wr_omega, hout_cur, htbl_nil]; rfl
    sep_apply hst_pad_eq
    sep_apply (rocIterStepPad_eq yBuf a t st.Y.length baseCur st.cur stPtr).symm
    have hstepBud_eq : rocBagStepBudOp T_fa b T_b C_rq C_ag h p a d' st.Y.length J.size = stepBud := by
      rw [hYlen_eq]
    have hfree_step : Assn.free st.cur (remBud + tailR) =
        Assn.free st.cur (rocBagStepBudOp T_fa b T_b C_rq C_ag h p a d' st.Y.length J.size +
          (remNext + tailR)) := by
      congr 1; rw [hstepBud_eq]; wr_omega
    sep_apply hfree_step
    have hy_w : yBuf + st.Y.length < 2 ^ w := by wr_omega
    have hcur_step_w : st.cur + rocBagStepBudOp T_fa b T_b C_rq C_ag h p a d' st.Y.length J.size +
        (remNext + tailR) < 2 ^ w := by rw [hstepBud_eq]; wr_omega
    sep_step from (⟨mode, h, p, d', J, S, st.Y, remNext + tailR⟩ : RocBagStepInput)
      with _ hstLo hstHi hnextHi hst0 hstRes -- nextCur := stepP(...)
    clear hy_w hcur_step_w
    rw [hstepBud_eq] at hnextHi
    sep_apply (rocIterStepPad_eq yBuf a t st.Y.length baseCur st.cur stPtr)
    have hst_split2 : Assn.list stPtr [st.Y.length, st.cur, 2, st.cur, 0] =
        (stPtr ↦ st.Y.length) * ((stPtr + 1) ↦ st.cur) * ((stPtr + 2) ↦ 2) *
        ((stPtr + 3) ↦ st.cur) * ((stPtr + 4) ↦ 0) := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, mul_assoc]
    sep_apply hst_split2
    sep_step -- nStat := mem[cur]
    sep_step -- v1 := mem[cur + 1]
    sep_step -- v2 := mem[cur + 2]
    sep_step -- mem[stPtr + 1] := nextCur
    sep_step -- mem[stPtr + 2] := nStat
    sep_step -- if nStat == 2
    · -- New apex `val1`
      have hnew_ok : tbl = [] ∧ val1 < J.n ∧ val1 ∉ st.Y ∧
          ∃ M' : MinorModel, IsTopApexGrid J p val1 M' := by
        rcases hstRes with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨_, h1, h2, h3, h4⟩
        · wr_omega
        · wr_omega
        · exact ⟨h1, h2, h3, h4⟩
      obtain ⟨rfl, hu_lt, hu_notY, M_top, htop⟩ := hnew_ok
      have hremY_pos : a + t - st.Y.length = (a + t - (st.Y.length + 1)) + 1 := by wr_omega
      have hrep_cons : Assn.list (yBuf + st.Y.length) (List.replicate (a + t - st.Y.length) 0) =
          ((yBuf + st.Y.length) ↦ 0) *
          Assn.list (yBuf + st.Y.length + 1) (List.replicate (a + t - (st.Y.length + 1)) 0) := by
        rw [hremY_pos, List.replicate_succ, Assn.list_cons]
      sep_apply hrep_cons
      sep_step -- mem[yBuf + yLen] := v1
      sep_step -- mem[stPtr] := yLen + 1
      sep_step -- mem[stPtr + 3] := nextCur
      have hy_rejoin : Assn.list yBuf st.Y * ((yBuf + st.Y.length) ↦ val1) *
          Assn.list (yBuf + st.Y.length + 1) (List.replicate (a + t - (st.Y.length + 1)) 0) =
          Assn.list yBuf ((st.Y ++ [val1]) ++ List.replicate (a + t - (st.Y ++ [val1]).length) 0) := by
        rw [List.length_append, List.length_singleton, Assn.list_append, Assn.list_append,
          Assn.list_singleton, List.length_append, List.length_singleton, Nat.add_assoc, mul_assoc]
      sep_apply hy_rejoin
      sep_apply (show ((st.cur + 2) ↦ ([] : List ℕ).length) = ((st.cur + 2) ↦ 0) from rfl)
      sep_apply (rocLoop_merge_all (by wr_omega) hstLo (by simpa using hstHi))
      have hst'_work : Assn.block baseCur (nextCur - baseCur) =
          rocLoopWork baseCur { cur := nextCur, status := 2, outPtr := nextCur, tbl := [], Y := st.Y ++ [val1] } := by
        rw [rocLoopWork_eq]; simp
      sep_apply hst'_work
      have hst_fold : (stPtr ↦ (st.Y.length + 1)) * ((stPtr + 1) ↦ nextCur) * ((stPtr + 2) ↦ 2) *
          ((stPtr + 3) ↦ nextCur) * ((stPtr + 4) ↦ 0) =
          Assn.list stPtr [(st.Y ++ [val1]).length, nextCur, 2, nextCur, ([] : List ℕ).length] := by
        simp only [List.length_append, List.length_singleton, List.length_nil, Assn.list_cons, Assn.list_nil,
          mul_one, Nat.add_assoc, mul_assoc]
      sep_apply hst_fold
      have hbig : IsBigGridApex J B t m val1 := by
        have htop' : IsTopApexGrid J (t * t * max m (e + 1)) val1 M_top := by
          simpa only [p, t, rocBagPOp_eq, rocBagTOp_eq] using htop
        exact isBigGridApex_of_topApexGrid (by wr_omega) hcond.2.2.2.2.2.1 htop'
      sep_step -- return 0
      · dsimp only [stepBud, t, p, a] at *; rw [hstepBud_eq]; wr_omega
      · dsimp only [RocLoopInv, t, p, a, remBud, remNext, stepBud] at *
        refine ⟨by wr_omega, by wr_omega, by simp, by wr_omega, ?_, ?_, ?_, ?_, ?_,
          fun h0 => by wr_omega, fun h1 => by wr_omega, fun _ => ⟨rfl, rfl, by simp; wr_omega⟩,
          Or.inr (Or.inr rfl)⟩
        · exact List.nodup_append.mpr ⟨hYnd, List.nodup_singleton _, fun x hx y hy hEq => by
            rw [List.mem_singleton] at hy; subst hy; subst hEq; exact hu_notY hx⟩
        · intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hYlt v hv
          · rw [List.mem_singleton] at hv; subst hv; exact hu_lt
        · intro v hv; rw [List.toFinset_append, Finset.mem_union]; exact Or.inl (hSY hv)
        · simp; wr_omega
        · intro u hu
          simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_singleton] at hu
          rcases hu.1 with huY | rfl
          · exact hAp u (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr huY, by simp [hu.2]⟩)
          · exact hbig
    · -- Stopped (`nStat = 0` or `nStat = 1`)
      sep_apply hY_split.symm
      sep_step -- if nStat == 0
      · -- Folio found (`status = 0`)
        have hval1_eq : val1 = outPtr := hst0 (by wr_omega)
        have hfol_ok : IsRocQueryOutput mode J S d' tbl := by
          rcases hstRes with ⟨_, hok⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
          · exact hok
          · wr_omega
          · wr_omega
        sep_step -- mem[stPtr + 3] := v1
        sep_step -- mem[stPtr + 4] := v2
        sep_apply (rocLoop_merge_prefix (by wr_omega) hstLo)
        have hst'_work : Assn.block baseCur (outPtr - baseCur) * Assn.list outPtr tbl *
            Assn.block (outPtr + tbl.length) (nextCur - (outPtr + tbl.length)) =
            rocLoopWork baseCur { cur := nextCur, status := 0, outPtr := outPtr, tbl := tbl, Y := st.Y } := by
          rw [rocLoopWork_eq]
        sep_apply hst'_work
        rw [hval1_eq]
        have hst_fold : (stPtr ↦ st.Y.length) * ((stPtr + 1) ↦ nextCur) * ((stPtr + 2) ↦ 0) *
            ((stPtr + 3) ↦ outPtr) * ((stPtr + 4) ↦ tbl.length) =
            Assn.list stPtr [st.Y.length, nextCur, 0, outPtr, tbl.length] := by
          simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, mul_assoc]
        sep_apply hst_fold
        sep_step -- return 0
        · dsimp only [stepBud, t, p, a] at *; rw [hstepBud_eq]; wr_omega
        · dsimp only [RocLoopInv, t, p, a, remBud, remNext, stepBud] at *
          exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, hYnd, hYlt, hSY, by wr_omega, hAp,
            fun _ => hfol_ok, fun h1 => by wr_omega, fun h2 => by wr_omega, Or.inl rfl⟩
      · -- Clique found (`status = 1`)
        have hcliq_ok : status = 1 ∧ tbl = [] ∧ (completeGraph h).HasMinor J := by
          rcases hstRes with ⟨hEq, _⟩ | ⟨h1, h2, h3⟩ | ⟨hEq, _⟩
          · wr_omega
          · exact ⟨h1, h2, h3⟩
          · wr_omega
        obtain ⟨rfl, rfl, hKh⟩ := hcliq_ok
        sep_step -- mem[stPtr + 3] := nextCur
        sep_apply (show ((st.cur + 2) ↦ ([] : List ℕ).length) = ((st.cur + 2) ↦ 0) from rfl)
        sep_apply (rocLoop_merge_all (by wr_omega) hstLo (by simpa using hstHi))
        have hst'_work : Assn.block baseCur (nextCur - baseCur) =
            rocLoopWork baseCur { cur := nextCur, status := 1, outPtr := nextCur, tbl := [], Y := st.Y } := by
          rw [rocLoopWork_eq]; simp
        sep_apply hst'_work
        have hst_fold : (stPtr ↦ st.Y.length) * ((stPtr + 1) ↦ nextCur) * ((stPtr + 2) ↦ 1) *
            ((stPtr + 3) ↦ nextCur) * ((stPtr + 4) ↦ 0) =
            Assn.list stPtr [st.Y.length, nextCur, 1, nextCur, ([] : List ℕ).length] := by
          simp only [List.length_nil, Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, mul_assoc]
        sep_apply hst_fold
        sep_step -- return 0
        · dsimp only [stepBud, t, p, a] at *; rw [hstepBud_eq]; wr_omega
        · dsimp only [RocLoopInv, t, p, a, remBud, remNext, stepBud] at *
          exact ⟨by wr_omega, by wr_omega, by simp, by wr_omega, hYnd, hYlt, hSY, by wr_omega, hAp,
            fun h0 => by wr_omega, fun _ => ⟨rfl, rfl, hKh⟩, fun h2 => by wr_omega, Or.inr (Or.inl rfl)⟩
  · -- Inactive iteration (`st.status ≠ 2`): discard `stepBud` free cells and return 0
    sep_apply hst_split.symm
    have hfree_drop : Assn.free st.cur (remBud + tailR) ≤
        Assn.free st.cur (remNext + tailR) * Assn.gc := by
      rw [show remBud + tailR = (remNext + tailR) + stepBud by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_list _ _).le_gc
    sep_apply hfree_drop
    sep_step -- return 0
    dsimp only [t, p, a, remBud, remNext, stepBud] at *
    exact ⟨by wr_omega, hout_lo, hout_hi, by wr_omega, hYnd, hYlt, hSY, by wr_omega, hAp, hs0, hs1,
      fun h2 => by wr_omega, hstat_cases⟩

private theorem rocProcessBag_meets {w : ℕ} {prog : Program}
    {f copyP iterP : ℕ}
    {T_fa : ℕ × ℕ × ℕ → ℕ → ℕ} {b T_b C_rq : ℕ × ℕ × ℕ → ℕ} {C_ag : ℕ × ℕ → ℕ}
    (hproc : prog.procs[f]? = some (rocProcessBag copyP iterP))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hiter : Meets w prog iterP (rocProcessBagIterSpec w T_fa b T_b C_rq C_ag)) :
    Meets w prog f (rocProcessBagSpec w fun q N =>
      rocProcessBagBudOp T_fa b T_b C_rq C_ag q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 N) := by
  sep_enter ⟨mode, h, m, e, d', J, B, S, r⟩
    with hJ hSnd hcond hjW hsW hmodeW hhW hpW hdW hhpW
  rw [← rocBagPOp_eq h m e] at hpW ⊢
  rw [← rocBagTOp_eq h] at ⊢
  rw [← rocStepQOp_eq h (rocBagPOp h m e)]
  wr_set t := rocBagTOp h
  wr_set p := rocBagPOp h m e
  wr_set q := rocStepQOp h p
  wr_set a := S.length
  wr_set bud := rocProcessBagBudOp T_fa b T_b C_rq C_ag h m e a d' J.size
  wr_set allSteps := rocRemBudOp T_fa b T_b C_rq C_ag h p a d' t 0 J.size
  have hbud_eq : bud = allSteps + 160 * (a + t) + 350 := by
    rw [show bud = rocProcessBagBud T_fa b T_b C_rq C_ag h m e a d' J.size from rocProcessBagBudOp_eq ..,
      show allSteps = rocBagStepsRemBud T_fa b T_b C_rq C_ag h p a d' t 0 J.size from rocRemBudOp_eq ..]
    dsimp only [t, p]; rw [rocBagPOp_eq, rocBagTOp_eq]; rfl
  have hw2 : 2 < 2 ^ w := by wr_omega
  have ht2 : 2 ≤ t := by dsimp only [t]; rw [rocBagTOp_eq]; exact two_le_rowsOrCliqueT h
  have hSlt : ∀ v ∈ S, v < J.n := fun v hv =>
    Finset.mem_range.mp (hcond.2.1 (hcond.2.2.1 (List.mem_toFinset.mpr hv)))
  wr_set pSt := hp + 3
  wr_set pYBuf := hp + 8
  wr_set baseCur := pYBuf + a + t
  wr_set maxCur := baseCur + allSteps
  wr_set slack := bud - (8 + a + t + allSteps)
  have hfree_split : Assn.free hp (bud + r) =
      Assn.free hp 3 *
      ((pSt ↦ 0) * ((pSt + 1) ↦ 0) * ((pSt + 2) ↦ 0) * ((pSt + 3) ↦ 0) * ((pSt + 4) ↦ 0)) *
      Assn.list pYBuf (List.replicate a 0) *
      Assn.list (pYBuf + a) (List.replicate t 0) *
      Assn.free baseCur (allSteps + (slack + r)) := by
    have hsum : bud + r = 3 + (5 + (a + (t + (allSteps + (slack + r))))) := by dsimp only [slack]; wr_omega
    rw [hsum, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
    have h5 : Assn.free pSt 5 =
        (pSt ↦ 0) * ((pSt + 1) ↦ 0) * ((pSt + 2) ↦ 0) * ((pSt + 3) ↦ 0) * ((pSt + 4) ↦ 0) := by
      simp only [show (5 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 from rfl, Assn.free_succ, Assn.free_zero,
        mul_one, Nat.add_assoc, mul_assoc]
    rw [show hp + 3 = pSt from rfl, h5, show pSt + 5 = pYBuf from rfl]
    change Assn.free hp 3 *
        (((pSt ↦ 0) * ((pSt + 1) ↦ 0) * ((pSt + 2) ↦ 0) * ((pSt + 3) ↦ 0) * ((pSt + 4) ↦ 0)) *
          (Assn.list pYBuf (List.replicate a 0) *
            (Assn.list (pYBuf + a) (List.replicate t 0) *
              Assn.free baseCur (allSteps + (slack + r))))) = _
    ac_rfl
  sep_apply hfree_split
  clear hfree_split
  sep_step -- stPtr := hp + 3
  sep_step -- yBuf := hp + 8
  sep_step from (S, List.replicate a 0) -- copyP(sPtr, yBuf, a)
  sep_apply (show Assn.list pYBuf S * Assn.list (pYBuf + a) (List.replicate t 0) =
      Assn.list pYBuf (S ++ List.replicate (a + t - S.length) 0) by
    rw [Assn.list_append, show a + t - S.length = t by dsimp only [a]; wr_omega])
  sep_step -- baseCur := yBuf + a + t
  sep_step -- mem[stPtr] := a
  sep_step -- mem[stPtr + 1] := baseCur
  sep_step -- mem[stPtr + 2] := 2
  sep_step -- mem[stPtr + 3] := baseCur
  sep_step -- mem[stPtr + 4] := 0
  sep_apply (show (pSt ↦ a) * ((pSt + 1) ↦ baseCur) * ((pSt + 2) ↦ 2) *
      ((pSt + 3) ↦ baseCur) * ((pSt + 4) ↦ 0) =
      Assn.list pSt [S.length, baseCur, 2, baseCur, ([] : List ℕ).length] by
    simp only [Assn.list_cons, Assn.list_nil, List.length_nil, mul_one, Nat.add_assoc, mul_assoc, a])
  sep_apply (show Assn.free baseCur (allSteps + (slack + r)) =
      rocLoopWork baseCur { cur := baseCur, status := 2, outPtr := baseCur, tbl := [], Y := S } *
      Assn.free baseCur (allSteps + (slack + r)) by
    rw [rocLoopWork_eq]; simp)
  -- Loop `for i in 0 .. t` with a single `iterP` call!
  sep_for (fun i (st : RocIterState) =>
    let remBud := rocRemBudOp T_fa b T_b C_rq C_ag h p a d' t i J.size
    ⟨[mode, h, t, p, q, d', jPtr, sPtr, a, hp, pSt, pYBuf, 0, baseCur, i, 0, 0, 0, 0],
     RocLoopInv mode h m t J B S d' baseCur maxCur remBud i st,
     (remBud + 115 * (t - i) + 80 : ℤ),
     [rocLoopWork baseCur st,
      Assn.free hp 3,
      Assn.list jPtr J.encode,
      Assn.list sPtr S,
      Assn.list pYBuf (st.Y ++ List.replicate (a + t - st.Y.length) 0),
      Assn.list pSt [st.Y.length, st.cur, st.status, st.outPtr, st.tbl.length],
      Assn.free st.cur (remBud + (slack + r))]⟩) with st
  · -- Loop body: just call `iterP`!
    wr_set remBud := rocRemBudOp T_fa b T_b C_rq C_ag h p a d' t i J.size
    wr_set remNext := rocRemBudOp T_fa b T_b C_rq C_ag h p a d' t (i + 1) J.size
    wr_set stepBud := rocBagStepBudOp T_fa b T_b C_rq C_ag h p a d' (a + i) J.size
    have hrem_split : remBud = stepBud + remNext :=
      rocRemBudOp_step T_fa b T_b C_rq C_ag h p a d' t i J.size hhi
    have hyW : pYBuf + a + t < 2 ^ w := by dsimp only [pYBuf, pSt]; wr_omega
    have hstW : pSt + 5 < 2 ^ w := by dsimp only [pSt]; wr_omega
    have hmaxW : maxCur + (slack + r) < 2 ^ w := by dsimp only [maxCur, baseCur, pYBuf, slack]; wr_omega
    sep_step from (⟨mode, h, m, e, d', J, B, S, i, jPtr, sPtr, pYBuf, pSt, baseCur, maxCur,
      slack + r, st⟩ : RocIterInput) with _ hr0 hinv' -- ign := iterP(...)
    clear hyW hstW hmaxW
    dsimp only [remBud, remNext, stepBud, t, p, a] at *
    wr_omega
  · -- Post-loop (`i = t`)
    obtain ⟨_, hout_lo, hout_hi, hcur_hi, hYnd, hYlt, hSY, hYle, hAp, hs0, hs1, hs2, hstat_cases⟩ := hinv
    rw [rocRemBudOp_end] at *
    have h3 : Assn.free hp 3 = (hp ↦ 0) * ((hp + 1) ↦ 0) * ((hp + 2) ↦ 0) := by
      simp only [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one, mul_assoc]
    sep_apply h3
    sep_apply (rocLoopWork_eq baseCur st)
    have hst_split : Assn.list pSt [st.Y.length, st.cur, st.status, st.outPtr, st.tbl.length] =
        (pSt ↦ st.Y.length) * ((pSt + 1) ↦ st.cur) * ((pSt + 2) ↦ st.status) *
        ((pSt + 3) ↦ st.outPtr) * ((pSt + 4) ↦ st.tbl.length) := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, mul_assoc]
    sep_apply hst_split
    sep_step -- cur := mem[stPtr + 1]
    sep_step -- status := mem[stPtr + 2]
    sep_step -- outPtr := mem[stPtr + 3]
    sep_step -- outLen := mem[stPtr + 4]
    sep_apply hst_split.symm
    have hfree_end : Assn.free st.cur (0 + (slack + r)) ≤ Assn.free st.cur r * Assn.gc := by
      rw [show 0 + (slack + r) = r + slack by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_list _ _).le_gc
    have hpre_blk : Assn.list pSt [st.Y.length, st.cur, st.status, st.outPtr, st.tbl.length] *
        Assn.list pYBuf (st.Y ++ List.replicate (a + t - st.Y.length) 0) *
        Assn.block baseCur (st.outPtr - baseCur) ≤
        Assn.block (hp + 3) (st.outPtr - (hp + 3)) := by
      have hlen : (st.Y ++ List.replicate (a + t - st.Y.length) 0).length = a + t := by simp; wr_omega
      calc _ ≤ Assn.block pSt 5 * Assn.block pYBuf (a + t) * Assn.block baseCur (st.outPtr - baseCur) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (list_le_block_of_len rfl) (list_le_block_of_len hlen)) le_rfl
        _ = Assn.block (hp + 3) (st.outPtr - (hp + 3)) := by
          dsimp only [baseCur, pYBuf, pSt]
          rw [block_chain (by wr_omega) rfl, block_chain (by wr_omega) rfl]; congr 1; wr_omega
    sep_step -- if status == 0
    · -- Folio branch (`status == 0`)
      have hfol_ok := hs0 (by wr_omega)
      sep_step -- mem[hp] := 0
      sep_step -- mem[hp + 1] := outPtr
      sep_step -- mem[hp + 2] := outLen
      sep_apply hpre_blk
      sep_apply hfree_end
      dsimp only [q, p, t]; rw [rocStepQOp_eq, rocBagPOp_eq, rocBagTOp_eq]
      sep_step -- return cur
      · dsimp only [maxCur, baseCur, pYBuf, pSt, slack, bud, allSteps, a] at *; wr_omega
    · -- Clique branch (`status == 1` or `status == 2` at `i = t`)
      have hKh_and_nil : st.tbl = [] ∧ st.outPtr = st.cur ∧ (completeGraph h).HasMinor J := by
        rcases hstat_cases with h0 | h1 | h2
        · wr_omega
        · exact hs1 h1
        · obtain ⟨htbl, hout, hYlen⟩ := hs2 h2
          have hYlen' : st.Y.length = S.length + rowsOrCliqueT h := by
            simpa only [t, rocBagTOp_eq] using hYlen
          have hAp' : ∀ u ∈ st.Y.toFinset \ S.toFinset, IsBigGridApex J B (rowsOrCliqueT h) m u := by
            simpa only [t, rocBagTOp_eq] using hAp
          exact ⟨htbl, hout, completeGraph_hasMinor_of_peeled hJ hSnd hYnd hcond hSY hYlen' hAp'⟩
      obtain ⟨htbl_nil, hout_cur, hKh⟩ := hKh_and_nil
      rw [htbl_nil] at hpre_blk ⊢
      rw [hout_cur] at hpre_blk hout_lo ⊢
      sep_step -- mem[hp] := 1
      sep_step -- mem[hp + 1] := cur
      sep_step -- mem[hp + 2] := 0
      sep_apply (show ((hp + 2) ↦ 0) = ((hp + 2) ↦ ([] : List ℕ).length) from rfl)
      sep_apply hpre_blk
      sep_apply hfree_end
      dsimp only [q, p, t]; rw [rocStepQOp_eq, rocBagPOp_eq, rocBagTOp_eq]
      sep_step -- return cur
      · dsimp only [maxCur, baseCur, pYBuf, pSt, slack, bud, allSteps, a] at *; wr_omega
  · -- Loop entry invariant (`i = 0`)
    dsimp only [RocLoopInv]
    exact ⟨Nat.zero_le _, le_rfl, by simp, le_rfl, hSnd, hSlt, Finset.Subset.rfl,
      by wr_omega, fun _ h => by simp at h, fun h0 => by wr_omega,
      fun h1 => by wr_omega, fun _ => ⟨rfl, rfl, by simp⟩, Or.inr (Or.inr rfl)⟩

/-! ## Section 4: Linked deterministic module `rocProcessBag_of_contracts` -/

/-- Entry module for `rocBagStep`, `rocProcessBagIter`, and `rocProcessBag`, parameterized by the
prefixed callee names for the apex-or-folio step of Lemma 14.1 (`faMain`, `faBound`) and the runtime
MSO₂ folio query (`rqFolio`). -/
def rocBagLoopTopMod (faMain faBound rqFolio : String) : Module String :=
  ⟨[("rocBagStep", fun idx => rocBagStep (idx faMain) (idx faBound) (idx rqFolio) (idx "rocBagTryApex")),
    ("rocProcessBagIter", fun idx => rocProcessBagIter (idx "rocBagStep")),
    ("rocProcessBag", fun idx => rocProcessBag (idx "copy") (idx "rocProcessBagIter"))]⟩

theorem rocBagLoopTopMod_noRand (faMain faBound rqFolio : String) :
    (rocBagLoopTopMod faMain faBound rqFolio).NoRand := by
  unfold rocBagLoopTopMod; wram_no_rand

/-- **Per-bag peeling module contract (`rocProcessBag_of_contracts`):**
from `FolioApexContract` (the apex-or-folio step of Lemma 14.1) and `Mso.BagQueryContract` (Lemma
11.3), together with the unconditional `apexGrid_contract` (`[KPS, Lemma 5.7]`), builds one
deterministic parameter-free `Module String` whose `"rocProcessBag"` entry meets
`rocProcessBagSpec w T_bag` for an `AlmostLinear` budget `T_bag`. -/
theorem rocProcessBag_of_contracts (hFA : FolioApexContract) (hBQ : Mso.BagQueryContract) :
    ∃ (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ),
      AlmostLinear T_bag ∧
      ∃ (mod : Module String) (entry : String),
        mod.NoRand ∧ mod.names.Nodup ∧ entry ∈ mod.names ∧
        ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
          Meets w prog (idx entry) (rocProcessBagSpec w T_bag) := by
  obtain ⟨T_fa, b, T_b, _, _, _, _, hTfa, hb, hTb, _, _, _,
    faMod, faMain, faBound, _, hfaNR, hfaND, _, _, _, hfaMeets⟩ := hFA
  obtain ⟨C_rq, hCrq, rqMod, rqEntry, hrqNR, hrqND, _, hrqMeets⟩ := rocQueryFolio_of_bagQuery hBQ
  obtain ⟨C_ag, _, hCag, _, agMod, agEntry, _, hagNR, hagND, _, _, hagMeets⟩ := apexGrid_contract
  let baseMod : Module String :=
    ⟨(rocBagLoopTopMod ("fa." ++ faMain) ("fa." ++ faBound) ("rq." ++ rqEntry)).procs ++
      (rocBagApexMod ("ag." ++ agEntry)).procs ++
      rocBagPrepMod.procs ++
      rocRowPrepMod.procs ++
      Wram.inducedMod.procs ++
      WordRAM.Std.arrayMod.procs⟩
  let mod : Module String :=
    ⟨(renameModule ("fa." ++ ·) faMod).procs ++
      (renameModule ("rq." ++ ·) rqMod).procs ++
      (renameModule ("ag." ++ ·) agMod).procs ++
      baseMod.procs⟩
  have hbaseNR : baseMod.NoRand := by
    intro q hq idx
    simp only [baseMod, List.mem_append] at hq
    rcases hq with (((((h | h) | h) | h) | h) | h)
    · exact rocBagLoopTopMod_noRand _ _ _ q h idx
    · exact rocBagApexMod_noRand _ q h idx
    · exact rocBagPrepMod_noRand q h idx
    · exact rocRowPrepMod_noRand q h idx
    · exact Wram.inducedMod_noRand q h idx
    · exact (by unfold WordRAM.Std.arrayMod; wram_no_rand : WordRAM.Std.arrayMod.NoRand) q h idx
  have hmodNR : mod.NoRand := by
    intro q hq idx
    simp only [mod, List.mem_append] at hq
    rcases hq with (((h | h) | h) | h)
    · exact renameModule_noRand ("fa." ++ ·) hfaNR q h idx
    · exact renameModule_noRand ("rq." ++ ·) hrqNR q h idx
    · exact renameModule_noRand ("ag." ++ ·) hagNR q h idx
    · exact hbaseNR q h idx
  have hbaseNames : baseMod.names =
      ["rocBagStep", "rocProcessBagIter", "rocProcessBag",
       "rocBagBuildOffGraph", "rocBagMapOffModel", "rocBagTryApexSetup", "rocBagTryApex",
       "rocBuildNewEid", "rocMapDedupBranch", "rocUnpackMapModel",
       "rocMarkVal", "rocMapCopy", "rocBuildNewId", "rocBuildVLabel",
       "rocUnpackMappedTD", "rocParseVLists", "gfBranchBfsOne", "rocRunBranchBfs", "rocEmitWitness",
       "inducedSubgraph", "growEdgeKeep", "growSubgraph",
       "copy", "copyDown", "fill", "equal", "reverse", "sum", "argmax", "prefixSums", "copySlice"] := rfl
  have hbaseND : baseMod.names.Nodup := by
    rw [hbaseNames]; exact nodup_of_check (by decide)
  have hpref_inj : ∀ p : String, Function.Injective (p ++ ·) := fun p a b h => by
    have := congrArg String.toList h
    simp only [String.toList_append, List.append_cancel_left_eq] at this
    exact String.ext this
  have hpref3 : ∀ (p : String) (s : String), p.toList.length = 3 → (p ++ s).toList.take 3 = p.toList := by
    intro p s hp
    rw [String.toList_append, List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)]
  have hbaseNoFa : ∀ s ∈ baseMod.names, s.toList.take 3 ≠ "fa.".toList := by
    rw [hbaseNames]; decide
  have hbaseNoRq : ∀ s ∈ baseMod.names, s.toList.take 3 ≠ "rq.".toList := by
    rw [hbaseNames]; decide
  have hbaseNoAg : ∀ s ∈ baseMod.names, s.toList.take 3 ≠ "ag.".toList := by
    rw [hbaseNames]; decide
  have hmodND : mod.names.Nodup := by
    have hnames : mod.names =
        (renameModule ("fa." ++ ·) faMod).names ++
        (renameModule ("rq." ++ ·) rqMod).names ++
        (renameModule ("ag." ++ ·) agMod).names ++
        baseMod.names := by
      simp [mod, Module.names]
    rw [hnames, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨renameModule_names_nodup (hpref_inj "fa.") hfaND,
              renameModule_names_nodup (hpref_inj "rq.") hrqND, ?_⟩,
             renameModule_names_nodup (hpref_inj "ag.") hagND, ?_⟩,
            hbaseND, ?_⟩
    · intro x hx y hy hEq
      rw [renameModule_names, List.mem_map] at hx hy
      obtain ⟨a, _, rfl⟩ := hx; obtain ⟨c, _, rfl⟩ := hy
      have htake := congrArg (fun s => s.toList.take 3) hEq
      rw [hpref3 "fa." a rfl, hpref3 "rq." c rfl] at htake
      exact absurd htake (by decide)
    · intro x hx y hy hEq
      rw [List.mem_append, renameModule_names, renameModule_names, List.mem_map, List.mem_map] at hx
      rw [renameModule_names, List.mem_map] at hy
      obtain ⟨c, _, rfl⟩ := hy
      rcases hx with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
      · have htake := congrArg (fun s => s.toList.take 3) hEq
        rw [hpref3 "fa." a rfl, hpref3 "ag." c rfl] at htake
        exact absurd htake (by decide)
      · have htake := congrArg (fun s => s.toList.take 3) hEq
        rw [hpref3 "rq." a rfl, hpref3 "ag." c rfl] at htake
        exact absurd htake (by decide)
    · intro x hx y hy hEq
      subst hEq
      rw [List.mem_append, List.mem_append, renameModule_names, renameModule_names,
        renameModule_names, List.mem_map, List.mem_map, List.mem_map] at hx
      rcases hx with (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩
      · exact hbaseNoFa _ hy (hpref3 "fa." a rfl)
      · exact hbaseNoRq _ hy (hpref3 "rq." a rfl)
      · exact hbaseNoAg _ hy (hpref3 "ag." a rfl)
  refine ⟨fun q N => rocProcessBagBud T_fa b T_b C_rq C_ag q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 N,
    almostLinear_rocProcessBagBud hTfa hb hTb hCrq hCag,
    mod, "rocProcessBag", hmodNR, hmodND, ?_, ?_⟩
  · simp [mod, baseMod, rocBagLoopTopMod, Module.names]
  · intro w prog idx hpl
    have hpl_fa : faMod.Placed prog (idx ∘ ("fa." ++ ·)) :=
      placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
    have hpl_rq : rqMod.Placed prog (idx ∘ ("rq." ++ ·)) :=
      placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
    have hpl_ag : agMod.Placed prog (idx ∘ ("ag." ++ ·)) :=
      placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
    have hpl_top : (rocBagLoopTopMod ("fa." ++ faMain) ("fa." ++ faBound) ("rq." ++ rqEntry)).Placed prog idx :=
      fun n b h => hpl n b (by simp [mod, baseMod, h])
    have hpl_apex : (rocBagApexMod ("ag." ++ agEntry)).Placed prog idx :=
      fun n b h => hpl n b (by simp [mod, baseMod, h])
    have hpl_bp : rocBagPrepMod.Placed prog idx :=
      fun n b h => hpl n b (by simp [mod, baseMod, h])
    have hpl_rp : rocRowPrepMod.Placed prog idx :=
      fun n b h => hpl n b (by simp [mod, baseMod, h])
    have hpl_ind : Wram.inducedMod.Placed prog idx :=
      fun n b h => hpl n b (by simp [mod, baseMod, h])
    have hpl_arr : WordRAM.Std.arrayMod.Placed prog idx :=
      fun n b h => hpl n b (by simp [mod, baseMod, h])
    have hfa_all := hfaMeets w prog (idx ∘ ("fa." ++ ·)) hpl_fa
    have hrq_m := hrqMeets w prog (idx ∘ ("rq." ++ ·)) hpl_rq
    have hag_m := (hagMeets w prog (idx ∘ ("ag." ++ ·)) hpl_ag).1
    have hcopy_m : Meets w prog (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10) :=
      copy_meets (WordRAM.Std.arrayMod_get hpl_arr (n := "copy") (s := WordRAM.Std.copy) (by simp [WordRAM.Std.arrayMod]))
    have hfill_m : Meets w prog (idx "fill") ((fillSpec w).withCost fun x _ => 20 * x.1.length + 20) :=
      (fill_meets (WordRAM.Std.arrayMod_get hpl_arr (n := "fill") (s := WordRAM.Std.fill) (by simp [WordRAM.Std.arrayMod]))).withCost_mono
        (fun x _ => by wr_omega)
    have hmark_m := rocMarkVal_meets (w := w) (hpl_rp.get (n := "rocMarkVal") (b := fun _ => rocMarkVal) (by simp [rocRowPrepMod]))
    have hmap_m := rocMapCopy_meets (w := w) (hpl_rp.get (n := "rocMapCopy") (b := fun _ => rocMapCopy) (by simp [rocRowPrepMod]))
    have hnid_m := rocBuildNewId_meets (w := w) (hpl_rp.get (n := "rocBuildNewId") (b := fun _ => rocBuildNewId) (by simp [rocRowPrepMod]))
    have hneid_m := rocBuildNewEid_meets (w := w) (hpl_bp.get (n := "rocBuildNewEid") (b := fun _ => rocBuildNewEid) (by simp [rocBagPrepMod]))
    have hdedup_m := rocMapDedupBranch_meets (w := w) (hpl_bp.get (n := "rocMapDedupBranch") (b := fun _ => rocMapDedupBranch) (by simp [rocBagPrepMod]))
    have hunpack_m := rocUnpackMapModel_meets (w := w)
      (hpl_bp.get (n := "rocUnpackMapModel") (b := fun i => rocUnpackMapModel (i "rocMapDedupBranch") (i "rocMapCopy")) (by simp [rocBagPrepMod]))
      hdedup_m hmap_m
    have hind_m : 1 < 2 ^ w → Meets w prog (idx "inducedSubgraph")
        ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m) := fun hw1 =>
      Wram.inducedSubgraph_meets hw1
        (hpl_ind.get (n := "inducedSubgraph") (b := fun _ => Wram.inducedSubgraph) (by simp [Wram.inducedMod]))
    have hoff_m := rocBagBuildOffGraph_meets (w := w)
      (hpl_apex.get (n := "rocBagBuildOffGraph") (b := fun i => rocBagBuildOffGraph (i "fill") (i "rocMarkVal") (i "inducedSubgraph")) (by simp [rocBagApexMod]))
      hfill_m hmark_m hind_m
    have hmapMod_m := rocBagMapOffModel_meets (w := w)
      (hpl_apex.get (n := "rocBagMapOffModel") (b := fun i => rocBagMapOffModel (i "rocBuildNewId") (i "rocBuildNewEid") (i "rocUnpackMapModel")) (by simp [rocBagApexMod]))
      hnid_m hneid_m hunpack_m
    have hsetup_m := rocBagTryApexSetup_meets (w := w)
      (hpl_apex.get (n := "rocBagTryApexSetup") (b := fun i => rocBagTryApexSetup (i "rocBagBuildOffGraph") (i "rocBagMapOffModel")) (by simp [rocBagApexMod]))
      hoff_m hmapMod_m
    have hta_m := rocBagTryApex_meets (w := w)
      (hpl_apex.get (n := "rocBagTryApex") (b := fun i => rocBagTryApex (i "rocBagTryApexSetup") (i ("ag." ++ agEntry))) (by simp [rocBagApexMod]))
      hsetup_m hag_m
    have hstep_m := rocBagStep_meets (w := w)
      (hpl_top.get (n := "rocBagStep") (b := fun i => rocBagStep (i ("fa." ++ faMain)) (i ("fa." ++ faBound)) (i ("rq." ++ rqEntry)) (i "rocBagTryApex")) (by simp [rocBagLoopTopMod]))
      hfa_all.1 hfa_all.2.1 hrq_m hta_m
    have hiter_m := rocProcessBagIter_meets (w := w)
      (hpl_top.get (n := "rocProcessBagIter") (b := fun i => rocProcessBagIter (i "rocBagStep")) (by simp [rocBagLoopTopMod]))
      hstep_m
    have hproc_m := rocProcessBag_meets (w := w)
      (hpl_top.get (n := "rocProcessBag") (b := fun i => rocProcessBag (i "copy") (i "rocProcessBagIter")) (by simp [rocBagLoopTopMod]))
      hcopy_m hiter_m
    simpa [rocProcessBagBudOp_eq] using hproc_m

end MinorDecomp
