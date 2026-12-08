module

public import MinorDecomp.Rim.RimTrace
public import MinorDecomp.Rim.SquareTemplates
public import MinorDecomp.Drivers.ForcingBound
public import MinorDecomp.Folio.PartrecEntries
import Mathlib.Computability.Primrec.List
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Almost-linear budget, computable threshold, and universal emitters for `FindRim`

This file provides the parameter-accounting and computability layer of `FindRimContract`
(Theorem 9.1):
1. Computable parameter functions `rimGridN`, `rimKMiss`, `rimKDyn`, `rimKBq`, and primitivity
   of `(permittedPairFormula d).encode` and `(squareGridDynFormula p).encode`.
2. Global almost-linear budget `rimBudget`, computable threshold `rimThreshold`, and polynomial
   bound `rimBudget_le_pow` above `rimThreshold`.
3. Turnkey `PartrecEval` / `RocRowFormula` modules for `rimKMiss`, `squareGridDynFormula`, and
   `permittedPairFormula`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Mso MinorDecomp.Dyn

/-! ## Part 1: Parameter functions, budget, and threshold -/

@[expose] public section

/-- Grid parameter `n_g = (2 * p * (h + 2))^2` passed to `planarForcingBound` in Theorem 9.1. -/
def rimGridN (d b : ℕ) : ℕ :=
  let p := rimParam d b
  (2 * p * (hParam p + 2)) ^ 2

/-- Miss treewidth bound `k_miss = planarForcingBound n_g` of Claim 9.E. -/
def rimKMiss (d b : ℕ) : ℕ :=
  planarForcingBound (rimGridN d b)

/-- Dynamic MSO₂ and `WidthTest` treewidth parameter `k_dyn = k_miss + 1`. -/
def rimKDyn (d b : ℕ) : ℕ :=
  rimKMiss d b + 1

/-- `BagQuery` treewidth parameter `k_bq = widthTestBound k_dyn = 3 * (k_dyn + 1)`. -/
def rimKBq (d b : ℕ) : ℕ :=
  widthTestBound (rimKDyn d b)

/-- Parameter-dependent overhead (independent of `N`) for `kMiss` evaluation and formula emission. -/
def rimParamOverhead (T_km T_sq T_perm : ℕ × ℕ → ℕ) (d b : ℕ) : ℕ :=
  rimKBq d b + T_km (d, b) + T_sq (d, b) + T_perm (d, b) + 5000

/-- Global time and space budget `T_rim (d, b) N` of `findRimEntry`. -/
noncomputable def rimBudget
    (T_km T_sq T_perm : ℕ × ℕ → ℕ)
    (c_dyn : ℕ × ℕ × List ℕ → ℕ) (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ)
    (q : ℕ × ℕ) (N : ℕ) : ℕ :=
  let d := q.1
  let b := q.2
  let p := rimParam d b
  let k_dyn := rimKDyn d b
  let k_bq := rimKBq d b
  let c0 := c_dyn (k_dyn, 1, (squareGridDynFormula p).encode)
  let cwt := C_wt k_dyn
  let cbq := C_bq (k_bq, (permittedPairFormula d).encode)
  let wtB := cwt * (4 * N + 2)
  let bqIn := 5 * N + 2 * wtB + 5
  let bqB := cbq * bqIn
  let bqOut := witnessBound 1 2 (N + 2) (4 * N)
  let linWork := 8000 * (N + 1) + 125 * wtB + 5000
  rimParamOverhead T_km T_sq T_perm d b +
    clearingSweepSpace c0 (N + 1) (3 * N) +
    clearingSweepCost c0 (N + 1) (3 * N) +
    2 * wtB + 2 * bqB + bqOut + linWork

/-- Computable threshold `θ_rim (d, b)` beyond which `rimBudget` fits in `(N + 2) ^ e_rim`. -/
def rimThreshold
    (T_km T_sq T_perm : ℕ × ℕ → ℕ)
    (θ_dyn : ℕ × ℕ × List ℕ → ℕ) (θ_wt : ℕ → ℕ) (θ_bq : ℕ × List ℕ → ℕ)
    (q : ℕ × ℕ) : ℕ :=
  let d := q.1
  let b := q.2
  let p := rimParam d b
  let k_dyn := rimKDyn d b
  let k_bq := rimKBq d b
  max 2000
    (max (rimParamOverhead T_km T_sq T_perm d b)
      (max (θ_dyn (k_dyn, 1, (squareGridDynFormula p).encode) - 2)
        (max (θ_wt k_dyn)
          (θ_bq (k_bq, (permittedPairFormula d).encode)))))

/-- Fixed polynomial bound exponent for `rimBudget` above `rimThreshold`. -/
def rimBudgetExp (e_dyn e_wt e_bq : ℕ) : ℕ :=
  2 * e_dyn + e_wt + e_bq + 20

end

/-! ## Monotonicity of `dynAmortizedCost` -/

public section

theorem dynAmortizedCost_mono {c n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    dynAmortizedCost c n₁ ≤ dynAmortizedCost c n₂ := by
  apply Nat.ceil_mono
  unfold dynBoundReal
  have hlog : dynLog n₁ ≤ dynLog n₂ := by
    unfold dynLog
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have h12 : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr h
    wr_linarith
  have h1 : (1 : ℝ) ≤ dynLog n₁ := one_le_dynLog n₁
  have hsqrt : Real.sqrt (dynLog n₁) ≤ Real.sqrt (dynLog n₂) := Real.sqrt_le_sqrt hlog
  have hlog2 : Real.logb 2 (2 + dynLog n₁) ≤ Real.logb 2 (2 + dynLog n₂) :=
    Real.logb_le_logb_of_le (by norm_num) (by wr_linarith) (by wr_linarith)
  have hlog2_nn : 0 ≤ Real.logb 2 (2 + dynLog n₁) :=
    Real.logb_nonneg (by norm_num) (by wr_linarith)
  have hexp : (c : ℝ) * Real.sqrt (dynLog n₁) * Real.logb 2 (2 + dynLog n₁) ≤
      (c : ℝ) * Real.sqrt (dynLog n₂) * Real.logb 2 (2 + dynLog n₂) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg c)) hlog2 hlog2_nn (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (Nat.cast_nonneg c)

end

/-! ## Primitivity / computability of all parameter functions -/

private lemma primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ) := by
  have h : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
    funext ⟨a, b⟩; exact max_def a b
  rw [Primrec₂, h]
  exact Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst

private lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private lemma primrec_list_replicate : Primrec₂ (List.replicate : ℕ → ℕ → List ℕ) := by
  have h : (fun p : ℕ × ℕ => List.replicate p.1 p.2) =
      fun p => (List.range p.1).map (fun _ => p.2) := by
    funext ⟨n, x⟩; simp [List.map_const']
  rw [Primrec₂, h]
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)

public theorem primrec_rimParam : Primrec (fun q : ℕ × ℕ => rimParam q.1 q.2) := by
  unfold rimParam
  exact Primrec.nat_add.comp (Primrec.const 1)
    (primrec_max.comp
      (Primrec.nat_mul.comp (Primrec.const 3)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 1)))
      Primrec.snd)

private lemma primrec_hParam : Primrec hParam := by
  unfold hParam
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.id) Primrec.id)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
    (Primrec.const 5)

private lemma primrec_gridCenterRow : Primrec gridCenterRow := by
  unfold gridCenterRow
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) Primrec.id)
      Primrec.id)
    (Primrec.const 2)

private lemma primrec_ringLen0 : Primrec (fun h : ℕ => ringLen h 0) := by
  unfold ringLen
  exact Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 0)) (Primrec.const 1))

private lemma primrec_rimGridN : Primrec (fun q : ℕ × ℕ => rimGridN q.1 q.2) := by
  unfold rimGridN
  have hbase : Primrec (fun q : ℕ × ℕ => 2 * rimParam q.1 q.2 * (hParam (rimParam q.1 q.2) + 2)) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2) primrec_rimParam)
      (Primrec.nat_add.comp (primrec_hParam.comp primrec_rimParam) (Primrec.const 2))
  exact primrec_nat_pow.comp hbase (Primrec.const 2)

private lemma primrec_planarForcingBound : Primrec planarForcingBound := by
  unfold planarForcingBound
  exact Primrec.nat_mul.comp
    (primrec_nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 15) Primrec.id))
    (primrec_nat_pow.comp Primrec.id (Primrec.nat_mul.comp (Primrec.const 8) Primrec.id))

public theorem primrec_rimKMiss : Primrec (fun q : ℕ × ℕ => rimKMiss q.1 q.2) :=
  primrec_planarForcingBound.comp primrec_rimGridN

private lemma primrec_rimKDyn : Primrec (fun q : ℕ × ℕ => rimKDyn q.1 q.2) :=
  Primrec.nat_add.comp primrec_rimKMiss (Primrec.const 1)

private lemma primrec_rimKBq : Primrec (fun q : ℕ × ℕ => rimKBq q.1 q.2) := by
  unfold rimKBq widthTestBound
  exact Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp primrec_rimKDyn (Primrec.const 1))

private lemma computable_rimParamOverhead {T_km T_sq T_perm : ℕ × ℕ → ℕ}
    (h1 : Computable T_km) (h2 : Computable T_sq) (h3 : Computable T_perm) :
    Computable (fun q : ℕ × ℕ => rimParamOverhead T_km T_sq T_perm q.1 q.2) := by
  unfold rimParamOverhead
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp primrec_rimKBq.to_comp h1) h2) h3)
    (Computable.const 5000)

private lemma primrec_vNotInBoundWords (base : ℕ) : Primrec (vNotInBoundWords base) := by
  unfold vNotInBoundWords
  refine Primrec.list_append.comp ?_ (Primrec.const [8, 7])
  refine Primrec.list_flatMap Primrec.list_range ?_
  exact Primrec.list_cons.comp (Primrec.const 9)
    (Primrec.list_cons.comp (Primrec.const 8)
      (Primrec.list_cons.comp (Primrec.const 0)
        (Primrec.list_cons.comp (Primrec.const 0)
          (Primrec.list_cons.comp
            (Primrec.nat_add.comp (Primrec.const base) Primrec.snd)
            (Primrec.const [])))))

public theorem primrec_permittedPairFormula_encode :
    Primrec (fun d : ℕ => (permittedPairFormula d).encode) := by
  have heq : (fun d : ℕ => (permittedPairFormula d).encode) = fun d =>
      permPart1 ++ List.replicate d 10 ++ permPart2 ++ vNotInBoundWords 1 d ++
      permPart3 ++ vNotInBoundWords 1 d ++ permPart4 ++ vNotInBoundWords 2 d ++ permPart5 := by
    funext d; exact permittedPairFormula_encode_eq d
  rw [heq]
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp
            (Primrec.list_append.comp
              (Primrec.list_append.comp
                (Primrec.list_append.comp (Primrec.const permPart1)
                  (primrec_list_replicate.comp Primrec.id (Primrec.const 10)))
                (Primrec.const permPart2))
              (primrec_vNotInBoundWords 1))
            (Primrec.const permPart3))
          (primrec_vNotInBoundWords 1))
        (Primrec.const permPart4))
      (primrec_vNotInBoundWords 2))
    (Primrec.const permPart5)

private lemma primrec_map_emitAtom {α : Type*} [Primcodable α] (tpl : List EmitAtom)
    {fa fb fc : α → ℕ} (ha : Primrec fa) (hb : Primrec fb) (hc : Primrec fc) :
    Primrec (fun x => tpl.map (EmitAtom.eval (fa x) (fb x) (fc x))) := by
  induction tpl with
  | nil => exact Primrec.const []
  | cons a tl ih =>
    refine Primrec.list_cons.comp ?_ ih
    cases a with
    | lit v => exact Primrec.const v
    | aAdd d => exact Primrec.nat_add.comp ha (Primrec.const d)
    | bAdd d => exact Primrec.nat_add.comp hb (Primrec.const d)
    | cAdd d => exact Primrec.nat_add.comp hc (Primrec.const d)

private lemma primrec_ringVert0 : Primrec₂ (fun h k : ℕ => ringVert h 0 k) := by
  unfold ringVert ringCoord gridVertex
  have hs : Primrec (fun p : ℕ × ℕ => p.1 - 2 * 0 - 1) :=
    Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 0)) (Primrec.const 1)
  have h1 : Primrec (fun p : ℕ × ℕ => (0, 0 + p.2)) :=
    Primrec.pair (Primrec.const 0) (Primrec.nat_add.comp (Primrec.const 0) Primrec.snd)
  have h2 : Primrec (fun p : ℕ × ℕ => (0 + (p.2 - (p.1 - 2 * 0 - 1)), 0 + (p.1 - 2 * 0 - 1))) :=
    Primrec.pair
      (Primrec.nat_add.comp (Primrec.const 0) (Primrec.nat_sub.comp Primrec.snd hs))
      (Primrec.nat_add.comp (Primrec.const 0) hs)
  have h3 : Primrec (fun p : ℕ × ℕ => (0 + (p.1 - 2 * 0 - 1), 0 + (p.1 - 2 * 0 - 1) - (p.2 - 2 * (p.1 - 2 * 0 - 1)))) :=
    Primrec.pair
      (Primrec.nat_add.comp (Primrec.const 0) hs)
      (Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.const 0) hs)
        (Primrec.nat_sub.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) hs)))
  have h4 : Primrec (fun p : ℕ × ℕ => (0 + (p.1 - 2 * 0 - 1) - (p.2 - 3 * (p.1 - 2 * 0 - 1)), 0)) :=
    Primrec.pair
      (Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.const 0) hs)
        (Primrec.nat_sub.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 3) hs)))
      (Primrec.const 0)
  have hrc : Primrec (fun p : ℕ × ℕ => ringCoord p.1 0 p.2) := by
    unfold ringCoord
    exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd hs) h1
      (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) hs)) h2
        (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 3) hs)) h3 h4))
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp hrc) Primrec.fst)
    (Primrec.snd.comp hrc)

private lemma primrec_grid_edges : Primrec (fun h : ℕ => (grid h h).edges) := by
  unfold grid gridVertex
  refine Primrec.list_append.comp ?_ ?_
  · refine Primrec.list_flatMap Primrec.list_range ?_
    refine Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))) ?_
    exact Primrec.pair
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
        Primrec.snd)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
  · refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))) ?_
    refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
    exact Primrec.pair
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
        Primrec.snd)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))
          (Primrec.fst.comp Primrec.fst))
        Primrec.snd)

private lemma primrec_comp' {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f (g a)) :=
  hf.comp hg

private lemma primrec_hadd {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x + g x) :=
  Primrec.nat_add.comp hf hg

private lemma primrec_hsub {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x - g x) :=
  Primrec.nat_sub.comp hf hg

private lemma primrec_happend {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x ++ g x) :=
  Primrec.list_append.comp hf hg

private lemma primrec_append12 {α β : Type*} [Primcodable α] [Primcodable β]
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 : α → List β}
    (h0 : Primrec f0) (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3)
    (h4 : Primrec f4) (h5 : Primrec f5) (h6 : Primrec f6) (h7 : Primrec f7)
    (h8 : Primrec f8) (h9 : Primrec f9) (h10 : Primrec f10) (h11 : Primrec f11) :
    Primrec (fun x => f0 x ++ f1 x ++ f2 x ++ f3 x ++ f4 x ++ f5 x ++
      f6 x ++ f7 x ++ f8 x ++ f9 x ++ f10 x ++ f11 x) :=
  primrec_happend (primrec_happend (primrec_happend (primrec_happend (primrec_happend
    (primrec_happend (primrec_happend (primrec_happend (primrec_happend (primrec_happend
      (primrec_happend h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11

private lemma primrec_sq_body (fH fN fL fC : ℕ → ℕ)
    (hh : Primrec fH) (hN : Primrec fN) (hL : Primrec fL) (hcIdx : Primrec fC) :
    Primrec (fun p =>
      sqHdr ++
      ((List.range (fN p + 3)).flatMap fun i => [11, 1 + i]) ++ [12, 0] ++
      sqC1Words (fN p) ++ sqC2Words (fN p) ++
      sqC3Words (fH p) (fN p) ++
      sqC4Words (fH p) (fN p) (fL p) ++
      sqC56Words (fN p) ++
      sqC7Words (fH p) (fN p) (fL p) ++
      sqC8aWords (fH p) (fN p) (fL p) ++
      sqC8bWords (fH p) (fN p) (fL p) ++
      sqC9to11Words (fN p) (fC p)) := by
  have hh1 : Primrec (fun x : ℕ × ℕ => fH x.1) := hh.comp Primrec.fst
  have hN1 : Primrec (fun x : ℕ × ℕ => fN x.1) := hN.comp Primrec.fst
  have hL1 : Primrec (fun x : ℕ × ℕ => fL x.1) := hL.comp Primrec.fst
  have hpref : Primrec (fun p => (List.range (fN p + 3)).flatMap fun i => [11, 1 + i]) :=
    Primrec.list_flatMap (Primrec.list_range.comp (primrec_hadd hN (Primrec.const 3)))
      (Primrec.list_cons.comp (Primrec.const 11)
        (Primrec.list_cons.comp (primrec_hadd (Primrec.const 1) Primrec.snd) (Primrec.const [])))
  have h1 : Primrec (fun p => sqC1Words (fN p)) := by
    refine Primrec.list_cons.comp (Primrec.const 8)
      (primrec_happend ?_ (Primrec.const [7, 0]))
    refine Primrec.list_flatMap (Primrec.list_range.comp hN) ?_
    exact primrec_map_emitAtom tplVConnC
      (primrec_hsub hN1 Primrec.snd) (Primrec.const 0) (primrec_hadd hN1 (Primrec.const 4))
  have h2 : Primrec (fun p => sqC2Words (fN p)) := by
    refine Primrec.list_cons.comp (Primrec.const 8)
      (primrec_happend ?_ (Primrec.const [7, 0]))
    refine Primrec.list_flatMap (Primrec.list_range.comp hN) ?_
    refine Primrec.list_flatMap (Primrec.list_range.comp hN1) ?_
    have hN2 : Primrec (fun x : (ℕ × ℕ) × ℕ => fN x.1.1) := hN.comp (Primrec.fst.comp Primrec.fst)
    refine Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) ?_ (Primrec.const [])
    exact primrec_map_emitAtom tplVDisjC
      (primrec_hsub hN2 (Primrec.snd.comp Primrec.fst)) (primrec_hsub hN2 Primrec.snd) (Primrec.const 0)
  have h3 : Primrec (fun p => sqC3Words (fH p) (fN p)) := by
    refine Primrec.list_cons.comp (Primrec.const 8)
      (primrec_happend ?_ (Primrec.const [7, 0]))
    refine Primrec.list_flatMap (primrec_grid_edges.comp hh) ?_
    have hNe : Primrec (fun x : ℕ × (ℕ × ℕ) => fN x.1) := hN.comp Primrec.fst
    exact primrec_map_emitAtom tplEdgeBetwC
      (primrec_hsub hNe (Primrec.fst.comp Primrec.snd))
      (primrec_hsub hNe (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)
  have h4 : Primrec (fun p => sqC4Words (fH p) (fN p) (fL p)) := by
    refine primrec_happend (primrec_happend ?_ ?_) (Primrec.const [0])
    · exact primrec_map_emitAtom tplC4Hdr (primrec_hadd hN (Primrec.const 1)) (Primrec.const 0) (Primrec.const 0)
    · refine Primrec.list_flatMap (Primrec.list_range.comp hL) ?_
      exact Primrec.list_cons.comp (Primrec.const 7)
        (Primrec.list_cons.comp (Primrec.const 8)
          (Primrec.list_cons.comp (Primrec.const 7)
            (Primrec.list_cons.comp (Primrec.const 4)
              (Primrec.list_cons.comp (Primrec.const 1)
                (Primrec.list_cons.comp
                  (primrec_hsub hN1 (primrec_ringVert0.comp hh1 Primrec.snd))
                  (Primrec.const [7]))))))
  have h56 : Primrec (fun p => sqC56Words (fN p)) :=
    primrec_map_emitAtom tplC56 (primrec_hadd hN (Primrec.const 1)) (Primrec.const 0) (Primrec.const 0)
  have h7 : Primrec (fun p => sqC7Words (fH p) (fN p) (fL p)) := by
    refine Primrec.list_cons.comp (Primrec.const 8)
      (primrec_happend ?_ (Primrec.const [7, 0]))
    refine Primrec.list_flatMap (Primrec.list_range.comp hL) ?_
    exact primrec_map_emitAtom tplSegConnC
      (primrec_hadd hN1 (Primrec.const 1))
      (primrec_hsub hN1 (primrec_ringVert0.comp hh1 Primrec.snd))
      (primrec_hadd hN1 (Primrec.const 4))
  have h8a : Primrec (fun p => sqC8aWords (fH p) (fN p) (fL p)) := by
    refine Primrec.list_cons.comp (Primrec.const 8)
      (primrec_happend ?_ (Primrec.const [7, 0]))
    refine Primrec.list_flatMap (Primrec.list_range.comp hL) ?_
    exact primrec_map_emitAtom tplUniqEdgeC
      (primrec_hsub hN1 (primrec_ringVert0.comp hh1 Primrec.snd))
      (primrec_hsub hN1 (primrec_ringVert0.comp hh1
        (Primrec.nat_mod.comp (primrec_hadd Primrec.snd (Primrec.const 1)) hL1)))
      (Primrec.const 0)
  have h8b : Primrec (fun p => sqC8bWords (fH p) (fN p) (fL p)) := by
    refine Primrec.list_cons.comp (Primrec.const 8)
      (primrec_happend ?_ (Primrec.const [7, 0]))
    refine Primrec.list_flatMap (Primrec.list_range.comp hL) ?_
    refine Primrec.list_flatMap (Primrec.list_range.comp hL1) ?_
    have hk1 : Primrec (fun x : (ℕ × ℕ) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
    have hk2 : Primrec (fun x : (ℕ × ℕ) × ℕ => x.2) := Primrec.snd
    have hh2 : Primrec (fun x : (ℕ × ℕ) × ℕ => fH x.1.1) := hh.comp (Primrec.fst.comp Primrec.fst)
    have hN2 : Primrec (fun x : (ℕ × ℕ) × ℕ => fN x.1.1) := hN.comp (Primrec.fst.comp Primrec.fst)
    have hL2 : Primrec (fun x : (ℕ × ℕ) × ℕ => fL x.1.1) := hL.comp (Primrec.fst.comp Primrec.fst)
    have hcond : PrimrecPred (fun x : (ℕ × ℕ) × ℕ =>
        x.1.2 < x.2 ∧ x.2 ≠ (x.1.2 + 1) % fL x.1.1 ∧ x.1.2 ≠ (x.2 + 1) % fL x.1.1) :=
      (Primrec.nat_lt.comp hk1 hk2).and
        (((Primrec.eq.comp hk2 (Primrec.nat_mod.comp (primrec_hadd hk1 (Primrec.const 1)) hL2)).not).and
          ((Primrec.eq.comp hk1 (Primrec.nat_mod.comp (primrec_hadd hk2 (Primrec.const 1)) hL2)).not))
    refine Primrec.ite hcond ?_ (Primrec.const [])
    exact primrec_map_emitAtom tplNoEdgeC
      (primrec_hsub hN2 (primrec_ringVert0.comp hh2 hk1))
      (primrec_hsub hN2 (primrec_ringVert0.comp hh2 hk2)) (Primrec.const 0)
  have h9 : Primrec (fun p => sqC9to11Words (fN p) (fC p)) :=
    primrec_map_emitAtom tplC9to11 (primrec_hadd hN (Primrec.const 1))
      (primrec_hsub hN hcIdx) (primrec_hadd hN (Primrec.const 4))
  exact primrec_append12 (Primrec.const sqHdr) hpref (Primrec.const [12, 0])
    h1 h2 h3 h4 h56 h7 h8a h8b h9

public theorem primrec_squareGridDynFormula_encode :
    Primrec (fun p : ℕ => (squareGridDynFormula p).encode) := by
  have heq : (fun p : ℕ => (squareGridDynFormula p).encode) = fun p =>
      sqHdr ++
      ((List.range (hParam p * hParam p + 3)).flatMap fun i => [11, 1 + i]) ++ [12, 0] ++
      sqC1Words (hParam p * hParam p) ++ sqC2Words (hParam p * hParam p) ++
      sqC3Words (hParam p) (hParam p * hParam p) ++
      sqC4Words (hParam p) (hParam p * hParam p) (ringLen (hParam p) 0) ++
      sqC56Words (hParam p * hParam p) ++
      sqC7Words (hParam p) (hParam p * hParam p) (ringLen (hParam p) 0) ++
      sqC8aWords (hParam p) (hParam p * hParam p) (ringLen (hParam p) 0) ++
      sqC8bWords (hParam p) (hParam p * hParam p) (ringLen (hParam p) 0) ++
      sqC9to11Words (hParam p * hParam p) (gridVertex (hParam p) (gridCenterRow p) (gridCenterRow p)) := by
    funext p; exact squareGridDynFormula_encode_eq p
  rw [heq]
  have hh : Primrec hParam := primrec_hParam
  have hN : Primrec (fun p => hParam p * hParam p) := Primrec.nat_mul.comp hh hh
  have hL : Primrec (fun p => ringLen (hParam p) 0) := primrec_ringLen0.comp hh
  have hcIdx : Primrec (fun p => gridVertex (hParam p) (gridCenterRow p) (gridCenterRow p)) := by
    unfold gridVertex
    exact primrec_hadd (Primrec.nat_mul.comp primrec_gridCenterRow hh) primrec_gridCenterRow
  exact primrec_sq_body hParam (fun p => hParam p * hParam p) (fun p => ringLen (hParam p) 0)
    (fun p => gridVertex (hParam p) (gridCenterRow p) (gridCenterRow p)) hh hN hL hcIdx

/-! ## Part 2: `AlmostLinear`, `rimThreshold_computable`, and `rimBudget_le_pow` -/

public section

theorem rimBudget_almostLinear
    {T_km T_sq T_perm : ℕ × ℕ → ℕ}
    {c_dyn : ℕ × ℕ × List ℕ → ℕ} {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    (hT_km : Computable T_km) (hT_sq : Computable T_sq) (hT_perm : Computable T_perm)
    (hc_dyn : Computable c_dyn) (hC_wt : Computable C_wt) (hC_bq : Computable C_bq) :
    AlmostLinear (rimBudget T_km T_sq T_perm c_dyn C_wt C_bq) := by
  have hc0 : Computable (fun q : ℕ × ℕ => c_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode)) :=
    hc_dyn.comp (Primrec.pair primrec_rimKDyn
      (Primrec.pair (Primrec.const 1) (primrec_comp' primrec_squareGridDynFormula_encode primrec_rimParam))).to_comp
  have hcwt : Computable (fun q : ℕ × ℕ => C_wt (rimKDyn q.1 q.2)) :=
    hC_wt.comp primrec_rimKDyn.to_comp
  have hcbq : Computable (fun q : ℕ × ℕ => C_bq (rimKBq q.1 q.2, (permittedPairFormula q.1).encode)) :=
    hC_bq.comp (Primrec.pair primrec_rimKBq (primrec_permittedPairFormula_encode.comp Primrec.fst)).to_comp
  have hdyn_al : AlmostLinear (fun q : ℕ × ℕ => fun N =>
      dynTotalSpace (c_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode))
        (1 * N + 2) (30 * N + 30)) :=
    dynTotalSpace_almostLinear hc0 1 2 30 30
  have hsp_al : AlmostLinear (fun q : ℕ × ℕ => fun N =>
      clearingSweepSpace (c_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode))
        (N + 1) (3 * N)) := by
    refine AlmostLinear.of_le (T₂ := fun q N =>
        3 * N + 4 + dynTotalSpace (c_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode))
          (1 * N + 2) (30 * N + 30)) (fun q N => ?_)
      (AlmostLinear.add (AlmostLinear.linear_nat 3 4) hdyn_al)
    unfold clearingSweepSpace sweepMaxOps dynTotalSpace
    have h1 : N + 1 + 1 = 1 * N + 2 := by wr_omega
    rw [h1]
    have hops : 2 * (3 * N) + 4 * (N + 1) + 2 ≤ 30 * N + 30 := by wr_omega
    have hmul := Nat.mul_le_mul_right
      (dynAmortizedCost (c_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode)) (1 * N + 2) +
        c_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode) + 1) hops
    wr_omega
  have hcost_al : AlmostLinear (fun q : ℕ × ℕ => fun N =>
      clearingSweepCost (c_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode))
        (N + 1) (3 * N)) := by
    refine AlmostLinear.of_le (T₂ := fun q N =>
        270 * dynTotalSpace (c_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode))
          (1 * N + 2) (30 * N + 30) + (20000 * N + 20000)) (fun q N => ?_)
      (AlmostLinear.add (AlmostLinear.const_mul 270 hdyn_al) (AlmostLinear.linear_nat 20000 20000))
    unfold clearingSweepCost dynTotalSpace
    wr_set c0 := c_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode)
    have h1 : N + 1 + 1 = 1 * N + 2 := by wr_omega
    rw [h1]
    wr_set d0 := dynAmortizedCost c0 (1 * N + 2)
    have hle1 : 2 * (3 * N) + 4 * (N + 1) + 2 ≤ 30 * N + 30 := by wr_omega
    have hle2 : 1 * N + 2 + 1 = N + 3 := by wr_omega
    wr_nlinarith
  have hwt_al : AlmostLinear (fun q : ℕ × ℕ => fun N => C_wt (rimKDyn q.1 q.2) * (4 * N + 2)) := by
    refine AlmostLinear.of_le (T₂ := fun q N => (4 * C_wt (rimKDyn q.1 q.2)) * N + (2 * C_wt (rimKDyn q.1 q.2)))
      (fun q N => by ring_nf; wr_omega)
      (AlmostLinear.linear (Primrec.nat_mul.to_comp.comp (Computable.const 4) hcwt)
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) hcwt))
  have hbq_al : AlmostLinear (fun q : ℕ × ℕ => fun N =>
      C_bq (rimKBq q.1 q.2, (permittedPairFormula q.1).encode) *
        (5 * N + 2 * (C_wt (rimKDyn q.1 q.2) * (4 * N + 2)) + 5)) := by
    have ha : Computable (fun q : ℕ × ℕ =>
        C_bq (rimKBq q.1 q.2, (permittedPairFormula q.1).encode) * (5 + 8 * C_wt (rimKDyn q.1 q.2))) :=
      Primrec.nat_mul.to_comp.comp hcbq
        (Primrec.nat_add.to_comp.comp (Computable.const 5)
          (Primrec.nat_mul.to_comp.comp (Computable.const 8) hcwt))
    have hb : Computable (fun q : ℕ × ℕ =>
        C_bq (rimKBq q.1 q.2, (permittedPairFormula q.1).encode) * (4 * C_wt (rimKDyn q.1 q.2) + 5)) :=
      Primrec.nat_mul.to_comp.comp hcbq
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 4) hcwt) (Computable.const 5))
    refine AlmostLinear.of_le (fun q N => by ring_nf; wr_omega) (AlmostLinear.linear ha hb)
  have hlin_al : AlmostLinear (fun q : ℕ × ℕ => fun N =>
      witnessBound 1 2 (N + 2) (4 * N) + (8000 * (N + 1) + 125 * (C_wt (rimKDyn q.1 q.2) * (4 * N + 2)) + 5000)) :=
    AlmostLinear.add
      (AlmostLinear.of_le (T₂ := fun _ N => 9 * N + 7) (fun _ N => by unfold witnessBound; wr_omega)
        (AlmostLinear.linear_nat 9 7))
      (AlmostLinear.add
        (AlmostLinear.add (AlmostLinear.of_le (T₂ := fun _ N => 8000 * N + 8000) (fun _ N => by wr_omega)
          (AlmostLinear.linear_nat 8000 8000))
          (AlmostLinear.const_mul 125 hwt_al))
        (AlmostLinear.const 5000))
  have hsum_al :=
    AlmostLinear.add
      (AlmostLinear.add
        (AlmostLinear.add
          (AlmostLinear.add
            (AlmostLinear.add (AlmostLinear.of_computable_const (computable_rimParamOverhead hT_km hT_sq hT_perm)) hsp_al)
            hcost_al)
          (AlmostLinear.const_mul 2 hwt_al))
        (AlmostLinear.const_mul 2 hbq_al))
      hlin_al
  exact AlmostLinear.of_le (fun q N => by unfold rimBudget; dsimp only; wr_omega) hsum_al

theorem rimThreshold_computable
    {T_km T_sq T_perm : ℕ × ℕ → ℕ}
    {θ_dyn : ℕ × ℕ × List ℕ → ℕ} {θ_wt : ℕ → ℕ} {θ_bq : ℕ × List ℕ → ℕ}
    (hT_km : Computable T_km) (hT_sq : Computable T_sq) (hT_perm : Computable T_perm)
    (hθ_dyn : Computable θ_dyn) (hθ_wt : Computable θ_wt) (hθ_bq : Computable θ_bq) :
    Computable (rimThreshold T_km T_sq T_perm θ_dyn θ_wt θ_bq) := by
  unfold rimThreshold
  have hmax : Computable₂ (max : ℕ → ℕ → ℕ) := primrec_max.to_comp
  have h1 : Computable (fun q : ℕ × ℕ => θ_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode) - 2) :=
    Primrec.nat_sub.to_comp.comp
      (hθ_dyn.comp (Primrec.pair primrec_rimKDyn
        (Primrec.pair (Primrec.const 1) (primrec_comp' primrec_squareGridDynFormula_encode primrec_rimParam))).to_comp)
      (Computable.const 2)
  have h2 : Computable (fun q : ℕ × ℕ => θ_wt (rimKDyn q.1 q.2)) :=
    hθ_wt.comp primrec_rimKDyn.to_comp
  have h3 : Computable (fun q : ℕ × ℕ => θ_bq (rimKBq q.1 q.2, (permittedPairFormula q.1).encode)) :=
    hθ_bq.comp (Primrec.pair primrec_rimKBq (primrec_permittedPairFormula_encode.comp Primrec.fst)).to_comp
  exact hmax.comp (Computable.const 2000)
    (hmax.comp (computable_rimParamOverhead hT_km hT_sq hT_perm)
      (hmax.comp h1 (hmax.comp h2 h3)))

private lemma rimBudget_le_pow_arith {N M P0 E e_dyn e_wt e_bq c0 dac cwt cbq ovh : ℕ}
    (hM_def : M = N + 2) (hM2000 : 2002 ≤ M)
    (hE_def : E = 2 * e_dyn + e_wt + e_bq + 15)
    (hP0_def : P0 = M ^ (2 * e_dyn + e_wt + e_bq))
    (hc0_le : c0 ≤ M ^ (2 * e_dyn)) (hdac_le : dac ≤ M ^ (2 * e_dyn))
    (hcwt_le : cwt * (N + 1) ≤ M ^ e_wt)
    (hcbq_le : cbq * (N + 1) ≤ M ^ e_bq) (hcbq1 : cbq ≤ M ^ e_bq)
    (hPiece1 : ovh ≤ 2 * M ^ 11) :
    ovh +
      (3 * (N + 1) + 1 + (c0 * (N + 2 + 1) + (2 * (3 * N) + 4 * (N + 1) + 2) * (dac + c0 + 1))) +
      (c0 * (N + 1 + 2) + (2 * (3 * N) + 4 * (N + 1) + 2) * (dac + c0 + 260) +
        420 * (3 * N) + 80 * (N + 1) + 200) +
      2 * (cwt * (4 * N + 2)) +
      2 * (cbq * (5 * N + 2 * (cwt * (4 * N + 2)) + 5)) +
      (1 + 1 + 1 * (N + 2) + (2 + 1) + 2 * (4 * N)) +
      (8000 * (N + 1) + 125 * (cwt * (4 * N + 2)) + 5000) ≤
    M ^ (2 * e_dyn + e_wt + e_bq + 20) := by
  have hE1 : M ^ 11 ≤ M ^ E := by rw [hE_def]; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hE_dyn : M ^ (2 * e_dyn) ≤ P0 := by rw [hP0_def]; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hE_wt : M ^ e_wt ≤ P0 := by rw [hP0_def]; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hE_bq : M ^ e_bq ≤ P0 := by rw [hP0_def]; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hE_bqwt : M ^ (e_bq + e_wt) ≤ P0 := by rw [hP0_def]; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hP0_pos : 1 ≤ P0 := by rw [hP0_def]; exact Nat.one_le_pow _ _ (by wr_omega)
  have hP0_M3 : P0 * M ^ 3 ≤ M ^ E := by
    rw [hP0_def, hE_def, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hM2_ge : M ≤ M ^ 2 := Nat.le_self_pow (by wr_omega) M
  have hMP : M * P0 ≤ M ^ 2 * P0 := Nat.mul_le_mul_right P0 hM2_ge
  have hP0_le_M2P : P0 ≤ M ^ 2 * P0 := le_trans (Nat.le_mul_of_pos_left P0 (by wr_omega)) hMP
  have hM_le_M2P : M ≤ M ^ 2 * P0 := le_trans (Nat.le_mul_of_pos_right M hP0_pos) hMP
  have h1_le_M2P : 1 ≤ M ^ 2 * P0 := by wr_omega
  have hPiece2 :
      (3 * (N + 1) + 1 + (c0 * (N + 2 + 1) + (2 * (3 * N) + 4 * (N + 1) + 2) * (dac + c0 + 1))) +
      (c0 * (N + 1 + 2) + (2 * (3 * N) + 4 * (N + 1) + 2) * (dac + c0 + 260) +
        420 * (3 * N) + 80 * (N + 1) + 200) ≤
      10000 * (M ^ 2 * P0) := by
    have hc0P : c0 ≤ P0 := le_trans hc0_le hE_dyn
    have hdacP : dac ≤ P0 := le_trans hdac_le hE_dyn
    have hops_le : 2 * (3 * N) + 4 * (N + 1) + 2 ≤ 18 * M := by wr_omega
    have h_mul1 : (2 * (3 * N) + 4 * (N + 1) + 2) * (dac + c0 + 1) ≤ 54 * (M * P0) := by
      calc _ ≤ (18 * M) * (3 * P0) := Nat.mul_le_mul hops_le (by wr_omega)
        _ = 54 * (M * P0) := by ring
    have h_mul2 : (2 * (3 * N) + 4 * (N + 1) + 2) * (dac + c0 + 260) ≤ 4716 * (M * P0) := by
      calc _ ≤ (18 * M) * (262 * P0) := Nat.mul_le_mul hops_le (by wr_omega)
        _ = 4716 * (M * P0) := by ring
    have h_c0_n : c0 * (N + 2 + 1) ≤ 2 * (M * P0) := by
      calc c0 * (N + 2 + 1) ≤ P0 * (2 * M) := Nat.mul_le_mul hc0P (by wr_omega)
        _ = 2 * (M * P0) := by ring
    have h_c0_n' : c0 * (N + 1 + 2) = c0 * (N + 2 + 1) := by ring
    wr_linarith only [hM_def, hM2000, hMP, hM_le_M2P, h1_le_M2P, h_mul1, h_mul2, h_c0_n, h_c0_n']
  have hwtB_le : cwt * (4 * N + 2) ≤ 4 * M ^ e_wt := by
    have h1 : cwt * (4 * N + 2) ≤ cwt * (4 * (N + 1)) := Nat.mul_le_mul_left cwt (by wr_omega)
    have h2 : cwt * (4 * (N + 1)) = 4 * (cwt * (N + 1)) := by ring
    wr_omega
  have hbqB_le : cbq * (5 * N + 2 * (cwt * (4 * N + 2)) + 5) ≤ 15 * (M * P0) := by
    have h1 : 5 * N + 2 * (cwt * (4 * N + 2)) + 5 ≤ 5 * (N + 1) + 8 * M ^ e_wt := by wr_omega
    have h2 : cbq * (5 * (N + 1) + 8 * M ^ e_wt) = 5 * (cbq * (N + 1)) + 8 * (cbq * M ^ e_wt) := by ring
    have h3 : cbq * M ^ e_wt ≤ M ^ (e_bq + e_wt) := by
      rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hcbq1
    have h4 : cbq * (5 * N + 2 * (cwt * (4 * N + 2)) + 5) ≤ 5 * M ^ e_bq + 8 * M ^ (e_bq + e_wt) := by
      have := Nat.mul_le_mul_left cbq h1; rw [h2] at this; wr_omega
    have hP0_MP : P0 ≤ M * P0 := Nat.le_mul_of_pos_left P0 (by wr_omega)
    wr_linarith only [h4, hE_bq, hE_bqwt, hP0_MP]
  have hPiece3 :
      2 * (cwt * (4 * N + 2)) +
      2 * (cbq * (5 * N + 2 * (cwt * (4 * N + 2)) + 5)) +
      (1 + 1 + 1 * (N + 2) + (2 + 1) + 2 * (4 * N)) +
      (8000 * (N + 1) + 125 * (cwt * (4 * N + 2)) + 5000) ≤
      10000 * (M ^ 2 * P0) := by
    wr_linarith only [hM_def, hM2000, hE_wt, hMP, hP0_le_M2P, hM_le_M2P, h1_le_M2P, hwtB_le, hbqB_le]
  have hfin1 : 2 * M ^ 11 ≤ 2 * M ^ E := Nat.mul_le_mul_left 2 hE1
  have hfin2 : 20000 * (M ^ 2 * P0) ≤ 20000 * M ^ E := by
    have hle : M ^ 2 * P0 ≤ M ^ E := by
      have h1 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
      calc M ^ 2 * P0 = P0 * M ^ 2 := Nat.mul_comm _ _
        _ ≤ P0 * M ^ 3 := Nat.mul_le_mul_left P0 h1
        _ ≤ M ^ E := hP0_M3
    exact Nat.mul_le_mul_left 20000 hle
  have hfin3 : 20002 * M ^ E ≤ M ^ (2 * e_dyn + e_wt + e_bq + 20) := by
    have h20002 : 20002 ≤ M ^ 5 :=
      le_trans (by norm_num : 20002 ≤ 2002 ^ 2)
        (le_trans (Nat.pow_le_pow_left hM2000 2) (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)))
    calc 20002 * M ^ E ≤ M ^ 5 * M ^ E := Nat.mul_le_mul_right _ h20002
      _ = M ^ (5 + E) := (Nat.pow_add M 5 E).symm
      _ = M ^ (2 * e_dyn + e_wt + e_bq + 20) := by rw [hE_def]; congr 1; wr_omega
  wr_linarith only [hPiece1, hPiece2, hPiece3, hfin1, hfin2, hfin3]

/-- Above `rimThreshold`, the entire `rimBudget` fits below `(N + 2) ^ rimBudgetExp e_dyn e_wt e_bq`. -/
theorem rimBudget_le_pow
    {T_km T_sq T_perm : ℕ × ℕ → ℕ}
    {c_dyn θ_dyn : ℕ × ℕ × List ℕ → ℕ} {C_wt θ_wt : ℕ → ℕ} {C_bq θ_bq : ℕ × List ℕ → ℕ}
    {e_dyn e_wt e_bq : ℕ}
    (hDyn : ∀ k nc code N, θ_dyn (k, nc, code) ≤ N →
      c_dyn (k, nc, code) * (N + 1) ≤ (N + 2) ^ e_dyn ∧
      dynAmortizedCost (c_dyn (k, nc, code)) N ≤ (N + 2) ^ e_dyn)
    (hWt : ∀ k N, θ_wt k ≤ N → C_wt k * (N + 1) ≤ (N + 2) ^ e_wt)
    (hBq : ∀ k code N, θ_bq (k, code) ≤ N → C_bq (k, code) * (N + 1) ≤ (N + 2) ^ e_bq)
    (d b N : ℕ) (hN : rimThreshold T_km T_sq T_perm θ_dyn θ_wt θ_bq (d, b) ≤ N) :
    rimBudget T_km T_sq T_perm c_dyn C_wt C_bq (d, b) N ≤
      (N + 2) ^ rimBudgetExp e_dyn e_wt e_bq := by
  unfold rimThreshold at hN
  have h2000 : 2000 ≤ N := le_trans (le_max_left _ _) hN
  have h1 := le_trans (le_max_right _ _) hN
  have hovh : rimParamOverhead T_km T_sq T_perm d b ≤ N := le_trans (le_max_left _ _) h1
  have h2 := le_trans (le_max_right _ _) h1
  have htdyn : θ_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode) ≤ N + 2 := by
    have hsub : θ_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode) - 2 ≤ N :=
      le_trans (le_max_left _ _) h2
    wr_omega
  have h3 := le_trans (le_max_right _ _) h2
  have htwt : θ_wt (rimKDyn d b) ≤ N := le_trans (le_max_left _ _) h3
  have htbq : θ_bq (rimKBq d b, (permittedPairFormula d).encode) ≤ N := le_trans (le_max_right _ _) h3
  wr_set M := N + 2
  have hM_def : M = N + 2 := rfl
  have hM2000 : 2002 ≤ M := by wr_omega
  obtain ⟨hc0_b, hdac_b⟩ := hDyn (rimKDyn d b) 1 (squareGridDynFormula (rimParam d b)).encode (N + 2) htdyn
  have hN4_le : N + 2 + 2 ≤ M ^ 2 := by wr_nlinarith only [hM_def, hM2000]
  have hpow2 : (N + 2 + 2) ^ e_dyn ≤ M ^ (2 * e_dyn) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hN4_le e_dyn
  wr_set c0 := c_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode)
  wr_set dac := dynAmortizedCost c0 (N + 2)
  have hc0_le : c0 ≤ M ^ (2 * e_dyn) :=
    le_trans (le_trans (Nat.le_mul_of_pos_right c0 (by wr_omega)) hc0_b) hpow2
  have hdac_le : dac ≤ M ^ (2 * e_dyn) := le_trans hdac_b hpow2
  wr_set cwt := C_wt (rimKDyn d b)
  have hcwt_le : cwt * (N + 1) ≤ M ^ e_wt := hWt (rimKDyn d b) N htwt
  wr_set cbq := C_bq (rimKBq d b, (permittedPairFormula d).encode)
  have hcbq_le : cbq * (N + 1) ≤ M ^ e_bq := hBq (rimKBq d b) (permittedPairFormula d).encode N htbq
  have hcbq1 : cbq ≤ M ^ e_bq := le_trans (Nat.le_mul_of_pos_right cbq (by wr_omega)) hcbq_le
  have hPiece1 : rimParamOverhead T_km T_sq T_perm d b ≤ 2 * M ^ 11 := by
    have hM11 : M ≤ M ^ 11 := Nat.le_self_pow (by decide) M
    wr_omega
  have hgoal := rimBudget_le_pow_arith hM_def hM2000 rfl rfl hc0_le hdac_le hcwt_le hcbq_le hcbq1 hPiece1
  unfold rimBudget rimBudgetExp clearingSweepSpace clearingSweepCost sweepMaxOps dynTotalSpace witnessBound
  dsimp only
  have hN11 : N + 1 + 1 = N + 2 := by wr_omega
  rw [hN11]
  exact hgoal

/-! ## Part 3: Universal 2-argument evaluator & list emitter (via `PartrecEntries`) -/

/-- Specification of a 2-argument runtime evaluator for `f : ℕ × ℕ → ℕ`:
given `[a, b, hp]`, writes `f (a, b)` at `hp` and returns `v ≤ hp + T_f (a, b)`. -/
@[expose] def ceEval2Spec (w : ℕ) (f T_f : ℕ × ℕ → ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, b, r) args => ⨆ hp : ℕ,
    ⌜args = [a, b, hp] ∧ hp + T_f (a, b) + r < 2 ^ w⌝ *
    Assn.free hp (T_f (a, b) + r) * $ (T_f (a, b) : ℤ)
  post := fun (a, b, r) args v => ⨆ hp : ℕ,
    ⌜args = [a, b, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + T_f (a, b)⌝ *
    (hp ↦ f (a, b)) * Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v r

/-- Specification of a 2-argument runtime list emitter for `F : ℕ × ℕ → List ℕ`:
given `[a, b, hp]`, writes `(outPtr, (F (a, b)).length)` at `hp, hp + 1` and `F (a, b)` at
`outPtr` inside `[hp + 2, v)`, returning `v ≤ hp + T_F (a, b)`. -/
@[expose] def ceEmitList2Spec (w : ℕ) (F : ℕ × ℕ → List ℕ) (T_F : ℕ × ℕ → ℕ) :
    Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, b, r) args => ⨆ hp : ℕ,
    ⌜args = [a, b, hp] ∧ hp + T_F (a, b) + r < 2 ^ w⌝ *
    Assn.free hp (T_F (a, b) + r) * $ (T_F (a, b) : ℤ)
  post := fun (a, b, r) args v => ⨆ (hp : ℕ) (outPtr : ℕ),
    ⌜args = [a, b, hp] ∧ hp + 2 ≤ outPtr ∧ outPtr + (F (a, b)).length ≤ v ∧
      v ≤ hp + T_F (a, b)⌝ *
    (hp ↦ outPtr) * (hp + 1 ↦ (F (a, b)).length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr (F (a, b)) *
    Assn.block (outPtr + (F (a, b)).length) (v - (outPtr + (F (a, b)).length)) *
    Assn.free v r

wram_def ceEval2Body (pairP eval1P : ℕ) (a, b, hp) {
  ab := pairP(a, b)
  vEnd := eval1P(ab, hp)
  return vEnd
}

wram_def ceEmitList2Body (pairP evalLenP evalWordP : ℕ) (a, b, hp) {
  ab := pairP(a, b)
  h1 := evalLenP(ab, hp + 2)
  len := mem[hp + 2]
  outPtr := h1
  mem[hp] := outPtr
  mem[hp + 1] := len
  cur := outPtr + len
  for i in 0 .. len {
    abi := pairP(ab, i)
    tmp := cur
    cur := evalWordP(abi, tmp)
    v := mem[tmp]
    mem[outPtr + i] := v
    skip
  }
  return cur
}

private lemma str_pfx_inj' (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro s1 s2 h
  have h1 := congrArg String.toList h
  simp only [String.toList_append] at h1
  exact String.ext_iff.mpr (List.append_cancel_left h1)

/-- Universal 2-argument runtime evaluator built on `codeEval_boundEntry`. -/
theorem ceEval2_of_computable {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    ∃ (T_f : ℕ × ℕ → ℕ) (mod : Module String) (entry : String),
      Computable T_f ∧
      mod.NoRand ∧ mod.names.Nodup ∧ entry ∈ mod.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
        Meets w prog (idx entry) (ceEval2Spec w f T_f) := by
  have hf1 : Computable (fun x : ℕ => f x.unpair) := hf.comp Primrec.unpair.to_comp
  obtain ⟨T1, hT1_comp, mod1, ent1, hnr1, hnd1, _, hmeets1⟩ := codeEval_boundEntry hf1
  let sqMax : ℕ × ℕ → ℕ := fun p => (max p.1 p.2 + 1) * (max p.1 p.2 + 1)
  have hsqMax : Computable sqMax := by
    have hm : Computable (fun p : ℕ × ℕ => max p.1 p.2 + 1) :=
      Primrec.nat_add.to_comp.comp primrec_max.to_comp (Computable.const 1)
    exact Primrec.nat_mul.to_comp.comp hm hm
  let T_f : ℕ × ℕ → ℕ := fun p => T1 (Nat.pair p.1 p.2) + f p + sqMax p + 100
  have hTf_comp : Computable T_f :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp (hT1_comp.comp Primrec₂.natPair.to_comp) hf) hsqMax)
      (Computable.const 100)
  let mod1R : Module String := renameModule ("e1_" ++ ·) mod1
  let mod2 : Module String :=
    ⟨mod1R.procs ++ [("cePair", fun _ => cePairNumProg),
      ("ceEval2", fun idx => ceEval2Body (idx "cePair") (idx ("e1_" ++ ent1)))]⟩
  have hnd1R : mod1R.names.Nodup := renameModule_names_nodup (str_pfx_inj' "e1_") hnd1
  have hnot : ∀ y ∈ (["cePair", "ceEval2"] : List String), y ∉ mod1R.names := by
    intro y hy hm
    rw [renameModule_names] at hm
    obtain ⟨s, _, hs⟩ := List.mem_map.mp hm
    have := congrArg String.toList hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> simp [String.toList_append] at this
  refine ⟨T_f, mod2, "ceEval2", hTf_comp, ?_, ?_, ?_, ?_⟩
  · intro q hq idx
    simp only [mod2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | rfl | rfl
    · exact renameModule_noRand ("e1_" ++ ·) hnr1 q hq idx
    · wram_no_rand
    · unfold ceEval2Body; wram_no_rand
  · have hnames : mod2.names = mod1R.names ++ ["cePair", "ceEval2"] := by
      simp [mod2, Module.names, List.map_append]
    rw [hnames, List.nodup_append]
    exact ⟨hnd1R, by decide, fun x hx y hy hxy => hnot y hy (hxy ▸ hx)⟩
  · simp [mod2, Module.names]
  · intro w prog idx hpl
    have hpl1R : mod1R.Placed prog idx := fun n b hq => hpl n b (List.mem_append_left _ hq)
    have he1 := hmeets1 w prog (idx ∘ ("e1_" ++ ·)) (placed_of_renameModule hpl1R)
    have hpair := cePairNum_meets (w := w) (hpl "cePair" (fun _ => cePairNumProg) (by simp [mod2]))
    have hproc := hpl "ceEval2" (fun i => ceEval2Body (i "cePair") (i ("e1_" ++ ent1))) (by simp [mod2])
    sep_enter ⟨a, b, r⟩ with hhpW
    let remExtra := f (a, b) + sqMax (a, b) + 100
    have hsp_split : Assn.free hp (T_f (a, b) + r) = Assn.free hp (T1 (Nat.pair a b) + (remExtra + r)) := by
      congr 1; dsimp only [T_f, remExtra]; wr_omega
    have hdrop : ∀ v : ℕ, Assn.free v (remExtra + r) ≤ Assn.free v r * Assn.gc := fun v => by
      rw [show remExtra + r = r + remExtra by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    have hpair_lt : (max a b + 1) * (max a b + 1) + 4 < 2 ^ w := by
      dsimp only [T_f, sqMax] at hhpW; wr_omega
    sep_step from (a, b)
    sep_apply hsp_split
    have hfa_lt : f (Nat.pair a b).unpair < 2 ^ w := by
      rw [Nat.unpair_pair]; dsimp only [T_f] at hhpW; wr_omega
    sep_step from (Nat.pair a b, remExtra + r)
    · rw [Nat.unpair_pair]
      sep_apply (hdrop vEnd)
      sep_step
      all_goals (dsimp only [T_f, remExtra] at *; push_cast; wr_omega)
    · dsimp only [T_f, remExtra] at *; wr_omega

set_option maxHeartbeats 1200000 in
/-- Universal 2-argument runtime list emitter built on `codeEval_boundEntry`. -/
theorem ceEmitList2_of_computable {F : ℕ × ℕ → List ℕ} (hF : Computable F) :
    ∃ (T_F : ℕ × ℕ → ℕ) (mod : Module String) (entry : String),
      Computable T_F ∧
      mod.NoRand ∧ mod.names.Nodup ∧ entry ∈ mod.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
        Meets w prog (idx entry) (ceEmitList2Spec w F T_F) := by
  have hLen1 : Computable (fun x : ℕ => (F x.unpair).length) :=
    Primrec.list_length.to_comp.comp (hF.comp Primrec.unpair.to_comp)
  have hWord1 : Computable (fun x : ℕ => (F x.unpair.1.unpair).getD x.unpair.2 0) :=
    (Primrec.list_getD 0).to_comp.comp
      (hF.comp (Primrec.unpair.to_comp.comp (Computable.fst.comp Primrec.unpair.to_comp)))
      (Computable.snd.comp Primrec.unpair.to_comp)
  obtain ⟨TL, hTL_comp, modL, entL, hnrL, hndL, _, hmeetsL⟩ := codeEval_boundEntry hLen1
  obtain ⟨TW, hTW_comp, modW, entW, hnrW, hndW, _, hmeetsW⟩ := codeEval_boundEntry hWord1
  let stepW : ℕ × ℕ → ℕ → ℕ := fun p i => TW (Nat.pair (Nat.pair p.1 p.2) i) + (F p).getD i 0 + 100
  let sumPrefix : ℕ × ℕ → ℕ → ℕ := fun p n => ((List.range n).map (stepW p)).sum
  let sumTW : ℕ × ℕ → ℕ := fun p => sumPrefix p (F p).length
  let sqPair : ℕ × ℕ → ℕ := fun p =>
    (max p.1 p.2 + 1) * (max p.1 p.2 + 1) +
    (max (Nat.pair p.1 p.2) (F p).length + 1) * (max (Nat.pair p.1 p.2) (F p).length + 1)
  let T_F : ℕ × ℕ → ℕ := fun p =>
    2 + TL (Nat.pair p.1 p.2) + 12 * (F p).length + sumTW p + sqPair p + 300
  have hLenC : Computable (fun p : ℕ × ℕ => (F p).length) := Primrec.list_length.to_comp.comp hF
  have hsqPair : Computable sqPair := by
    have hm1 : Computable (fun p : ℕ × ℕ => max p.1 p.2 + 1) :=
      Primrec.nat_add.to_comp.comp primrec_max.to_comp (Computable.const 1)
    have hm2 : Computable (fun p : ℕ × ℕ => max (Nat.pair p.1 p.2) (F p).length + 1) :=
      Primrec.nat_add.to_comp.comp
        (primrec_max.to_comp.comp Primrec₂.natPair.to_comp hLenC) (Computable.const 1)
    exact Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hm1 hm1)
      (Primrec.nat_mul.to_comp.comp hm2 hm2)
  have hsumTW_comp : Computable sumTW := by
    have hstep : Computable (fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.2 + stepW q.1 q.2.1) :=
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp
            (hTW_comp.comp (Primrec₂.natPair.to_comp.comp
              (Primrec₂.natPair.to_comp.comp
                (Computable.fst.comp Computable.fst)
                (Computable.snd.comp Computable.fst))
              (Computable.fst.comp Computable.snd)))
            ((Primrec.list_getD 0).to_comp.comp (hF.comp Computable.fst)
              (Computable.fst.comp Computable.snd)))
          (Computable.const 100))
    have hrec : Partrec fun p : ℕ × ℕ =>
        Nat.rec (motive := fun _ => Part ℕ) (Part.some 0)
          (fun i ih => ih.bind fun acc => Part.some (acc + stepW p i)) (F p).length :=
      Partrec.nat_rec hLenC (Computable.const 0)
        (Computable₂.partrec₂ (f := fun (p : ℕ × ℕ) (q : ℕ × ℕ) => q.2 + stepW p q.1) hstep)
    refine Partrec.of_eq_tot hrec fun p => ?_
    have hgo : ∀ n, Part.some (sumPrefix p n) =
        Nat.rec (motive := fun _ => Part ℕ) (Part.some 0)
          (fun i ih => ih.bind fun acc => Part.some (acc + stepW p i)) n := by
      intro n; induction n with
      | zero => simp [sumPrefix]
      | succ n ih =>
        simp only [sumPrefix, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
        rw [← ih, Part.bind_some]
    rw [← hgo (F p).length]; exact Part.mem_some _
  have hTf_comp : Computable T_F :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp
            (Primrec.nat_add.to_comp.comp (Computable.const 2)
              (hTL_comp.comp Primrec₂.natPair.to_comp))
            (Primrec.nat_mul.to_comp.comp (Computable.const 12) hLenC))
          hsumTW_comp)
        hsqPair)
      (Computable.const 300)
  let modLR : Module String := renameModule ("el_" ++ ·) modL
  let modWR : Module String := renameModule ("ew_" ++ ·) modW
  let modE : Module String :=
    ⟨modLR.procs ++ modWR.procs ++
      [("cePair", fun _ => cePairNumProg),
       ("ceEmitList2", fun idx => ceEmitList2Body (idx "cePair") (idx ("el_" ++ entL)) (idx ("ew_" ++ entW)))]⟩
  have hndLR : modLR.names.Nodup := renameModule_names_nodup (str_pfx_inj' "el_") hndL
  have hndWR : modWR.names.Nodup := renameModule_names_nodup (str_pfx_inj' "ew_") hndW
  have hdisj_LR_WR : ∀ x ∈ modLR.names, ∀ y ∈ modWR.names, x ≠ y := by
    intro x hx y hy hEq; subst hEq
    rw [renameModule_names] at hx hy
    obtain ⟨sx, _, hsx⟩ := List.mem_map.mp hx
    obtain ⟨sy, _, hsy⟩ := List.mem_map.mp hy
    have := congrArg String.toList (hsx.trans hsy.symm)
    simp [String.toList_append] at this
  have hnot_tail : ∀ y ∈ (["cePair", "ceEmitList2"] : List String),
      y ∉ modLR.names ∧ y ∉ modWR.names := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    constructor <;> (
      intro hm; rw [renameModule_names] at hm
      obtain ⟨s, _, hs⟩ := List.mem_map.mp hm
      have := congrArg String.toList hs
      rcases hy with rfl | rfl <;> simp [String.toList_append] at this)
  refine ⟨T_F, modE, "ceEmitList2", hTf_comp, ?_, ?_, ?_, ?_⟩
  · intro q hq idx
    simp only [modE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (hq | hq) | rfl | rfl
    · exact renameModule_noRand ("el_" ++ ·) hnrL q hq idx
    · exact renameModule_noRand ("ew_" ++ ·) hnrW q hq idx
    · wram_no_rand
    · unfold ceEmitList2Body; wram_no_rand
  · have hnames : modE.names = (modLR.names ++ modWR.names) ++ ["cePair", "ceEmitList2"] := by
      simp [modE, Module.names, List.map_append]
    rw [hnames, List.nodup_append, List.nodup_append]
    refine ⟨⟨hndLR, hndWR, hdisj_LR_WR⟩, by decide, fun x hx y hy hxy => ?_⟩
    subst hxy
    rcases List.mem_append.mp hx with hx | hx
    · exact (hnot_tail x hy).1 hx
    · exact (hnot_tail x hy).2 hx
  · simp [modE, Module.names]
  · intro w prog idx hpl
    have hplLR : modLR.Placed prog idx := fun n b hq => hpl n b (List.mem_append_left _ (List.mem_append_left _ hq))
    have hplWR : modWR.Placed prog idx := fun n b hq => hpl n b (List.mem_append_left _ (List.mem_append_right _ hq))
    have hL := hmeetsL w prog (idx ∘ ("el_" ++ ·)) (placed_of_renameModule hplLR)
    have hW := hmeetsW w prog (idx ∘ ("ew_" ++ ·)) (placed_of_renameModule hplWR)
    have hpair := cePairNum_meets (w := w) (hpl "cePair" (fun _ => cePairNumProg) (by simp [modE]))
    have hproc := hpl "ceEmitList2" (fun i => ceEmitList2Body (i "cePair") (i ("el_" ++ entL)) (i ("ew_" ++ entW))) (by simp [modE])
    sep_enter ⟨a, b, r⟩ with hhpW
    wr_set L := F (a, b)
    have hLlen : L.length = (F (a, b)).length := rfl
    have hpair1_lt : (max a b + 1) * (max a b + 1) + 4 < 2 ^ w := by
      dsimp only [T_F, sqPair] at hhpW; wr_omega
    sep_step from (a, b) -- ab := pairP(a, b)
    have hlen_lt : (F (Nat.pair a b).unpair).length < 2 ^ w := by
      rw [Nat.unpair_pair]; dsimp only [T_F] at hhpW; wr_omega
    let extraSp := 11 * L.length + sqPair (a, b) + 180
    have hrem1_def : T_F (a, b) + r = 2 + (TL (Nat.pair a b) + (L.length + sumTW (a, b) + 120 + (extraSp + r))) := by
      dsimp only [T_F, L, extraSp]; wr_omega
    have hsplit0 : Assn.free hp (T_F (a, b) + r) =
        (hp ↦ 0) * (hp + 1 ↦ 0) *
          Assn.free (hp + 2) (TL (Nat.pair a b) + (L.length + sumTW (a, b) + 120 + (extraSp + r))) := by
      rw [hrem1_def, show 2 + (TL (Nat.pair a b) + (L.length + sumTW (a, b) + 120 + (extraSp + r))) =
        (TL (Nat.pair a b) + (L.length + sumTW (a, b) + 120 + (extraSp + r))) + 1 + 1 by wr_omega,
        Assn.free_succ, Assn.free_succ]
      ac_rfl
    sep_apply hsplit0
    sep_step from (Nat.pair a b, L.length + sumTW (a, b) + 120 + (extraSp + r)) -- h1 := evalLenP(ab, hp + 2)
    · rw [Nat.unpair_pair] at *
      sep_step -- len := mem[hp + 2]
      subst len
      sep_step -- outPtr := h1
      sep_step -- mem[hp] := outPtr
      sep_step -- mem[hp + 1] := len
      sep_step -- cur := outPtr + len
      subst cur
      have hblk_pre : (hp + 2 ↦ L.length) * Assn.block (hp + 2 + 1) (h1 - (hp + 2 + 1)) ≤
          Assn.block (hp + 2) (h1 - (hp + 2)) := by
        have h1pt : (hp + 2 ↦ L.length) ≤ Assn.block (hp + 2) 1 := by
          simpa [Assn.list_cons, Assn.list_nil, mul_one] using
            Assn.list_le_block (a := hp + 2) (l := [L.length]) rfl
        calc _ ≤ Assn.block (hp + 2) 1 * Assn.block (hp + 2 + 1) (h1 - (hp + 2 + 1)) :=
              Assn.mul_le_mul_of_le h1pt le_rfl
          _ = Assn.block (hp + 2) (h1 - (hp + 2)) := by rw [← Assn.block_add]; congr 1; wr_omega
      sep_apply hblk_pre
      have hfree_split : Assn.free h1 (L.length + sumTW (a, b) + 120 + (extraSp + r)) ≤
          Assn.list h1 (L.take 0 ++ List.replicate (L.length - 0) 0) *
          Assn.block (h1 + L.length) (h1 + L.length - (h1 + L.length)) *
          Assn.free (h1 + L.length) (sumTW (a, b) - sumPrefix (a, b) 0 + 120 + r) * Assn.gc := by
        have h1eq : L.take 0 ++ List.replicate (L.length - 0) 0 = List.replicate L.length 0 := by simp
        have hsp0 : sumPrefix (a, b) 0 = 0 := by simp [sumPrefix]
        rw [h1eq, hsp0, Nat.sub_zero, Nat.sub_self, Assn.block_zero, mul_one,
          show L.length + sumTW (a, b) + 120 + (extraSp + r) =
            L.length + ((sumTW (a, b) + 120 + r) + extraSp) by wr_omega,
          Assn.free_add', Assn.free_add', Assn.free, mul_assoc]
        exact Assn.mul_le_mul_of_le le_rfl
          (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc)
      sep_apply hfree_split
      have hsum_mono : ∀ i ≤ L.length, sumPrefix (a, b) i ≤ sumTW (a, b) := by
        intro i hi
        have hsplit := List.take_append_drop i (List.range L.length)
        have htk : (List.range L.length).take i = List.range i := by
          rw [List.take_range, Nat.min_eq_left hi]
        have h1s : sumTW (a, b) = sumPrefix (a, b) i + (((List.range L.length).drop i).map (stepW (a, b))).sum := by
          dsimp only [sumTW, sumPrefix]
          rw [← htk, ← List.sum_append, ← List.map_append, hsplit]
        wr_omega
      have hsum_succ : ∀ i, sumPrefix (a, b) (i + 1) =
          sumPrefix (a, b) i + TW (Nat.pair (Nat.pair a b) i) + L.getD i 0 + 100 := by
        intro i
        simp only [sumPrefix, stepW, L, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
        wr_omega
      sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ) =>
        let curV := st.1
        ⟨[a, b, hp, Nat.pair a b, h1, L.length, h1, curV, i, st.2.1, st.2.2.1, st.2.2.2],
         i ≤ L.length ∧ h1 + L.length ≤ curV ∧ curV ≤ h1 + L.length + sumPrefix (a, b) i,
         (sumTW (a, b) - sumPrefix (a, b) i) + 20,
         [hp ↦ h1, hp + 1 ↦ L.length, Assn.block (hp + 2) (h1 - (hp + 2)),
          Assn.list h1 (L.take i ++ List.replicate (L.length - i) 0),
          Assn.block (h1 + L.length) (curV - (h1 + L.length)),
          Assn.free curV (sumTW (a, b) - sumPrefix (a, b) i + 120 + r)]⟩)
        with ⟨curV, abiV, tmpV, valV⟩
      · have hcur_lo : h1 + L.length ≤ curV := by assumption
        have hcur_hi : curV ≤ h1 + L.length + sumPrefix (a, b) i := by assumption
        have hi_lt : i < L.length := by rw [hLlen]; exact hhi
        have hsp_le : sumPrefix (a, b) (i + 1) ≤ sumTW (a, b) := hsum_mono (i + 1) (by wr_omega)
        have hsp_step := hsum_succ i
        have hpair2_lt : (max (Nat.pair a b) i + 1) * (max (Nat.pair a b) i + 1) + 4 < 2 ^ w := by
          have hm : max (Nat.pair a b) i + 1 ≤ max (Nat.pair a b) (F (a, b)).length + 1 := by
            have : i ≤ (F (a, b)).length := le_of_lt hi_lt
            wr_omega
          have hsq : (max (Nat.pair a b) i + 1) * (max (Nat.pair a b) i + 1) ≤
              (max (Nat.pair a b) (F (a, b)).length + 1) * (max (Nat.pair a b) (F (a, b)).length + 1) :=
            Nat.mul_le_mul hm hm
          dsimp only [T_F, sqPair] at hhpW; wr_omega
        sep_step from (Nat.pair a b, i) -- abi := pairP(ab, i)
        let padW := L.getD i 0 + 100
        have hrem_eq : sumTW (a, b) - sumPrefix (a, b) i + 120 + r =
            TW (Nat.pair (Nat.pair a b) i) + (sumTW (a, b) - sumPrefix (a, b) (i + 1) + padW + 120 + r) := by
          dsimp only [padW]; wr_omega
        sep_step -- tmp := cur
        sep_apply (congrArg (Assn.free curV) hrem_eq)
        have hword_lt : (F (Nat.pair (Nat.pair a b) i).unpair.1.unpair).getD (Nat.pair (Nat.pair a b) i).unpair.2 0 < 2 ^ w := by
          simp only [Nat.unpair_pair]
          have : L.getD i 0 ≤ sumTW (a, b) := by dsimp only [L] at *; wr_omega
          dsimp only [T_F, L] at hhpW this; wr_omega
        sep_step from (Nat.pair (Nat.pair a b) i, sumTW (a, b) - sumPrefix (a, b) (i + 1) + padW + 120 + r)
        · simp only [Nat.unpair_pair] at *
          sep_step -- v := mem[tmp]
          have hbuf_i : i < (L.take i ++ List.replicate (L.length - i) 0).length := by
            simp only [List.length_append, List.length_take, List.length_replicate]; wr_omega
          sep_step -- mem[outPtr + i] := v
          have hblk_grow : Assn.block (h1 + L.length) (curV - (h1 + L.length)) *
              (curV ↦ L.getD i 0) * Assn.block (curV + 1) (cur - (curV + 1)) ≤
              Assn.block (h1 + L.length) (cur - (h1 + L.length)) := by
            have h1pt : (curV ↦ L.getD i 0) ≤ Assn.block curV 1 := by
              simpa [Assn.list_cons, Assn.list_nil, mul_one] using
                Assn.list_le_block (a := curV) (l := [L.getD i 0]) rfl
            calc _ ≤ Assn.block (h1 + L.length) (curV - (h1 + L.length)) * Assn.block curV 1 *
                  Assn.block (curV + 1) (cur - (curV + 1)) :=
                Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1pt) le_rfl
              _ = Assn.block (h1 + L.length) (curV - (h1 + L.length)) *
                  Assn.block (h1 + L.length + (curV - (h1 + L.length))) 1 *
                  Assn.block (h1 + L.length + (curV - (h1 + L.length) + 1)) (cur - (curV + 1)) := by
                congr 1
                · congr 1; congr 1; wr_omega
                · congr 1; wr_omega
              _ = Assn.block (h1 + L.length) (cur - (h1 + L.length)) := by
                rw [← Assn.block_add, ← Assn.block_add]
                congr 1; wr_omega
          have hfree_drop : Assn.free cur (sumTW (a, b) - sumPrefix (a, b) (i + 1) + padW + 120 + r) ≤
              Assn.free cur (sumTW (a, b) - sumPrefix (a, b) (i + 1) + 120 + r) * Assn.gc := by
            rw [show sumTW (a, b) - sumPrefix (a, b) (i + 1) + padW + 120 + r =
              (sumTW (a, b) - sumPrefix (a, b) (i + 1) + 120 + r) + padW by wr_omega, Assn.free_add']
            exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
          have hout_upd : (L.take i ++ List.replicate (L.length - i) 0).set i (L.getD i 0) =
              L.take (i + 1) ++ List.replicate (L.length - (i + 1)) 0 := by
            have htk_len : (L.take i).length = i := by rw [List.length_take]; wr_omega
            have hrep : List.replicate (L.length - i) 0 = 0 :: List.replicate (L.length - (i + 1)) 0 := by
              rw [show L.length - i = (L.length - (i + 1)) + 1 by wr_omega, List.replicate_succ]
            rw [hrep, List.set_append, htk_len, ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl i)),
              Nat.sub_self, List.set_cons_zero,
              List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
              List.getD_eq_getElem _ _ hi_lt, List.append_assoc, List.singleton_append]
          sep_apply hblk_grow
          sep_apply hfree_drop
          sep_apply (congrArg (Assn.list h1) hout_upd)
          sep_step -- skip
      · have hcur_lo : h1 + L.length ≤ curV := by assumption
        have hcur_hi : curV ≤ h1 + L.length + sumPrefix (a, b) L.length := by assumption
        have hdone_list : L.take L.length ++ List.replicate (L.length - L.length) 0 = L := by simp
        sep_apply (congrArg (Assn.list h1) hdone_list)
        have hfree_fin : Assn.free curV (sumTW (a, b) - sumPrefix (a, b) L.length + 120 + r) ≤
            Assn.free curV r * Assn.gc := by
          rw [show sumTW (a, b) - sumPrefix (a, b) L.length + 120 + r = r + 120 by dsimp only [sumTW, L]; wr_omega,
            Assn.free_add']
          exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
        sep_apply hfree_fin
        sep_step -- return cur
        all_goals (dsimp only [T_F, sumTW, L] at *; wr_omega)

end

end MinorDecomp
