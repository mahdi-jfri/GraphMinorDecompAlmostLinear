module

public import MinorDecomp.Rim.RimTrace
public import MinorDecomp.Rim.PermittedEmit
public import MinorDecomp.Rim.SquareEmitProg
public import MinorDecomp.Drivers.ForcingBound
import Mathlib.Computability.Primrec.List

/-!
# Almost-linear budget, computable threshold, and threshold tester for `FindRim`

This file builds the parameter-accounting and capped-evaluation layer of `FindRimContract`
(Section 2, "Module contracts"; Theorem 9.1) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

1. **Computable parameter functions and formula-encoding primitivity:**
   `rimGridN`, `rimKMiss`, `rimKDyn`, `rimKBq`, `primrec_permittedPairFormula_encode`, and
   `primrec_squareGridDynFormula_encode`.
2. **Global almost-linear budget `rimBudget`:** upper-bounds both heap space and total running
   time of `findRimEntry` on any valid society `S` of size `N`, proved `AlmostLinear` in
   `rimBudget_almostLinear`.
3. **Computable threshold `rimThreshold`:** guarantees `rimBudget ... (d, b) N ≤ (N + 2) ^ e_rim`
   for a fixed exponent `e_rim = 2 * e_dyn + e_wt + e_bq + 20` independent of `(d, b)`
   (`rimBudget_le_pow`).
4. **Verified threshold tester `findRimFits` (`rimFitsMod`):** tests `rimThreshold ... (d, b) ≤ N`
   on the Word RAM in polynomial space `fitsSpace2 (rimFitsDegree d_dyn d_wt d_bq) d b N` and
   `AlmostLinear` time `rimFitsCost`, meeting `thresholdFitsSpec2`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Mso MinorDecomp.Dyn

/-! ## Part 1: Parameter functions and computability -/

@[expose] public section

/-- Concrete base constant ensuring all template lengths and word-size constants fit below `N`. -/
def rimMinBase : ℕ :=
  max 2000 (max sqStaticLen (max permStaticLen sqTplMax))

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

/-- Exact length of `(permittedPairFormula d).encode`. -/
def rimPermLen (d : ℕ) : ℕ :=
  permStaticLen + 16 * d + 6

/-- Parameter-dependent overhead (independent of `N`) for formula emission and bound evaluation. -/
def rimParamOverhead (d b : ℕ) : ℕ :=
  rimKBq d b + 15 * rimGridN d b + squareEmitLenBound (rimParam d b) +
  squareEmitCost (rimParam d b) + emitPermittedPairCost d + 1150 * rimGridN d b + 5000

/-- Global time and space budget `T_rim (d, b) N` of `findRimEntry`. -/
noncomputable def rimBudget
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
  rimParamOverhead d b +
    clearingSweepSpace c0 (N + 1) (3 * N) +
    clearingSweepCost c0 (N + 1) (3 * N) +
    2 * wtB + 2 * bqB + bqOut + linWork

/-- Computable threshold `θ_rim (d, b)` beyond which `rimBudget` fits in `(N + 2) ^ e_rim`. -/
def rimThreshold
    (θ_dyn : ℕ × ℕ × List ℕ → ℕ) (θ_wt : ℕ → ℕ) (θ_bq : ℕ × List ℕ → ℕ)
    (q : ℕ × ℕ) : ℕ :=
  let d := q.1
  let b := q.2
  let p := rimParam d b
  let n_g := rimGridN d b
  let k_dyn := rimKDyn d b
  let k_bq := rimKBq d b
  max rimMinBase
    (max d
      (max b
        (max p
          (max (15 * n_g)
            (max (squareEmitLenBound p)
              (max (rimPermLen d)
                (max k_bq
                  (max (θ_dyn (k_dyn, 1, (squareGridDynFormula p).encode) - 2)
                    (max (θ_wt k_dyn)
                      (θ_bq (k_bq, (permittedPairFormula d).encode)))))))))))

/-- Fixed space exponent for `findRimFits`, chosen large enough that `rimMinBase < 2 ^ (dFits + 1)`
even at `d = b = N = 0` and all three sub-testers fit inside `fitsSpace2`. -/
def rimFitsDegree (d_dyn d_wt d_bq : ℕ) : ℕ :=
  2 * max d_dyn (max d_wt d_bq) + max 12 (Nat.log2 rimMinBase + 2)

/-- Fixed polynomial bound exponent for `rimBudget` above `rimThreshold`. -/
def rimBudgetExp (e_dyn e_wt e_bq : ℕ) : ℕ :=
  2 * e_dyn + e_wt + e_bq + 20

/-- Numeric early-exit guards of `findRimFits` checked before emitting the formulas and calling
the three sub-testers (`dynFitsP`, `wtFitsP`, `bqFitsP`). -/
def rimFitsGuards (d b N : ℕ) : Prop :=
  rimMinBase ≤ N ∧ d ≤ N ∧ b ≤ N ∧ rimParam d b ≤ N ∧
    15 * rimGridN d b ≤ N ∧ squareEmitLenBound (rimParam d b) ≤ N ∧
    rimPermLen d ≤ N ∧ rimKBq d b ≤ N

instance (d b N : ℕ) : Decidable (rimFitsGuards d b N) := by
  unfold rimFitsGuards; infer_instance

/-- Almost-linear and polynomial-in-`(d, b, N)` time bound of `findRimFits`.
Guards each stage by the exact early-exit checks that precede it in `findRimFits`. -/
def rimFitsCost
    (T_dyn : ℕ × ℕ × List ℕ → ℕ → ℕ) (T_wt : ℕ → ℕ → ℕ) (T_bq : ℕ × List ℕ → ℕ → ℕ)
    (q : ℕ × ℕ) (N : ℕ) : ℕ :=
  let d := q.1
  let b := q.2
  let p := rimParam d b
  let k_dyn := rimKDyn d b
  let k_bq := rimKBq d b
  (if 15 * rimGridN d b ≤ N then 1150 * rimGridN d b else 0) +
    (if rimFitsGuards d b N then
      squareEmitCost p + emitPermittedPairCost d +
        T_dyn (k_dyn, 1, (squareGridDynFormula p).encode) (N + 2) +
        T_wt k_dyn N +
        T_bq (k_bq, (permittedPairFormula d).encode) N
     else 0) + 1000

end

/-! ## Monotonicity of `dynAmortizedCost` and `rimPermLen` -/

public section

theorem rimPermLen_eq (d : ℕ) : (permittedPairFormula d).encode.length = rimPermLen d := by
  rw [permittedPairFormula_encode_eq d]
  simp only [List.length_append, List.length_replicate, vNotInBoundWords_length, rimPermLen,
    permStaticLen]
  wr_omega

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

private lemma primrec_rimParam : Primrec (fun q : ℕ × ℕ => rimParam q.1 q.2) := by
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

private lemma primrec_rimKMiss : Primrec (fun q : ℕ × ℕ => rimKMiss q.1 q.2) :=
  primrec_planarForcingBound.comp primrec_rimGridN

private lemma primrec_rimKDyn : Primrec (fun q : ℕ × ℕ => rimKDyn q.1 q.2) :=
  Primrec.nat_add.comp primrec_rimKMiss (Primrec.const 1)

private lemma primrec_rimKBq : Primrec (fun q : ℕ × ℕ => rimKBq q.1 q.2) := by
  unfold rimKBq widthTestBound
  exact Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp primrec_rimKDyn (Primrec.const 1))

private lemma primrec_rimPermLen : Primrec rimPermLen := by
  unfold rimPermLen
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const permStaticLen)
      (Primrec.nat_mul.comp (Primrec.const 16) Primrec.id))
    (Primrec.const 6)

private lemma primrec_emitPermittedPairCost : Primrec emitPermittedPairCost := by
  unfold emitPermittedPairCost
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const (10 * permStaticLen))
      (Primrec.nat_mul.comp (Primrec.const 250) Primrec.id))
    (Primrec.const 300)

private lemma primrec_squareEmitLenBound : Primrec squareEmitLenBound := by
  unfold squareEmitLenBound
  have hh : Primrec hParam := primrec_hParam
  have hN : Primrec (fun p => hParam p * hParam p) := Primrec.nat_mul.comp hh hh
  have hL : Primrec (fun p => ringLen (hParam p) 0) := primrec_ringLen0.comp hh
  have hsum : Primrec (fun p =>
      hParam p * hParam p + hParam p * hParam p * (hParam p * hParam p) +
        2 * (hParam p * hParam p) + ringLen (hParam p) 0 + ringLen (hParam p) 0 +
        ringLen (hParam p) 0 * ringLen (hParam p) 0) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp hN (Primrec.nat_mul.comp hN hN))
            (Primrec.nat_mul.comp (Primrec.const 2) hN))
          hL)
        hL)
      (Primrec.nat_mul.comp hL hL)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const sqStaticLen)
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp hN (Primrec.const 3))))
      (Primrec.nat_mul.comp (Primrec.const 7) hL))
    (Primrec.nat_mul.comp hsum (Primrec.const sqTplMax))

private lemma primrec_squareEmitCost : Primrec squareEmitCost := by
  unfold squareEmitCost
  have hh : Primrec hParam := primrec_hParam
  have hN : Primrec (fun p => hParam p * hParam p) := Primrec.nat_mul.comp hh hh
  have hL : Primrec (fun p => ringLen (hParam p) 0) := primrec_ringLen0.comp hh
  have h1 := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 50) hN) (Primrec.const 500)
  have h2 := Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp hN (Primrec.const (11 * tplVConnC.length + 50)))
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp hN hN) (Primrec.const (11 * tplVDisjC.length + 50))))
      (Primrec.nat_mul.comp (Primrec.const 60) hN))
    (Primrec.const 300)
  have h3 := Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) (Primrec.const (11 * tplEdgeBetwC.length + 65)))
      (Primrec.nat_mul.comp (Primrec.const 120) hh))
    (Primrec.const 300)
  have h4 := Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const (11 * tplC4Hdr.length)) (Primrec.const (11 * tplC56.length)))
      (Primrec.nat_mul.comp (Primrec.const 180) hL))
    (Primrec.const 250)
  have h5 := Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp hL (Primrec.const (11 * tplSegConnC.length + 11 * tplUniqEdgeC.length + 400)))
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp hL hL) (Primrec.const (11 * tplNoEdgeC.length + 300))))
      (Primrec.nat_mul.comp (Primrec.const 60) hL))
    (Primrec.const 400)
  have h6 : Primrec (fun _ : ℕ => 11 * tplC9to11.length + 5) := Primrec.const _
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.nat_add.comp h1 h2) h3) h4) h5) h6)
    (Primrec.const 500)

private lemma primrec_rimParamOverhead : Primrec (fun q : ℕ × ℕ => rimParamOverhead q.1 q.2) := by
  unfold rimParamOverhead
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp primrec_rimKBq
              (Primrec.nat_mul.comp (Primrec.const 15) primrec_rimGridN))
            (primrec_squareEmitLenBound.comp primrec_rimParam))
          (primrec_squareEmitCost.comp primrec_rimParam))
        (primrec_emitPermittedPairCost.comp Primrec.fst))
      (Primrec.nat_mul.comp (Primrec.const 1150) primrec_rimGridN))
    (Primrec.const 5000)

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

private lemma primrec_map_emitAtom (tpl : List EmitAtom) :
    Primrec (fun q : (ℕ × ℕ) × ℕ => tpl.map (EmitAtom.eval q.1.1 q.1.2 q.2)) := by
  induction tpl with
  | nil => exact Primrec.const []
  | cons x tl ih =>
    refine Primrec.list_cons.comp ?_ ih
    cases x with
    | lit v => exact Primrec.const v
    | aAdd d => exact Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const d)
    | bAdd d => exact Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const d)
    | cAdd d => exact Primrec.nat_add.comp Primrec.snd (Primrec.const d)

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

set_option maxHeartbeats 1200000 in
public theorem primrec_squareGridDynFormula_encode :
    Primrec (fun p : ℕ => (squareGridDynFormula p).encode) := by
  have heq : (fun p : ℕ => (squareGridDynFormula p).encode) = fun p =>
      let h := hParam p
      let N := h * h
      let L := ringLen h 0
      let cIdx := gridVertex h (gridCenterRow p) (gridCenterRow p)
      sqHdr ++
      ((List.range (N + 3)).flatMap fun i => [11, 1 + i]) ++ [12, 0] ++
      sqC1Words N ++ sqC2Words N ++ sqC3Words h N ++ sqC4Words h N L ++
      sqC56Words N ++ sqC7Words h N L ++ sqC8aWords h N L ++ sqC8bWords h N L ++
      sqC9to11Words N cIdx := by
    funext p; exact squareGridDynFormula_encode_eq p
  rw [heq]
  have hh : Primrec hParam := primrec_hParam
  have hN : Primrec (fun p => hParam p * hParam p) := Primrec.nat_mul.comp hh hh
  have hL : Primrec (fun p => ringLen (hParam p) 0) := primrec_ringLen0.comp hh
  have hcIdx : Primrec (fun p => gridVertex (hParam p) (gridCenterRow p) (gridCenterRow p)) := by
    unfold gridVertex
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp primrec_gridCenterRow hh) primrec_gridCenterRow
  have hpref : Primrec (fun p => (List.range (hParam p * hParam p + 3)).flatMap fun i => [11, 1 + i]) :=
    Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_add.comp hN (Primrec.const 3)))
      (Primrec.list_cons.comp (Primrec.const 11)
        (Primrec.list_cons.comp (Primrec.nat_add.comp (Primrec.const 1) Primrec.snd) (Primrec.const [])))
  have hc1 : Primrec (fun N => sqC1Words N) := by
    unfold sqC1Words
    refine Primrec.list_cons.comp (Primrec.const 8)
      (Primrec.list_append.comp ?_ (Primrec.const [7, 0]))
    refine Primrec.list_flatMap Primrec.list_range ?_
    exact (primrec_map_emitAtom tplVConnC).comp
      (Primrec.pair (Primrec.pair (Primrec.nat_sub.comp Primrec.fst Primrec.snd) (Primrec.const 0))
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 4)))
  have hc2 : Primrec (fun N => sqC2Words N) := by
    unfold sqC2Words
    refine Primrec.list_cons.comp (Primrec.const 8)
      (Primrec.list_append.comp ?_ (Primrec.const [7, 0]))
    refine Primrec.list_flatMap Primrec.list_range ?_
    refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) ?_
    refine Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) ?_ (Primrec.const [])
    exact (primrec_map_emitAtom tplVDisjC).comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
          (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
        (Primrec.const 0))
  have hc3 : Primrec (fun q : ℕ × ℕ => sqC3Words q.1 q.2) := by
    unfold sqC3Words
    refine Primrec.list_cons.comp (Primrec.const 8)
      (Primrec.list_append.comp ?_ (Primrec.const [7, 0]))
    refine Primrec.list_flatMap (primrec_grid_edges.comp Primrec.fst) ?_
    exact (primrec_map_emitAtom tplEdgeBetwC).comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
        (Primrec.const 0))
  have hc4 : Primrec (fun q : (ℕ × ℕ) × ℕ => sqC4Words q.1.1 q.1.2 q.2) := by
    unfold sqC4Words
    refine Primrec.list_append.comp
      (Primrec.list_append.comp ?_ ?_) (Primrec.const [0])
    · exact (primrec_map_emitAtom tplC4Hdr).comp
        (Primrec.pair (Primrec.pair (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)) (Primrec.const 0)) (Primrec.const 0))
    · refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.snd) ?_
      exact Primrec.list_cons.comp (Primrec.const 7)
        (Primrec.list_cons.comp (Primrec.const 8)
          (Primrec.list_cons.comp (Primrec.const 7)
            (Primrec.list_cons.comp (Primrec.const 4)
              (Primrec.list_cons.comp (Primrec.const 1)
                (Primrec.list_cons.comp
                  (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
                    (primrec_ringVert0.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
                  (Primrec.const [7]))))))
  have hc56 : Primrec sqC56Words := by
    unfold sqC56Words
    exact (primrec_map_emitAtom tplC56).comp
      (Primrec.pair (Primrec.pair (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 0)) (Primrec.const 0))
  have hc7 : Primrec (fun q : (ℕ × ℕ) × ℕ => sqC7Words q.1.1 q.1.2 q.2) := by
    unfold sqC7Words
    refine Primrec.list_cons.comp (Primrec.const 8)
      (Primrec.list_append.comp ?_ (Primrec.const [7, 0]))
    refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.snd) ?_
    exact (primrec_map_emitAtom tplSegConnC).comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 1))
          (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (primrec_ringVert0.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))
        (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 4)))
  have hc8a : Primrec (fun q : (ℕ × ℕ) × ℕ => sqC8aWords q.1.1 q.1.2 q.2) := by
    unfold sqC8aWords
    refine Primrec.list_cons.comp (Primrec.const 8)
      (Primrec.list_append.comp ?_ (Primrec.const [7, 0]))
    refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.snd) ?_
    exact (primrec_map_emitAtom tplUniqEdgeC).comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (primrec_ringVert0.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
          (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (primrec_ringVert0.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.nat_mod.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
                (Primrec.snd.comp Primrec.fst)))))
        (Primrec.const 0))
  have hc8b : Primrec (fun q : (ℕ × ℕ) × ℕ => sqC8bWords q.1.1 q.1.2 q.2) := by
    unfold sqC8bWords
    refine Primrec.list_cons.comp (Primrec.const 8)
      (Primrec.list_append.comp ?_ (Primrec.const [7, 0]))
    refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.snd) ?_
    refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) ?_
    have hk1 : Primrec (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
    have hk2 : Primrec (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.2) := Primrec.snd
    have hL' : Primrec (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hh' : Primrec (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hN' : Primrec (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2) := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hcond : PrimrecPred (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        x.1.2 < x.2 ∧ x.2 ≠ (x.1.2 + 1) % x.1.1.2 ∧ x.1.2 ≠ (x.2 + 1) % x.1.1.2) :=
      (Primrec.nat_lt.comp hk1 hk2).and
        (((Primrec.eq.comp hk2 (Primrec.nat_mod.comp (Primrec.nat_add.comp hk1 (Primrec.const 1)) hL')).not).and
          ((Primrec.eq.comp hk1 (Primrec.nat_mod.comp (Primrec.nat_add.comp hk2 (Primrec.const 1)) hL')).not))
    refine Primrec.ite hcond ?_ (Primrec.const [])
    exact (primrec_map_emitAtom tplNoEdgeC).comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.nat_sub.comp hN' (primrec_ringVert0.comp hh' hk1))
          (Primrec.nat_sub.comp hN' (primrec_ringVert0.comp hh' hk2)))
        (Primrec.const 0))
  have hc9 : Primrec (fun q : ℕ × ℕ => sqC9to11Words q.1 q.2) := by
    unfold sqC9to11Words
    exact (primrec_map_emitAtom tplC9to11).comp
      (Primrec.pair
        (Primrec.pair (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
          (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 4)))
  have htrip : Primrec (fun p => ((hParam p, hParam p * hParam p), ringLen (hParam p) 0)) :=
    Primrec.pair (Primrec.pair hh hN) hL
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp
            (Primrec.list_append.comp
              (Primrec.list_append.comp
                (Primrec.list_append.comp
                  (Primrec.list_append.comp
                    (Primrec.list_append.comp
                      (Primrec.list_append.comp (Primrec.const sqHdr) hpref)
                      (Primrec.const [12, 0]))
                    (hc1.comp hN))
                  (hc2.comp hN))
                (hc3.comp (Primrec.pair hh hN)))
              (hc4.comp htrip))
            (hc56.comp hN))
          (hc7.comp htrip))
        (hc8a.comp htrip))
      (hc8b.comp htrip))
    (hc9.comp (Primrec.pair hN hcIdx))

/-! ## Part 2: `AlmostLinear` and polynomial-above-threshold proofs -/

public section

theorem rimBudget_almostLinear
    {c_dyn : ℕ × ℕ × List ℕ → ℕ} {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    (hc_dyn : Computable c_dyn) (hC_wt : Computable C_wt) (hC_bq : Computable C_bq) :
    AlmostLinear (rimBudget c_dyn C_wt C_bq) := by
  have hc0 : Computable (fun q : ℕ × ℕ => c_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode)) :=
    hc_dyn.comp (Primrec.pair primrec_rimKDyn
      (Primrec.pair (Primrec.const 1) (primrec_squareGridDynFormula_encode.comp primrec_rimParam))).to_comp
  have hcwt : Computable (fun q : ℕ × ℕ => C_wt (rimKDyn q.1 q.2)) :=
    hC_wt.comp primrec_rimKDyn.to_comp
  have hcbq : Computable (fun q : ℕ × ℕ => C_bq (rimKBq q.1 q.2, (permittedPairFormula q.1).encode)) :=
    hC_bq.comp (Primrec.pair primrec_rimKBq (primrec_permittedPairFormula_encode.comp Primrec.fst)).to_comp
  -- Bound `clearingSweepSpace` and `clearingSweepCost` by `dynTotalSpace` + linear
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
            (AlmostLinear.add (AlmostLinear.of_computable_const primrec_rimParamOverhead.to_comp) hsp_al)
            hcost_al)
          (AlmostLinear.const_mul 2 hwt_al))
        (AlmostLinear.const_mul 2 hbq_al))
      hlin_al
  exact AlmostLinear.of_le (fun q N => by unfold rimBudget; dsimp only; wr_omega) hsum_al

theorem rimThreshold_computable
    {θ_dyn : ℕ × ℕ × List ℕ → ℕ} {θ_wt : ℕ → ℕ} {θ_bq : ℕ × List ℕ → ℕ}
    (hθ_dyn : Computable θ_dyn) (hθ_wt : Computable θ_wt) (hθ_bq : Computable θ_bq) :
    Computable (rimThreshold θ_dyn θ_wt θ_bq) := by
  unfold rimThreshold
  have hmax : Computable₂ (max : ℕ → ℕ → ℕ) := primrec_max.to_comp
  have h1 : Computable (fun q : ℕ × ℕ => θ_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode) - 2) :=
    Primrec.nat_sub.to_comp.comp
      (hθ_dyn.comp (Primrec.pair primrec_rimKDyn
        (Primrec.pair (Primrec.const 1) (primrec_squareGridDynFormula_encode.comp primrec_rimParam))).to_comp)
      (Computable.const 2)
  have h2 : Computable (fun q : ℕ × ℕ => θ_wt (rimKDyn q.1 q.2)) :=
    hθ_wt.comp primrec_rimKDyn.to_comp
  have h3 : Computable (fun q : ℕ × ℕ => θ_bq (rimKBq q.1 q.2, (permittedPairFormula q.1).encode)) :=
    hθ_bq.comp (Primrec.pair primrec_rimKBq (primrec_permittedPairFormula_encode.comp Primrec.fst)).to_comp
  exact hmax.comp (Computable.const rimMinBase)
    (hmax.comp Computable.fst
      (hmax.comp Computable.snd
        (hmax.comp primrec_rimParam.to_comp
          (hmax.comp (Primrec.nat_mul.to_comp.comp (Computable.const 15) primrec_rimGridN.to_comp)
            (hmax.comp (primrec_squareEmitLenBound.comp primrec_rimParam).to_comp
              (hmax.comp (primrec_rimPermLen.comp Primrec.fst).to_comp
                (hmax.comp primrec_rimKBq.to_comp
                  (hmax.comp h1 (hmax.comp h2 h3)))))))))

theorem rimFitsCost_almostLinear
    {T_dyn : ℕ × ℕ × List ℕ → ℕ → ℕ} {T_wt : ℕ → ℕ → ℕ} {T_bq : ℕ × List ℕ → ℕ → ℕ}
    (hT_dyn : AlmostLinear T_dyn) (hT_wt : AlmostLinear T_wt) (hT_bq : AlmostLinear T_bq) :
    AlmostLinear (rimFitsCost T_dyn T_wt T_bq) := by
  have hc_const : Computable (fun q : ℕ × ℕ =>
      1150 * rimGridN q.1 q.2 + squareEmitCost (rimParam q.1 q.2) + emitPermittedPairCost q.1) :=
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 1150) primrec_rimGridN)
        (primrec_squareEmitCost.comp primrec_rimParam))
      (primrec_emitPermittedPairCost.comp Primrec.fst)).to_comp
  have hf1 : Computable (fun q : ℕ × ℕ => (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode)) :=
    (Primrec.pair primrec_rimKDyn
      (Primrec.pair (Primrec.const 1) (primrec_squareGridDynFormula_encode.comp primrec_rimParam))).to_comp
  have h1 : AlmostLinear (fun q : ℕ × ℕ => fun N =>
      T_dyn (rimKDyn q.1 q.2, 1, (squareGridDynFormula (rimParam q.1 q.2)).encode) (1 * N + 2)) :=
    (hT_dyn.comp_param hf1).comp_size_linear (Computable.const 1) (Computable.const 2)
  have h2 : AlmostLinear (fun q : ℕ × ℕ => fun N => T_wt (rimKDyn q.1 q.2) N) :=
    hT_wt.comp_param primrec_rimKDyn.to_comp
  have h3 : AlmostLinear (fun q : ℕ × ℕ => fun N =>
      T_bq (rimKBq q.1 q.2, (permittedPairFormula q.1).encode) N) :=
    hT_bq.comp_param (Primrec.pair primrec_rimKBq (primrec_permittedPairFormula_encode.comp Primrec.fst)).to_comp
  unfold rimFitsCost
  refine AlmostLinear.of_le (fun q N => ?_)
    (AlmostLinear.add
      (AlmostLinear.add
        (AlmostLinear.add
          (AlmostLinear.add (AlmostLinear.of_computable_const hc_const) h1) h2) h3)
      (AlmostLinear.const 1000))
  dsimp only
  simp only [Nat.one_mul]
  split_ifs <;> wr_omega

private lemma squareEmitCost_le_pow_aux {p M t1 t2 t3 t4 t5 t6 c4 c56 c9 : ℕ}
    (hM : 2002 ≤ M) (hp : p ≤ M)
    (ht1 : t1 ≤ M) (ht2 : t2 ≤ M) (ht3 : t3 ≤ M) (ht4 : t4 ≤ M) (ht5 : t5 ≤ M) (ht6 : t6 ≤ M)
    (hc4 : c4 ≤ M) (hc56 : c56 ≤ M) (hc9 : c9 ≤ M) :
    let h := hParam p
    let N := h * h
    let L := ringLen h 0
    (50 * N + 500) +
    (N * (11 * t1 + 50) + N * N * (11 * t2 + 50) + 60 * N + 300) +
    (2 * N * (11 * t3 + 65) + 120 * h + 300) +
    (11 * c4 + 11 * c56 + 180 * L + 250) +
    (L * (11 * t4 + 11 * t5 + 400) + L * L * (11 * t6 + 300) + 60 * L + 400) +
    (11 * c9 + 5) + 500 ≤ M ^ 11 := by
  intro h N L
  have hh_le : h ≤ 11 * M ^ 2 := by
    have hh_eq : h = 8 * p * p + 2 * p + 5 := rfl
    have hpp : p * p ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul hp hp
    have h8pp : 8 * p * p = 8 * (p * p) := Nat.mul_assoc ..
    have hM_le2 : M ≤ M ^ 2 := Nat.le_self_pow (by wr_omega) M
    wr_omega
  have hN_le : N ≤ 121 * M ^ 4 := by
    calc N = h * h := rfl
      _ ≤ (11 * M ^ 2) * (11 * M ^ 2) := Nat.mul_le_mul hh_le hh_le
      _ = 121 * M ^ 4 := by ring
  have hL_le : L ≤ 44 * M ^ 2 := by dsimp only [L, ringLen]; wr_omega
  have hNN : N * N ≤ 15000 * M ^ 8 := by
    calc N * N ≤ (121 * M ^ 4) * (121 * M ^ 4) := Nat.mul_le_mul hN_le hN_le
      _ = 14641 * M ^ 8 := by ring
      _ ≤ 15000 * M ^ 8 := Nat.mul_le_mul_right _ (by wr_omega)
  have hLL : L * L ≤ 2000 * M ^ 4 := by
    calc L * L ≤ (44 * M ^ 2) * (44 * M ^ 2) := Nat.mul_le_mul hL_le hL_le
      _ = 1936 * M ^ 4 := by ring
      _ ≤ 2000 * M ^ 4 := Nat.mul_le_mul_right _ (by wr_omega)
  have hp1 : N * (11 * t1 + 50) ≤ 121 * M ^ 4 * (11 * M + 50) := Nat.mul_le_mul hN_le (by wr_omega)
  have hp2 : N * N * (11 * t2 + 50) ≤ 15000 * M ^ 8 * (11 * M + 50) := Nat.mul_le_mul hNN (by wr_omega)
  have hp3 : 2 * N * (11 * t3 + 65) ≤ 242 * M ^ 4 * (11 * M + 65) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have hp4 : L * (11 * t4 + 11 * t5 + 400) ≤ 44 * M ^ 2 * (22 * M + 400) := Nat.mul_le_mul hL_le (by wr_omega)
  have hp5 : L * L * (11 * t6 + 300) ≤ 2000 * M ^ 4 * (11 * M + 300) := Nat.mul_le_mul hLL (by wr_omega)
  have hM1 : M ≤ M ^ 9 := Nat.le_self_pow (by wr_omega) M
  have hM2 : M ^ 2 ≤ M ^ 9 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hM3 : M ^ 3 ≤ M ^ 9 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hM4 : M ^ 4 ≤ M ^ 9 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hM5 : M ^ 5 ≤ M ^ 9 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hM8 : M ^ 8 ≤ M ^ 9 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hM9_pos : 1 ≤ M ^ 9 := Nat.one_le_pow _ _ (by wr_omega)
  have hq1 : 121 * M ^ 4 * (11 * M + 50) ≤ 2000 * M ^ 9 := by
    have : 121 * M ^ 4 * (11 * M + 50) = 1331 * M ^ 5 + 6050 * M ^ 4 := by ring
    have : 6050 * M ^ 4 ≤ 669 * M ^ 5 := by
      have hM45 : M ^ 5 = M ^ 4 * M := by ring
      calc 6050 * M ^ 4 ≤ (669 * M) * M ^ 4 := Nat.mul_le_mul_right _ (by wr_omega)
        _ = 669 * M ^ 5 := by rw [hM45]; ring
    wr_omega
  have hq2 : 15000 * M ^ 8 * (11 * M + 50) ≤ 200000 * M ^ 9 := by
    have : 15000 * M ^ 8 * (11 * M + 50) = 165000 * M ^ 9 + 750000 * M ^ 8 := by ring
    have : 750000 * M ^ 8 ≤ 35000 * M ^ 9 := by
      have hM89 : M ^ 9 = M ^ 8 * M := by ring
      calc 750000 * M ^ 8 ≤ (35000 * M) * M ^ 8 := Nat.mul_le_mul_right _ (by wr_omega)
        _ = 35000 * M ^ 9 := by rw [hM89]; ring
    wr_omega
  have hq3 : 242 * M ^ 4 * (11 * M + 65) ≤ 4000 * M ^ 9 := by
    have : 242 * M ^ 4 * (11 * M + 65) = 2662 * M ^ 5 + 15730 * M ^ 4 := by ring
    have : 15730 * M ^ 4 ≤ 1338 * M ^ 5 := by
      have hM45 : M ^ 5 = M ^ 4 * M := by ring
      calc 15730 * M ^ 4 ≤ (1338 * M) * M ^ 4 := Nat.mul_le_mul_right _ (by wr_omega)
        _ = 1338 * M ^ 5 := by rw [hM45]; ring
    wr_omega
  have hq4 : 44 * M ^ 2 * (22 * M + 400) ≤ 2000 * M ^ 9 := by
    have heq : 44 * M ^ 2 * (22 * M + 400) = 968 * M ^ 3 + 17600 * M ^ 2 := by ring
    have hle : 17600 * M ^ 2 ≤ 1032 * M ^ 3 := by
      have hM23 : M ^ 3 = M ^ 2 * M := by ring
      calc 17600 * M ^ 2 ≤ (1032 * M) * M ^ 2 := Nat.mul_le_mul_right _ (by wr_omega)
        _ = 1032 * M ^ 3 := by rw [hM23]; ring
    calc 44 * M ^ 2 * (22 * M + 400) = 968 * M ^ 3 + 17600 * M ^ 2 := heq
      _ ≤ 968 * M ^ 3 + 1032 * M ^ 3 := Nat.add_le_add_left hle _
      _ = 2000 * M ^ 3 := by ring
      _ ≤ 2000 * M ^ 9 := Nat.mul_le_mul_left 2000 hM3
  have hq5 : 2000 * M ^ 4 * (11 * M + 300) ≤ 25000 * M ^ 9 := by
    have heq : 2000 * M ^ 4 * (11 * M + 300) = 22000 * M ^ 5 + 600000 * M ^ 4 := by ring
    have hle : 600000 * M ^ 4 ≤ 3000 * M ^ 5 := by
      have hM45 : M ^ 5 = M ^ 4 * M := by ring
      calc 600000 * M ^ 4 ≤ (3000 * M) * M ^ 4 := Nat.mul_le_mul_right _ (by wr_omega)
        _ = 3000 * M ^ 5 := by rw [hM45]; ring
    calc 2000 * M ^ 4 * (11 * M + 300) = 22000 * M ^ 5 + 600000 * M ^ 4 := heq
      _ ≤ 22000 * M ^ 5 + 3000 * M ^ 5 := Nat.add_le_add_left hle _
      _ = 25000 * M ^ 5 := by ring
      _ ≤ 25000 * M ^ 9 := Nat.mul_le_mul_left 25000 hM5
  have htot9 : 500000 * M ^ 9 ≤ M ^ 11 := by
    have h500 : 500000 ≤ M ^ 2 := by
      have : 2002 ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hM 2
      wr_omega
    calc 500000 * M ^ 9 ≤ M ^ 2 * M ^ 9 := Nat.mul_le_mul_right _ h500
      _ = M ^ 11 := by ring
  wr_omega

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
  -- Piece 2: clearingSweepSpace + clearingSweepCost ≤ 10000 * M ^ 2 * P0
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
  -- Piece 3: wtB + bqB + bqOut + linWork ≤ 5000 * M ^ 2 * P0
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
    {c_dyn θ_dyn : ℕ × ℕ × List ℕ → ℕ} {C_wt θ_wt : ℕ → ℕ} {C_bq θ_bq : ℕ × List ℕ → ℕ}
    {e_dyn e_wt e_bq : ℕ}
    (hDyn : ∀ k nc code N, θ_dyn (k, nc, code) ≤ N →
      c_dyn (k, nc, code) * (N + 1) ≤ (N + 2) ^ e_dyn ∧
      dynAmortizedCost (c_dyn (k, nc, code)) N ≤ (N + 2) ^ e_dyn)
    (hWt : ∀ k N, θ_wt k ≤ N → C_wt k * (N + 1) ≤ (N + 2) ^ e_wt)
    (hBq : ∀ k code N, θ_bq (k, code) ≤ N → C_bq (k, code) * (N + 1) ≤ (N + 2) ^ e_bq)
    (d b N : ℕ) (hN : rimThreshold θ_dyn θ_wt θ_bq (d, b) ≤ N) :
    rimBudget c_dyn C_wt C_bq (d, b) N ≤ (N + 2) ^ rimBudgetExp e_dyn e_wt e_bq := by
  -- Extract all 11 threshold inequalities
  unfold rimThreshold at hN
  have hBase : rimMinBase ≤ N := le_trans (le_max_left _ _) hN
  have h1 := le_trans (le_max_right _ _) hN
  have hd : d ≤ N := le_trans (le_max_left _ _) h1
  have h2 := le_trans (le_max_right _ _) h1
  have hb : b ≤ N := le_trans (le_max_left _ _) h2
  have h3 := le_trans (le_max_right _ _) h2
  have hp : rimParam d b ≤ N := le_trans (le_max_left _ _) h3
  have h4 := le_trans (le_max_right _ _) h3
  have h15ng : 15 * rimGridN d b ≤ N := le_trans (le_max_left _ _) h4
  have h5 := le_trans (le_max_right _ _) h4
  have hsqL : squareEmitLenBound (rimParam d b) ≤ N := le_trans (le_max_left _ _) h5
  have h6 := le_trans (le_max_right _ _) h5
  have hpermL : rimPermLen d ≤ N := le_trans (le_max_left _ _) h6
  have h7 := le_trans (le_max_right _ _) h6
  have hkbq : rimKBq d b ≤ N := le_trans (le_max_left _ _) h7
  have h8 := le_trans (le_max_right _ _) h7
  have htdyn : θ_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode) ≤ N + 2 := by
    have hsub : θ_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode) - 2 ≤ N :=
      le_trans (le_max_left _ _) h8
    wr_omega
  have h9 := le_trans (le_max_right _ _) h8
  have htwt : θ_wt (rimKDyn d b) ≤ N := le_trans (le_max_left _ _) h9
  have htbq : θ_bq (rimKBq d b, (permittedPairFormula d).encode) ≤ N := le_trans (le_max_right _ _) h9
  -- Extract base constants
  have h2000 : 2000 ≤ N := le_trans (le_max_left _ _) hBase
  have hsqSt : sqStaticLen ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hBase
  have hpermSt : permStaticLen ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hBase
  have hsqTm : sqTplMax ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hBase
  wr_set M := N + 2
  have hM_def : M = N + 2 := rfl
  have hM2000 : 2002 ≤ M := by wr_omega
  -- Contract polynomial bounds
  obtain ⟨hc0_b, hdac_b⟩ := hDyn (rimKDyn d b) 1 (squareGridDynFormula (rimParam d b)).encode (N + 2) htdyn
  have hN4_le : N + 2 + 2 ≤ M ^ 2 := by wr_nlinarith only [hM_def, hM2000]
  have hpow2 : (N + 2 + 2) ^ e_dyn ≤ M ^ (2 * e_dyn) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hN4_le e_dyn
  wr_set c0 := c_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode)
  wr_set dac := dynAmortizedCost c0 (N + 2)
  have hc0_le : c0 ≤ M ^ (2 * e_dyn) := by
    have h1 : c0 ≤ c0 * (N + 2 + 1) := Nat.le_mul_of_pos_right c0 (by wr_omega)
    exact le_trans (le_trans h1 hc0_b) hpow2
  have hdac_le : dac ≤ M ^ (2 * e_dyn) := le_trans hdac_b hpow2
  wr_set cwt := C_wt (rimKDyn d b)
  have hcwt_le : cwt * (N + 1) ≤ M ^ e_wt := hWt (rimKDyn d b) N htwt
  have hcwt1 : cwt ≤ M ^ e_wt := le_trans (Nat.le_mul_of_pos_right cwt (by wr_omega)) hcwt_le
  wr_set cbq := C_bq (rimKBq d b, (permittedPairFormula d).encode)
  have hcbq_le : cbq * (N + 1) ≤ M ^ e_bq := hBq (rimKBq d b) (permittedPairFormula d).encode N htbq
  have hcbq1 : cbq ≤ M ^ e_bq := le_trans (Nat.le_mul_of_pos_right cbq (by wr_omega)) hcbq_le
  -- Bound `squareEmitCost (rimParam d b) ≤ M ^ 11`
  have hsqCost_le : squareEmitCost (rimParam d b) ≤ M ^ 11 := by
    have hT1 : tplVConnC.length ≤ M := le_trans (show tplVConnC.length ≤ sqTplMax from le_max_left _ _) (by wr_omega)
    have hT2 : tplVDisjC.length ≤ M :=
      le_trans (show tplVDisjC.length ≤ sqTplMax from le_trans (le_max_left _ _) (le_max_right _ _)) (by wr_omega)
    have hT3 : tplEdgeBetwC.length ≤ M :=
      le_trans (show tplEdgeBetwC.length ≤ sqTplMax from
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (by wr_omega)
    have hT4 : tplSegConnC.length ≤ M :=
      le_trans (show tplSegConnC.length ≤ sqTplMax from
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (by wr_omega)
    have hT5 : tplUniqEdgeC.length ≤ M :=
      le_trans (show tplUniqEdgeC.length ≤ sqTplMax from
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))) (by wr_omega)
    have hT6 : tplNoEdgeC.length ≤ M :=
      le_trans (show tplNoEdgeC.length ≤ sqTplMax from
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))) (by wr_omega)
    have hC4 : tplC4Hdr.length ≤ M :=
      le_trans (show tplC4Hdr.length ≤ sqStaticLen from by
        unfold sqStaticLen
        exact Nat.le_trans (Nat.le_add_left _ _)
          (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) (by wr_omega)
    have hC56 : tplC56.length ≤ M :=
      le_trans (show tplC56.length ≤ sqStaticLen from by
        unfold sqStaticLen
        exact Nat.le_trans (Nat.le_add_left _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (by wr_omega)
    have hC9 : tplC9to11.length ≤ M :=
      le_trans (show tplC9to11.length ≤ sqStaticLen from by
        unfold sqStaticLen
        exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (by wr_omega)
    exact squareEmitCost_le_pow_aux hM2000 (by wr_omega) hT1 hT2 hT3 hT4 hT5 hT6 hC4 hC56 hC9
  -- Piece 1: `rimParamOverhead d b ≤ 2 * M ^ 11`
  have hPiece1 : rimParamOverhead d b ≤ 2 * M ^ 11 := by
    have hpermC : emitPermittedPairCost d ≤ 10 * M + 250 * M + 300 := by
      unfold emitPermittedPairCost
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 (by wr_omega)) (Nat.mul_le_mul_left 250 (by wr_omega))) le_rfl
    have hng_M : rimGridN d b ≤ M := by wr_omega
    have hkbq_M : rimKBq d b ≤ M := by wr_omega
    have hsqL_M : squareEmitLenBound (rimParam d b) ≤ M := by wr_omega
    have h1' : 2000 * M ≤ M ^ 11 := by
      have h2000' : 2000 ≤ M := by wr_omega
      have hM2 : M * M ≤ M ^ 11 := by rw [← sq]; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
      exact le_trans (Nat.mul_le_mul_right M h2000') hM2
    have h5000 : 5000 ≤ 3 * M := by wr_omega
    clear hN hBase h1 h2 h3 h4 h5 h6 h7 h8 h9 hsqSt hpermSt hsqTm hsqL hpermL hd hb hp h15ng hkbq
      htdyn htwt htbq hc0_b hdac_b hc0_le hdac_le hcwt_le hcwt1 hcbq_le hcbq1 hDyn hWt hBq
    unfold rimParamOverhead
    wr_omega
  have hdone := rimBudget_le_pow_arith hM_def hM2000 rfl rfl hc0_le hdac_le hcwt_le hcbq_le hcbq1 hPiece1
  unfold rimBudget rimBudgetExp clearingSweepSpace clearingSweepCost sweepMaxOps dynTotalSpace witnessBound
  dsimp only
  exact hdone

end

/-! ## Part 3: Verified Word-RAM threshold tester `findRimFits` -/

@[expose] public section

/-- Compute `rimParam d b = 1 + max (3 * (2 * d + 1)) b` in `O(1)` steps. -/
wram_def rimParamProc (d, b) {
  t := 3 * (2 * d + 1)
  if t < b {
    return 1 + b
  } else {
    return 1 + t
  }
}

def rimParamProcSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (d, b) args =>
    ⌜args = [d, b] ∧ 3 * (2 * d + 1) + 1 < 2 ^ w ∧ b + 1 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    $ (40 : ℤ)
  post := fun (d, b) args v =>
    ⌜args = [d, b] ∧ v = rimParam d b⌝

/-- Uncapped repeated multiplication `a * base ^ exp` for `findRimEntry` (when the full product
fits in a machine word). -/
wram_def uncappedMulPow (a, base, exp) {
  i := 0
  while i < exp {
    a := a * base
    i := i + 1
  }
  return a
}

def uncappedMulPowSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, base, exp) args =>
    ⌜args = [a, base, exp] ∧ 0 < base ∧ a * base ^ exp < 2 ^ w ∧
      base < 2 ^ w ∧ exp < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    $ ((40 * exp + 25 : ℕ) : ℤ)
  post := fun (a, base, exp) args v =>
    ⌜args = [a, base, exp] ∧ v = a * base ^ exp⌝

/-- Uncapped evaluator for `planarForcingBound n = 2^(15*n) * n^(8*n)` when it fits below `2^w`. -/
wram_def uncappedForcingBound (powP : ℕ) (n) {
  p2 := powP(1, 2, 15 * n)
  res := powP(p2, n, 8 * n)
  return res
}

def uncappedForcingBoundSpec (w : ℕ) : Spec ℕ where
  pre := fun n args =>
    ⌜args = [n] ∧ 0 < n ∧ 15 * n < 2 ^ w ∧ planarForcingBound n < 2 ^ w⌝ *
    $ ((1150 * n + 100 : ℕ) : ℤ)
  post := fun n args v =>
    ⌜args = [n] ∧ v = planarForcingBound n⌝

/-- Capped-evaluation threshold tester for `FindRim`, testing `rimThreshold θ_dyn θ_wt θ_bq (d, b) ≤ N`
in polynomial space `fitsSpace2 (rimFitsDegree d_dyn d_wt d_bq) d b N` and `AlmostLinear` time
`rimFitsCost T_dyn T_wt T_bq (d, b) N`. -/
wram_def findRimFits
    (paramP capForcP sqEmitP permEmitP dynFitsP wtFitsP bqFitsP minBase sqSt sqTm permSt : ℕ)
    (d, b, N, h) {
  if N < minBase {
    mem[h] := 0
    return h + 1
  }
  if N < d {
    mem[h] := 0
    return h + 1
  }
  if N < b {
    mem[h] := 0
    return h + 1
  }
  p := paramP(d, b)
  if N < p {
    mem[h] := 0
    return h + 1
  }
  hg := 8 * p * p + 2 * p + 5
  tg := 2 * p * (hg + 2)
  ng := tg * tg
  if N < 15 * ng {
    mem[h] := 0
    return h + 1
  }
  Ng := hg * hg
  Lg := 4 * (hg - 1)
  sqBound := sqSt + 2 * (Ng + 3) + 7 * Lg +
    (Ng + Ng * Ng + 2 * Ng + Lg + Lg + Lg * Lg) * sqTm
  if N < sqBound {
    mem[h] := 0
    return h + 1
  }
  pLen := permSt + 16 * d + 6
  if N < pLen {
    mem[h] := 0
    return h + 1
  }
  kMiss := capForcP(ng, N)
  if kMiss == 0 {
    mem[h] := 0
    return h + 1
  }
  kDyn := kMiss + 1
  kBq := 3 * (kDyn + 1)
  if N < kBq {
    mem[h] := 0
    return h + 1
  }
  phi1Addr := h + 1
  phi2Addr := sqEmitP(phi1Addr, p)
  phi1Len := phi2Addr - phi1Addr
  subH0 := permEmitP(phi2Addr, d)
  phi2Len := subH0 - phi2Addr
  subH1 := dynFitsP(kDyn, 1, phi1Addr, phi1Len, N + 2, subH0)
  r1 := mem[subH0]
  subH2 := wtFitsP(kDyn, N, subH1)
  r2 := mem[subH1]
  subH3 := bqFitsP(kBq, phi2Addr, phi2Len, N, subH2)
  r3 := mem[subH2]
  mem[h] := r1 * r2 * r3
  return subH3
}

end

private lemma fitsSpace_le_rimFitsSpace {d_dyn d_wt d_bq d b N : ℕ}
    {kDyn kBq phi1Len phi2Len : ℕ}
    (h2000 : 2000 ≤ N) (hkD : kDyn ≤ N) (hkB : kBq ≤ N)
    (hp1 : phi1Len ≤ N) (hp2 : phi2Len ≤ N) :
    1 + phi1Len + phi2Len +
      dynFitsSpace d_dyn kDyn 1 phi1Len (N + 2) +
      fitsSpace d_wt kDyn N +
      fitsSpace2 d_bq kBq phi2Len N ≤
    fitsSpace2 (rimFitsDegree d_dyn d_wt d_bq) d b N := by
  wr_set D := max d_dyn (max d_wt d_bq)
  wr_set M := d + b + N + 2
  have hM_def : M = d + b + N + 2 := rfl
  have hM2000 : 2002 ≤ M := by wr_omega
  have h3N5 : 3 * N + 5 ≤ M ^ 2 := by wr_nlinarith
  have hdyn_le : dynFitsSpace d_dyn kDyn 1 phi1Len (N + 2) ≤ M ^ (2 * D + 2) := by
    unfold dynFitsSpace
    calc (kDyn + 1 + phi1Len + (N + 2) + 2) ^ (d_dyn + 1)
        ≤ (3 * N + 5) ^ (D + 1) := by
          have h1 := Nat.pow_le_pow_left (show kDyn + 1 + phi1Len + (N + 2) + 2 ≤ 3 * N + 5 by wr_omega) (d_dyn + 1)
          exact le_trans h1 (Nat.pow_le_pow_right (by wr_omega) (by dsimp only [D]; wr_omega))
      _ ≤ (M ^ 2) ^ (D + 1) := Nat.pow_le_pow_left h3N5 (D + 1)
      _ = M ^ (2 * D + 2) := by rw [← Nat.pow_mul, Nat.mul_add, Nat.mul_one]
  have hwt_le : fitsSpace d_wt kDyn N ≤ M ^ (2 * D + 2) := by
    unfold fitsSpace
    calc (kDyn + N + 2) ^ (d_wt + 1)
        ≤ (3 * N + 5) ^ (D + 1) := by
          have h1 := Nat.pow_le_pow_left (show kDyn + N + 2 ≤ 3 * N + 5 by wr_omega) (d_wt + 1)
          exact le_trans h1 (Nat.pow_le_pow_right (by wr_omega) (by dsimp only [D]; wr_omega))
      _ ≤ (M ^ 2) ^ (D + 1) := Nat.pow_le_pow_left h3N5 (D + 1)
      _ = M ^ (2 * D + 2) := by rw [← Nat.pow_mul, Nat.mul_add, Nat.mul_one]
  have hbq_le : fitsSpace2 d_bq kBq phi2Len N ≤ M ^ (2 * D + 2) := by
    unfold fitsSpace2
    calc (kBq + phi2Len + N + 2) ^ (d_bq + 1)
        ≤ (3 * N + 5) ^ (D + 1) := by
          have h1 := Nat.pow_le_pow_left (show kBq + phi2Len + N + 2 ≤ 3 * N + 5 by wr_omega) (d_bq + 1)
          exact le_trans h1 (Nat.pow_le_pow_right (by wr_omega) (by dsimp only [D]; wr_omega))
      _ ≤ (M ^ 2) ^ (D + 1) := Nat.pow_le_pow_left h3N5 (D + 1)
      _ = M ^ (2 * D + 2) := by rw [← Nat.pow_mul, Nat.mul_add, Nat.mul_one]
  have hlin_le : 1 + phi1Len + phi2Len ≤ M ^ (2 * D + 2) := by
    have : 1 + phi1Len + phi2Len ≤ M ^ 2 := by wr_nlinarith
    exact le_trans this (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
  have h4M : 4 * M ^ (2 * D + 2) ≤ M ^ (2 * D + max 12 (Nat.log2 rimMinBase + 2) + 1) := by
    calc 4 * M ^ (2 * D + 2) ≤ M * M ^ (2 * D + 2) := Nat.mul_le_mul_right _ (by wr_omega)
      _ = M ^ (2 * D + 3) := by rw [← Nat.pow_succ']
      _ ≤ M ^ (2 * D + max 12 (Nat.log2 rimMinBase + 2) + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  change _ ≤ M ^ (2 * D + max 12 (Nat.log2 rimMinBase + 2) + 1)
  wr_omega

private lemma lt_two_pow_log2_succ (m : ℕ) : m < 2 ^ (Nat.log2 m + 1) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) m

private lemma rimMinBase_lt_rimFitsSpace (d_dyn d_wt d_bq d b N : ℕ) :
    rimMinBase < fitsSpace2 (rimFitsDegree d_dyn d_wt d_bq) d b N := by
  unfold fitsSpace2 rimFitsDegree
  have h1 : rimMinBase < 2 ^ (Nat.log2 rimMinBase + 1) := lt_two_pow_log2_succ rimMinBase
  have h2 : 2 ^ (Nat.log2 rimMinBase + 1) ≤ (d + b + N + 2) ^ (2 * max d_dyn (max d_wt d_bq) + max 12 (Nat.log2 rimMinBase + 2) + 1) := by
    calc 2 ^ (Nat.log2 rimMinBase + 1)
        ≤ 2 ^ (2 * max d_dyn (max d_wt d_bq) + max 12 (Nat.log2 rimMinBase + 2) + 1) :=
          Nat.pow_le_pow_right (by decide) (by wr_omega)
      _ ≤ (d + b + N + 2) ^ (2 * max d_dyn (max d_wt d_bq) + max 12 (Nat.log2 rimMinBase + 2) + 1) :=
          Nat.pow_le_pow_left (by wr_omega) _
  wr_omega

public section

theorem rimParamProc_meets {w : ℕ} {P : Program} {f : ℕ}
    (hp : P.procs[f]? = some rimParamProc) :
    Meets w P f (rimParamProcSpec w) := by
  sep_enter ⟨d, b⟩ with h1 h2 h3
  sep_step; sep_step
  · have hEq : 1 + b = rimParam d b := by unfold rimParam; wr_omega
    sep_run
  · have hEq : 1 + 3 * (2 * d + 1) = rimParam d b := by unfold rimParam; wr_omega
    sep_run

theorem uncappedMulPow_meets {w : ℕ} {P : Program} {f : ℕ}
    (hp : P.procs[f]? = some uncappedMulPow) :
    Meets w P f (uncappedMulPowSpec w) := by
  sep_enter ⟨a, base, exp⟩ with hb hprod hbF heF hw1
  have ha_le : a ≤ a * base ^ exp := Nat.le_mul_of_pos_right a (Nat.pow_pos hb)
  sep_step
  sep_while (fun st : ℕ × ℕ =>
      (⟨[st.2, base, exp, st.1],
        st.1 ≤ exp ∧ st.2 = a * base ^ st.1 ∧ st.2 ≤ a * base ^ exp,
        35 * (exp - st.1) + 10, []⟩ : SInv))
      (fun st => exp - st.1) from (0, a) with ⟨i, cur⟩
  · have hnext_le : cur * base ≤ a * base ^ exp := by
      rw [hinv_1, Nat.mul_assoc, ← Nat.pow_succ]
      exact Nat.mul_le_mul_left a (Nat.pow_le_pow_right hb (by wr_omega))
    have hEq : cur * base = a * base ^ (i + 1) := by rw [hinv_1, Nat.pow_succ, Nat.mul_assoc]
    sep_run
  · have hi : i = exp := by wr_omega
    have hcur : cur = a * base ^ exp := hi ▸ hinv_1
    sep_run

theorem uncappedForcingBound_meets {w : ℕ} {P : Program} {f powP : ℕ}
    (hp : P.procs[f]? = some (uncappedForcingBound powP))
    (hpow : Meets w P powP (uncappedMulPowSpec w)) :
    Meets w P f (uncappedForcingBoundSpec w) := by
  sep_enter n with hn hnF hpbF
  have h1 : 1 * 2 ^ (15 * n) ≤ planarForcingBound n := by
    rw [Nat.one_mul]; unfold planarForcingBound
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)
  have hw2 : 2 < 2 ^ w := by wr_omega
  sep_step from (1, 2, 15 * n)
  rw [Nat.one_mul] at hp2
  have hprod : p2 * n ^ (8 * n) = planarForcingBound n := by
    rw [hp2]; rfl
  sep_step from (p2, n, 8 * n)
  rw [hprod] at hres
  sep_run

set_option maxHeartbeats 3200000 in
private lemma one_add_sub_succ {a b : ℕ} (h : a + 1 ≤ b) : 1 + (b - (a + 1)) = b - a := by wr_omega

private lemma block_merge_five {a l1 l2 s1 s2 s3 : ℕ}
    (h1 : a + l1 + l2 ≤ s1) (h2 : s1 ≤ s2) (h3 : s2 ≤ s3) :
    Assn.block a l1 * Assn.block (a + l1) l2 *
      Assn.block (a + l1 + l2) (s1 - (a + l1 + l2)) *
      Assn.block s1 (s2 - s1) * Assn.block s2 (s3 - s2) =
    Assn.block a (s3 - a) := by
  have b1 := Assn.block_add a l1 l2
  have b2 := Assn.block_add a (l1 + l2) (s1 - (a + l1 + l2))
  have b3 := Assn.block_add a (l1 + l2 + (s1 - (a + l1 + l2))) (s2 - s1)
  have b4 := Assn.block_add a (l1 + l2 + (s1 - (a + l1 + l2)) + (s2 - s1)) (s3 - s2)
  rw [show s3 - a = l1 + l2 + (s1 - (a + l1 + l2)) + (s2 - s1) + (s3 - s2) by wr_omega,
    b4, b3, b2, b1,
    show a + (l1 + l2) = a + l1 + l2 by wr_omega,
    show a + (l1 + l2 + (s1 - (a + l1 + l2))) = s1 by wr_omega,
    show a + (l1 + l2 + (s1 - (a + l1 + l2)) + (s2 - s1)) = s2 by wr_omega]

set_option maxHeartbeats 8000000 in
private theorem findRimFits_meets_aux {w d_dyn d_wt d_bq : ℕ}
    {θ_dyn : ℕ × ℕ × List ℕ → ℕ} {θ_wt : ℕ → ℕ} {θ_bq : ℕ × List ℕ → ℕ}
    {T_dyn : ℕ × ℕ × List ℕ → ℕ → ℕ} {T_wt : ℕ → ℕ → ℕ} {T_bq : ℕ × List ℕ → ℕ → ℕ}
    {P : Program} {f paramP capForcP sqEmitP permEmitP dynFitsP wtFitsP bqFitsP : ℕ}
    (dFits minBase sqSt sqTm permSt : ℕ)
    (θ_f : ℕ × ℕ → ℕ) (T_f : ℕ × ℕ → ℕ → ℕ)
    (hdFits : dFits = rimFitsDegree d_dyn d_wt d_bq)
    (hminB : minBase = rimMinBase) (hsqSt_eq : sqSt = sqStaticLen)
    (hsqTm_eq : sqTm = sqTplMax) (hpermSt_eq : permSt = permStaticLen)
    (hθ_eq : θ_f = rimThreshold θ_dyn θ_wt θ_bq)
    (hTf_eq : T_f = rimFitsCost T_dyn T_wt T_bq)
    (hp : P.procs[f]? = some (findRimFits paramP capForcP sqEmitP permEmitP dynFitsP wtFitsP bqFitsP
      minBase sqSt sqTm permSt))
    (hPar : Meets w P paramP (rimParamProcSpec w))
    (hForc : Meets w P capForcP ((cappedForcingBoundSpec w).withCost fun x _ => 1150 * x.1 + 110))
    (hSq : Meets w P sqEmitP (emitSquareGridDynSpec w))
    (hPerm : Meets w P permEmitP (emitPermittedPairSpec w))
    (hDyn : Meets w P dynFitsP (dynFitsSpec w θ_dyn d_dyn T_dyn))
    (hWt : Meets w P wtFitsP (thresholdFitsSpec w θ_wt d_wt T_wt))
    (hBq : Meets w P bqFitsP (bagQueryFitsSpec w θ_bq d_bq T_bq)) :
    Meets w P f (thresholdFitsSpec2 w θ_f dFits T_f) := by
  sep_enter ⟨d, b, N, r⟩ with hFit
  wr_set big := fitsSpace2 dFits d b N
  wr_set M := d + b + N + 2
  have hM_def : M = d + b + N + 2 := rfl
  have hM_le_big : M ^ 13 ≤ big := by
    have : big = fitsSpace2 (rimFitsDegree d_dyn d_wt d_bq) d b N := by rw [← hdFits]
    rw [this]; unfold fitsSpace2 rimFitsDegree
    exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hM_le : M ≤ big := le_trans (Nat.le_self_pow (by wr_omega) M) hM_le_big
  have h1_le : 1 ≤ big := by wr_omega
  have hfree0 : big + r = 1 + (r + (big - 1)) := by wr_omega
  have hminBase_lt : minBase < 2 ^ w := by
    have : big = fitsSpace2 (rimFitsDegree d_dyn d_wt d_bq) d b N := by rw [← hdFits]
    rw [hminB]; exact lt_of_lt_of_le (rimMinBase_lt_rimFitsSpace d_dyn d_wt d_bq d b N) (by wr_omega)
  have h2000_le_mb : 2000 ≤ minBase := by rw [hminB]; unfold rimMinBase; wr_omega
  have hsqSt_le_mb : sqSt ≤ minBase := by rw [hminB, hsqSt_eq]; unfold rimMinBase; wr_omega
  have hpermSt_le_mb : permSt ≤ minBase := by rw [hminB, hpermSt_eq]; unfold rimMinBase; wr_omega
  have hsqTm_le_mb : sqTm ≤ minBase := by rw [hminB, hsqTm_eq]; unfold rimMinBase; wr_omega
  have hsqSt_lt : sqSt < 2 ^ w := by wr_omega
  have hpermSt_lt : permSt < 2 ^ w := by wr_omega
  have hsqTm_lt : sqTm < 2 ^ w := by wr_omega
  have hTf_ge_1000 : 1000 ≤ T_f (d, b) N := by rw [hTf_eq]; unfold rimFitsCost; dsimp only; wr_omega
  have hfail_done : ∀ (hnot : ¬ θ_f (d, b) ≤ N), (if θ_f (d, b) ≤ N then (1 : ℕ) else 0) = 0 :=
    fun hnot => ite_eq_right hnot
  -- Check 1: `if N < minBase`
  sep_step
  · have hnot : ¬ θ_f (d, b) ≤ N := by rw [hθ_eq]; simp only [rimThreshold, max_le_iff]; wr_omega
    rw [hfree0]
    sep_apply Assn.free_add' hp_1 1 (r + (big - 1))
    sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
    sep_step; sep_step; sep_run
    rw [hfail_done hnot]
    simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
      Nat.sub_self, Assn.block_zero, mul_one]
    sep_entail
  · sep_step
    have h2000 : 2000 ≤ N := by wr_omega
    have hsqSt_N : sqSt ≤ N := by wr_omega
    have hpermSt_N : permSt ≤ N := by wr_omega
    have hsqTm_N : sqTm ≤ N := by wr_omega
    -- Check 2: `if N < d`
    sep_step
    · have hnot : ¬ θ_f (d, b) ≤ N := by rw [hθ_eq]; simp only [rimThreshold, max_le_iff]; wr_omega
      rw [hfree0]
      sep_apply Assn.free_add' hp_1 1 (r + (big - 1))
      sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
      sep_step; sep_step; sep_run
      rw [hfail_done hnot]
      simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
        Nat.sub_self, Assn.block_zero, mul_one]
      sep_entail
    · sep_step
      -- Check 3: `if N < b`
      sep_step
      · have hnot : ¬ θ_f (d, b) ≤ N := by rw [hθ_eq]; simp only [rimThreshold, max_le_iff]; wr_omega
        rw [hfree0]
        sep_apply Assn.free_add' hp_1 1 (r + (big - 1))
        sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
        sep_step; sep_step; sep_run
        rw [hfail_done hnot]
        simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
          Nat.sub_self, Assn.block_zero, mul_one]
        sep_entail
      · sep_step
        -- Call `p := paramP(d, b)`
        have hM2_le : M ^ 2 ≤ big := le_trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)) hM_le_big
        have ht1_lt : 3 * (2 * d + 1) + 1 < 2 ^ w := by wr_nlinarith
        sep_step from (d, b)
        wr_set p0 := rimParam d b
        -- Check 4: `if N < p0`
        sep_step
        · have hnot : ¬ θ_f (d, b) ≤ N := by rw [hθ_eq]; simp only [rimThreshold, max_le_iff]; wr_omega
          rw [hfree0]
          sep_apply Assn.free_add' hp_1 1 (r + (big - 1))
          sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
          sep_step; sep_step; sep_run
          rw [hfail_done hnot]
          simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
            Nat.sub_self, Assn.block_zero, mul_one]
          sep_entail
        · sep_step
          -- Compute `hg, tg, ng` and check `if N < 15 * ng`
          have hp0_pos : 1 ≤ p0 := by unfold p0 rimParam; wr_omega
          have hp0_M : p0 ≤ M := by wr_omega
          have hM2000 : 2002 ≤ M := by wr_omega
          have hhg_le : hParam p0 ≤ 11 * M ^ 2 := by
            have hh_eq : hParam p0 = 8 * p0 * p0 + 2 * p0 + 5 := rfl
            have hpp : p0 * p0 ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul hp0_M hp0_M
            have h8pp : 8 * p0 * p0 = 8 * (p0 * p0) := Nat.mul_assoc ..
            have hM12 : M ≤ M ^ 2 := Nat.le_self_pow (by wr_omega) M
            wr_omega
          have htg_le : 2 * p0 * (hParam p0 + 2) ≤ 26 * M ^ 3 := by
            have h1 : hParam p0 + 2 ≤ 13 * M ^ 2 := by
              have : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by wr_omega); wr_omega
            calc 2 * p0 * (hParam p0 + 2) ≤ (2 * M) * (13 * M ^ 2) := Nat.mul_le_mul (by wr_omega) h1
              _ = 26 * M ^ 3 := by ring
          have hng_le : rimGridN d b ≤ 700 * M ^ 6 := by
            unfold rimGridN
            rw [sq]
            calc (2 * p0 * (hParam p0 + 2)) * (2 * p0 * (hParam p0 + 2))
                ≤ (26 * M ^ 3) * (26 * M ^ 3) := Nat.mul_le_mul htg_le htg_le
              _ = 676 * M ^ 6 := by ring
              _ ≤ 700 * M ^ 6 := Nat.mul_le_mul_right _ (by wr_omega)
          have h15ng_lt : 15 * rimGridN d b < 2 ^ w := by
            have hM7 : 15 * (700 * M ^ 6) ≤ M ^ 8 := by
              have h1 : 10500 ≤ M ^ 2 := le_trans (show 10500 ≤ 2002 ^ 2 by wr_omega) (Nat.pow_le_pow_left hM2000 2)
              calc 15 * (700 * M ^ 6) = 10500 * M ^ 6 := by ring
                _ ≤ M ^ 2 * M ^ 6 := Nat.mul_le_mul_right _ h1
                _ = M ^ 8 := by ring
            have hM8 : M ^ 8 ≤ M ^ 13 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
            have hmul : 15 * rimGridN d b ≤ 15 * (700 * M ^ 6) := Nat.mul_le_mul_left 15 hng_le
            wr_omega
          have hhg_lt : hParam p0 < 2 ^ w := by
            have h1 : 11 * M ^ 2 ≤ M ^ 3 := by
              calc 11 * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ (by wr_omega)
                _ = M ^ 3 := by ring
            have h2 : M ^ 3 ≤ M ^ 13 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
            wr_omega
          have htg_lt : 2 * p0 * (hParam p0 + 2) < 2 ^ w := by
            have h1 : 26 * M ^ 3 ≤ M ^ 4 := by
              calc 26 * M ^ 3 ≤ M * M ^ 3 := Nat.mul_le_mul_right _ (by wr_omega)
                _ = M ^ 4 := by ring
            have h2 : M ^ 4 ≤ M ^ 13 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
            wr_omega
          have h8pp_lt : 8 * p0 * p0 + 2 * p0 + 5 < 2 ^ w := hhg_lt
          have h8p_lt : 8 * p0 < 2 ^ w := by
            have : 8 * p0 ≤ 8 * p0 * p0 := Nat.le_mul_of_pos_right _ hp0_pos
            wr_omega
          have hhg2_lt : hParam p0 + 2 < 2 ^ w := by
            have h1 : hParam p0 + 2 ≤ 2 * p0 * (hParam p0 + 2) :=
              Nat.le_mul_of_pos_left _ (by wr_omega)
            wr_omega
          sep_step
          have hhg_eq : hg = hParam p0 := by unfold hParam; wr_omega
          rw [hhg_eq]
          sep_step
          have htg_eq : tg = 2 * p0 * (hParam p0 + 2) := by rw [htg]
          have hng_eq : tg * tg = rimGridN d b := by
            rw [htg_eq]; unfold rimGridN; ring
          have hng_lt' : tg * tg < 2 ^ w := by wr_omega
          sep_step
          rw [hng_eq]
          -- Check 5: `if N < 15 * ng`
          sep_step
          · have hnot : ¬ θ_f (d, b) ≤ N := by rw [hθ_eq]; simp only [rimThreshold, max_le_iff]; wr_omega
            rw [hfree0]
            sep_apply Assn.free_add' hp_1 1 (r + (big - 1))
            sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
            sep_step; sep_step; sep_run
            rw [hfail_done hnot]
            simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
              Nat.sub_self, Assn.block_zero, mul_one]
            sep_entail
          · sep_step
            -- Compute `Ng, Lg, sqBound` and check `if N < sqBound`
            have hNg_le : hParam p0 * hParam p0 ≤ 121 * M ^ 4 := by
              calc hParam p0 * hParam p0 ≤ (11 * M ^ 2) * (11 * M ^ 2) := Nat.mul_le_mul hhg_le hhg_le
                _ = 121 * M ^ 4 := by ring
            have hLg_le : 4 * (hParam p0 - 1) ≤ 44 * M ^ 2 := by wr_omega
            have hsqB_lt : squareEmitLenBound p0 < 2 ^ w := by
              unfold squareEmitLenBound ringLen
              dsimp only
              rw [← hsqSt_eq, ← hsqTm_eq]
              have hsub_eq : hParam p0 - 2 * 0 - 1 = hParam p0 - 1 := by wr_omega
              rw [hsub_eq]
              have hNN : (hParam p0 * hParam p0) * (hParam p0 * hParam p0) ≤ 15000 * M ^ 8 := by
                calc (hParam p0 * hParam p0) * (hParam p0 * hParam p0)
                    ≤ (121 * M ^ 4) * (121 * M ^ 4) := Nat.mul_le_mul hNg_le hNg_le
                  _ = 14641 * M ^ 8 := by ring
                  _ ≤ 15000 * M ^ 8 := Nat.mul_le_mul_right _ (by wr_omega)
              have hLL : 4 * (hParam p0 - 1) * (4 * (hParam p0 - 1)) ≤ 2000 * M ^ 4 := by
                calc 4 * (hParam p0 - 1) * (4 * (hParam p0 - 1))
                    ≤ (44 * M ^ 2) * (44 * M ^ 2) := Nat.mul_le_mul hLg_le hLg_le
                  _ = 1936 * M ^ 4 := by ring
                  _ ≤ 2000 * M ^ 4 := Nat.mul_le_mul_right _ (by wr_omega)
              have hM4 : M ^ 4 ≤ M ^ 8 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
              have hM2 : M ^ 2 ≤ M ^ 8 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
              have hsum_le : (hParam p0 * hParam p0 + (hParam p0 * hParam p0) * (hParam p0 * hParam p0) +
                  2 * (hParam p0 * hParam p0) + 4 * (hParam p0 - 1) + 4 * (hParam p0 - 1) +
                  4 * (hParam p0 - 1) * (4 * (hParam p0 - 1))) ≤ 20000 * M ^ 8 := by
                wr_linarith only [hNg_le, hLg_le, hNN, hLL, hM4, hM2]
              have hmul_le : (hParam p0 * hParam p0 + (hParam p0 * hParam p0) * (hParam p0 * hParam p0) +
                  2 * (hParam p0 * hParam p0) + 4 * (hParam p0 - 1) + 4 * (hParam p0 - 1) +
                  4 * (hParam p0 - 1) * (4 * (hParam p0 - 1))) * sqTm ≤ 20000 * M ^ 9 := by
                calc _ ≤ (20000 * M ^ 8) * M := Nat.mul_le_mul hsum_le (by wr_omega)
                  _ = 20000 * M ^ 9 := by ring
              have hM9 : 20000 * M ^ 9 + 1000 * M ^ 4 ≤ M ^ 11 := by
                have h21 : 21000 ≤ M ^ 2 := le_trans (by norm_num : 21000 ≤ 2002 ^ 2) (Nat.pow_le_pow_left hM2000 2)
                have h21m : 20000 * M ^ 9 + 1000 * M ^ 4 ≤ 21000 * M ^ 9 := by
                  have h49 : M ^ 4 ≤ M ^ 9 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
                  wr_linarith only [h49]
                calc _ ≤ 21000 * M ^ 9 := h21m
                  _ ≤ M ^ 2 * M ^ 9 := Nat.mul_le_mul_right _ h21
                  _ = M ^ 11 := by ring
              have hM11 : M ^ 11 ≤ M ^ 13 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
              have h1M4 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ (by wr_omega)
              have hM_M4 : M ≤ M ^ 4 := Nat.le_self_pow (by wr_omega) M
              have hM2_M4 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
              have hsqSt_M : sqSt ≤ M := by wr_omega
              wr_linarith only [hsqSt_M, hNg_le, hLg_le, hmul_le, hM9, hM11, h1M4, hM_M4, hM2_M4, hM_le_big, hFit]
            have hNg_lt : hParam p0 * hParam p0 < 2 ^ w := by
              have h1 : 121 * M ^ 4 ≤ M ^ 6 := by
                have h121 : 121 ≤ M ^ 2 := le_trans (by norm_num : 121 ≤ 2002 ^ 2) (Nat.pow_le_pow_left hM2000 2)
                calc 121 * M ^ 4 ≤ M ^ 2 * M ^ 4 := Nat.mul_le_mul_right _ h121
                  _ = M ^ 6 := by ring
              have h2 : M ^ 6 ≤ M ^ 13 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
              wr_omega
            have hLg_lt : 4 * (hParam p0 - 1) < 2 ^ w := by
              have h1 : 44 * M ^ 2 ≤ M ^ 3 := by
                calc 44 * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ (by wr_omega)
                  _ = M ^ 3 := by ring
              have h2 : M ^ 3 ≤ M ^ 13 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
              wr_omega
            sep_step; sep_step
            have hsqExpr_eq : sqSt + 2 * (Ng + 3) + 7 * Lg +
                (Ng + Ng * Ng + 2 * Ng + Lg + Lg + Lg * Lg) * sqTm = squareEmitLenBound p0 := by
              rw [hNg, hLg, hsqSt_eq, hsqTm_eq]; unfold squareEmitLenBound ringLen; simp
            have hsqExpr_lt : sqSt + 2 * (Ng + 3) + 7 * Lg +
                (Ng + Ng * Ng + 2 * Ng + Lg + Lg + Lg * Lg) * sqTm < 2 ^ w := by
              rw [hsqExpr_eq]; exact hsqB_lt
            have hsqTm_pos : 1 ≤ sqTm := by
              rw [hsqTm_eq]; unfold sqTplMax
              exact le_trans (by decide : 1 ≤ tplVConnC.length) (le_max_left _ _)
            have hsum_lt_w : Ng + Ng * Ng + 2 * Ng + Lg + Lg + Lg * Lg < 2 ^ w := by
              have := Nat.le_mul_of_pos_right (Ng + Ng * Ng + 2 * Ng + Lg + Lg + Lg * Lg) hsqTm_pos
              wr_omega
            sep_step
            have hsqB_eq : sqBound = squareEmitLenBound p0 := by
              rw [hsqBound, hsqExpr_eq]
            rw [hsqB_eq]
            -- Check 6: `if N < squareEmitLenBound p0`
            sep_step
            · have hnot : ¬ θ_f (d, b) ≤ N := by
                intro hle; rw [hθ_eq] at hle; unfold rimThreshold at hle; dsimp only at hle
                simp only [max_le_iff] at hle; dsimp only [p0] at hcond_5; wr_omega
              rw [hfree0]
              sep_apply Assn.free_add' hp_1 1 (r + (big - 1))
              sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
              sep_step; sep_step; sep_run
              rw [hfail_done hnot]
              simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
                Nat.sub_self, Assn.block_zero, mul_one]
              sep_entail
            · sep_step
              -- Check 7: `pLen := rimPermLen d; if N < pLen`
              have hpLen_expr_lt : permSt + 16 * d + 6 < 2 ^ w := by
                have h1 : 17 * M + 6 ≤ M ^ 2 := by
                  have h18 : 18 * M ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right M (by wr_omega)
                  wr_omega
                wr_omega
              sep_step
              have hpLen_eq : pLen = rimPermLen d := by rw [hpLen, hpermSt_eq]; rfl
              rw [hpLen_eq]
              sep_step
              · have hnot : ¬ θ_f (d, b) ≤ N := by rw [hθ_eq]; simp only [rimThreshold, max_le_iff]; wr_omega
                rw [hfree0]
                sep_apply Assn.free_add' hp_1 1 (r + (big - 1))
                sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
                sep_step; sep_step; sep_run
                rw [hfail_done hnot]
                simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
                  Nat.sub_self, Assn.block_zero, mul_one]
                sep_entail
              · sep_step
                -- Call `kMiss := capForcP(ng, N)`
                have hTf_ge_forc : 1150 * rimGridN d b + 1000 ≤ T_f (d, b) N := by
                  rw [hTf_eq]; unfold rimFitsCost; dsimp only
                  have h15 : 15 * rimGridN d b ≤ N := by wr_omega
                  rw [ite_eq_left h15]; wr_omega
                have hng_pos : 0 < rimGridN d b := by
                  unfold rimGridN; positivity
                sep_step from (rimGridN d b, N)
                have hkm_pos : 0 < rimKMiss d b := planarForcingBound_pos (rimGridN d b)
                -- Check 8: `if kMiss == 0`
                sep_step
                · have hkm_gt : ¬ rimKMiss d b ≤ N := by
                    intro hle
                    have hkm_eq0 : kMiss = planarForcingBound (rimGridN d b) := hkMiss.trans (ite_eq_left hle)
                    change 0 < planarForcingBound (rimGridN d b) at hkm_pos
                    wr_omega
                  have hnot : ¬ θ_f (d, b) ≤ N := by
                    intro hle; rw [hθ_eq] at hle; unfold rimThreshold at hle; dsimp only at hle
                    simp only [max_le_iff, rimKBq, widthTestBound, rimKDyn] at hle
                    wr_omega
                  rw [hfree0]
                  sep_apply Assn.free_add' hp_1 1 (r + (big - 1))
                  sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
                  sep_step; sep_step; sep_run
                  rw [hfail_done hnot]
                  simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
                    Nat.sub_self, Assn.block_zero, mul_one]
                  sep_entail
                · sep_step
                  have hkm_le : rimKMiss d b ≤ N := by
                    by_contra hgt
                    have := hkMiss.trans (ite_eq_right hgt)
                    wr_omega
                  have hkm_eq : kMiss = rimKMiss d b := hkMiss.trans (ite_eq_left hkm_le)
                  rw [hkm_eq]
                  -- Compute `kDyn := kMiss + 1`, `kBq := 3 * (kDyn + 1)`
                  have hkbq_lt : 3 * (rimKMiss d b + 1 + 1) < 2 ^ w := by
                    have h3M : 3 * M ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right M (by wr_omega)
                    wr_omega
                  sep_step; sep_step
                  have hkd_eq : kDyn = rimKDyn d b := by rw [hkDyn]; rfl
                  have hkb_eq : kBq = rimKBq d b := by rw [hkBq, hkd_eq]; rfl
                  rw [hkd_eq, hkb_eq]
                  -- Check 9: `if N < rimKBq d b`
                  sep_step
                  · have hnot : ¬ θ_f (d, b) ≤ N := by rw [hθ_eq]; simp only [rimThreshold, max_le_iff]; wr_omega
                    rw [hfree0]
                    sep_apply Assn.free_add' hp_1 1 (r + (big - 1))
                    sep_apply Assn.free_add' (hp_1 + 1) r (big - 1)
                    sep_step; sep_step; sep_run
                    rw [hfail_done hnot]
                    simp only [show ((List.replicate 1 0).set 0 0) = [0] by rfl, Assn.list_singleton,
                      Nat.sub_self, Assn.block_zero, mul_one]
                    sep_entail
                  · sep_step
                    -- All numeric preconditions hold! Emit `φ1` & `φ2` and invoke all 3 sub-testers!
                    wr_set φ1 := (squareGridDynFormula p0).encode
                    wr_set φ2 := (permittedPairFormula d).encode
                    have hTf_full : 1150 * rimGridN d b + squareEmitCost p0 + emitPermittedPairCost d +
                        T_dyn (rimKDyn d b, 1, φ1) (N + 2) +
                        T_wt (rimKDyn d b) N +
                        T_bq (rimKBq d b, φ2) N + 1000 = T_f (d, b) N := by
                      rw [hTf_eq]; unfold rimFitsCost; dsimp only [p0, φ1, φ2]
                      have h15 : 15 * rimGridN d b ≤ N := by wr_omega
                      have hguards : rimFitsGuards d b N := by
                        unfold rimFitsGuards
                        exact ⟨by rw [← hminB]; wr_omega, by wr_omega, by wr_omega,
                          by dsimp only [p0] at *; wr_omega, h15,
                          by dsimp only [p0] at *; wr_omega, by wr_omega, by wr_omega⟩
                      rw [ite_eq_left h15, ite_eq_left hguards]; ring
                    have hφ1_le : φ1.length ≤ N := le_trans (squareGridDynFormula_encode_length_le p0) (by wr_omega)
                    have hφ2_le : φ2.length ≤ N := by rw [rimPermLen_eq d]; wr_omega
                    have hkd_le : rimKDyn d b ≤ N := by unfold rimKBq widthTestBound at hcond_8; wr_omega
                    have hkb_le : rimKBq d b ≤ N := by wr_omega
                    wr_set spDyn := dynFitsSpace d_dyn (rimKDyn d b) 1 φ1.length (N + 2)
                    wr_set spWt := fitsSpace d_wt (rimKDyn d b) N
                    wr_set spBq := fitsSpace2 d_bq (rimKBq d b) φ2.length N
                    have hsp_sum : 1 + φ1.length + φ2.length + spDyn + spWt + spBq ≤ big := by
                      have : big = fitsSpace2 (rimFitsDegree d_dyn d_wt d_bq) d b N := by rw [← hdFits]
                      rw [this]; exact fitsSpace_le_rimFitsSpace h2000 hkd_le hkb_le hφ1_le hφ2_le
                    wr_set tailR := big - (1 + φ1.length + φ2.length + spDyn + spWt + spBq)
                    have hfree_split : big + r = 1 + (φ1.length + (φ2.length + (spDyn + (spWt + (spBq + (tailR + r)))))) := by
                      dsimp only [tailR]; wr_omega
                    rw [hfree_split]
                    sep_apply Assn.free_add' hp_1 1 (φ1.length + (φ2.length + (spDyn + (spWt + (spBq + (tailR + r))))))
                    sep_step
                    -- Emit `φ1`
                    sep_step from (hp_1 + 1, p0, φ2.length + (spDyn + (spWt + (spBq + (tailR + r)))))
                    sep_step
                    have hphi2A_eq : phi2Addr = hp_1 + 1 + φ1.length := by wr_omega
                    have hphi1L_eq : phi1Len = φ1.length := by wr_omega
                    rw [hphi2A_eq, hphi1L_eq]
                    -- Emit `φ2`
                    have hphi2_fit : hp_1 + 1 + φ1.length + (permittedPairFormula d).encode.length < 2 ^ w := by
                      change hp_1 + 1 + φ1.length + φ2.length < 2 ^ w; wr_omega
                    sep_step from (hp_1 + 1 + φ1.length, d, spDyn + (spWt + (spBq + (tailR + r))))
                    sep_step
                    have hsubH0_eq : subH0 = hp_1 + 1 + φ1.length + φ2.length := by wr_omega
                    have hphi2L_eq : phi2Len = φ2.length := by wr_omega
                    rw [hsubH0_eq, hphi2L_eq]
                    wr_set s0 := hp_1 + 1 + φ1.length + φ2.length
                    -- Call `dynFitsP`
                    sep_step from (rimKDyn d b, 1, φ1, N + 2, spWt + (spBq + (tailR + r)))
                    sep_step
                    -- Call `wtFitsP`
                    sep_step from (rimKDyn d b, N, spBq + (tailR + r))
                    sep_step
                    -- Call `bqFitsP`
                    sep_step from (rimKBq d b, φ2, N, tailR + r)
                    sep_step
                    -- Combine `r1 * r2 * r3` and write `mem[hp_1]`
                    have hbit_eq : r1 * r2 * r3 = if θ_f (d, b) ≤ N then 1 else 0 := by
                      have hiff : θ_f (d, b) ≤ N ↔
                          θ_dyn (rimKDyn d b, 1, φ1) ≤ N + 2 ∧
                          θ_wt (rimKDyn d b) ≤ N ∧
                          θ_bq (rimKBq d b, φ2) ≤ N := by
                        rw [hθ_eq]; unfold rimThreshold; dsimp only
                        simp only [max_le_iff]
                        constructor
                        · intro h
                          have hd_sub : θ_dyn (rimKDyn d b, 1, φ1) - 2 ≤ N := h.2.2.2.2.2.2.2.2.1
                          exact ⟨by wr_omega, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
                        · rintro ⟨hd1, hw1, hb1⟩
                          exact ⟨by rw [← hminB]; exact hcond, hcond_1, hcond_2, hcond_3, hcond_4,
                            hcond_5, hcond_6, hcond_8, Nat.sub_le_of_le_add hd1, hw1, hb1⟩
                      rw [hr1, hr2, hr3]
                      by_cases h1 : θ_dyn (rimKDyn d b, 1, φ1) ≤ N + 2 <;>
                        by_cases h2 : θ_wt (rimKDyn d b) ≤ N <;>
                        by_cases h3 : θ_bq (rimKBq d b, φ2) ≤ N
                      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left (hiff.mpr ⟨h1, h2, h3⟩)]
                      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_right (fun h => h3 (hiff.mp h).2.2)]
                      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right (fun h => h2 (hiff.mp h).2.1)]
                      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right (fun h => h2 (hiff.mp h).2.1)]
                      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right (fun h => h1 (hiff.mp h).1)]
                      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_right (fun h => h1 (hiff.mp h).1)]
                      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right (fun h => h1 (hiff.mp h).1)]
                      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right (fun h => h1 (hiff.mp h).1)]
                    have hmul_lt : r1 * r2 * r3 < 2 ^ w := by rw [hbit_eq]; split_ifs <;> wr_omega
                    have hr12_lt : r1 * r2 < 2 ^ w := by rw [hr1, hr2]; split_ifs <;> wr_omega
                    sep_step
                    rw [show ((List.replicate 1 0).set 0 (r1 * r2 * r3)) = [r1 * r2 * r3] by rfl,
                        Assn.list_singleton, hbit_eq]
                    -- Merge `[hp_1 + 1, subH3)` into `Assn.block (hp_1 + 1) (subH3 - (hp_1 + 1))`
                    rw [show tailR + r = r + tailR from Nat.add_comm tailR r]
                    sep_apply Assn.free_add' subH3 r tailR
                    sep_apply Assn.list_le_block (a := hp_1 + 1) (rfl : φ1.length = φ1.length)
                    sep_apply Assn.list_le_block (a := hp_1 + 1 + φ1.length) (rfl : φ2.length = φ2.length)
                    have hpt1 : (s0 ↦ if θ_dyn (rimKDyn d b, 1, φ1) ≤ N + 2 then 1 else 0) *
                        Assn.block (s0 + 1) (subH1 - (s0 + 1)) ≤ Assn.block s0 (subH1 - s0) := by
                      have h1 : (s0 ↦ if θ_dyn (rimKDyn d b, 1, φ1) ≤ N + 2 then 1 else 0) ≤ Assn.block s0 1 := by
                        rw [← Assn.list_singleton]; exact Assn.list_le_block rfl
                      calc _ ≤ Assn.block s0 1 * Assn.block (s0 + 1) (subH1 - (s0 + 1)) :=
                            Assn.mul_le_mul_of_le h1 le_rfl
                        _ = Assn.block s0 (1 + (subH1 - (s0 + 1))) := (Assn.block_add s0 1 _).symm
                        _ = Assn.block s0 (subH1 - s0) := by rw [one_add_sub_succ (by assumption)]
                    have hpt2 : (subH1 ↦ if θ_wt (rimKDyn d b) ≤ N then 1 else 0) *
                        Assn.block (subH1 + 1) (subH2 - (subH1 + 1)) ≤ Assn.block subH1 (subH2 - subH1) := by
                      have h1 : (subH1 ↦ if θ_wt (rimKDyn d b) ≤ N then 1 else 0) ≤ Assn.block subH1 1 := by
                        rw [← Assn.list_singleton]; exact Assn.list_le_block rfl
                      calc _ ≤ Assn.block subH1 1 * Assn.block (subH1 + 1) (subH2 - (subH1 + 1)) :=
                            Assn.mul_le_mul_of_le h1 le_rfl
                        _ = Assn.block subH1 (1 + (subH2 - (subH1 + 1))) := (Assn.block_add subH1 1 _).symm
                        _ = Assn.block subH1 (subH2 - subH1) := by rw [one_add_sub_succ (by assumption)]
                    have hpt3 : (subH2 ↦ if θ_bq (rimKBq d b, φ2) ≤ N then 1 else 0) *
                        Assn.block (subH2 + 1) (subH3 - (subH2 + 1)) ≤ Assn.block subH2 (subH3 - subH2) := by
                      have h1 : (subH2 ↦ if θ_bq (rimKBq d b, φ2) ≤ N then 1 else 0) ≤ Assn.block subH2 1 := by
                        rw [← Assn.list_singleton]; exact Assn.list_le_block rfl
                      calc _ ≤ Assn.block subH2 1 * Assn.block (subH2 + 1) (subH3 - (subH2 + 1)) :=
                            Assn.mul_le_mul_of_le h1 le_rfl
                        _ = Assn.block subH2 (1 + (subH3 - (subH2 + 1))) := (Assn.block_add subH2 1 _).symm
                        _ = Assn.block subH2 (subH3 - subH2) := by rw [one_add_sub_succ (by assumption)]
                    sep_apply hpt1; sep_apply hpt2; sep_apply hpt3
                    have hle1 : s0 ≤ subH1 := Nat.le_of_succ_le (by assumption)
                    have hle2 : subH1 ≤ subH2 := Nat.le_of_succ_le (by assumption)
                    have hle3 : subH2 ≤ subH3 := Nat.le_of_succ_le (by assumption)
                    sep_apply block_merge_five hle1 hle2 hle3
                    sep_run

/-- Verification of `findRimFits`: meets `thresholdFitsSpec2` for `rimThreshold`,
`rimFitsDegree`, and `rimFitsCost`. -/
theorem findRimFits_meets {w d_dyn d_wt d_bq : ℕ}
    {θ_dyn : ℕ × ℕ × List ℕ → ℕ} {θ_wt : ℕ → ℕ} {θ_bq : ℕ × List ℕ → ℕ}
    {T_dyn : ℕ × ℕ × List ℕ → ℕ → ℕ} {T_wt : ℕ → ℕ → ℕ} {T_bq : ℕ × List ℕ → ℕ → ℕ}
    {P : Program} {f paramP capForcP sqEmitP permEmitP dynFitsP wtFitsP bqFitsP : ℕ}
    (hp : P.procs[f]? = some (findRimFits paramP capForcP sqEmitP permEmitP dynFitsP wtFitsP bqFitsP
      rimMinBase sqStaticLen sqTplMax permStaticLen))
    (hParam : Meets w P paramP (rimParamProcSpec w))
    (hForc : Meets w P capForcP ((cappedForcingBoundSpec w).withCost fun x _ => 1150 * x.1 + 110))
    (hSq : Meets w P sqEmitP (emitSquareGridDynSpec w))
    (hPerm : Meets w P permEmitP (emitPermittedPairSpec w))
    (hDyn : Meets w P dynFitsP (dynFitsSpec w θ_dyn d_dyn T_dyn))
    (hWt : Meets w P wtFitsP (thresholdFitsSpec w θ_wt d_wt T_wt))
    (hBq : Meets w P bqFitsP (bagQueryFitsSpec w θ_bq d_bq T_bq)) :
    Meets w P f (thresholdFitsSpec2 w (rimThreshold θ_dyn θ_wt θ_bq)
      (rimFitsDegree d_dyn d_wt d_bq) (rimFitsCost T_dyn T_wt T_bq)) :=
  findRimFits_meets_aux (rimFitsDegree d_dyn d_wt d_bq) rimMinBase sqStaticLen sqTplMax permStaticLen
    (rimThreshold θ_dyn θ_wt θ_bq) (rimFitsCost T_dyn T_wt T_bq) rfl rfl rfl rfl rfl rfl rfl
    hp hParam hForc hSq hPerm hDyn hWt hBq

end

/-! ## Part 4: Linkable fits + helper module `rimFitsMod` -/

@[expose] public section

/-- Linkable deterministic module providing `rimParamProc`, `uncappedMulPow`,
`uncappedForcingBound`, `forcingMulPow`, `cappedForcingBound`, and `findRimFits`. -/
def rimFitsMod (sqEmitName permEmitName dynFitsName wtFitsName bqFitsName : String) :
    Module String :=
  ⟨[("rimParamProc", fun _ => rimParamProc),
    ("uncappedMulPow", fun _ => uncappedMulPow),
    ("uncappedForcingBound", fun idx => uncappedForcingBound (idx "uncappedMulPow")),
    ("forcingMulPow", fun _ => forcingMulPow),
    ("cappedForcingBound", fun idx => cappedForcingBound (idx "forcingMulPow")),
    ("findRimFits", fun idx =>
      findRimFits (idx "rimParamProc") (idx "cappedForcingBound")
        (idx sqEmitName) (idx permEmitName) (idx dynFitsName) (idx wtFitsName) (idx bqFitsName)
        rimMinBase sqStaticLen sqTplMax permStaticLen)]⟩

end

public section

theorem rimFitsMod_noRand (sqEmitName permEmitName dynFitsName wtFitsName bqFitsName : String) :
    (rimFitsMod sqEmitName permEmitName dynFitsName wtFitsName bqFitsName).NoRand := by
  unfold rimFitsMod; wram_no_rand

/-- Polynomial upper bound on `rimFitsCost`: lifts polynomial bounds on the three sub-testers
to `fitsSpace2 (rimFitsDegree dT_dyn dT_wt dT_bq + 2) d b N` for all `d`, `b`, and `N`. -/
theorem rimFitsCost_le_fitsSpace2
    {T_dyn : ℕ × ℕ × List ℕ → ℕ → ℕ} {T_wt : ℕ → ℕ → ℕ} {T_bq : ℕ × List ℕ → ℕ → ℕ}
    {dT_dyn dT_wt dT_bq : ℕ}
    (hDyn : ∀ k numColors code N, T_dyn (k, numColors, code) N ≤
      dynFitsSpace dT_dyn k numColors code.length N)
    (hWt : ∀ k N, T_wt k N ≤ fitsSpace dT_wt k N)
    (hBq : ∀ k code N, T_bq (k, code) N ≤ fitsSpace2 dT_bq k code.length N)
    (d b N : ℕ) :
    rimFitsCost T_dyn T_wt T_bq (d, b) N ≤
      fitsSpace2 (rimFitsDegree dT_dyn dT_wt dT_bq + 2) d b N := by
  unfold rimFitsCost
  dsimp only
  wr_set X := d + b + N + 2
  have hX2 : 2 ≤ X := by dsimp only [X]; wr_omega
  wr_set D := rimFitsDegree dT_dyn dT_wt dT_bq
  have hD12 : 12 ≤ D := by unfold D rimFitsDegree; wr_omega
  have hF_ge : X ^ 13 ≤ fitsSpace2 D d b N := by
    unfold fitsSpace2; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hforc : (if 15 * rimGridN d b ≤ N then 1150 * rimGridN d b else 0) + 1000 ≤
      fitsSpace2 D d b N := by
    have h1 : (if 15 * rimGridN d b ≤ N then 1150 * rimGridN d b else 0) + 1000 ≤ 1150 * X + 1000 := by
      split_ifs with h
      · have : rimGridN d b ≤ X := by dsimp only [X]; wr_omega
        wr_omega
      · wr_omega
    have h2 : 1150 * X + 1000 ≤ 1650 * X := by wr_omega
    have h3 : 1650 ≤ X ^ 11 := (by decide : 1650 ≤ 2 ^ 11).trans (Nat.pow_le_pow_left hX2 11)
    have h4 : 1650 * X ≤ X ^ 13 := by
      calc 1650 * X ≤ X ^ 11 * X := Nat.mul_le_mul_right X h3
        _ = X ^ 12 := (pow_succ X 11).symm
        _ ≤ X ^ 13 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    wr_omega
  have hrest : (if rimFitsGuards d b N then
      squareEmitCost (rimParam d b) + emitPermittedPairCost d +
        T_dyn (rimKDyn d b, 1, (squareGridDynFormula (rimParam d b)).encode) (N + 2) +
        T_wt (rimKDyn d b) N +
        T_bq (rimKBq d b, (permittedPairFormula d).encode) N
      else 0) ≤ 3 * fitsSpace2 D d b N := by
    split_ifs with hg
    · obtain ⟨hmb, hdN, _hbN, hpN, _h15, hsqN, hpermN, hkbqN⟩ := hg
      have h2000 : 2000 ≤ N := le_trans (le_max_left _ _) hmb
      have hsqSt : sqStaticLen ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmb
      have hpermSt : permStaticLen ≤ N :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hmb
      have hsqTm : sqTplMax ≤ N :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hmb
      have hX2002 : 2002 ≤ X := by dsimp only [X]; wr_omega
      have hsqCost : squareEmitCost (rimParam d b) ≤ fitsSpace2 D d b N := by
        have hT1 : tplVConnC.length ≤ X :=
          le_trans (show tplVConnC.length ≤ sqTplMax from le_max_left _ _) (by dsimp only [X]; wr_omega)
        have hT2 : tplVDisjC.length ≤ X :=
          le_trans (show tplVDisjC.length ≤ sqTplMax from le_trans (le_max_left _ _) (le_max_right _ _))
            (by dsimp only [X]; wr_omega)
        have hT3 : tplEdgeBetwC.length ≤ X :=
          le_trans (show tplEdgeBetwC.length ≤ sqTplMax from
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
            (by dsimp only [X]; wr_omega)
        have hT4 : tplSegConnC.length ≤ X :=
          le_trans (show tplSegConnC.length ≤ sqTplMax from
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
            (by dsimp only [X]; wr_omega)
        have hT5 : tplUniqEdgeC.length ≤ X :=
          le_trans (show tplUniqEdgeC.length ≤ sqTplMax from
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))))
            (by dsimp only [X]; wr_omega)
        have hT6 : tplNoEdgeC.length ≤ X :=
          le_trans (show tplNoEdgeC.length ≤ sqTplMax from
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))))
            (by dsimp only [X]; wr_omega)
        have hC4 : tplC4Hdr.length ≤ X :=
          le_trans (show tplC4Hdr.length ≤ sqStaticLen from by
            unfold sqStaticLen
            exact Nat.le_trans (Nat.le_add_left _ _)
              (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
            (by dsimp only [X]; wr_omega)
        have hC56 : tplC56.length ≤ X :=
          le_trans (show tplC56.length ≤ sqStaticLen from by
            unfold sqStaticLen
            exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
            (by dsimp only [X]; wr_omega)
        have hC9 : tplC9to11.length ≤ X :=
          le_trans (show tplC9to11.length ≤ sqStaticLen from by
            unfold sqStaticLen; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
            (by dsimp only [X]; wr_omega)
        have h11 : squareEmitCost (rimParam d b) ≤ X ^ 11 :=
          squareEmitCost_le_pow_aux hX2002 (by dsimp only [X]; wr_omega)
            hT1 hT2 hT3 hT4 hT5 hT6 hC4 hC56 hC9
        exact le_trans h11 (le_trans (Nat.pow_le_pow_right (by wr_omega) (by decide : 11 ≤ 13)) hF_ge)
      have hpermCost : emitPermittedPairCost d ≤ fitsSpace2 D d b N := by
        unfold emitPermittedPairCost
        have h1 : 10 * permStaticLen + 250 * d + 300 ≤ 500 * X := by dsimp only [X]; wr_omega
        have h2 : 500 ≤ X ^ 9 := (by decide : 500 ≤ 2 ^ 9).trans (Nat.pow_le_pow_left hX2 9)
        have h3 : 500 * X ≤ X ^ 13 := by
          calc 500 * X ≤ X ^ 9 * X := Nat.mul_le_mul_right X h2
            _ = X ^ 10 := (pow_succ X 9).symm
            _ ≤ X ^ 13 := Nat.pow_le_pow_right (by wr_omega) (by decide : 10 ≤ 13)
        wr_omega
      have hkdN : rimKDyn d b ≤ N := by unfold rimKBq widthTestBound at hkbqN; wr_omega
      have hp1 : (squareGridDynFormula (rimParam d b)).encode.length ≤ N :=
        le_trans (squareGridDynFormula_encode_length_le _) hsqN
      have hp2 : (permittedPairFormula d).encode.length ≤ N := by
        rw [rimPermLen_eq d]; exact hpermN
      have hsub := fitsSpace_le_rimFitsSpace (d_dyn := dT_dyn) (d_wt := dT_wt) (d_bq := dT_bq)
        (d := d) (b := b) h2000 hkdN hkbqN hp1 hp2
      have hD1 := hDyn (rimKDyn d b) 1 (squareGridDynFormula (rimParam d b)).encode (N + 2)
      have hW1 := hWt (rimKDyn d b) N
      have hB1 := hBq (rimKBq d b) (permittedPairFormula d).encode N
      dsimp only [D] at hsqCost hpermCost ⊢
      wr_omega
    · exact Nat.zero_le _
  have h4 : 4 * fitsSpace2 D d b N ≤ fitsSpace2 (D + 2) d b N := by
    unfold fitsSpace2
    have h4le : 4 ≤ X ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hX2 2)
    have hexp : 2 + (D + 1) = D + 2 + 1 := by ring
    calc 4 * X ^ (D + 1)
        ≤ X ^ 2 * X ^ (D + 1) := Nat.mul_le_mul_right _ h4le
      _ = X ^ (2 + (D + 1)) := (Nat.pow_add X 2 (D + 1)).symm
      _ = X ^ (D + 2 + 1) := by rw [hexp]
  wr_omega

theorem rimFitsMod_meets {w d_dyn d_wt d_bq : ℕ}
    {θ_dyn : ℕ × ℕ × List ℕ → ℕ} {θ_wt : ℕ → ℕ} {θ_bq : ℕ × List ℕ → ℕ}
    {T_dyn : ℕ × ℕ × List ℕ → ℕ → ℕ} {T_wt : ℕ → ℕ → ℕ} {T_bq : ℕ × List ℕ → ℕ → ℕ}
    {sqEmitName permEmitName dynFitsName wtFitsName bqFitsName : String}
    {P : Program} {idx : String → ℕ}
    (hp : (rimFitsMod sqEmitName permEmitName dynFitsName wtFitsName bqFitsName).Placed P idx)
    (hSq : Meets w P (idx sqEmitName) (emitSquareGridDynSpec w))
    (hPerm : Meets w P (idx permEmitName) (emitPermittedPairSpec w))
    (hDyn : Meets w P (idx dynFitsName) (dynFitsSpec w θ_dyn d_dyn T_dyn))
    (hWt : Meets w P (idx wtFitsName) (thresholdFitsSpec w θ_wt d_wt T_wt))
    (hBq : Meets w P (idx bqFitsName) (bagQueryFitsSpec w θ_bq d_bq T_bq)) :
    Meets w P (idx "rimParamProc") (rimParamProcSpec w) ∧
    Meets w P (idx "uncappedForcingBound") (uncappedForcingBoundSpec w) ∧
    Meets w P (idx "findRimFits") (thresholdFitsSpec2 w (rimThreshold θ_dyn θ_wt θ_bq)
      (rimFitsDegree d_dyn d_wt d_bq) (rimFitsCost T_dyn T_wt T_bq)) := by
  have hPar := rimParamProc_meets (w := w)
    (hp "rimParamProc" (fun _ => rimParamProc) (by simp [rimFitsMod]))
  have hUMul := uncappedMulPow_meets (w := w)
    (hp "uncappedMulPow" (fun _ => uncappedMulPow) (by simp [rimFitsMod]))
  have hUForc := uncappedForcingBound_meets
    (hp "uncappedForcingBound" (fun idx => uncappedForcingBound (idx "uncappedMulPow")) (by simp [rimFitsMod]))
    hUMul
  have hCForc := cappedForcingBound_meets (w := w)
    (hp "cappedForcingBound" (fun idx => cappedForcingBound (idx "forcingMulPow")) (by simp [rimFitsMod]))
    (hp "forcingMulPow" (fun _ => forcingMulPow) (by simp [rimFitsMod]))
  have hFits := findRimFits_meets
    (hp "findRimFits" (fun idx =>
      findRimFits (idx "rimParamProc") (idx "cappedForcingBound")
        (idx sqEmitName) (idx permEmitName) (idx dynFitsName) (idx wtFitsName) (idx bqFitsName)
        rimMinBase sqStaticLen sqTplMax permStaticLen) (by simp [rimFitsMod]))
    hPar hCForc hSq hPerm hDyn hWt hBq
  exact ⟨hPar, hUForc, hFits⟩

end

end MinorDecomp
