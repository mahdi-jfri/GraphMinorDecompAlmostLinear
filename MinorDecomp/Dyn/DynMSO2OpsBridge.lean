module

public import MinorDecomp.Dyn.Contract
public import MinorDecomp.Dyn.DynMSO2Rep
public import MinorDecomp.Dyn.DynMSO2Consts
public import MinorDecomp.Dyn.WramDynDelEdge
public import MinorDecomp.Dyn.WramDynFlipColor
public import MinorDecomp.Dyn.WramDynQuery

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contract Bridges for `dynDelEdge`, `dynFlipColor`, and `dynQuery`

Bridges the verified WordRAM operation specifications (`dynDelEdgeOpSpec`, `dynFlipColorOpSpec`,
`dynQueryOpSpec`) to the contract specifications (`dynDelEdgeSpec`, `dynFlipColorSpec`,
`dynQuerySpec`) of `MinorDecomp/Dyn/Contract.lean` over the representation
`dynRep w M k Cpot φ wsNeed` (`MinorDecomp/Dyn/DynMSO2Rep.lean`):

1. **Header, potential, and cost lemmas:**
   - `dynRepGaps_of_fixedEq`: fixed-field header invariance preserves
     `dynRepGaps` and `dynScrZeroWords`.
   - `tdPotential_eq_of_toRootedTD`: edge deletion, colour flip, and query leave the underlying
     `RootedTD` unchanged, so `Cpot * tdPotential (leanDynWidth k) D.toRootedTD` passes through
     untouched.
   - `dynDelEdgeCost_le_dynAmortizedCost`, `dynFlipColorCost_le_dynAmortizedCost`: pays
     `K * dynDelEdgeCost` and `K * dynFlipColorCost` out of `dynAmortizedCost c₀ n` via
     `dynHeightLimit_le`.
   - `dynQueryCost_le_dynMSO2C`, `dynFlipColorWork_le_dynMSO2C`, `dynDelEdgeWork_le_dynMSO2C`:
     discharges all three `c₀` hypotheses directly from `dynMSO2KBound M k ≤ g k` and `K ≤ Ktot`
     for `c₀ = dynMSO2C g Ktot (k, numColors, φ.encode)` (`DynMSO2Consts.lean`).

2. **The three contract bridge theorems over `dynRep`:**
   - `dynDelEdge_contract`: `Meets w prog f (dynDelEdgeSpec k numColors c₀ (dynRep w M k Cpot φ wsNeed))`
   - `dynFlipColor_contract`: `Meets w prog f (dynFlipColorSpec k numColors c₀ (dynRep w M k Cpot φ wsNeed))`
   - `dynQuery_contract`: `Meets w prog f (dynQuerySpec k numColors φ c₀ (dynRep w M k Cpot φ wsNeed))`

Since `dynRep` fixes `h.scrSize = dynInitScrSize M k s.n` and `dynDelEdge`/`dynFlipColor` place
`pOrder` within `h.cap` words (`dynScrZeroWords_add_delEdgeScr_le_initScrSize`,
`dynScrZeroWords_add_flipColorScr_le_initScrSize`), no scratch-size hypothesis is needed.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Header, Potential, and Amortized-Cost Bridges -/

section OpsBridgeHelpers

/-- `dynRepGaps` depends only on immutable header fields (`pWitAcc`, `Q`, `pPar`, `pScr`,
`scrSize`), so any operation preserving `h'.FixedEq h` preserves `dynRepGaps`. -/
theorem dynRepGaps_of_fixedEq {hp cap : ℕ} {h h' : DynHdr} (hf : h'.FixedEq h) :
    dynRepGaps hp cap h' = dynRepGaps hp cap h := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hQ, hPar, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hWitAcc, -, hScr, hScrSize, -⟩ := hf
  unfold dynRepGaps
  rw [hWitAcc, hQ, hPar, hScr, hScrSize]

/-- Any annotated TD update that preserves `toRootedTD` preserves `tdPotential`. -/
theorem tdPotential_eq_of_toRootedTD {m : ℕ} {D D' : AnnotatedTD (Fin m)}
    (hTD : D'.toRootedTD = D.toRootedTD) (ℓ : ℕ) :
    tdPotential ℓ D'.toRootedTD = tdPotential ℓ D.toRootedTD := by
  rw [hTD]

/-- `leanHeightLimitLin M k n ≥ 1` for all `M, k, n`, since `leanHeightStepCLin M k n ≥ 2`. -/
theorem one_le_leanHeightLimitLin (M k n : ℕ) : 1 ≤ leanHeightLimitLin M k n := by
  unfold leanHeightLimitLin leanHeightStepCLin
  dsimp only
  have hc : 2 ≤ max 2 (20 * leanRefinePotConst M k (leanSmallClosureC k) *
      (Nat.log 2 (leanShrinkThreshLin M k n) + 1)) := le_max_left 2 _
  exact le_trans (by wr_omega) (le_max_right _ _)

/-- Pays `K * dynDelEdgeCost M k numColors φ n` out of `dynAmortizedCost c₀ n` via
`dynHeightLimit_le` once `4 * K * dynDelEdgeWorkFactor k numColors φ * leanDynTDConst M k ≤ c₀`. -/
theorem dynDelEdgeCost_le_dynAmortizedCost {M k numColors K c₀ : ℕ} (hM : 1 ≤ M)
    (φ : MSO2Formula numColors) (n : ℕ)
    (hc₀ : 4 * K * dynDelEdgeWorkFactor k numColors φ * leanDynTDConst M k ≤ c₀) :
    K * dynDelEdgeCost M k numColors φ n ≤ dynAmortizedCost c₀ n := by
  have h1 : 1 ≤ leanHeightLimitLin M k n := one_le_leanHeightLimitLin M k n
  have hstep : K * dynDelEdgeCost M k numColors φ n ≤
      (2 * K * dynDelEdgeWorkFactor k numColors φ) * leanHeightLimitLin M k n := by
    unfold dynDelEdgeCost
    have hhl : leanHeightLimitLin M k n + 1 ≤ 2 * leanHeightLimitLin M k n := by wr_omega
    calc K * (dynDelEdgeWorkFactor k numColors φ * (leanHeightLimitLin M k n + 1))
        ≤ K * (dynDelEdgeWorkFactor k numColors φ * (2 * leanHeightLimitLin M k n)) :=
          Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ hhl)
      _ = (2 * K * dynDelEdgeWorkFactor k numColors φ) * leanHeightLimitLin M k n := by ring
  refine hstep.trans (dynHeightLimit_le hM k n ?_)
  calc 2 * (2 * K * dynDelEdgeWorkFactor k numColors φ) * leanDynTDConst M k
      = 4 * K * dynDelEdgeWorkFactor k numColors φ * leanDynTDConst M k := by ring
    _ ≤ c₀ := hc₀

/-- Pays `K * dynFlipColorCost M k numColors φ n` out of `dynAmortizedCost c₀ n` via
`dynHeightLimit_le` once `4 * K * dynFlipColorWorkFactor k numColors φ * leanDynTDConst M k ≤ c₀`. -/
theorem dynFlipColorCost_le_dynAmortizedCost {M k numColors K c₀ : ℕ} (hM : 1 ≤ M)
    (φ : MSO2Formula numColors) (n : ℕ)
    (hc₀ : 4 * K * dynFlipColorWorkFactor k numColors φ * leanDynTDConst M k ≤ c₀) :
    K * dynFlipColorCost M k numColors φ n ≤ dynAmortizedCost c₀ n := by
  have h1 : 1 ≤ leanHeightLimitLin M k n := one_le_leanHeightLimitLin M k n
  have hstep : K * dynFlipColorCost M k numColors φ n ≤
      (2 * K * dynFlipColorWorkFactor k numColors φ) * leanHeightLimitLin M k n := by
    unfold dynFlipColorCost
    have hhl : leanHeightLimitLin M k n + 1 ≤ 2 * leanHeightLimitLin M k n := by wr_omega
    calc K * (dynFlipColorWorkFactor k numColors φ * (leanHeightLimitLin M k n + 1))
        ≤ K * (dynFlipColorWorkFactor k numColors φ * (2 * leanHeightLimitLin M k n)) :=
          Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ hhl)
      _ = (2 * K * dynFlipColorWorkFactor k numColors φ) * leanHeightLimitLin M k n := by ring
  refine hstep.trans (dynHeightLimit_le hM k n ?_)
  calc 2 * (2 * K * dynFlipColorWorkFactor k numColors φ) * leanDynTDConst M k
      = 4 * K * dynFlipColorWorkFactor k numColors φ * leanDynTDConst M k := by ring
    _ ≤ c₀ := hc₀

/-! ### Discharging the `c₀` hypotheses from `dynMSO2C g Ktot` (`DynMSO2Consts.lean`) -/

private theorem dynMSO2Mid_pow_le_dynMSO2C (g : ℕ → ℕ) (Ktot : ℕ) (q : ℕ × ℕ × List ℕ)
    {e : ℕ} (he : e ≤ 64) :
    dynMSO2Mid g Ktot q ^ e ≤ dynMSO2C g Ktot q := by
  have hb := sixtyFour_le_dynMSO2Base g Ktot q
  have hle : e ≤ dynMSO2Mid g Ktot q := le_trans he (le_trans hb (dynMSO2Base_le_mid g Ktot q))
  calc dynMSO2Mid g Ktot q ^ e
      ≤ tower2 (q.2.2.length + 13 + 2) (dynMSO2Base g Ktot q) :=
        pow_le_tower2_add_two (by wr_omega) hle
    _ ≤ dynMSO2C g Ktot q := tower2_mono_left (by unfold dynMSO2Height; wr_omega)

private theorem witEvalCost_le_mid_pow_five {g : ℕ → ℕ} {Ktot M k numColors : ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (φ : MSO2Formula numColors) :
    let T := dynMSO2Mid g Ktot (k, numColors, φ.encode)
    witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates ≤ 2 * T ^ 5 := by
  intro T
  obtain ⟨-, -, -, -, -, -, -, -, -, hB, -, hP, -, -, -, -, -⟩ := dynMSO2KBound_facts M k
  obtain ⟨hT64, -, hG, hQ, -, -, -, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  have hPT : localColCount (dynEllAut k) ≤ T := le_trans hP hG
  have hBT : dynBagCap k ≤ T := le_trans hB hG
  unfold witEvalCost witOnePiCost
  dsimp only
  change localColCount (dynEllAut k) *
      (80 * dynBagCap k * (dynBagCap k + dynBagCap k * dynBagCap k) +
        700 * dynBagCap k * dynBagCap k + 1800 * dynBagCap k +
        500 * (witnessDTA (dynEllAut k) numColors φ).numStates + 2000 + 200) +
      100 * (localColCount (dynEllAut k) * (witnessDTA (dynEllAut k) numColors φ).numStates) +
      100 * localColCount (dynEllAut k) + 80 * dynBagCap k + 500 ≤ 2 * T ^ 5
  generalize localColCount (dynEllAut k) = P at *
  generalize dynBagCap k = B at *
  generalize (witnessDTA (dynEllAut k) numColors φ).numStates = Q at *
  have hT2 : 64 * T ≤ T * T := Nat.mul_le_mul_right T hT64
  have hT3 : 64 * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ hT64
  have hT4 : 64 * (T * (T * T)) ≤ T * (T * (T * T)) := Nat.mul_le_mul_right _ hT64
  have hT5 : 64 * (T * (T * (T * T))) ≤ T * (T * (T * (T * T))) := Nat.mul_le_mul_right _ hT64
  have h1 : 80 * B * (B + B * B) + 700 * B * B + 1800 * B + 500 * Q + 2000 + 200 ≤
      80 * T * (T + T * T) + 700 * T * T + 1800 * T + 500 * T + 2200 := by
    have hBB : B * B ≤ T * T := Nat.mul_le_mul hBT hBT
    have hB1 : 80 * B ≤ 80 * T := Nat.mul_le_mul_left 80 hBT
    have hB2 : B + B * B ≤ T + T * T := Nat.add_le_add hBT hBB
    have hB3 : 80 * B * (B + B * B) ≤ 80 * T * (T + T * T) := Nat.mul_le_mul hB1 hB2
    have hB4 : 700 * B * B ≤ 700 * T * T := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 700 hBB
    wr_omega
  have hone : 80 * T * (T + T * T) + 700 * T * T + 1800 * T + 500 * T + 2200 ≤
      100 * (T * (T * T)) := by
    have hexp : 80 * T * (T + T * T) = 80 * (T * T) + 80 * (T * (T * T)) := by ring
    have hexp2 : 700 * T * T = 700 * (T * T) := by ring
    rw [hexp, hexp2]
    wr_omega
  have hmain : P * (80 * B * (B + B * B) + 700 * B * B + 1800 * B + 500 * Q + 2000 + 200) ≤
      100 * (T * (T * (T * T))) := by
    calc P * (80 * B * (B + B * B) + 700 * B * B + 1800 * B + 500 * Q + 2000 + 200)
        ≤ T * (100 * (T * (T * T))) := Nat.mul_le_mul hPT (h1.trans hone)
      _ = 100 * (T * (T * (T * T))) := by ring
  have hPQ : P * Q ≤ T * T := Nat.mul_le_mul hPT hQ
  have hrest : 100 * (P * Q) + 100 * P + 80 * B + 500 ≤ T * (T * (T * T)) := by
    have : 100 * (P * Q) ≤ 100 * (T * T) := Nat.mul_le_mul_left 100 hPQ
    wr_omega
  have hT5eq : T ^ 5 = T * (T * (T * (T * T))) := by ring
  calc P * (80 * B * (B + B * B) + 700 * B * B + 1800 * B + 500 * Q + 2000 + 200) +
        100 * (P * Q) + 100 * P + 80 * B + 500
      = P * (80 * B * (B + B * B) + 700 * B * B + 1800 * B + 500 * Q + 2000 + 200) +
        (100 * (P * Q) + 100 * P + 80 * B + 500) := by wr_omega
    _ ≤ 100 * (T * (T * (T * T))) + T * (T * (T * T)) := Nat.add_le_add hmain hrest
    _ ≤ 2 * (64 * (T * (T * (T * T)))) := by wr_omega
    _ ≤ 2 * (T * (T * (T * (T * T)))) := Nat.mul_le_mul_left 2 hT5
    _ = 2 * T ^ 5 := by rw [hT5eq]

private theorem clEvalCost_le_mid_pow_eight {g : ℕ → ℕ} {Ktot M k numColors : ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (φ : MSO2Formula numColors) :
    let T := dynMSO2Mid g Ktot (k, numColors, φ.encode)
    clEvalCost (leanSmallClosureC k) (dynEllAut k) ≤ T ^ 8 := by
  intro T
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hScl, -, -, -, -, -, -⟩ := dynMSO2KBound_facts M k
  obtain ⟨hT64, -, hG, -, -, -, -, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  wr_set c := leanSmallClosureC k
  wr_set ell := dynEllAut k
  wr_set Mv := clMaxVerts c ell
  wr_set S := clMaxStates c ell
  have hSclT : dynScl k ≤ T := le_trans hScl hG
  have hST : S ≤ T := by
    have h1 : S ≤ dynScl k := by
      unfold dynScl clStateRowWords
      have he : 1 ≤ clEntryWords c ell := clEntryWords_pos c ell
      have := Nat.le_mul_of_pos_right S he
      change S ≤ 1 + S * clEntryWords c ell
      wr_omega
    exact le_trans h1 hSclT
  have hMvT : Mv ≤ T := by
    have h1 : Mv ≤ clEntryWords c ell := by unfold clEntryWords; dsimp only; wr_omega
    have h2 : clEntryWords c ell ≤ dynScl k := by
      unfold dynScl clStateRowWords
      have hs : 1 ≤ clMaxStates c ell := clMaxStates_pos c ell
      have := Nat.le_mul_of_pos_left (clEntryWords c ell) hs
      change clEntryWords c ell ≤ 1 + clMaxStates c ell * clEntryWords c ell
      wr_omega
    exact le_trans h1 (le_trans h2 hSclT)
  have h2pow_le_S : 2 ^ (Mv ^ 2) ≤ S := by
    unfold S clMaxStates
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
  have h2MvT : 2 ^ Mv ≤ T := by
    have h1 : Mv ≤ Mv ^ 2 := by rw [sq]; exact Nat.le_mul_self Mv
    exact le_trans (Nat.pow_le_pow_right (by decide) h1) (le_trans h2pow_le_S hST)
  have hcpowT : (c + 1) ^ c ≤ T := by
    have h1 : c + 1 ≤ 2 ^ (c + 1) := le_of_lt Nat.lt_two_pow_self
    have h2 : (c + 1) ^ c ≤ (2 ^ (c + 1)) ^ c := Nat.pow_le_pow_left h1 c
    rw [← Nat.pow_mul] at h2
    have h3 : (c + 1) * c ≤ Mv ^ 2 := by
      rw [sq]; unfold Mv clMaxVerts; exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
    exact le_trans h2 (le_trans (Nat.pow_le_pow_right (by decide) h3) (le_trans h2pow_le_S hST))
  have hT2 : 64 * T ≤ T * T := Nat.mul_le_mul_right T hT64
  have hT3 : 64 * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ hT64
  have hT4 : 64 * (T * (T * T)) ≤ T * (T * (T * T)) := Nat.mul_le_mul_right _ hT64
  have hT5 : 64 * (T * (T * (T * T))) ≤ T * (T * (T * (T * T))) := Nat.mul_le_mul_right _ hT64
  have hT6 : 64 * (T * (T * (T * (T * T)))) ≤ T * (T * (T * (T * (T * T)))) :=
    Nat.mul_le_mul_right _ hT64
  have hT7 : 64 * (T * (T * (T * (T * (T * T))))) ≤ T * (T * (T * (T * (T * (T * T))))) :=
    Nat.mul_le_mul_right _ hT64
  have hT8 : 64 * (T * (T * (T * (T * (T * (T * T)))))) ≤
      T * (T * (T * (T * (T * (T * (T * T)))))) := Nat.mul_le_mul_right _ hT64
  have hM2 : Mv * Mv ≤ T * T := Nat.mul_le_mul hMvT hMvT
  have hM3 : Mv * Mv * Mv ≤ T * (T * T) := by
    have := Nat.mul_le_mul hM2 hMvT; rw [show T * T * T = T * (T * T) by ring] at this; exact this
  have hiso : clFixBndIsoCost c ell Mv ≤ 2 * (T * (T * T)) := by
    unfold clFixBndIsoCost
    change (c + 1) ^ c * (Mv * Mv + 1) + Mv * (Mv + Mv + 1) + 1 ≤ 2 * (T * (T * T))
    have ha : (c + 1) ^ c * (Mv * Mv + 1) ≤ T * (T * T + 1) :=
      Nat.mul_le_mul hcpowT (by wr_omega)
    have hb : Mv * (Mv + Mv + 1) ≤ T * (T + T + 1) := Nat.mul_le_mul hMvT (by wr_omega)
    have he1 : T * (T * T + 1) = T * (T * T) + T := by ring
    have he2 : T * (T + T + 1) = 2 * (T * T) + T := by ring
    wr_omega
  have henum : clEnumSubsetsCost c ell ≤ 4 * (T * (T * (T * (T * T)))) := by
    unfold clEnumSubsetsCost
    change 2 ^ Mv * ((S + 1) * clFixBndIsoCost c ell Mv + Mv * Mv * Mv + 1) + 1 ≤ _
    have ha : (S + 1) * clFixBndIsoCost c ell Mv ≤ (T + 1) * (2 * (T * (T * T))) :=
      Nat.mul_le_mul (by wr_omega) hiso
    have hb : (T + 1) * (2 * (T * (T * T))) = 2 * (T * (T * (T * T))) + 2 * (T * (T * T)) := by ring
    have hc : (S + 1) * clFixBndIsoCost c ell Mv + Mv * Mv * Mv + 1 ≤
        3 * (T * (T * (T * T))) := by wr_omega
    have hd : 2 ^ Mv * ((S + 1) * clFixBndIsoCost c ell Mv + Mv * Mv * Mv + 1) ≤
        T * (3 * (T * (T * (T * T)))) := Nat.mul_le_mul h2MvT hc
    have he : T * (3 * (T * (T * (T * T)))) = 3 * (T * (T * (T * (T * T)))) := by ring
    wr_omega
  have hzloop : clTransZLoopCost c ell S ≤ 5 * (T * (T * (T * (T * (T * T))))) := by
    unfold clTransZLoopCost
    change S * (clEnumSubsetsCost c ell + Mv * Mv * Mv + 1) + 1 ≤ _
    have ha' : clEnumSubsetsCost c ell + Mv * Mv * Mv + 1 ≤
        4 * (T * (T * (T * (T * T)))) + T * (T * T) + 1 := by wr_omega
    have hb : S * (clEnumSubsetsCost c ell + Mv * Mv * Mv + 1) ≤
        T * (4 * (T * (T * (T * (T * T)))) + T * (T * T) + 1) := Nat.mul_le_mul hST ha'
    have hc : T * (4 * (T * (T * (T * (T * T)))) + T * (T * T) + 1) =
        4 * (T * (T * (T * (T * (T * T))))) + T * (T * (T * T)) + T := by ring
    wr_omega
  unfold clEvalCost
  change (S + 1) * (clTransZLoopCost c ell S + Mv * (Mv + 1) + 1) ≤ T ^ 8
  have ha : Mv * (Mv + 1) ≤ T * (T + 1) := Nat.mul_le_mul hMvT (by wr_omega)
  have ha' : T * (T + 1) = T * T + T := by ring
  have hb : clTransZLoopCost c ell S + Mv * (Mv + 1) + 1 ≤
      6 * (T * (T * (T * (T * (T * T))))) := by wr_omega
  have hc : (S + 1) * (clTransZLoopCost c ell S + Mv * (Mv + 1) + 1) ≤
      (T + 1) * (6 * (T * (T * (T * (T * (T * T)))))) := Nat.mul_le_mul (by wr_omega) hb
  have hd : (T + 1) * (6 * (T * (T * (T * (T * (T * T)))))) =
      6 * (T * (T * (T * (T * (T * (T * T)))))) + 6 * (T * (T * (T * (T * (T * T))))) := by ring
  have he : T ^ 8 = T * (T * (T * (T * (T * (T * (T * T)))))) := by ring
  wr_omega

/-- Discharges the `c₀` hypothesis of `dynQuery_contract` directly from `dynMSO2C g Ktot`. -/
theorem dynQueryCost_le_dynMSO2C {g : ℕ → ℕ} {Ktot K M k numColors : ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (hK : K ≤ Ktot) (φ : MSO2Formula numColors) :
    K * dynQueryCost M k numColors φ 0 ≤ dynMSO2C g Ktot (k, numColors, φ.encode) := by
  obtain ⟨hT64, hKtot, -, hQ, -, -, -, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  wr_set T := dynMSO2Mid g Ktot (k, numColors, φ.encode)
  unfold dynQueryCost
  have h1 : K * ((witnessDTA (dynEllAut k) numColors φ).numStates + 1) ≤ T * (T + 1) :=
    Nat.mul_le_mul (le_trans hK hKtot) (by wr_omega)
  have h2 : T * (T + 1) ≤ T ^ 3 := by
    have : T * (T + 1) = T * T + T := by ring
    have : T ^ 3 = T * (T * T) := by ring
    have : 64 * T ≤ T * T := Nat.mul_le_mul_right T hT64
    have : 64 * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ hT64
    wr_omega
  exact le_trans h1 (le_trans h2 (dynMSO2Mid_pow_le_dynMSO2C g Ktot _ (by wr_omega)))

/-- Discharges the `c₀` hypothesis of `dynFlipColor_contract` directly from `dynMSO2C g Ktot`. -/
theorem dynFlipColorWork_le_dynMSO2C {g : ℕ → ℕ} {Ktot K M k numColors : ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (hK : K ≤ Ktot) (φ : MSO2Formula numColors) :
    4 * K * dynFlipColorWorkFactor k numColors φ * leanDynTDConst M k ≤
      dynMSO2C g Ktot (k, numColors, φ.encode) := by
  obtain ⟨-, -, -, -, -, -, -, -, hD, -, -, -, -, -, hℓ, -, -⟩ := dynMSO2KBound_facts M k
  obtain ⟨hT64, hKtot, hG, -, -, -, -, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  wr_set T := dynMSO2Mid g Ktot (k, numColors, φ.encode)
  have hwit : witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates ≤
      2 * T ^ 5 := witEvalCost_le_mid_pow_five hg φ
  have hℓ5 : dynEllAut k + 6 ≤ T ^ 5 := by
    have hℓT : dynEllAut k ≤ T := le_trans hℓ hG
    have : 64 * T ^ 4 ≤ T ^ 5 := by
      rw [show T ^ 5 = T * T ^ 4 by ring]; exact Nat.mul_le_mul_right _ hT64
    have : T ≤ T ^ 4 := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 4 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    wr_omega
  have hwf : dynFlipColorWorkFactor k numColors φ ≤ 3 * T ^ 5 := by
    unfold dynFlipColorWorkFactor; dsimp only; wr_omega
  have h1 : 4 * K * dynFlipColorWorkFactor k numColors φ * leanDynTDConst M k ≤
      4 * T * (3 * T ^ 5) * T :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (le_trans hK hKtot)) hwf)
      (le_trans hD hG)
  have h2 : 4 * T * (3 * T ^ 5) * T ≤ T ^ 8 := by
    have he1 : 4 * T * (3 * T ^ 5) * T = 12 * T ^ 7 := by ring
    have he2 : T ^ 8 = T * T ^ 7 := by ring
    rw [he1, he2]
    exact Nat.mul_le_mul_right _ (by wr_omega)
  exact le_trans h1 (le_trans h2 (dynMSO2Mid_pow_le_dynMSO2C g Ktot _ (by wr_omega)))

/-- Discharges the `c₀` hypothesis of `dynDelEdge_contract` directly from `dynMSO2C g Ktot`. -/
theorem dynDelEdgeWork_le_dynMSO2C {g : ℕ → ℕ} {Ktot K M k numColors : ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (hK : K ≤ Ktot) (φ : MSO2Formula numColors) :
    4 * K * dynDelEdgeWorkFactor k numColors φ * leanDynTDConst M k ≤
      dynMSO2C g Ktot (k, numColors, φ.encode) := by
  obtain ⟨-, -, -, -, -, -, -, -, hD, hB, -, -, -, -, hℓ, -, -⟩ := dynMSO2KBound_facts M k
  obtain ⟨hT64, hKtot, hG, -, -, -, -, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  wr_set T := dynMSO2Mid g Ktot (k, numColors, φ.encode)
  have hcl : clEvalCost (leanSmallClosureC k) (dynEllAut k) ≤ T ^ 8 :=
    clEvalCost_le_mid_pow_eight hg φ
  have hwit : witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates ≤
      2 * T ^ 5 := witEvalCost_le_mid_pow_five hg φ
  have hT58 : T ^ 5 ≤ T ^ 8 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hT18 : T ≤ T ^ 8 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 8 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hB8 : dynBagCap k ≤ T ^ 8 := le_trans (le_trans hB hG) hT18
  have hℓ8 : dynEllAut k ≤ T ^ 8 := le_trans (le_trans hℓ hG) hT18
  have hwf : dynDelEdgeWorkFactor k numColors φ ≤ 7 * T ^ 8 := by
    unfold dynDelEdgeWorkFactor; dsimp only; wr_omega
  have h1 : 4 * K * dynDelEdgeWorkFactor k numColors φ * leanDynTDConst M k ≤
      4 * T * (7 * T ^ 8) * T :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (le_trans hK hKtot)) hwf)
      (le_trans hD hG)
  have h2 : 4 * T * (7 * T ^ 8) * T ≤ T ^ 11 := by
    have he1 : 4 * T * (7 * T ^ 8) * T = 28 * T ^ 10 := by ring
    have he2 : T ^ 11 = T * T ^ 10 := by ring
    rw [he1, he2]
    exact Nat.mul_le_mul_right _ (by wr_omega)
  exact le_trans h1 (le_trans h2 (dynMSO2Mid_pow_le_dynMSO2C g Ktot _ (by wr_omega)))

/-- Algebraic helper for pulling the five `⨆` witnesses and combined pure fact out of a `dynRep`
precondition, matching the exact left-associated `*` shape of `dynRep` without unfolding atoms. -/
private lemma dynRep_pull_pre {P : Prop}
    {Q : (m : ℕ) → AnnotatedTD (Fin m) → DynHdr → DynTDArrays → (Fin m → ℕ) → Prop}
    {H S₁ S₂ G Po : (m : ℕ) → AnnotatedTD (Fin m) → DynHdr → DynTDArrays → (Fin m → ℕ) → Assn}
    (R C : Assn) :
    R * (⌜P⌝ *
      (⨆ (m : ℕ) (D : AnnotatedTD (Fin m)) (h : DynHdr) (aArr : DynTDArrays) (nid : Fin m → ℕ),
        ⌜Q m D h aArr nid⌝ * H m D h aArr nid * S₁ m D h aArr nid * S₂ m D h aArr nid *
        G m D h aArr nid * Po m D h aArr nid * Assn.gc) * C) =
    ⨆ (m : ℕ) (D : AnnotatedTD (Fin m)) (h : DynHdr) (aArr : DynTDArrays) (nid : Fin m → ℕ),
      ⌜P ∧ Q m D h aArr nid⌝ *
        (R * C * (H m D h aArr nid * S₁ m D h aArr nid * S₂ m D h aArr nid *
          G m D h aArr nid * Po m D h aArr nid * Assn.gc)) := by
  simp only [Assn.mul_iSup, Assn.iSup_mul]
  congr 1; funext m; congr 1; funext D; congr 1; funext h; congr 1; funext aArr
  congr 1; funext nid
  rw [Assn.pure_and P (Q m D h aArr nid)]
  ac_rfl

private lemma assn_pure_eq_one {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  rw [iff_true_intro h, Assn.pure_true]

private lemma assn_credits_le_mul_gc {a b : ℕ} (h : a ≤ b) :
    $ (b : ℤ) ≤ $ (a : ℤ) * Assn.gc := by
  rw [Assn.credits_sub (b : ℤ) (a : ℤ)]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by
    have hZ := Nat.cast_le (α := ℤ).mpr h
    wr_linarith))

private lemma assn_pre_query {Q : Prop} (hQ : Q) (R C₁ C₂ H S₁ S₂ G P : Assn)
    (hC : C₁ ≤ C₂ * Assn.gc) :
    R * C₁ * (H * S₁ * S₂ * G * P * Assn.gc) ≤
      R * (⌜Q⌝ * H * C₂) * (S₁ * S₂ * G * P * Assn.gc) * Assn.gc := by
  rw [assn_pure_eq_one hQ, one_mul]
  calc R * C₁ * (H * S₁ * S₂ * G * P * Assn.gc)
      ≤ R * (C₂ * Assn.gc) * (H * S₁ * S₂ * G * P * Assn.gc) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hC) le_rfl
    _ = R * (H * C₂) * (S₁ * S₂ * G * P * Assn.gc) * Assn.gc := by ac_rfl

private lemma assn_pre_upd {Q : Prop} (hQ : Q) (R C₁ C₂ H S₁ S₂ G P : Assn)
    (hC : C₁ ≤ C₂ * Assn.gc) :
    R * C₁ * (H * S₁ * S₂ * G * P * Assn.gc) ≤
      R * (⌜Q⌝ * H * S₁ * S₂ * C₂) * (G * P * Assn.gc) * Assn.gc := by
  rw [assn_pure_eq_one hQ, one_mul]
  calc R * C₁ * (H * S₁ * S₂ * G * P * Assn.gc)
      ≤ R * (C₂ * Assn.gc) * (H * S₁ * S₂ * G * P * Assn.gc) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hC) le_rfl
    _ = R * (H * S₁ * S₂ * C₂) * (G * P * Assn.gc) * Assn.gc := by ac_rfl

private lemma assn_post_repack_query (H S₁ S₂ G P : Assn) :
    H * (S₁ * S₂ * G * P * Assn.gc) = (H * S₁ * S₂ * G * P) * Assn.gc := by
  ac_rfl

private lemma assn_post_repack_upd (H S₁ S₂ G P : Assn) :
    H * (S₁ * (S₂ * (G * (P * Assn.gc)))) = (H * S₁ * S₂ * G * P) * Assn.gc := by
  ac_rfl

private lemma dynRep_pull_pre_eq {numColors : ℕ} {P : Prop}
    {w M k Cpot : ℕ} {φ : MSO2Formula numColors} {wsNeed : ℕ → ℕ}
    {hp cap b : ℕ} {s : ColoredGraph numColors} {rem : ℕ} (R C : Assn) :
    R * (⌜P⌝ * dynRep w M k Cpot φ wsNeed hp cap b s rem * C) =
    ⨆ (m : ℕ) (D : AnnotatedTD (Fin m)) (h : DynHdr) (aArr : DynTDArrays) (nid : Fin m → ℕ),
      ⌜P ∧ (b = hp ∧ hp + wsNeed s.n < 2 ^ w ∧ h.PackedAt hp cap ∧
          h.scrSize = dynInitScrSize M k s.n ∧
          h.pScr + h.scrSize ≤ hp + dynInitSpace M k numColors φ s.n ∧
          DynTDCoreValid M k φ h aArr s D nid ∧
          m < leanShrinkThreshLin M k s.n ∧
          D.tree.height D.tree.root < leanHeightLimitLin M k s.n)⌝ *
        (R * C * (DynTDCoreHeap b h aArr s φ *
          Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
          Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
          dynRepGaps hp cap h *
          $ ((Cpot * tdPotential (leanDynWidth k) D.toRootedTD : ℕ) : ℤ) *
          Assn.gc)) := by
  unfold dynRep
  exact dynRep_pull_pre R C

end OpsBridgeHelpers

/-! ## Section 2: The Three Contract Bridges over `dynRep` -/

section ContractBridges

/-- **Contract bridge for `dynDelEdge` over `dynRep` (`DynMSO2Rep.lean`).**
Turns `dynDelEdgeOpSpec` with constant factor `K` into `dynDelEdgeSpec` of `Dyn/Contract.lean`
whenever:
1. `∀ n, dynOpsWsBound M k numColors φ n ≤ wsNeed n`, and
2. `4 * K * dynDelEdgeWorkFactor k numColors φ * leanDynTDConst M k ≤ c₀`
   (discharged by `dynDelEdgeWork_le_dynMSO2C`).

The scratch-size obligation of `dynDelEdgeOpSpec` is discharged automatically from
`h.scrSize = dynInitScrSize M k s.n` in `dynRep` via `dynScrZeroWords_add_delEdgeScr_le_initScrSize`,
and the potential `Cpot * tdPotential (leanDynWidth k) D.toRootedTD` passes through unchanged since
`D'.toRootedTD = D.toRootedTD`. -/
theorem dynDelEdge_contract {w M k numColors Cpot c₀ K : ℕ} {prog : Program} {f : ℕ}
    {φ : MSO2Formula numColors} {wsNeed : ℕ → ℕ}
    (hop : Meets w prog f ((dynDelEdgeOpSpec w M k numColors φ).withCost
      fun d _ => K * dynDelEdgeCost M k numColors φ d.s.n))
    (hws : ∀ n, dynOpsWsBound M k numColors φ n ≤ wsNeed n)
    (hc₀ : 4 * K * dynDelEdgeWorkFactor k numColors φ * leanDynTDConst M k ≤ c₀) :
    Meets w prog f (dynDelEdgeSpec k numColors c₀ (dynRep w M k Cpot φ wsNeed)) := by
  obtain ⟨body, hproc, ht⟩ := hop
  refine ⟨body, hproc, fun a args => ?_⟩
  unfold dynDelEdgeSpec
  dsimp only
  refine Tri.mono_pre ?_ (fun ρ => le_of_eq
    (dynRep_pull_pre_eq ⌜ρ = argRegs args⌝ ($ (dynAmortizedCost c₀ a.state.n : ℤ))))
  refine Tri.exists_pre fun m => Tri.exists_pre fun D => Tri.exists_pre fun h =>
    Tri.exists_pre fun aArr => Tri.exists_pre fun nid => Tri.pure_pre ?_
  rintro ⟨⟨hargs, -, -, hu, hv_lt, hedge⟩, ⟨hb, hwsA, hpk, hscrA, hendA, hv, hm, hh⟩⟩
  let d : DynDelEdgeIn numColors := ⟨m, a.hp, a.handle, h, aArr, a.state, D, nid, a.u, a.v⟩
  let F : Assn :=
    dynRepGaps a.hp a.cap h *
    $ ((Cpot * tdPotential (leanDynWidth k) D.toRootedTD : ℕ) : ℤ) *
    Assn.gc
  have hcost_le : K * dynDelEdgeCost M k numColors φ d.s.n ≤ dynAmortizedCost c₀ a.state.n :=
    dynDelEdgeCost_le_dynAmortizedCost hv.one_le_M φ a.state.n hc₀
  have hws_op : d.hp + dynOpsWsBound M k numColors φ d.s.n < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add_left (hws a.state.n) a.hp) hwsA
  have hscr_op : dynScrZeroWords d.h + dynDelEdgeScrWords M k d.s.n ≤ d.h.scrSize := by
    rw [hscrA]
    exact dynScrZeroWords_add_delEdgeScr_le_initScrSize hv.params.1 hv.params.2.2.2.2.2.2.1
  refine ((ht d args).frame F).conseq (fun ρ => ?_) (fun o _ => ?_)
  · unfold Spec.withCost dynDelEdgeOpSpec
    dsimp only [d, F]
    exact assn_pre_upd ⟨hargs, hu, hv_lt, hedge, hv, hm, hh, hscr_op, hws_op⟩
      _ _ _ _ _ _ _ _ (assn_credits_le_mul_gc hcost_le)
  · unfold Spec.withCost dynDelEdgeOpSpec
    dsimp only [d, F]
    simp only [Assn.iSup_mul]
    refine iSup_le fun h' => iSup_le fun a' => iSup_le fun D' => ?_
    simp only [mul_assoc]
    rw [Assn.pure_mul_le]
    rintro ⟨hargs', hfix, hv', hTD, hm', hh'⟩
    refine Assn.le_pure_mul hargs' ?_
    have hpk' : h'.PackedAt a.hp a.cap := hpk.of_fixedEq hfix
    have hscr' : h'.scrSize = dynInitScrSize M k (a.state.delEdge a.u a.v).n := by
      have hfix_scr : h.scrSize = h'.scrSize :=
        hfix.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [← hfix_scr]; exact hscrA
    have hend' : h'.pScr + h'.scrSize ≤ a.hp + dynInitSpace M k numColors φ (a.state.delEdge a.u a.v).n := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, -, hpScr, hScrSz, -⟩ := hfix
      rw [← hpScr, ← hScrSz]; exact hendA
    have hws' : a.hp + wsNeed (a.state.delEdge a.u a.v).n < 2 ^ w := hwsA
    have hgaps : dynRepGaps a.hp a.cap h = dynRepGaps a.hp a.cap h' :=
      (dynRepGaps_of_fixedEq hfix).symm
    have hpot : tdPotential (leanDynWidth k) D.toRootedTD =
        tdPotential (leanDynWidth k) D'.toRootedTD :=
      (tdPotential_eq_of_toRootedTD hTD (leanDynWidth k)).symm
    have hrep := dynRep_intro (w := w) (M := M) (k := k) (Cpot := Cpot) (φ := φ)
      (wsNeed := wsNeed) (hp := a.hp) (cap := a.cap) (s := a.state.delEdge a.u a.v)
      (rem := a.remOps - 1) hws' hpk' hscr' hend' hv' hm' hh'
    rw [hb, hgaps, hpot, assn_post_repack_upd]
    exact Assn.mul_le_mul_of_le hrep le_rfl

/-- **Contract bridge for `dynFlipColor` over `dynRep` (`DynMSO2Rep.lean`).**
Turns `dynFlipColorOpSpec` with constant factor `K` into `dynFlipColorSpec` of `Dyn/Contract.lean`
whenever:
1. `∀ n, dynOpsWsBound M k numColors φ n ≤ wsNeed n`, and
2. `4 * K * dynFlipColorWorkFactor k numColors φ * leanDynTDConst M k ≤ c₀`
   (discharged by `dynFlipColorWork_le_dynMSO2C`).

The scratch-size obligation of `dynFlipColorOpSpec` is discharged automatically from
`h.scrSize = dynInitScrSize M k s.n` in `dynRep` via
`dynScrZeroWords_add_flipColorScr_le_initScrSize`, and `D` (hence `tdPotential`) is untouched. -/
theorem dynFlipColor_contract {w M k numColors Cpot c₀ K : ℕ} {prog : Program} {f : ℕ}
    {φ : MSO2Formula numColors} {wsNeed : ℕ → ℕ}
    (hop : Meets w prog f ((dynFlipColorOpSpec w M k numColors φ).withCost
      fun d _ => K * dynFlipColorCost M k numColors φ d.s.n))
    (hws : ∀ n, dynOpsWsBound M k numColors φ n ≤ wsNeed n)
    (hc₀ : 4 * K * dynFlipColorWorkFactor k numColors φ * leanDynTDConst M k ≤ c₀) :
    Meets w prog f (dynFlipColorSpec k numColors c₀ (dynRep w M k Cpot φ wsNeed)) := by
  obtain ⟨body, hproc, ht⟩ := hop
  refine ⟨body, hproc, fun a args => ?_⟩
  unfold dynFlipColorSpec
  dsimp only
  refine Tri.mono_pre ?_ (fun ρ => le_of_eq
    (dynRep_pull_pre_eq ⌜ρ = argRegs args⌝ ($ (dynAmortizedCost c₀ a.state.n : ℤ))))
  refine Tri.exists_pre fun m => Tri.exists_pre fun D => Tri.exists_pre fun h =>
    Tri.exists_pre fun aArr => Tri.exists_pre fun nid => Tri.pure_pre ?_
  rintro ⟨⟨hargs, -, -⟩, ⟨hb, hwsA, hpk, hscrA, hendA, hv, hm, hh⟩⟩
  let d : DynFlipColorIn numColors :=
    ⟨a.hp, a.handle, h, aArr, a.state, m, D, nid, a.u, a.hu, a.col⟩
  let F : Assn :=
    dynRepGaps a.hp a.cap h *
    $ ((Cpot * tdPotential (leanDynWidth k) D.toRootedTD : ℕ) : ℤ) *
    Assn.gc
  have hcost_le : K * dynFlipColorCost M k numColors φ d.s.n ≤ dynAmortizedCost c₀ a.state.n :=
    dynFlipColorCost_le_dynAmortizedCost hv.one_le_M φ a.state.n hc₀
  have hws_op : d.hp + dynOpsWsBound M k numColors φ d.s.n < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add_left (hws a.state.n) a.hp) hwsA
  have hscr_op : dynScrZeroWords d.h + dynFlipColorScrWords M k d.s.n ≤ d.h.scrSize := by
    rw [hscrA]
    exact dynScrZeroWords_add_flipColorScr_le_initScrSize hv.params.1 hv.params.2.2.2.2.2.2.1
  refine ((ht d args).frame F).conseq (fun ρ => ?_) (fun o _ => ?_)
  · unfold Spec.withCost dynFlipColorOpSpec
    dsimp only [d, F]
    exact assn_pre_upd ⟨hargs, hv, hm, hh, hscr_op, hws_op⟩
      _ _ _ _ _ _ _ _ (assn_credits_le_mul_gc hcost_le)
  · unfold Spec.withCost dynFlipColorOpSpec
    dsimp only [d, F]
    simp only [Assn.iSup_mul]
    refine iSup_le fun h' => iSup_le fun a' => ?_
    simp only [mul_assoc]
    rw [Assn.pure_mul_le]
    rintro ⟨hargs', hfix, hv', hm', hh'⟩
    refine Assn.le_pure_mul hargs' ?_
    have hpk' : h'.PackedAt a.hp a.cap := hpk.of_fixedEq hfix
    have hscr' : h'.scrSize = dynInitScrSize M k (a.state.flipColor a.hu a.col).n := by
      have hfix_scr : h.scrSize = h'.scrSize :=
        hfix.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [← hfix_scr]; exact hscrA
    have hend' : h'.pScr + h'.scrSize ≤ a.hp + dynInitSpace M k numColors φ (a.state.flipColor a.hu a.col).n := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, -, hpScr, hScrSz, -⟩ := hfix
      rw [← hpScr, ← hScrSz]; exact hendA
    have hws' : a.hp + wsNeed (a.state.flipColor a.hu a.col).n < 2 ^ w := hwsA
    have hgaps : dynRepGaps a.hp a.cap h = dynRepGaps a.hp a.cap h' :=
      (dynRepGaps_of_fixedEq hfix).symm
    have hrep := dynRep_intro (w := w) (M := M) (k := k) (Cpot := Cpot) (φ := φ)
      (wsNeed := wsNeed) (hp := a.hp) (cap := a.cap) (s := a.state.flipColor a.hu a.col)
      (rem := a.remOps - 1) hws' hpk' hscr' hend' hv' hm' hh'
    rw [hb, hgaps, assn_post_repack_upd]
    exact Assn.mul_le_mul_of_le hrep le_rfl

/-- **Contract bridge for `dynQuery` over `dynRep` (`DynMSO2Rep.lean`).**
Turns `dynQueryOpSpec` with constant factor `K` into `dynQuerySpec` of `Dyn/Contract.lean`
whenever:
1. `φ.IsOneFreeVertex`,
2. `∀ n, dynOpsWsBound M k numColors φ n ≤ wsNeed n`, and
3. `K * dynQueryCost M k numColors φ 0 ≤ c₀` (discharged by `dynQueryCost_le_dynMSO2C`).

Since `dynQuery` uses zero scratch and leaves memory untouched, `Assn.list h.pScr …`, the scratch
block, `dynRepGaps`, and the potential credits `Cpot * tdPotential` frame straight through. -/
theorem dynQuery_contract {w M k numColors Cpot c₀ K : ℕ} {prog : Program} {f : ℕ}
    {φ : MSO2Formula numColors} {wsNeed : ℕ → ℕ}
    (hφ : φ.IsOneFreeVertex)
    (hop : Meets w prog f ((dynQueryOpSpec w M k numColors φ).withCost
      fun d _ => K * dynQueryCost M k numColors φ d.s.n))
    (hws : ∀ n, dynOpsWsBound M k numColors φ n ≤ wsNeed n)
    (hc₀ : K * dynQueryCost M k numColors φ 0 ≤ c₀) :
    Meets w prog f (dynQuerySpec k numColors φ c₀ (dynRep w M k Cpot φ wsNeed)) := by
  obtain ⟨body, hproc, ht⟩ := hop
  refine ⟨body, hproc, fun a args => ?_⟩
  unfold dynQuerySpec
  dsimp only
  refine Tri.mono_pre ?_ (fun ρ => le_of_eq (dynRep_pull_pre_eq ⌜ρ = argRegs args⌝ ($ (c₀ : ℤ))))
  refine Tri.exists_pre fun m => Tri.exists_pre fun D => Tri.exists_pre fun h =>
    Tri.exists_pre fun aArr => Tri.exists_pre fun nid => Tri.pure_pre ?_
  rintro ⟨⟨hargs, -, -⟩, ⟨hb, hwsA, hpk, hscrA, hendA, hv, hm, hh⟩⟩
  let d : DynQueryIn numColors := ⟨a.hp, a.handle, h, aArr, a.state, m, D, nid⟩
  let F : Assn :=
    Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
    Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
    dynRepGaps a.hp a.cap h *
    $ ((Cpot * tdPotential (leanDynWidth k) D.toRootedTD : ℕ) : ℤ) *
    Assn.gc
  have hcost_le : K * dynQueryCost M k numColors φ d.s.n ≤ c₀ := hc₀
  have hws_op : d.hp + dynOpsWsBound M k numColors φ d.s.n < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add_left (hws a.state.n) a.hp) hwsA
  refine ((ht d args).frame F).conseq (fun ρ => ?_) (fun o _ => ?_)
  · unfold Spec.withCost dynQueryOpSpec
    dsimp only [d, F]
    exact assn_pre_query ⟨hargs, hφ, hv, hws_op⟩ _ _ _ _ _ _ _ _ (assn_credits_le_mul_gc hcost_le)
  · unfold Spec.withCost dynQueryOpSpec
    dsimp only [d, F]
    rw [mul_assoc, Assn.pure_mul_le]
    rintro ⟨hargs', hle, hholds, hnone⟩
    conv_rhs => rw [mul_assoc]
    refine Assn.le_pure_mul ⟨hargs', hle, hholds, hnone⟩ ?_
    have hrep := dynRep_intro (w := w) (M := M) (k := k) (Cpot := Cpot) (φ := φ) (wsNeed := wsNeed)
      (hp := a.hp) (cap := a.cap) (s := a.state) (rem := a.remOps - 1)
      hwsA hpk hscrA hendA hv hm hh
    rw [hb, assn_post_repack_query]
    exact Assn.mul_le_mul_of_le hrep le_rfl

end ContractBridges

end MinorDecomp.Dyn
