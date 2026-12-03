module

public import MinorDecomp.Dyn.Contract
public import MinorDecomp.Dyn.DynMSO2Rep
public import MinorDecomp.Dyn.DynMSO2Consts
public import MinorDecomp.Dyn.WramDynInitPre
public import MinorDecomp.Dyn.DynMSO2OpsBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contract Bridge for `dynInit` (`dynInit_contract`)

Bridges the verified Word-RAM initialization specification `dynInitOpsSpec`
(`MinorDecomp/Dyn/WramDynInitPre.lean`) with cost `K * dynInitCost …` to the contract
specification `dynInitSpec` (`MinorDecomp/Dyn/Contract.lean`) over the representation
`dynRep w (Mfun k) k Cpot φ (dynWsNeed (Mfun k) k numColors φ)` (`DynMSO2Rep.lean`).

Exports:
1. **Space & cost discharge lemmas** (matching `dynMSO2C g Ktot (k, numColors, φ.encode)`):
   - `dynWsNeed_add_le_dynMSO2C`: proves `dynWsNeed M k numColors φ n + B_M k ≤ c₀ * (n + 1)`
     whenever `dynMSO2KBound M k ≤ g k` and `B_M k ≤ g k`.
   - `dynInitCost_add_pot_le_dynMSO2C`: proves
     `K * dynInitCost … M k numColors φ n + Cpot * (4 * gFun (leanDynWidth k) 1 * (n + 1)) ≤ c₀ * (n + 1)`
     whenever `dynMSO2KBound M k ≤ g k`, `T_M k ≤ g k`, `Kref k ≤ g k`, the constant factors are
     bounded by `Ktot`, and `Cpot ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) ^ 32`.
2. **`dynInit_contract`**: turns `Meets w prog f ((dynInitOpsSpec w Mfun B_M).withCost …)` into
   `Meets w prog f (dynInitSpec w k numColors φ c₀ (dynRep …))`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Space, Initialization-Cost, and Initial-Potential Discharge Lemmas -/

section InitBounds

private theorem dynMSO2Mid_pow_le_dynMSO2C_init (g : ℕ → ℕ) (Ktot : ℕ) (q : ℕ × ℕ × List ℕ)
    {e : ℕ} (he : e ≤ 64) :
    dynMSO2Mid g Ktot q ^ e ≤ dynMSO2C g Ktot q := by
  have hb := sixtyFour_le_dynMSO2Base g Ktot q
  have hle : e ≤ dynMSO2Mid g Ktot q := le_trans he (le_trans hb (dynMSO2Base_le_mid g Ktot q))
  calc dynMSO2Mid g Ktot q ^ e
      ≤ tower2 (q.2.2.length + 13 + 2) (dynMSO2Base g Ktot q) :=
        pow_le_tower2_add_two (by wr_omega) hle
    _ ≤ dynMSO2C g Ktot q := tower2_mono_left (by unfold dynMSO2Height; wr_omega)

/-- `dynWsNeed M k numColors φ n + B_M k ≤ dynMSO2C g Ktot (k, numColors, φ.encode) * (n + 1)`
whenever `dynMSO2KBound M k ≤ g k` and `B_M k ≤ g k`. Discharges the `hS` hypothesis of
`dynInit_contract`. -/
theorem dynWsNeed_add_le_dynMSO2C {g : ℕ → ℕ} {Ktot M k numColors : ℕ} {B_M : ℕ → ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (hBM : B_M k ≤ g k) (φ : MSO2Formula numColors) (n : ℕ) :
    dynWsNeed M k numColors φ n + B_M k ≤
      dynMSO2C g Ktot (k, numColors, φ.encode) * (n + 1) := by
  obtain ⟨hcapF, -, hrefF, -, h5, h6, -, h20, -⟩ := dynMSO2KBound_facts M k
  obtain ⟨hT, -, hG, -, -, -, hH, hW⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  wr_set T := dynMSO2Mid g Ktot (k, numColors, φ.encode)
  have hBM_T : B_M k ≤ T :=
    le_trans hBM (le_trans (by unfold dynMSO2Base; dsimp only; wr_omega) (dynMSO2Base_le_mid g Ktot _))
  have hA : dynInitArraysWords M k numColors φ n ≤ T ^ 4 * (n + 1) :=
    dynInitArraysWords_le_mid (K := Ktot) hg φ n
  have hO : dynOpsWsBound M k numColors φ n ≤ T ^ 4 * (n + 1) :=
    dynOpsWsBound_le_mid (K := Ktot) hg φ n
  have hL : leanHeightLimitLin M k n ≤ T * (n + 1) :=
    le_mid_mul (K := Ktot) hg φ (leanHeightLimitLin_le_factor M k n) h5
  have hC : leanHeightStepCLin M k n ≤ T * (n + 1) :=
    le_mid_mul (K := Ktot) hg φ (leanHeightStepCLin_le_factor M k n) h6
  have hcap : dynCap M k n ≤ T * (n + 1) :=
    le_mid_mul (K := Ktot) hg φ (dynCap_le_factor_mul M k n) hcapF
  have href : refRefineScrWords M k n ≤ T * (n + 1) :=
    le_mid_mul (K := Ktot) hg φ (refRefineScrWords_le_factor M k n) hrefF
  have hS1 : dynInitSpace M k numColors φ n ≤ T ^ 5 * (n + 1) := by
    refine pow_four_add_le_pow_five hT ?_
    unfold dynInitSpace; dsimp only; wr_omega
  have hS2 : dynInitWsExtra M k numColors φ n 0 ≤ T ^ 5 * (n + 1) := by
    refine pow_four_add_le_pow_five hT ?_
    unfold dynInitWsExtra; dsimp only; wr_omega
  have hS3 : refRefineWordBound M k n ≤ T ^ 5 * (n + 1) := by
    refine pow_four_add_le_pow_five hT ?_
    unfold refRefineWordBound
    have hn1 : n + 1 ≤ T * (n + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  have hB5 : B_M k ≤ T ^ 5 * (n + 1) := by
    have h1 : T ≤ T ^ 5 := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 5 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    exact le_trans hBM_T (le_trans h1 (Nat.le_mul_of_pos_right _ (by wr_omega)))
  have h4T5 : 4 * (T ^ 5 * (n + 1)) ≤ T ^ 8 * (n + 1) := by
    have h4T3 : 4 ≤ T ^ 3 := by
      have : T ^ 3 = T * T * T := by ring
      wr_nlinarith
    have hmul : 4 * T ^ 5 ≤ T ^ 8 := by
      rw [show T ^ 8 = T ^ 3 * T ^ 5 by ring]
      exact Nat.mul_le_mul_right _ h4T3
    calc 4 * (T ^ 5 * (n + 1)) = (4 * T ^ 5) * (n + 1) := by ring
      _ ≤ T ^ 8 * (n + 1) := Nat.mul_le_mul_right _ hmul
  have h8 : T ^ 8 * (n + 1) ≤ dynMSO2C g Ktot (k, numColors, φ.encode) * (n + 1) :=
    Nat.mul_le_mul_right _ (dynMSO2Mid_pow_le g Ktot _)
  unfold dynWsNeed
  wr_omega

private lemma findMinTriAux_le (c N a fuel : ℕ) :
    findMinTriAux c N a fuel ≤ a + fuel := by
  induction fuel generalizing a with
  | zero => simp [findMinTriAux]
  | succ fuel ih =>
    unfold findMinTriAux
    split_ifs
    · wr_omega
    · have := ih (a + 1); wr_omega

private lemma heightSeqLen_le (c N : ℕ) : heightSeqLen c N ≤ 1 + N :=
  findMinTriAux_le c N 1 N

private lemma gFun_one_le_mid {g : ℕ → ℕ} {Ktot M k numColors : ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (hM : 1 ≤ M) (φ : MSO2Formula numColors) :
    gFun (leanDynWidth k) 1 ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) := by
  obtain ⟨-, -, -, -, -, -, hsh, -⟩ := dynMSO2KBound_facts M k
  obtain ⟨-, -, hG, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  have h1 : gFun (leanDynWidth k) 1 ≤ gFun (leanDynWidth k) (leanDynWidth k + 1) :=
    gFun_mono (by wr_omega)
  have h2 : gFun (leanDynWidth k) (leanDynWidth k + 1) ≤ dynShrinkThreshFactor M k := by
    unfold dynShrinkThreshFactor
    have : 1 ≤ 36 * M := by wr_omega
    have := Nat.le_mul_of_pos_left (gFun (leanDynWidth k) (leanDynWidth k + 1)) this
    wr_omega
  exact le_trans h1 (le_trans h2 (le_trans hsh hG))

private lemma le_mid_of_le_g {g : ℕ → ℕ} {Ktot k numColors : ℕ} {code : List ℕ} {x : ℕ}
    (hx : x ≤ g k) : x ≤ dynMSO2Mid g Ktot (k, numColors, code) :=
  le_trans hx (le_trans (by unfold dynMSO2Base; dsimp only; wr_omega) (dynMSO2Base_le_mid g Ktot _))

private lemma M_le_mid {g : ℕ → ℕ} {Ktot M k numColors : ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (φ : MSO2Formula numColors) :
    M ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) := by
  obtain ⟨-, -, -, -, -, -, hsh, -⟩ := dynMSO2KBound_facts M k
  obtain ⟨-, -, hG, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  have h1 : M ≤ dynShrinkThreshFactor M k := by
    unfold dynShrinkThreshFactor
    have hg1 : 1 ≤ gFun (leanDynWidth k) (leanDynWidth k + 1) := gFun_pos _ _
    have hmul : 1 * M ≤ 36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) := by
      have : M ≤ 36 * M := by wr_omega
      exact le_trans (by wr_omega) (Nat.le_mul_of_pos_right (36 * M) hg1)
    wr_omega
  exact le_trans h1 (le_trans hsh hG)

private lemma dynWriteHdrScalarsCost_le_mid_pow_five {g : ℕ → ℕ}
    {Ktot M k numColors Kpow Klog Kseq Kpot Ksh : ℕ} {Kref : ℕ → ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (hKref : Kref k ≤ g k)
    (hKpow : Kpow ≤ Ktot) (hKlog : Klog ≤ Ktot) (hKseq : Kseq ≤ Ktot)
    (hKpot : Kpot ≤ Ktot) (hKsh : Ksh ≤ Ktot)
    (φ : MSO2Formula numColors) (n : ℕ) :
    let T := dynMSO2Mid g Ktot (k, numColors, φ.encode)
    let Q := (witnessDTA (dynEllAut k) numColors φ).numStates
    dynWriteHdrScalarsCost Kpow Klog Kseq Kpot Ksh Kref ⟨M, k, numColors, Q, n⟩ ≤
      T ^ 5 * (n + 1) := by
  intro T Q
  obtain ⟨-, -, -, -, -, -, hsh, -, -, hB, hScl, -, -, hcCl, hℓ, -, -⟩ := dynMSO2KBound_facts M k
  obtain ⟨hT64, hKtot, hG, -, -, -, -, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  have hMT : M ≤ T := M_le_mid hg φ
  have hBT : dynBagCap k ≤ T := le_trans hB hG
  have hℓT : dynEllAut k ≤ T := le_trans hℓ hG
  have hcClT : leanSmallClosureC k ≤ T := le_trans hcCl hG
  have hlwT : leanDynWidth k ≤ T := by
    have : leanDynWidth k ≤ dynEllAut k := by unfold dynEllAut; wr_omega
    exact le_trans this hℓT
  have hkT : k ≤ T := by
    have : k ≤ leanDynWidth k := by unfold leanDynWidth; wr_omega
    exact le_trans this hlwT
  have hMclT : clMaxVerts (leanSmallClosureC k) (dynEllAut k) ≤ 3 * T := by
    unfold clMaxVerts; wr_omega
  have hN : leanShrinkThreshLin M k n ≤ T * (n + 1) :=
    le_mid_mul (K := Ktot) hg φ (leanShrinkThreshLin_le_factor M k n) hsh
  have hlogN : Nat.log 2 (leanShrinkThreshLin M k n) ≤ T * (n + 1) :=
    le_trans (Nat.log_le_self 2 _) hN
  have haSeq : heightSeqLen (leanHeightStepCLin M k n) (leanShrinkThreshLin M k n) ≤
      1 + T * (n + 1) :=
    le_trans (heightSeqLen_le _ _) (by wr_omega)
  have hlog1 : Nat.log 2 (M * (leanDynWidth k + 3 + 2 * leanSmallClosureC k)) ≤ 4 * (T * T) := by
    have h1 := Nat.log_le_self 2 (M * (leanDynWidth k + 3 + 2 * leanSmallClosureC k))
    have h2 : M * (leanDynWidth k + 3 + 2 * leanSmallClosureC k) ≤ T * (4 * T) :=
      Nat.mul_le_mul hMT (by wr_omega)
    have h3 : T * (4 * T) = 4 * (T * T) := by ring
    wr_omega
  have hlog2 : Nat.log 2 (2 * (leanDynWidth k + 3 + 2 * leanSmallClosureC k) + 2) ≤ 8 * T := by
    have h1 := Nat.log_le_self 2 (2 * (leanDynWidth k + 3 + 2 * leanSmallClosureC k) + 2)
    wr_omega
  have hKrefT : Kref k ≤ T := le_mid_of_le_g hKref
  have hT2 : 64 * T ≤ T * T := Nat.mul_le_mul_right T hT64
  have hT3 : 64 * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ hT64
  have hT4 : 64 * (T * (T * T)) ≤ T * (T * (T * T)) := Nat.mul_le_mul_right _ hT64
  have hT5 : 64 * (T * (T * (T * T))) ≤ T * (T * (T * (T * T))) := Nat.mul_le_mul_right _ hT64
  have hT2n : T * T ≤ T * T * (n + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hT3n : T * (T * T) ≤ T * (T * T) * (n + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hTn : T ≤ T * (n + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hMcl2 : clMaxVerts (leanSmallClosureC k) (dynEllAut k) *
      clMaxVerts (leanSmallClosureC k) (dynEllAut k) ≤ 9 * (T * T) := by
    have := Nat.mul_le_mul hMclT hMclT
    have : 3 * T * (3 * T) = 9 * (T * T) := by ring
    wr_omega
  unfold dynWriteHdrScalarsCost
  dsimp only
  have hp1 : Kpow * ((leanDynWidth k + 1) +
      (heightSeqLen (leanHeightStepCLin M k n) (leanShrinkThreshLin M k n) + 1) +
      clMaxVerts (leanSmallClosureC k) (dynEllAut k) *
        clMaxVerts (leanSmallClosureC k) (dynEllAut k) +
      dynBagCap k + (dynBagCap k + 3) + 5) ≤ 16 * (T * (T * T)) * (n + 1) := by
    have hinner : (leanDynWidth k + 1) +
        (heightSeqLen (leanHeightStepCLin M k n) (leanShrinkThreshLin M k n) + 1) +
        clMaxVerts (leanSmallClosureC k) (dynEllAut k) *
          clMaxVerts (leanSmallClosureC k) (dynEllAut k) +
        dynBagCap k + (dynBagCap k + 3) + 5 ≤ 16 * (T * T) * (n + 1) := by
      have : T * (n + 1) ≤ T * T * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (Nat.le_mul_self T)
      have : 16 * (T * T) * (n + 1) = 16 * (T * T * (n + 1)) := by ring
      wr_omega
    calc Kpow * _ ≤ T * (16 * (T * T) * (n + 1)) := Nat.mul_le_mul (le_trans hKpow hKtot) hinner
      _ = 16 * (T * (T * T)) * (n + 1) := by ring
  have hp2 : Klog * (Nat.log 2 (leanShrinkThreshLin M k n) + 1) ≤ 2 * (T * T) * (n + 1) := by
    have hinner : Nat.log 2 (leanShrinkThreshLin M k n) + 1 ≤ 2 * T * (n + 1) := by
      have : 2 * T * (n + 1) = 2 * (T * (n + 1)) := by ring
      wr_omega
    calc Klog * _ ≤ T * (2 * T * (n + 1)) := Nat.mul_le_mul (le_trans hKlog hKtot) hinner
      _ = 2 * (T * T) * (n + 1) := by ring
  have hp3 : Kseq * (heightSeqLen (leanHeightStepCLin M k n) (leanShrinkThreshLin M k n) + 1) ≤
      2 * (T * T) * (n + 1) := by
    have hinner : heightSeqLen (leanHeightStepCLin M k n) (leanShrinkThreshLin M k n) + 1 ≤
        2 * T * (n + 1) := by
      have : 2 * T * (n + 1) = 2 * (T * (n + 1)) := by ring
      wr_omega
    calc Kseq * _ ≤ T * (2 * T * (n + 1)) := Nat.mul_le_mul (le_trans hKseq hKtot) hinner
      _ = 2 * (T * T) * (n + 1) := by ring
  have hp4 : Kpot * (leanDynWidth k + k +
      Nat.log 2 (M * (leanDynWidth k + 3 + 2 * leanSmallClosureC k)) +
      Nat.log 2 (2 * (leanDynWidth k + 3 + 2 * leanSmallClosureC k) + 2) + 10) ≤
      6 * (T * (T * T)) * (n + 1) := by
    have hinner : leanDynWidth k + k +
        Nat.log 2 (M * (leanDynWidth k + 3 + 2 * leanSmallClosureC k)) +
        Nat.log 2 (2 * (leanDynWidth k + 3 + 2 * leanSmallClosureC k) + 2) + 10 ≤
        6 * (T * T) * (n + 1) := by
      have : 6 * (T * T) * (n + 1) = 6 * (T * T * (n + 1)) := by ring
      wr_omega
    calc Kpot * _ ≤ T * (6 * (T * T) * (n + 1)) := Nat.mul_le_mul (le_trans hKpot hKtot) hinner
      _ = 6 * (T * (T * T)) * (n + 1) := by ring
  have hp5 : Ksh + Kref k + 400 ≤ 2 * (T * T) * (n + 1) := by
    have hKshT : Ksh ≤ T := le_trans hKsh hKtot
    have : 2 * (T * T) * (n + 1) = 2 * (T * T * (n + 1)) := by ring
    wr_omega
  have hfin : 16 * (T * (T * T)) * (n + 1) + 2 * (T * T) * (n + 1) + 2 * (T * T) * (n + 1) +
      6 * (T * (T * T)) * (n + 1) + 2 * (T * T) * (n + 1) ≤ T ^ 5 * (n + 1) := by
    have hcoef : 22 * (T * (T * T)) + 6 * (T * T) ≤ T ^ 5 := by
      have hT5eq : T ^ 5 = T * (T * (T * (T * T))) := by ring
      wr_omega
    calc 16 * (T * (T * T)) * (n + 1) + 2 * (T * T) * (n + 1) + 2 * (T * T) * (n + 1) +
          6 * (T * (T * T)) * (n + 1) + 2 * (T * T) * (n + 1)
        = (22 * (T * (T * T)) + 6 * (T * T)) * (n + 1) := by ring
      _ ≤ T ^ 5 * (n + 1) := Nat.mul_le_mul_right (n + 1) hcoef
  wr_omega

/-- Bounds `dynDelEdgeWorkFactor k numColors φ` by `7 * T ^ 8` for `T = dynMSO2Mid g Ktot …`
(used to bound both `clEvalCost` and `witEvalCost` inside `dynInitCost`). -/
private lemma clAndWitEval_le_mid_pow_nine {g : ℕ → ℕ} {Ktot M k numColors : ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (φ : MSO2Formula numColors) :
    let T := dynMSO2Mid g Ktot (k, numColors, φ.encode)
    let ell := dynEllAut k
    let cCl := leanSmallClosureC k
    let Q := (witnessDTA ell numColors φ).numStates
    clEvalCost cCl ell + ell + 2 ≤ T ^ 9 ∧ witEvalCost ell Q + ell + 2 ≤ T ^ 9 := by
  intro T ell cCl Q
  obtain ⟨-, -, -, -, -, -, -, -, -, hB, hScl, hP, -, hcCl, hℓ, -, -⟩ := dynMSO2KBound_facts M k
  obtain ⟨hT64, -, hG, hQ, -, -, -, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  have hℓT : ell ≤ T := le_trans hℓ hG
  have hBT : dynBagCap k ≤ T := le_trans hB hG
  have hPT : localColCount ell ≤ T := le_trans hP hG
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
  have hT9 : 64 * (T * (T * (T * (T * (T * (T * (T * T))))))) ≤
      T * (T * (T * (T * (T * (T * (T * (T * T))))))) := Nat.mul_le_mul_right _ hT64
  have hT9eq : T ^ 9 = T * (T * (T * (T * (T * (T * (T * (T * T))))))) := by ring
  constructor
  · -- Closure evaluation bound `≤ T ^ 9`
    wr_set Mv := clMaxVerts cCl ell
    wr_set S := clMaxStates cCl ell
    have hSclT : dynScl k ≤ T := le_trans hScl hG
    have hST : S ≤ T := by
      have h1 : S ≤ dynScl k := by
        unfold dynScl clStateRowWords
        have := Nat.le_mul_of_pos_right S (clEntryWords_pos cCl ell)
        change S ≤ 1 + S * clEntryWords cCl ell; wr_omega
      exact le_trans h1 hSclT
    have hMvT : Mv ≤ T := by
      have h1 : Mv ≤ clEntryWords cCl ell := by unfold clEntryWords; dsimp only; wr_omega
      have h2 : clEntryWords cCl ell ≤ dynScl k := by
        unfold dynScl clStateRowWords
        have := Nat.le_mul_of_pos_left (clEntryWords cCl ell) (clMaxStates_pos cCl ell)
        change clEntryWords cCl ell ≤ 1 + clMaxStates cCl ell * clEntryWords cCl ell; wr_omega
      exact le_trans h1 (le_trans h2 hSclT)
    have h2pow_le_S : 2 ^ (Mv ^ 2) ≤ S := by
      unfold S clMaxStates; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos cCl)
    have h2MvT : 2 ^ Mv ≤ T := by
      have h1 : Mv ≤ Mv ^ 2 := by rw [sq]; exact Nat.le_mul_self Mv
      exact le_trans (Nat.pow_le_pow_right (by decide) h1) (le_trans h2pow_le_S hST)
    have hcpowT : (cCl + 1) ^ cCl ≤ T := by
      have h1 : cCl + 1 ≤ 2 ^ (cCl + 1) := le_of_lt Nat.lt_two_pow_self
      have h2 : (cCl + 1) ^ cCl ≤ (2 ^ (cCl + 1)) ^ cCl := Nat.pow_le_pow_left h1 cCl
      rw [← Nat.pow_mul] at h2
      have h3 : (cCl + 1) * cCl ≤ Mv ^ 2 := by
        rw [sq]; unfold Mv clMaxVerts; exact Nat.mul_le_mul (by wr_omega) (by wr_omega)
      exact le_trans h2 (le_trans (Nat.pow_le_pow_right (by decide) h3) (le_trans h2pow_le_S hST))
    have hM2 : Mv * Mv ≤ T * T := Nat.mul_le_mul hMvT hMvT
    have hM3 : Mv * Mv * Mv ≤ T * (T * T) := by
      have := Nat.mul_le_mul hM2 hMvT; rw [show T * T * T = T * (T * T) by ring] at this; exact this
    have hiso : clFixBndIsoCost cCl ell Mv ≤ 2 * (T * (T * T)) := by
      unfold clFixBndIsoCost
      change (cCl + 1) ^ cCl * (Mv * Mv + 1) + Mv * (Mv + Mv + 1) + 1 ≤ 2 * (T * (T * T))
      have ha : (cCl + 1) ^ cCl * (Mv * Mv + 1) ≤ T * (T * T + 1) :=
        Nat.mul_le_mul hcpowT (by wr_omega)
      have hb : Mv * (Mv + Mv + 1) ≤ T * (T + T + 1) := Nat.mul_le_mul hMvT (by wr_omega)
      have he1 : T * (T * T + 1) = T * (T * T) + T := by ring
      have he2 : T * (T + T + 1) = 2 * (T * T) + T := by ring
      wr_omega
    have henum : clEnumSubsetsCost cCl ell ≤ 4 * (T * (T * (T * (T * T)))) := by
      unfold clEnumSubsetsCost
      change 2 ^ Mv * ((S + 1) * clFixBndIsoCost cCl ell Mv + Mv * Mv * Mv + 1) + 1 ≤ _
      have ha : (S + 1) * clFixBndIsoCost cCl ell Mv ≤ (T + 1) * (2 * (T * (T * T))) :=
        Nat.mul_le_mul (by wr_omega) hiso
      have hb : (T + 1) * (2 * (T * (T * T))) = 2 * (T * (T * (T * T))) + 2 * (T * (T * T)) := by ring
      have hc : (S + 1) * clFixBndIsoCost cCl ell Mv + Mv * Mv * Mv + 1 ≤
          3 * (T * (T * (T * T))) := by wr_omega
      have hd : 2 ^ Mv * ((S + 1) * clFixBndIsoCost cCl ell Mv + Mv * Mv * Mv + 1) ≤
          T * (3 * (T * (T * (T * T)))) := Nat.mul_le_mul h2MvT hc
      have he : T * (3 * (T * (T * (T * T)))) = 3 * (T * (T * (T * (T * T)))) := by ring
      wr_omega
    have hzloop : clTransZLoopCost cCl ell S ≤ 5 * (T * (T * (T * (T * (T * T))))) := by
      unfold clTransZLoopCost
      change S * (clEnumSubsetsCost cCl ell + Mv * Mv * Mv + 1) + 1 ≤ _
      have ha' : clEnumSubsetsCost cCl ell + Mv * Mv * Mv + 1 ≤
          4 * (T * (T * (T * (T * T)))) + T * (T * T) + 1 := by wr_omega
      have hb : S * (clEnumSubsetsCost cCl ell + Mv * Mv * Mv + 1) ≤
          T * (4 * (T * (T * (T * (T * T)))) + T * (T * T) + 1) := Nat.mul_le_mul hST ha'
      have hc : T * (4 * (T * (T * (T * (T * T)))) + T * (T * T) + 1) =
          4 * (T * (T * (T * (T * (T * T))))) + T * (T * (T * T)) + T := by ring
      wr_omega
    have hcl : clEvalCost cCl ell ≤ 7 * (T * (T * (T * (T * (T * (T * T)))))) := by
      unfold clEvalCost
      change (S + 1) * (clTransZLoopCost cCl ell S + Mv * (Mv + 1) + 1) ≤ _
      have ha : Mv * (Mv + 1) ≤ T * (T + 1) := Nat.mul_le_mul hMvT (by wr_omega)
      have ha' : T * (T + 1) = T * T + T := by ring
      have hb : clTransZLoopCost cCl ell S + Mv * (Mv + 1) + 1 ≤
          6 * (T * (T * (T * (T * (T * T))))) := by wr_omega
      have hc : (S + 1) * (clTransZLoopCost cCl ell S + Mv * (Mv + 1) + 1) ≤
          (T + 1) * (6 * (T * (T * (T * (T * (T * T)))))) := Nat.mul_le_mul (by wr_omega) hb
      have hd : (T + 1) * (6 * (T * (T * (T * (T * (T * T)))))) =
          6 * (T * (T * (T * (T * (T * (T * T)))))) + 6 * (T * (T * (T * (T * (T * T))))) := by ring
      wr_omega
    have h8le9 : 8 * (T * (T * (T * (T * (T * (T * T)))))) ≤ T ^ 9 := by
      have : T * (T * (T * (T * (T * (T * (T * T)))))) ≤ T ^ 9 := by rw [hT9eq]; wr_omega
      wr_omega
    wr_omega
  · -- Witness evaluation bound `≤ T ^ 9`
    unfold witEvalCost witOnePiCost
    dsimp only
    change localColCount ell *
        (80 * dynBagCap k * (dynBagCap k + dynBagCap k * dynBagCap k) +
          700 * dynBagCap k * dynBagCap k + 1800 * dynBagCap k + 500 * Q + 2000 + 200) +
        100 * (localColCount ell * Q) + 100 * localColCount ell + 80 * dynBagCap k + 500 +
        ell + 2 ≤ T ^ 9
    generalize localColCount ell = P at *
    generalize dynBagCap k = B at *
    have hQT : Q ≤ T := hQ
    have h1 : 80 * B * (B + B * B) + 700 * B * B + 1800 * B + 500 * Q + 2000 + 200 ≤
        100 * (T * (T * T)) := by
      have hBB : B * B ≤ T * T := Nat.mul_le_mul hBT hBT
      have hB3 : 80 * B * (B + B * B) ≤ 80 * T * (T + T * T) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 80 hBT) (Nat.add_le_add hBT hBB)
      have hB4 : 700 * B * B ≤ 700 * T * T := by
        rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 700 hBB
      have hexp : 80 * T * (T + T * T) = 80 * (T * T) + 80 * (T * (T * T)) := by ring
      have hexp2 : 700 * T * T = 700 * (T * T) := by ring
      wr_omega
    have hmain : P * (80 * B * (B + B * B) + 700 * B * B + 1800 * B + 500 * Q + 2000 + 200) ≤
        100 * (T * (T * (T * T))) := by
      calc P * _ ≤ T * (100 * (T * (T * T))) := Nat.mul_le_mul hPT h1
        _ = 100 * (T * (T * (T * T))) := by ring
    have hPQ : P * Q ≤ T * T := Nat.mul_le_mul hPT hQT
    have hrest : 100 * (P * Q) + 100 * P + 80 * B + 500 + ell + 2 ≤ T * (T * (T * T)) := by
      have : 100 * (P * Q) ≤ 100 * (T * T) := Nat.mul_le_mul_left 100 hPQ
      wr_omega
    have hT5_le_T9 : 2 * (T * (T * (T * (T * T)))) ≤ T ^ 9 := by
      rw [hT9eq]; wr_omega
    calc P * (80 * B * (B + B * B) + 700 * B * B + 1800 * B + 500 * Q + 2000 + 200) +
          100 * (P * Q) + 100 * P + 80 * B + 500 + ell + 2
        = P * (80 * B * (B + B * B) + 700 * B * B + 1800 * B + 500 * Q + 2000 + 200) +
          (100 * (P * Q) + 100 * P + 80 * B + 500 + ell + 2) := by wr_omega
      _ ≤ 100 * (T * (T * (T * T))) + T * (T * (T * T)) := Nat.add_le_add hmain hrest
      _ ≤ 2 * (64 * (T * (T * (T * T)))) := by wr_omega
      _ ≤ 2 * (T * (T * (T * (T * T)))) := Nat.mul_le_mul_left 2 hT5
      _ ≤ T ^ 9 := hT5_le_T9

/-- Discharges the `hcost` hypothesis of `dynInit_contract` directly from `dynMSO2C g Ktot`
for any `Cpot ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) ^ 32`. -/
theorem dynInitCost_add_pot_le_dynMSO2C {g T_M Tfill Tcopy Kref : ℕ → ℕ}
    {Ktot K A M k numColors Cpot Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit : ℕ}
    (hM : 1 ≤ M)
    (hg : dynMSO2KBound M k ≤ g k) (hTM : T_M k ≤ g k) (hKref : Kref k ≤ g k)
    (hfill : ∀ x, Tfill x ≤ A * (x + 1)) (hcopy : ∀ x, Tcopy x ≤ A * (x + 1))
    (hA : A ≤ Ktot) (hK : K ≤ Ktot)
    (hKpow : Kpow ≤ Ktot) (hKlog : Klog ≤ Ktot) (hKseq : Kseq ≤ Ktot)
    (hKpot : Kpot ≤ Ktot) (hKsh : Ksh ≤ Ktot) (hKtree : Ktree ≤ Ktot)
    (hKstats : Kstats ≤ Ktot) (hKcl : Kcl ≤ Ktot) (hKwit : Kwit ≤ Ktot)
    (φ : MSO2Formula numColors)
    (hCpot : Cpot ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) ^ 32) (n : ℕ) :
    K * dynInitCost T_M Tfill Tcopy Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit Kref
        M k numColors φ n +
      Cpot * (4 * gFun (leanDynWidth k) 1 * (n + 1)) ≤
      dynMSO2C g Ktot (k, numColors, φ.encode) * (n + 1) := by
  obtain ⟨hcapF, -, -, -, -, -, -, -, -, hB, -, -, -, -, -, -, -⟩ := dynMSO2KBound_facts M k
  obtain ⟨hT64, hKtot, hG, hQ, hσ, -, -, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  have hTM_T : T_M k ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) := le_mid_of_le_g hTM
  have hncT : numColors ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) :=
    le_trans (by unfold dynMSO2Base; dsimp only; wr_omega) (dynMSO2Base_le_mid g Ktot _)
  have hBT : dynBagCap k ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) := le_trans hB hG
  have hcomp : compileWitTimeNeed Tfill Tcopy (dynEllAut k) numColors φ ≤
      dynMSO2Mid g Ktot (k, numColors, φ.encode) :=
    le_trans (compileWitTimeNeed_le hfill hcopy (dynEllAut k) numColors φ)
      (tower2_mono_right (dynFormulaBase_le_dynMSO2Base hg hA φ))
  have hhdr : dynWriteHdrScalarsCost Kpow Klog Kseq Kpot Ksh Kref
      ⟨M, k, numColors, (witnessDTA (dynEllAut k) numColors φ).numStates, n⟩ ≤
      dynMSO2Mid g Ktot (k, numColors, φ.encode) ^ 5 * (n + 1) :=
    dynWriteHdrScalarsCost_le_mid_pow_five hg hKref hKpow hKlog hKseq hKpot hKsh φ n
  have hcap : dynCap M k n ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) * (n + 1) :=
    le_mid_mul (K := Ktot) hg φ (dynCap_le_factor_mul M k n) hcapF
  have ⟨hclE, hwitE⟩ := clAndWitEval_le_mid_pow_nine (Ktot := Ktot) hg φ
  have hg1 : gFun (leanDynWidth k) 1 ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) :=
    gFun_one_le_mid hg hM φ
  have hT34_le : dynMSO2Mid g Ktot (k, numColors, φ.encode) ^ 34 ≤
      dynMSO2C g Ktot (k, numColors, φ.encode) :=
    dynMSO2Mid_pow_le_dynMSO2C_init g Ktot _ (by wr_omega)
  obtain ⟨T, hTeq⟩ : ∃ T, T = dynMSO2Mid g Ktot (k, numColors, φ.encode) := ⟨_, rfl⟩
  rw [← hTeq] at hT64 hKtot hG hQ hσ hTM_T hncT hBT hcomp hhdr hcap hclE hwitE hg1 hT34_le hCpot
  have hT_pos : 1 ≤ T := by wr_omega
  have hTpow : ∀ a b, a ≤ b → T ^ a ≤ T ^ b := fun _ _ hab => Nat.pow_le_pow_right hT_pos hab
  have hT1_10 : T ≤ T ^ 10 :=
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := hTpow 1 10 (by wr_omega)
  have hT5_10 : T ^ 5 ≤ T ^ 10 := hTpow 5 10 (by wr_omega)
  have h64_T : ∀ e, 64 * T ^ e ≤ T ^ (e + 1) := fun e => by
    rw [pow_succ, Nat.mul_comm (T ^ e) T]; exact Nat.mul_le_mul_right _ hT64
  have h12 : 64 * T ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right T hT64
  have h23 : 64 * T ^ 2 ≤ T ^ 3 := h64_T 2
  have h34 : 64 * T ^ 3 ≤ T ^ 4 := h64_T 3
  have hp1 : Kpow * (numColors + dynBagCap k + 2) + 220 ≤ T ^ 10 * (n + 1) := by
    have ha : Kpow * (numColors + dynBagCap k + 2) ≤ T * (3 * T) :=
      Nat.mul_le_mul (le_trans hKpow hKtot) (by wr_omega)
    have hb : T * (3 * T) = 3 * T ^ 2 := by ring
    have hc : 3 * T ^ 2 + 220 ≤ T ^ 10 := by
      have h310 := hTpow 3 10 (by wr_omega)
      wr_omega
    exact le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
  have hp2 : Kpow * (2 * dynBagCap k + numColors + 3) +
      17 * (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
        (witnessDTA (dynEllAut k) numColors φ).numStates *
        (witnessDTA (dynEllAut k) numColors φ).numStates) + 250 ≤ T ^ 10 * (n + 1) := by
    have ha : Kpow * (2 * dynBagCap k + numColors + 3) ≤ T * (4 * T) :=
      Nat.mul_le_mul (le_trans hKpow hKtot) (by wr_omega)
    have hb : T * (4 * T) = 4 * T ^ 2 := by ring
    have hσQ : treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
        (witnessDTA (dynEllAut k) numColors φ).numStates *
        (witnessDTA (dynEllAut k) numColors φ).numStates ≤ 2 * T ^ 3 := by
      have h1 : treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 ≤ T * 2 :=
        Nat.mul_le_mul_right 2 hσ
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul h1 hQ) hQ
      have : T * 2 * T * T = 2 * T ^ 3 := by ring
      wr_omega
    have hc : 4 * T ^ 2 + 17 * (2 * T ^ 3) + 250 ≤ T ^ 10 := by
      have h410 := hTpow 4 10 (by wr_omega)
      wr_omega
    exact le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
  have hp3 : Ktree * (dynCap M k n * dynBagCap k + n + 1) + Kstats * (dynCap M k n + 1) +
      54 * dynCap M k n + 250 ≤ T ^ 10 * (n + 1) := by
    have hcb : dynCap M k n * dynBagCap k ≤ T ^ 2 * (n + 1) := by
      calc dynCap M k n * dynBagCap k ≤ (T * (n + 1)) * T := Nat.mul_le_mul hcap hBT
        _ = T ^ 2 * (n + 1) := by ring
    have ha : Ktree * (dynCap M k n * dynBagCap k + n + 1) ≤ 2 * T ^ 3 * (n + 1) := by
      have h1 : dynCap M k n * dynBagCap k + n + 1 ≤ 2 * T ^ 2 * (n + 1) := by
        have : n + 1 ≤ T ^ 2 * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.pow_pos hT_pos)
        have : 2 * T ^ 2 * (n + 1) = 2 * (T ^ 2 * (n + 1)) := by ring
        wr_omega
      calc Ktree * _ ≤ T * (2 * T ^ 2 * (n + 1)) := Nat.mul_le_mul (le_trans hKtree hKtot) h1
        _ = 2 * T ^ 3 * (n + 1) := by ring
    have hb : Kstats * (dynCap M k n + 1) ≤ 2 * T ^ 2 * (n + 1) := by
      have h1 : dynCap M k n + 1 ≤ 2 * T * (n + 1) := by
        have : 1 ≤ T * (n + 1) := Nat.mul_pos hT_pos (by wr_omega)
        have : 2 * T * (n + 1) = 2 * (T * (n + 1)) := by ring
        wr_omega
      calc Kstats * _ ≤ T * (2 * T * (n + 1)) := Nat.mul_le_mul (le_trans hKstats hKtot) h1
        _ = 2 * T ^ 2 * (n + 1) := by ring
    have h54 : 54 * dynCap M k n ≤ 54 * T * (n + 1) := by
      calc 54 * dynCap M k n ≤ 54 * (T * (n + 1)) := Nat.mul_le_mul_left 54 hcap
        _ = 54 * T * (n + 1) := by ring
    have h250 : 250 ≤ T ^ 2 * (n + 1) :=
      le_trans (by wr_omega) (Nat.le_mul_of_pos_right (T ^ 2) (by wr_omega))
    have hcoef : 2 * T ^ 3 + 3 * T ^ 2 + 54 * T ≤ T ^ 10 := by
      have h410 := hTpow 4 10 (by wr_omega)
      wr_omega
    have hsum : 2 * T ^ 3 * (n + 1) + 2 * T ^ 2 * (n + 1) + 54 * T * (n + 1) + T ^ 2 * (n + 1) =
        (2 * T ^ 3 + 3 * T ^ 2 + 54 * T) * (n + 1) := by ring
    have := Nat.mul_le_mul_right (n + 1) hcoef
    wr_omega
  have hp4 : 45 * max n 1 +
      Kcl * (max n 1 * (clEvalCost (leanSmallClosureC k) (dynEllAut k) + dynEllAut k + 2) + 1) +
      Kwit * (max n 1 * (witEvalCost (dynEllAut k)
        (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 2) + 1) + 250 ≤
      5 * T ^ 10 * (n + 1) := by
    have hm_le : max n 1 ≤ n + 1 := by wr_omega
    have hcl_m : Kcl * (max n 1 * (clEvalCost (leanSmallClosureC k) (dynEllAut k) + dynEllAut k + 2) + 1) ≤
        2 * T ^ 10 * (n + 1) := by
      have h1 : max n 1 * (clEvalCost (leanSmallClosureC k) (dynEllAut k) + dynEllAut k + 2) + 1 ≤
          2 * T ^ 9 * (n + 1) := by
        have hmul : max n 1 * (clEvalCost (leanSmallClosureC k) (dynEllAut k) + dynEllAut k + 2) ≤
            (n + 1) * T ^ 9 := Nat.mul_le_mul hm_le hclE
        have hpos : 1 ≤ T ^ 9 * (n + 1) := Nat.mul_pos (Nat.pow_pos hT_pos) (by wr_omega)
        have : (n + 1) * T ^ 9 = T ^ 9 * (n + 1) := by ring
        have : 2 * T ^ 9 * (n + 1) = 2 * (T ^ 9 * (n + 1)) := by ring
        wr_omega
      calc Kcl * _ ≤ T * (2 * T ^ 9 * (n + 1)) := Nat.mul_le_mul (le_trans hKcl hKtot) h1
        _ = 2 * T ^ 10 * (n + 1) := by ring
    have hwit_m : Kwit * (max n 1 * (witEvalCost (dynEllAut k)
        (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 2) + 1) ≤
        2 * T ^ 10 * (n + 1) := by
      have h1 : max n 1 * (witEvalCost (dynEllAut k)
          (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 2) + 1 ≤
          2 * T ^ 9 * (n + 1) := by
        have hmul := Nat.mul_le_mul hm_le hwitE
        have hpos : 1 ≤ T ^ 9 * (n + 1) := Nat.mul_pos (Nat.pow_pos hT_pos) (by wr_omega)
        have : (n + 1) * T ^ 9 = T ^ 9 * (n + 1) := by ring
        have : 2 * T ^ 9 * (n + 1) = 2 * (T ^ 9 * (n + 1)) := by ring
        wr_omega
      calc Kwit * _ ≤ T * (2 * T ^ 9 * (n + 1)) := Nat.mul_le_mul (le_trans hKwit hKtot) h1
        _ = 2 * T ^ 10 * (n + 1) := by ring
    have h45 : 45 * max n 1 + 250 ≤ T ^ 10 * (n + 1) := by
      have : 45 * max n 1 + 250 ≤ 295 * (n + 1) := by wr_omega
      have h295 : 295 ≤ T ^ 10 := by
        have := hTpow 2 10 (by wr_omega); wr_omega
      exact le_trans this (Nat.mul_le_mul_right (n + 1) h295)
    have hsum : 5 * T ^ 10 * (n + 1) =
        T ^ 10 * (n + 1) + 2 * T ^ 10 * (n + 1) + 2 * T ^ 10 * (n + 1) := by ring
    wr_omega
  have hinit_le : dynInitCost T_M Tfill Tcopy Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit Kref
      M k numColors φ n ≤ 12 * T ^ 10 * (n + 1) := by
    unfold dynInitCost
    dsimp only
    have hTM_10 : T_M k ≤ T ^ 10 * (n + 1) :=
      le_trans hTM_T (le_trans hT1_10 (Nat.le_mul_of_pos_right _ (by wr_omega)))
    have hcomp_10 : compileWitTimeNeed Tfill Tcopy (dynEllAut k) numColors φ ≤ T ^ 10 * (n + 1) :=
      le_trans hcomp (le_trans hT1_10 (Nat.le_mul_of_pos_right _ (by wr_omega)))
    have hhdr_10 : dynWriteHdrScalarsCost Kpow Klog Kseq Kpot Ksh Kref
        ⟨M, k, numColors, (witnessDTA (dynEllAut k) numColors φ).numStates, n⟩ ≤
        T ^ 10 * (n + 1) :=
      le_trans hhdr (Nat.mul_le_mul_right (n + 1) hT5_10)
    have hcst : 140 + 320 ≤ T ^ 10 * (n + 1) := by
      have := hTpow 2 10 (by wr_omega)
      exact le_trans (by wr_omega) (Nat.le_mul_of_pos_right (T ^ 10) (by wr_omega))
    have h12 : 12 * T ^ 10 * (n + 1) =
        T ^ 10 * (n + 1) + T ^ 10 * (n + 1) + T ^ 10 * (n + 1) + T ^ 10 * (n + 1) +
        T ^ 10 * (n + 1) + T ^ 10 * (n + 1) + T ^ 10 * (n + 1) + 5 * T ^ 10 * (n + 1) := by ring
    wr_omega
  have hKinit : K * dynInitCost T_M Tfill Tcopy Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit Kref
      M k numColors φ n ≤ 12 * T ^ 11 * (n + 1) := by
    calc K * _ ≤ T * (12 * T ^ 10 * (n + 1)) := Nat.mul_le_mul (le_trans hK hKtot) hinit_le
      _ = 12 * T ^ 11 * (n + 1) := by ring
  have hpot : Cpot * (4 * gFun (leanDynWidth k) 1 * (n + 1)) ≤ 4 * T ^ 33 * (n + 1) := by
    have h1 : 4 * gFun (leanDynWidth k) 1 * (n + 1) ≤ 4 * T * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left 4 hg1)
    calc Cpot * _ ≤ T ^ 32 * (4 * T * (n + 1)) := Nat.mul_le_mul hCpot h1
      _ = 4 * T ^ 33 * (n + 1) := by ring
  have hcomb : 12 * T ^ 11 + 4 * T ^ 33 ≤ T ^ 34 := by
    have h11_33 := hTpow 11 33 (by wr_omega)
    have h33_34 : 64 * T ^ 33 ≤ T ^ 34 := h64_T 33
    wr_omega
  have hfinal : 12 * T ^ 11 * (n + 1) + 4 * T ^ 33 * (n + 1) ≤
      dynMSO2C g Ktot (k, numColors, φ.encode) * (n + 1) := by
    calc 12 * T ^ 11 * (n + 1) + 4 * T ^ 33 * (n + 1)
        = (12 * T ^ 11 + 4 * T ^ 33) * (n + 1) := by ring
      _ ≤ T ^ 34 * (n + 1) := Nat.mul_le_mul_right (n + 1) hcomb
      _ ≤ dynMSO2C g Ktot (k, numColors, φ.encode) * (n + 1) :=
          Nat.mul_le_mul_right (n + 1) hT34_le
  wr_omega

end InitBounds

/-! ## Section 2: Contract Bridge Theorem (`dynInit_contract`) -/

section DynInitBridge

private lemma init_credits_split {a b c : ℕ} (h : a + b ≤ c) :
    $ (c : ℤ) ≤ $ (a : ℤ) * $ (b : ℤ) * Assn.gc := by
  have h1 : $ (c : ℤ) ≤ $ ((a + b : ℕ) : ℤ) * Assn.gc := by
    rw [Assn.credits_sub (c : ℤ) ((a + b : ℕ) : ℤ)]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by
      have hZ := Nat.cast_le (α := ℤ).mpr h
      wr_linarith))
  rw [Nat.cast_add, Assn.credits_add] at h1
  exact h1

private lemma init_pre_rearr {P : Prop} (hP : P) (R L F C₁ C₂ C₃ : Assn)
    (hC : C₁ ≤ C₂ * C₃ * Assn.gc) :
    R * (L * F * C₁) ≤ (R * ((⌜P⌝ * L * F) * C₂) * C₃) * Assn.gc := by
  have hp : (⌜P⌝ : Assn) = 1 := by rw [iff_true_intro hP, Assn.pure_true]
  rw [hp, one_mul]
  calc R * (L * F * C₁)
      ≤ R * (L * F * (C₂ * C₃ * Assn.gc)) :=
        Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl hC)
    _ = (R * (L * F * C₂) * C₃) * Assn.gc := by ac_rfl

private lemma init_post_rearr (L Hp Core S₁ S₂ G Fr Pot Rep : Assn)
    (hrep : Core * S₁ * S₂ * G * Pot ≤ Rep) :
    L * Hp * Core * S₁ * S₂ * G * Fr * Pot ≤ (L * Hp * Rep * Fr) * Assn.gc := by
  calc L * Hp * Core * S₁ * S₂ * G * Fr * Pot
      = L * Hp * (Core * S₁ * S₂ * G * Pot) * Fr := by ac_rfl
    _ ≤ L * Hp * Rep * Fr :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hrep) le_rfl
    _ ≤ (L * Hp * Rep * Fr) * Assn.gc := Assn.le_mul_gc _

/-- **Contract bridge for `dynInit` over `dynRep` (`DynMSO2Rep.lean`).**
Turns `dynInitOpsSpec` with constant factor `K` and cost `dynInitCost` into `dynInitSpec` of
`Dyn/Contract.lean` whenever:
1. `1 ≤ Mfun k`,
2. `∀ n, dynWsNeed (Mfun k) k numColors φ n + B_M k ≤ c₀ * (n + 1)`
   (discharged by `dynWsNeed_add_le_dynMSO2C`), and
3. `∀ n, K * dynInitCost … (Mfun k) k numColors φ n + Cpot * (4 * gFun (leanDynWidth k) 1 * (n + 1)) ≤ c₀ * (n + 1)`
   (discharged by `dynInitCost_add_pot_le_dynMSO2C`). -/
theorem dynInit_contract {w k numColors Cpot c₀ K : ℕ} {prog : Program} {f : ℕ}
    {Mfun B_M T_M Tfill Tcopy : ℕ → ℕ}
    {Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit : ℕ} {Kref : ℕ → ℕ}
    {φ : MSO2Formula numColors}
    (hM : 1 ≤ Mfun k)
    (hop : Meets w prog f ((dynInitOpsSpec w Mfun B_M).withCost fun d _ =>
      K * dynInitCost T_M Tfill Tcopy Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit Kref
        (Mfun d.k) d.k d.numColors d.φ d.n))
    (hS : ∀ n, dynWsNeed (Mfun k) k numColors φ n + B_M k ≤ c₀ * (n + 1))
    (hcost : ∀ n,
      K * dynInitCost T_M Tfill Tcopy Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit Kref
        (Mfun k) k numColors φ n +
        Cpot * (4 * gFun (leanDynWidth k) 1 * (n + 1)) ≤
      c₀ * (n + 1)) :
    Meets w prog f
      (dynInitSpec w k numColors φ c₀
        (dynRep w (Mfun k) k Cpot φ (dynWsNeed (Mfun k) k numColors φ))) := by
  obtain ⟨body, hproc, ht⟩ := hop
  refine ⟨body, hproc, fun ⟨n, maxOps, r⟩ args => ?_⟩
  let d : DynInitOpsIn := ⟨numColors, k, φ, n, maxOps, dynTotalSpace c₀ n maxOps, r⟩
  let Ppot : Assn :=
    $ ((Cpot * tdPotential (leanDynWidth k) (emptyHeapAT n).toRootedTD : ℕ) : ℤ)
  have hS_total : dynWsNeed (Mfun k) k numColors φ n + B_M k ≤ dynTotalSpace c₀ n maxOps :=
    le_trans (hS n) (by unfold dynTotalSpace; wr_omega)
  have hcost_pot :
      K * dynInitCost T_M Tfill Tcopy Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit Kref
        (Mfun k) k numColors φ n +
        Cpot * tdPotential (leanDynWidth k) (emptyHeapAT n).toRootedTD ≤
      c₀ * (n + 1) := by
    have hpot := Nat.mul_le_mul_left Cpot (emptyHeapAT_potential_le k n)
    have hc := hcost n
    wr_omega
  refine ((ht d args).frame Ppot).conseq (fun ρ => ?_) (fun o _ => ?_)
  · -- Pre entailment
    unfold dynInitSpec Spec.withCost dynInitOpsSpec
    dsimp only [d, Ppot]
    simp only [Assn.mul_iSup]
    refine iSup_le fun phiAddr => iSup_le fun hp => ?_
    have hpull :
        ⌜ρ = argRegs args⌝ *
          (⌜args = [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp] ∧
              phiAddr + φ.encode.length < 2 ^ w ∧
              hp + (1 + dynTotalSpace c₀ n maxOps) + r < 2 ^ w⌝ *
            Assn.list phiAddr φ.encode *
            Assn.free hp (1 + dynTotalSpace c₀ n maxOps + r) *
            $ ((c₀ * (n + 1) : ℕ) : ℤ)) =
        ⌜args = [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp] ∧
            phiAddr + φ.encode.length < 2 ^ w ∧
            hp + (1 + dynTotalSpace c₀ n maxOps) + r < 2 ^ w⌝ *
          (⌜ρ = argRegs args⌝ *
            (Assn.list phiAddr φ.encode *
              Assn.free hp (1 + dynTotalSpace c₀ n maxOps + r) *
              $ ((c₀ * (n + 1) : ℕ) : ℤ))) := by
      ac_rfl
    rw [hpull, Assn.pure_mul_le]
    rintro ⟨hargs, hphi_ws, hhp_ws⟩
    simp only [Assn.iSup_mul, Assn.mul_iSup]
    refine le_trans ?_ (le_iSup_of_le phiAddr (le_iSup_of_le hp le_rfl))
    exact init_pre_rearr ⟨hargs, hM, hS_total, hphi_ws, hhp_ws⟩ _ _ _ _ _ _
      (init_credits_split hcost_pot)
  · -- Post entailment
    unfold dynInitSpec Spec.withCost dynInitOpsSpec
    dsimp only [d, Ppot]
    simp only [Assn.iSup_mul]
    refine iSup_le fun phiAddr => iSup_le fun hp => iSup_le fun h => iSup_le fun a => ?_
    have hpull :
        ⌜args = [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp] ∧
            o.value = hp + 1 + dynInitSpace (Mfun k) k numColors φ n ∧
            hp + 1 ≤ o.value ∧ o.value ≤ hp + 1 + dynTotalSpace c₀ n maxOps ∧
            hp + 1 + dynWsNeed (Mfun k) k numColors φ n < 2 ^ w ∧
            h.PackedAt (hp + 1) (o.value - (hp + 1)) ∧
            DynTDCoreValid (Mfun k) k φ h a (ColoredGraph.empty numColors n) (emptyHeapAT n) Fin.val ∧
            max n 1 < leanShrinkThreshLin (Mfun k) k n ∧
            (emptyHeapAT n).tree.height (emptyHeapAT n).tree.root < leanHeightLimitLin (Mfun k) k n ∧
            h.scrSize = dynInitScrSize (Mfun k) k n ∧
            h.pScr + h.scrSize = o.value⌝ *
          Assn.list phiAddr φ.encode * (hp ↦ hp + 1) *
          DynTDCoreHeap (hp + 1) h a (ColoredGraph.empty numColors n) φ *
          Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
          Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
          dynRepGaps (hp + 1) (o.value - (hp + 1)) h *
          Assn.free o.value r *
          $ ((Cpot * tdPotential (leanDynWidth k) (emptyHeapAT n).toRootedTD : ℕ) : ℤ) =
        ⌜args = [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp] ∧
            o.value = hp + 1 + dynInitSpace (Mfun k) k numColors φ n ∧
            hp + 1 ≤ o.value ∧ o.value ≤ hp + 1 + dynTotalSpace c₀ n maxOps ∧
            hp + 1 + dynWsNeed (Mfun k) k numColors φ n < 2 ^ w ∧
            h.PackedAt (hp + 1) (o.value - (hp + 1)) ∧
            DynTDCoreValid (Mfun k) k φ h a (ColoredGraph.empty numColors n) (emptyHeapAT n) Fin.val ∧
            max n 1 < leanShrinkThreshLin (Mfun k) k n ∧
            (emptyHeapAT n).tree.height (emptyHeapAT n).tree.root < leanHeightLimitLin (Mfun k) k n ∧
            h.scrSize = dynInitScrSize (Mfun k) k n ∧
            h.pScr + h.scrSize = o.value⌝ *
          (Assn.list phiAddr φ.encode * (hp ↦ hp + 1) *
            DynTDCoreHeap (hp + 1) h a (ColoredGraph.empty numColors n) φ *
            Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
            Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
            dynRepGaps (hp + 1) (o.value - (hp + 1)) h *
            Assn.free o.value r *
            $ ((Cpot * tdPotential (leanDynWidth k) (emptyHeapAT n).toRootedTD : ℕ) : ℤ)) := by
      simp only [mul_assoc]
    rw [hpull, Assn.pure_mul_le]
    rintro ⟨hargs, hval, hb_le, hv_le, hws_b, hpk, hv, hm, hh, hscr, hend_eq⟩
    have hend : h.pScr + h.scrSize ≤ (hp + 1) + dynInitSpace (Mfun k) k numColors φ
        (ColoredGraph.empty numColors n).n := by
      rw [hend_eq, hval]; exact le_rfl
    refine le_trans ?_ (le_iSup_of_le phiAddr (le_iSup_of_le hp (le_iSup_of_le (hp + 1) le_rfl)))
    have hrep := dynRep_intro (w := w) (M := Mfun k) (k := k) (Cpot := Cpot) (φ := φ)
      (wsNeed := dynWsNeed (Mfun k) k numColors φ) (hp := hp + 1) (cap := o.value - (hp + 1))
      (s := ColoredGraph.empty numColors n) (rem := maxOps) (m := max n 1)
      (D := emptyHeapAT n) (h := h) (a := a) (nid := Fin.val)
      hws_b hpk hscr hend hv hm hh
    have hpure_rhs :
        (⌜args = [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp] ∧
          hp + 1 ≤ o.value ∧ o.value ≤ hp + 1 + dynTotalSpace c₀ n maxOps⌝ : Assn) = 1 := by
      rw [show (args = [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp] ∧
        hp + 1 ≤ o.value ∧ o.value ≤ hp + 1 + dynTotalSpace c₀ n maxOps) ↔ True from
          iff_true_intro ⟨hargs, hb_le, hv_le⟩, Assn.pure_true]
    rw [hpure_rhs, one_mul]
    exact init_post_rearr _ _ _ _ _ _ _ _ _ hrep

end DynInitBridge

end MinorDecomp.Dyn
