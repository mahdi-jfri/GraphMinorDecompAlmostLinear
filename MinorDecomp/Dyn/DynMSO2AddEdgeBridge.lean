module

public import MinorDecomp.Dyn.DynMSO2Main
public import MinorDecomp.Dyn.WramDynAddEdgeSpec

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contract Bridge for `dynAddEdge` (`DynMSO2AddEdgeBridge`)

Bridges the credits-form operation specification `dynAddEdgeOpSpec` (`WramDynAddEdgeSpec.lean`) to
`DynAddEdgeContractForm` (`DynMSO2Main.lean`) with `Cpot M k φ := K * dynAddEdgeUnit M k numColors φ`:

1. **`refRefineKFactor` and `dynAddEdgeG`:** isolates the `(M, k)`-only part of `refRefineUnit M k Q`,
   proves `TowerBounded refRefineKFactor` via `tower_bounded`, and defines the computable upper bound
   `dynAddEdgeG M k := tower2 refRefineKHeight (M + k + 16)` (`computable₂_dynAddEdgeG`).
2. **Discharge bounds over `dynMSO2Mid` and `dynMSO2C`:**
   * `dynAddEdgeUnit_le_mid_pow_seven`: `dynAddEdgeUnit M k numColors φ ≤ T ^ 7`;
   * `dynAddEdgeCpot_le_mid_pow_32`: `K * dynAddEdgeUnit M k numColors φ ≤ T ^ 32` (discharging
     the potential bound required by `DynAddEdgeContractForm` and `dynInitCost_add_pot_le_dynMSO2C`);
   * `dynAddEdgeWork_le_dynMSO2C`: `2 * (K * dynAddEdgeUnit M k numColors φ) * leanDynTDConst M k ≤
     dynMSO2C g Ktot (k, numColors, φ.encode)` (discharging `dynAddEdgeAmortWork_le_dynAmortizedCost`).
3. **Bridge theorems:**
   * `dynAddEdge_contract_single`: lifts one `Meets` of `dynAddEdgeOpSpec` to `dynAddEdgeSpec` over
     `dynRep w M k (K * dynAddEdgeUnit M k numColors φ) φ (dynWsNeed M k numColors φ)`.
   * `dynAddEdge_contract`: lifts `∃ K₀, ∀ K ≥ K₀, Meets … (dynAddEdgeOpSpec … K)` for `opsMod`
     directly to `DynAddEdgeContractForm opsMod`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Computable `(M, k)` Tower Bound on `refRefineUnit` -/

section AddEdgeBounds

/-- The `(M, k)`-only part of `refRefineUnit M k Q`, factoring out `witEvalCost ell Q`. -/
def refRefineKFactor (M k : ℕ) : ℕ :=
  let c := leanSmallClosureC k
  let ell := dynEllAut k
  let tw := 2 * k + 1
  let W := c + ell
  let tab := zetaMaxEntries tw W ell
  refRefineSizeFactor M k *
    (zetaNodeStepCost tw W c ell tab + zetaTraceStepCost tw W c ell tab + bkMaxNodes W + tab +
      refComputeProfCost c ell + clEvalCost c ell + 1) +
    refRefineSizeFactor M k

/-- `refRefineKFactor M k` is bounded by a fixed-height tower in `M + k + 16`. -/
theorem towerBounded_refRefineKFactor : TowerBounded fun M k => refRefineKFactor M k := by
  simp only [refRefineKFactor, refRefineSizeFactor, zetaNodeStepCost, zetaTraceStepCost,
    zetaEvalCost, zetaInsBatCostCap, zetaCheckWQCost, zetaIsoCost, zetaMaxEntries,
    bkEvalCost, bkEnumSizeCost, bkEnumStepCost, bkCheckCandCost, bkCheckYZCost, bkCheckZCost,
    bkCheckZStepCost, bkMaxStates, bkStateWords, bkNodeWords, bkMaxNodes,
    refComputeProfCost, refOrChildCost, clEvalCost, clTransZLoopCost, clEnumSubsetsCost,
    clFixBndIsoCost, clMaxStates, clMaxVerts, dynEllAut, dynBagCap, leanSmallClosureC, leanDynWidth]
  tower_bounded

/-- Fixed tower height bounding `refRefineKFactor M k`. -/
noncomputable def refRefineKHeight : ℕ := Classical.choose towerBounded_refRefineKFactor

/-- Computable two-argument tower upper bound on `refRefineKFactor M k`, passed as `g_add` in
`DynAddEdgeContractForm`. -/
noncomputable def dynAddEdgeG (M k : ℕ) : ℕ :=
  tower2 refRefineKHeight (M + k + 16)

theorem refRefineKFactor_le_dynAddEdgeG (M k : ℕ) :
    refRefineKFactor M k ≤ dynAddEdgeG M k :=
  Classical.choose_spec towerBounded_refRefineKFactor M k

theorem computable₂_dynAddEdgeG : Computable₂ dynAddEdgeG :=
  primrec_tower2.to_comp.comp (Computable.const _)
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd)
      (Computable.const 16))

private lemma dynMSO2Mid_pow_le_dynMSO2C_add (g : ℕ → ℕ) (K : ℕ) (q : ℕ × ℕ × List ℕ)
    {p : ℕ} (hp : p ≤ 64) :
    dynMSO2Mid g K q ^ p ≤ dynMSO2C g K q := by
  have hb := sixtyFour_le_dynMSO2Base g K q
  have hT : 64 ≤ dynMSO2Mid g K q := le_trans hb (dynMSO2Base_le_mid g K q)
  have hpT : p ≤ dynMSO2Mid g K q := le_trans hp hT
  calc dynMSO2Mid g K q ^ p
      ≤ tower2 (q.2.2.length + 13 + 2) (dynMSO2Base g K q) :=
        pow_le_tower2_add_two (by wr_omega) hpT
    _ ≤ dynMSO2C g K q := tower2_mono_left (by unfold dynMSO2Height; wr_omega)

private lemma witEvalCost_le_mid_pow_five_add {g : ℕ → ℕ} {Ktot M k numColors : ℕ}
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

/-- `dynAddEdgeUnit M k numColors φ ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) ^ 7` whenever
`dynMSO2KBound M k ≤ g k` and `dynAddEdgeG M k ≤ g k`. -/
theorem dynAddEdgeUnit_le_mid_pow_seven {g : ℕ → ℕ} {Ktot M k numColors : ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (hadd : dynAddEdgeG M k ≤ g k)
    (φ : MSO2Formula numColors) :
    dynAddEdgeUnit M k numColors φ ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) ^ 7 := by
  obtain ⟨hT64, -, -, -, -, -, -, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  have hbase : g k ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) :=
    le_trans (by unfold dynMSO2Base; dsimp only; wr_omega) (dynMSO2Base_le_mid g Ktot _)
  have hKF : refRefineKFactor M k ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) :=
    le_trans (refRefineKFactor_le_dynAddEdgeG M k) (le_trans hadd hbase)
  have hwit : witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates ≤
      2 * dynMSO2Mid g Ktot (k, numColors, φ.encode) ^ 5 :=
    witEvalCost_le_mid_pow_five_add hg φ
  obtain ⟨T, hTeq⟩ : ∃ T, T = dynMSO2Mid g Ktot (k, numColors, φ.encode) := ⟨_, rfl⟩
  rw [← hTeq] at hT64 hKF hwit ⊢
  rw [dynAddEdgeUnit_def]
  unfold refRefineUnit refRefineNodeWork
  dsimp only
  wr_set c := leanSmallClosureC k
  wr_set ell := dynEllAut k
  wr_set tw := 2 * k + 1
  wr_set W := c + ell
  wr_set tab := zetaMaxEntries tw W ell
  wr_set Kpart := zetaNodeStepCost tw W c ell tab + zetaTraceStepCost tw W c ell tab +
    bkMaxNodes W + tab + refComputeProfCost c ell + clEvalCost c ell
  have hpart : refRefineSizeFactor M k * (Kpart + 1) + refRefineSizeFactor M k ≤ T := hKF
  have hsf_le : refRefineSizeFactor M k ≤ T := by wr_omega
  have hprod : refRefineSizeFactor M k * (Kpart + witEvalCost ell
      (witnessDTA ell numColors φ).numStates + 1) =
      refRefineSizeFactor M k * (Kpart + 1) +
        refRefineSizeFactor M k * witEvalCost ell (witnessDTA ell numColors φ).numStates := by
    ring
  rw [hprod]
  have hterm2 : refRefineSizeFactor M k *
      witEvalCost ell (witnessDTA ell numColors φ).numStates ≤ 2 * T ^ 6 := by
    calc refRefineSizeFactor M k * witEvalCost ell (witnessDTA ell numColors φ).numStates
        ≤ T * (2 * T ^ 5) := Nat.mul_le_mul hsf_le hwit
      _ = 2 * T ^ 6 := by ring
  have hT16 : T ≤ T ^ 6 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 6 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have h67 : 64 * T ^ 6 ≤ T ^ 7 := by
    rw [show T ^ 7 = T * T ^ 6 by ring]; exact Nat.mul_le_mul_right _ hT64
  wr_omega

/-- Discharges the `Cpot ≤ dynMSO2Mid ^ 32` condition of `DynAddEdgeContractForm` for
`Cpot M k φ := K * dynAddEdgeUnit M k numColors φ`. -/
theorem dynAddEdgeCpot_le_mid_pow_32 {g : ℕ → ℕ} {Ktot K M k numColors : ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (hadd : dynAddEdgeG M k ≤ g k) (hK : K ≤ Ktot)
    (φ : MSO2Formula numColors) :
    K * dynAddEdgeUnit M k numColors φ ≤ dynMSO2Mid g Ktot (k, numColors, φ.encode) ^ 32 := by
  obtain ⟨hT64, hKtot, -, -, -, -, -, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  have hu := dynAddEdgeUnit_le_mid_pow_seven (Ktot := Ktot) hg hadd φ
  obtain ⟨T, hTeq⟩ : ∃ T, T = dynMSO2Mid g Ktot (k, numColors, φ.encode) := ⟨_, rfl⟩
  rw [← hTeq] at hT64 hKtot hu ⊢
  calc K * dynAddEdgeUnit M k numColors φ
      ≤ T * T ^ 7 := Nat.mul_le_mul (le_trans hK hKtot) hu
    _ = T ^ 8 := by ring
    _ ≤ T ^ 32 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)

/-- Discharges the `c₀` condition of `dynAddEdge_contract_single` directly from `dynMSO2C g Ktot`. -/
theorem dynAddEdgeWork_le_dynMSO2C {g : ℕ → ℕ} {Ktot K M k numColors : ℕ}
    (hg : dynMSO2KBound M k ≤ g k) (hadd : dynAddEdgeG M k ≤ g k) (hK : K ≤ Ktot)
    (φ : MSO2Formula numColors) :
    2 * (4 * K * dynAddEdgeUnit M k numColors φ ^ 2) * leanDynTDConst M k ≤
      dynMSO2C g Ktot (k, numColors, φ.encode) := by
  obtain ⟨-, -, -, -, -, -, -, -, hD, -, -, -, -, -, -, -, -⟩ := dynMSO2KBound_facts M k
  obtain ⟨hT64, hKtot, hG, -, -, -, -, -⟩ := dynMSO2Mid_facts (K := Ktot) hg φ
  have hu := dynAddEdgeUnit_le_mid_pow_seven (Ktot := Ktot) hg hadd φ
  have h17_le := dynMSO2Mid_pow_le_dynMSO2C_add g Ktot (k, numColors, φ.encode) (p := 17) (by wr_omega)
  obtain ⟨T, hTeq⟩ : ∃ T, T = dynMSO2Mid g Ktot (k, numColors, φ.encode) := ⟨_, rfl⟩
  rw [← hTeq] at hT64 hKtot hG hu h17_le
  have hu2 : dynAddEdgeUnit M k numColors φ ^ 2 ≤ T ^ 14 := by
    calc dynAddEdgeUnit M k numColors φ ^ 2 ≤ (T ^ 7) ^ 2 := Nat.pow_le_pow_left hu 2
      _ = T ^ 14 := by ring
  have hprod : 2 * (4 * K * dynAddEdgeUnit M k numColors φ ^ 2) * leanDynTDConst M k ≤
      8 * T ^ 16 := by
    calc 2 * (4 * K * dynAddEdgeUnit M k numColors φ ^ 2) * leanDynTDConst M k
        ≤ 2 * (4 * T * T ^ 14) * T :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2
            (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (le_trans hK hKtot)) hu2))
            (le_trans hD hG)
      _ = 8 * T ^ 16 := by ring
  have h1617 : 8 * T ^ 16 ≤ T ^ 17 := by
    rw [show T ^ 17 = T * T ^ 16 by ring]
    exact Nat.mul_le_mul_right _ (by wr_omega)
  exact le_trans hprod (le_trans h1617 h17_le)

end AddEdgeBounds

/-! ## Section 2: Contract Bridge Theorems (`dynAddEdge_contract_single`, `dynAddEdge_contract`) -/

section AddEdgeBridge

private lemma addEdge_pull_pre_gen {α : Type*} {β : α → Type*} {γ δ : Type*} {ε : α → Type*}
    {P : Prop} {Q : ∀ a, β a → γ → δ → ε a → Prop}
    {H S₁ S₂ G Po : ∀ a, β a → γ → δ → ε a → Assn} (R C : Assn) :
    R * (⌜P⌝ * (⨆ (a : α) (b : β a) (c : γ) (d : δ) (e : ε a),
      ⌜Q a b c d e⌝ * H a b c d e * S₁ a b c d e * S₂ a b c d e *
      G a b c d e * Po a b c d e * Assn.gc) * C) =
    ⨆ (a : α) (b : β a) (c : γ) (d : δ) (e : ε a), ⌜P ∧ Q a b c d e⌝ *
      (R * H a b c d e * S₁ a b c d e * S₂ a b c d e * G a b c d e * Po a b c d e * Assn.gc * C) := by
  simp only [Assn.mul_iSup, Assn.iSup_mul]
  refine iSup_congr fun a => iSup_congr fun b => iSup_congr fun c =>
    iSup_congr fun d => iSup_congr fun e => ?_
  rw [Assn.pure_and]
  ac_rfl

private lemma addEdge_pull_pre_eq {numColors w M k Cpot : ℕ} {φ : MSO2Formula numColors}
    {wsNeed : ℕ → ℕ} {hp cap b : ℕ} {s : ColoredGraph numColors} {rem : ℕ} {P : Prop}
    (R C : Assn) :
    R * (⌜P⌝ * dynRep w M k Cpot φ wsNeed hp cap b s rem * C) =
      ⨆ (m : ℕ) (D : AnnotatedTD (Fin m)) (h : DynHdr) (a : DynTDArrays) (nid : Fin m → ℕ),
        ⌜P ∧ (b = hp ∧ hp + wsNeed s.n < 2 ^ w ∧ h.PackedAt hp cap ∧
          h.scrSize = dynInitScrSize M k s.n ∧
          h.pScr + h.scrSize ≤ hp + dynInitSpace M k numColors φ s.n ∧
          DynTDCoreValid M k φ h a s D nid ∧
          m < leanShrinkThreshLin M k s.n ∧
          D.tree.height D.tree.root < leanHeightLimitLin M k s.n)⌝ *
        (R * DynTDCoreHeap b h a s φ *
          Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
          Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
          dynRepGaps hp cap h *
          $ ((Cpot * tdPotential (leanDynWidth k) D.toRootedTD : ℕ) : ℤ) *
          Assn.gc * C) := by
  unfold dynRep
  exact addEdge_pull_pre_gen R C

private lemma addEdge_credits_le_mul_gc {a b : ℕ} (h : a ≤ b) :
    $ (b : ℤ) ≤ $ (a : ℤ) * Assn.gc := by
  rw [Assn.credits_sub (b : ℤ) (a : ℤ)]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by
    have hZ := Nat.cast_le (α := ℤ).mpr h
    wr_linarith))

private lemma addEdge_pre_rearr {Q : Prop} (hQ : Q)
    (R H S₁ S₂ G Po C₁ C₂ : Assn) (hC : C₁ ≤ C₂ * Assn.gc) :
    R * H * S₁ * S₂ * G * Po * Assn.gc * C₁ ≤
      (R * ((⌜Q⌝ * H * S₁ * S₂ * Po) * C₂) * (G * Assn.gc)) * Assn.gc := by
  have hq : (⌜Q⌝ : Assn) = 1 := by rw [iff_true_intro hQ, Assn.pure_true]
  rw [hq, one_mul]
  calc R * H * S₁ * S₂ * G * Po * Assn.gc * C₁
      ≤ R * H * S₁ * S₂ * G * Po * Assn.gc * (C₂ * Assn.gc) :=
        Assn.mul_le_mul_of_le le_rfl hC
    _ = (R * ((H * S₁ * S₂ * Po) * C₂) * (G * Assn.gc)) * Assn.gc := by ac_rfl

private lemma addEdge_gaps_of_fixedEq {hp cap : ℕ} {h h' : DynHdr} (hf : h'.FixedEq h) :
    dynRepGaps hp cap h' = dynRepGaps hp cap h := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hQ, hPar, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hWitAcc, -, hScr, hScrSize, -⟩ := hf
  unfold dynRepGaps
  rw [hWitAcc, hQ, hPar, hScr, hScrSize]

/-- **Single-operation contract bridge for `dynAddEdge` over `dynRep` (`DynMSO2Rep.lean`).**
Turns `dynAddEdgeOpSpec w M k numColors φ K` with cost `K * dynAddEdgeAmortWork M k numColors φ d.s.n`
into `dynAddEdgeSpec k numColors c₀ (dynRep w M k (K * dynAddEdgeUnit M k numColors φ) φ
(dynWsNeed M k numColors φ))` whenever `2 * (4 * K * dynAddEdgeUnit M k numColors φ ^ 2) * leanDynTDConst M k ≤ c₀`. -/
theorem dynAddEdge_contract_single {w M k numColors c₀ K : ℕ} {prog : Program} {f : ℕ}
    {φ : MSO2Formula numColors}
    (hop : Meets w prog f ((dynAddEdgeOpSpec w M k numColors φ K).withCost fun d _ =>
      K * dynAddEdgeAmortWork M k numColors φ d.s.n))
    (hc₀ : 2 * (4 * K * dynAddEdgeUnit M k numColors φ ^ 2) * leanDynTDConst M k ≤ c₀) :
    Meets w prog f
      (dynAddEdgeSpec k numColors c₀
        (dynRep w M k (K * dynAddEdgeUnit M k numColors φ) φ (dynWsNeed M k numColors φ))) := by
  obtain ⟨body, hproc, ht⟩ := hop
  refine ⟨body, hproc, fun a args => ?_⟩
  unfold dynAddEdgeSpec
  dsimp only
  refine Tri.mono_pre ?_ (fun ρ => le_of_eq
    (addEdge_pull_pre_eq ⌜ρ = argRegs args⌝ ($ (dynAmortizedCost c₀ a.state.n : ℤ))))
  refine Tri.exists_pre fun m => Tri.exists_pre fun D => Tri.exists_pre fun h =>
    Tri.exists_pre fun aArr => Tri.exists_pre fun nid => Tri.pure_pre ?_
  rintro ⟨⟨hargs, htw, -, hnotedge, htw'⟩, ⟨hb, hwsA, hpk, hscrA, hendA, hv, hm, hh⟩⟩
  let d : DynAddEdgeIn numColors :=
    ⟨m, a.hp, a.handle, h, aArr, a.state, D, nid, a.u, a.v, a.hu, a.hv, a.hne⟩
  let F : Assn := dynRepGaps a.hp a.cap h * Assn.gc
  have hcost_le : K * dynAddEdgeAmortWork M k numColors φ d.s.n ≤ dynAmortizedCost c₀ a.state.n :=
    dynAddEdgeAmortWork_le_dynAmortizedCost hv.one_le_M φ a.state.n hc₀
  refine ((ht d args).frame F).conseq (fun ρ => ?_) (fun o _ => ?_)
  · unfold Spec.withCost dynAddEdgeOpSpec
    dsimp only [d, F]
    rw [Nat.mul_assoc K (dynAddEdgeUnit M k numColors φ)]
    exact addEdge_pre_rearr ⟨hargs, hb, htw, hnotedge, htw', hv, hm, hh, hscrA, hendA, hwsA⟩
      _ _ _ _ _ _ _ _ (addEdge_credits_le_mul_gc hcost_le)
  · unfold Spec.withCost dynAddEdgeOpSpec
    dsimp only [d, F]
    simp only [Assn.iSup_mul]
    refine iSup_le fun m' => iSup_le fun h' => iSup_le fun a' => iSup_le fun D' =>
      iSup_le fun nid' => ?_
    simp only [mul_assoc]
    rw [Assn.pure_mul_le]
    rintro ⟨hargs', hfix, hv', hm', hh'⟩
    refine Assn.le_pure_mul hargs' ?_
    have hpk' : h'.PackedAt a.hp a.cap := hpk.of_fixedEq hfix
    have hscr' : h'.scrSize = dynInitScrSize M k (a.state.addEdge a.hu a.hv a.hne).n := by
      have hfix_scr : h.scrSize = h'.scrSize :=
        hfix.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [← hfix_scr]; exact hscrA
    have hend' : h'.pScr + h'.scrSize ≤
        a.hp + dynInitSpace M k numColors φ (a.state.addEdge a.hu a.hv a.hne).n := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, -, hpScr, hScrSz, -⟩ := hfix
      rw [← hpScr, ← hScrSz]; exact hendA
    have hws' : a.hp + dynWsNeed M k numColors φ (a.state.addEdge a.hu a.hv a.hne).n < 2 ^ w := hwsA
    have hgaps : dynRepGaps a.hp a.cap h = dynRepGaps a.hp a.cap h' :=
      (addEdge_gaps_of_fixedEq hfix).symm
    have hrep := dynRep_intro (w := w) (M := M) (k := k)
      (Cpot := K * dynAddEdgeUnit M k numColors φ) (φ := φ)
      (wsNeed := dynWsNeed M k numColors φ) (hp := a.hp) (cap := a.cap)
      (s := a.state.addEdge a.hu a.hv a.hne) (rem := a.remOps - 1)
      hws' hpk' hscr' hend' hv' hm' hh'
    rw [hb, hgaps, ← Nat.mul_assoc K (dynAddEdgeUnit M k numColors φ)]
    calc DynTDCoreHeap a.hp h' a' (a.state.addEdge a.hu a.hv a.hne) φ *
          (Assn.list h'.pScr (List.replicate (dynScrZeroWords h') 0) *
          (Assn.block (h'.pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h') *
          ($ ((K * dynAddEdgeUnit M k numColors φ *
            tdPotential (leanDynWidth k) D'.toRootedTD : ℕ) : ℤ) *
          (dynRepGaps a.hp a.cap h' * Assn.gc))))
        = (DynTDCoreHeap a.hp h' a' (a.state.addEdge a.hu a.hv a.hne) φ *
          Assn.list h'.pScr (List.replicate (dynScrZeroWords h') 0) *
          Assn.block (h'.pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h') *
          dynRepGaps a.hp a.cap h' *
          $ ((K * dynAddEdgeUnit M k numColors φ *
            tdPotential (leanDynWidth k) D'.toRootedTD : ℕ) : ℤ)) *
          Assn.gc := by ac_rfl
      _ ≤ dynRep w M k (K * dynAddEdgeUnit M k numColors φ) φ
            (dynWsNeed M k numColors φ) a.hp a.cap a.hp
            (a.state.addEdge a.hu a.hv a.hne) (a.remOps - 1) * Assn.gc :=
          Assn.mul_le_mul_of_le hrep le_rfl

/-- **Module-level contract bridge for `dynAddEdge`:** from the uniform credits-form op spec
`∃ K₀, ∀ K ≥ K₀, Meets … (dynAddEdgeOpSpec … K)` on `opsMod`, produces `DynAddEdgeContractForm opsMod`
directly (with `Cpot M k φ := K₀ * dynAddEdgeUnit M k numColors φ` and `g_add := dynAddEdgeG`). -/
theorem dynAddEdge_contract {opsMod : String → String → Module String}
    (hop : ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∀ {w C' : ℕ} {C B_M T_M : ℕ → ℕ} {prog : Program} {idx : String → ℕ}
        {leanName evalName : String},
        (opsMod leanName evalName).Placed prog idx →
        Meets w prog (idx leanName) (leanSpec w C C') →
        Meets w prog (idx evalName) (dynEvalSpec w (dynLinearFactor C C') B_M T_M) →
        ∀ (k numColors : ℕ) (φ : MSO2Formula numColors),
          Meets w prog (idx "dynAddEdge")
            ((dynAddEdgeOpSpec w (dynLinearFactor C C' k) k numColors φ K).withCost fun d _ =>
              K * dynAddEdgeAmortWork (dynLinearFactor C C' k) k numColors φ d.s.n)) :
    DynAddEdgeContractForm opsMod := by
  obtain ⟨K₀, hK₀⟩ := hop
  refine ⟨fun M k φ => K₀ * dynAddEdgeUnit M k _ φ, K₀, dynAddEdgeG, computable₂_dynAddEdgeG,
    fun φ hg hadd hK => dynAddEdgeCpot_le_mid_pow_32 hg hadd hK φ,
    fun hpl hlean hpr hg _ _ hadd hK k numColors φ _ =>
      dynAddEdge_contract_single (hK₀ K₀ le_rfl hpl hlean hpr k numColors φ)
        (dynAddEdgeWork_le_dynMSO2C (hg k) (hadd k) hK φ)⟩

end AddEdgeBridge

end MinorDecomp.Dyn
