module

public import MinorDecomp.Folio.GenericFolioBuildEmit
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic linear-time Word-RAM algorithm for `[KPS, Lemma 8.1]`

This file completes the formalization of `[KPS, Lemma 8.1]` (`arXiv:2404.03958v1`, pp. 71–72;
used in Lemma 14.1 of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)) as a single
parameter-free deterministic linkable `Module String` (`genericFolioMod`, independent of `k` and
`δ`) that accepts `(k, δ)` at run time and meets `genericFolioSpec`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

set_option maxHeartbeats 500000 in
lemma genericFolio_cost_le (k δ n m h : ℕ) (hh_n : h ≤ n) :
    gfRunFindCost k δ n m + gfPrepPhase2Cost k δ n m + gfRunBuildEmitCost k δ n m h + 200 ≤
      genericFolioBudConst k δ * (n + m + 1) := by
  wr_set S := n + m + 1
  have hS : 1 ≤ S := by wr_omega
  wr_set K := k + δ
  wr_set h' := 2 * k + δ
  wr_set numSub := (subsetsOfSize h' K).length
  wr_set numRows := (allCanonicalRowSpecs k δ).length
  have hsub_b : numSub ≤ gfNumSubBound k δ := subsetsOfSize_length_le_bound k δ
  have hrow_b : numRows ≤ gfNumRowsBound k δ := allCanonicalRowSpecs_length_le_bound k δ
  have htry : gfTryExitCost n m k K + 80 + trySliceSize n m ≤ (2000 * (k + 1) + 120 * K + 700) * S := by
    have hdp := Flow.disjointPathsCost_le n m k
    have hk_le : k * (n + m) ≤ (k + 1) * (n + m) := Nat.mul_le_mul_right (n + m) (by wr_omega)
    have hdp2 : Flow.disjointPathsCost n m k ≤ 1500 * ((k + 1) * (n + m) + 1) :=
      le_trans hdp (Nat.mul_le_mul_left 1500 (by wr_omega))
    unfold gfTryExitCost trySliceSize Flow.flowSpace Wram.incBuildCost
    have h1 : 1500 * ((k + 1) * (n + m) + 1) ≤ 1500 * (k + 1) * S := by
      have : (k + 1) * (n + m) + 1 ≤ (k + 1) * S := by
        have : (k + 1) * S = (k + 1) * (n + m) + (k + 1) := by dsimp only [S]; ring
        wr_omega
      calc 1500 * ((k + 1) * (n + m) + 1) ≤ 1500 * ((k + 1) * S) := Nat.mul_le_mul_left 1500 this
        _ = 1500 * (k + 1) * S := by first | (clear_value *; ring1) | ring
    have h2 : 120 * K ≤ 120 * K * S := Nat.le_mul_of_pos_right _ hS
    have h3 : (2000 * (k + 1) + 120 * K + 700) * S =
        2000 * (k + 1) * S + 120 * K * S + 700 * S := by first | (clear_value *; ring1) | ring
    have h700 : 700 * S = 700 * n + 700 * m + 700 := by dsimp only [S]; ring
    have h4 : 1500 * (k + 1) * S ≤ 2000 * (k + 1) * S :=
      Nat.mul_le_mul_right S (Nat.mul_le_mul_right (k + 1) (by wr_omega))
    rw [h700] at h3; wr_omega
  have hsub_tot : gfGenSubTableCost h' K + gfFindWitnessCost n m k δ + numSub * trySliceSize n m ≤
      gfNumSubBound k δ * (2000 * (k + 1) + 300 * K + 900) * S + 45 * K + 290 := by
    have hfw : gfFindWitnessCost n m k δ = numSub * (gfTryExitCost n m k K + 80) + 140 := rfl
    have hgs : gfGenSubTableCost h' K = numSub * (120 * K + 150) + 45 * K + 150 := rfl
    rw [hfw, hgs]
    have h1 : numSub * (120 * K + 150) ≤ numSub * ((120 * K + 150) * S) :=
      Nat.mul_le_mul_left numSub (Nat.le_mul_of_pos_right _ hS)
    have h2 : numSub * (gfTryExitCost n m k K + 80) + numSub * trySliceSize n m ≤
        numSub * ((2000 * (k + 1) + 120 * K + 700) * S) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left numSub htry
    have h3 : numSub * ((120 * K + 150) * S) + numSub * ((2000 * (k + 1) + 120 * K + 700) * S) ≤
        gfNumSubBound k δ * (2000 * (k + 1) + 300 * K + 900) * S := by
      have ha : numSub * ((120 * K + 150) * S) + numSub * ((2000 * (k + 1) + 120 * K + 700) * S) =
          numSub * (2000 * (k + 1) + 240 * K + 850) * S := by first | (clear_value *; ring1) | ring
      rw [ha]
      exact Nat.mul_le_mul_right S (Nat.mul_le_mul hsub_b (by wr_omega))
    wr_omega
  have hjm_le : gfFillJoinMatCost h K ≤ (100 * K * K + 60 * K + 100) * S := by
    unfold gfFillJoinMatCost
    have h1 : K * K * (35 * h + 80) ≤ K * K * (100 * S) := by
      apply Nat.mul_le_mul_left; wr_omega
    have h2 : 50 * K + 60 ≤ (60 * K + 100) * S := by
      have : (60 * K + 100) * S ≥ 60 * K + 100 := Nat.le_mul_of_pos_right _ hS
      wr_omega
    have h3 : (100 * K * K + 60 * K + 100) * S = K * K * (100 * S) + (60 * K + 100) * S := by first | (clear_value *; ring1) | ring
    wr_omega
  have hemit_le : gfEmitAllRowsCost k δ n ≤ gfNumRowsBound k δ * (200 * K * K + 1200 * K + 3000) * S + 160 := by
    have hea : gfEmitAllRowsCost k δ n =
        numRows * (130 * oneRowOutCap k δ n + 520 * K + 65 * K * K + 620) + 160 := rfl
    rw [hea]
    have h1 : 130 * oneRowOutCap k δ n + 520 * K + 65 * K * K + 620 ≤
        (200 * K * K + 1200 * K + 3000) * S := by
      unfold oneRowOutCap
      have h2 : (200 * K * K + 1200 * K + 3000) * S =
          200 * (K * K) * S + 1200 * K * S + 3000 * S := by first | (clear_value *; ring1) | ring
      have h3 : 1200 * K ≤ 1200 * K * S := Nat.le_mul_of_pos_right _ hS
      have h4 : 200 * (K * K) ≤ 200 * (K * K) * S := Nat.le_mul_of_pos_right _ hS
      have h5 : 130 * (2 * n + 4 * K + K * K + 10) + 520 * K + 65 * K * K + 620 =
          260 * n + 1040 * K + 195 * (K * K) + 1920 := by first | (clear_value *; ring1) | ring
      have h6 : 260 * n + 1920 ≤ 3000 * S := by dsimp only [S]; wr_omega
      change 130 * (2 * n + 4 * K + K * K + 10) + 520 * K + 65 * K * K + 620 ≤ _
      rw [h2, h5]; wr_omega
    have h2 : numRows * (130 * oneRowOutCap k δ n + 520 * K + 65 * K * K + 620) ≤
        gfNumRowsBound k δ * (200 * K * K + 1200 * K + 3000) * S := by
      calc _ ≤ numRows * ((200 * K * K + 1200 * K + 3000) * S) := Nat.mul_le_mul_left numRows h1
        _ = numRows * (200 * K * K + 1200 * K + 3000) * S := by first | (clear_value *; ring1) | ring
        _ ≤ gfNumRowsBound k δ * (200 * K * K + 1200 * K + 3000) * S :=
            Nat.mul_le_mul_right S (Nat.mul_le_mul_right _ hrow_b)
    exact Nat.add_le_add_right h2 160
  have hgrt_le : gfGenRowTableCost k δ ≤ gfGenRowTableCost k δ * S := Nat.le_mul_of_pos_right _ hS
  have hrf : gfRunFindCost k δ n m =
      gfGenSubTableCost h' K + (40 * k + 20) + (14 * n + 10) + (115 * n + 40) +
        gfFindWitnessCost n m k δ + numSub * trySliceSize n m + 300 := rfl
  have hpp2 : gfPrepPhase2Cost k δ n m =
      gfGenRowTableCost k δ + (n + 1 + (m + m) + (m + m)) + Wram.incBuildCost n m + 200 := rfl
  have hrbe : gfRunBuildEmitCost k δ n m h =
      gfBranchForestCost n m K + gfAssembleCliqueCost n h K + gfEmitAllRowsCost k δ n + 420 := rfl
  have hlin : 20 + 14 * n + 10 + 115 * n + 40 + 300 + (n + 1 + (m + m) + (m + m)) +
      (181 * m + 30 * n + 140) + 200 + (260 * n + 140 * m + 300) + (120 * n + 200 + (65 * n + 120) + 60) +
      420 + 200 + 290 + 160 ≤ 4900 * S := by
    have h4900 : 4900 * S = 4900 * n + 4900 * m + 4900 := by dsimp only [S]; ring
    wr_linarith only [h4900]
  rw [hrf, hpp2, hrbe]
  unfold gfAssembleCliqueCost gfAssembleMatchedCost gfAssembleUnmatchedCost gfBranchForestCost Wram.incBuildCost
  have hbud_ge :
      gfGenRowTableCost k δ * S +
      gfNumSubBound k δ * (2000 * (k + 1) + 300 * K + 900) * S +
      gfNumRowsBound k δ * (200 * K * K + 1200 * K + 3000) * S +
      (100 * K * K + 60 * K + 100) * S +
      1140 * K * S + 4900 * S ≤ genericFolioBudConst k δ * S := by
    unfold genericFolioBudConst
    have hexp : (gfGenRowTableCost k δ + gfRowGenScratch k δ + gfRowTblBound k δ + 2 ^ (K * K) +
        gfNumSubBound k δ * (2000 * (k + 1) + 300 * K + 900) +
        gfNumRowsBound k δ * (200 * K * K + 1200 * K + 3000) +
        100 * K * K + 1200 * K + 5000) * S =
      gfGenRowTableCost k δ * S + (gfRowGenScratch k δ + gfRowTblBound k δ + 2 ^ (K * K)) * S +
      gfNumSubBound k δ * (2000 * (k + 1) + 300 * K + 900) * S +
      gfNumRowsBound k δ * (200 * K * K + 1200 * K + 3000) * S +
      (100 * K * K + 60 * K + 100) * S + 1140 * K * S + 4900 * S := by first | (clear_value *; ring1) | ring
    dsimp only [K] at hexp ⊢
    rw [hexp]
    have h0 : 0 ≤ (gfRowGenScratch k δ + gfRowTblBound k δ + 2 ^ ((k + δ) * (k + δ))) * S := Nat.zero_le _
    wr_linarith only [h0]
  have h1140K : 1140 * K ≤ 1140 * K * S := Nat.le_mul_of_pos_right _ hS
  have hkK : k ≤ K := by dsimp only [K]; wr_omega
  wr_linarith

lemma genericFolio_space_le (k δ n m : ℕ) :
    6 + gfFindSpace k δ n m + gfBuildEmitSpace k δ n m + genericFolioOutCap k δ n ≤
      genericFolioBudConst k δ * (n + m + 1) := by
  wr_set S := n + m + 1
  have hS : 1 ≤ S := by wr_omega
  wr_set K := k + δ
  wr_set h' := 2 * k + δ
  wr_set numSub := (subsetsOfSize h' K).length
  wr_set numRows := (allCanonicalRowSpecs k δ).length
  have hsub_b : numSub ≤ gfNumSubBound k δ := subsetsOfSize_length_le_bound k δ
  have hrow_b : numRows ≤ gfNumRowsBound k δ := allCanonicalRowSpecs_length_le_bound k δ
  have hrt_b : (rowTable k δ).length ≤ gfRowTblBound k δ := rowTable_length_le_bound k δ
  have hts_le : trySliceSize n m ≤ 15 * S := by unfold trySliceSize Flow.flowSpace; dsimp only [S]; wr_omega
  have hsub_sp : numSub * K + numSub * trySliceSize n m ≤
      gfNumSubBound k δ * (2000 * (k + 1) + 300 * K + 900) * S := by
    have h1 : numSub * K ≤ numSub * (K * S) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hS)
    have h2 : numSub * trySliceSize n m ≤ numSub * (15 * S) := Nat.mul_le_mul_left _ hts_le
    have h3 : numSub * (K * S) + numSub * (15 * S) = numSub * (K + 15) * S := by ring
    have h4 : numSub * (K + 15) * S ≤ gfNumSubBound k δ * (2000 * (k + 1) + 300 * K + 900) * S :=
      Nat.mul_le_mul_right S (Nat.mul_le_mul hsub_b (by wr_omega))
    wr_omega
  have hout_sp : genericFolioOutCap k δ n ≤
      gfNumRowsBound k δ * (200 * K * K + 1200 * K + 3000) * S + 1 := by
    unfold genericFolioOutCap oneRowOutCap
    have h1 : 2 * n + 4 * K + K * K + 10 ≤ (200 * K * K + 1200 * K + 3000) * S := by
      have h2 : (200 * K * K + 1200 * K + 3000) * S =
          200 * (K * K) * S + 1200 * K * S + 3000 * S := by ring
      have h3 : K * K ≤ 200 * (K * K) * S := le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ hS)
      have h4 : 4 * K ≤ 1200 * K * S := le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ hS)
      have h5 : 2 * n + 10 ≤ 3000 * S := by dsimp only [S]; wr_omega
      rw [h2]; wr_omega
    have h2 : numRows * (2 * n + 4 * K + K * K + 10) ≤
        gfNumRowsBound k δ * (200 * K * K + 1200 * K + 3000) * S := by
      calc _ ≤ numRows * ((200 * K * K + 1200 * K + 3000) * S) := Nat.mul_le_mul_left numRows h1
        _ = numRows * (200 * K * K + 1200 * K + 3000) * S := by ring
        _ ≤ gfNumRowsBound k δ * (200 * K * K + 1200 * K + 3000) * S :=
            Nat.mul_le_mul_right S (Nat.mul_le_mul_right _ hrow_b)
    exact Nat.add_le_add_right h2 1
  have hrscr_le : gfRowGenScratch k δ ≤ gfRowGenScratch k δ * S := Nat.le_mul_of_pos_right _ hS
  have hrt_le : (rowTable k δ).length ≤ gfRowTblBound k δ * S := le_trans hrt_b (Nat.le_mul_of_pos_right _ hS)
  have hK2_le : K * K ≤ 100 * K * K * S := by
    have h1 : K * K ≤ 100 * K * K := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
    exact le_trans h1 (Nat.le_mul_of_pos_right _ hS)
  have hK_le : 11 * K ≤ 1200 * K * S := le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ hS)
  have hlin : 6 + 4 * n + (m + m) + 4 + 2 + (n + 1 + (m + m) + (m + m)) + 6 * n + 6 + 1 ≤ 5000 * S := by
    have h5000 : 5000 * S = 5000 * n + 5000 * m + 5000 := by dsimp only [S]; ring
    wr_linarith only [h5000]
  have hbud_ge :
      gfRowGenScratch k δ * S + gfRowTblBound k δ * S +
      gfNumSubBound k δ * (2000 * (k + 1) + 300 * K + 900) * S +
      gfNumRowsBound k δ * (200 * K * K + 1200 * K + 3000) * S +
      100 * K * K * S + 1200 * K * S + 5000 * S ≤ genericFolioBudConst k δ * S := by
    unfold genericFolioBudConst
    have hexp : (gfGenRowTableCost k δ + gfRowGenScratch k δ + gfRowTblBound k δ + 2 ^ (K * K) +
        gfNumSubBound k δ * (2000 * (k + 1) + 300 * K + 900) +
        gfNumRowsBound k δ * (200 * K * K + 1200 * K + 3000) +
        100 * K * K + 1200 * K + 5000) * S =
      (gfGenRowTableCost k δ + 2 ^ (K * K)) * S +
      gfRowGenScratch k δ * S + gfRowTblBound k δ * S +
      gfNumSubBound k δ * (2000 * (k + 1) + 300 * K + 900) * S +
      gfNumRowsBound k δ * (200 * K * K + 1200 * K + 3000) * S +
      100 * K * K * S + 1200 * K * S + 5000 * S := by ring
    dsimp only [K] at hexp ⊢
    rw [hexp]
    have h0 : 0 ≤ (gfGenRowTableCost k δ + 2 ^ ((k + δ) * (k + δ))) * S := Nat.zero_le _
    wr_linarith only [h0]
  unfold gfFindSpace gfBuildEmitSpace gfPrepPhase2Space gfPhase3Space
  dsimp only [K, h', numSub] at *
  wr_omega

lemma gf_flatten_split_at {ls : List (List ℕ)} {K i : ℕ}
    (hlen : ∀ l ∈ ls, l.length = K) (hi : i < ls.length) :
    ls.flatten = (ls.take i).flatten ++ ls[i]'hi ++ (ls.drop (i + 1)).flatten ∧
    (ls.take i).flatten.length = i * K := by
  have hsplit : ls = ls.take i ++ [ls[i]'hi] ++ ls.drop (i + 1) := by
    calc ls = ls.take i ++ ls.drop i := (List.take_append_drop i ls).symm
      _ = ls.take i ++ (ls[i]'hi :: ls.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
      _ = ls.take i ++ [ls[i]'hi] ++ ls.drop (i + 1) := by simp
  refine ⟨?_, ?_⟩
  · calc ls.flatten = (ls.take i ++ [ls[i]'hi] ++ ls.drop (i + 1)).flatten := congrArg List.flatten hsplit
      _ = (ls.take i).flatten ++ ls[i]'hi ++ (ls.drop (i + 1)).flatten := by
          rw [List.flatten_append, List.flatten_append, List.flatten_singleton]
  · rw [List.length_flatten]
    have hmap : (ls.take i).map List.length = List.replicate i K := by
      refine List.ext_getElem (by simp; wr_omega) fun j hj1 hj2 => ?_
      simp only [List.getElem_map, List.getElem_take, List.getElem_replicate]
      exact hlen _ (List.getElem_mem (by simp at hj1; wr_omega))
    rw [hmap, List.sum_replicate, smul_eq_mul]

lemma genericFolioBudConst_bounds (k δ : ℕ) :
    let K := k + δ
    5000 ≤ genericFolioBudConst k δ ∧
    (2 * k + δ) + K + 2 ≤ genericFolioBudConst k δ ∧
    (subsetsOfSize (2 * k + δ) K).length + 1 ≤ genericFolioBudConst k δ ∧
    (allCanonicalRowSpecs k δ).length + 2 ^ (K * K) + 2 ≤ genericFolioBudConst k δ ∧
    K * K + 4 * K + 10 ≤ genericFolioBudConst k δ := by
  have hsub := subsetsOfSize_length_le_bound k δ
  have hrow := allCanonicalRowSpecs_length_le_bound k δ
  unfold genericFolioBudConst
  dsimp only
  have h1 : gfNumSubBound k δ ≤ gfNumSubBound k δ * (2000 * (k + 1) + 300 * (k + δ) + 900) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have h2 : gfNumRowsBound k δ ≤ gfNumRowsBound k δ * (200 * (k + δ) * (k + δ) + 1200 * (k + δ) + 3000) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hK2 : (k + δ) * (k + δ) ≤ 100 * (k + δ) * (k + δ) := by
    have : 100 * (k + δ) * (k + δ) = 100 * ((k + δ) * (k + δ)) := by ring
    wr_omega
  generalize (2 ^ ((k + δ) * (k + δ)) : ℕ) = pw
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩


end

end MinorDecomp
