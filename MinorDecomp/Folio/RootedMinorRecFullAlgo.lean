module

public import MinorDecomp.Folio.RootedMinorRecFullLift
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Model-Mode Recursion for Lemma 14.1 (`RootedMinorRecFullAlgo`)

Completes the Word-RAM recursion of **Lemma 14.1** in full model mode
(`rootedFolioSpec w (rmFullRecBudget f C_gf T_eb T_tc tLb C_roc)`):
1. `rmFullStep_budget_arith`: proves that the total space and step cost of all recursive-step
   sub-stages (`rmFullEvalBoundsProg`, `linkedBag`, `rmFullPrepProg`, `rmModLoopProg`,
   `rmFullSolveJProg`, `rmFullLiftWrapProg`) fit inside `rmFullRecBudget ... (a, d) G.size`.
2. `rmFullStepTailProg` / `rmFullStepTail_meets`: executes `rmModLoopProg`, `rmFullSolveJProg`,
   and `rmFullLiftWrapProg`, applies `folioTable_lift_of_compact_full` and
   `rmFullPrep_collapse_block`, and returns `vEnd`.
3. `rmFullStepProg` / `rmFullStep_meets`: executes `rmFullEvalBoundsProg`, `linkedBag`,
   `rmFullPrepProg`, and `rmFullStepTailProg` for `a ≥ 1`.
4. `rmRecFullProg` / `rmRecFull_meets`: dispatches `a = 0` (`rmFullBaseProg`) vs `a ≥ 1`
   (`rmFullStepProg`), proved against `rootedFolioSpec` by strong induction on `X.length`
   (`WordRAM.meets_of_below`).
5. `rmRecFullMod` / `rmRecFullMod_noRand`: deterministic linkable `Module String` bundling all
   model-mode recursion procedures (`RootedMinorRecFullParts`, `RootedMinorRecFullLift`,
   `RootedMinorRecFullAlgo`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Local helpers -/

private lemma free_split_fa (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_two_fa (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list, List.replicate_succ]

private lemma pt_le_block_fa (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

private lemma block_merge_fa {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma compOff_N_len_lt_fa {G : Graph} {Ω R : Finset ℕ} {k numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ}
    (hLinked : IsLinkedBag G Ω R k) (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N) :
    ∀ c < numC, (N c).length < k := by
  intro c hc
  obtain ⟨w, hw_lt, hwR, hLw⟩ := hComp.2.2.2.2.2.1 c hc
  have hsub : (N c).toFinset ⊆ omittedCompNbrs G R w := by
    intro p hp
    obtain ⟨_, hpR, u, hu_lt, huR, hLu, hadj⟩ :=
      ((hComp.2.2.2.2.2.2.2 c hc).2 p).mp (List.mem_toFinset.mp hp)
    rw [mem_omittedCompNbrs_iff ⟨hw_lt, hwR⟩]
    exact ⟨hpR, u, ⟨hu_lt, huR⟩,
      (hComp.2.2.2.2.1 w hw_lt hwR u hu_lt huR).mp (hLw.trans hLu.symm), hadj⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hComp.2.2.2.2.2.2.2 c hc).1] at hcard
  exact lt_of_le_of_lt hcard (hLinked.2.2.1 w hw_lt hwR)

private lemma rmCliqueSpaceConst_mono_g (C_gf : ℕ × ℕ → ℕ) {a d g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) :
    rmCliqueSpaceConst C_gf a d g₁ ≤ rmCliqueSpaceConst C_gf a d g₂ := by
  dsimp only [rmCliqueSpaceConst]
  have hsq : g₁ * g₁ ≤ g₂ * g₂ := Nat.mul_le_mul hg hg
  wr_omega

private lemma rmCliqueCostConst_mono_hg (C_gf : ℕ × ℕ → ℕ) {a d h₁ h₂ g₁ g₂ : ℕ}
    (hh : h₁ ≤ h₂) (hg : g₁ ≤ g₂) :
    rmCliqueCostConst C_gf a d h₁ g₁ ≤ rmCliqueCostConst C_gf a d h₂ g₂ := by
  dsimp only [rmCliqueCostConst]
  have hsq : g₁ * g₁ ≤ g₂ * g₂ := Nat.mul_le_mul hg hg
  wr_omega

private lemma rmFullPrepSpaceMax_le_lin (eB n m a tblCap : ℕ) :
    rmFullPrepSpaceMax eB n m a tblCap ≤
      (6 * (eB * eB) + eB + a + 55) * (n + m + 1) + tblCap := by
  wr_set S := n + m + 1
  have hS : 1 ≤ S := by dsimp only [S]; wr_omega
  have hph : phase1Space n m ≤ 10 * n + 10 * m + 10 := by unfold phase1Space; wr_omega
  have hbk : bucketSpace n m n ≤ 10 * n + 10 * m + 10 := by unfold bucketSpace; wr_omega
  have h1 : 6 * (n * (eB * eB)) ≤ 6 * (eB * eB) * S := by
    rw [show 6 * (n * (eB * eB)) = 6 * (eB * eB) * n by ring]
    exact Nat.mul_le_mul_left _ (by dsimp only [S]; wr_omega)
  have h2 : n * eB ≤ eB * S := by
    rw [Nat.mul_comm n eB]; exact Nat.mul_le_mul_left _ (by dsimp only [S]; wr_omega)
  have h3 : a ≤ a * S := Nat.le_mul_of_pos_right a hS
  have h4 : (6 * (eB * eB) + eB + a + 55) * S =
      6 * (eB * eB) * S + eB * S + a * S + 55 * S := by ring
  have hbody : rmFullPrepSpaceMax eB n m a tblCap =
      32 + phase1Space n m + bucketSpace n m n + a + 7 * n + 10 * m +
      6 * (n * (eB * eB)) + n * eB + tblCap := by
    dsimp only [rmFullPrepSpaceMax, rmFullPrepSpace]; ring
  have hS_eq : S = n + m + 1 := rfl
  wr_linarith only [hph, hbk, h1, h2, h3, h4, hbody, hS_eq]

private lemma rmFullPrepCost_le_lin (n m a : ℕ) :
    rmFullPrepCost n m a ≤ (45 * a + 3500) * (n + m + 1) := by
  wr_set S := n + m + 1
  have hS : 1 ≤ S := by dsimp only [S]; wr_omega
  dsimp only [rmFullPrepCost, phase1Cost, bucketCost, adjBuildCost, buildNamedXCost,
    Wram.incBuildCost, Wram.inducedSubgraphCost, Wram.compOffCost]
  have ha : 45 * a ≤ 45 * a * S := Nat.le_mul_of_pos_right _ hS
  have hd : (45 * a + 3500) * S = 45 * a * S + 3500 * S := by ring
  rw [hd]; dsimp only [S] at ha ⊢; wr_omega

/-! ## Section 1: Master step budget arithmetic (`rmFullStep_budget_arith`) -/

theorem rmFullStep_budget_arith
    {f C_gf : ℕ × ℕ → ℕ} {T_eb T_tc tLb : ℕ → ℕ}
    {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hroc_al : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    {G J : Graph} {R : Finset ℕ} {a d numC eMax : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (ha1 : 1 ≤ a) (hG : G.IsValid)
    (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    (hNlt : ∀ c < numC, (N c).length < a)
    (heMax : eMax ≤ rmModMaxBound f a d)
    (hJn : J.n ≤ G.n + numC * rmModMaxBound f a d)
    (hJm : J.m ≤ G.m + numC * (rmModMaxBound f a d * rmModMaxBound f a d)) :
    let eB := rmModMaxBound f a d
    let tc := rmModTblCapConst a d
    let tblCap := tc * (G.size + 1)
    let T_full := rmFullRecBudget f C_gf T_eb T_tc tLb C_roc
    let T_sub := rmModSubBudget T_full a d
    let g := 3 * a + d
    let h := max (eMax + 1) (max 2 (g * a))
    let K := a + d
    let trCap := 1 + K + J.m
    let jnCap := K * K
    let eCap := trCap + tblCap
    let workSz := liftOneWitnessWorkSize J.n G.n numC K jnCap trCap jnCap eCap a (max a eB) tblCap
    let sp0 := rmModLoopRemSpace T_sub a d eB G L N numC 0
    let ct0 := rmModLoopRemCost T_sub a d eB G L N numC 0
    2 + rmFullEvalBoundsSpace T_eb T_tc a d + tLb a * (G.size + 1) +
      rmFullPrepSpaceMax eB G.n G.m a tblCap + sp0 +
      rmSolveRowsOrCliqueSpace T_roc C_gf a d h g J.n J.size +
      (8 + tblCap + 1 + workSz) ≤ T_full (a, d) G.size ∧
    rmFullEvalBoundsCost T_eb T_tc a d + tLb a * (G.size + 1) + rmFullPrepCost G.n G.m a +
      (ct0 + 35 * numC + 140) +
      (rmSolveRowsOrCliqueCost T_roc C_gf a d h g J.n J.size + 160) +
      (rmLiftCostConst f a d * (G.size + 1) + 720) + 400 ≤ T_full (a, d) G.size ∧
    rmFullLocalLinConst f C_gf T_eb T_tc tLb (a, d) * (G.size + 1) ≤ T_full (a, d) G.size := by
  intro eB tc tblCap T_full T_sub g h K trCap jnCap eCap workSz sp0 ct0
  wr_set S := G.size + 1
  have hS_pos : 1 ≤ S := by dsimp only [S]; wr_omega
  have hszG : G.size = G.n + G.m := rfl
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hGn_le : G.n ≤ S := by dsimp only [S]; wr_omega
  have hGm_le : G.m ≤ S := by dsimp only [S]; wr_omega
  wr_set hMax := rmFullHMax f a d
  wr_set jScale := rmFullJScale f a d
  have hma : max 1 a = a := Nat.max_eq_right ha1
  have hh_le : h ≤ hMax := by
    dsimp only [h, hMax, rmFullHMax, g, eB]
    rw [hma]
    exact max_le (le_trans (Nat.add_le_add_right heMax 1) (le_max_left _ _)) (le_max_right _ _)
  have hg_le : g ≤ hMax := by
    have hga : g ≤ g * a := Nat.le_mul_of_pos_right g ha1
    have h1 : g * a ≤ hMax := by
      dsimp only [hMax, rmFullHMax, g]; rw [hma]; exact le_trans (le_max_right 2 _) (le_max_right _ _)
    exact le_trans hga h1
  change J.n ≤ G.n + numC * eB at hJn
  change J.m ≤ G.m + numC * (eB * eB) at hJm
  have hJn_le_S : J.n ≤ jScale * S := by
    have h1 : numC * eB ≤ G.n * eB := Nat.mul_le_mul_right eB hnumC_le
    have h2 : G.n * eB ≤ eB * S := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hGn_le
    have h3 : (1 + eB) * S = S + eB * S := by ring
    have h4 : 1 + eB ≤ jScale := by dsimp only [jScale, rmFullJScale, eB]; wr_omega
    exact le_trans (by wr_omega) (le_trans (by wr_omega : G.n + G.n * eB ≤ (1 + eB) * S) (Nat.mul_le_mul_right S h4))
  have hJm_le_S : J.m ≤ jScale * S := by
    have h1 : numC * (eB * eB) ≤ G.n * (eB * eB) := Nat.mul_le_mul_right _ hnumC_le
    have h2 : G.n * (eB * eB) ≤ (eB * eB) * S := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hGn_le
    have h3 : (1 + eB * eB) * S = S + (eB * eB) * S := by ring
    have h4 : 1 + eB * eB ≤ jScale := by dsimp only [jScale, rmFullJScale, eB]; wr_omega
    exact le_trans (by wr_omega) (le_trans (by wr_omega : G.m + G.n * (eB * eB) ≤ (1 + eB * eB) * S) (Nat.mul_le_mul_right S h4))
  have hJsz1_le : J.size + 1 ≤ jScale * S := by
    have h1 : numC * eB ≤ G.n * eB := Nat.mul_le_mul_right eB hnumC_le
    have h2 : numC * (eB * eB) ≤ G.n * (eB * eB) := Nat.mul_le_mul_right _ hnumC_le
    have h3 : G.n * eB ≤ eB * S := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hGn_le
    have h4 : G.n * (eB * eB) ≤ (eB * eB) * S := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hGn_le
    have h5 : jScale * S = (eB * eB) * S + eB * S + S := by
      dsimp only [jScale, rmFullJScale, eB]; ring
    have h6 : J.size = J.n + J.m := rfl
    have hS_eq : S = G.n + G.m + 1 := rfl
    wr_linarith only [hJn, hJm, h1, h2, h3, h4, h5, h6, hS_eq]
  have hJsz_le : J.size ≤ jScale * S := by wr_omega
  wr_set ss := (List.range numC).map fun i => (bucketPieceGraph G L N numC i).size
  have hss_len : ss.length ≤ G.size + 1 := by simp only [ss, List.length_map, List.length_range]; wr_omega
  have hsum_sz : ss.sum ≤ a * G.size := sum_piece_sizes_le hComp ha1 hNlt
  have hss_sum_a2 : (ss.map (· + 1)).sum ≤ (a + 2) * (G.size + 1) := by
    have hadd1 : ∀ l : List ℕ, (l.map (· + 1)).sum = l.sum + l.length := fun l => by
      induction l with | nil => simp | cons x xs ih => simp [ih]; wr_omega
    rw [hadd1]; simp only [ss, List.length_map, List.length_range] at hsum_sz ⊢
    have : numC ≤ G.size := by wr_omega
    wr_nlinarith
  have hstep := rmFullRecBudget_step_ge (f := f) (C_gf := C_gf) (T_eb := T_eb) (T_tc := T_tc)
    (tLb := tLb) hroc_al ha1 hh_le hJsz_le ss hss_len hss_sum_a2
  dsimp only at hstep
  have hss_map : ss.map (rmModSubBudget T_full a d) =
      (List.range numC).map fun i => T_sub (bucketPieceGraph G L N numC i).size := by
    simp [ss, T_sub, List.map_map, Function.comp_def]
  rw [show rmFullRecBudget f C_gf T_eb T_tc tLb C_roc = T_full from rfl] at hstep
  rw [hss_map] at hstep
  wr_set sumT := ((List.range numC).map fun i => T_sub (bucketPieceGraph G L N numC i).size).sum
  wr_set Lc := rmFullLocalLinConst f C_gf T_eb T_tc tLb (a, d)
  have hLc_step : Lc * S ≤ T_full (a, d) G.size := by
    dsimp only [Lc, S, sumT] at hstep ⊢; wr_omega
  -- Bound each space piece
  have hprepSp : rmFullPrepSpaceMax eB G.n G.m a tblCap ≤
      (6 * (eB * eB) + eB + a + tc + 55) * S := by
    have h1 := rmFullPrepSpaceMax_le_lin eB G.n G.m a tblCap
    have h2 : (6 * (eB * eB) + eB + a + tc + 55) * S =
        (6 * (eB * eB) + eB + a + 55) * S + tc * S := by ring
    have hS_eq : G.n + G.m + 1 = S := rfl
    have htbl_eq : tblCap = tc * S := rfl
    rw [hS_eq, htbl_eq] at h1
    rw [htbl_eq]
    wr_linarith only [h1, h2]
  have hsp0_le : sp0 ≤ (rmModRealSpaceBound a d eB + 4 * a + 2) * S + sumT := by
    have h1 := rmModLoopRemSpace_zero_le T_sub a d eB G L N numC
    have hrb := rmModRealSpaceBase_le_bound a d eB
    have h2 : numC * (2 + a + rmModRealSpaceBase a d eB) ≤
        (rmModRealSpaceBound a d eB + a + 2) * S := by
      have hm1 : numC * (2 + a + rmModRealSpaceBase a d eB) ≤ S * (2 + a + rmModRealSpaceBound a d eB) :=
        Nat.mul_le_mul (by wr_omega) (by wr_omega)
      have hm2 : S * (2 + a + rmModRealSpaceBound a d eB) = (rmModRealSpaceBound a d eB + a + 2) * S := by ring
      wr_omega
    have h3 : 3 * ss.sum ≤ 3 * a * S := by
      have : 3 * (a * G.size) ≤ 3 * a * S := by
        rw [show 3 * (a * G.size) = 3 * a * G.size by ring]
        exact Nat.mul_le_mul_left _ (by dsimp only [S]; wr_omega)
      wr_omega
    have h4 : (rmModRealSpaceBound a d eB + 4 * a + 2) * S =
        (rmModRealSpaceBound a d eB + a + 2) * S + 3 * a * S := by ring
    dsimp only [sp0, ss, sumT] at h1 h3 ⊢; wr_omega
  have hsolveSp : rmSolveRowsOrCliqueSpace T_roc C_gf a d h g J.n J.size ≤
      2 + T_roc (h, a, d) J.size + jScale * rmCliqueSpaceConst C_gf a d hMax * S := by
    unfold rmSolveRowsOrCliqueSpace
    have h1 := cliqueToTableSpace_le_const C_gf a d g J.n J.size (by unfold Graph.size; wr_omega)
    have h2 := rmCliqueSpaceConst_mono_g C_gf (a := a) (d := d) hg_le
    have h3 := Nat.mul_le_mul h2 hJsz1_le
    have h4 : rmCliqueSpaceConst C_gf a d hMax * (jScale * S) =
        jScale * rmCliqueSpaceConst C_gf a d hMax * S := by ring
    wr_omega
  have hworkSp : workSz ≤ rmLiftWorkConst f a d * S := by
    simpa only [workSz, K, trCap, jnCap, eCap, tblCap, tc, eB, S, hszG] using
      liftOneWitnessWorkSize_le_const f a d G.n G.m numC J.n J.m hnumC_le
        (by simpa [S, hszG] using hJn_le_S) (by simpa [S, hszG] using hJm_le_S)
  have hsp_const : T_eb (Nat.pair a d) + T_tc (Nat.pair a d) + tLb a +
      (6 * (eB * eB) + eB + a + tc + 55) + (rmModRealSpaceBound a d eB + 4 * a + 2) +
      jScale * rmCliqueSpaceConst C_gf a d hMax + tc + rmLiftWorkConst f a d + 20 ≤ Lc := by
    dsimp only [Lc, rmFullLocalLinConst, eB, hMax, jScale, tc]
    generalize (2 ^ ((a + d) * (a + d))) = _pow2
    have hdist : jScale * (rmCliqueSpaceConst C_gf a d hMax + rmCliqueCostConst C_gf a d hMax hMax) =
        jScale * rmCliqueSpaceConst C_gf a d hMax + jScale * rmCliqueCostConst C_gf a d hMax hMax := by ring
    dsimp only [jScale, hMax] at hdist; wr_omega
  have hsp_tot : 2 + rmFullEvalBoundsSpace T_eb T_tc a d + tLb a * S +
      rmFullPrepSpaceMax eB G.n G.m a tblCap + sp0 +
      rmSolveRowsOrCliqueSpace T_roc C_gf a d h g J.n J.size +
      (8 + tblCap + 1 + workSz) ≤ Lc * S + T_roc (h, a, d) J.size + sumT := by
    have hmul := Nat.mul_le_mul_right S hsp_const
    have heb_S : T_eb (Nat.pair a d) ≤ T_eb (Nat.pair a d) * S := Nat.le_mul_of_pos_right _ hS_pos
    have htc_S : T_tc (Nat.pair a d) ≤ T_tc (Nat.pair a d) * S := Nat.le_mul_of_pos_right _ hS_pos
    have h20_S : 20 ≤ 20 * S := Nat.le_mul_of_pos_right _ hS_pos
    have hdist : (T_eb (Nat.pair a d) + T_tc (Nat.pair a d) + tLb a +
        (6 * (eB * eB) + eB + a + tc + 55) + (rmModRealSpaceBound a d eB + 4 * a + 2) +
        jScale * rmCliqueSpaceConst C_gf a d hMax + tc + rmLiftWorkConst f a d + 20) * S =
        T_eb (Nat.pair a d) * S + T_tc (Nat.pair a d) * S + tLb a * S +
        (6 * (eB * eB) + eB + a + tc + 55) * S + (rmModRealSpaceBound a d eB + 4 * a + 2) * S +
        jScale * rmCliqueSpaceConst C_gf a d hMax * S + tc * S + rmLiftWorkConst f a d * S + 20 * S := by ring
    unfold rmFullEvalBoundsSpace
    have htc_eq : tblCap = tc * S := rfl
    wr_linarith only [hprepSp, hsp0_le, hsolveSp, hworkSp, hmul, hdist, heb_S, htc_S, h20_S, htc_eq]
  -- Bound each cost piece
  have hprepCt : rmFullPrepCost G.n G.m a ≤ (45 * a + 3500) * S := by
    simpa [S, hszG] using rmFullPrepCost_le_lin G.n G.m a
  have hct0_le : ct0 ≤
      (rmModRealCostBound a d eB + 170 * (eB * eB) + 14 * eB + 310 * a + 17 * tc + 1460) * S + sumT := by
    have h1 := rmModLoopRemCost_zero_le T_sub a d eB G L N numC
    have hrb := rmModRealCostBase_le_bound a d eB
    have htbl := rmModLoopTblRem_le_const hG hComp hNlt (d := d)
    rw [rmModLoopTblRem_zero_eq] at htbl
    have h2 : numC * (rmModRealCostBase a d eB + 170 * (eB * eB) + 14 * eB + 90 * a + 1460) ≤
        (rmModRealCostBound a d eB + 170 * (eB * eB) + 14 * eB + 90 * a + 1460) * S := by
      have hm1 := Nat.mul_le_mul (show numC ≤ S by wr_omega)
        (show rmModRealCostBase a d eB + 170 * (eB * eB) + 14 * eB + 90 * a + 1460 ≤
          rmModRealCostBound a d eB + 170 * (eB * eB) + 14 * eB + 90 * a + 1460 by wr_omega)
      rw [Nat.mul_comm S] at hm1; exact hm1
    have h3 : 220 * ss.sum ≤ 220 * a * S := by
      have : 220 * (a * G.size) ≤ 220 * a * S := by
        rw [show 220 * (a * G.size) = 220 * a * G.size by ring]
        exact Nat.mul_le_mul_left _ (by dsimp only [S]; wr_omega)
      wr_omega
    have h4 : 17 * ((List.range numC).map fun i => folioTableEncBound a d (bucketPieceGraph G L N numC i).size).sum ≤
        17 * tc * S := by
      have := Nat.mul_le_mul_left 17 htbl
      rw [← Nat.mul_assoc] at this; exact this
    have h5 : (rmModRealCostBound a d eB + 170 * (eB * eB) + 14 * eB + 310 * a + 17 * tc + 1460) * S =
        (rmModRealCostBound a d eB + 170 * (eB * eB) + 14 * eB + 90 * a + 1460) * S +
        220 * a * S + 17 * tc * S := by ring
    dsimp only [ct0, ss, sumT] at h1 h3 ⊢; wr_omega
  have hsolveCt : rmSolveRowsOrCliqueCost T_roc C_gf a d h g J.n J.size ≤
      121 * T_roc (h, a, d) J.size + jScale * rmCliqueCostConst C_gf a d hMax hMax * S + 120 := by
    unfold rmSolveRowsOrCliqueCost
    have h1 := cliqueToTableCost_le_const C_gf a d h g J.n J.size (T_roc (h, a, d) J.size)
      (by unfold Graph.size; wr_omega)
    have h2 := rmCliqueCostConst_mono_hg C_gf (a := a) (d := d) hh_le hg_le
    have h3 := Nat.mul_le_mul h2 hJsz1_le
    have h4 : rmCliqueCostConst C_gf a d hMax hMax * (jScale * S) =
        jScale * rmCliqueCostConst C_gf a d hMax hMax * S := by ring
    wr_omega
  have hct_const : T_eb (Nat.pair a d) + T_tc (Nat.pair a d) + tLb a +
      (45 * a + 3500) +
      (rmModRealCostBound a d eB + 170 * (eB * eB) + 14 * eB + 310 * a + 17 * tc + 1460) +
      jScale * rmCliqueCostConst C_gf a d hMax hMax + rmLiftCostConst f a d + 2000 ≤ Lc := by
    dsimp only [Lc, rmFullLocalLinConst, eB, hMax, jScale, tc]
    generalize (2 ^ ((a + d) * (a + d))) = _pow2
    have hdist : jScale * (rmCliqueSpaceConst C_gf a d hMax + rmCliqueCostConst C_gf a d hMax hMax) =
        jScale * rmCliqueSpaceConst C_gf a d hMax + jScale * rmCliqueCostConst C_gf a d hMax hMax := by ring
    dsimp only [jScale, hMax] at hdist; wr_omega
  have hct_tot : rmFullEvalBoundsCost T_eb T_tc a d + tLb a * S + rmFullPrepCost G.n G.m a +
      (ct0 + 35 * numC + 140) +
      (rmSolveRowsOrCliqueCost T_roc C_gf a d h g J.n J.size + 160) +
      (rmLiftCostConst f a d * S + 720) + 400 ≤ Lc * S + 125 * T_roc (h, a, d) J.size + sumT := by
    have hmul := Nat.mul_le_mul_right S hct_const
    have heb_S : T_eb (Nat.pair a d) ≤ T_eb (Nat.pair a d) * S := Nat.le_mul_of_pos_right _ hS_pos
    have htc_S : T_tc (Nat.pair a d) ≤ T_tc (Nat.pair a d) * S := Nat.le_mul_of_pos_right _ hS_pos
    have h2000_S : 35 * numC + 1700 ≤ 2000 * S := by
      have hns : numC ≤ S := le_trans hnumC_le hGn_le
      wr_linarith only [hns, hS_pos]
    have hdist : (T_eb (Nat.pair a d) + T_tc (Nat.pair a d) + tLb a + (45 * a + 3500) +
        (rmModRealCostBound a d eB + 170 * (eB * eB) + 14 * eB + 310 * a + 17 * tc + 1460) +
        jScale * rmCliqueCostConst C_gf a d hMax hMax + rmLiftCostConst f a d + 2000) * S =
        T_eb (Nat.pair a d) * S + T_tc (Nat.pair a d) * S + tLb a * S + (45 * a + 3500) * S +
        (rmModRealCostBound a d eB + 170 * (eB * eB) + 14 * eB + 310 * a + 17 * tc + 1460) * S +
        jScale * rmCliqueCostConst C_gf a d hMax hMax * S + rmLiftCostConst f a d * S + 2000 * S := by ring
    unfold rmFullEvalBoundsCost
    have hroc_nn : 121 * T_roc (h, a, d) J.size ≤ 125 * T_roc (h, a, d) J.size := by wr_omega
    wr_linarith only [hprepCt, hct0_le, hsolveCt, hmul, heb_S, htc_S, h2000_S, hdist, hroc_nn]
  refine ⟨?_, le_trans hct_tot hstep, hLc_step⟩
  have h125 : Lc * S + T_roc (h, a, d) J.size + sumT ≤ Lc * S + 125 * T_roc (h, a, d) J.size + sumT := by wr_omega
  exact le_trans (le_trans hsp_tot h125) hstep

/-! ## Section 2: Recursive-step tail (`rmFullStepTailProg`) -/

/-- First half of the recursive-step tail: runs the model-mode component loop and solves `(J, X_J)`
via `rmFullSolveJProg`, returning `v1`. -/
wram_def rmFullStepTail1Prog (loopP solveJP : ℕ) (a, d, h1, numC) {
  lidPtr := mem[h1 + 7]
  xJPtr := lidPtr - a
  x := loopP(h1, d, numC)
  v1 := solveJP(h1, xJPtr, a, d)
  return v1
}

/-- Executes `rmFullStepTail1Prog` (`loopP` + `solveJP`), lifts the resulting folio table to
`(G, X)` via `rmFullLiftWrapProg`, and returns `vEnd`. -/
wram_def rmFullStepTailProg (tail1P liftWrapP : ℕ) (a, d, g, h1, eB, numC, tblCap, hp) {
  n := mem[g]
  m := mem[g + 1]
  stPtr := mem[h1 + 10]
  crN := mem[stPtr]
  h2 := h1 + 22 + n + 4 * m + 1
  v1 := tail1P(a, d, h1, numC)
  vEnd := liftWrapP(g, h1, h2, a, d, eB, numC, crN, tblCap, v1, hp)
  return vEnd
}

private def rmModLoopPostRestSolveJ (A : RmModArrs) (G C_R : Graph) (numC : ℕ) (L : List ℕ)
    (N : ℕ → List ℕ) (embRList : List ℕ) (H_rep : ℕ → Graph)
    (entries : ℕ → List (ConcreteRow × RowWitness)) (capV capE origVCap tblCap : ℕ) : Assn :=
  let V := adjOf (vertPairs L G.n numC)
  let embRfn := fun x => embRList.getD x 0
  (A.stPtr + 4 ↦ origVCap) * (A.stPtr + 5 ↦ (tblDataPrefix entries numC).length) *
  Assn.list A.vOwner (Wram.padList capV (vOwnerPrefix C_R N H_rep numC)) *
  Assn.list A.eSup (Wram.padList capE (eSupPrefix C_R H_rep numC)) *
  Assn.list A.eLocU (Wram.padList capE (eLocUPrefix C_R H_rep numC)) *
  Assn.list A.eLocV (Wram.padList capE (eLocVPrefix C_R H_rep numC)) *
  Assn.list A.repN (repNPrefix H_rep numC) *
  Assn.list A.repPrivOff (repPrivOffPrefix C_R N H_rep numC) *
  Assn.list A.portsData (portsPrefix N embRfn numC) *
  Assn.list A.origVOff (offsets numC (fun k => N k ++ V k)) *
  Assn.list A.origVData (origVDataPrefix G L N numC numC) *
  Assn.list A.tblOff (offsets numC (fun k => encodeFolioTable (entries k))) *
  Assn.list A.tblData (Wram.padList tblCap (tblDataPrefix entries numC))

private lemma rmModLoopPost_split_solveJ (A : RmModArrs) (G C_R : Graph) (numC : ℕ) (L : List ℕ)
    (N : ℕ → List ℕ) (embRList : List ℕ) (H_rep : ℕ → Graph)
    (entries : ℕ → List (ConcreteRow × RowWitness)) (capV capE origVCap tblCap hpEnd eMax : ℕ) :
    let J := compactGraph C_R numC N (fun x => embRList.getD x 0) H_rep
    rmModLoopPostStateMem A G C_R numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax =
      (A.stPtr ↦ J.n) * (A.stPtr + 1 ↦ J.m) * (A.stPtr + 2 ↦ hpEnd) * (A.stPtr + 3 ↦ eMax) *
      Assn.list A.outE (Wram.padList (capE + capE) (edgeCells J.edges)) *
      rmModLoopPostRestSolveJ A G C_R numC L N embRList H_rep entries capV capE origVCap tblCap := by
  dsimp only [rmModLoopPostStateMem, rmModLoopPostRestSolveJ]; ac_rfl

private def rmFullLiftGlueRestNoSt (A : RmModArrs) (h2 : ℕ) (G C_R : Graph) (M_1 : List ℕ)
    (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) (embRList : List ℕ)
    (H_rep : ℕ → Graph) (entries : ℕ → List (ConcreteRow × RowWitness))
    (capV capE origVCap tblCap eMax : ℕ) : Assn :=
  let embRfn := fun x => embRList.getD x 0
  let J := compactGraph C_R numC N embRfn H_rep
  let origV := Wram.inducedOrigV G M_1
  let E := adjOf (edgePairs G L numC)
  Assn.block h2 (2 + (G.m + G.m)) *
  Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length + G.m + G.n) *
  Assn.list A.nlist (targets numC N) *
  (A.eoff + (numC + 1) ↦ start E (numC + 1)) *
  Assn.list (A.elist + start E numC) (E numC) *
  Assn.list A.outE (Wram.padList (capE + capE) (edgeCells J.edges)) *
  (A.stPtr + 3 ↦ eMax) *
  (A.stPtr + 4 ↦ origVCap) * (A.stPtr + 5 ↦ (tblDataPrefix entries numC).length) *
  Assn.list (A.vOwner + J.n) (List.replicate (capV - J.n) 0) *
  Assn.list (A.eSup + J.m) (List.replicate (capE - J.m) 0) *
  Assn.list (A.eSup + capE + J.m) (List.replicate (capE - J.m) 0) *
  Assn.list (A.eLocU + J.m) (List.replicate (capE - J.m) 0) *
  Assn.list (A.eLocV + J.m) (List.replicate (capE - J.m) 0) *
  Assn.list (A.tblData + (tblDataPrefix entries numC).length)
    (List.replicate (tblCap - (tblDataPrefix entries numC).length) 0)

private lemma rmFullLiftGlueRest_split_st (A : RmModArrs) (h2 : ℕ) (G C_R : Graph) (M_1 : List ℕ)
    (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) (embRList : List ℕ)
    (H_rep : ℕ → Graph) (entries : ℕ → List (ConcreteRow × RowWitness))
    (capV capE origVCap tblCap hpEnd eMax : ℕ) :
    let J := compactGraph C_R numC N (fun x => embRList.getD x 0) H_rep
    rmFullLiftGlueRest A h2 G C_R M_1 numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax =
      (A.stPtr ↦ J.n) * (A.stPtr + 1 ↦ J.m) * (A.stPtr + 2 ↦ hpEnd) *
      rmFullLiftGlueRestNoSt A h2 G C_R M_1 numC L N embRList H_rep entries capV capE origVCap tblCap eMax := by
  dsimp only [rmFullLiftGlueRest, rmFullLiftGlueRestNoSt]; ac_rfl

private lemma rmFullPrep2InitState_split_loop (A : RmModArrs) (C_R : Graph) (origE : List ℕ)
    (numC capV capE portsCap origVCap tblCap hp0 : ℕ) :
    rmFullPrep2InitState A C_R origE numC capV capE portsCap origVCap tblCap hp0 =
      (A.stPtr + 6 ↦ 0) * (A.stPtr + 7 ↦ 0) *
      Assn.list (A.eSup + capE) (Wram.padList capE origE) *
      rmModLoopStateMem A numC capV capE portsCap origVCap tblCap C_R.edges hp0 0
        (List.replicate C_R.n 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0)
        [] [] [] [] [] [] [] := rfl

private lemma rmModLoopStateMem_split_st0 (A : RmModArrs) (numC capV capE portsCap origVCap tblCap : ℕ)
    (edges : List (ℕ × ℕ)) (hp0 eMax : ℕ)
    (vOwner eSup eLocU eLocV repN repPrivOff ports origVOff origVData tblOff tblData : List ℕ) :
    rmModLoopStateMem A numC capV capE portsCap origVCap tblCap edges hp0 eMax
      vOwner eSup eLocU eLocV repN repPrivOff ports origVOff origVData tblOff tblData =
    (A.stPtr ↦ vOwner.length) *
    (Assn.list A.outE (Wram.padList (capE + capE) (edgeCells edges)) *
     (A.stPtr + 1 ↦ edges.length) * (A.stPtr + 2 ↦ hp0) * (A.stPtr + 3 ↦ eMax) *
     (A.stPtr + 4 ↦ origVData.length) * (A.stPtr + 5 ↦ tblData.length) *
     Assn.list A.vOwner (Wram.padList capV vOwner) *
     Assn.list A.eSup (Wram.padList capE eSup) *
     Assn.list A.eLocU (Wram.padList capE eLocU) *
     Assn.list A.eLocV (Wram.padList capE eLocV) *
     Assn.list A.repN (Wram.padList numC repN) *
     Assn.list A.repPrivOff (Wram.padList numC repPrivOff) *
     Assn.list A.portsData (Wram.padList portsCap ports) *
     Assn.list A.origVOff (Wram.padList (numC + 1) origVOff) *
     Assn.list A.origVData (Wram.padList origVCap origVData) *
     Assn.list A.tblOff (Wram.padList (numC + 1) tblOff) *
     Assn.list A.tblData (Wram.padList tblCap tblData)) := by
  unfold rmModLoopStateMem; ac_rfl

private structure RmFullStepTailArgs where
  G : Graph
  X : List ℕ
  d : ℕ
  M_1 : List ℕ
  R : Finset ℕ
  numC : ℕ
  L : List ℕ
  N : ℕ → List ℕ
  g : ℕ
  h1 : ℕ
  h2 : ℕ
  hp : ℕ
  eB : ℕ
  tblCap : ℕ
  capV : ℕ
  capE : ℕ
  portsCap : ℕ
  origVCap : ℕ
  hp0 : ℕ
  A : RmModArrs
  remSp : ℕ
  remCt : ℕ
  r : ℕ

private def RmFullStepTailPre (w a0 : ℕ) (f C_gf : ℕ × ℕ → ℕ)
    (T_full : ℕ × ℕ → ℕ → ℕ) (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) (x : RmFullStepTailArgs) : Prop :=
  let G := x.G; let X := x.X; let d := x.d; let M_1 := x.M_1; let R := x.R
  let numC := x.numC; let L := x.L; let N := x.N; let h1 := x.h1; let hp := x.hp
  let a := X.length
  let V := adjOf (vertPairs L G.n numC)
  let T_sub := rmModSubBudget T_full a d
  let sp0 := rmModLoopRemSpace T_sub a d x.eB G L N numC 0
  let ct0 := rmModLoopRemCost T_sub a d x.eB G L N numC 0
  a = a0 ∧ 1 ≤ a ∧
  x.eB = rmModMaxBound f a d ∧
  x.tblCap = rmModTblCapConst a d * (G.size + 1) ∧
  x.capV = G.n + G.n * x.eB ∧
  x.capE = G.m + G.n * (x.eB * x.eB) ∧
  x.portsCap = start N numC ∧
  x.origVCap = start (fun k => N k ++ V k) numC ∧
  x.h2 = h1 + 22 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) ∧
  x.A = mkRmFullArrs x.g h1 G.n G.m a x.eB numC x.portsCap x.origVCap ∧
  x.hp0 = h1 + rmFullPrepSpace x.eB G.n G.m a numC x.portsCap x.origVCap x.tblCap ∧
  G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
  M_1.length = G.n ∧ Wram.markSet M_1 = (R : Set ℕ) ∧ IsLinkedBag G X.toFinset R a ∧
  Wram.IsCompOff G (R : Set ℕ) numC L N ∧ start N numC ≤ G.m + G.m ∧
  x.origVCap ≤ G.m + G.m + G.n ∧
  x.g + G.encode.length < 2 ^ w ∧ hp + 2 < 2 ^ w ∧
  x.hp0 + x.remSp + x.r < 2 ^ w ∧
  rmFullLocalLinConst f C_gf (fun _ => 0) (fun _ => 0) (fun _ => 0) (a, d) * (G.size + 1) < 2 ^ w ∧
  (∀ (J : Graph) (eMax : ℕ), eMax ≤ x.eB → J.n ≤ G.n + numC * x.eB → J.m ≤ G.m + numC * (x.eB * x.eB) →
    let g0 := 3 * a + d; let h0 := max (eMax + 1) (max 2 (g0 * a))
    let K := a + d; let trCap := 1 + K + J.m; let jnCap := K * K; let eCap := trCap + x.tblCap
    let workSz := liftOneWitnessWorkSize J.n G.n numC K jnCap trCap jnCap eCap a (max a x.eB) x.tblCap
    sp0 + rmSolveRowsOrCliqueSpace T_roc C_gf a d h0 g0 J.n J.size +
      (8 + x.tblCap + 1 + workSz) ≤ x.remSp ∧
    (ct0 + 35 * numC + 140) +
      (rmSolveRowsOrCliqueCost T_roc C_gf a d h0 g0 J.n J.size + 160) +
      (rmLiftCostConst f a d * (G.size + 1) + 720) + 120 ≤ x.remCt ∧
    T_roc (h0, a, d) J.size + 2 < 2 ^ w)

private def RmFullStepTail1Post (w : ℕ) (f : ℕ × ℕ → ℕ) (T_full : ℕ × ℕ → ℕ → ℕ)
    (x : RmFullStepTailArgs) (H_rep : ℕ → Graph) (entries : ℕ → List (ConcreteRow × RowWitness))
    (lid' : List ℕ) (hpEnd _eMax tblJPtr v1 remAfterSolve : ℕ)
    (entries_J : List (ConcreteRow × RowWitness)) : Prop :=
  let G := x.G; let X := x.X; let d := x.d; let M_1 := x.M_1
  let numC := x.numC; let L := x.L; let N := x.N
  let C_R := Wram.inducedGraph G M_1
  let origV := Wram.inducedOrigV G M_1
  let embRList := embRListStep origV G.n C_R.n
  let J := compactGraph C_R numC N (fun v => embRList.getD v 0) H_rep
  let X_J := X.map fun v => embRList.getD v 0
  let liftSp := 8 + x.tblCap + 1 + liftOneWitnessWorkSize J.n G.n numC (X.length + d)
    ((X.length + d) * (X.length + d)) (1 + (X.length + d) + J.m) ((X.length + d) * (X.length + d))
    (1 + (X.length + d) + J.m + x.tblCap) X.length (max X.length x.eB) x.tblCap
  lid'.length = G.n ∧
  (∀ c < numC, (H_rep c).IsSimple ∧ (N c).length ≤ (H_rep c).n ∧
    (H_rep c).n ≤ rmModMaxBound f X.length d ∧
    folio (H_rep c) (Finset.range (N c).length) d =
      folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d ∧
    IsFolioTable (bucketPieceGraph G L N numC c) (List.range (N c).length) List.nodup_range d (entries c) ∧
    (encodeFolioTable (entries c)).length ≤ T_full (X.length, d) G.size ∨
    (H_rep c).IsSimple ∧ (N c).length ≤ (H_rep c).n ∧
    (H_rep c).n ≤ rmModMaxBound f X.length d ∧
    folio (H_rep c) (Finset.range (N c).length) d =
      folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d ∧
    IsFolioTable (bucketPieceGraph G L N numC c) (List.range (N c).length) List.nodup_range d (entries c)) ∧
  (tblDataPrefix entries numC).length ≤ x.tblCap ∧
  x.hp0 ≤ hpEnd ∧ hpEnd + 2 ≤ tblJPtr ∧
  tblJPtr + (encodeFolioTable entries_J).length ≤ v1 ∧
  J.n ≤ x.capV ∧ J.m ≤ x.capE ∧
  liftSp ≤ remAfterSolve ∧ v1 + remAfterSolve ≤ x.hp0 + x.remSp ∧
  v1 + remAfterSolve + x.r < 2 ^ w ∧
  ∃ hXJ_nd : X_J.Nodup, IsFolioTable J X_J hXJ_nd d entries_J

private def rmFullStepTail1Spec (w a0 : ℕ) (f C_gf : ℕ × ℕ → ℕ)
    (T_full : ℕ × ℕ → ℕ → ℕ) (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RmFullStepTailArgs where
  pre := fun x args =>
    let G := x.G; let X := x.X; let d := x.d; let M_1 := x.M_1
    let numC := x.numC; let L := x.L; let N := x.N
    let C_R := Wram.inducedGraph G M_1
    let origV := Wram.inducedOrigV G M_1
    let embRList := embRListStep origV G.n C_R.n
    ⌜args = [X.length, d, x.h1, numC] ∧
      RmFullStepTailPre w a0 f C_gf T_full T_roc x⌝ *
    Assn.list x.h1 x.A.toList *
    Assn.list x.A.e (edgeCells G.edges) *
    Assn.adj x.A.noff x.A.nlist numC N *
    Assn.adj x.A.voff x.A.vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj x.A.eoff x.A.elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list x.A.embR embRList *
    Assn.list (x.A.lid - X.length) (X.map fun v => embRList.getD v 0) *
    Assn.list x.A.lid (List.replicate G.n 0) *
    (x.A.stPtr + 6 ↦ 0) * (x.A.stPtr + 7 ↦ 0) *
    rmModLoopStateMem x.A numC x.capV x.capE x.portsCap x.origVCap x.tblCap C_R.edges x.hp0 0
      (List.replicate C_R.n 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0)
      [] [] [] [] [] [] [] *
    Assn.free x.hp0 (x.remSp + x.r) * $ ((x.remCt - 30 : ℕ) : ℤ)
  post := fun x args v1 =>
    ⨆ (H_rep : ℕ → Graph) (entries : ℕ → List (ConcreteRow × RowWitness)) (lid' : List ℕ)
      (hpEnd : ℕ) (eMax : ℕ) (tblJPtr : ℕ) (remAfterSolve : ℕ)
      (entries_J : List (ConcreteRow × RowWitness)),
    let G := x.G; let X := x.X; let d := x.d; let M_1 := x.M_1
    let numC := x.numC; let L := x.L; let N := x.N
    let C_R := Wram.inducedGraph G M_1
    let origV := Wram.inducedOrigV G M_1
    let embRList := embRListStep origV G.n C_R.n
    let J := compactGraph C_R numC N (fun v => embRList.getD v 0) H_rep
    let X_J := X.map fun v => embRList.getD v 0
    ⌜args = [X.length, d, x.h1, numC] ∧
      RmFullStepTail1Post w f T_full x H_rep entries lid' hpEnd eMax tblJPtr v1 remAfterSolve entries_J⌝ *
    Assn.list x.h1 x.A.toList *
    Assn.list x.A.e (edgeCells G.edges) *
    Assn.adj x.A.noff x.A.nlist numC N *
    Assn.adj x.A.voff x.A.vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj x.A.eoff x.A.elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list x.A.embR embRList *
    Assn.list (x.A.lid - X.length) X_J *
    Assn.list x.A.lid lid' *
    (x.A.stPtr + 6 ↦ J.n) * (x.A.stPtr + 7 ↦ J.m) *
    rmModLoopPostStateMem x.A G C_R numC L N embRList H_rep entries x.capV x.capE x.origVCap x.tblCap hpEnd eMax *
    Assn.block x.hp0 (hpEnd - x.hp0) *
    (hpEnd ↦ tblJPtr) * (hpEnd + 1 ↦ (encodeFolioTable entries_J).length) *
    Assn.block (hpEnd + 2) (tblJPtr - (hpEnd + 2)) *
    Assn.list tblJPtr (encodeFolioTable entries_J) *
    Assn.block (tblJPtr + (encodeFolioTable entries_J).length)
      (v1 - (tblJPtr + (encodeFolioTable entries_J).length)) *
    Assn.free v1 (remAfterSolve + x.r) *
    $ ((rmLiftCostConst f X.length d * (G.size + 1) + 760 : ℕ) : ℤ)

private def rmFullStepTailSpec (w a0 : ℕ) (f C_gf : ℕ × ℕ → ℕ)
    (T_full : ℕ × ℕ → ℕ → ℕ) (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RmFullStepTailArgs where
  pre := fun x args =>
    let G := x.G; let X := x.X; let d := x.d; let M_1 := x.M_1
    let numC := x.numC; let L := x.L; let N := x.N
    let C_R := Wram.inducedGraph G M_1
    let origV := Wram.inducedOrigV G M_1
    let origE := Wram.inducedOrigE G M_1
    let embRList := embRListStep origV G.n C_R.n
    ⌜args = [X.length, d, x.g, x.h1, x.eB, numC, x.tblCap, x.hp] ∧
      RmFullStepTailPre w a0 f C_gf T_full T_roc x⌝ *
    Assn.list x.g G.encode *
    (x.hp ↦ 0) * (x.hp + 1 ↦ 0) *
    Assn.list x.h1 x.A.toList *
    rmFullPrepDeadNoH2 x.h1 G numC L N *
    rmFullH2WithOrigV x.h2 G origV *
    Assn.list x.A.embR embRList *
    Assn.adj x.A.noff x.A.nlist numC N *
    Assn.adj x.A.voff x.A.vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj x.A.eoff x.A.elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list (x.A.lid - X.length) (X.map fun v => embRList.getD v 0) *
    Assn.list x.A.lid (List.replicate G.n 0) *
    rmFullPrep2InitState x.A C_R origE numC x.capV x.capE x.portsCap x.origVCap x.tblCap x.hp0 *
    Assn.free x.hp0 (x.remSp + x.r) * $ (x.remCt : ℤ)
  post := fun x args v => ⨆ (outPtr : ℕ) (entries_G : List (ConcreteRow × RowWitness)),
    ⌜args = [x.X.length, x.d, x.g, x.h1, x.eB, x.numC, x.tblCap, x.hp] ∧
      x.hp0 ≤ outPtr ∧ outPtr + (encodeFolioTable entries_G).length ≤ v ∧ v ≤ x.hp0 + x.remSp ∧
      ∃ hnd : x.X.Nodup, IsFolioTable x.G x.X hnd x.d entries_G⌝ *
    Assn.list x.g x.G.encode *
    (x.hp ↦ outPtr) * (x.hp + 1 ↦ (encodeFolioTable entries_G).length) *
    Assn.block x.h1 (outPtr - x.h1) *
    Assn.list outPtr (encodeFolioTable entries_G) *
    Assn.block (outPtr + (encodeFolioTable entries_G).length)
      (v - (outPtr + (encodeFolioTable entries_G).length)) *
    Assn.free v x.r

private lemma rmFull_locW_facts {w a d : ℕ} {f C_gf : ℕ × ℕ → ℕ} {G : Graph}
    (hlocW : rmFullLocalLinConst f C_gf (fun _ => 0) (fun _ => 0) (fun _ => 0) (a, d) * (G.size + 1) < 2 ^ w) :
    let eB := rmModMaxBound f a d
    let hMax := rmFullHMax f a d
    let tc := rmModTblCapConst a d
    let tblCap := tc * (G.size + 1)
    2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧
    a + 2 < 2 ^ w ∧ 22 < 2 ^ w ∧
    eB * eB * 2 + 4 < 2 ^ w ∧
    hMax * hMax + 4 < 2 ^ w ∧
    (a + d) * (a + d) * 2 + 4 * (a + d) + 10 < 2 ^ w ∧
    tblCap + 2 < 2 ^ w ∧
    (∀ s' ≤ a, (allCanonicalRowSpecs s' d).length + 2 ^ ((s' + d) * (s' + d)) + 2 < 2 ^ w ∧
      (rowTable s' d).length + 2 < 2 ^ w ∧ maxRowBufLen s' d + 4 < 2 ^ w) := by
  intro eB hMax tc tblCap
  wr_set S := G.size + 1
  have hS : 1 ≤ S := by dsimp only [S]; wr_omega
  have h1 : rmFullLocalLinConst f C_gf (fun _ => 0) (fun _ => 0) (fun _ => 0) (a, d) < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hS) hlocW
  have htc_S : tc * S + 2 < 2 ^ w := by
    have htc_le : 30 * tc + 2 ≤ rmFullLocalLinConst f C_gf (fun _ => 0) (fun _ => 0) (fun _ => 0) (a, d) := by
      unfold rmFullLocalLinConst; dsimp only [tc]; generalize (2 ^ ((a + d) * (a + d))) = _p; wr_omega
    have hmul := Nat.mul_le_mul_right S htc_le
    have : (30 * tc + 2) * S = 30 * (tc * S) + 2 * S := by ring
    wr_omega
  have h50k : 50000 * S < 2 ^ w := by
    have : 50000 ≤ rmFullLocalLinConst f C_gf (fun _ => 0) (fun _ => 0) (fun _ => 0) (a, d) := by
      dsimp only [rmFullLocalLinConst]; generalize (2 ^ ((a + d) * (a + d))) = _p; wr_omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right S this) hlocW
  have hsz : G.size = G.n + G.m := rfl
  have hpow_ge : 1 ≤ 2 ^ ((a + d) * (a + d)) := Nat.one_le_two_pow
  have hbase : a + 2 < 2 ^ w ∧ 22 < 2 ^ w ∧ eB * eB * 2 + 4 < 2 ^ w ∧
      hMax * hMax + 4 < 2 ^ w ∧ (a + d) * (a + d) * 2 + 4 * (a + d) + 10 < 2 ^ w ∧
      gfNumRowsBound a d + 2 ^ ((a + d) * (a + d)) + 2 < 2 ^ w ∧
      gfRowTblBound a d + 2 < 2 ^ w ∧ maxRowBufLen a d + 4 < 2 ^ w := by
    dsimp only [rmFullLocalLinConst, eB, hMax] at h1 ⊢
    have h1' : rmModMaxBound f a d * rmModMaxBound f a d * 2 = 2 * (rmModMaxBound f a d * rmModMaxBound f a d) := by ring
    have h2' : (a + d) * (a + d) * 2 = 2 * ((a + d) * (a + d)) := by ring
    generalize (2 ^ ((a + d) * (a + d))) = _p at h1 hpow_ge ⊢
    wr_omega
  refine ⟨by dsimp only [S] at h50k; wr_omega, by dsimp only [S] at h50k; wr_omega,
    hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, htc_S, fun s' hs' => ?_⟩
  have hnr := le_trans (allCanonicalRowSpecs_length_le_bound s' d) (gfNumRowsBound_mono_a hs')
  have hrt : (rowTable s' d).length ≤ gfRowTblBound a d := by
    refine le_trans (rowTable_length_le_bound s' d) ?_
    unfold gfRowTblBound
    have h1' := gfNumRowsBound_mono_a (d := d) hs'
    have h2' : 2 * (s' + d) * (s' + d) + 2 * (s' + d) + 2 ≤ 2 * (a + d) * (a + d) + 2 * (a + d) + 2 := by
      have hsq := Nat.mul_le_mul (show s' + d ≤ a + d by wr_omega) (show s' + d ≤ a + d by wr_omega)
      wr_nlinarith
    exact Nat.mul_le_mul h1' h2'
  have hmb : maxRowBufLen s' d ≤ maxRowBufLen a d := by
    dsimp only [maxRowBufLen]
    have : (s' + d) * (s' + d) ≤ (a + d) * (a + d) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have hp2 : 2 ^ ((s' + d) * (s' + d)) ≤ 2 ^ ((a + d) * (a + d)) :=
    Nat.pow_le_pow_right (by wr_omega) (Nat.mul_le_mul (by wr_omega) (by wr_omega))
  wr_omega

private lemma start_congr_fa {f g : ℕ → List ℕ} :
    ∀ n, (∀ i < n, (f i).length = (g i).length) → start f n = start g n := by
  intro n h
  induction n with
  | zero => rfl
  | succ k ih => simp [start_succ, ih fun i hi => h i (by wr_omega), h k (by wr_omega)]

private lemma mkRmFullArrs_bounds (g h1 n m a eB numC portsCap origVCap tblCap : ℕ)
    (hnumC : numC ≤ n) (hports : portsCap ≤ m + m) :
    let A := mkRmFullArrs g h1 n m a eB numC portsCap origVCap
    let capV := n + n * eB
    let capE := m + n * (eB * eB)
    let h2 := h1 + 22 + (n + 1 + (m + m) + (m + m))
    let hp0 := h1 + rmFullPrepSpace eB n m a numC portsCap origVCap tblCap
    h2 + 2 + (m + m) + n ≤ hp0 ∧
    A.vOwner + capV ≤ hp0 ∧
    A.eSup + capE ≤ hp0 ∧
    A.eSup + capE + capE ≤ hp0 ∧
    A.eLocU + capE ≤ hp0 ∧
    A.eLocV + capE ≤ hp0 ∧
    A.noff + (numC + 1) ≤ hp0 ∧
    A.nlist + portsCap ≤ hp0 ∧
    A.vlist + n ≤ hp0 ∧
    A.embR + n ≤ hp0 ∧
    A.portsData + portsCap ≤ hp0 ∧
    A.repN + numC ≤ hp0 ∧
    A.repPrivOff + numC ≤ hp0 ∧
    A.origVOff + (numC + 1) ≤ hp0 ∧
    A.origVData + origVCap ≤ hp0 ∧
    A.eoff + (numC + 1) ≤ hp0 ∧
    A.elist + m ≤ hp0 ∧
    A.tblOff + (numC + 1) ≤ hp0 ∧
    A.tblData + tblCap ≤ hp0 ∧
    A.stPtr + 8 + (capE + capE) ≤ hp0 ∧
    h1 + 22 + n + 4 * m + 1 ≤ hp0 ∧
    capV + 2 ≤ hp0 ∧
    capE + 2 ≤ hp0 ∧
    origVCap + 2 ≤ hp0 := by
  intro A capV capE h2 hp0
  dsimp only [A, mkRmFullArrs, h2, hp0, capV, capE, rmFullPrepSpace, phase1Space, bucketSpace]
  generalize n * eB = neB
  generalize n * (eB * eB) = neB2
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma embR_helpers_fa {G : Graph} {M : List ℕ} {R : Finset ℕ}
    (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ)) :
    let C_R := Wram.inducedGraph G M
    let uList := Wram.inducedOrigV G M
    let embR := fun v => (embRListStep uList G.n C_R.n).getD v 0
    (∀ v ∈ R, embR v < C_R.n) ∧
    (∀ v ∈ R, uList.getD (embR v) 0 = v) ∧
    (∀ i < C_R.n, uList.getD i 0 ∈ R) ∧
    (∀ i < C_R.n, embR (uList.getD i 0) = i) := by
  intro C_R uList embR
  have hmemR : ∀ v, v ∈ uList ↔ v ∈ R := fun v => by
    rw [show uList = Wram.inducedOrigV G M from rfl, Wram.inducedOrigV, Wram.mem_subOrigV_iff]
    have h := Set.ext_iff.mp hM_set v
    simp only [Wram.markSet, Set.mem_ofPred_eq, Finset.mem_coe, hM_len, Wram.markPred,
      decide_eq_true_eq] at h ⊢
    exact h
  have hu_lt : ∀ v ∈ uList, v < G.n := fun v hv => (Wram.mem_subOrigV_iff.mp hv).1
  have hu_nd : uList.Nodup := Wram.subOrigV_nodup G.n _
  have hu_len : uList.length = C_R.n := rfl
  have hget : ∀ i < C_R.n, embR (uList.getD i 0) = i := fun i hi =>
    embRListStep_getD_of_nodup hu_nd
      (fun j hj => hu_lt _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))
      (r := C_R.n) le_rfl (hu_len.symm ▸ hi)
  have hemb_lt : ∀ v ∈ R, embR v < C_R.n := fun v hv => by
    obtain ⟨i, hi, hv_eq⟩ := List.getElem_of_mem ((hmemR v).mpr hv)
    have hi' : i < C_R.n := hu_len ▸ hi
    have hgetD : uList.getD i 0 = v := by rwa [List.getD_eq_getElem _ _ hi]
    rw [← hgetD, hget i hi']; exact hi'
  have hu_emb : ∀ v ∈ R, uList.getD (embR v) 0 = v := fun v hv => by
    obtain ⟨i, hi, hv_eq⟩ := List.getElem_of_mem ((hmemR v).mpr hv)
    have hi' : i < C_R.n := hu_len ▸ hi
    have hgetD : uList.getD i 0 = v := by rwa [List.getD_eq_getElem _ _ hi]
    rw [← hgetD, hget i hi', hgetD]
  have horig_mem : ∀ i < C_R.n, uList.getD i 0 ∈ R := fun i hi => by
    have hi' : i < uList.length := hu_len.symm ▸ hi
    rw [List.getD_eq_getElem _ _ hi']
    exact (hmemR _).mp (List.getElem_mem hi')
  exact ⟨hemb_lt, hu_emb, horig_mem, hget⟩

private lemma rmFullStepTail_liftPre {w a d numC h1 g hp0 r : ℕ}
    {f C_gf : ℕ × ℕ → ℕ} {G : Graph} {X M_1 L : List ℕ} {R : Finset ℕ} {N : ℕ → List ℕ}
    {H_rep : ℕ → Graph} {entries : ℕ → List (ConcreteRow × RowWitness)}
    {entries_J : List (ConcreteRow × RowWitness)} {hpEnd tblJPtr v1 : ℕ}
    (hG : G.IsValid) (hXa : X.length = a) (hM1_len : M_1.length = G.n)
    (hM1_set : Wram.markSet M_1 = (R : Set ℕ)) (hXR : X.toFinset ⊆ R)
    (hCompR : Wram.IsCompOff G (R : Set ℕ) numC L N) (hstart_le : start N numC ≤ G.m + G.m)
    (hNlt_a : ∀ c < numC, (N c).length < a)
    (hRep : ∀ c < numC, (H_rep c).IsSimple ∧ (N c).length ≤ (H_rep c).n ∧
      (H_rep c).n ≤ rmModMaxBound f a d ∧
      folio (H_rep c) (Finset.range (N c).length) d =
        folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d ∧
      IsFolioTable (bucketPieceGraph G L N numC c) (List.range (N c).length) List.nodup_range d (entries c))
    (htbl_le : (tblDataPrefix entries numC).length ≤ rmModTblCapConst a d * (G.size + 1))
    (hJn_le : (compactGraph (Wram.inducedGraph G M_1) numC N
      (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).n ≤
      G.n + G.n * rmModMaxBound f a d)
    (hJm_le : (compactGraph (Wram.inducedGraph G M_1) numC N
      (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).m ≤
      G.m + G.n * (rmModMaxBound f a d * rmModMaxBound f a d))
    (hXJ_nd : (X.map fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0).Nodup)
    (hTblJ : IsFolioTable
      (compactGraph (Wram.inducedGraph G M_1) numC N
        (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep)
      (X.map fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) hXJ_nd d entries_J)
    (hgW : g + G.encode.length < 2 ^ w) (hhp0_def : hp0 = h1 + rmFullPrepSpace (rmModMaxBound f a d) G.n G.m a numC
      (start N numC) (start (fun k => N k ++ adjOf (vertPairs L G.n numC) k) numC)
      (rmModTblCapConst a d * (G.size + 1)))
    (hhp0_lo : hp0 ≤ hpEnd) (htbl_lo : hpEnd + 2 ≤ tblJPtr)
    (htbl_hi : tblJPtr + (encodeFolioTable entries_J).length ≤ v1)
    (hvEnd_lt : v1 + 8 + rmModTblCapConst a d * (G.size + 1) + 1 +
      liftOneWitnessWorkSize
        (compactGraph (Wram.inducedGraph G M_1) numC N
          (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).n
        G.n numC (a + d) ((a + d) * (a + d))
        (1 + (a + d) + (compactGraph (Wram.inducedGraph G M_1) numC N
          (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).m)
        ((a + d) * (a + d))
        (1 + (a + d) + (compactGraph (Wram.inducedGraph G M_1) numC N
          (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).m +
          rmModTblCapConst a d * (G.size + 1))
        a (max a (rmModMaxBound f a d)) (rmModTblCapConst a d * (G.size + 1)) + r < 2 ^ w)
    (hlocW : rmFullLocalLinConst f C_gf (fun _ => 0) (fun _ => 0) (fun _ => 0) (a, d) * (G.size + 1) < 2 ^ w) :
    let eB := rmModMaxBound f a d
    let tblCap := rmModTblCapConst a d * (G.size + 1)
    let V := adjOf (vertPairs L G.n numC)
    let portsCap := start N numC
    let origVCap := start (fun k => N k ++ V k) numC
    let capE := G.m + G.n * (eB * eB)
    let A := mkRmFullArrs g h1 G.n G.m a eB numC portsCap origVCap
    let b1 := h1 + 22
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let gl := mkGlueLayoutOfCompModel hG hM1_len hM1_set hCompR hNlt_a
      (fun c hc => (hRep c hc).1) (fun c hc => (hRep c hc).2.1)
      (fun c hc => (hRep c hc).2.2.1) (fun c hc => (hRep c hc).2.2.2.1)
      (fun c hc => (hRep c hc).2.2.2.2) htbl_le
    let X_J := X.map fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0
    let K := a + d; let trCap := 1 + K + gl.CG.J.m; let jnCap := K * K; let eCap := trCap + tblCap
    LiftFolioTablePre w gl X_J hXJ_nd entries_J K jnCap trCap jnCap eCap tblCap
      g tblJPtr (h2 + 2 + (G.m + G.m))
      A.vOwner A.eSup (A.eSup + capE) A.eLocU A.eLocV
      A.noff A.portsData A.repN A.repPrivOff
      A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData
      (v1 + 8) (v1 + 8 + tblCap) (v1 + 8 + tblCap + 1) := by
  intro eB tblCap V portsCap origVCap capE A b1 h2 gl X_J K trCap jnCap eCap
  have hloc := rmFull_locW_facts hlocW
  obtain ⟨h2mW, hGnW, ha2W, hw22, heB2W, hhMax2W, h2adW, htcW, hallW⟩ := hloc
  obtain ⟨hemb_lt, _, _, _⟩ := embR_helpers_fa hM1_len hM1_set
  have hXJ_lt : ∀ v ∈ X_J, v < gl.uList.length := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact hemb_lt x (hXR (List.mem_toFinset.mpr hx))
  have hXJ_len : X_J.length = a := by simp [X_J, hXa]
  have houtNeed : 1 + liftEntriesOutNeed G.n entries_J ≤ tblCap := by
    have h1 := liftEntriesOutNeed_le_const (gN := G.n) hXJ_len hTblJ
    have h2 := rmLiftOutConst_le_rmModTblCapConst a d
    have h3 : G.n + 1 ≤ G.size + 1 := by unfold Graph.size; wr_omega
    have h4 := Nat.mul_le_mul h2 h3
    exact le_trans h1 h4
  have hEsum : start (adjOf (edgePairs G L numC)) (numC + 1) = G.m := by
    have h2' := start_adjOf_eq (E := edgePairs G L numC) (n := numC + 1)
      (fun p hp => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; dsimp only [edgeOwner]; split_ifs <;> wr_omega)
    have hlen : (edgePairs G L numC).length = G.m := by simp [edgePairs, Graph.m]
    wr_omega
  have hnumC_le : numC ≤ G.n := hCompR.2.1
  have htblFn_le : start gl.tblFn gl.c ≤ tblCap := by
    have heq : start gl.tblFn gl.c = (tblDataPrefix entries numC).length := by
      unfold tblDataPrefix; rw [length_targets]
      exact start_congr_fa numC fun i hi => by simp [gl, mkGlueLayoutOfCompModel, GlueLayout.tblFn, hi]
    rw [heq]; exact htbl_le
  have hEntCap : ∀ e ∈ entries_J,
      e.1.graph.n ≤ K ∧ e.1.graph.m ≤ jnCap ∧
      (encLists e.2.branchTrees).length ≤ trCap ∧ e.1.graph.m ≤ jnCap ∧
      (encLists e.2.branchTrees).length + start gl.tblFn gl.c ≤ eCap := by
    intro e he
    obtain ⟨hR, hdet, hW⟩ := hTblJ.1 e he
    rw [hXJ_len] at hR
    have hn := concreteRow_n_le hR hdet
    have hm := concreteRow_m_le hR hdet
    have htr_e : (encLists e.2.branchTrees).length ≤ trCap := by
      have hfm : ∀ ls : List (List ℕ), (ls.flatMap encList).length = ls.length + (ls.map List.length).sum := by
        intro ls; induction ls with | nil => simp | cons l t ih => simp [encList, ih]; wr_omega
      have hsum_tr : (e.2.branchTrees.map List.length).sum ≤ gl.CG.J.m := by
        have htr_disj : ∀ u < e.1.graph.n, ∀ v < e.1.graph.n, u ≠ v →
            Disjoint (e.2.branchTrees.getD u []).toFinset (e.2.branchTrees.getD v []).toFinset := by
          intro u hu v hv huv; rw [Finset.disjoint_left]; intro eid he1 he2
          exact Finset.disjoint_left.mp (hW.2.2.2.2.1 u hu v hv huv)
            ((hW.2.2.2.1 u hu).2.2.2.2.1 eid (List.mem_toFinset.mp he1)).2.1
            ((hW.2.2.2.1 v hv).2.2.2.2.1 eid (List.mem_toFinset.mp he2)).2.1
        have hdisj : ∀ k ≤ e.1.graph.n,
            ((List.range k).map fun u => (e.2.branchTrees.getD u []).length).sum =
            ((Finset.range k).biUnion fun u => (e.2.branchTrees.getD u []).toFinset).card := by
          intro k hk; induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
              ih (by wr_omega), Finset.range_add_one, Finset.biUnion_insert, Finset.card_union_of_disjoint,
              List.toFinset_card_of_nodup (hW.2.2.2.1 k (by wr_omega)).2.2.2.1]
            · wr_omega
            · rw [Finset.disjoint_biUnion_right]
              intro u hu; exact htr_disj k (by wr_omega) u (by have := Finset.mem_range.mp hu; wr_omega)
                (by have := Finset.mem_range.mp hu; wr_omega)
        have hsub : ((Finset.range e.1.graph.n).biUnion fun u => (e.2.branchTrees.getD u []).toFinset) ⊆
            Finset.range gl.CG.J.m := by
          intro eid heid
          obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp heid
          exact Finset.mem_range.mpr ((hW.2.2.2.1 u (Finset.mem_range.mp hu)).2.2.2.2.1 eid (List.mem_toFinset.mp heu)).1
        have hcard := Finset.card_le_card hsub; rw [Finset.card_range] at hcard
        have hmap : e.2.branchTrees.map List.length =
            (List.range e.1.graph.n).map fun u => (e.2.branchTrees.getD u []).length := by
          apply List.ext_getElem (by simp [hW.2.1])
          intro u hu _
          have hu' : u < e.2.branchTrees.length := by simpa using hu
          simp only [List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ hu']
        rw [hmap, hdisj e.1.graph.n le_rfl]; exact hcard
      unfold encLists; rw [List.length_cons, hfm, hW.2.1]; dsimp only [trCap, K]; wr_omega
    exact ⟨hn, hm, htr_e, hm, by dsimp only [eCap]; wr_omega⟩
  have hEntW : ∀ fi : Fin gl.c, (∀ e ∈ gl.entries fi, e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w) ∧
      (gl.entries fi).length + 2 < 2 ^ w := by
    intro fi
    have hft := (hRep fi.1 fi.2).2.2.2.2
    have hsi : (N fi.1).length ≤ a := Nat.le_of_lt (hNlt_a fi.1 fi.2)
    have hlen : (entries fi.1).length ≤ (allCanonicalRowSpecs (N fi.1).length d).length := by
      have h1 := isFolioTable_length_le hft
      rw [List.length_range] at h1; exact h1
    have hlenW := (hallW (N fi.1).length hsi).1
    have hlenW' : (entries fi.1).length + 2 < 2 ^ w := by
      generalize (2 ^ (((N fi.1).length + d) * ((N fi.1).length + d))) = _p at hlenW; wr_omega
    refine ⟨fun e he => ?_, hlenW'⟩
    obtain ⟨hR, hdet, _⟩ := hft.1 e he
    rw [List.length_range] at hR
    have hn := concreteRow_n_le hR hdet
    have hm := concreteRow_m_le hR hdet
    have hsq : ((N fi.1).length + d) * ((N fi.1).length + d) ≤ (a + d) * (a + d) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have hnumE_W : entries_J.length + 2 < 2 ^ w := by
    have h1 := isFolioTable_length_le hTblJ
    rw [hXJ_len] at h1
    have h2 := (hallW a le_rfl).1
    generalize (2 ^ ((a + d) * (a + d))) = _p at h2; wr_omega
  have hgl_fns := mkGlueLayout_fns_eq hG hM1_len hM1_set hCompR hNlt_a
    (fun c hc => (hRep c hc).1) (fun c hc => (hRep c hc).2.1)
    (fun c hc => (hRep c hc).2.2.1) (fun c hc => (hRep c hc).2.2.2.1)
    (fun c hc => (hRep c hc).2.2.2.2) htbl_le
  have hst_ports : start gl.portsFn gl.c = portsCap :=
    start_congr_fa numC fun i hi => by rw [hgl_fns.1 i hi, List.length_map]
  have hst_origV : start gl.origVFn gl.c = origVCap :=
    start_congr_fa numC fun i hi => by rw [hgl_fns.2.1 i hi]
  have hst_origE : start gl.origEFn gl.c ≤ G.m := by
    have h1 : start gl.origEFn gl.c = start (adjOf (edgePairs G L numC)) numC :=
      start_congr_fa numC fun i hi => by rw [hgl_fns.2.2.1 i hi]
    have h2 := start_mono (adjOf (edgePairs G L numC)) (show numC ≤ numC + 1 by wr_omega)
    wr_omega
  have hhp0W : hp0 < 2 ^ w := by wr_omega
  have huLen_le : gl.uList.length ≤ G.n := by
    change (Wram.inducedOrigV G M_1).length ≤ G.n
    simp only [Wram.inducedOrigV, Wram.subOrigV]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hmaxRep_sq : 2 * gl.maxRepN * gl.maxRepN + 4 < 2 ^ w := by
    change 2 * max a eB * max a eB + 4 < 2 ^ w
    rcases le_total a eB with hle | hle
    · rw [max_eq_right hle]; wr_nlinarith only [heB2W]
    · rw [max_eq_left hle]; have : a * a ≤ (a + d) * (a + d) := Nat.mul_le_mul (by wr_omega) (by wr_omega); wr_nlinarith only [h2adW, this]
  have hvEnd_lt' : v1 + 8 + tblCap + 1 +
      liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K jnCap trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap + r < 2 ^ w := hvEnd_lt
  have hwork_lt : liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K jnCap trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap < 2 ^ w := by
    wr_omega
  have hwork_unfold :
      liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c K jnCap trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap =
      (gl.CG.J.n + gl.G.n + gl.c + gl.c + 1) +
      (2 * gl.G.n + 1 + 2 * eCap + 1 + 2 * trCap + 1 + 2 * jnCap + 1) +
      (jnCap + (gl.c + 1 + trCap) + (gl.c + 1 + jnCap)) +
      ((K + 1 + gl.G.n) + (K + 1 + eCap) + gl.G.n + pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap +
        pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap + (5 * gl.G.n + 1 + 2 * eCap + 2 * eCap)) := rfl
  have hAB : h2 + 2 + (G.m + G.m) + G.n ≤ hp0 ∧
      A.vOwner + (G.n + G.n * eB) ≤ hp0 ∧
      A.eSup + capE ≤ hp0 ∧ A.eSup + capE + capE ≤ hp0 ∧
      A.eLocU + capE ≤ hp0 ∧ A.eLocV + capE ≤ hp0 ∧
      A.noff + (numC + 1) ≤ hp0 ∧ A.nlist + portsCap ≤ hp0 ∧
      A.vlist + G.n ≤ hp0 ∧ A.embR + G.n ≤ hp0 ∧
      A.portsData + portsCap ≤ hp0 ∧ A.repN + numC ≤ hp0 ∧
      A.repPrivOff + numC ≤ hp0 ∧ A.origVOff + (numC + 1) ≤ hp0 ∧
      A.origVData + origVCap ≤ hp0 ∧ A.eoff + (numC + 1) ≤ hp0 ∧
      A.elist + G.m ≤ hp0 ∧ A.tblOff + (numC + 1) ≤ hp0 ∧
      A.tblData + tblCap ≤ hp0 ∧ A.stPtr + 8 + (capE + capE) ≤ hp0 ∧
      h1 + 22 + G.n + 4 * G.m + 1 ≤ hp0 ∧
      G.n + G.n * eB + 2 ≤ hp0 ∧ capE + 2 ≤ hp0 ∧ origVCap + 2 ≤ hp0 := by
    rw [hhp0_def]
    exact mkRmFullArrs_bounds g h1 G.n G.m a eB numC portsCap origVCap tblCap hnumC_le hstart_le
  obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7, _, _, _, hB11, hB12, hB13, hB14, hB15, hB16, hB17, hB18, hB19, _, _, _, _, _⟩ := hAB
  have hgl_Gn : gl.G.n = G.n := rfl
  have hgl_Gm : gl.G.m = G.m := rfl
  have hgl_c : gl.c = numC := rfl
  have hgl_maxA : gl.maxA = a := rfl
  have hgl_wLocCap : gl.wLocCap = tblCap := rfl
  have hJn_gl : gl.CG.J.n ≤ G.n + G.n * eB := hJn_le
  have hJm_gl : gl.CG.J.m ≤ capE := hJm_le
  have hK_def : K = a + d := rfl
  have hjn_def : jnCap = K * K := rfl
  have htr_def : trCap = 1 + K + gl.CG.J.m := rfl
  have heCap_def : eCap = trCap + tblCap := rfl
  refine ⟨hXJ_lt, hTblJ, hEntCap, houtNeed, hEntW, hgW, by wr_omega, hnumE_W, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by rw [hst_ports]; wr_omega, by wr_omega, by wr_omega, by wr_omega, by rw [hst_origV]; wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hmaxRep_sq,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma rmFullStepTail_loopPre {w a d numC g h1 remSp remAfterLoop r : ℕ}
    {f C_gf : ℕ × ℕ → ℕ} {T_full : ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {M_1 L : List ℕ} {R : Finset ℕ} {N : ℕ → List ℕ}
    (hG : G.IsValid) (hCompR : Wram.IsCompOff G (R : Set ℕ) numC L N)
    (hstart : start N numC ≤ G.m + G.m)
    (hNlt_a : ∀ c < numC, (N c).length < a)
    (hsp0_eq : remSp = rmModLoopRemSpace (rmModSubBudget T_full a d) a d (rmModMaxBound f a d) G L N numC 0 + remAfterLoop)
    (hhp0W : h1 + rmFullPrepSpace (rmModMaxBound f a d) G.n G.m a numC (start N numC)
        (start (fun k => N k ++ adjOf (vertPairs L G.n numC) k) numC)
        (rmModTblCapConst a d * (G.size + 1)) + remSp + r < 2 ^ w)
    (hlocW : rmFullLocalLinConst f C_gf (fun _ => 0) (fun _ => 0) (fun _ => 0) (a, d) * (G.size + 1) < 2 ^ w) :
    let eB := rmModMaxBound f a d
    let tblCap := rmModTblCapConst a d * (G.size + 1)
    let C_R := Wram.inducedGraph G M_1
    let embRList := embRListStep (Wram.inducedOrigV G M_1) G.n C_R.n
    let V := adjOf (vertPairs L G.n numC)
    let portsCap := start N numC
    let origVCap := start (fun k => N k ++ V k) numC
    let capV := G.n + G.n * eB
    let capE := G.m + G.n * (eB * eB)
    let A := mkRmFullArrs g h1 G.n G.m a eB numC portsCap origVCap
    let hp0 := h1 + rmFullPrepSpace eB G.n G.m a numC portsCap origVCap tblCap
    RmModLoopPre w a f T_full G C_R R numC d L N (List.replicate G.n 0) embRList
      capV capE portsCap origVCap tblCap hp0 (remAfterLoop + r) h1 A := by
  intro eB tblCap C_R embRList V portsCap origVCap capV capE A hp0
  obtain ⟨h2mW, hGnW, ha2W, _, heB2W, _, h2adW, htcW, hallW⟩ := rmFull_locW_facts hlocW
  have hnumC_le : numC ≤ G.n := hCompR.2.1
  have hCR_n : C_R.n ≤ G.n := by
    simp only [C_R, Wram.inducedGraph, Wram.subGraph, Wram.subOrigV]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hCR_m : C_R.m ≤ G.m := by
    simp only [C_R, Wram.inducedGraph, Wram.subGraph, Graph.m, Wram.subEdges, List.length_map, Wram.subOrigE]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hemb_len : embRList.length = G.n := length_embRListStep _ _ _
  have hVsum : start V (numC + 1) = G.n := by
    dsimp only [V]
    have h2' := start_adjOf_eq (E := vertPairs L G.n numC) (n := numC + 1)
      (fun p hp => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp; dsimp only; split_ifs <;> wr_omega)
    have hlen : (vertPairs L G.n numC).length = G.n := by simp [vertPairs]
    wr_omega
  have htbl_rem := rmModLoopTblRem_le_const hG hCompR hNlt_a (d := d)
  have hcapV_ok : C_R.n + numC * eB ≤ capV := by
    have := Nat.mul_le_mul_right eB hnumC_le; dsimp only [capV, eB] at *; wr_omega
  have hcapE_ok : C_R.m + numC * (eB * eB) ≤ capE := by
    have := Nat.mul_le_mul_right (eB * eB) hnumC_le; dsimp only [capE, eB] at *; wr_omega
  have hhp0_lt : hp0 < 2 ^ w := by dsimp only [hp0, eB, tblCap, portsCap, origVCap, V]; wr_omega
  have hAB : h1 + 22 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + 2 + (G.m + G.m) + G.n ≤ hp0 ∧
      A.vOwner + capV ≤ hp0 ∧ A.eSup + capE ≤ hp0 ∧ A.eSup + capE + capE ≤ hp0 ∧
      A.eLocU + capE ≤ hp0 ∧ A.eLocV + capE ≤ hp0 ∧ A.noff + (numC + 1) ≤ hp0 ∧
      A.nlist + portsCap ≤ hp0 ∧ A.vlist + G.n ≤ hp0 ∧ A.embR + G.n ≤ hp0 ∧
      A.portsData + portsCap ≤ hp0 ∧ A.repN + numC ≤ hp0 ∧ A.repPrivOff + numC ≤ hp0 ∧
      A.origVOff + (numC + 1) ≤ hp0 ∧ A.origVData + origVCap ≤ hp0 ∧ A.eoff + (numC + 1) ≤ hp0 ∧
      A.elist + G.m ≤ hp0 ∧ A.tblOff + (numC + 1) ≤ hp0 ∧ A.tblData + tblCap ≤ hp0 ∧
      A.stPtr + 8 + (capE + capE) ≤ hp0 ∧ h1 + 22 + G.n + 4 * G.m + 1 ≤ hp0 ∧
      capV + 2 ≤ hp0 ∧ capE + 2 ≤ hp0 ∧ origVCap + 2 ≤ hp0 :=
    mkRmFullArrs_bounds g h1 G.n G.m a eB numC portsCap origVCap tblCap hnumC_le hstart
  obtain ⟨_, hB2, hB3, _, hB5, hB6, _, hB8, hB9, hB10, hB11, hB12, hB13, hB14, hB15, _, _, hB18, hB19, _, hB21, hcapV2, hcapE2, horigV2⟩ := hAB
  exact ⟨hG, hCR_n, hCR_m, hCompR, hNlt_a, List.length_replicate, fun c hc u hu => by
      rw [hemb_len]; exact ((hCompR.2.2.2.2.2.2.2 c hc).2 u).mp hu |>.1,
    hcapV_ok, hcapE_ok, rfl, rfl, htbl_rem, by wr_omega,
    by dsimp only [hp0, eB, tblCap, portsCap, origVCap, V] at hhp0W ⊢; wr_omega,
    lt_of_le_of_lt hB2 hhp0_lt, lt_of_le_of_lt hB3 hhp0_lt, lt_of_le_of_lt hB5 hhp0_lt,
    lt_of_le_of_lt hB6 hhp0_lt, lt_of_le_of_lt hB12 hhp0_lt, lt_of_le_of_lt hB13 hhp0_lt,
    lt_of_le_of_lt hB8 hhp0_lt, by rw [hVsum]; exact lt_of_le_of_lt hB9 hhp0_lt,
    by rw [hemb_len]; exact lt_of_le_of_lt hB10 hhp0_lt, lt_of_le_of_lt hB11 hhp0_lt,
    lt_of_le_of_lt hB14 hhp0_lt, lt_of_le_of_lt hB15 hhp0_lt, lt_of_le_of_lt hB18 hhp0_lt,
    lt_of_le_of_lt hB19 hhp0_lt, h2mW, hGnW, lt_of_le_of_lt hcapV2 hhp0_lt,
    lt_of_le_of_lt hcapE2 hhp0_lt, lt_of_le_of_lt horigV2 hhp0_lt, htcW,
    by wr_omega, ha2W, heB2W, h2adW, fun s' hs' => hallW s' (Nat.le_of_lt hs'), by wr_omega⟩

private lemma rmFullStepTail_solvePre {w a d numC g h1 hpEnd eMax remAfterSolve r : ℕ}
    {f C_gf : ℕ × ℕ → ℕ} {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X M_1 L : List ℕ} {R : Finset ℕ} {N : ℕ → List ℕ} {H_rep : ℕ → Graph}
    (ha1 : 1 ≤ a) (hXa : X.length = a) (hG : G.IsValid) (hX_nd : X.Nodup)
    (hM1_len : M_1.length = G.n) (hM1_set : Wram.markSet M_1 = (R : Set ℕ))
    (hR_lb : IsLinkedBag G X.toFinset R a) (hCompR : Wram.IsCompOff G (R : Set ℕ) numC L N)
    (hstart : start N numC ≤ G.m + G.m)
    (hRep : ∀ c < numC, (H_rep c).IsSimple ∧ (N c).length ≤ (H_rep c).n ∧
      folio (H_rep c) (Finset.range (N c).length) d =
        folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d)
    (heMax : ∀ c < numC, (H_rep c).n ≤ eMax)
    (heMax_le : eMax ≤ rmModMaxBound f a d)
    (hJn_cap : (compactGraph (Wram.inducedGraph G M_1) numC N
      (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).n ≤
      G.n + G.n * rmModMaxBound f a d)
    (hJm_cap : (compactGraph (Wram.inducedGraph G M_1) numC N
      (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).m ≤
      G.m + G.n * (rmModMaxBound f a d * rmModMaxBound f a d))
    (hhp0_lt : h1 + rmFullPrepSpace (rmModMaxBound f a d) G.n G.m a numC (start N numC)
      (start (fun k => N k ++ adjOf (vertPairs L G.n numC) k) numC)
      (rmModTblCapConst a d * (G.size + 1)) < 2 ^ w)
    (hhpEnd_fit : hpEnd + rmSolveRowsOrCliqueSpace T_roc C_gf a d
      (max (eMax + 1) (max 2 ((3 * a + d) * a))) (3 * a + d)
      (compactGraph (Wram.inducedGraph G M_1) numC N
        (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).n
      (compactGraph (Wram.inducedGraph G M_1) numC N
        (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).size +
      (remAfterSolve + r) < 2 ^ w)
    (hTrocW : T_roc (max (eMax + 1) (max 2 ((3 * a + d) * a)), a, d)
      (compactGraph (Wram.inducedGraph G M_1) numC N
        (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).size + 2 < 2 ^ w)
    (hlocW : rmFullLocalLinConst f C_gf (fun _ => 0) (fun _ => 0) (fun _ => 0) (a, d) * (G.size + 1) < 2 ^ w) :
    let eB := rmModMaxBound f a d
    let C_R := Wram.inducedGraph G M_1
    let embRfn := fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n C_R.n).getD v 0
    let J := compactGraph C_R numC N embRfn H_rep
    let X_J := X.map embRfn
    let V := adjOf (vertPairs L G.n numC)
    let portsCap := start N numC
    let origVCap := start (fun k => N k ++ V k) numC
    let capE := G.m + G.n * (eB * eB)
    let A := mkRmFullArrs g h1 G.n G.m a eB numC portsCap origVCap
    RmFullSolveJPre w T_roc C_gf ⟨A, J, X_J, d, eMax, capE, hpEnd, remAfterSolve + r⟩ h1 (A.lid - a) := by
  intro eB C_R embRfn J X_J V portsCap origVCap capE A
  subst hXa
  obtain ⟨_, _, _, hw22, _, hhMax2W, h2adW, _, hallW⟩ := rmFull_locW_facts hlocW
  obtain ⟨hemb_lt, hu_emb, _, _⟩ := embR_helpers_fa hM1_len hM1_set
  have hXJ_len : X_J.length = X.length := by simp [X_J]
  have hJ_v : J.IsValid :=
    (concreteGlueOfCompact hG hM1_len hM1_set hCompR (fun c hc => (hRep c hc).1)
      (fun c hc => (hRep c hc).2.1)).J_valid
  have hXJ_nd : X_J.Nodup := by
    refine List.Nodup.map_on (fun u hu v hv hxy => ?_) hX_nd
    have h1' := hu_emb u (hR_lb.1 (List.mem_toFinset.mpr hu))
    have h2' := hu_emb v (hR_lb.1 (List.mem_toFinset.mpr hv))
    dsimp only [embRfn, C_R] at h1' h2' hxy
    rw [← h1', ← h2', hxy]
  have hXJ_lt : ∀ v ∈ X_J, v < J.n := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact lt_of_lt_of_le (hemb_lt u (hR_lb.1 (List.mem_toFinset.mpr hu)))
      (base_le_privOff H_rep N C_R.n numC)
  wr_set g0 := 3 * X.length + d
  wr_set h0 := max (eMax + 1) (max 2 (g0 * X.length))
  have hWL : ∀ M : MinorModel, M.IsModel (completeGraph h0) J →
      IsWellLinkedClique J X_J.toFinset g0 (groupCliqueModel h0 X.length g0 M) := fun M hM =>
    groupedClique_isWellLinked_compact_full hG hX_nd hM1_len hM1_set hR_lb.1 hCompR
      (fun c hc => (hRep c hc).1) (fun c hc => (hRep c hc).2.1)
      heMax (fun c hc => (hRep c hc).2.2) ha1 hR_lb
      (Nat.lt_of_succ_le (le_max_left _ _))
      (le_trans (le_max_right 2 _) (le_max_right _ _)) hM
  have hma : max 1 X.length = X.length := Nat.max_eq_right ha1
  have hh0_le : h0 ≤ rmFullHMax f X.length d := by
    dsimp only [h0, rmFullHMax, g0]; rw [hma]
    exact max_le (le_trans (Nat.add_le_add_right heMax_le 1) (le_max_left _ _)) (le_max_right _ _)
  have hg0_le : g0 ≤ rmFullHMax f X.length d := by
    have hga : g0 ≤ g0 * X.length := Nat.le_mul_of_pos_right g0 ha1
    dsimp only [rmFullHMax, g0]; rw [hma]
    exact le_trans hga (le_trans (le_max_right 2 _) (le_max_right _ _))
  have hh0_sq : h0 * h0 + 4 < 2 ^ w := by have := Nat.mul_le_mul hh0_le hh0_le; wr_omega
  have hg0_sq : g0 * g0 + 4 < 2 ^ w := by have := Nat.mul_le_mul hg0_le hg0_le; wr_omega
  have hCgfW : C_gf (X.length, d) * (J.size + 1) + 2 < 2 ^ w := by
    have h1' : C_gf (X.length, d) * (J.size + 1) ≤ cliqueToTableSpace C_gf X.length d g0 J.n J.size := by
      unfold cliqueToTableSpace cliqueRunGfSpace; wr_omega
    have h2' : 2 + cliqueToTableSpace C_gf X.length d g0 J.n J.size ≤ rmSolveRowsOrCliqueSpace T_roc C_gf X.length d h0 g0 J.n J.size := by
      unfold rmSolveRowsOrCliqueSpace; wr_omega
    have h3' : hpEnd + rmSolveRowsOrCliqueSpace T_roc C_gf X.length d h0 g0 J.n J.size + (remAfterSolve + r) < 2 ^ w := hhpEnd_fit
    wr_omega
  wr_set hp0 := h1 + rmFullPrepSpace eB G.n G.m X.length numC portsCap origVCap (rmModTblCapConst X.length d * (G.size + 1))
  have hhp0_lt' : hp0 < 2 ^ w := hhp0_lt
  have hAB : h1 + 22 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + 2 + (G.m + G.m) + G.n ≤ hp0 ∧
      A.vOwner + (G.n + G.n * eB) ≤ hp0 ∧ A.eSup + capE ≤ hp0 ∧ A.eSup + capE + capE ≤ hp0 ∧
      A.eLocU + capE ≤ hp0 ∧ A.eLocV + capE ≤ hp0 ∧ A.noff + (numC + 1) ≤ hp0 ∧
      A.nlist + portsCap ≤ hp0 ∧ A.vlist + G.n ≤ hp0 ∧ A.embR + G.n ≤ hp0 ∧
      A.portsData + portsCap ≤ hp0 ∧ A.repN + numC ≤ hp0 ∧ A.repPrivOff + numC ≤ hp0 ∧
      A.origVOff + (numC + 1) ≤ hp0 ∧ A.origVData + origVCap ≤ hp0 ∧ A.eoff + (numC + 1) ≤ hp0 ∧
      A.elist + G.m ≤ hp0 ∧ A.tblOff + (numC + 1) ≤ hp0 ∧ A.tblData + (rmModTblCapConst X.length d * (G.size + 1)) ≤ hp0 ∧
      A.stPtr + 8 + (capE + capE) ≤ hp0 ∧ h1 + 22 + G.n + 4 * G.m + 1 ≤ hp0 ∧
      G.n + G.n * eB + 2 ≤ hp0 ∧ capE + 2 ≤ hp0 ∧ origVCap + 2 ≤ hp0 :=
    mkRmFullArrs_bounds g h1 G.n G.m X.length eB numC portsCap origVCap (rmModTblCapConst X.length d * (G.size + 1)) hCompR.2.1 hstart
  have hh1_22W : h1 + 22 < 2 ^ w := by have := hAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hst8W : A.stPtr + 8 + (capE + capE) < 2 ^ w := by have := hAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hxJW : A.lid - X.length + X.length < 2 ^ w := by
    have h1' : A.lid ≤ A.stPtr := by dsimp only [A, mkRmFullArrs]; wr_omega
    have h2' : X.length ≤ A.lid := by dsimp only [A, mkRmFullArrs]; wr_omega
    wr_omega
  have hJn_cap' : J.n ≤ G.n + G.n * eB := hJn_cap
  have hJm_cap' : J.m ≤ capE := hJm_cap
  have hjNW : J.n + 2 < 2 ^ w := by have := hAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hjMW : 2 * J.m + 4 < 2 ^ w := by have := hAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have h2ad' : 2 * (X.length + d) * (X.length + d) + 4 * (X.length + d) + 10 < 2 ^ w := by
    have : 2 * (X.length + d) * (X.length + d) = (X.length + d) * (X.length + d) * 2 := by ring
    wr_omega
  have hrow1 := (hallW X.length le_rfl).1
  have hrow2 := (hallW X.length le_rfl).2.1
  unfold RmFullSolveJPre
  dsimp only
  rw [hXJ_len]
  exact ⟨ha1, hJ_v, hXJ_nd, hXJ_lt, hJm_cap', rfl,
    hWL, hh1_22W, hst8W, hxJW,
    hhpEnd_fit, hTrocW,
    hh0_sq, hg0_sq,
    hjMW, hjNW, h2ad',
    hrow1, hrow2, hCgfW, hw22⟩

private lemma rmFullStepTail_blocks {h1 hp0 hpEnd tblJPtr tblJLen v1 : ℕ} {xs : List ℕ}
    (hxs : xs.length = tblJLen) (hh1 : h1 ≤ hp0) (hhp0 : hp0 ≤ hpEnd)
    (htbl_lo : hpEnd + 2 ≤ tblJPtr) (htbl_hi : tblJPtr + tblJLen ≤ v1) :
    Assn.block h1 (hp0 - h1) * Assn.block hp0 (hpEnd - hp0) *
    ((hpEnd ↦ tblJPtr) * (hpEnd + 1 ↦ tblJLen) *
      Assn.block (hpEnd + 2) (tblJPtr - (hpEnd + 2)) *
      Assn.list tblJPtr xs *
      Assn.block (tblJPtr + tblJLen) (v1 - (tblJPtr + tblJLen))) *
    Assn.block v1 8 ≤
    Assn.block h1 (v1 + 8 - h1) := by
  have hsolve : (hpEnd ↦ tblJPtr) * (hpEnd + 1 ↦ tblJLen) *
      Assn.block (hpEnd + 2) (tblJPtr - (hpEnd + 2)) *
      Assn.list tblJPtr xs *
      Assn.block (tblJPtr + tblJLen) (v1 - (tblJPtr + tblJLen)) ≤
      Assn.block hpEnd (v1 - hpEnd) := by
    calc _ ≤ Assn.block hpEnd 1 * Assn.block (hpEnd + 1) 1 *
              Assn.block (hpEnd + 2) (tblJPtr - (hpEnd + 2)) *
              Assn.block tblJPtr tblJLen *
              Assn.block (tblJPtr + tblJLen) (v1 - (tblJPtr + tblJLen)) := by
            gcongr
            · exact pt_le_block_fa _ _
            · exact pt_le_block_fa _ _
            · exact Assn.list_le_block hxs
      _ = Assn.block hpEnd (v1 - hpEnd) := by
            rw [block_merge_fa (by wr_omega), block_merge_fa (by wr_omega),
              block_merge_fa (by wr_omega), block_merge_fa (by wr_omega)]
            congr 1; wr_omega
  calc _ ≤ Assn.block h1 (hp0 - h1) * Assn.block hp0 (hpEnd - hp0) *
            Assn.block hpEnd (v1 - hpEnd) * Assn.block v1 8 := by gcongr
    _ = Assn.block h1 (v1 + 8 - h1) := by
          rw [block_merge_fa (by wr_omega), block_merge_fa (by wr_omega), block_merge_fa (by wr_omega)]
          congr 1; wr_omega

private lemma rmFullStepTail_mkLift {w a d numC g h1 h2 hp hp0 hpEnd tblJPtr v1 eB tblCap capV capE portsCap origVCap eMax remEnd r : ℕ}
    {f C_gf : ℕ × ℕ → ℕ} {G : Graph} {X M_1 L : List ℕ} {R : Finset ℕ} {N : ℕ → List ℕ}
    {A : RmModArrs} {H_rep : ℕ → Graph} {entries : ℕ → List (ConcreteRow × RowWitness)}
    {entries_J : List (ConcreteRow × RowWitness)}
    (hG : G.IsValid) (hX_nd : X.Nodup) (hXa : X.length = a)
    (hM1_len : M_1.length = G.n) (hM1_set : Wram.markSet M_1 = (R : Set ℕ)) (hXR : X.toFinset ⊆ R)
    (hCompR : Wram.IsCompOff G (R : Set ℕ) numC L N) (hstart : start N numC ≤ G.m + G.m)
    (hNlt_a : ∀ c < numC, (N c).length < a)
    (hRep : ∀ c < numC, (H_rep c).IsSimple ∧ (N c).length ≤ (H_rep c).n ∧
      (H_rep c).n ≤ rmModMaxBound f a d ∧
      folio (H_rep c) (Finset.range (N c).length) d =
        folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d ∧
      IsFolioTable (bucketPieceGraph G L N numC c) (List.range (N c).length) List.nodup_range d (entries c))
    (heB_eq : eB = rmModMaxBound f a d) (htblCap_eq : tblCap = rmModTblCapConst a d * (G.size + 1))
    (hcapV_eq : capV = G.n + G.n * eB) (hcapE_eq : capE = G.m + G.n * (eB * eB))
    (hports_eq : portsCap = start N numC)
    (horigV_eq : origVCap = start (fun k => N k ++ adjOf (vertPairs L G.n numC) k) numC)
    (hh2_eq : h2 = h1 + 22 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)))
    (hA_eq : A = mkRmFullArrs g h1 G.n G.m a eB numC portsCap origVCap)
    (hhp0_eq : hp0 = h1 + rmFullPrepSpace eB G.n G.m a numC portsCap origVCap tblCap)
    (htbl_le : (tblDataPrefix entries numC).length ≤ tblCap)
    (hJn_cap : (compactGraph (Wram.inducedGraph G M_1) numC N
      (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).n ≤ capV)
    (hJm_cap : (compactGraph (Wram.inducedGraph G M_1) numC N
      (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).m ≤ capE)
    (hXJ_nd' : (X.map fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0).Nodup)
    (hTblJ : IsFolioTable
      (compactGraph (Wram.inducedGraph G M_1) numC N
        (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep)
      (X.map fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) hXJ_nd' d entries_J)
    (hgW : g + G.encode.length < 2 ^ w) (hhpW : hp + 2 < 2 ^ w)
    (hh1_22W : h1 + 22 < 2 ^ w) (hst8W : A.stPtr + 8 + (capE + capE) < 2 ^ w)
    (hcapEW : capE < 2 ^ w) (hw22 : 22 < 2 ^ w)
    (heB2W : rmModMaxBound f a d * rmModMaxBound f a d * 2 + 4 < 2 ^ w)
    (hlocW : rmFullLocalLinConst f C_gf (fun _ => 0) (fun _ => 0) (fun _ => 0) (a, d) * (G.size + 1) < 2 ^ w)
    (hhp0_le : hp0 ≤ hpEnd) (htbl_lo : hpEnd + 2 ≤ tblJPtr)
    (htbl_hi : tblJPtr + (encodeFolioTable entries_J).length ≤ v1)
    (hliftSp_lt : v1 + (8 + tblCap + 1 + liftOneWitnessWorkSize
      (compactGraph (Wram.inducedGraph G M_1) numC N
        (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).n
      G.n numC (a + d) ((a + d) * (a + d))
      (1 + (a + d) + (compactGraph (Wram.inducedGraph G M_1) numC N
        (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).m)
      ((a + d) * (a + d))
      (1 + (a + d) + (compactGraph (Wram.inducedGraph G M_1) numC N
        (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep).m + tblCap)
      a (max a eB) tblCap) + (remEnd + r) < 2 ^ w) :
    let C_R := Wram.inducedGraph G M_1
    let origV := Wram.inducedOrigV G M_1
    let origE := Wram.inducedOrigE G M_1
    let embRList := embRListStep origV G.n C_R.n
    let J := compactGraph C_R numC N (fun v => embRList.getD v 0) H_rep
    let X_J := X.map fun v => embRList.getD v 0
    ∃ gl : GlueLayout,
      gl.G = G ∧ gl.c = numC ∧ gl.uList.length = C_R.n ∧ gl.CG.J = J ∧
      rmFullLiftWrapSpace gl a d tblCap = 8 + tblCap + 1 + liftOneWitnessWorkSize J.n G.n numC
        (a + d) ((a + d) * (a + d)) (1 + (a + d) + J.m) ((a + d) * (a + d))
        (1 + (a + d) + J.m + tblCap) a (max a eB) tblCap ∧
      rmFullLiftWrapCost gl entries_J a d tblCap ≤ rmLiftCostConst f a d * (G.size + 1) + 720 ∧
      (Assn.list g G.encode * rmFullH2WithOrigV h2 G origV *
        Assn.adj A.noff A.nlist numC N *
        Assn.adj A.eoff A.elist (numC + 1) (adjOf (edgePairs G L numC)) *
        Assn.list (A.eSup + capE) (Wram.padList capE origE) *
        rmModLoopPostStateMem A G C_R numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax =
       liftGlueMem gl g (h2 + 2 + (gl.G.m + gl.G.m))
          A.vOwner A.eSup (A.eSup + capE) A.eLocU A.eLocV
          A.noff A.portsData A.repN A.repPrivOff
          A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData *
        rmFullLiftGlueRest A h2 G C_R M_1 numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax) ∧
      RmFullLiftRunPre w ⟨gl, A, X_J, entries_J, a, d, eB, h2, capE, hpEnd, tblJPtr, tblCap,
          v1, v1 + 8, hp, remEnd + r⟩ g h1 ∧
      liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c (a + d) ((a + d) * (a + d))
        (1 + (a + d) + gl.CG.J.m) ((a + d) * (a + d)) (1 + (a + d) + gl.CG.J.m + tblCap) a gl.maxRepN tblCap + 8 < 2 ^ w ∧
      (∀ entries_G : List (ConcreteRow × RowWitness),
        entries_G.map Prod.fst = entries_J.map Prod.fst →
        (∀ e ∈ entries_G, e.2.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) e.1) →
        IsFolioTable G X hX_nd d entries_G) := by
  subst hXa
  intro C_R origV origE embRList J X_J
  have htbl_le' : (tblDataPrefix entries numC).length ≤ rmModTblCapConst X.length d * (G.size + 1) :=
    htblCap_eq ▸ htbl_le
  let gl := mkGlueLayoutOfCompModel hG hM1_len hM1_set hCompR hNlt_a
    (fun c hc => (hRep c hc).1) (fun c hc => (hRep c hc).2.1)
    (fun c hc => (hRep c hc).2.2.1) (fun c hc => (hRep c hc).2.2.2.1)
    (fun c hc => (hRep c hc).2.2.2.2) htbl_le'
  have hsp_eq : rmFullLiftWrapSpace gl X.length d tblCap = 8 + tblCap + 1 + liftOneWitnessWorkSize J.n G.n numC
      (X.length + d) ((X.length + d) * (X.length + d)) (1 + (X.length + d) + J.m) ((X.length + d) * (X.length + d))
      (1 + (X.length + d) + J.m + tblCap) X.length (max X.length eB) tblCap := by
    dsimp only [rmFullLiftWrapSpace, gl, mkGlueLayoutOfCompModel, concreteGlueOfCompact, J, C_R, origV, embRList]
    rw [heB_eq]
  have hhvEndW : v1 + rmFullLiftWrapSpace gl X.length d tblCap + (remEnd + r) < 2 ^ w := by
    rw [hsp_eq]; exact hliftSp_lt
  have hglue_sp :
      Assn.list g G.encode * rmFullH2WithOrigV h2 G origV *
      Assn.adj A.noff A.nlist numC N *
      Assn.adj A.eoff A.elist (numC + 1) (adjOf (edgePairs G L numC)) *
      Assn.list (A.eSup + capE) (Wram.padList capE origE) *
      rmModLoopPostStateMem A G C_R numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax =
      liftGlueMem gl g (h2 + 2 + (gl.G.m + gl.G.m))
        A.vOwner A.eSup (A.eSup + capE) A.eLocU A.eLocV
        A.noff A.portsData A.repN A.repPrivOff
        A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData *
      rmFullLiftGlueRest A h2 G C_R M_1 numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax := by
    rw [htblCap_eq]
    exact rmFullLift_glueMem_split hG hM1_len hM1_set hCompR hNlt_a
      (fun c hc => (hRep c hc).1) (fun c hc => (hRep c hc).2.1)
      (fun c hc => (hRep c hc).2.2.1) (fun c hc => (hRep c hc).2.2.2.1)
      (fun c hc => (hRep c hc).2.2.2.2) htbl_le' (A := A) (g := g) (h2 := h2)
      (capV := capV) (capE := capE) (origVCap := origVCap) (hpEnd := hpEnd) (eMax := eMax) hJn_cap hJm_cap
  have hliftPre : LiftFolioTablePre w gl X_J hXJ_nd' entries_J (X.length + d) ((X.length + d) * (X.length + d))
      (1 + (X.length + d) + gl.CG.J.m) ((X.length + d) * (X.length + d)) (1 + (X.length + d) + gl.CG.J.m + tblCap) tblCap
      g tblJPtr (h2 + 2 + (G.m + G.m)) A.vOwner A.eSup (A.eSup + capE) A.eLocU A.eLocV
      A.noff A.portsData A.repN A.repPrivOff A.origVOff A.origVData A.eoff A.elist A.tblOff A.tblData
      (v1 + 8) (v1 + 8 + tblCap) (v1 + 8 + tblCap + 1) := by
    rw [hA_eq, hh2_eq, hcapE_eq, hports_eq, horigV_eq, htblCap_eq, heB_eq]
    refine rmFullStepTail_liftPre (r := remEnd + r) hG rfl hM1_len hM1_set hXR hCompR hstart hNlt_a
      hRep htbl_le' (by rw [← heB_eq, ← hcapV_eq]; exact hJn_cap) (by rw [← heB_eq, ← hcapE_eq]; exact hJm_cap)
      hXJ_nd' hTblJ hgW (by rw [hhp0_eq, hports_eq, horigV_eq, htblCap_eq, heB_eq])
      hhp0_le htbl_lo htbl_hi ?_ hlocW
    exact lt_of_eq_of_lt (by
      dsimp only [rmFullLiftWrapSpace, gl, mkGlueLayoutOfCompModel, concreteGlueOfCompact]
      rw [htblCap_eq]; ring) hhvEndW
  have hrunPre : RmFullLiftRunPre w ⟨gl, A, X_J, entries_J, X.length, d, eB, h2, capE, hpEnd, tblJPtr, tblCap,
      v1, v1 + 8, hp, remEnd + r⟩ g h1 := by
    dsimp only [RmFullLiftRunPre]
    exact ⟨rfl, by dsimp only [gl, mkGlueLayoutOfCompModel]; rw [heB_eq],
      by dsimp only [gl, mkGlueLayoutOfCompModel]; rw [htblCap_eq],
      hcapE_eq, hh1_22W,
      by dsimp only [rmFullLiftWrapSpace] at hhvEndW; wr_omega,
      by wr_omega, by wr_omega, hhpW,
      by dsimp only [rmFullLiftWrapSpace] at hhvEndW; wr_omega,
      by rw [heB_eq]; wr_omega,
      by change G.n * (eB * eB) < 2 ^ w; rw [hcapE_eq] at hcapEW; wr_omega, hw22, ⟨hXJ_nd', hliftPre⟩⟩
  have hwork8W : liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c (X.length + d) ((X.length + d) * (X.length + d))
      (1 + (X.length + d) + gl.CG.J.m) ((X.length + d) * (X.length + d))
      (1 + (X.length + d) + gl.CG.J.m + tblCap) X.length gl.maxRepN tblCap + 8 < 2 ^ w := by
    dsimp only [rmFullLiftWrapSpace] at hhvEndW; wr_omega
  have hliftCt : rmFullLiftWrapCost gl entries_J X.length d tblCap ≤ rmLiftCostConst f X.length d * (G.size + 1) + 720 := by
    dsimp only [rmFullLiftWrapCost]
    have h1' := liftFolioTableCost_le_const hG hM1_len hM1_set hCompR hNlt_a
      (fun c hc => (hRep c hc).1) (fun c hc => (hRep c hc).2.1) (fun c hc => (hRep c hc).2.2.1)
      (fun c hc => (hRep c hc).2.2.2.1) (fun c hc => (hRep c hc).2.2.2.2) htbl_le'
      (X_J := X_J) (hXJ_nd := hXJ_nd') (entries_J := entries_J) (List.length_map _) hTblJ
    rw [htblCap_eq]; exact Nat.add_le_add_right h1' 720
  refine ⟨gl, rfl, rfl, by simp [gl, mkGlueLayoutOfCompModel, concreteGlueOfCompact, C_R, Wram.inducedOrigV, Wram.inducedGraph, Wram.subGraph],
    rfl, hsp_eq, hliftCt, hglue_sp, hrunPre, hwork8W, fun entries_G hrowsG hvalG => ?_⟩
  exact folioTable_lift_of_compact_full hG hX_nd hM1_len hM1_set hXR hCompR hNlt_a
    (fun c hc => (hRep c hc).1) (fun c hc => (hRep c hc).2.1) (fun c hc => (hRep c hc).2.2.1)
    (fun c hc => (hRep c hc).2.2.2.1) (fun c hc => (hRep c hc).2.2.2.2) htbl_le'
    hXJ_nd' hTblJ hrowsG hvalG

private theorem rmFullStepTail1_meets {w a0 : ℕ} {f C_gf : ℕ × ℕ → ℕ}
    {T_full : ℕ × ℕ → ℕ → ℕ} {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    {prog : Program} {fTail1 loopP solveJP : ℕ}
    (hproc : prog.procs[fTail1]? = some (rmFullStepTail1Prog loopP solveJP))
    (hloop : Meets w prog loopP (rmModLoopSpec w a0 f T_full))
    (hsolveJ : Meets w prog solveJP (rmFullSolveJSpec w T_roc C_gf)) :
    Meets w prog fTail1 (rmFullStepTail1Spec w a0 f C_gf T_full T_roc) := by
  sep_enter x with hPre
  rcases x with ⟨G, X, d, M_1, R, numC, L, N, g, h1, h2, hp, eB, tblCap, capV, capE, portsCap, origVCap, hp0, A, remSp, remCt, r⟩
  dsimp only [RmFullStepTailPre] at hPre
  obtain ⟨ha0, ha1, heB_eq, htblCap_eq, hcapV_eq, hcapE_eq, hports_eq, horigV_eq, hh2_eq, hA_eq, hhp0_eq,
    hG, hX_nd, hX_lt, hM1_len, hM1_set, hR_lb, hCompR, hstart, horigV_le, hgW, hhpW, hhp0W, hlocW, hBds⟩ := hPre
  subst ha0
  wr_set a := X.length
  wr_set C_R := Wram.inducedGraph G M_1
  wr_set origV := Wram.inducedOrigV G M_1
  wr_set embRList := embRListStep origV G.n C_R.n
  wr_set embRfn := fun v => embRList.getD v 0
  wr_set V := adjOf (vertPairs L G.n numC)
  have hloc := rmFull_locW_facts hlocW
  obtain ⟨h2mW, hGnW, ha2W, hw22, heB2W, _hhMax2W, _h2adW, htcW, _hallW⟩ := hloc
  have hnumC_le : numC ≤ G.n := hCompR.2.1
  have hCR_m : C_R.m ≤ G.m := by
    simp only [C_R, Wram.inducedGraph, Wram.subGraph, Graph.m, Wram.subEdges, List.length_map, Wram.subOrigE]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hemb_len : embRList.length = G.n := length_embRListStep _ _ _
  have hNlt_a : ∀ c < numC, (N c).length < a := compOff_N_len_lt_fa hR_lb hCompR
  have hAlen : A.toList.length = 22 := A.toList_length
  have hAB : h1 + 22 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + 2 + (G.m + G.m) + G.n ≤ hp0 ∧
      A.vOwner + capV ≤ hp0 ∧ A.eSup + capE ≤ hp0 ∧ A.eSup + capE + capE ≤ hp0 ∧
      A.eLocU + capE ≤ hp0 ∧ A.eLocV + capE ≤ hp0 ∧ A.noff + (numC + 1) ≤ hp0 ∧
      A.nlist + portsCap ≤ hp0 ∧ A.vlist + G.n ≤ hp0 ∧ A.embR + G.n ≤ hp0 ∧
      A.portsData + portsCap ≤ hp0 ∧ A.repN + numC ≤ hp0 ∧ A.repPrivOff + numC ≤ hp0 ∧
      A.origVOff + (numC + 1) ≤ hp0 ∧ A.origVData + origVCap ≤ hp0 ∧ A.eoff + (numC + 1) ≤ hp0 ∧
      A.elist + G.m ≤ hp0 ∧ A.tblOff + (numC + 1) ≤ hp0 ∧ A.tblData + tblCap ≤ hp0 ∧
      A.stPtr + 8 + (capE + capE) ≤ hp0 ∧ h1 + 22 + G.n + 4 * G.m + 1 ≤ hp0 ∧
      capV + 2 ≤ hp0 ∧ capE + 2 ≤ hp0 ∧ origVCap + 2 ≤ hp0 := by
    rw [hA_eq, hhp0_eq, hcapV_eq, hcapE_eq]
    exact mkRmFullArrs_bounds g h1 G.n G.m a eB numC portsCap origVCap tblCap hnumC_le (hports_eq ▸ hstart)
  have hhp0_lt : hp0 < 2 ^ w := by wr_omega
  have hh1_22W : h1 + 22 < 2 ^ w := by have := hAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hw7 : 7 < 2 ^ w := by wr_omega
  have hh1_7W : h1 + 7 < 2 ^ w := by wr_omega
  have h7_lt : 7 < A.toList.length := by rw [hAlen]; wr_omega
  have ha_le_lid : a ≤ A.lid := by rw [hA_eq]; dsimp only [mkRmFullArrs]; wr_omega
  have hlidW : A.lid < 2 ^ w := by
    have : A.lid ≤ A.stPtr := by rw [hA_eq]; dsimp only [mkRmFullArrs]; wr_omega
    have := hAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  clear hAB
  sep_step -- lidPtr := mem[h1 + 7]
  have hlid_eq : lidPtr = A.lid := by rw [hlidPtr]; simp [RmModArrs.toList]
  subst hlid_eq
  sep_step -- xJPtr := lidPtr - a
  subst xJPtr
  -- Step 1: Call `loopP(h1, d, numC)`
  wr_set sp0 := rmModLoopRemSpace (rmModSubBudget T_full a d) a d eB G L N numC 0
  have hsp0_le_rem : sp0 ≤ remSp := by
    have h0 := (hBds ⟨0, []⟩ 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).1
    dsimp only [sp0] at h0 ⊢; wr_omega
  wr_set remAfterLoop := remSp - sp0
  have hremLoop_eq : remSp + r = sp0 + (remAfterLoop + r) := by dsimp only [remAfterLoop]; wr_omega
  sep_apply (congrArg (Assn.free hp0) hremLoop_eq)
  have hro_eq :
      Assn.list A.e (edgeCells G.edges) * Assn.adj A.noff A.nlist numC N *
      Assn.adj A.voff A.vlist (numC + 1) V * Assn.adj A.eoff A.elist (numC + 1) (adjOf (edgePairs G L numC)) *
      Assn.list A.embR embRList = rmModReadOnlyMem A G numC L N embRList := by
    unfold rmModReadOnlyMem; rfl
  sep_apply hro_eq
  have hloopPre : RmModLoopPre w a f T_full G C_R R numC d L N (List.replicate G.n 0) embRList
      capV capE portsCap origVCap tblCap hp0 (remAfterLoop + r) h1 A := by
    rw [hA_eq, hhp0_eq, hcapV_eq, hcapE_eq, hports_eq, horigV_eq, htblCap_eq, heB_eq]
    refine rmFullStepTail_loopPre (remSp := remSp) hG hCompR hstart hNlt_a ?_ ?_ hlocW
    · rw [← heB_eq]; dsimp only [remAfterLoop, sp0]; wr_omega
    · rw [← hports_eq, ← horigV_eq, ← htblCap_eq, ← heB_eq, ← hhp0_eq]; exact hhp0W
  have hsp0_def : sp0 = rmModLoopRemSpace (rmModSubBudget T_full a d) a d (rmModMaxBound f a d) G L N numC 0 := by
    dsimp only [sp0]; rw [heB_eq]
  sep_apply (congrArg (fun k => Assn.free hp0 (k + (remAfterLoop + r))) hsp0_def)
  sep_step from (G, C_R, R, numC, d, L, N, List.replicate G.n 0, embRList,
      capV, capE, portsCap, origVCap, tblCap, hp0, remAfterLoop + r, A)
    with hlid' hRep heMax heMax_le hJn_cap hJm_cap htbl_le hhp0_le hhpEnd_le -- x := loopP(...)
  clear hloopPre hsp0_def
  sep_apply hro_eq.symm
  -- Step 2: Call `solveJP(h1, xJPtr, a, d)`
  wr_set J := compactGraph C_R numC N embRfn H_rep
  wr_set X_J := X.map embRfn
  wr_set g0 := 3 * a + d
  wr_set h0 := max (eMax + 1) (max 2 (g0 * a))
  have hJn_le_numC : J.n ≤ G.n + numC * eB := by
    have h1' := privOff_le_add_mul (H_rep := H_rep) (N := N) (base := C_R.n) (M := eB) (c := numC)
      (fun c hc => heB_eq ▸ (hRep c hc).2.2.1)
    have hCR_n : C_R.n ≤ G.n := by
      simp only [C_R, Wram.inducedGraph, Wram.subGraph, Wram.subOrigV]
      exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    change privOff H_rep N C_R.n numC ≤ G.n + numC * eB; wr_omega
  have hJm_le_numC : J.m ≤ G.m + numC * (eB * eB) := by
    have h1' := compactEdgesPrefix_length_le (C_R := C_R) (N := N) (embR := embRfn) (H_rep := H_rep)
      (M := eB) (c := numC) (fun c hc => ⟨(hRep c hc).1, heB_eq ▸ (hRep c hc).2.2.1⟩)
    change (compactEdgesPrefix C_R N embRfn H_rep numC).length ≤ G.m + numC * (eB * eB); wr_omega
  obtain ⟨hSpBd, hCtBd, hTrocW⟩ := hBds J eMax (heB_eq ▸ heMax_le) hJn_le_numC hJm_le_numC
  wr_set solveSp := rmSolveRowsOrCliqueSpace T_roc C_gf a d h0 g0 J.n J.size
  wr_set remAfterSolve := remAfterLoop - solveSp
  have hremSolve_eq : remAfterLoop + r = solveSp + (remAfterSolve + r) := by
    dsimp only [remAfterSolve, remAfterLoop, solveSp, g0, h0, sp0] at hSpBd ⊢; wr_omega
  sep_apply (congrArg (Assn.free hpEnd) hremSolve_eq)
  sep_apply rmModLoopPost_split_solveJ A G C_R numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax
  have hsolvePre : RmFullSolveJPre w T_roc C_gf ⟨A, J, X_J, d, eMax, capE, hpEnd, remAfterSolve + r⟩
      h1 (A.lid - a) := by
    have hhpEnd_fit : hpEnd + solveSp + (remAfterSolve + r) < 2 ^ w := by
      have h1' : hpEnd ≤ hp0 + sp0 := by dsimp only [sp0]; rw [heB_eq]; exact hhpEnd_le
      have h2' : sp0 + solveSp ≤ remSp := by dsimp only [solveSp, g0, h0, sp0] at hSpBd ⊢; wr_omega
      dsimp only [remAfterSolve, remAfterLoop] at *; wr_omega
    rw [hA_eq, hcapE_eq, hports_eq, horigV_eq, heB_eq]
    refine rmFullStepTail_solvePre ha1 rfl hG hX_nd hM1_len hM1_set hR_lb hCompR hstart
      (fun c hc => ⟨(hRep c hc).1, (hRep c hc).2.1, (hRep c hc).2.2.2.1⟩)
      heMax heMax_le (by rw [← heB_eq, ← hcapV_eq]; exact hJn_cap)
      (by rw [← heB_eq, ← hcapE_eq]; exact hJm_cap)
      (by rw [← hports_eq, ← horigV_eq, ← htblCap_eq, ← heB_eq, ← hhp0_eq]; exact hhp0_lt)
      hhpEnd_fit hTrocW hlocW
  have hXJ_len_eq : X_J.length = a := List.length_map _
  have ha_XJ_eq : a = X_J.length := hXJ_len_eq.symm
  sep_apply (congrArg (fun k => Assn.free hpEnd
      (rmSolveRowsOrCliqueSpace T_roc C_gf k d (max (eMax + 1) (max 2 ((3 * k + d) * k))) (3 * k + d) J.n J.size +
        (remAfterSolve + r))) hXJ_len_eq.symm)
  sep_step from (⟨A, J, X_J, d, eMax, capE, hpEnd, remAfterSolve + r⟩ : RmFullSolveJArgs)
    with _ htbl_lo htbl_hi hv1_le hftJ_ex -- v1 := solveJP(...)
  clear hsolvePre hBds
  sep_apply (rmModLoopPost_split_solveJ A G C_R numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax).symm
  have hv1_rem_le : v1 + remAfterSolve ≤ hp0 + remSp := by
    have h1' : hpEnd ≤ hp0 + sp0 := by dsimp only [sp0]; rw [heB_eq]; exact hhpEnd_le
    have hv1' : v1 ≤ hpEnd + solveSp := by
      dsimp only [solveSp, h0, g0]; rw [hXJ_len_eq] at hv1_le; exact hv1_le
    dsimp only [remAfterSolve, remAfterLoop] at hSpBd ⊢; wr_omega
  have hpost : RmFullStepTail1Post w f T_full
      ⟨G, X, d, M_1, R, numC, L, N, g, h1, h2, hp, eB, tblCap, capV, capE, portsCap, origVCap, hp0, A, remSp, remCt, r⟩
      H_rep entries lid' hpEnd eMax tblJPtr v1 remAfterSolve entries_J := by
    dsimp only [RmFullStepTail1Post]
    refine ⟨hlid', fun c hc => Or.inr ⟨(hRep c hc).1, (hRep c hc).2.1, (hRep c hc).2.2.1, (hRep c hc).2.2.2.1, (hRep c hc).2.2.2.2.1⟩,
      htbl_le, hhp0_le, htbl_lo, htbl_hi, hJn_cap, hJm_cap, ?_, hv1_rem_le, by wr_omega, hftJ_ex⟩
    change 8 + tblCap + 1 + liftOneWitnessWorkSize J.n G.n numC (a + d) ((a + d) * (a + d))
      (1 + (a + d) + J.m) ((a + d) * (a + d)) (1 + (a + d) + J.m + tblCap) a (max a eB) tblCap ≤ remAfterSolve
    dsimp only [remAfterSolve, remAfterLoop, solveSp, g0, h0, sp0] at hSpBd ⊢; wr_omega
  have hcr_ok : (rmModLoopRemCost (rmModSubBudget T_full a d) a d (rmModMaxBound f a d) G L N numC 0 + 35 * numC + 140 : ℤ) +
      (rmSolveRowsOrCliqueCost T_roc C_gf a d h0 g0 J.n J.size + 160 : ℤ) +
      (rmLiftCostConst f a d * (G.size + 1) + 760 : ℤ) + 50 ≤ ((remCt - 30 : ℕ) : ℤ) := by
    have h2' : (rmModLoopRemCost (rmModSubBudget T_full a d) a d (rmModMaxBound f a d) G L N numC 0 + 35 * numC + 140) +
        (rmSolveRowsOrCliqueCost T_roc C_gf a d h0 g0 J.n J.size + 160) +
        (rmLiftCostConst f a d * (G.size + 1) + 720) + 120 ≤ remCt := by
      rw [← heB_eq]; exact hCtBd
    have hsub : ((remCt - 30 : ℕ) : ℤ) = (remCt : ℤ) - 30 := by wr_omega
    have h2Z := Nat.cast_le (α := ℤ).mpr h2'
    rw [hsub]; push_cast at h2Z ⊢; wr_linarith only [h2Z]
  clear hloop hsolveJ hRep hSpBd hCtBd hro_eq hremLoop_eq hremSolve_eq hlocW hR_lb hCompR
  sep_step -- return v1
  · push_cast at hcr_ok ⊢; rw [hXJ_len_eq]; dsimp only [h0, g0] at hcr_ok ⊢; wr_linarith only [hcr_ok]

private theorem rmFullStepTail_meets {w a0 : ℕ} {f C_gf : ℕ × ℕ → ℕ}
    {T_full : ℕ × ℕ → ℕ → ℕ} {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    {prog : Program} {fTail tail1P liftWrapP : ℕ}
    (hproc : prog.procs[fTail]? = some (rmFullStepTailProg tail1P liftWrapP))
    (htail1 : Meets w prog tail1P (rmFullStepTail1Spec w a0 f C_gf T_full T_roc))
    (hlift : Meets w prog liftWrapP (rmFullLiftWrapSpec w)) :
    Meets w prog fTail (rmFullStepTailSpec w a0 f C_gf T_full T_roc) := by
  sep_enter x with hPre
  have hPre_copy := hPre
  rcases x with ⟨G, X, d, M_1, R, numC, L, N, g, h1, h2, hp, eB, tblCap, capV, capE, portsCap, origVCap, hp0, A, remSp, remCt, r⟩
  dsimp only [RmFullStepTailPre] at hPre
  obtain ⟨ha0, ha1, heB_eq, htblCap_eq, hcapV_eq, hcapE_eq, hports_eq, horigV_eq, hh2_eq, hA_eq, hhp0_eq,
    hG, hX_nd, hX_lt, hM1_len, hM1_set, hR_lb, hCompR, hstart, horigV_le, hgW, hhpW, hhp0W, hlocW, hBds⟩ := hPre
  subst ha0
  wr_set a := X.length
  wr_set C_R := Wram.inducedGraph G M_1
  wr_set origV := Wram.inducedOrigV G M_1
  wr_set origE := Wram.inducedOrigE G M_1
  wr_set embRList := embRListStep origV G.n C_R.n
  wr_set embRfn := fun v => embRList.getD v 0
  wr_set V := adjOf (vertPairs L G.n numC)
  have hloc := rmFull_locW_facts hlocW
  obtain ⟨h2mW, hGnW, ha2W, hw22, heB2W, _, _, _, _⟩ := hloc
  have hnumC_le : numC ≤ G.n := hCompR.2.1
  have hCR_m : C_R.m ≤ G.m := by
    simp only [C_R, Wram.inducedGraph, Wram.subGraph, Graph.m, Wram.subEdges, List.length_map, Wram.subOrigE]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hoe_len : origE.length = C_R.m := by
    simp only [C_R, origE, Wram.inducedGraph, Wram.subGraph, Graph.m, Wram.subEdges, Wram.inducedOrigE, List.length_map]
  have hemb_len : embRList.length = G.n := length_embRListStep _ _ _
  have hNlt_a : ∀ c < numC, (N c).length < a := compOff_N_len_lt_fa hR_lb hCompR
  have hAlen : A.toList.length = 22 := A.toList_length
  have hg2W : g + 2 < 2 ^ w := by have := graph_encode_length G; wr_omega
  have hAB : h1 + 22 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + 2 + (G.m + G.m) + G.n ≤ hp0 ∧
      A.vOwner + capV ≤ hp0 ∧ A.eSup + capE ≤ hp0 ∧ A.eSup + capE + capE ≤ hp0 ∧
      A.eLocU + capE ≤ hp0 ∧ A.eLocV + capE ≤ hp0 ∧ A.noff + (numC + 1) ≤ hp0 ∧
      A.nlist + portsCap ≤ hp0 ∧ A.vlist + G.n ≤ hp0 ∧ A.embR + G.n ≤ hp0 ∧
      A.portsData + portsCap ≤ hp0 ∧ A.repN + numC ≤ hp0 ∧ A.repPrivOff + numC ≤ hp0 ∧
      A.origVOff + (numC + 1) ≤ hp0 ∧ A.origVData + origVCap ≤ hp0 ∧ A.eoff + (numC + 1) ≤ hp0 ∧
      A.elist + G.m ≤ hp0 ∧ A.tblOff + (numC + 1) ≤ hp0 ∧ A.tblData + tblCap ≤ hp0 ∧
      A.stPtr + 8 + (capE + capE) ≤ hp0 ∧ h1 + 22 + G.n + 4 * G.m + 1 ≤ hp0 ∧
      capV + 2 ≤ hp0 ∧ capE + 2 ≤ hp0 ∧ origVCap + 2 ≤ hp0 := by
    rw [hA_eq, hhp0_eq, hcapV_eq, hcapE_eq]
    exact mkRmFullArrs_bounds g h1 G.n G.m a eB numC portsCap origVCap tblCap hnumC_le (hports_eq ▸ hstart)
  have hAe_eq : A.e = g + 2 := by rw [hA_eq]; rfl
  have hh1_22W : h1 + 22 < 2 ^ w := by have := hAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hst8W : A.stPtr + 8 + (capE + capE) < 2 ^ w := by have := hAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hh2W : h1 + 22 + G.n + 4 * G.m + 1 < 2 ^ w := by have := hAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hcapEW : capE < 2 ^ w := by have := hAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hw4 : 4 < 2 ^ w := by wr_omega
  have hw10 : 10 < 2 ^ w := by wr_omega
  have hg0W : g < 2 ^ w := by wr_omega
  have hg1W : g + 1 < 2 ^ w := by wr_omega
  have hh1_10W : h1 + 10 < 2 ^ w := by wr_omega
  have h10_lt : 10 < A.toList.length := by rw [hAlen]; wr_omega
  have hstW : A.stPtr < 2 ^ w := by wr_omega
  have h4mW : 4 * G.m < 2 ^ w := by wr_omega
  have hh1_22nW : h1 + 22 + G.n < 2 ^ w := by wr_omega
  have hh1_22n4mW : h1 + 22 + G.n + 4 * G.m < 2 ^ w := by wr_omega
  have hremCt_ge : 120 ≤ remCt := by
    have h0 := (hBds ⟨0, []⟩ 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).2.1
    wr_omega
  clear hAB hBds
  -- Read `n, m, stPtr, crN, h2`
  sep_apply Wram.list_encode_eq g G
  sep_step -- n := mem[g]
  sep_step -- m := mem[g + 1]
  sep_apply (Wram.list_encode_eq g G).symm
  sep_step -- stPtr := mem[h1 + 10]
  have hst_eq : stPtr = A.stPtr := by rw [hstPtr]; simp [RmModArrs.toList]
  subst hst_eq
  sep_apply rmFullPrep2InitState_split_loop A C_R origE numC capV capE portsCap origVCap tblCap hp0
  sep_apply rmModLoopStateMem_split_st0 A numC capV capE portsCap origVCap tblCap C_R.edges hp0 0
    (List.replicate C_R.n 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0)
    [] [] [] [] [] [] []
  sep_step -- crN := mem[stPtr]
  have hcrN_eq : crN = C_R.n := by rw [hcrN, List.length_replicate]
  subst hcrN_eq
  sep_apply (rmModLoopStateMem_split_st0 A numC capV capE portsCap origVCap tblCap C_R.edges hp0 0
    (List.replicate C_R.n 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0)
    [] [] [] [] [] [] []).symm
  sep_step -- h2 := h1 + 22 + n + 4 * m + 1
  have hh2_val : h2_1 = h2 := by wr_omega
  subst h2_1
  -- Split `G.encode` so `A.e` passes to `tail1P`
  have hGenc : G.encode = [G.n, G.m] ++ edgeCells G.edges := by
    simp [Graph.encode, Graph.m, encPairs, edgeCells]
  sep_apply (show Assn.list g G.encode = Assn.list g [G.n, G.m] * Assn.list A.e (edgeCells G.edges) by
    rw [hAe_eq, hGenc, Assn.list_append]; rfl)
  sep_step from (⟨G, X, d, M_1, R, numC, L, N, g, h1, h2, hp, eB, tblCap, capV, capE, portsCap, origVCap, hp0, A,
      remSp, remCt, r⟩ : RmFullStepTailArgs) with hTail1Post -- v1 := tail1P(...)
  clear hPre_copy
  sep_apply (show Assn.list g [G.n, G.m] * Assn.list A.e (edgeCells G.edges) = Assn.list g G.encode by
    rw [hAe_eq, hGenc, Assn.list_append]; rfl)
  dsimp only [RmFullStepTail1Post] at hTail1Post
  obtain ⟨hlid', hRepOr, htbl_le, hhp0_le, htbl_lo, htbl_hi, hJn_cap, hJm_cap, hliftSp_le, hv1_rem_le, hv1_remW, hXJ_nd', hTblJ⟩ := hTail1Post
  have hRep : ∀ c < numC, (H_rep c).IsSimple ∧ (N c).length ≤ (H_rep c).n ∧
      (H_rep c).n ≤ rmModMaxBound f a d ∧
      folio (H_rep c) (Finset.range (N c).length) d =
        folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d ∧
      IsFolioTable (bucketPieceGraph G L N numC c) (List.range (N c).length) List.nodup_range d (entries c) :=
    fun c hc => by
      rcases hRepOr c hc with h | h
      · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
      · exact h
  clear hRepOr
  wr_set J := compactGraph C_R numC N embRfn H_rep
  wr_set X_J := X.map embRfn
  wr_set liftSp := 8 + tblCap + 1 + liftOneWitnessWorkSize J.n G.n numC (a + d) ((a + d) * (a + d))
      (1 + (a + d) + J.m) ((a + d) * (a + d)) (1 + (a + d) + J.m + tblCap) a (max a eB) tblCap
  wr_set remEnd := remAfterSolve - liftSp
  have hhvEndW : v1 + liftSp + (remEnd + r) < 2 ^ w := by dsimp only [remEnd]; wr_omega
  obtain ⟨gl, _hgl_G, hgl_c, hgl_u, hgl_J, hgl_sp, hgl_ct, hglue_sp, hrunPre, hwork8W, hftG_of⟩ :=
    rmFullStepTail_mkLift (hp := hp) (eMax := eMax) (remEnd := remEnd) (r := r)
      hG hX_nd rfl hM1_len hM1_set hR_lb.1 hCompR hstart hNlt_a hRep
      heB_eq htblCap_eq hcapV_eq hcapE_eq hports_eq horigV_eq hh2_eq hA_eq hhp0_eq
      htbl_le hJn_cap hJm_cap hXJ_nd' hTblJ hgW hhpW hh1_22W hst8W hcapEW hw22 heB2W hlocW
      hhp0_le htbl_lo htbl_hi hhvEndW
  have hgl_sp_eq : rmFullLiftWrapSpace gl a d tblCap = liftSp := hgl_sp
  have hremLift_eq : remAfterSolve + r = rmFullLiftWrapSpace gl a d tblCap + (remEnd + r) := by
    rw [hgl_sp_eq]; dsimp only [remEnd]; wr_omega
  sep_apply (congrArg (Assn.free v1) hremLift_eq)
  sep_apply hglue_sp
  sep_apply rmFullLiftGlueRest_split_st A h2 G C_R M_1 numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax
  sep_apply (show (A.stPtr ↦ J.n) * (A.stPtr + 1 ↦ J.m) = (A.stPtr ↦ gl.CG.J.n) * (A.stPtr + 1 ↦ gl.CG.J.m) by rw [hgl_J])
  have hgl_c' : numC = gl.c := hgl_c.symm
  have hgl_u' : C_R.n = gl.uList.length := hgl_u.symm
  sep_step from (⟨gl, A, X_J, entries_J, a, d, eB, h2, capE, hpEnd, tblJPtr, tblCap, v1, hp, remEnd + r⟩ :
      RmFullLiftWrapArgs)
    with _ _ _ hencG_le hrowsG_eq hvalG -- vEnd := liftWrapP(...)
  clear hrunPre hwork8W hgl_c' hgl_u'
  sep_apply (show (A.stPtr ↦ gl.CG.J.n) * (A.stPtr + 1 ↦ gl.CG.J.m) = (A.stPtr ↦ J.n) * (A.stPtr + 1 ↦ J.m) by rw [hgl_J])
  sep_apply (rmFullLiftGlueRest_split_st A h2 G C_R M_1 numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax).symm
  sep_apply hglue_sp.symm
  have hcollapse :
      Assn.list h1 A.toList * rmFullPrepDeadNoH2 h1 G numC L N *
      rmFullH2WithOrigV h2 G origV * Assn.list A.embR embRList *
      Assn.adj A.noff A.nlist numC N * Assn.adj A.voff A.vlist (numC + 1) V *
      Assn.adj A.eoff A.elist (numC + 1) (adjOf (edgePairs G L numC)) *
      Assn.list (A.lid - a) X_J * Assn.list A.lid lid' *
      Assn.list (A.eSup + capE) (Wram.padList capE origE) *
      (A.stPtr + 6 ↦ J.n) * (A.stPtr + 7 ↦ J.m) *
      rmModLoopPostStateMem A G C_R numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax ≤
      Assn.block h1 (hp0 - h1) := by
    have hA_lid_a : A.lid - a = h1 + 22 + phase1Space G.n G.m + bucketSpace G.n G.m numC := by
      rw [hA_eq]; dsimp only [mkRmFullArrs]; wr_omega
    rw [hA_lid_a, hA_eq, hh2_eq, hhp0_eq, hcapV_eq, hcapE_eq, hports_eq, horigV_eq]
    exact rmFullPrep_collapse_block (g := g) (h1 := h1) (eB := eB) (a := a) (numC := numC)
      (tblCap := tblCap) (G := G) (C_R := C_R) (L := L) (origV := origV) (origE := origE)
      (embRList := embRList) (lid' := lid') (X_J := X_J) (N := N) (H_rep := H_rep) (entries := entries)
      (hpEnd := hpEnd) (eMax := eMax) hCompR.1 hnumC_le hstart
      (le_trans (List.length_filter_le _ _) (by rw [List.length_range]))
      hemb_len hlid' (List.length_map _) hCR_m hoe_len
      (by rw [← hcapV_eq]; exact hJn_cap) (by rw [← hcapE_eq]; exact hJm_cap) htbl_le
  sep_apply hcollapse
  sep_apply rmFullStepTail_blocks rfl (by rw [hhp0_eq]; exact Nat.le_add_right _ _) hhp0_le htbl_lo htbl_hi
  subst vEnd
  sep_apply (show Assn.free (v1 + rmFullLiftWrapSpace gl a d tblCap) (remEnd + r) =
      Assn.free (v1 + rmFullLiftWrapSpace gl a d tblCap) r *
      Assn.free (v1 + rmFullLiftWrapSpace gl a d tblCap + r) remEnd by
    rw [Nat.add_comm remEnd r, free_split_fa])
  sep_apply (show Assn.free (v1 + rmFullLiftWrapSpace gl a d tblCap + r) remEnd ≤ Assn.gc from (Assn.noDebt_list _ _).le_gc)
  have hftG : IsFolioTable G X hX_nd d entries_G := hftG_of entries_G hrowsG_eq hvalG
  have hvEnd_le_rem : v1 + rmFullLiftWrapSpace gl a d tblCap ≤ hp0 + remSp := by rw [hgl_sp_eq]; wr_omega
  have hvEnd_ge : v1 + 8 + (encodeFolioTable entries_G).length ≤ v1 + rmFullLiftWrapSpace gl a d tblCap := by
    rw [hgl_sp_eq]; dsimp only [liftSp]; wr_omega
  have hhp0_le_v18 : hp0 ≤ v1 + 8 := by wr_omega
  have hh1_le_v18 : h1 ≤ v1 + 8 := by
    have : h1 ≤ hp0 := by rw [hhp0_eq]; exact Nat.le_add_right _ _
    wr_omega
  have hcr_ok : (rmFullLiftWrapCost gl entries_J a d tblCap : ℤ) + 40 ≤
      (rmLiftCostConst f X.length d * (G.size + 1) + 760 : ℤ) := by
    have hnat : rmFullLiftWrapCost gl entries_J a d tblCap + 40 ≤
        rmLiftCostConst f X.length d * (G.size + 1) + 760 := by
      have hct' : rmFullLiftWrapCost gl entries_J a d tblCap ≤ rmLiftCostConst f X.length d * (G.size + 1) + 720 := hgl_ct
      wr_omega
    exact_mod_cast hnat
  have hrem_sub : (remCt : ℤ) - ((remCt - 30 : ℕ) : ℤ) = 30 := by wr_omega
  clear htail1 hlift hM1_len hM1_set hR_lb hCompR hstart horigV_le hlocW hRep hTblJ
    hglue_sp hcollapse hftG_of hgl_sp hgl_ct hgl_c hgl_u hgl_J _hgl_G hgl_sp_eq
  sep_step -- return vEnd
  · push_cast at hcr_ok ⊢; wr_linarith only [hcr_ok, hrem_sub]
  · exact ⟨hX_nd, hftG⟩

/-! ## Section 3: Recursive step `a ≥ 1` (`rmFullStepProg`) -/

/-- Full recursive step (`a ≥ 1`) of model-mode Lemma 14.1: evaluates `(eB, tc)`, computes a
linked bag `R` via `lbP`, runs `rmFullPrepProg`, extracts `numC = A.repPrivOff - A.repN`, and
calls `rmFullStepTailProg`, returning `v`. -/
wram_def rmFullStepProg (evalBdsP lbP prepP stepTailP : ℕ) (d, g, xPtr, a, hp) {
  hLb := evalBdsP(a, d, hp + 2)
  eB := mem[hp + 2]
  tc := mem[hp + 3]
  gN := mem[g]
  gM := mem[g + 1]
  tblCap := tc * (gN + gM + 1)
  h1 := lbP(a, g, xPtr, a, hLb)
  mPtr := mem[hLb]
  hp0 := prepP(g, xPtr, a, mPtr, h1, eB, tblCap)
  rN := mem[h1 + 15]
  rPO := mem[h1 + 16]
  numC := rPO - rN
  v := stepTailP(a, d, g, h1, eB, numC, tblCap, hp)
  return v
}

private lemma rmFullStep_merge_blocks {hp hLb mPtr h1 outPtr n : ℕ} {M_1 : List ℕ}
    (hM1 : M_1.length = n) (hLb_lo : hp + 2 + 2 ≤ hLb) (hm_lo : hLb + 2 ≤ mPtr)
    (hm_hi : mPtr + n ≤ h1) (hout_lo : h1 ≤ outPtr) :
    Assn.block (hp + 2) (hLb - (hp + 2)) *
      (hLb ↦ mPtr) * (hLb + 1 ↦ n) *
      Assn.block (hLb + 2) (mPtr - (hLb + 2)) *
      Assn.list mPtr M_1 *
      Assn.block (mPtr + n) (h1 - (mPtr + n)) *
      Assn.block h1 (outPtr - h1) ≤
      Assn.block (hp + 2) (outPtr - (hp + 2)) := by
  have hlb : (hLb ↦ mPtr) * (hLb + 1 ↦ n) *
      Assn.block (hLb + 2) (mPtr - (hLb + 2)) *
      Assn.list mPtr M_1 *
      Assn.block (mPtr + n) (h1 - (mPtr + n)) ≤ Assn.block hLb (h1 - hLb) := by
    calc _ ≤ Assn.block hLb 1 * Assn.block (hLb + 1) 1 *
              Assn.block (hLb + 2) (mPtr - (hLb + 2)) *
              Assn.block mPtr n * Assn.block (mPtr + n) (h1 - (mPtr + n)) := by
            gcongr
            · exact pt_le_block_fa _ _
            · exact pt_le_block_fa _ _
            · exact Assn.list_le_block hM1
      _ = Assn.block hLb (h1 - hLb) := by
            rw [block_merge_fa (by wr_omega), block_merge_fa (by wr_omega),
              block_merge_fa (by wr_omega), block_merge_fa (by wr_omega)]
            congr 1; wr_omega
  calc _ = Assn.block (hp + 2) (hLb - (hp + 2)) *
            ((hLb ↦ mPtr) * (hLb + 1 ↦ n) * Assn.block (hLb + 2) (mPtr - (hLb + 2)) *
              Assn.list mPtr M_1 * Assn.block (mPtr + n) (h1 - (mPtr + n))) *
            Assn.block h1 (outPtr - h1) := by ac_rfl
    _ ≤ Assn.block (hp + 2) (hLb - (hp + 2)) * Assn.block hLb (h1 - hLb) *
          Assn.block h1 (outPtr - h1) := by gcongr
    _ = Assn.block (hp + 2) (outPtr - (hp + 2)) := by
          rw [block_merge_fa (by wr_omega), block_merge_fa (by wr_omega)]; congr 1; wr_omega

private def rmFullStepSpec (w : ℕ) (T_full : ℕ × ℕ → ℕ → ℕ) (lim : ℕ) :
    Spec (ℕ × Graph × List ℕ × ℕ) where
  pre := fun (d, G, X, r) args => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ),
    ⌜args = [d, g, xPtr, X.length, hp] ∧ 1 ≤ X.length ∧ X.length < lim ∧
      G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      g + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧ hp + T_full (X.length, d) G.size + r < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    Assn.free hp (T_full (X.length, d) G.size + r) * $ ((T_full (X.length, d) G.size - 20 : ℕ) : ℤ)
  post := (rootedFolioSpec w T_full).post

/-- Top-level recursive model-mode procedure for **Lemma 14.1** (`RootedMinor`, request (i)):
dispatches `a = 0` to `baseP` (`rmFullBaseProg`) and `a ≥ 1` to `stepP` (`rmFullStepProg`). -/
wram_def rmRecFullProg (baseP stepP : ℕ) (d, g, xPtr, a, hp) {
  if a == 0 {
    v := baseP(d, g, xPtr, hp)
    return v
  } else {
    v := stepP(d, g, xPtr, a, hp)
    return v
  }
}

private lemma rmFullStep_tailPre_and_ct {w a d numC g hp hLb h1 r : ℕ}
    {f C_gf : ℕ × ℕ → ℕ} {T_eb T_tc tLb : ℕ → ℕ} {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hroc_al : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    {G : Graph} {X M L : List ℕ} {R : Finset ℕ} {N : ℕ → List ℕ}
    (ha_eq : X.length = a) (ha1 : 1 ≤ a) (hG : G.IsValid) (hX_nd : X.Nodup) (hX_lt : ∀ v ∈ X, v < G.n)
    (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ)) (hR_lb : IsLinkedBag G X.toFinset R a)
    (hCompR : Wram.IsCompOff G (R : Set ℕ) numC L N) (hstart : start N numC ≤ G.m + G.m)
    (horigV_le : start (fun k => N k ++ adjOf (vertPairs L G.n numC) k) numC ≤ G.m + G.m + G.n)
    (hgW : g + G.encode.length < 2 ^ w) (hhpW : hp + rmFullRecBudget f C_gf T_eb T_tc tLb C_roc (a, d) G.size + r < 2 ^ w)
    (hloc0_W : rmFullLocalLinConst f C_gf (fun _ => 0) (fun _ => 0) (fun _ => 0) (a, d) * (G.size + 1) < 2 ^ w)
    (hhLb_hi : hLb ≤ hp + 2 + rmFullEvalBoundsSpace T_eb T_tc a d)
    (hh1_le : h1 ≤ hLb + tLb a * (G.size + 1))
    (hT_ge_pre : 2 + rmFullEvalBoundsSpace T_eb T_tc a d + tLb a * (G.size + 1) +
      rmFullPrepSpaceMax (rmModMaxBound f a d) G.n G.m a (rmModTblCapConst a d * (G.size + 1)) ≤
      rmFullRecBudget f C_gf T_eb T_tc tLb C_roc (a, d) G.size)
    (hsp_le_max : rmFullPrepSpace (rmModMaxBound f a d) G.n G.m a numC (start N numC)
        (start (fun k => N k ++ adjOf (vertPairs L G.n numC) k) numC) (rmModTblCapConst a d * (G.size + 1)) ≤
      rmFullPrepSpaceMax (rmModMaxBound f a d) G.n G.m a (rmModTblCapConst a d * (G.size + 1))) :
    let T_full := rmFullRecBudget f C_gf T_eb T_tc tLb C_roc
    let eB0 := rmModMaxBound f a d
    let tblCap0 := rmModTblCapConst a d * (G.size + 1)
    let V := adjOf (vertPairs L G.n numC)
    let portsCap := start N numC
    let origVCap := start (fun k => N k ++ V k) numC
    let capV := G.n + G.n * eB0
    let capE := G.m + G.n * (eB0 * eB0)
    let h2 := h1 + 22 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let A := mkRmFullArrs g h1 G.n G.m a eB0 numC portsCap origVCap
    let sp := rmFullPrepSpace eB0 G.n G.m a numC portsCap origVCap tblCap0
    let remAfterEb := T_full (a, d) G.size - (2 + rmFullEvalBoundsSpace T_eb T_tc a d)
    let remAfterLb := remAfterEb - tLb a * (G.size + 1)
    let remAfterPrep := remAfterLb - rmFullPrepSpaceMax eB0 G.n G.m a tblCap0
    let remTailSp := (rmFullPrepSpaceMax eB0 G.n G.m a tblCap0 - sp) + remAfterPrep
    let remTailCt := T_full (a, d) G.size - 20 -
      (rmFullEvalBoundsCost T_eb T_tc a d + tLb a * (G.size + 1) + rmFullPrepCost G.n G.m a + 100)
    RmFullStepTailPre w a f C_gf T_full T_roc
      ⟨G, X, d, M, R, numC, L, N, g, h1, h2, hp, eB0, tblCap0, capV, capE, portsCap, origVCap, h1 + sp, A, remTailSp, remTailCt, r⟩ ∧
    (rmFullEvalBoundsCost T_eb T_tc a d : ℤ) + (tLb a * (G.size + 1) : ℤ) +
      (rmFullPrepCost G.n G.m a : ℤ) + (remTailCt : ℤ) + 100 = ((T_full (a, d) G.size - 20 : ℕ) : ℤ) := by
  intro T_full eB0 tblCap0 V portsCap origVCap capV capE h2 A sp remAfterEb remAfterLb remAfterPrep remTailSp remTailCt
  subst ha_eq
  have hNlt_a : ∀ c < numC, (N c).length < X.length := compOff_N_len_lt_fa hR_lb hCompR
  have hrem_tot : 2 + rmFullEvalBoundsSpace T_eb T_tc X.length d + tLb X.length * (G.size + 1) +
      sp + remTailSp = T_full (X.length, d) G.size := by
    have hsub := Nat.add_sub_of_le hsp_le_max
    have h1' : 2 + rmFullEvalBoundsSpace T_eb T_tc X.length d + tLb X.length * (G.size + 1) +
        rmFullPrepSpaceMax eB0 G.n G.m X.length tblCap0 + remAfterPrep = T_full (X.length, d) G.size := by
      dsimp only [remAfterPrep, remAfterLb, remAfterEb, T_full, eB0, tblCap0] at hT_ge_pre ⊢; wr_omega
    dsimp only [remTailSp]
    wr_linarith only [hsub, h1']
  have hhp0_tailW : h1 + sp + remTailSp + r < 2 ^ w := by
    wr_linarith only [hrem_tot, hhLb_hi, hh1_le, hhpW]
  have hhp2W : hp + 2 < 2 ^ w := by wr_omega
  have htail_bds : ∀ (J : Graph) (eMax : ℕ), eMax ≤ eB0 → J.n ≤ G.n + numC * eB0 →
      J.m ≤ G.m + numC * (eB0 * eB0) →
      let g0 := 3 * X.length + d; let h0 := max (eMax + 1) (max 2 (g0 * X.length))
      let K := X.length + d; let trCap := 1 + K + J.m; let jnCap := K * K; let eCap := trCap + tblCap0
      let workSz := liftOneWitnessWorkSize J.n G.n numC K jnCap trCap jnCap eCap X.length (max X.length eB0) tblCap0
      rmModLoopRemSpace (rmModSubBudget T_full X.length d) X.length d eB0 G L N numC 0 +
        rmSolveRowsOrCliqueSpace T_roc C_gf X.length d h0 g0 J.n J.size +
        (8 + tblCap0 + 1 + workSz) ≤ remTailSp ∧
      (rmModLoopRemCost (rmModSubBudget T_full X.length d) X.length d eB0 G L N numC 0 + 35 * numC + 140) +
        (rmSolveRowsOrCliqueCost T_roc C_gf X.length d h0 g0 J.n J.size + 160) +
        (rmLiftCostConst f X.length d * (G.size + 1) + 720) + 120 ≤ remTailCt ∧
      T_roc (h0, X.length, d) J.size + 2 < 2 ^ w := by
    intro J eMax heMaxM hJn hJm
    have hbud := rmFullStep_budget_arith (f := f) (C_gf := C_gf) (T_eb := T_eb) (T_tc := T_tc)
      (tLb := tLb) (T_roc := T_roc) hroc_al ha1 hG hCompR hNlt_a heMaxM hJn hJm
    refine ⟨?_, ?_, ?_⟩
    · have h1' := hbud.1
      change 2 + rmFullEvalBoundsSpace T_eb T_tc X.length d + tLb X.length * (G.size + 1) +
        rmFullPrepSpaceMax eB0 G.n G.m X.length tblCap0 +
        rmModLoopRemSpace (rmModSubBudget T_full X.length d) X.length d eB0 G L N numC 0 +
        rmSolveRowsOrCliqueSpace T_roc C_gf X.length d (max (eMax + 1) (max 2 ((3 * X.length + d) * X.length)))
          (3 * X.length + d) J.n J.size +
        (8 + tblCap0 + 1 + liftOneWitnessWorkSize J.n G.n numC (X.length + d) ((X.length + d) * (X.length + d))
          (1 + (X.length + d) + J.m) ((X.length + d) * (X.length + d)) (1 + (X.length + d) + J.m + tblCap0)
          X.length (max X.length eB0) tblCap0) ≤ T_full (X.length, d) G.size at h1'
      wr_linarith only [h1', hrem_tot, hsp_le_max]
    · have h2' := hbud.2.1
      have hsub : ∀ A B C : ℕ, A + B + 400 ≤ C → B + 120 ≤ C - 20 - (A + 100) := fun _ _ _ h => by wr_omega
      exact hsub (rmFullEvalBoundsCost T_eb T_tc X.length d + tLb X.length * (G.size + 1) + rmFullPrepCost G.n G.m X.length)
        ((rmModLoopRemCost (rmModSubBudget T_full X.length d) X.length d eB0 G L N numC 0 + 35 * numC + 140) +
         (rmSolveRowsOrCliqueCost T_roc C_gf X.length d (max (eMax + 1) (max 2 ((3 * X.length + d) * X.length)))
           (3 * X.length + d) J.n J.size + 160) +
         (rmLiftCostConst f X.length d * (G.size + 1) + 720))
        (T_full (X.length, d) G.size) (by dsimp only [T_full, eB0, tblCap0] at h2' ⊢; wr_linarith only [h2'])
    · have h1' := hbud.1
      have hroc_le : T_roc (max (eMax + 1) (max 2 ((3 * X.length + d) * X.length)), X.length, d) J.size + 2 ≤
          rmSolveRowsOrCliqueSpace T_roc C_gf X.length d
            (max (eMax + 1) (max 2 ((3 * X.length + d) * X.length))) (3 * X.length + d) J.n J.size := by
        unfold rmSolveRowsOrCliqueSpace; wr_omega
      wr_omega
  have hct_eq : (rmFullEvalBoundsCost T_eb T_tc X.length d : ℤ) + (tLb X.length * (G.size + 1) : ℤ) +
      (rmFullPrepCost G.n G.m X.length : ℤ) + (remTailCt : ℤ) + 100 = ((T_full (X.length, d) G.size - 20 : ℕ) : ℤ) := by
    have hbud := rmFullStep_budget_arith (f := f) (C_gf := C_gf) (T_eb := T_eb) (T_tc := T_tc)
      (tLb := tLb) (T_roc := T_roc) (d := d) hroc_al ha1 hG hCompR hNlt_a (eMax := 0) (Nat.zero_le _)
      (J := ⟨0, []⟩) (Nat.zero_le _) (Nat.zero_le _)
    have h2' := hbud.2.1
    have hsum : rmFullEvalBoundsCost T_eb T_tc X.length d + tLb X.length * (G.size + 1) +
        rmFullPrepCost G.n G.m X.length + remTailCt + 100 = T_full (X.length, d) G.size - 20 := by
      dsimp only [remTailCt, T_full] at h2' ⊢; wr_omega
    exact_mod_cast hsum
  exact ⟨⟨rfl, ha1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hG, hX_nd, hX_lt, hM_len, hM_set,
    hR_lb, hCompR, hstart, horigV_le, hgW, hhp2W, hhp0_tailW, hloc0_W, htail_bds⟩, hct_eq⟩

private theorem rmFullStep_meets {w aLim : ℕ} {f C_gf : ℕ × ℕ → ℕ} {T_eb T_tc tLb : ℕ → ℕ}
    {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hroc_al : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    {prog : Program} {fRec fBase fStep evalBdsP lbP prepP stepTailP : ℕ}
    (hprocRec : prog.procs[fRec]? = some (rmRecFullProg fBase fStep))
    (hprocStep : prog.procs[fStep]? = some (rmFullStepProg evalBdsP lbP prepP stepTailP))
    (hevalBds : Meets w prog evalBdsP (rmFullEvalBoundsSpec w f T_eb T_tc))
    (hlb : Meets w prog lbP (linkedBagSpec w tLb))
    (hprep : Meets w prog prepP (rmFullPrepSpec w))
    (htail : ∀ a',
      Meets w prog fRec ((rootedFolioSpec w (rmFullRecBudget f C_gf T_eb T_tc tLb C_roc)).below
        (fun x _ => x.2.2.1.length) a') →
      Meets w prog stepTailP (rmFullStepTailSpec w a' f C_gf
        (rmFullRecBudget f C_gf T_eb T_tc tLb C_roc) T_roc))
    (ih : Meets w prog fRec ((rootedFolioSpec w (rmFullRecBudget f C_gf T_eb T_tc tLb C_roc)).below
      (fun x _ => x.2.2.1.length) aLim)) :
    Meets w prog fStep (rmFullStepSpec w (rmFullRecBudget f C_gf T_eb T_tc tLb C_roc) (aLim + 1)) := by
  let T_full := rmFullRecBudget f C_gf T_eb T_tc tLb C_roc
  sep_enter ⟨d, G, X, r⟩ with ha1 hXa hG hX_nd hX_lt hgW hxW hhpW
  change hp + T_full (X.length, d) G.size + r < 2 ^ w at hhpW
  wr_set a := X.length
  wr_set eB0 := rmModMaxBound f a d
  wr_set tc0 := rmModTblCapConst a d
  wr_set tblCap0 := tc0 * (G.size + 1)
  have ih_X : Meets w prog fRec ((rootedFolioSpec w T_full).below (fun x _ => x.2.2.1.length) a) := by
    refine ⟨rmRecFullProg fBase fStep, hprocRec, fun x args => ?_⟩
    refine (ih.tri hprocRec x args).mono_pre fun ρ => ?_
    exact Assn.mul_le_mul_of_le le_rfl (Assn.pure_mul_le.mpr fun hlt => Assn.le_pure_mul (by wr_omega) le_rfl)
  have hloc_le_T : rmFullLocalLinConst f C_gf T_eb T_tc tLb (a, d) * (G.size + 1) ≤ T_full (a, d) G.size := by
    have h2_le : 2 ≤ rmFullHMax f a d := by unfold rmFullHMax; wr_omega
    have hst := rmFullRecBudget_step_ge (f := f) (C_gf := C_gf) (T_eb := T_eb) (T_tc := T_tc)
      (tLb := tLb) (N := G.size) (h := 2) (J_sz := 0) hroc_al ha1 h2_le (Nat.zero_le _) []
      (by simp) (by simp)
    dsimp only [T_full] at hst ⊢; wr_omega
  have hloc0_le : rmFullLocalLinConst f C_gf (fun _ => 0) (fun _ => 0) (fun _ => 0) (a, d) ≤
      rmFullLocalLinConst f C_gf T_eb T_tc tLb (a, d) := by
    dsimp only [rmFullLocalLinConst]; generalize (2 ^ ((a + d) * (a + d))) = _p; wr_omega
  have hloc0_W : rmFullLocalLinConst f C_gf (fun _ => 0) (fun _ => 0) (fun _ => 0) (a, d) * (G.size + 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hloc0_le) (by wr_omega)
  have hloc := rmFull_locW_facts hloc0_W
  obtain ⟨h2mW, hGnW, ha2W, hw22, heB2W, _hhMax2W, h2adW, htcW, _hallW⟩ := hloc
  have hT_ge_pre : 2 + rmFullEvalBoundsSpace T_eb T_tc a d + tLb a * (G.size + 1) +
      rmFullPrepSpaceMax eB0 G.n G.m a tblCap0 ≤ T_full (a, d) G.size := by
    have hprepSp := rmFullPrepSpaceMax_le_lin eB0 G.n G.m a tblCap0
    have hsz : G.n + G.m = G.size := rfl
    rw [hsz] at hprepSp
    have hc : T_eb (Nat.pair a d) + T_tc (Nat.pair a d) + tLb a +
        (6 * (eB0 * eB0) + eB0 + a + tc0 + 55) + 10 ≤
        rmFullLocalLinConst f C_gf T_eb T_tc tLb (a, d) := by
      dsimp only [rmFullLocalLinConst, eB0, tc0]; generalize (2 ^ ((a + d) * (a + d))) = _p; wr_omega
    have hmul := Nat.mul_le_mul_right (G.size + 1) hc
    have hS : 1 ≤ G.size + 1 := Nat.succ_pos _
    have h1 : T_eb (Nat.pair a d) ≤ T_eb (Nat.pair a d) * (G.size + 1) := Nat.le_mul_of_pos_right _ hS
    have h2 : T_tc (Nat.pair a d) ≤ T_tc (Nat.pair a d) * (G.size + 1) := Nat.le_mul_of_pos_right _ hS
    have h3 : 10 ≤ 10 * (G.size + 1) := Nat.le_mul_of_pos_right _ hS
    have hd : (T_eb (Nat.pair a d) + T_tc (Nat.pair a d) + tLb a +
        (6 * (eB0 * eB0) + eB0 + a + tc0 + 55) + 10) * (G.size + 1) =
        T_eb (Nat.pair a d) * (G.size + 1) + T_tc (Nat.pair a d) * (G.size + 1) + tLb a * (G.size + 1) +
        (6 * (eB0 * eB0) + eB0 + a + 55) * (G.size + 1) + tc0 * (G.size + 1) + 10 * (G.size + 1) := by ring
    unfold rmFullEvalBoundsSpace
    have htc_eq : tblCap0 = tc0 * (G.size + 1) := rfl
    wr_linarith only [hprepSp, hmul, h1, h2, h3, hd, hloc_le_T, htc_eq]
  have hmaxW : (max a d + 1) * (max a d + 1) + 4 < 2 ^ w := by
    have : max a d + 1 ≤ a + d + 1 := by wr_omega
    have hsq := Nat.mul_le_mul this this
    have : (a + d + 1) * (a + d + 1) = (a + d) * (a + d) + 2 * (a + d) + 1 := by ring
    wr_omega
  have heB_lt : eB0 < 2 ^ w := by
    have : eB0 ≤ eB0 * eB0 := Nat.le_mul_self eB0
    dsimp only [eB0] at this ⊢; wr_omega
  have htc_lt : tc0 < 2 ^ w := by
    have : tc0 ≤ tc0 * (G.size + 1) := Nat.le_mul_of_pos_right tc0 (Nat.succ_pos G.size)
    dsimp only [tc0] at this ⊢; wr_omega
  wr_set remAfterEb := T_full (a, d) G.size - (2 + rmFullEvalBoundsSpace T_eb T_tc a d)
  have hsp0 : T_full (a, d) G.size + r = 2 + (rmFullEvalBoundsSpace T_eb T_tc a d + (remAfterEb + r)) := by
    dsimp only [remAfterEb]; wr_omega
  -- Explicit word bounds before `sep_step` so `trySide` hits `assumption` immediately
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hw3 : 3 < 2 ^ w := by wr_omega
  have hw15 : 15 < 2 ^ w := by wr_omega
  have hw16 : 16 < 2 ^ w := by wr_omega
  have haW : a < 2 ^ w := by wr_omega
  have hdW : d < 2 ^ w := by wr_omega
  have hhp0_w : hp < 2 ^ w := by wr_omega
  have hhp1_w : hp + 1 < 2 ^ w := by wr_omega
  have hhp2_w : hp + 2 < 2 ^ w := by wr_omega
  have hhp3_w : hp + 3 < 2 ^ w := by
    have : 2 ≤ rmFullEvalBoundsSpace T_eb T_tc a d := by unfold rmFullEvalBoundsSpace; wr_omega
    wr_omega
  have hhp2_ebW : hp + 2 + rmFullEvalBoundsSpace T_eb T_tc a d + (remAfterEb + r) < 2 ^ w := by wr_omega
  have hsz1W : G.n + G.m + 1 < 2 ^ w := by
    have : G.n + G.m + 1 ≤ tc0 * (G.size + 1) + 2 := by
      have h1 : 1 ≤ tc0 := by
        unfold tc0 rmModTblCapConst
        exact Nat.mul_pos (by wr_omega) (by unfold folioTableEncConst; wr_omega)
      have h2 := Nat.mul_le_mul_right (G.size + 1) h1
      have : G.size = G.n + G.m := rfl
      wr_omega
    dsimp only [tc0] at this; wr_omega
  have hgnmW : G.n + G.m < 2 ^ w := by wr_omega
  have htbl0W : tblCap0 < 2 ^ w := by dsimp only [tblCap0, tc0]; wr_omega
  clear hloc_le_T hloc0_le h2adW _hhMax2W _hallW
  sep_apply (congrArg (Assn.free hp) hsp0)
  sep_apply free_split_fa hp 2 _
  sep_apply free_two_fa hp
  sep_step from (a, d, remAfterEb + r) with hhLb_lo hhLb_hi -- hLb := evalBdsP(a, d, hp + 2)
  sep_step -- eB := mem[hp + 2]
  sep_step -- tc := mem[hp + 3]
  have hblk_eb : (hp + 2 ↦ eB0) * (hp + 2 + 1 ↦ tc0) * Assn.block (hp + 2 + 2) (hLb - (hp + 2 + 2)) ≤
      Assn.block (hp + 2) (hLb - (hp + 2)) := by
    calc _ ≤ Assn.block (hp + 2) 1 * Assn.block (hp + 2 + 1) 1 *
              Assn.block (hp + 2 + 2) (hLb - (hp + 2 + 2)) := by
            gcongr
            · exact pt_le_block_fa _ _
            · exact pt_le_block_fa _ _
      _ = Assn.block (hp + 2) (hLb - (hp + 2)) := by
            rw [block_merge_fa (by wr_omega), block_merge_fa (by wr_omega)]; congr 1; wr_omega
  sep_apply hblk_eb
  have hg2W : g + 2 < 2 ^ w := by have := graph_encode_length G; wr_omega
  have hg0W : g < 2 ^ w := by wr_omega
  have hg1W : g + 1 < 2 ^ w := by wr_omega
  sep_apply Wram.list_encode_eq g G
  sep_step -- gN := mem[g]
  sep_step -- gM := mem[g + 1]
  sep_apply (Wram.list_encode_eq g G).symm
  have htblCap_w : rmModTblCapConst a d * (G.n + G.m + 1) < 2 ^ w := htbl0W
  sep_step -- tblCap := tc * (gN + gM + 1)
  have htblCap_eq : tblCap = tblCap0 := htblCap
  subst htblCap_eq
  wr_set remAfterLb := remAfterEb - tLb a * (G.size + 1)
  have hremLb_eq : remAfterEb + r = tLb a * (G.size + 1) + (remAfterLb + r) := by
    dsimp only [remAfterLb, remAfterEb]; wr_omega
  have hhLb_fit : hLb + tLb a * (G.size + 1) + (remAfterLb + r) < 2 ^ w := by wr_omega
  have hhLbW : hLb < 2 ^ w := by wr_omega
  sep_apply (congrArg (Assn.free hLb) hremLb_eq)
  sep_step from (a, G, X, remAfterLb + r)
    with hmPtr_lo hmPtr_hi hh1_le hM1_len hM1_set hR_lb -- h1 := lbP(...)
  sep_step -- mPtr := mem[hLb]
  wr_set remAfterPrep := remAfterLb - rmFullPrepSpaceMax eB0 G.n G.m a tblCap0
  have hremPrep_eq : remAfterLb + r = rmFullPrepSpaceMax eB0 G.n G.m a tblCap0 + (remAfterPrep + r) := by
    dsimp only [remAfterPrep, remAfterLb, remAfterEb]; wr_omega
  have hh1_fit : h1 + rmFullPrepSpaceMax eB0 G.n G.m a tblCap0 + (remAfterPrep + r) < 2 ^ w := by wr_omega
  have hh1W : h1 < 2 ^ w := by wr_omega
  have hmPtrW : mPtr + G.n < 2 ^ w := by wr_omega
  have heB0_sqW : eB0 * eB0 < 2 ^ w := by dsimp only [eB0]; wr_omega
  sep_apply (congrArg (Assn.free h1) hremPrep_eq)
  sep_step from (G, X, M, h1, eB0, tblCap0, remAfterPrep + r)
    with hComp hstart horigV_le hsp_le_max hhp0_eq -- hp0 := prepP(...)
  have hCompR : Wram.IsCompOff G (R : Set ℕ) numC L N := by rwa [← hM1_set]
  have hNlt_a : ∀ c < numC, (N c).length < a := compOff_N_len_lt_fa hR_lb hCompR
  wr_set V := adjOf (vertPairs L G.n numC)
  wr_set portsCap := start N numC
  wr_set origVCap := start (fun k => N k ++ V k) numC
  wr_set A := mkRmFullArrs g h1 G.n G.m a eB0 numC portsCap origVCap
  wr_set sp := rmFullPrepSpace eB0 G.n G.m a numC portsCap origVCap tblCap0
  have hAlen : A.toList.length = 22 := A.toList_length
  have hh1_22W : h1 + 22 < 2 ^ w := by
    have : h1 + 22 ≤ h1 + rmFullPrepSpaceMax eB0 G.n G.m a tblCap0 := by
      dsimp only [rmFullPrepSpaceMax, rmFullPrepSpace]; wr_omega
    wr_omega
  have hh1_15W : h1 + 15 < 2 ^ w := by wr_omega
  have hh1_16W : h1 + 16 < 2 ^ w := by wr_omega
  have h15_lt : 15 < A.toList.length := by rw [hAlen]; wr_omega
  have h16_lt : 16 < A.toList.length := by rw [hAlen]; wr_omega
  sep_step -- rN := mem[h1 + 15]
  sep_step -- rPO := mem[h1 + 16]
  have hrN_eq : rN = A.repN := by rw [hrN]; simp [RmModArrs.toList]
  have hrPO_eq : rPO = A.repPrivOff := by rw [hrPO]; simp [RmModArrs.toList]
  subst hrN_eq hrPO_eq
  sep_step -- numC := rPO - rN
  have hnumC_eq : numC_1 = numC := by
    rw [hnumC_1]; dsimp only [A, mkRmFullArrs]; wr_omega
  have hnumC_diff : A.repPrivOff - A.repN = numC := by
    dsimp only [A, mkRmFullArrs]; wr_omega
  subst numC_1
  wr_set remTailSp := (rmFullPrepSpaceMax eB0 G.n G.m a tblCap0 - sp) + remAfterPrep
  wr_set remTailCt := T_full (a, d) G.size - 20 -
    (rmFullEvalBoundsCost T_eb T_tc a d + tLb a * (G.size + 1) + rmFullPrepCost G.n G.m a + 100)
  have ⟨htailPre, hct_eq⟩ := rmFullStep_tailPre_and_ct hroc_al rfl ha1 hG hX_nd hX_lt hM1_len hM1_set
    hR_lb hCompR hstart horigV_le hgW hhpW hloc0_W hhLb_hi hh1_le hT_ge_pre hsp_le_max
  have htail_inst := htail a ih_X
  have hfree_tail : rmFullPrepSpaceMax eB0 G.n G.m a tblCap0 - sp + (remAfterPrep + r) = remTailSp + r := by
    dsimp only [remTailSp]; wr_omega
  sep_apply (congrArg (Assn.free hp0) hfree_tail)
  sep_apply (congrArg (fun p => Assn.free p (remTailSp + r)) hhp0_eq)
  sep_apply (congrArg (fun p => rmFullPrep2InitState A (Wram.inducedGraph G M) (Wram.inducedOrigE G M)
      numC (G.n + G.n * eB0) (G.m + G.n * (eB0 * eB0)) portsCap origVCap tblCap0 p) hhp0_eq)
  have hA_lid_a : h1 + 22 + phase1Space G.n G.m + bucketSpace G.n G.m numC = A.lid - a := by
    dsimp only [A, mkRmFullArrs]; wr_omega
  sep_apply (congrArg (fun p => Assn.list p (X.map fun v => (embRListStep (Wram.inducedOrigV G M) G.n (Wram.inducedGraph G M).n).getD v 0)) hA_lid_a)
  sep_apply (show
      Assn.list (h1 + 22 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n))
        (embRListStep (Wram.inducedOrigV G M) G.n (Wram.inducedGraph G M).n) *
      Assn.adj (h1 + 22 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n + G.n)
        (h1 + 22 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n + G.n + G.n + 1) numC N *
      Assn.adj (h1 + 22 + phase1Space G.n G.m + (G.n + G.n))
        (h1 + 22 + phase1Space G.n G.m + (G.n + G.n) + numC + 2) (numC + 1) V *
      Assn.adj (h1 + 22 + phase1Space G.n G.m + (G.n + G.n) + (numC + 1 + 1 + G.n) + (G.m + G.m))
        (h1 + 22 + phase1Space G.n G.m + (G.n + G.n) + (numC + 1 + 1 + G.n) + (G.m + G.m) + numC + 2)
        (numC + 1) (adjOf (edgePairs G L numC)) =
      Assn.list A.embR (embRListStep (Wram.inducedOrigV G M) G.n (Wram.inducedGraph G M).n) *
      Assn.adj A.noff A.nlist numC N *
      Assn.adj A.voff A.vlist (numC + 1) V *
      Assn.adj A.eoff A.elist (numC + 1) (adjOf (edgePairs G L numC)) from rfl)
  clear hfree_tail hsp0 hremLb_eq hremPrep_eq hblk_eb hA_lid_a
  sep_step from (⟨G, X, d, M, R, numC, L, N, g, h1, h1 + 22 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)),
      hp, eB0, tblCap0, G.n + G.n * eB0, G.m + G.n * (eB0 * eB0), portsCap, origVCap, h1 + sp, A,
      remTailSp, remTailCt, r⟩ : RmFullStepTailArgs)
    with _ hout_lo hout_hi hv_le hftG -- v := stepTailP(...)
  have hh1_le_out : h1 ≤ outPtr := le_trans (Nat.le_add_right h1 sp) hout_lo
  sep_apply (rmFullStep_merge_blocks hM1_len hhLb_lo hmPtr_lo hmPtr_hi hh1_le_out)
  have hv_le_T : v ≤ hp + T_full (a, d) G.size := by
    have hsub := Nat.add_sub_of_le hsp_le_max
    have hrem : 2 + rmFullEvalBoundsSpace T_eb T_tc a d + tLb a * (G.size + 1) +
        rmFullPrepSpaceMax eB0 G.n G.m a tblCap0 + remAfterPrep = T_full (a, d) G.size := by
      dsimp only [remAfterPrep, remAfterLb, remAfterEb]; wr_omega
    have hrt : remTailSp = (rmFullPrepSpaceMax eB0 G.n G.m a tblCap0 - sp) + remAfterPrep := rfl
    wr_linarith only [hv_le, hsub, hrem, hhLb_hi, hh1_le, hrt]
  clear htailPre htail_inst
  sep_step -- return v
  · push_cast at hct_eq ⊢; wr_linarith only [hct_eq]

/-! ## Section 4: Top-level model-mode recursion (`rmRecFull_meets`) -/

theorem rmRecFull_meets {w : ℕ} {f C_gf : ℕ × ℕ → ℕ} {T_eb T_tc tLb : ℕ → ℕ}
    {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hroc_al : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    {prog : Program} {fRec fBase fStep evalBdsP lbP prepP stepTail1P stepTailP loopP solveJP liftWrapP : ℕ}
    (hprocRec : prog.procs[fRec]? = some (rmRecFullProg fBase fStep))
    (hprocStep : prog.procs[fStep]? = some (rmFullStepProg evalBdsP lbP prepP stepTailP))
    (hprocTail1 : prog.procs[stepTail1P]? = some (rmFullStepTail1Prog loopP solveJP))
    (hprocTail : prog.procs[stepTailP]? = some (rmFullStepTailProg stepTail1P liftWrapP))
    (hbase : Meets w prog fBase (rmFullBaseSpec w f C_gf T_eb T_tc tLb C_roc))
    (hevalBds : Meets w prog evalBdsP (rmFullEvalBoundsSpec w f T_eb T_tc))
    (hlb : Meets w prog lbP (linkedBagSpec w tLb))
    (hprep : Meets w prog prepP (rmFullPrepSpec w))
    (hloop : ∀ a,
      Meets w prog fRec ((rootedFolioSpec w (rmFullRecBudget f C_gf T_eb T_tc tLb C_roc)).below
        (fun x _ => x.2.2.1.length) a) →
      Meets w prog loopP (rmModLoopSpec w a f (rmFullRecBudget f C_gf T_eb T_tc tLb C_roc)))
    (hsolveJ : Meets w prog solveJP (rmFullSolveJSpec w T_roc C_gf))
    (hlift : Meets w prog liftWrapP (rmFullLiftWrapSpec w)) :
    Meets w prog fRec (rootedFolioSpec w (rmFullRecBudget f C_gf T_eb T_tc tLb C_roc)) := by
  let T_full := rmFullRecBudget f C_gf T_eb T_tc tLb C_roc
  refine WordRAM.meets_of_below (fun x _ => x.2.2.1.length) hprocRec ?_
  intro aLim ih
  have htail : ∀ a',
      Meets w prog fRec ((rootedFolioSpec w T_full).below (fun x _ => x.2.2.1.length) a') →
      Meets w prog stepTailP (rmFullStepTailSpec w a' f C_gf T_full T_roc) :=
    fun a' ih' => rmFullStepTail_meets hprocTail (rmFullStepTail1_meets hprocTail1 (hloop a' ih') hsolveJ) hlift
  have hstep_at := rmFullStep_meets hroc_al hprocRec hprocStep hevalBds hlb hprep htail ih
  sep_enter ⟨d, G, X, r⟩ with hXa hG hX_nd hX_lt hgW hxW hhpW
  by_cases ha0 : X.length = 0
  · have hX_nil : X = [] := List.eq_nil_of_length_eq_zero ha0
    subst hX_nil
    simp only [List.length_nil] at *
    have hT20 : 20 ≤ T_full (0, d) G.size := by
      have hb := rmFullRecBudget_base_ge (f := f) (C_gf := C_gf) (T_eb := T_eb) (T_tc := T_tc)
        (tLb := tLb) hroc_al d G.size
      have h50k : 50000 ≤ rmFullLocalLinConst f C_gf T_eb T_tc tLb (0, d) := by
        dsimp only [rmFullLocalLinConst]; generalize (2 ^ ((0 + d) * (0 + d))) = _p; wr_omega
      have hmul := Nat.le_mul_of_pos_right (rmFullLocalLinConst f C_gf T_eb T_tc tLb (0, d)) (show 0 < G.size + 1 by wr_omega)
      dsimp only [T_full] at hb ⊢; wr_omega
    dsimp only [T_full] at hT20
    have hw1 : 1 < 2 ^ w := by wr_omega
    sep_step -- if a == 0 (then)
    sep_step from (d, G, r) -- v := baseP(d, g, xPtr, hp)
    sep_step -- return v
  · have ha1 : 1 ≤ X.length := by wr_omega
    have hT20 : 20 ≤ T_full (X.length, d) G.size := by
      have h2_le : 2 ≤ rmFullHMax f X.length d := by unfold rmFullHMax; wr_omega
      have hst := rmFullRecBudget_step_ge (f := f) (C_gf := C_gf) (T_eb := T_eb) (T_tc := T_tc)
        (tLb := tLb) (N := G.size) (h := 2) (J_sz := 0) hroc_al ha1 h2_le (Nat.zero_le _) []
        (by simp) (by simp)
      have h50k : 50000 ≤ rmFullLocalLinConst f C_gf T_eb T_tc tLb (X.length, d) := by
        dsimp only [rmFullLocalLinConst]; generalize (2 ^ ((X.length + d) * (X.length + d))) = _p; wr_omega
      have hmul := Nat.le_mul_of_pos_right (rmFullLocalLinConst f C_gf T_eb T_tc tLb (X.length, d)) (show 0 < G.size + 1 by wr_omega)
      dsimp only [T_full] at hst ⊢; wr_omega
    dsimp only [T_full] at hT20
    sep_step -- if a == 0 (else)
    sep_step from (d, G, X, r) -- v := stepP(d, g, xPtr, a, hp)
    sep_step -- return v

/-! ## Section 5: Deterministic linkable module `rmRecFullMod` -/

/-- Deterministic linkable module for the full model-mode recursion of Lemma 14.1 (`RootedMinor`,
request (i)), parameterized by the runtime evaluator names `evalEbName`, `evalTcName`, and the
linked-bag entry name `lbName`. Expects `compactPhase1`, `compactBucket`, `buildNamedX`, `copy`,
`rm_max2`, `rm_solveRowsOrClique`, `rm_modLoop`, `rm_liftFolioTable`, and `rm_pairNum` in scope. -/
def rmRecFullMod (evalEbName evalTcName lbName : String) : Module String := ⟨[
  ("rm_fullPairNum", fun _ => cePairNumProg),
  ("rm_fullEvalBounds", fun idx => rmFullEvalBoundsProg
    (idx "rm_fullPairNum") (idx evalEbName) (idx evalTcName)),
  ("rm_fullBase", fun idx => rmFullBaseProg (idx "rm_max2") (idx "rm_solveRowsOrClique")),
  ("rm_fullWriteArrs1", fun _ => rmFullWriteArrs1Prog),
  ("rm_fullWriteArrs2", fun _ => rmFullWriteArrs2Prog),
  ("rm_fullPrep1", fun idx => rmFullPrep1Prog (idx "compactPhase1") (idx "compactBucket")),
  ("rm_fullPrep2DoCopies", fun idx => rmFullPrep2DoCopiesProg (idx "copy")),
  ("rm_fullPrep2A", fun idx => rmFullPrep2AProg (idx "rm_fullWriteArrs1") (idx "rm_fullWriteArrs2")),
  ("rm_fullPrep2", fun idx => rmFullPrep2Prog (idx "rm_fullPrep2A") (idx "rm_fullPrep2DoCopies")),
  ("rm_fullPrep", fun idx => rmFullPrepProg (idx "rm_fullPrep1") (idx "rm_buildNamedX") (idx "rm_fullPrep2")),
  ("rm_fullSolveJ", fun idx => rmFullSolveJProg (idx "rm_max2") (idx "rm_solveRowsOrClique")),
  ("rm_fullLiftSizes1", fun idx => rmFullLiftSizes1Prog (idx "rm_max2")),
  ("rm_fullLiftSizes", fun idx => rmFullLiftSizesProg (idx "rm_fullLiftSizes1")),
  ("rm_fullLiftRun", fun idx => rmFullLiftRunProg (idx "rm_liftFolioTable")),
  ("rm_fullLiftWrap", fun idx => rmFullLiftWrapProg (idx "rm_fullLiftSizes") (idx "rm_fullLiftRun")),
  ("rm_fullStepTail1", fun idx => rmFullStepTail1Prog (idx "rm_modLoop") (idx "rm_fullSolveJ")),
  ("rm_fullStepTail", fun idx => rmFullStepTailProg
    (idx "rm_fullStepTail1") (idx "rm_fullLiftWrap")),
  ("rm_fullStep", fun idx => rmFullStepProg
    (idx "rm_fullEvalBounds") (idx lbName) (idx "rm_fullPrep") (idx "rm_fullStepTail")),
  ("rm_recFull", fun idx => rmRecFullProg (idx "rm_fullBase") (idx "rm_fullStep"))
]⟩

theorem rmRecFullMod_noRand (evalEbName evalTcName lbName : String) :
    (rmRecFullMod evalEbName evalTcName lbName).NoRand := by
  unfold rmRecFullMod; wram_no_rand

end MinorDecomp
