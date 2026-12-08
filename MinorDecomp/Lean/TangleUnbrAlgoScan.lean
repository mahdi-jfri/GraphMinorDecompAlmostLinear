module

public import MinorDecomp.Lean.TangleUnbrAlgoScanDefs
import MinorDecomp.Wram.FastArithHook

/-!
# Correctness of the candidate scan in Lemma 11.4

The scan tests the first encoded candidate, returns a chipping set on success,
and otherwise calls itself on the unchanged remaining records. The recursive
measure is the number of remaining records. The encoding length pays for all
candidate copies and tests, and one record's spare credits pay for the control
statements and for extracting a pair from a multiplicity violator.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

set_option maxHeartbeats 4000000 in
/-- Claim 2 of **Korhonen, Lemma 11.4**, the scan of the candidates returned by
Lemma 7.3, with the cost of their calls of Lemma 11.2. -/
theorem connChipScan_meets {w : ℕ} {prog : Program} {f candidateP pairP : ℕ}
    (hp : prog.procs[f]? = some (connChipScan f candidateP pairP))
    (hcandidate : Meets w prog candidateP ((connChipRunCandidateSpec w).withCost fun x _ =>
      connChipRunCandidateCost x))
    (hpair : Meets w prog pairP ((connChipViolatorPairSpec w).withCost fun _ _ => 80)) :
    Meets w prog f ((connChipScanSpec w).withCost fun x _ => connChipScanCost x) := by
  refine meets_of_below connChipScanMeasure hp fun N hRec => ?_
  sep_enter ⟨L, S, As, s, k, r, T, B, W, D⟩ with hm hV hall hrk hk hks hun hT hB hW hfit
    haddrs hsrc hcnt hD
  unfold connChipScanMeasure at hm
  have hs : 1 ≤ s := hk.trans hks
  have hwidth := hW
  unfold connChipWorkWidth at hwidth
  have hmin : 10 ≤ W := by wr_omega
  have hpow : 1 ≤ s ^ (14 * (k + r)) := Nat.one_le_pow _ _ hs
  cases As with
  | nil =>
    simp only [lcEnc, List.flatMap_nil, List.length_nil, Nat.mul_zero] at *
    unfold connChipScanCost
    sep_run
    sep_exists a, work, emAP, emP, cntP, out, pairOut, 0, ([] : List ℕ)
    all_goals simp [lcEnc]
    apply Assn.NoDebt.mul
    · apply Assn.noDebt_credits
      have hz : (1 : ℤ) ≤ (s : ℤ) ^ (14 * (k + r)) := by exact_mod_cast hpow
      wr_omega
    · exact (Assn.noDebt_tank work 0).mul (Assn.noDebt_list pairOut D)
  | cons A As =>
    simp only [List.length_cons] at hm
    obtain ⟨hnd, ha, hAE⟩ := hall A (List.mem_cons_self ..)
    have htail : ∀ C ∈ As, C.Nodup ∧ C.length ≤ T ∧ ∀ e ∈ C, e ∈ S.toHGraph.edges :=
      fun C hC => hall C (List.mem_cons_of_mem A hC)
    have hlen : (lcEnc (A :: As)).length = A.length + 1 + (lcEnc As).length := by
      change (A.length :: (A ++ lcEnc As)).length = _
      simp only [List.length_cons, List.length_append]
      wr_omega
    have hfirstFit : work + 24 * W + 2 < 2 ^ w := by
      rw [List.length_cons, Nat.mul_add, Nat.mul_one] at hfit
      wr_omega
    have hmem : Assn.list a (lcEnc (A :: As)) =
        (a ↦ A.length) * Assn.list (a + 1) A * Assn.list (a + 1 + A.length) (lcEnc As) := by
      change Assn.list a (A.length :: (A ++ lcEnc As)) = _
      rw [Assn.list_cons, Assn.list_append]
      simp only [mul_assoc, Nat.add_assoc]
    have hbudget : Assn.tank work (24 * W * (A :: As).length) =
        Assn.tank work (24 * W) * Assn.tank (work + 24 * W) (24 * W * As.length) := by
      rw [ls_tank_merge, List.length_cons, Nat.mul_add, Nat.mul_one]
      congr 1
      wr_omega
    have hcost := connChipRunCandidateCost_le
      (x := ConnChipCandidateIn.mk L S A s k r T B W) hAE hrk hs hk
    change connChipRunCandidateCost (ConnChipCandidateIn.mk L S A s k r T B W) ≤
      2002000 * (A.length + 1) * s ^ (14 * (k + r)) at hcost
    unfold connChipScanCost
    sep_apply hmem
    sep_apply hbudget
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step from (ConnChipCandidateIn.mk L S A s k r T B W) with hmb hdecision
    have hpay : connChipRunCandidateCost (ConnChipCandidateIn.mk L S A s k r T B W) +
        2003000 * s ^ (14 * (k + r)) * ((lcEnc As).length + 1) + 500 ≤
        2003000 * s ^ (14 * (k + r)) * ((lcEnc (A :: As)).length + 1) := by
      rw [hlen]
      wr_nlinarith only [hcost, hpow]
    sep_step
    · have hnot : ¬ S.toHGraph.IsConnChip s k A.toFinset := by
        rcases hdecision with hzero | hone | hviol
        · exact hzero.2
        · wr_omega
        · wr_omega
      have hmeasTail : As.length < N := by wr_omega
      have hfitTail : work + 24 * W + 24 * W * As.length + 2 < 2 ^ w := by
        rw [List.length_cons, Nat.mul_add, Nat.mul_one] at hfit
        wr_omega
      have hsrcTail : a + 1 + A.length + (lcEnc As).length < 2 ^ w := by
        rw [hlen] at hsrc
        wr_omega
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step from (ConnChipScanIn.mk L S As s k r T B W D) with hargs hbits hnoTail hyesTail
      have hnoAll : answer = 0 → ∀ C ∈ A :: As, ¬ S.toHGraph.IsConnChip s k C.toFinset := by
        intro hz C hC
        rcases List.mem_cons.mp hC with hCA | hC
        · subst C
          exact hnot
        · exact hnoTail hz C hC
      sep_apply hmem.symm
      sep_run
      simp only [connChipScanCost]
      wr_omega
    · sep_step
      sep_step
      · have hchip : S.toHGraph.IsConnChip s k A.toFinset := by
          rcases hdecision with hzero | hone | hviol
          · wr_omega
          · exact hone.2
          · wr_omega
        have hcard : A.toFinset.card = A.length := List.toFinset_card_of_nodup hnd
        have hfound : A.Nodup ∧ A.length ≤ T ∧ A.toFinset ⊆ S.toHGraph.edges ∧
            2 ≤ A.length ∧ 2 ≤ (S.toHGraph.compl A.toFinset).card ∧
            S.toHGraph.IsDoublyWellLinked A.toFinset ∧ S.toHGraph.lam A.toFinset ≤ max (k - 1) r := by
          refine ⟨hnd, ha, hchip.1, hcard ▸ hchip.2.2.1, hchip.2.2.2.1, hchip.2.2.2.2.2.2, ?_⟩
          have hb : S.toHGraph.lam A.toFinset ≤ k - 1 := by have := hchip.2.1; wr_omega
          exact hb.trans (le_max_left _ _)
        sep_apply hmem.symm
        sep_apply (Assn.noDebt_tank (work + 24 * W) (24 * W * As.length)).le_gc
        sep_run
        exact fun _ => hfound
      · have hviol : mb.Nodup ∧ S.toHGraph.IsMultViolator 3 mb.toFinset := by
          rcases hdecision with hzero | hone | hviol
          · wr_omega
          · wr_omega
          · exact hviol.2
        obtain ⟨hmbnd, hmbviol⟩ := hviol
        have hw : 2 < 2 ^ w := by wr_omega
        have hT2 : 2 ≤ T := by have hsp : 1 ≤ s ^ r := Nat.one_le_pow _ _ hs; wr_omega
        sep_step
        sep_step
        sep_step from (S.toHGraph, mb, D) with hpairnd hpaircard hpairsub hpairco hpairdwl hpairlam
        have hpairlen : (mb.take 2).length = 2 := by
          rw [← List.toFinset_card_of_nodup hpairnd]
          exact hpaircard
        have hfound : (mb.take 2).Nodup ∧ (mb.take 2).length ≤ T ∧
            (mb.take 2).toFinset ⊆ S.toHGraph.edges ∧ 2 ≤ (mb.take 2).length ∧
            2 ≤ (S.toHGraph.compl (mb.take 2).toFinset).card ∧
            S.toHGraph.IsDoublyWellLinked (mb.take 2).toFinset ∧
            S.toHGraph.lam (mb.take 2).toFinset ≤ max (k - 1) r :=
          ⟨hpairnd, by wr_omega, hpairsub, by wr_omega, hpairco, hpairdwl,
            hpairlam.trans (hrk.trans (le_max_right _ _))⟩
        sep_apply hmem.symm
        sep_apply (Assn.noDebt_tank (work + 24 * W) (24 * W * As.length)).le_gc
        sep_run
        exact fun _ => hfound

end MinorDecomp
