module

public import MinorDecomp.Lean.TangleUnbrAlgoSeedDefs
import MinorDecomp.Wram.FastArithHook

/-!
# Correctness of the seed-edge search in Lemma 11.4

The enumeration branch passes its encoded prefix to the verified scan. The
multiplicity-violator branch copies two edges and applies the pair lemma.
The enumeration output count pays for all candidate tests.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

set_option maxHeartbeats 3000000 in
/-- Claim 2 of **Korhonen, Lemma 11.4**, for a current edge of a current torso:
run Lemma 7.3, then Lemma 11.2 on its candidates, or select a pair from a
multiplicity-three violator. -/
theorem connChipSeed_meets {w : ℕ} {prog : Program} {f enumP scanP pairP : ℕ}
    (hp : prog.procs[f]? = some (connChipSeed enumP scanP pairP))
    (henum : Meets w prog enumP ((lcChipSpec w).withCost fun x _ =>
      30000 * lcChipBound x.I.length x.X.length x.s x.kB x.r x.p))
    (hscan : Meets w prog scanP ((connChipSeedScanSpec w).withCost fun x _ =>
      connChipScanCost x.scan + 100))
    (hpair : Meets w prog pairP ((connChipViolatorPairSpec w).withCost fun _ _ => 80)) :
    Meets w prog f ((connChipSeedSpec w).withCost fun x _ => connChipSeedCost x) := by
  sep_enter x with hOk hI hX hp3 hks hun hB hW hfit hD houtP hiP hxP hvP hbP hhP hcntP hqP
  have hV : x.enum.S.Valid := hOk.hV
  have hrk : x.enum.S.toHGraph.rank ≤ x.enum.r := hOk.hrk
  have haddrs : LcAddrs w x.enum.L x.enum.S := hOk.hA
  have hwk : x.enum.kB + 2 < 2 ^ w := hOk.hwk
  have hs : 1 ≤ x.enum.s := by wr_omega
  have hT : 3 * x.enum.s ^ x.enum.r ≤ 3 * (x.enum.s + 1) ^ x.enum.r :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by wr_omega) _)
  have hT2 : 2 ≤ 3 * (x.enum.s + 1) ^ x.enum.r := by
    have := one_le_pow₀ (n := x.enum.r) (show 1 ≤ x.enum.s + 1 by wr_omega)
    wr_omega
  unfold connChipSeedCost
  sep_step
  sep_step from x.enum with hi hx hv hb hc hm hq ho hresult
  rw [hp3, hI, hX] at hresult
  sep_step
  · rcases hresult with ⟨htag, As, hAs, houtEq, hposEq⟩ | ⟨htag, _⟩
    · simp only [List.nil_append, List.length_nil, Nat.zero_add] at houtEq hposEq
      subst out'
      subst pos'
      have hAs' : LcOutOk x.enum.S.toHGraph x.enum.s (x.enum.kB + 1 - 1)
          (3 * (x.enum.s + 1) ^ x.enum.r) [x.seed] [] As := by
        simpa only [Nat.add_sub_cancel] using hAs
      have hlength : (lcEnc As ++ x.enum.orest.drop (lcEnc As).length).length =
          x.enum.orest.length := ho
      have hsrc : outP + ((lcEnc As).length +
          (x.enum.orest.drop (lcEnc As).length).length) < 2 ^ w := by
        rw [← List.length_append, hlength]
        exact houtP
      have hpay := connChipScanCost_le_enumeration
        (x := ConnChipScanIn.mk x.enum.L x.enum.S As x.enum.s (x.enum.kB + 1) x.enum.r
          (3 * (x.enum.s + 1) ^ x.enum.r) x.B x.W x.pairDst) hAs' (by simp)
      change connChipScanCost
        (ConnChipScanIn.mk x.enum.L x.enum.S As x.enum.s (x.enum.kB + 1) x.enum.r
          (3 * (x.enum.s + 1) ^ x.enum.r) x.B x.W x.pairDst) ≤
          2003000 * x.enum.s ^ (14 * (x.enum.kB + 1 + x.enum.r)) *
            (chipTreeMaxNodes (x.enum.s + 1) (x.enum.kB + 1) *
              (3 * (x.enum.s + 1) ^ x.enum.r + 1) + 1) at hpay
      sep_step
      sep_step from (ConnChipSeedScanIn.mk
        (ConnChipScanIn.mk x.enum.L x.enum.S As x.enum.s (x.enum.kB + 1) x.enum.r
          (3 * (x.enum.s + 1) ^ x.enum.r) x.B x.W x.pairDst)
        x.seed (x.enum.orest.drop (lcEnc As).length)) with hsargs hbit hno hyes
      sep_run
      sep_exists emAP, emP, cntP, out, ptr, C
    · wr_omega
  · rcases hresult with ⟨htag, _⟩ | ⟨htag, hnd, hviol⟩
    · wr_omega
    · have hw2 : 2 < 2 ^ w := by wr_omega
      sep_step
      sep_step from (x.enum.S.toHGraph, mb', x.pairDst)
        with hpairnd hpaircard hpairsub hpairco hpairdwl hpairlam
      have hpairlen : (mb'.take 2).length = 2 := by
        rw [← List.toFinset_card_of_nodup hpairnd]
        exact hpaircard
      have hfound : (mb'.take 2).Nodup ∧ (mb'.take 2).length ≤
          3 * (x.enum.s + 1) ^ x.enum.r ∧
          (mb'.take 2).toFinset ⊆ x.enum.S.toHGraph.edges ∧ 2 ≤ (mb'.take 2).length ∧
          2 ≤ (x.enum.S.toHGraph.compl (mb'.take 2).toFinset).card ∧
          x.enum.S.toHGraph.IsDoublyWellLinked (mb'.take 2).toFinset ∧
          x.enum.S.toHGraph.lam (mb'.take 2).toFinset ≤ max x.enum.kB x.enum.r :=
        ⟨hpairnd, by wr_omega, hpairsub, by wr_omega, hpairco, hpairdwl,
          hpairlam.trans (hrk.trans (le_max_right _ _))⟩
      sep_apply (Assn.noDebt_tank work
        (24 * x.W * chipTreeMaxNodes (x.enum.s + 1) (x.enum.kB + 1))).le_gc
      sep_run
      exact fun _ => hfound

end MinorDecomp
