module

public import MinorDecomp.Lean.TangleUnbrAlgoOneStore
import MinorDecomp.Wram.FastArithHook

/-!
# A linear connchip test for `s=k=1`

The proof of Korhonen's Lemma 11.2 uses only the geometric tests when `k=1`,
because a separation of order zero is doubly well-linked. This implementation
checks stored edge sizes first, so its incidence work is linear in the candidate
size even when other hyperedges have large rank.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Reject large candidate hyperedges before running the geometric tests. -/
wram_def connChipOne (smallP geometryP : ℕ)
    (descP, aPtr, aLen, vOut, bdOut, outHdr, bipBuf, tankP, total, s, k) {
  small := smallP(descP, aPtr, aLen)
  if small == 0 { return 0 }
  r := geometryP(descP, aPtr, aLen, vOut, bdOut, outHdr, bipBuf, tankP, total, s, k)
  return r
}

/-- The case `s=k=1` of Lemma 11.2, using the geometric-test workspace. -/
def connChipOneSpec (w : ℕ) : Spec ConnChipGeometryIn where
  pre x args :=
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (a0 : ℕ) (a1 : ℕ) (a2 : ℕ)
      (bipBuf : ℕ) (b0 : ℕ) (b1 : ℕ) (tankP : ℕ) (remTank : ℕ),
      let sumInc := (x.A.map fun e => (x.S.toHGraph.inc e).card).sum
      let tankNeed := 3 * (x.A.length + sumInc) + 1 + 4 * sumInc
      ⌜args = [x.L.descP, aPtr, x.A.length, vOutP, bdOutP, outHdr, bipBuf, tankP,
          x.S.numEdges, x.s, x.k] ∧
        x.S.Valid ∧ x.s = 1 ∧ x.k = 1 ∧ x.A.Nodup ∧ (∀ e ∈ x.A, e ∈ x.S.toHGraph.edges) ∧
        sumInc ≤ x.vOut.length ∧ sumInc ≤ x.bdOut.length ∧ 2 * sumInc ≤ x.bipEs.length ∧
        x.A.length + sumInc + 2 < 2 ^ w ∧ 2 < 2 ^ w ∧
        x.L.descP + 13 < 2 ^ w ∧ x.L.vDegP + x.S.capV < 2 ^ w ∧
        x.L.vMarkP + x.S.capV < 2 ^ w ∧ x.L.eIncHeadP + x.S.capE < 2 ^ w ∧
        x.L.incVP + x.S.capI < 2 ^ w ∧ x.L.eiNextP + x.S.capI < 2 ^ w ∧
        aPtr + x.A.length < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
        bdOutP + x.bdOut.length < 2 ^ w ∧ outHdr + 3 < 2 ^ w ∧
        bipBuf + 2 + x.bipEs.length < 2 ^ w ∧ tankP + tankNeed < 2 ^ w⌝ *
      hgAssn x.L x.S * Assn.list aPtr x.A * Assn.list vOutP x.vOut *
      Assn.list bdOutP x.bdOut * (outHdr ↦ a0) * (outHdr + 1 ↦ a1) * (outHdr + 2 ↦ a2) *
      (bipBuf ↦ b0) * (bipBuf + 1 ↦ b1) * Assn.list (bipBuf + 2) x.bipEs *
      Assn.tank tankP (tankNeed + remTank)
  post x args r :=
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (bipBuf : ℕ) (tankP : ℕ),
      ⌜args = [x.L.descP, aPtr, x.A.length, vOutP, bdOutP, outHdr, bipBuf, tankP,
          x.S.numEdges, x.s, x.k] ∧ (r = 0 ∨ r = 1) ∧
        (r = 1 ↔ x.S.toHGraph.IsConnChip 1 1 x.A.toFinset)⌝ *
      hgAssn x.L x.S * Assn.list aPtr x.A

/-- The small-parameter case of Lemma 11.2 costs `O(|C|+1)`, with no rank factor. -/
theorem connChipOne_meets {w : ℕ} {prog : Program} {f smallP geometryP : ℕ}
    (hp : prog.procs[f]? = some (connChipOne smallP geometryP))
    (hsmall : Meets w prog smallP ((connChipSmallStoreSpec w).withCost fun x _ =>
      30 * x.2.2.length + 60))
    (hgeo : Meets w prog geometryP ((connChipGeometrySpec w).withCost fun x _ =>
      2200 * edgeSetWork x.S.toHGraph x.A + 1800)) :
    Meets w prog f ((connChipOneSpec w).withCost fun x _ => 4500 * (x.A.length + 1)) := by
  sep_enter x with hV hs hk hnd hAE hv hb he hfit hw
    hd hdeg hmark hhead hinc hnext haP hvP hbP hhP heP htP
  have hA : x.A.toFinset ⊆ x.S.toHGraph.edges := fun e he => hAE e (List.mem_toFinset.mp he)
  have hcard : x.A.toFinset.card = x.A.length := List.toFinset_card_of_nodup hnd
  sep_step from (x.L, x.S, x.A)
  sep_step
  · have hno : ¬ x.S.toHGraph.IsConnChip 1 1 x.A.toFinset := by
      intro hchip
      have hpass : small = 1 := h_1.mpr (fun e he =>
        connChip_small_sizes hchip.2.2.2.2.1 e (List.mem_toFinset.mpr he))
      wr_omega
    sep_run
  · have hsize := h_1.mp (show small = 1 by wr_omega)
    have hwork : edgeSetWork x.S.toHGraph x.A ≤ 2 * x.A.length + 1 := by
      have hwork' := edgeSetWork_le_of_rank hsize
      simpa only [Nat.mul_comm] using hwork'
    sep_step
    sep_step from x
    have hiff := isConnChip_one_iff hA
    sep_run

end MinorDecomp
