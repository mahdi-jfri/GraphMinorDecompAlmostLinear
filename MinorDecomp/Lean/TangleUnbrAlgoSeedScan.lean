module

public import MinorDecomp.Lean.TangleUnbrAlgoScanEnum
import MinorDecomp.Lean.TangleUnbrAlgoScanCost

/-!
# Passing enumerated candidates to the scan in Lemma 11.4

The enumerator writes a prefix of an output buffer and its length in a cell.
This procedure loads that length and scans the prefix. Its workspace uses the
search-tree count, so the caller need not know the number of records. Rejection
of the complete enumeration proves that no connchip contains the queued edge.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-- One enumerated seed-edge search and the unused suffix of its output buffer. -/
structure ConnChipSeedScanIn where
  scan : ConnChipScanIn
  seed : ℕ
  rest : List ℕ

wram_def connChipSeedScan (scanP : ℕ)
    (descP, a, posP, work, W, emAP, emP, cntP, s, k, r, total, out, pairOut) {
  words := mem[posP]
  answer := scanP(descP, a, words, work, W, emAP, emP, cntP, s, k, r, total, out, pairOut)
  return answer
}

/-- The handoff from the enumeration branch of Lemma 7.3 to Claim 2 of
Lemma 11.4. The candidate completeness fact is the enumerator's proved output.
A zero result permits removal of the seed edge from the queue. -/
def connChipSeedScanSpec (w : ℕ) : Spec ConnChipSeedScanIn where
  pre x args := ⨆ (a : ℕ) (posP : ℕ) (work : ℕ) (emAP : ℕ) (emP : ℕ) (cntP : ℕ)
      (out : ℕ) (pairOut : ℕ) (oldPtr : ℕ) (oldLen : ℕ),
    ⌜args = [x.scan.L.descP, a, posP, work, x.scan.W, emAP, emP, cntP,
        x.scan.s, x.scan.k, x.scan.r, x.scan.S.numEdges, out, pairOut] ∧
      x.scan.S.Valid ∧ LcOutOk x.scan.S.toHGraph x.scan.s (x.scan.k - 1)
        x.scan.T [x.seed] [] x.scan.As ∧
      x.scan.S.toHGraph.rank ≤ x.scan.r ∧ 1 ≤ x.scan.k ∧ x.scan.k ≤ x.scan.s ∧
      x.scan.S.toHGraph.IsUnbreakable x.scan.s x.scan.k ∧ 3 * x.scan.s ^ x.scan.r ≤ x.scan.T ∧
      chipTreeMaxNodes x.scan.s x.scan.k ≤ x.scan.B ∧
      connChipWorkWidth x.scan.s x.scan.k x.scan.r x.scan.T x.scan.B ≤ x.scan.W ∧
      work + 24 * x.scan.W * chipTreeMaxNodes (x.scan.s + 1) x.scan.k + 2 < 2 ^ w ∧
      LcAddrs w x.scan.L x.scan.S ∧
      a + ((lcEnc x.scan.As).length + x.rest.length) < 2 ^ w ∧
      cntP + (x.scan.s + 1 + 1) < 2 ^ w ∧ x.scan.pairDst.length = 2⌝ *
    hgAssn x.scan.L x.scan.S * Assn.list a (lcEnc x.scan.As ++ x.rest) *
    (posP ↦ (lcEnc x.scan.As).length) *
    Assn.tank work (24 * x.scan.W * chipTreeMaxNodes (x.scan.s + 1) x.scan.k) *
    Assn.list emAP (List.replicate x.scan.S.capE 0) *
    Assn.list emP (List.replicate x.scan.S.capE 0) *
    Assn.list cntP (List.replicate (x.scan.s + 1 + 1) 0) *
    (out ↦ oldPtr) * (out + 1 ↦ oldLen) * Assn.list pairOut x.scan.pairDst
  post x args result := ⨆ (a : ℕ) (posP : ℕ) (work : ℕ) (emAP : ℕ) (emP : ℕ) (cntP : ℕ)
      (out : ℕ) (pairOut : ℕ) (ptr : ℕ) (C : List ℕ),
    ⌜args = [x.scan.L.descP, a, posP, work, x.scan.W, emAP, emP, cntP,
        x.scan.s, x.scan.k, x.scan.r, x.scan.S.numEdges, out, pairOut] ∧
      (result = 0 ∨ result = 1) ∧
      (result = 0 → ∀ D, x.seed ∈ D → ¬ x.scan.S.toHGraph.IsConnChip x.scan.s x.scan.k D) ∧
      (result = 1 → C.Nodup ∧ C.length ≤ x.scan.T ∧ C.toFinset ⊆ x.scan.S.toHGraph.edges ∧
        2 ≤ C.length ∧ 2 ≤ (x.scan.S.toHGraph.compl C.toFinset).card ∧
        x.scan.S.toHGraph.IsDoublyWellLinked C.toFinset ∧
        x.scan.S.toHGraph.lam C.toFinset ≤ max (x.scan.k - 1) x.scan.r)⌝ *
    hgAssn x.scan.L x.scan.S * Assn.list a (lcEnc x.scan.As ++ x.rest) *
    (posP ↦ (lcEnc x.scan.As).length) *
    Assn.list emAP (List.replicate x.scan.S.capE 0) *
    Assn.list emP (List.replicate x.scan.S.capE 0) *
    Assn.list cntP (List.replicate (x.scan.s + 1 + 1) 0) *
    (out ↦ ptr) * (out + 1 ↦ C.length) * Assn.list ptr C

/-- The handoff adds at most one hundred steps to the candidate scan. -/
theorem connChipSeedScan_meets {w : ℕ} {prog : Program} {f scanP : ℕ}
    (hp : prog.procs[f]? = some (connChipSeedScan scanP))
    (hscan : Meets w prog scanP ((connChipScanSpec w).withCost fun x _ => connChipScanCost x)) :
    Meets w prog f ((connChipSeedScanSpec w).withCost fun x _ => connChipScanCost x.scan + 100) := by
  sep_enter x with hV hout hrk hk hks hun hT hB hW hfit haddrs hsrc hcnt hD
  have hcount := hout.seed_count_le hk
  have hspace := hout.scan_workspace_le (W := x.scan.W) hk
  have hfit' : work + 24 * x.scan.W * x.scan.As.length + 2 < 2 ^ w := by wr_omega
  have hsrc' : a + (lcEnc x.scan.As).length < 2 ^ w := by wr_omega
  have hcnt' : cntP + (x.scan.s + 1) < 2 ^ w := by wr_omega
  have hall : ∀ A ∈ x.scan.As, A.Nodup ∧ A.length ≤ x.scan.T ∧
      ∀ e ∈ A, e ∈ x.scan.S.toHGraph.edges := by
    intro A hA
    have hh := hout.sound A hA
    exact ⟨hh.1, hh.2.1, fun e he => hh.2.2.2.1 (List.mem_toFinset.mpr he)⟩
  have hbuf := Assn.list_append a (lcEnc x.scan.As) x.rest
  have hcounter : Assn.list cntP (List.replicate (x.scan.s + 1 + 1) 0) =
      Assn.list cntP (List.replicate (x.scan.s + 1) 0) *
      Assn.list (cntP + (x.scan.s + 1)) [0] := by
    rw [List.replicate_add, Assn.list_append, List.length_replicate]
    rfl
  have hsplit : Assn.tank work (24 * x.scan.W * chipTreeMaxNodes (x.scan.s + 1) x.scan.k) =
      Assn.tank work (24 * x.scan.W * x.scan.As.length) *
      Assn.tank (work + 24 * x.scan.W * x.scan.As.length)
        (24 * x.scan.W * chipTreeMaxNodes (x.scan.s + 1) x.scan.k -
          24 * x.scan.W * x.scan.As.length) := by
    rw [ls_tank_merge]
    congr 1
    wr_omega
  sep_apply hbuf
  sep_apply hcounter
  sep_apply hsplit
  sep_step
  sep_step from x.scan with hargs hbit hno hyes
  have hnone : answer = 0 → ∀ D, x.seed ∈ D →
      ¬ x.scan.S.toHGraph.IsConnChip x.scan.s x.scan.k D :=
    fun hz => hout.no_connChip_through (hno hz)
  sep_apply hbuf.symm
  sep_apply hcounter.symm
  sep_apply (Assn.noDebt_tank (work + 24 * x.scan.W * x.scan.As.length)
    (24 * x.scan.W * chipTreeMaxNodes (x.scan.s + 1) x.scan.k -
      24 * x.scan.W * x.scan.As.length)).le_gc
  sep_run

end MinorDecomp
