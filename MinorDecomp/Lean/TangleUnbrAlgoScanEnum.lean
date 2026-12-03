module

public import MinorDecomp.Lean.TangleUnbrAlgoScan
public import MinorDecomp.Lean.TangleUnbrAlgoCandidates

/-!
# Bounds for scanning the enumerator's output in Lemma 11.4

Lemma 7.3 bounds both the number and the size of candidate records. These
bounds pay for the fresh work areas of the scan and for its time. A failed
scan permits the queued seed edge to be removed by Claim 2 of Lemma 11.4.
-/

public section

namespace MinorDecomp

open HGraph

/-- The empty boundary seed and one edge use at most the search-tree bound
with arguments `s+1` and `k`. -/
theorem LcOutOk.seed_count_le {G : HGraph ℕ ℕ} {s k T e : ℕ}
    {As : List (List ℕ)} (hout : LcOutOk G s (k - 1) T [e] [] As) (hk : 1 ≤ k) :
    As.length ≤ chipTreeMaxNodes (s + 1) k := by
  apply hout.count.trans
  unfold lcBound
  apply chipTreeMaxNodes_mono (Nat.sub_le _ _)
  simp only [List.length_nil, Nat.sub_zero]
  wr_omega

/-- A work area for the search-tree bound contains the work areas of every
candidate returned for the seed edge. -/
theorem LcOutOk.scan_workspace_le {G : HGraph ℕ ℕ} {s k T e W : ℕ}
    {As : List (List ℕ)} (hout : LcOutOk G s (k - 1) T [e] [] As) (hk : 1 ≤ k) :
    24 * W * As.length ≤ 24 * W * chipTreeMaxNodes (s + 1) k :=
  Nat.mul_le_mul_left _ (hout.seed_count_le hk)

/-- The scan's cost is bounded using the output count from Lemma 7.3 rather
than the individual candidate records. -/
theorem connChipScanCost_le_enumeration {x : ConnChipScanIn} {e : ℕ}
    (hout : LcOutOk x.S.toHGraph x.s (x.k - 1) x.T [e] [] x.As) (hk : 1 ≤ x.k) :
    connChipScanCost x ≤ 2003000 * x.s ^ (14 * (x.k + x.r)) *
      (chipTreeMaxNodes (x.s + 1) x.k * (x.T + 1) + 1) := by
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact (length_lcEnc_le (fun A hA => (hout.sound A hA).2.1)).trans
    (Nat.mul_le_mul_right _ (hout.seed_count_le hk))

end MinorDecomp
