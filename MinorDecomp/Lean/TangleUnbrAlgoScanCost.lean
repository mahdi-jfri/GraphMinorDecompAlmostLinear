module

public import MinorDecomp.Lean.TangleUnbrAlgoScan
public import MinorDecomp.Lean.TangleUnbrAlgoCandidates
import MinorDecomp.Wram.FastArithHook

/-!
# Scan enumeration and scan cost bounds for Lemma 11.4
-/

public section

namespace MinorDecomp

open HGraph
/-! ## ScanEnum -/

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

/-! ## ScanCost -/

/-- The maximum encoded-input budget for a seed-edge scan has the paper's
parameter shape, with one explicit constant and exponent for `s ≥ 2`. -/
theorem connChipScanBudget_le_power (s k r : ℕ) (hs : 2 ≤ s) (hk : 1 ≤ k) :
    2003000 * s ^ (14 * (k + r)) *
      (chipTreeMaxNodes (s + 1) k * (3 * (s + 1) ^ r + 1) + 1) ≤
      18027000 * s ^ (18 * (k + r)) := by
  let b := s + 2
  have hb : 1 ≤ b := by dsimp [b]; wr_omega
  have hcount : chipTreeMaxNodes (s + 1) k ≤ 2 * b ^ (k + 1) :=
    chipTreeMaxNodes_le_pow _ _
  have hr : 1 ≤ b ^ r := one_le_pow₀ hb
  have ht : (3 * (s + 1) ^ r) + 1 ≤ 4 * b ^ r := by
    have hpow : (s + 1) ^ r ≤ b ^ r := Nat.pow_le_pow_left (by dsimp [b]; wr_omega) _
    wr_omega
  have hprod : chipTreeMaxNodes (s + 1) k * ((3 * (s + 1) ^ r) + 1) ≤
      8 * b ^ (k + r + 1) := by
    calc _ ≤ (2 * b ^ (k + 1)) * (4 * b ^ r) := Nat.mul_le_mul hcount ht
         _ = _ := by rw [show k + r + 1 = (k + 1) + r by wr_omega, pow_add]; ring
  have hunit : 1 ≤ b ^ (k + r + 1) := one_le_pow₀ hb
  have hsum : chipTreeMaxNodes (s + 1) k * ((3 * (s + 1) ^ r) + 1) + 1 ≤
      9 * b ^ (k + r + 1) := by wr_omega
  have hbase : b ≤ s ^ 2 := by dsimp [b]; wr_nlinarith only [hs]
  have hp : b ^ (k + r + 1) ≤ s ^ (2 * (k + r + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hbase _
  calc 2003000 * s ^ (14 * (k + r)) *
          (chipTreeMaxNodes (s + 1) k * (3 * (s + 1) ^ r + 1) + 1) ≤ 2003000 * s ^ (14 * (k + r)) *
          (9 * b ^ (k + r + 1)) :=
        Nat.mul_le_mul_left _ hsum
       _ ≤ 2003000 * s ^ (14 * (k + r)) *
          (9 * s ^ (2 * (k + r + 1))) := by gcongr
       _ = 18027000 * s ^ (14 * (k + r) + 2 * (k + r + 1)) := by
          rw [pow_add]; ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))

end MinorDecomp
