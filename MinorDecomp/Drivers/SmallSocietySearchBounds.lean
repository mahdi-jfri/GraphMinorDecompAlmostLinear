module

public import MinorDecomp.Drivers.SmallSocietyCandidate
public import MinorDecomp.Drivers.SmallSocietyBounds

/-!
# Fixed polynomial storage for the exhaustive society search

The candidate buffer and its alphabet use the same linear bound.
The checker's largest workspace fits in the search heap.
-/

@[expose] public section

namespace MinorDecomp

/-- Bound the candidate length and every digit of a candidate. -/
def smallSocietyWordBound (N : ℕ) : ℕ := 200 * (N + 2)

def smallSocietySearchDegree : ℕ := 20

/-- The heap begins with the output header, the candidate, and the checker context. -/
def smallSocietySearchUsed (q N : ℕ) : ℕ :=
  2 + smallSocietyWordBound N + 5 +
    smallSocietySpace smallSocietyCheckDegree q (N + smallSocietyWordBound N)

/-- The total search cost allows initialization and one bounded scan over all lengths. -/
def smallSocietySearchTime (q N : ℕ) : ℕ :=
  let lim := smallSocietyWordBound N
  scanFirstAnswerCost (smallSocietyCheckTime q N lim + 200) lim (lim + 1) + 1000

/-- The space exponent is fixed for the whole search, including on empty graphs. -/
theorem smallSocietySearchUsed_le {q N : ℕ} (hq : 4 ≤ q) :
    smallSocietySearchUsed q N ≤ smallSocietySpace smallSocietySearchDegree q N := by
  let B := q + N + 2
  let L := smallSocietyWordBound N
  have hB : 6 ≤ B := by dsimp only [B]; wr_omega
  have hL : L + 7 ≤ 200 * B := by dsimp only [L, B, smallSocietyWordBound]; wr_omega
  have hCube : 201 ≤ B ^ 3 := le_trans (by decide : 201 ≤ 6 ^ 3) (Nat.pow_le_pow_left hB _)
  have hBL : B + L ≤ B ^ 4 := by
    rw [show B ^ 4 = B ^ 3 * B from Nat.pow_succ _ _]
    exact le_trans (by wr_omega : B + L ≤ 201 * B) (Nat.mul_le_mul_right B hCube)
  have hHead : 2 + L + 5 ≤ B ^ 20 := by
    have hh : 200 * B ≤ B ^ 4 := by
      rw [show B ^ 4 = B ^ 3 * B from Nat.pow_succ _ _]
      exact Nat.mul_le_mul_right B (by wr_omega)
    exact (show 2 + L + 5 ≤ 200 * B by wr_omega).trans
      (hh.trans (Nat.pow_le_pow_right (by wr_omega) (by decide)))
  have hCheck : (B + L) ^ 5 ≤ B ^ 20 := by
    rw [show B ^ 20 = (B ^ 4) ^ 5 by rw [← pow_mul]]
    exact Nat.pow_le_pow_left hBL _
  unfold smallSocietySearchUsed smallSocietySpace smallSocietyCheckDegree smallSocietySearchDegree
  change 2 + L + 5 + (q + (N + L) + 2) ^ 5 ≤ B ^ 21
  rw [show q + (N + L) + 2 = B + L by dsimp only [B]; wr_omega,
    show B ^ 21 = B ^ 20 * B from Nat.pow_succ _ _]
  exact (Nat.add_le_add hHead hCheck).trans (by
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (by wr_omega))

/-- A crooked transaction answer already fits the search bounds. -/
theorem taggedTransaction_fits_smallSocietyWordBound {S : Society} {T : Transaction}
    (h : T.IsTransaction S) :
    (0 :: T.encode).length ≤ smallSocietyWordBound S.size ∧
      ∀ x ∈ 0 :: T.encode, x ≤ smallSocietyWordBound S.size := by
  have hN : S.size = S.graph.n + S.graph.m := rfl
  have hlen := T.tagged_encode_length_le h (fun _ hx => hx)
  refine ⟨by unfold smallSocietyWordBound; wr_omega, fun x hx => ?_⟩
  have hw := T.tagged_encode_words_le h (fun _ hy => hy) hx
  unfold smallSocietyWordBound
  wr_omega

end MinorDecomp
