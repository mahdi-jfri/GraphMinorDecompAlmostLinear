module

public import MinorDecomp.Lean.TangleUnbrAlgoLinked
import MinorDecomp.Wram.FastArithHook

/-!
# Cost definitions and bounds for Lemma 11.4
-/

@[expose] public section

namespace MinorDecomp
/-! ## Cost -/

/-- A boundary-independent bound for the two linkedness tests in Lemma 11.2. -/
def connChipSearchBound (a s k r p : ℕ) : ℕ :=
  300000 * kwMainBound a k s k r p +
    32000 * (k + 1) ^ 2 * 6 ^ k * (r + 1) ^ 2 * (a + 1) + 150

private lemma kwMainBound_mono_boundary {a β γ s k r p : ℕ} (h : β ≤ γ) :
    kwMainBound a β s k r p ≤ kwMainBound a γ s k r p := by
  unfold kwMainBound
  gcongr

/-- The cost of Lemma 11.2's linkedness tests is linear in the candidate size
once the preliminary boundary test has passed. -/
theorem connChipLinkedCost_le {x : ConnChipLinkedIn}
    (hboundary : x.S.toHGraph.lam x.A.toFinset ≤ x.k)
    (hr : ∀ e ∈ x.A, (x.S.toHGraph.inc e).card ≤ x.r) :
    connChipLinkedCost x ≤ connChipSearchBound x.A.length x.s x.k x.r x.p := by
  have hkw := (kwMainCost_le x.A.length (x.S.toHGraph.lam x.A.toFinset) x.s x.k x.r x.p).trans
    (Nat.mul_le_mul_left 300000 (kwMainBound_mono_boundary hboundary))
  have hwl := lsWlCost_le x.S.toHGraph x.A x.k
  have hbip := lsBipCost_le x.S.toHGraph x.A hr
  have hpow : 6 ^ x.S.toHGraph.lam x.A.toFinset ≤ 6 ^ x.k :=
    Nat.pow_le_pow_right (by wr_omega) hboundary
  have hproduct :
      4 * (x.S.toHGraph.lam x.A.toFinset + 1) * (x.S.toHGraph.lam x.A.toFinset + 1) *
        lsBipCost x.S.toHGraph x.A ≤
      4 * (x.k + 1) * (x.k + 1) *
        (8000 * 6 ^ x.k * ((x.r + 1) * (x.r + 1) * (x.A.length + 1))) := by
    apply Nat.mul_le_mul
    · gcongr
    · exact hbip.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8000 hpow))
  have hring : 4 * (x.k + 1) * (x.k + 1) *
      (8000 * 6 ^ x.k * ((x.r + 1) * (x.r + 1) * (x.A.length + 1))) =
      32000 * (x.k + 1) ^ 2 * 6 ^ x.k * (x.r + 1) ^ 2 * (x.A.length + 1) := by ring
  rw [hring] at hproduct
  unfold connChipLinkedCost connChipSearchBound
  exact Nat.add_le_add_right (Nat.add_le_add hkw (hwl.trans hproduct)) 150

/-! ## CostBound -/

private lemma succ_le_base_pow (b t : ℕ) (hb : 2 ≤ b) : t + 1 ≤ b ^ t :=
  (Nat.succ_le_of_lt (Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left hb _)

/-- The local-search part of Lemma 11.2 is bounded by an explicit power of `s+2`
times the candidate size. The coefficient is independent of all parameters. -/
theorem connChipSearchBound_le_power (a s k r : ℕ) (hs : 1 ≤ s) :
    connChipSearchBound a s k r 3 ≤
      1232150 * (a + 1) * (s + 2) ^ (4 * k + 3 * r + 3) := by
  let b := s + 2
  have hb : 3 ≤ b := by dsimp [b]; wr_omega
  have hk := succ_le_base_pow b k (by wr_omega)
  have hr := succ_le_base_pow b r (by wr_omega)
  have h3 : 3 ^ k ≤ b ^ k := Nat.pow_le_pow_left hb _
  have h6 : 6 ^ k ≤ b ^ (k + k) := by
    have hh : 6 ≤ b * b := by wr_nlinarith only [hb]
    calc 6 ^ k ≤ (b * b) ^ k := Nat.pow_le_pow_left hh _
      _ = b ^ (k + k) := by rw [mul_pow, pow_add]
  have hkw : kwMainBound a k s k r 3 ≤
      4 * (a + 1) * b ^ (4 * k + 3 * r + 3) := by
    unfold kwMainBound
    have hm : 3 ^ k * ((k + 1) * (a + 1) * (3 + 1) * (s + 2) ^ (k + r + 3) *
        (r + 1) ^ 2 * (k + 1)) ≤
        b ^ k * (b ^ k * (a + 1) * 4 * b ^ (k + r + 3) * (b ^ r) ^ 2 * b ^ k) := by
      dsimp only [b]
      gcongr
    refine hm.trans_eq ?_
    rw [show 4 * k + 3 * r + 3 = k + k + (k + r + 3) + r + r + k by wr_omega]
    simp only [pow_add, pow_two]
    ring
  have hls : (k + 1) ^ 2 * 6 ^ k * (r + 1) ^ 2 ≤ b ^ (4 * k + 3 * r + 3) := by
    calc (k + 1) ^ 2 * 6 ^ k * (r + 1) ^ 2
        ≤ (b ^ k) ^ 2 * b ^ (k + k) * (b ^ r) ^ 2 := by gcongr
      _ = b ^ (k + k + (k + k) + r + r) := by simp only [pow_add, pow_two]; ring
      _ ≤ b ^ (4 * k + 3 * r + 3) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hunit : 1 ≤ (a + 1) * b ^ (4 * k + 3 * r + 3) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hterm := Nat.mul_le_mul_right (a + 1) (Nat.mul_le_mul_left 32000 hls)
  have hkwterm := Nat.mul_le_mul_left 300000 hkw
  unfold connChipSearchBound
  have heq : 32000 * (k + 1) ^ 2 * 6 ^ k * (r + 1) ^ 2 * (a + 1) =
      32000 * ((k + 1) ^ 2 * 6 ^ k * (r + 1) ^ 2) * (a + 1) := by ring
  rw [heq]
  change _ ≤ 1232150 * (a + 1) * b ^ (4 * k + 3 * r + 3)
  wr_nlinarith only [hunit, hterm, hkwterm]

end MinorDecomp
