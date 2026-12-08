module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Credits for the repeated Gallai forest construction

In the negative-linkage case used by GSW Lemma 7.1, the forest
has fewer than `4q` leaves and every successful iteration adds a leaf.
These arithmetic lemmas reserve enough credits for each verified iteration
and the final cut scan. The bound is a computable constant depending on `q`
times graph size. The program does not need to compute `q` or this reserve.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Credits indexed by the remaining possible leaf increases, with a final-scan reserve. -/
def flatForestCredits (q leaves size : ℕ) : ℤ :=
  20000 * ((4 * q - leaves : ℕ) : ℤ) * (size : ℤ) + 1000 * (size : ℤ)

/-- The uniform initial budget pays for entering the loop and its invariant. -/
theorem flatForestCredits_initial (q leaves size : ℕ) (hsize : 1 ≤ size) :
    flatForestCredits q leaves size + 10 ≤ ((20000 * (4 * q + 1) * size : ℕ) : ℤ) := by
  have hM : ((4 * q - leaves : ℕ) : ℤ) ≤ 4 * (q : ℤ) := by
    exact_mod_cast Nat.sub_le (4 * q) leaves
  have hS : (1 : ℤ) ≤ (size : ℤ) := by exact_mod_cast hsize
  have hProd := mul_le_mul_of_nonneg_right hM (Int.natCast_nonneg size)
  unfold flatForestCredits
  push_cast
  nlinarith [hProd]

/-- A strict leaf increase pays for an iteration and its loop-control overhead. -/
theorem flatForestCredits_step (q before after size : ℕ)
    (hsmall : after < 4 * q) (hgrowth : before < after) (hsize : 1 ≤ size) :
    flatForestCredits q after size + 10000 * (size : ℤ) + 100 ≤
      flatForestCredits q before size := by
  have hM : (4 * q - after : ℕ) + 1 ≤ 4 * q - before := by omega
  have hM' : ((4 * q - after : ℕ) : ℤ) + 1 ≤ ((4 * q - before : ℕ) : ℤ) := by
    exact_mod_cast hM
  have hS : (1 : ℤ) ≤ (size : ℤ) := by exact_mod_cast hsize
  have hProd := mul_le_mul_of_nonneg_right hM' (Int.natCast_nonneg size)
  unfold flatForestCredits
  nlinarith [hProd]

/-- The last iteration leaves enough credits for its failure certificate,
workspace clearing, and the final cut scan. -/
theorem flatForestCredits_exit (q leaves size : ℕ)
    (hsmall : leaves < 4 * q) (hsize : 1 ≤ size) :
    10000 * (size : ℤ) + 1000 * (size : ℤ) + 100 ≤ flatForestCredits q leaves size := by
  have hM : 1 ≤ (4 * q - leaves : ℕ) := by omega
  have hM' : (1 : ℤ) ≤ ((4 * q - leaves : ℕ) : ℤ) := by exact_mod_cast hM
  have hS : (1 : ℤ) ≤ (size : ℤ) := by exact_mod_cast hsize
  have hProd := mul_le_mul_of_nonneg_right hM' (Int.natCast_nonneg size)
  unfold flatForestCredits
  nlinarith [hProd]

end

end MinorDecomp.Wall
