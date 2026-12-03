module

public import MinorDecomp.Lean.TangleUnbrAlgoWorkspace

/-!
# Partitioning the local-test work area in Lemma 11.4

The candidate scan in Claim 2 of Korhonen's Lemma 11.4 uses a fresh work area
for each call of Lemma 11.2. We split that area into fixed-width arrays and two
scratch tanks for the incidence-graph computations. The graph-sized marks are
outside this area and are preserved by the test.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Consecutive zero-filled arrays, each of width `W`, starting at slot `start`. -/
def connChipZeroRows (h W start : ℕ) : ℕ → Assn
  | 0 => 1
  | n + 1 => Assn.list (h + start * W) (List.replicate W 0) * connChipZeroRows h W (start + 1) n

/-- The arrays of the connchip test and its two scratch tanks occupy 24 slots. -/
def connChipWorkSpace (h W : ℕ) : Assn :=
  connChipZeroRows h W 0 17 * Assn.tank (h + 17 * W) W *
    connChipZeroRows h W 18 5 * Assn.tank (h + 23 * W) W

/-- A block of zero words can be viewed as fixed-width rows. -/
theorem connChipZeroRows_eq (h W start n : ℕ) :
    Assn.list (h + start * W) (List.replicate (n * W) 0) = connChipZeroRows h W start n := by
  induction n generalizing start with
  | zero => simp [connChipZeroRows]
  | succ n ih =>
    rw [show (n + 1) * W = W + n * W by ring, List.replicate_add, Assn.list_append,
      List.length_replicate]
    rw [show h + start * W + W = h + (start + 1) * W by ring, ih]
    rfl

/-- Obtain all fixed-width arrays and the two scratch tanks from one fresh region. -/
theorem connChipWorkSpace_alloc (h W : ℕ) :
    Assn.tank h (24 * W) ≤ connChipWorkSpace h W * Assn.gc := by
  have hsplit : 24 * W = 17 * W + 7 * W := by wr_omega
  rw [hsplit]
  calc Assn.tank h (17 * W + 7 * W)
      ≤ Assn.list h (List.replicate (17 * W) 0) * Assn.tank (h + 17 * W) (7 * W) * Assn.gc :=
        Assn.tank_take _ _ _
    _ = Assn.list h (List.replicate (17 * W) 0) *
        (Assn.tank (h + 17 * W) W * Assn.tank (h + 18 * W) (6 * W)) * Assn.gc := by
      rw [show h + 18 * W = h + 17 * W + W by wr_omega, ls_tank_merge,
        show W + 6 * W = 7 * W by wr_omega]
    _ ≤ Assn.list h (List.replicate (17 * W) 0) *
        (Assn.tank (h + 17 * W) W *
          (Assn.list (h + 18 * W) (List.replicate (5 * W) 0) *
            Assn.tank (h + 23 * W) W * Assn.gc)) * Assn.gc := by
      apply Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl ?_) le_rfl
      apply Assn.mul_le_mul_of_le le_rfl
      rw [show 6 * W = 5 * W + W by wr_omega,
        show h + 23 * W = h + 18 * W + 5 * W by wr_omega]
      exact Assn.tank_take _ _ _
    _ = connChipWorkSpace h W * Assn.gc := by
      rw [show h = h + 0 * W by wr_omega, connChipZeroRows_eq]
      rw [connChipZeroRows_eq]
      simp only [connChipWorkSpace, mul_assoc, Assn.gc_mul_gc]
      ac_rfl

/-- Keep a prefix of a zero-filled array and release the unused suffix. -/
theorem connChipZeroPrefix (h W n : ℕ) (hn : n ≤ W) :
    Assn.list h (List.replicate W 0) ≤ Assn.list h (List.replicate n 0) * Assn.gc := by
  calc Assn.list h (List.replicate W 0)
      = Assn.list h (List.replicate n 0) *
          Assn.list (h + n) (List.replicate (W - n) 0) := by
        rw [← hg_list_replicate_split, Nat.add_sub_of_le hn]
    _ ≤ Assn.list h (List.replicate n 0) * Assn.gc :=
      Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_list _ _).le_gc

end MinorDecomp
