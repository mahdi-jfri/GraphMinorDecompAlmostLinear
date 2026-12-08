module

public import MinorDecomp.Lean.TangleUnbrAlgoTestAll
import MinorDecomp.Wram.FastArithHook

/-!
# Workspace layout and memory assertions for Lemma 11.4
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph
/-! ## Workspace -/

/-- A common array capacity for candidates of length at most `T`. The number `B`
bounds the recursion-tree size used by Lemma 7.4. All arguments are runtime data. -/
def connChipWorkWidth (s k r T B : ℕ) : ℕ :=
  2 * T + (T * r + k + 4) + (3 * T + 3) + r * (3 * T + 1) + B * (T + 1) +
    (s + 4) + (2 * T * r * r + 2) + (2 * T * r + 2) +
    (21 * T * r + 4 * T * r * r + 6) + (3 * (T + T * r) + 1 + 4 * T * r) + 10

/-- The named input to the connchip test for one candidate. The physical arrays
will be supplied from the fresh work area. The candidate buffer has total length
`W`; its unused suffix is also available to Lemma 7.4. -/
def connChipWorkIn (L : HGLayout) (S : HGState) (A : List ℕ) (s k r T W : ℕ) : ConnChipTestIn where
  L := L
  S := S
  A := A
  arest := List.replicate (W - A.length) 0
  bdA := List.replicate W 0
  dbuf := List.replicate W 0
  xbuf := List.replicate W 0
  zbuf := List.replicate W 0
  ibuf := List.replicate (3 * T + 1) 0
  vOut := List.replicate W 0
  bdOut := List.replicate W 0
  cb := List.replicate W 0
  mb := List.replicate 4 0
  qb := List.replicate (3 * s ^ r + 1) 0
  out := List.replicate W 0
  best := List.replicate W 0
  s := s
  k := k
  r := r
  p := 3
  gEs := List.replicate (W - 2) 0
  flags := List.replicate A.length 0
  geoV := List.replicate W 0
  geoB := List.replicate W 0
  geoEs := List.replicate (W - 2) 0

/-- The common workspace supplies every capacity required by Lemma 7.4. -/
theorem connChipWorkIn_ok {w : ℕ} {L : HGLayout} {S : HGState} {A : List ℕ}
    {s k r T B W : ℕ} (hV : S.Valid) (hnd : A.Nodup)
    (hAE : ∀ e ∈ A, e ∈ S.toHGraph.edges) (hrk : S.toHGraph.rank ≤ r)
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hun : S.toHGraph.IsUnbreakable s k)
    (ha : A.length ≤ T) (hT : 3 * s ^ r ≤ T) (hB : chipTreeMaxNodes s k ≤ B)
    (hW : connChipWorkWidth s k r T B ≤ W) (hfit : 2 * W + 2 < 2 ^ w)
    (haddrs : LcAddrs w L S) :
    (connChipWorkIn L S A s k r T W).toConnChipLinkedIn.toKwMainIn.Ok w := by
  have har := Nat.mul_le_mul_right r ha
  have hBT := Nat.mul_le_mul hB (Nat.add_le_add_right hT 1)
  unfold connChipWorkWidth at hW
  refine ⟨hV, hnd, hAE, hrk, hs, hk, hun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, haddrs⟩
  all_goals simp only [connChipWorkIn, KwMainIn.T, List.length_replicate]
  all_goals wr_omega

/-- Incidence and squared-incidence work of a bounded-size candidate. -/
theorem connChipWork_sums {G : HGraph ℕ ℕ} {A : List ℕ} {r T : ℕ}
    (hAE : ∀ e ∈ A, e ∈ G.edges) (hrk : G.rank ≤ r) (ha : A.length ≤ T) :
    lsSumInc G A ≤ T * r ∧ lsSumSq G A ≤ T * r * r := by
  have hr : ∀ e ∈ A, (G.inc e).card ≤ r := fun e he => card_inc_le_of_rank hrk (hAE e he)
  have hsum := sum_card_le_of_rank hr
  have hsumSq := ls_sum_map_le (fun e he => Nat.mul_le_mul (hr e he) (hr e he))
  have hmul := Nat.mul_le_mul_right r ha
  have hmulSq := Nat.mul_le_mul_left (r * r) ha
  dsimp only [lsSumInc, lsSumSq, lsSq]
  constructor
  · exact hsum.trans hmul
  · have heq : r * r * T = T * r * r := by ring
    rw [← heq]
    exact hsumSq.trans hmulSq

/-! ## WorkMem -/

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
