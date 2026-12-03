module

public import MinorDecomp.Lean.TangleUnbrAlgoTestAll

/-!
# Workspace bounds for testing the candidates in Lemma 11.4

In Claim 2 of Korhonen's Lemma 11.4 (arXiv:2411.02658v1, Section 11), Lemma 7.3
bounds the candidate size by a function of the parameters. A fixed collection of
work arrays can therefore serve each call of Lemma 11.2. This file constructs
the named input of that test from a candidate and zero-filled work arrays, and
proves the required capacities. The graph-sized mark arrays remain separate so
that they can be reused between candidates.
-/

@[expose] public section

namespace MinorDecomp
open HGraph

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

end MinorDecomp
