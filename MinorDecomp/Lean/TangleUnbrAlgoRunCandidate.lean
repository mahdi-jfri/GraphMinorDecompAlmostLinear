module

public import MinorDecomp.Lean.TangleUnbrAlgoWorkMem
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Running the connchip test on one enumerated candidate

Claim 2 of Korhonen's Lemma 11.4 (arXiv:2411.02658v1, Section 11) applies
Lemma 11.2 to the sets enumerated through one queued edge. This procedure copies
one candidate into a fresh fixed-width work area, then calls that test. The
source encoding and graph are preserved. Cleared edge marks and counters are
returned for the next candidate, while the scratch area need not be reused.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-- The graph, one candidate, and the bounds used for its work area. -/
structure ConnChipCandidateIn where
  L : HGLayout
  S : HGState
  A : List ℕ
  s : ℕ
  k : ℕ
  r : ℕ
  T : ℕ
  B : ℕ
  W : ℕ

/-- Copy a candidate and call Lemma 11.2 using the fixed-width workspace slots. -/
wram_def connChipRunCandidate (copyP testP : ℕ)
    (descP, src, n, h, W, emAP, emP, cntP, s, k, r, total) {
  z := copyP(src, 0, h, 0, n)
  result := testP(descP, h, n, h + W, h + 2 * W, h + 3 * W, h + 4 * W,
    emAP, h + 5 * W, emP, h + 6 * W, h + 7 * W, h + 8 * W, h + 9 * W,
    cntP, h + 10 * W, h + 11 * W, h + 12 * W, h + 13 * W, h + 14 * W,
    h + 15 * W, s, k, r, 3, h + 16 * W, h + 17 * W, h + 18 * W,
    h + 19 * W, h + 20 * W, h + 21 * W, h + 22 * W, h + 23 * W, total)
  return result
}

/-- The candidate call owns a fresh work area and the three reusable zero-mark
arrays. All workspace bounds are explicit functions of the supplied parameters. -/
def connChipRunCandidateSpec (w : ℕ) : Spec ConnChipCandidateIn where
  pre x args := ⨆ (src : ℕ) (h : ℕ) (emAP : ℕ) (emP : ℕ) (cntP : ℕ),
    ⌜args = [x.L.descP, src, x.A.length, h, x.W, emAP, emP, cntP,
        x.s, x.k, x.r, x.S.numEdges] ∧ x.S.Valid ∧ x.A.Nodup ∧
      (∀ e ∈ x.A, e ∈ x.S.toHGraph.edges) ∧ x.S.toHGraph.rank ≤ x.r ∧
      1 ≤ x.k ∧ x.k ≤ x.s ∧ x.S.toHGraph.IsUnbreakable x.s x.k ∧
      x.A.length ≤ x.T ∧ 3 * x.s ^ x.r ≤ x.T ∧ chipTreeMaxNodes x.s x.k ≤ x.B ∧
      connChipWorkWidth x.s x.k x.r x.T x.B ≤ x.W ∧
      h + 24 * x.W + 2 < 2 ^ w ∧ LcAddrs w x.L x.S ∧
      src + x.A.length < 2 ^ w ∧ cntP + (x.s + 1) < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list src x.A * Assn.tank h (24 * x.W) *
    Assn.list emAP (List.replicate x.S.capE 0) *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list cntP (List.replicate (x.s + 1) 0)
  post x args result := ⨆ (src : ℕ) (h : ℕ) (emAP : ℕ) (emP : ℕ) (cntP : ℕ) (mb : List ℕ),
    ⌜args = [x.L.descP, src, x.A.length, h, x.W, emAP, emP, cntP,
        x.s, x.k, x.r, x.S.numEdges] ∧ mb.length = 4 ∧
      ConnChipTestOut x.S.toHGraph x.s x.k x.A.toFinset result mb⌝ *
    hgAssn x.L x.S * Assn.list src x.A * Assn.list h x.A * Assn.list (h + 10 * x.W) mb *
    Assn.list emAP (List.replicate x.S.capE 0) *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list cntP (List.replicate (x.s + 1) 0)

/-- Cost of copying and testing one candidate, including the call overhead. -/
def connChipRunCandidateCost (x : ConnChipCandidateIn) : ℕ :=
  connChipTestAllCost (connChipWorkIn x.L x.S x.A x.s x.k x.r x.T x.W) + 30 * x.A.length + 1000

set_option maxHeartbeats 3000000 in
/-- The candidate call in Claim 2 of Lemma 11.4 follows from the verified copy
procedure, workspace partition, and uniform connchip test. -/
theorem connChipRunCandidate_meets {w : ℕ} {prog : Program} {f copyP testP : ℕ}
    (hp : prog.procs[f]? = some (connChipRunCandidate copyP testP))
    (hcopy : Meets w prog copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (htest : Meets w prog testP ((connChipTestSpec w).withCost fun x _ => connChipTestAllCost x)) :
    Meets w prog f ((connChipRunCandidateSpec w).withCost fun x _ => connChipRunCandidateCost x) := by
  sep_enter x with hV hnd hAE hrk hk hks hun ha hT hB hW hfit haddrs hsrc hcnt
  have hs : 1 ≤ x.s := hk.trans hks
  have hwidth := hW
  unfold connChipWorkWidth at hwidth
  have hmin : 10 ≤ x.W := by wr_omega
  have hfit' : 2 * x.W + 2 < 2 ^ w := by wr_omega
  have hOk := connChipWorkIn_ok hV hnd hAE hrk hs hk hun ha hT hB hW hfit' haddrs
  obtain ⟨hsi, hsq⟩ := connChipWork_sums hAE hrk ha
  simp only [Nat.mul_assoc] at hwidth hsq
  have hsiW : lsSumInc x.S.toHGraph x.A ≤ x.W := by wr_omega
  have hsqW : 2 * lsSumSq x.S.toHGraph x.A ≤ x.W - 2 := by wr_omega
  have hsiW2 : 2 * lsSumInc x.S.toHGraph x.A ≤ x.W - 2 := by wr_omega
  have hiW : 3 * x.T + 1 ≤ x.W := by wr_omega
  have hqW : 3 * x.s ^ x.r + 1 ≤ x.W := by wr_omega
  have haW : x.A.length ≤ x.W := by wr_omega
  have hLS : lsSumInc x.S.toHGraph x.A + 1 + 4 * lsSumSq x.S.toHGraph x.A +
      (20 * lsSumInc x.S.toHGraph x.A + 5) ≤ x.W := by wr_omega
  have hGeo : 3 * (x.A.length + lsSumInc x.S.toHGraph x.A) + 1 +
      4 * lsSumInc x.S.toHGraph x.A ≤ x.W := by wr_omega
  unfold connChipRunCandidateCost
  sep_apply connChipWorkSpace_alloc h x.W
  simp only [connChipWorkSpace, connChipZeroRows, Nat.reduceAdd, Nat.zero_mul, Nat.add_zero, mul_one]
  sep_step from (x.A, List.replicate x.W 0, 0, 0, x.A.length)
  simp only [List.take_zero, List.drop_zero, List.nil_append, List.take_length, List.drop_replicate]
  sep_apply connChipZeroPrefix (h + 5 * x.W) x.W (3 * x.T + 1) hiW
  sep_apply connChipZeroPrefix (h + 10 * x.W) x.W 4 (by wr_omega)
  sep_apply connChipZeroPrefix (h + 11 * x.W) x.W (3 * x.s ^ x.r + 1) hqW
  sep_apply connChipZeroPrefix (h + 18 * x.W) x.W x.A.length haW
  sep_apply connChipZeroPrefix (h + 8 * x.W) x.W 2 (by wr_omega)
  sep_apply connChipZeroPrefix (h + 13 * x.W) x.W 1 (by wr_omega)
  sep_apply connChipZeroPrefix (h + 15 * x.W) x.W 2 (by wr_omega)
  sep_apply connChipZeroPrefix (h + 21 * x.W) x.W 3 (by wr_omega)
  sep_apply (show Assn.list (h + 8 * x.W) (List.replicate 2 0) =
      (h + 8 * x.W ↦ 0) * (h + 8 * x.W + 1 ↦ 0) by simp [Assn.list])
  sep_apply (show Assn.list (h + 13 * x.W) (List.replicate 1 0) = (h + 13 * x.W ↦ 0) by simp [Assn.list])
  sep_apply (show Assn.list (h + 15 * x.W) (List.replicate 2 0) =
      (h + 15 * x.W ↦ 0) * (h + 15 * x.W + 1 ↦ 0) by simp [Assn.list])
  sep_apply (show Assn.list (h + 21 * x.W) (List.replicate 3 0) =
      (h + 21 * x.W ↦ 0) * (h + 21 * x.W + 1 ↦ 0) * (h + 21 * x.W + 2 ↦ 0) by
    simp [Assn.list, Nat.add_assoc, mul_assoc])
  sep_apply (show Assn.list (h + 16 * x.W) (List.replicate x.W 0) =
      (h + 16 * x.W ↦ 0) * (h + 16 * x.W + 1 ↦ 0) *
        Assn.list (h + 16 * x.W + 2) (List.replicate (x.W - 2) 0) by
    rw [show x.W = 2 + (x.W - 2) by wr_omega, hg_list_replicate_split]
    simp [Assn.list, Nat.add_assoc, mul_assoc])
  sep_apply (show Assn.list (h + 22 * x.W) (List.replicate x.W 0) =
      (h + 22 * x.W ↦ 0) * (h + 22 * x.W + 1 ↦ 0) *
        Assn.list (h + 22 * x.W + 2) (List.replicate (x.W - 2) 0) by
    rw [show x.W = 2 + (x.W - 2) by wr_omega, hg_list_replicate_split]
    simp [Assn.list, Nat.add_assoc, mul_assoc])
  sep_apply (show Assn.tank (h + 17 * x.W) x.W =
      Assn.tank (h + 17 * x.W) (lsSumInc x.S.toHGraph x.A + 1 +
        4 * lsSumSq x.S.toHGraph x.A + (20 * lsSumInc x.S.toHGraph x.A + 5)) *
      Assn.tank (h + 17 * x.W + (lsSumInc x.S.toHGraph x.A + 1 +
        4 * lsSumSq x.S.toHGraph x.A + (20 * lsSumInc x.S.toHGraph x.A + 5)))
        (x.W - (lsSumInc x.S.toHGraph x.A + 1 + 4 * lsSumSq x.S.toHGraph x.A +
          (20 * lsSumInc x.S.toHGraph x.A + 5))) by
    rw [ls_tank_merge, Nat.add_sub_of_le hLS])
  sep_apply (show Assn.tank (h + 23 * x.W) x.W =
      Assn.tank (h + 23 * x.W) (3 * (x.A.length + lsSumInc x.S.toHGraph x.A) + 1 +
        4 * lsSumInc x.S.toHGraph x.A +
        (x.W - (3 * (x.A.length + lsSumInc x.S.toHGraph x.A) + 1 + 4 * lsSumInc x.S.toHGraph x.A))) by
    rw [Nat.add_sub_of_le hGeo])
  sep_step from ({
  L := x.L
  S := x.S
  A := x.A
  arest := List.replicate (x.W - x.A.length) 0
  bdA := List.replicate x.W 0
  dbuf := List.replicate x.W 0
  xbuf := List.replicate x.W 0
  zbuf := List.replicate x.W 0
  ibuf := List.replicate (3 * x.T + 1) 0
  vOut := List.replicate x.W 0
  bdOut := List.replicate x.W 0
  cb := List.replicate x.W 0
  mb := List.replicate 4 0
  qb := List.replicate (3 * x.s ^ x.r + 1) 0
  out := List.replicate x.W 0
  best := List.replicate x.W 0
  s := x.s
  k := x.k
  r := x.r
  p := 3
  gEs := List.replicate (x.W - 2) 0
  flags := List.replicate x.A.length 0
  geoV := List.replicate x.W 0
  geoB := List.replicate x.W 0
  geoEs := List.replicate (x.W - 2) 0

    } : ConnChipTestIn)
  sep_run
  simp only [connChipWorkIn]
  wr_omega

end MinorDecomp
