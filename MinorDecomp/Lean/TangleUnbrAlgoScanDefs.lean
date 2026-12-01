module

public import MinorDecomp.Lean.TangleUnbrAlgoCandidateCost
public import MinorDecomp.Lean.TangleUnbrAlgoCandidates
public import MinorDecomp.Lean.TangleUnbrAlgoPair

/-!
# The encoded candidate scan in Claim 2 of Lemma 11.4

For one queued edge, Lemma 7.3 returns a list of candidate records. The scan
runs Lemma 11.2 on each record and stops at the first connchip or multiplicity
violator. A violator is replaced by a pair using the chipping step of Claim 2.
The returned split is doubly well-linked, has at least two edges on each side,
and has order at most the larger of `k-1` and the supplied rank bound.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-- The enumerated candidates, their graph, and the common work bounds. -/
structure ConnChipScanIn where
  L : HGLayout
  S : HGState
  As : List (List ℕ)
  s : ℕ
  k : ℕ
  r : ℕ
  T : ℕ
  B : ℕ
  W : ℕ
  pairDst : List ℕ

/-- Scan length-prefixed candidates. Each rejected candidate advances the source
and the fresh-work pointer, while leaving its record unchanged. -/
wram_def connChipScan (selfP candidateP pairP : ℕ)
    (descP, a, words, work, W, emAP, emP, cntP, s, k, r, total, out, pairOut) {
  if words == 0 {
    mem[out] := 0
    mem[out + 1] := 0
    return 0
  }
  n := mem[a]
  src := a + 1
  tag := candidateP(descP, src, n, work, W, emAP, emP, cntP, s, k, r, total)
  if tag == 0 {
    nextA := src + n
    used := n + 1
    left := words - used
    nextH := work + 24 * W
    answer := selfP(descP, nextA, left, nextH, W, emAP, emP, cntP, s, k, r, total, out, pairOut)
    return answer
  }
  if tag == 1 {
    mem[out] := work
    mem[out + 1] := n
    return 1
  }
  mP := work + 10 * W
  z := pairP(mP, pairOut)
  mem[out] := pairOut
  mem[out + 1] := 2
  return 1
}

/-- Claim 2 of Lemma 11.4, the candidate scan. A zero result rejects every
candidate. A result of one returns an owned chipping set through two output cells.
The source encoding, stored graph, and cleared reusable marks are preserved. -/
def connChipScanSpec (w : ℕ) : Spec ConnChipScanIn where
  pre x args := ⨆ (a : ℕ) (work : ℕ) (emAP : ℕ) (emP : ℕ) (cntP : ℕ) (out : ℕ)
      (pairOut : ℕ) (oldPtr : ℕ) (oldLen : ℕ),
    ⌜args = [x.L.descP, a, (lcEnc x.As).length, work, x.W, emAP, emP, cntP,
        x.s, x.k, x.r, x.S.numEdges, out, pairOut] ∧
      x.S.Valid ∧ (∀ A ∈ x.As, A.Nodup ∧ A.length ≤ x.T ∧ ∀ e ∈ A, e ∈ x.S.toHGraph.edges) ∧
      x.S.toHGraph.rank ≤ x.r ∧ 1 ≤ x.k ∧ x.k ≤ x.s ∧
      x.S.toHGraph.IsUnbreakable x.s x.k ∧ 3 * x.s ^ x.r ≤ x.T ∧
      chipTreeMaxNodes x.s x.k ≤ x.B ∧ connChipWorkWidth x.s x.k x.r x.T x.B ≤ x.W ∧
      work + 24 * x.W * x.As.length + 2 < 2 ^ w ∧ LcAddrs w x.L x.S ∧
      a + (lcEnc x.As).length < 2 ^ w ∧ cntP + (x.s + 1) < 2 ^ w ∧ x.pairDst.length = 2⌝ *
    hgAssn x.L x.S * Assn.list a (lcEnc x.As) * Assn.tank work (24 * x.W * x.As.length) *
    Assn.list emAP (List.replicate x.S.capE 0) * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list cntP (List.replicate (x.s + 1) 0) * (out ↦ oldPtr) * (out + 1 ↦ oldLen) *
    Assn.list pairOut x.pairDst
  post x args result := ⨆ (a : ℕ) (work : ℕ) (emAP : ℕ) (emP : ℕ) (cntP : ℕ) (out : ℕ)
      (pairOut : ℕ) (ptr : ℕ) (C : List ℕ),
    ⌜args = [x.L.descP, a, (lcEnc x.As).length, work, x.W, emAP, emP, cntP,
        x.s, x.k, x.r, x.S.numEdges, out, pairOut] ∧ (result = 0 ∨ result = 1) ∧
      (result = 0 → ∀ A ∈ x.As, ¬ x.S.toHGraph.IsConnChip x.s x.k A.toFinset) ∧
      (result = 1 → C.Nodup ∧ C.length ≤ x.T ∧ C.toFinset ⊆ x.S.toHGraph.edges ∧ 2 ≤ C.length ∧
        2 ≤ (x.S.toHGraph.compl C.toFinset).card ∧
        x.S.toHGraph.IsDoublyWellLinked C.toFinset ∧
        x.S.toHGraph.lam C.toFinset ≤ max (x.k - 1) x.r)⌝ *
    hgAssn x.L x.S * Assn.list a (lcEnc x.As) *
    Assn.list emAP (List.replicate x.S.capE 0) * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list cntP (List.replicate (x.s + 1) 0) * (out ↦ ptr) * (out + 1 ↦ C.length) *
    Assn.list ptr C

/-- One common per-record cost factor pays for testing, pair selection, and
recursive call overhead. The encoding has one extra header per candidate. -/
def connChipScanCost (x : ConnChipScanIn) : ℕ :=
  2003000 * x.s ^ (14 * (x.k + x.r)) * ((lcEnc x.As).length + 1)

/-- The measure of recursive calls is the number of remaining candidate records. -/
def connChipScanMeasure (x : ConnChipScanIn) (_args : List ℕ) : ℕ := x.As.length

end MinorDecomp
