module

public import MinorDecomp.Lean.TangleUnbrAlgoSeedScan
import MinorDecomp.Wram.FastArithHook

/-!
# Searching for a chip through one queued edge in Lemma 11.4

Claim 2 first runs Lemma 7.3 with a singleton edge seed and an empty vertex
seed. It then scans the enumerated candidates, or takes two edges from the
returned multiplicity-three violator. All numerical parameters are arguments.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-- The enumerator's arrays, the queued seed edge, and the candidate work bounds. -/
structure ConnChipSeedIn where
  enum : LcChipIn
  seed : ℕ
  B : ℕ
  W : ℕ
  pairDst : List ℕ

wram_def connChipSeed (enumP scanP pairP : ℕ)
    (descP, iP, iLen, xP, xLen, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP,
      a, posP, s, kB, r, p, work, W, emAP, out, pairOut, total) {
  k := kB + 1
  tag := enumP(descP, iP, iLen, xP, xLen, vOutP, bdOutP, hdrP, cP, cntP, mP,
    qP, emP, a, posP, s, kB, r, p)
  if tag == 0 {
    answer := scanP(descP, a, posP, work, W, emAP, emP, cntP, s, k, r, total, out, pairOut)
    return answer
  }
  z := pairP(mP, pairOut)
  mem[out] := pairOut
  mem[out + 1] := 2
  return 1
}

/-- Claim 2 of Lemma 11.4, with the explicit array and address conditions of
Lemma 7.3 and the candidate scan. A result of zero rejects every connchip
containing the seed. A result of one supplies a stored chip. -/
def connChipSeedSpec (w : ℕ) : Spec ConnChipSeedIn where
  pre := fun x args => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (work : ℕ) (emAP : ℕ) (out : ℕ) (pairOut : ℕ) (oldPtr : ℕ) (oldLen : ℕ),
    ⌜args = [x.enum.L.descP, iP, x.enum.I.length, xP, x.enum.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
        emP, outP, posP, x.enum.s, x.enum.kB, x.enum.r, x.enum.p, work, x.W, emAP, out, pairOut, x.enum.S.numEdges] ∧ x.enum.toRec.Ok w ∧ x.enum.I = [x.seed] ∧ x.enum.X = [] ∧ x.enum.p = 3 ∧
      x.enum.kB + 1 ≤ x.enum.s ∧ x.enum.S.toHGraph.IsUnbreakable x.enum.s (x.enum.kB + 1) ∧
      chipTreeMaxNodes x.enum.s (x.enum.kB + 1) ≤ x.B ∧
      connChipWorkWidth x.enum.s (x.enum.kB + 1) x.enum.r (3 * (x.enum.s + 1) ^ x.enum.r) x.B ≤ x.W ∧
      work + 24 * x.W * chipTreeMaxNodes (x.enum.s + 1) (x.enum.kB + 1) + 2 < 2 ^ w ∧
      x.pairDst.length = 2 ∧ outP + x.enum.orest.length < 2 ^ w ∧
      iP + (x.enum.I.length + x.enum.irest.length) < 2 ^ w ∧ xP + (x.enum.X.length + x.enum.xrest.length) < 2 ^ w ∧
      vOutP + x.enum.vOut.length < 2 ^ w ∧ bdOutP + x.enum.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧
      cntP + (x.enum.s + 1 + 1) < 2 ^ w ∧ qP + (x.enum.p * (x.enum.s + 1) ^ x.enum.r + 1) < 2 ^ w⌝ *
    hgAssn x.enum.L x.enum.S * Assn.list emP (List.replicate x.enum.S.capE 0) *
    Assn.list iP (x.enum.I ++ x.enum.irest) * Assn.list xP (x.enum.X ++ x.enum.xrest) *
    Assn.list vOutP x.enum.vOut * Assn.list bdOutP x.enum.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP x.enum.cb * Assn.list cntP (List.replicate (x.enum.s + 1 + 1) 0) * Assn.list mP x.enum.mb *
    Assn.list qP x.enum.qb * Assn.list outP x.enum.orest * (posP ↦ z) *
    Assn.tank work (24 * x.W * chipTreeMaxNodes (x.enum.s + 1) (x.enum.kB + 1)) *
    Assn.list emAP (List.replicate x.enum.S.capE 0) * (out ↦ oldPtr) * (out + 1 ↦ oldLen) *
    Assn.list pairOut x.pairDst
  post x args result := ⨆ (emAP : ℕ) (emP : ℕ) (cntP : ℕ) (out : ℕ) (ptr : ℕ) (C : List ℕ),
    ⌜args[21]! = emAP ∧ args[12]! = emP ∧ args[9]! = cntP ∧ args[22]! = out ∧ (result = 0 ∨ result = 1) ∧
      (result = 0 → ∀ D, x.seed ∈ D →
        ¬ x.enum.S.toHGraph.IsConnChip x.enum.s (x.enum.kB + 1) D) ∧
      (result = 1 → C.Nodup ∧ C.length ≤ 3 * (x.enum.s + 1) ^ x.enum.r ∧
        C.toFinset ⊆ x.enum.S.toHGraph.edges ∧ 2 ≤ C.length ∧
        2 ≤ (x.enum.S.toHGraph.compl C.toFinset).card ∧
        x.enum.S.toHGraph.IsDoublyWellLinked C.toFinset ∧
        x.enum.S.toHGraph.lam C.toFinset ≤ max x.enum.kB x.enum.r)⌝ *
    hgAssn x.enum.L x.enum.S *
    Assn.list emAP (List.replicate x.enum.S.capE 0) *
    Assn.list emP (List.replicate x.enum.S.capE 0) *
    Assn.list cntP (List.replicate (x.enum.s + 1 + 1) 0) *
    (out ↦ ptr) * (out + 1 ↦ C.length) * Assn.list ptr C

/-- The enumerator cost and the maximum encoded candidate size pay for both
branches of the seed-edge search. -/
def connChipSeedCost (x : ConnChipSeedIn) : ℕ :=
  30000 * lcChipBound x.enum.I.length x.enum.X.length x.enum.s x.enum.kB x.enum.r x.enum.p +
  2003000 * x.enum.s ^ (14 * (x.enum.kB + 1 + x.enum.r)) *
    (chipTreeMaxNodes (x.enum.s + 1) (x.enum.kB + 1) *
      (3 * (x.enum.s + 1) ^ x.enum.r + 1) + 1) + 1000

end MinorDecomp
