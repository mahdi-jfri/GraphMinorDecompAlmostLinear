/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostEdgesA
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Handle Skeleton Edges 4–11 (`BandAlgoLetterHandleRunHostEdgesC`)

Two 2-call procedures completing the 12 edge-subdivision lists of `handleBandSkelDet`:
1. `lhRunHostEdges47`: populates edges `4..7` (`sY1, sG3, sY2, sG4`) via 2 calls to
   `lhRunHostEdgePairIdx`.
2. `lhRunHostEdges811`: populates edges `8..11` (`sR1, sL1, sR2, sL2`) and writes the closing CSR
   offset `mem[pOffs + 12] := pos` via 2 calls to `lhRunHostSidePairIdx`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunHostEdges47` (edges `4..7`) -/

/-- Input record for `lhRunHostEdges47`. -/
structure LhRunHostEdges47In where
  inYA : List ℕ
  inYB : List ℕ
  XbA : List ℕ
  YbA : List ℕ
  YbB : List ℕ
  w3Nds : List ℕ
  w4Nds : List ℕ
  idxs : List ℕ
  corners : List ℕ
  prefEdges : List (List ℕ)
  mF : ℕ
  pInYA : ℕ
  pInYB : ℕ
  pXbA : ℕ
  pYbA : ℕ
  pYbB : ℕ
  pW3N : ℕ
  pW4N : ℕ
  pIdxs : ℕ
  pCorners : ℕ
  pFlat : ℕ
  pOffs : ℕ

/-- The 8-edge list `prefEdges ++ [sY1, sG3, sY2, sG4]`. -/
def lhRunHostEdges47Out (x : LhRunHostEdges47In) : List (List ℕ) :=
  let inner (l : List ℕ) (i j : ℕ) : List ℕ := (l.drop (i + 1)).take (j - i - 1)
  x.prefEdges ++
  [inner x.inYA (x.idxs.getD 4 0) (x.idxs.getD 5 0),
   lcHostSide x.YbA (x.corners.getD 5 0) x.w3Nds x.YbB (x.corners.getD 6 0),
   inner x.inYB (x.idxs.getD 6 0) (x.idxs.getD 7 0),
   lcHostSide x.YbB (x.corners.getD 7 0) x.w4Nds x.XbA (x.corners.getD 0 0)]

/-- Populate edges `4..7` via 2 calls to `lhRunHostEdgePairIdx`. -/
wram_def lhRunHostEdges47 (edgePairIdx : ℕ)
    (pInYA, pInYB, pXbA, lXbA, pYbA, lYbA, pYbB, lYbB, pW3N, lW3N, pW4N, lW4N,
     pIdxs, pCorners, pFlat, pOffs, pos) {
  pos := edgePairIdx(pInYA, pYbA, lYbA, pW3N, lW3N, pYbB, lYbB, pIdxs, 4, pCorners, 5, 6, pFlat, pOffs, 4, pos)
  pos := edgePairIdx(pInYB, pYbB, lYbB, pW4N, lW4N, pXbA, lXbA, pIdxs, 6, pCorners, 7, 0, pFlat, pOffs, 6, pos)
  return pos
}

/-- Preconditions for `lhRunHostEdges47`. -/
def LhRunHostEdges47In.Ok (x : LhRunHostEdges47In) : Prop :=
  x.prefEdges.length = 4 ∧ x.idxs.length = 8 ∧ x.corners.length = 8 ∧
  0 < x.w3Nds.length ∧ 0 < x.w4Nds.length ∧
  x.idxs.getD 4 0 < x.inYA.length ∧ x.idxs.getD 5 0 < x.inYA.length ∧
  x.idxs.getD 6 0 < x.inYB.length ∧ x.idxs.getD 7 0 < x.inYB.length ∧
  x.YbA.idxOf (x.corners.getD 5 0) < x.YbA.length ∧
  x.YbA.idxOf (x.w3Nds.getLastD 0) < x.YbA.length ∧
  x.YbB.idxOf (x.w3Nds.getD 0 0) < x.YbB.length ∧
  x.YbB.idxOf (x.corners.getD 6 0) < x.YbB.length ∧
  x.YbB.idxOf (x.corners.getD 7 0) < x.YbB.length ∧
  x.YbB.idxOf (x.w4Nds.getLastD 0) < x.YbB.length ∧
  x.XbA.idxOf (x.w4Nds.getD 0 0) < x.XbA.length ∧
  x.XbA.idxOf (x.corners.getD 0 0) < x.XbA.length ∧
  x.inYA.length + x.inYB.length + x.XbA.length + x.YbA.length + 2 * x.YbB.length +
    x.w3Nds.length + x.w4Nds.length ≤ x.mF

/-- Linear cost of `lhRunHostEdges47`. -/
def lhRunHostEdges47Cost (x : LhRunHostEdges47In) : ℕ :=
  60 * (x.inYA.length + x.inYB.length) +
  450 * (x.XbA.length + x.YbA.length + 2 * x.YbB.length) +
  160 * (x.w3Nds.length + x.w4Nds.length) + 1800

/-- Specification of `lhRunHostEdges47`. -/
def lhRunHostEdges47Spec (w : ℕ) : Spec LhRunHostEdges47In where
  pre := fun x args =>
    ⌜args = [x.pInYA, x.pInYB, x.pXbA, x.XbA.length, x.pYbA, x.YbA.length, x.pYbB, x.YbB.length,
        x.pW3N, x.w3Nds.length, x.pW4N, x.w4Nds.length,
        x.pIdxs, x.pCorners, x.pFlat, x.pOffs, x.prefEdges.flatten.length] ∧
      x.Ok ∧
      x.pInYA + x.inYA.length < 2 ^ w ∧ x.pInYB + x.inYB.length < 2 ^ w ∧
      x.pXbA + x.XbA.length < 2 ^ w ∧ x.pYbA + x.YbA.length < 2 ^ w ∧
      x.pYbB + x.YbB.length < 2 ^ w ∧
      x.pW3N + x.w3Nds.length < 2 ^ w ∧ x.pW4N + x.w4Nds.length < 2 ^ w ∧
      x.pIdxs + 8 < 2 ^ w ∧ x.pCorners + 8 < 2 ^ w ∧
      x.pFlat + x.prefEdges.flatten.length + x.mF < 2 ^ w ∧
      x.pOffs + 13 < 2 ^ w ∧ 13 < 2 ^ w⌝ *
    Assn.list x.pInYA x.inYA * Assn.list x.pInYB x.inYB *
    Assn.list x.pXbA x.XbA * Assn.list x.pYbA x.YbA * Assn.list x.pYbB x.YbB *
    Assn.list x.pW3N x.w3Nds * Assn.list x.pW4N x.w4Nds *
    Assn.list x.pIdxs x.idxs * Assn.list x.pCorners x.corners *
    Assn.list x.pFlat (x.prefEdges.flatten ++ List.replicate x.mF 0) *
    Assn.list x.pOffs (lcOffsPref x.prefEdges ++ List.replicate 9 0)
  post := fun x args ret =>
    let out := lhRunHostEdges47Out x
    let added := out.flatten.length - x.prefEdges.flatten.length
    ⌜args = [x.pInYA, x.pInYB, x.pXbA, x.XbA.length, x.pYbA, x.YbA.length, x.pYbB, x.YbB.length,
        x.pW3N, x.w3Nds.length, x.pW4N, x.w4Nds.length,
        x.pIdxs, x.pCorners, x.pFlat, x.pOffs, x.prefEdges.flatten.length] ∧
      ret = out.flatten.length⌝ *
    Assn.list x.pInYA x.inYA * Assn.list x.pInYB x.inYB *
    Assn.list x.pXbA x.XbA * Assn.list x.pYbA x.YbA * Assn.list x.pYbB x.YbB *
    Assn.list x.pW3N x.w3Nds * Assn.list x.pW4N x.w4Nds *
    Assn.list x.pIdxs x.idxs * Assn.list x.pCorners x.corners *
    Assn.list x.pFlat (out.flatten ++ List.replicate (x.mF - added) 0) *
    Assn.list x.pOffs (lcOffsPref out ++ List.replicate 5 0)

/-! ## 2. `lhRunHostEdges811` (edges `8..11` + closing CSR offset) -/

/-- Input record for `lhRunHostEdges811`. -/
structure LhRunHostEdges811In where
  XbA : List ℕ
  XbB : List ℕ
  YbA : List ℕ
  YbB : List ℕ
  sa2Nds : List ℕ
  sa1Nds : List ℕ
  sb2Nds : List ℕ
  sb1Nds : List ℕ
  corners : List ℕ
  prefEdges : List (List ℕ)
  mF : ℕ
  pXbA : ℕ
  pXbB : ℕ
  pYbA : ℕ
  pYbB : ℕ
  pSA2N : ℕ
  pSA1N : ℕ
  pSB2N : ℕ
  pSB1N : ℕ
  pCorners : ℕ
  pFlat : ℕ
  pOffs : ℕ

/-- The complete 12-edge list `prefEdges ++ [sR1, sL1, sR2, sL2]`. -/
def lhRunHostEdges811Out (x : LhRunHostEdges811In) : List (List ℕ) :=
  x.prefEdges ++
  [lcHostSide x.XbA (x.corners.getD 1 0) x.sa2Nds x.YbA (x.corners.getD 4 0),
   lcHostSide x.YbA (x.corners.getD 5 0) x.sa1Nds x.XbA (x.corners.getD 0 0),
   lcHostSide x.XbB (x.corners.getD 3 0) x.sb2Nds x.YbB (x.corners.getD 6 0),
   lcHostSide x.YbB (x.corners.getD 7 0) x.sb1Nds x.XbB (x.corners.getD 2 0)]

/-- Populate edges `8..11` and `mem[pOffs + 12] := pos` via 2 calls to `lhRunHostSidePairIdx`. -/
wram_def lhRunHostEdges811 (sidePairIdx : ℕ)
    (pXbA, lXbA, pXbB, lXbB, pYbA, lYbA, pYbB, lYbB,
     pSA2N, lSA2N, pSA1N, lSA1N, pSB2N, lSB2N, pSB1N, lSB1N,
     pCorners, pFlat, pOffs, pos) {
  pos := sidePairIdx(pXbA, lXbA, pYbA, lYbA, pSA2N, lSA2N, pSA1N, lSA1N, pCorners, 1, 4, 5, 0, pFlat, pOffs, 8, pos)
  pos := sidePairIdx(pXbB, lXbB, pYbB, lYbB, pSB2N, lSB2N, pSB1N, lSB1N, pCorners, 3, 6, 7, 2, pFlat, pOffs, 10, pos)
  mem[pOffs + 12] := pos
  return pos
}

/-- Preconditions for `lhRunHostEdges811`. -/
def LhRunHostEdges811In.Ok (x : LhRunHostEdges811In) : Prop :=
  x.prefEdges.length = 8 ∧ x.corners.length = 8 ∧
  0 < x.sa2Nds.length ∧ 0 < x.sa1Nds.length ∧
  0 < x.sb2Nds.length ∧ 0 < x.sb1Nds.length ∧
  x.XbA.idxOf (x.corners.getD 1 0) < x.XbA.length ∧
  x.XbA.idxOf (x.sa2Nds.getLastD 0) < x.XbA.length ∧
  x.YbA.idxOf (x.sa2Nds.getD 0 0) < x.YbA.length ∧
  x.YbA.idxOf (x.corners.getD 4 0) < x.YbA.length ∧
  x.YbA.idxOf (x.corners.getD 5 0) < x.YbA.length ∧
  x.YbA.idxOf (x.sa1Nds.getLastD 0) < x.YbA.length ∧
  x.XbA.idxOf (x.sa1Nds.getD 0 0) < x.XbA.length ∧
  x.XbA.idxOf (x.corners.getD 0 0) < x.XbA.length ∧
  x.XbB.idxOf (x.corners.getD 3 0) < x.XbB.length ∧
  x.XbB.idxOf (x.sb2Nds.getLastD 0) < x.XbB.length ∧
  x.YbB.idxOf (x.sb2Nds.getD 0 0) < x.YbB.length ∧
  x.YbB.idxOf (x.corners.getD 6 0) < x.YbB.length ∧
  x.YbB.idxOf (x.corners.getD 7 0) < x.YbB.length ∧
  x.YbB.idxOf (x.sb1Nds.getLastD 0) < x.YbB.length ∧
  x.XbB.idxOf (x.sb1Nds.getD 0 0) < x.XbB.length ∧
  x.XbB.idxOf (x.corners.getD 2 0) < x.XbB.length ∧
  2 * x.XbA.length + 2 * x.XbB.length + 2 * x.YbA.length + 2 * x.YbB.length +
    x.sa2Nds.length + x.sa1Nds.length + x.sb2Nds.length + x.sb1Nds.length ≤ x.mF

/-- Linear cost of `lhRunHostEdges811`. -/
def lhRunHostEdges811Cost (x : LhRunHostEdges811In) : ℕ :=
  900 * (x.XbA.length + x.XbB.length + x.YbA.length + x.YbB.length) +
  160 * (x.sa2Nds.length + x.sa1Nds.length + x.sb2Nds.length + x.sb1Nds.length) + 2600

/-- Specification of `lhRunHostEdges811`. -/
def lhRunHostEdges811Spec (w : ℕ) : Spec LhRunHostEdges811In where
  pre := fun x args =>
    ⌜args = [x.pXbA, x.XbA.length, x.pXbB, x.XbB.length, x.pYbA, x.YbA.length, x.pYbB, x.YbB.length,
        x.pSA2N, x.sa2Nds.length, x.pSA1N, x.sa1Nds.length,
        x.pSB2N, x.sb2Nds.length, x.pSB1N, x.sb1Nds.length,
        x.pCorners, x.pFlat, x.pOffs, x.prefEdges.flatten.length] ∧
      x.Ok ∧
      x.pXbA + x.XbA.length < 2 ^ w ∧ x.pXbB + x.XbB.length < 2 ^ w ∧
      x.pYbA + x.YbA.length < 2 ^ w ∧ x.pYbB + x.YbB.length < 2 ^ w ∧
      x.pSA2N + x.sa2Nds.length < 2 ^ w ∧ x.pSA1N + x.sa1Nds.length < 2 ^ w ∧
      x.pSB2N + x.sb2Nds.length < 2 ^ w ∧ x.pSB1N + x.sb1Nds.length < 2 ^ w ∧
      x.pCorners + 8 < 2 ^ w ∧
      x.pFlat + x.prefEdges.flatten.length + x.mF < 2 ^ w ∧
      x.pOffs + 13 < 2 ^ w ∧ 13 < 2 ^ w⌝ *
    Assn.list x.pXbA x.XbA * Assn.list x.pXbB x.XbB *
    Assn.list x.pYbA x.YbA * Assn.list x.pYbB x.YbB *
    Assn.list x.pSA2N x.sa2Nds * Assn.list x.pSA1N x.sa1Nds *
    Assn.list x.pSB2N x.sb2Nds * Assn.list x.pSB1N x.sb1Nds *
    Assn.list x.pCorners x.corners *
    Assn.list x.pFlat (x.prefEdges.flatten ++ List.replicate x.mF 0) *
    Assn.list x.pOffs (lcOffsPref x.prefEdges ++ List.replicate 5 0)
  post := fun x args ret =>
    let all := lhRunHostEdges811Out x
    let added := all.flatten.length - x.prefEdges.flatten.length
    ⌜args = [x.pXbA, x.XbA.length, x.pXbB, x.XbB.length, x.pYbA, x.YbA.length, x.pYbB, x.YbB.length,
        x.pSA2N, x.sa2Nds.length, x.pSA1N, x.sa1Nds.length,
        x.pSB2N, x.sb2Nds.length, x.pSB1N, x.sb1Nds.length,
        x.pCorners, x.pFlat, x.pOffs, x.prefEdges.flatten.length] ∧
      ret = all.flatten.length⌝ *
    Assn.list x.pXbA x.XbA * Assn.list x.pXbB x.XbB *
    Assn.list x.pYbA x.YbA * Assn.list x.pYbB x.YbB *
    Assn.list x.pSA2N x.sa2Nds * Assn.list x.pSA1N x.sa1Nds *
    Assn.list x.pSB2N x.sb2Nds * Assn.list x.pSB1N x.sb1Nds *
    Assn.list x.pCorners x.corners *
    Assn.list x.pFlat (all.flatten ++ List.replicate (x.mF - added) 0) *
    Assn.list x.pOffs (csrListOffs all)

end

/-! ## 3. Proofs -/

private lemma sub_sub_pref {mF p0 d1 d2 : ℕ} :
    mF - d1 - ((p0 + d1 + d2) - (p0 + d1)) = mF - ((p0 + d1 + d2) - p0) := by wr_omega

private lemma edge_pair_len_le (l : List ℕ) (i j : ℕ)
    (b1 : List ℕ) (u : ℕ) (nds : List ℕ) (b2 : List ℕ) (v : ℕ) :
    ((l.drop (i + 1)).take (j - i - 1)).length + (lcHostSide b1 u nds b2 v).length ≤
      l.length + b1.length + nds.length + b2.length := by
  have h0 : ((l.drop (i + 1)).take (j - i - 1)).length ≤ l.length := by simp
  have h1 := lcHostSide_length_le b1 u nds b2 v
  have h2 := lcBankSeg_length_le b1 u (nds.getLastD 0)
  have h3 := lcBankSeg_length_le b2 (nds.getD 0 0) v
  wr_omega

private lemma side_pair_len_le (b1 b2 : List ℕ) (u1 : ℕ) (n1 : List ℕ) (v1 : ℕ)
    (u2 : ℕ) (n2 : List ℕ) (v2 : ℕ) :
    (lcHostSide b1 u1 n1 b2 v1).length + (lcHostSide b2 u2 n2 b1 v2).length ≤
      2 * b1.length + 2 * b2.length + n1.length + n2.length := by
  have h1 := lcHostSide_length_le b1 u1 n1 b2 v1
  have h2 := lcBankSeg_length_le b1 u1 (n1.getLastD 0)
  have h3 := lcBankSeg_length_le b2 (n1.getD 0 0) v1
  have h4 := lcHostSide_length_le b2 u2 n2 b1 v2
  have h5 := lcBankSeg_length_le b2 u2 (n2.getLastD 0)
  have h6 := lcBankSeg_length_le b1 (n2.getD 0 0) v2
  wr_omega

private lemma flat_bound_after {pFlat p0 d1 mF W : ℕ} (h1 : d1 ≤ mF)
    (h2 : pFlat + p0 + mF < W) : pFlat + (p0 + d1) + (mF - d1) < W := by wr_omega

attribute [local irreducible] lcHostSide

public section

theorem lhRunHostEdges47_meets {w : ℕ} {p : Program} {fn edgePairIdx : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostEdges47 edgePairIdx))
    (hEP : Meets w p edgePairIdx ((lhRunHostEdgePairIdxSpec w).withCost fun x _ =>
      lhRunHostEdgePairIdxCost x)) :
    Meets w p fn ((lhRunHostEdges47Spec w).withCost fun x _ => lhRunHostEdges47Cost x) := by
  sep_enter x with hOk hpYA hpYB hpXbA hpYbA hpYbB hpW3 hpW4 hpId hpCo hpFl hpOf hw13
  rcases hOk with ⟨hPL, hIdL, hCoL, hw3p, hw4p, hi4, hi5, hi6, hi7,
    hc5, hw3e, hw3s, hc6, hc7, hw4e, hw4s, hc0, hmF⟩
  dsimp only [lhRunHostEdges47Cost]
  let e4 := (x.inYA.drop (x.idxs.getD 4 0 + 1)).take (x.idxs.getD 5 0 - x.idxs.getD 4 0 - 1)
  let e5 := lcHostSide x.YbA (x.corners.getD 5 0) x.w3Nds x.YbB (x.corners.getD 6 0)
  let e6 := (x.inYB.drop (x.idxs.getD 6 0 + 1)).take (x.idxs.getD 7 0 - x.idxs.getD 6 0 - 1)
  let e7 := lcHostSide x.YbB (x.corners.getD 7 0) x.w4Nds x.XbA (x.corners.getD 0 0)
  have hl45 : e4.length + e5.length ≤ x.inYA.length + x.YbA.length + x.w3Nds.length + x.YbB.length :=
    edge_pair_len_le _ _ _ _ _ _ _ _
  have hl67 : e6.length + e7.length ≤ x.inYB.length + x.YbB.length + x.w4Nds.length + x.XbA.length :=
    edge_pair_len_le _ _ _ _ _ _ _ _
  let s1 := x.prefEdges ++ [e4, e5]
  have hs1L : s1.length = 6 := by simp [s1, hPL]
  have hs1F : s1.flatten.length = x.prefEdges.flatten.length + (e4.length + e5.length) := by
    simp [s1]
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hpId' : x.pIdxs + x.idxs.length < 2 ^ w := by wr_omega
  have hpCo' : x.pCorners + x.corners.length < 2 ^ w := by wr_omega
  have h45 : 4 + 1 < x.idxs.length := by wr_omega
  have h67 : 6 + 1 < x.idxs.length := by wr_omega
  have h5c : 5 < x.corners.length := by wr_omega
  have h6c : 6 < x.corners.length := by wr_omega
  have h7c : 7 < x.corners.length := by wr_omega
  have h0c : 0 < x.corners.length := by wr_omega
  have h2_9 : 2 ≤ 9 := by wr_omega
  have h2_7 : 2 ≤ 7 := by wr_omega
  have hCap1 : x.inYA.length + x.YbA.length + x.w3Nds.length + x.YbB.length ≤ x.mF := by wr_omega
  have hCap2 : x.inYB.length + x.YbB.length + x.w4Nds.length + x.XbA.length ≤
      x.mF - (e4.length + e5.length) := by wr_omega
  have hpO1 : x.pOffs + x.prefEdges.length + 9 < 2 ^ w := by wr_omega
  have hpO2 : x.pOffs + s1.length + 7 < 2 ^ w := by wr_omega
  have hpF2 : x.pFlat + s1.flatten.length + (x.mF - (e4.length + e5.length)) < 2 ^ w := by
    rw [hs1F]; exact flat_bound_after (le_trans hl45 hCap1) hpFl
  let in1 : LhRunHostEdgePairIdxIn :=
    ⟨x.inYA, x.YbA, x.w3Nds, x.YbB, x.idxs, x.corners, 4, 5, 6, x.prefEdges, x.mF, 9⟩
  have hin1L : 4 = in1.edges.length := hPL.symm
  -- expose index and bank bounds on in1.toPair
  have hin1_i0 : in1.toPair.i0 < in1.inBank.length := hi4
  have hin1_i1 : in1.toPair.i1 < in1.inBank.length := hi5
  have hin1_u : List.idxOf in1.toPair.u in1.bank1 < in1.bank1.length := hc5
  have hin1_v : List.idxOf in1.toPair.v in1.bank2 < in1.bank2.length := hc6
  sep_step from in1
  have ho1 : in1.toPair.outEdges = s1 := rfl
  have hr1 : x.mF - (s1.flatten.length - x.prefEdges.flatten.length) =
      x.mF - (e4.length + e5.length) := by rw [hs1F, Nat.add_sub_cancel_left]
  rw [ho1] at hpos ⊢; rw [hr1]
  let in2 : LhRunHostEdgePairIdxIn :=
    ⟨x.inYB, x.YbB, x.w4Nds, x.XbA, x.idxs, x.corners, 6, 7, 0,
     s1, x.mF - (e4.length + e5.length), 7⟩
  have hin2L : 6 = in2.edges.length := hs1L.symm
  -- expose index and bank bounds on in2.toPair
  have hin2_i0 : in2.toPair.i0 < in2.inBank.length := hi6
  have hin2_i1 : in2.toPair.i1 < in2.inBank.length := hi7
  have hin2_u : List.idxOf in2.toPair.u in2.bank1 < in2.bank1.length := hc7
  have hin2_v : List.idxOf in2.toPair.v in2.bank2 < in2.bank2.length := hc0
  sep_step from in2
  have ho2 : in2.toPair.outEdges = lhRunHostEdges47Out x := by
    simp [LhRunHostEdgePairIdxIn.toPair, LhRunHostEdgePairIn.outEdges, lhRunHostEdges47Out,
      in2, s1, e4, e5]
  have houtF : (lhRunHostEdges47Out x).flatten.length =
      x.prefEdges.flatten.length + (e4.length + e5.length) + (e6.length + e7.length) := by
    simp only [lhRunHostEdges47Out, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append, e4, e5, e6, e7, Nat.add_assoc]
  have hr2 : x.mF - (e4.length + e5.length) -
      ((lhRunHostEdges47Out x).flatten.length - s1.flatten.length) =
      x.mF - ((lhRunHostEdges47Out x).flatten.length - x.prefEdges.flatten.length) := by
    rw [hs1F, houtF]; exact sub_sub_pref
  rw [ho2] at hpos_1 ⊢; rw [hr2]
  dsimp only [lhRunHostEdgePairIdxCost, lhRunHostEdgePairCost, lhHostAppendInnerCost,
    lhHostAppendSideCost, lcWriteHostSideCost, in1, in2, LhRunHostEdgePairIdxIn.toPair]
  sep_run

theorem lhRunHostEdges811_meets {w : ℕ} {p : Program} {fn sidePairIdx : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostEdges811 sidePairIdx))
    (hSP : Meets w p sidePairIdx ((lhRunHostSidePairIdxSpec w).withCost fun x _ =>
      lhRunHostSidePairIdxCost x)) :
    Meets w p fn ((lhRunHostEdges811Spec w).withCost fun x _ => lhRunHostEdges811Cost x) := by
  sep_enter x with hOk hpXbA hpXbB hpYbA hpYbB hpSA2 hpSA1 hpSB2 hpSB1 hpCo hpFl hpOf hw13
  rcases hOk with ⟨hPL, hCoL, hsa2p, hsa1p, hsb2p, hsb1p,
    hc1, hsa2e, hsa2s, hc4, hc5, hsa1e, hsa1s, hc0,
    hc3, hsb2e, hsb2s, hc6, hc7, hsb1e, hsb1s, hc2, hmF⟩
  dsimp only [lhRunHostEdges811Cost]
  let e8 := lcHostSide x.XbA (x.corners.getD 1 0) x.sa2Nds x.YbA (x.corners.getD 4 0)
  let e9 := lcHostSide x.YbA (x.corners.getD 5 0) x.sa1Nds x.XbA (x.corners.getD 0 0)
  let e10 := lcHostSide x.XbB (x.corners.getD 3 0) x.sb2Nds x.YbB (x.corners.getD 6 0)
  let e11 := lcHostSide x.YbB (x.corners.getD 7 0) x.sb1Nds x.XbB (x.corners.getD 2 0)
  have hl109 : e8.length + e9.length ≤
      2 * x.XbA.length + 2 * x.YbA.length + x.sa2Nds.length + x.sa1Nds.length :=
    side_pair_len_le _ _ _ _ _ _ _ _
  have hl1011 : e10.length + e11.length ≤
      2 * x.XbB.length + 2 * x.YbB.length + x.sb2Nds.length + x.sb1Nds.length :=
    side_pair_len_le _ _ _ _ _ _ _ _
  let s1 := x.prefEdges ++ [e8, e9]
  have hs1L : s1.length = 10 := by simp [s1, hPL]
  have hs1F : s1.flatten.length = x.prefEdges.flatten.length + (e8.length + e9.length) := by
    simp [s1]
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hpCo' : x.pCorners + x.corners.length < 2 ^ w := by wr_omega
  have h0c : 0 < x.corners.length := by wr_omega
  have h1c : 1 < x.corners.length := by wr_omega
  have h2c : 2 < x.corners.length := by wr_omega
  have h3c : 3 < x.corners.length := by wr_omega
  have h4c : 4 < x.corners.length := by wr_omega
  have h5c : 5 < x.corners.length := by wr_omega
  have h6c : 6 < x.corners.length := by wr_omega
  have h7c : 7 < x.corners.length := by wr_omega
  have h2_5 : 2 ≤ 5 := by wr_omega
  have h2_3 : 2 ≤ 3 := by wr_omega
  have hCap1 : 2 * x.XbA.length + 2 * x.YbA.length + x.sa2Nds.length + x.sa1Nds.length ≤ x.mF := by
    wr_omega
  have hCap2 : 2 * x.XbB.length + 2 * x.YbB.length + x.sb2Nds.length + x.sb1Nds.length ≤
      x.mF - (e8.length + e9.length) := by wr_omega
  have hpO1 : x.pOffs + x.prefEdges.length + 5 < 2 ^ w := by wr_omega
  have hpO2 : x.pOffs + s1.length + 3 < 2 ^ w := by wr_omega
  have hpF2 : x.pFlat + s1.flatten.length + (x.mF - (e8.length + e9.length)) < 2 ^ w := by
    rw [hs1F]; exact flat_bound_after (le_trans hl109 hCap1) hpFl
  let in1 : LhRunHostSidePairIdxIn :=
    ⟨x.XbA, x.YbA, x.sa2Nds, x.sa1Nds, x.corners, 1, 4, 5, 0, x.prefEdges, x.mF, 5⟩
  have hin1L : 8 = in1.edges.length := hPL.symm
  -- expose bank bounds on in1.toPair
  have hin1_u1 : List.idxOf in1.toPair.u1 in1.bank1 < in1.bank1.length := hc1
  have hin1_v1 : List.idxOf in1.toPair.v1 in1.bank2 < in1.bank2.length := hc4
  have hin1_u2 : List.idxOf in1.toPair.u2 in1.bank2 < in1.bank2.length := hc5
  have hin1_v2 : List.idxOf in1.toPair.v2 in1.bank1 < in1.bank1.length := hc0
  sep_step from in1
  have ho1 : in1.toPair.outEdges = s1 := rfl
  have hr1 : x.mF - (s1.flatten.length - x.prefEdges.flatten.length) =
      x.mF - (e8.length + e9.length) := by rw [hs1F, Nat.add_sub_cancel_left]
  rw [ho1] at hpos ⊢; rw [hr1]
  let in2 : LhRunHostSidePairIdxIn :=
    ⟨x.XbB, x.YbB, x.sb2Nds, x.sb1Nds, x.corners, 3, 6, 7, 2,
     s1, x.mF - (e8.length + e9.length), 3⟩
  have hin2L : 10 = in2.edges.length := hs1L.symm
  -- expose bank bounds on in2.toPair
  have hin2_u1 : List.idxOf in2.toPair.u1 in2.bank1 < in2.bank1.length := hc3
  have hin2_v1 : List.idxOf in2.toPair.v1 in2.bank2 < in2.bank2.length := hc6
  have hin2_u2 : List.idxOf in2.toPair.u2 in2.bank2 < in2.bank2.length := hc7
  have hin2_v2 : List.idxOf in2.toPair.v2 in2.bank1 < in2.bank1.length := hc2
  sep_step from in2
  have ho2 : in2.toPair.outEdges = lhRunHostEdges811Out x := by
    simp [LhRunHostSidePairIdxIn.toPair, LhRunHostSidePairIn.outEdges, lhRunHostEdges811Out,
      in2, s1, e8, e9]
  have hallL : (lhRunHostEdges811Out x).length = 12 := by simp [lhRunHostEdges811Out, hPL]
  have houtF : (lhRunHostEdges811Out x).flatten.length =
      x.prefEdges.flatten.length + (e8.length + e9.length) + (e10.length + e11.length) := by
    simp only [lhRunHostEdges811Out, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append, e8, e9, e10, e11, Nat.add_assoc]
  have hr2 : x.mF - (e8.length + e9.length) -
      ((lhRunHostEdges811Out x).flatten.length - s1.flatten.length) =
      x.mF - ((lhRunHostEdges811Out x).flatten.length - x.prefEdges.flatten.length) := by
    rw [hs1F, houtF]; exact sub_sub_pref
  rw [ho2] at hpos_1 ⊢; rw [hr2]
  have hOPL : (lcOffsPref (lhRunHostEdges811Out x)).length = 12 := by
    rw [lcOffsPref_length, hallL]
  have hOff13 : (lcOffsPref (lhRunHostEdges811Out x) ++ List.replicate (in2.mO - 2) 0).length = 13 := by
    simp [in2, hOPL]
  have hmO1 : in2.mO - 2 = 1 := rfl
  rw [hmO1]
  sep_step
  rw [glue_set_after (lcOffsPref (lhRunHostEdges811Out x)) pos_1 (by decide) hOPL.symm,
    show (1 : ℕ) - 1 = 0 by rfl, List.replicate_zero, List.append_nil, hpos_1,
    ← csrListOffs_eq_lcOffsPref]
  dsimp only [lhRunHostSidePairIdxCost, lhRunHostSidePairCost, lhHostAppendSideCost,
    lcWriteHostSideCost, in1, in2, LhRunHostSidePairIdxIn.toPair]
  sep_run

end

end MinorDecomp
