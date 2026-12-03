/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostEdgesB
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostEdgesC
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Stage (e) Handle Host Skeleton Edge Driver (`BandAlgoLetterHandleRunHostSkelEdges`)

Three-call procedure `lhRunHostSkelEdges` composing `lhRunHostEdges03`, `lhRunHostEdges47`, and
`lhRunHostEdges811` to write the 12 edge-subdivision lists of `handleBandSkelDet` into CSR
buffers `(pOffs, pFlat)` from descriptors `pRcAD`, `pRcBD`, `pSpD`, and tables `pIdxs`,
`pCorners`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-- Input record for `lhRunHostSkelEdges`. -/
structure LhRunHostSkelEdgesIn where
  rcAD : List ℕ
  rcBD : List ℕ
  spD : List ℕ
  chD : List ℕ
  inXA : List ℕ
  inXB : List ℕ
  inYA : List ℕ
  inYB : List ℕ
  XbA : List ℕ
  XbB : List ℕ
  YbA : List ℕ
  YbB : List ℕ
  w1Nds : List ℕ
  w2Nds : List ℕ
  w3Nds : List ℕ
  w4Nds : List ℕ
  sa1Nds : List ℕ
  sa2Nds : List ℕ
  sb1Nds : List ℕ
  sb2Nds : List ℕ
  idxs : List ℕ
  corners : List ℕ
  capFlat : ℕ
  pRcAD : ℕ
  pRcBD : ℕ
  pSpD : ℕ
  pChD : ℕ
  pInXA : ℕ
  pInXB : ℕ
  pInYA : ℕ
  pInYB : ℕ
  pXbA : ℕ
  pXbB : ℕ
  pYbA : ℕ
  pYbB : ℕ
  pW1N : ℕ
  pW2N : ℕ
  pW3N : ℕ
  pW4N : ℕ
  pSA1N : ℕ
  pSA2N : ℕ
  pSB1N : ℕ
  pSB2N : ℕ
  pIdxs : ℕ
  pCorners : ℕ
  pFlat : ℕ
  pOffs : ℕ

/-- The 12 edge-subdivision lists produced by `lhRunHostSkelEdges`. -/
def LhRunHostSkelEdgesIn.edges (x : LhRunHostSkelEdgesIn) : List (List ℕ) :=
  let inner (l : List ℕ) (i j : ℕ) : List ℕ := (l.drop (i + 1)).take (j - i - 1)
  let c0 := x.corners.getD 0 0; let c1 := x.corners.getD 1 0
  let c2 := x.corners.getD 2 0; let c3 := x.corners.getD 3 0
  let c4 := x.corners.getD 4 0; let c5 := x.corners.getD 5 0
  let c6 := x.corners.getD 6 0; let c7 := x.corners.getD 7 0
  [inner x.inXA (x.idxs.getD 0 0) (x.idxs.getD 1 0),
   lcHostSide x.XbA c1 x.w1Nds x.XbB c2,
   inner x.inXB (x.idxs.getD 2 0) (x.idxs.getD 3 0),
   lcHostSide x.XbB c3 x.w2Nds x.YbA c4,
   inner x.inYA (x.idxs.getD 4 0) (x.idxs.getD 5 0),
   lcHostSide x.YbA c5 x.w3Nds x.YbB c6,
   inner x.inYB (x.idxs.getD 6 0) (x.idxs.getD 7 0),
   lcHostSide x.YbB c7 x.w4Nds x.XbA c0,
   lcHostSide x.XbA c1 x.sa2Nds x.YbA c4,
   lcHostSide x.YbA c5 x.sa1Nds x.XbA c0,
   lcHostSide x.XbB c3 x.sb2Nds x.YbB c6,
   lcHostSide x.YbB c7 x.sb1Nds x.XbB c2]

/-- Descriptor agreement for `lhRunHostSkelEdges`. -/
def LhRunHostSkelEdgesIn.DescOk (x : LhRunHostSkelEdgesIn) : Prop :=
  x.rcAD.length = 38 ∧ x.rcBD.length = 38 ∧ x.spD.length = 66 ∧ x.chD.length = 48 ∧
  x.rcAD.getD 34 0 = x.pInXA ∧ x.rcAD.getD 36 0 = x.pInYA ∧
  x.rcBD.getD 34 0 = x.pInXB ∧ x.rcBD.getD 36 0 = x.pInYB ∧
  x.spD.getD 0 0 = x.XbA.length ∧ x.spD.getD 1 0 = x.YbA.length ∧
  x.spD.getD 3 0 = x.XbB.length ∧ x.spD.getD 4 0 = x.YbB.length ∧
  x.spD.getD 23 0 = x.pChD ∧
  x.spD.getD 24 0 = x.pXbA ∧ x.spD.getD 25 0 = x.pYbA ∧
  x.spD.getD 27 0 = x.pXbB ∧ x.spD.getD 28 0 = x.pYbB ∧
  x.chD.getD 3 0 = x.w1Nds.length ∧ x.chD.getD 5 0 = x.pW1N ∧
  x.chD.getD 9 0 = x.w2Nds.length ∧ x.chD.getD 11 0 = x.pW2N ∧
  x.chD.getD 15 0 = x.w3Nds.length ∧ x.chD.getD 17 0 = x.pW3N ∧
  x.chD.getD 21 0 = x.w4Nds.length ∧ x.chD.getD 23 0 = x.pW4N ∧
  x.chD.getD 27 0 = x.sa1Nds.length ∧ x.chD.getD 29 0 = x.pSA1N ∧
  x.chD.getD 33 0 = x.sa2Nds.length ∧ x.chD.getD 35 0 = x.pSA2N ∧
  x.chD.getD 39 0 = x.sb1Nds.length ∧ x.chD.getD 41 0 = x.pSB1N ∧
  x.chD.getD 45 0 = x.sb2Nds.length ∧ x.chD.getD 47 0 = x.pSB2N

/-- Mathematical preconditions for `lhRunHostSkelEdges`. -/
def LhRunHostSkelEdgesIn.Ok (x : LhRunHostSkelEdgesIn) : Prop :=
  x.idxs.length = 8 ∧ x.corners.length = 8 ∧
  0 < x.w1Nds.length ∧ 0 < x.w2Nds.length ∧ 0 < x.w3Nds.length ∧ 0 < x.w4Nds.length ∧
  0 < x.sa1Nds.length ∧ 0 < x.sa2Nds.length ∧ 0 < x.sb1Nds.length ∧ 0 < x.sb2Nds.length ∧
  x.idxs.getD 0 0 < x.inXA.length ∧ x.idxs.getD 1 0 < x.inXA.length ∧
  x.idxs.getD 2 0 < x.inXB.length ∧ x.idxs.getD 3 0 < x.inXB.length ∧
  x.idxs.getD 4 0 < x.inYA.length ∧ x.idxs.getD 5 0 < x.inYA.length ∧
  x.idxs.getD 6 0 < x.inYB.length ∧ x.idxs.getD 7 0 < x.inYB.length ∧
  x.XbA.idxOf (x.corners.getD 0 0) < x.XbA.length ∧
  x.XbA.idxOf (x.corners.getD 1 0) < x.XbA.length ∧
  x.XbB.idxOf (x.corners.getD 2 0) < x.XbB.length ∧
  x.XbB.idxOf (x.corners.getD 3 0) < x.XbB.length ∧
  x.YbA.idxOf (x.corners.getD 4 0) < x.YbA.length ∧
  x.YbA.idxOf (x.corners.getD 5 0) < x.YbA.length ∧
  x.YbB.idxOf (x.corners.getD 6 0) < x.YbB.length ∧
  x.YbB.idxOf (x.corners.getD 7 0) < x.YbB.length ∧
  x.XbA.idxOf (x.w1Nds.getLastD 0) < x.XbA.length ∧
  x.XbB.idxOf (x.w1Nds.getD 0 0) < x.XbB.length ∧
  x.XbB.idxOf (x.w2Nds.getLastD 0) < x.XbB.length ∧
  x.YbA.idxOf (x.w2Nds.getD 0 0) < x.YbA.length ∧
  x.YbA.idxOf (x.w3Nds.getLastD 0) < x.YbA.length ∧
  x.YbB.idxOf (x.w3Nds.getD 0 0) < x.YbB.length ∧
  x.YbB.idxOf (x.w4Nds.getLastD 0) < x.YbB.length ∧
  x.XbA.idxOf (x.w4Nds.getD 0 0) < x.XbA.length ∧
  x.XbA.idxOf (x.sa2Nds.getLastD 0) < x.XbA.length ∧
  x.YbA.idxOf (x.sa2Nds.getD 0 0) < x.YbA.length ∧
  x.YbA.idxOf (x.sa1Nds.getLastD 0) < x.YbA.length ∧
  x.XbA.idxOf (x.sa1Nds.getD 0 0) < x.XbA.length ∧
  x.XbB.idxOf (x.sb2Nds.getLastD 0) < x.XbB.length ∧
  x.YbB.idxOf (x.sb2Nds.getD 0 0) < x.YbB.length ∧
  x.YbB.idxOf (x.sb1Nds.getLastD 0) < x.YbB.length ∧
  x.XbB.idxOf (x.sb1Nds.getD 0 0) < x.XbB.length ∧
  x.inXA.length + x.inXB.length + x.inYA.length + x.inYB.length +
    4 * (x.XbA.length + x.XbB.length + x.YbA.length + x.YbB.length) +
    x.w1Nds.length + x.w2Nds.length + x.w3Nds.length + x.w4Nds.length +
    x.sa1Nds.length + x.sa2Nds.length + x.sb1Nds.length + x.sb2Nds.length ≤ x.capFlat

/-- Pointer-fit conditions for `lhRunHostSkelEdges`. -/
def LhRunHostSkelEdgesIn.Fits (x : LhRunHostSkelEdgesIn) (w : ℕ) : Prop :=
  x.pRcAD + 38 < 2 ^ w ∧ x.pRcBD + 38 < 2 ^ w ∧
  x.pSpD + 66 < 2 ^ w ∧ x.pChD + 48 < 2 ^ w ∧
  x.pInXA + x.inXA.length < 2 ^ w ∧ x.pInXB + x.inXB.length < 2 ^ w ∧
  x.pInYA + x.inYA.length < 2 ^ w ∧ x.pInYB + x.inYB.length < 2 ^ w ∧
  x.pXbA + x.XbA.length < 2 ^ w ∧ x.pXbB + x.XbB.length < 2 ^ w ∧
  x.pYbA + x.YbA.length < 2 ^ w ∧ x.pYbB + x.YbB.length < 2 ^ w ∧
  x.pW1N + x.w1Nds.length < 2 ^ w ∧ x.pW2N + x.w2Nds.length < 2 ^ w ∧
  x.pW3N + x.w3Nds.length < 2 ^ w ∧ x.pW4N + x.w4Nds.length < 2 ^ w ∧
  x.pSA1N + x.sa1Nds.length < 2 ^ w ∧ x.pSA2N + x.sa2Nds.length < 2 ^ w ∧
  x.pSB1N + x.sb1Nds.length < 2 ^ w ∧ x.pSB2N + x.sb2Nds.length < 2 ^ w ∧
  x.pIdxs + 8 < 2 ^ w ∧ x.pCorners + 8 < 2 ^ w ∧
  x.pFlat + x.capFlat < 2 ^ w ∧ x.pOffs + 13 < 2 ^ w ∧ 66 < 2 ^ w

/-- Build all 12 edge-subdivision lists into `(pOffs, pFlat)` via 3 calls. Returns
`edges.flatten.length`. -/
wram_def lhRunHostSkelEdges (edges03 edges47 edges811 : ℕ)
    (pRcAD, pRcBD, pSpD, pIdxs, pCorners, pFlat, pOffs) {
  lXbA := mem[pSpD + 0];  lYbA := mem[pSpD + 1]
  lXbB := mem[pSpD + 3];  lYbB := mem[pSpD + 4]
  pChD := mem[pSpD + 23]
  pXbA := mem[pSpD + 24]; pYbA := mem[pSpD + 25]
  pXbB := mem[pSpD + 27]; pYbB := mem[pSpD + 28]
  pInA := mem[pRcAD + 34]; pInB := mem[pRcBD + 34]
  l1 := mem[pChD + 3];  p1 := mem[pChD + 5]
  l2 := mem[pChD + 9];  p2 := mem[pChD + 11]
  pos := edges03(pInA, pInB, pXbA, lXbA, pXbB, lXbB, pYbA, lYbA,
    p1, l1, p2, l2, pIdxs, pCorners, pFlat, pOffs)
  pInA := mem[pRcAD + 36]; pInB := mem[pRcBD + 36]
  l1 := mem[pChD + 15]; p1 := mem[pChD + 17]
  l2 := mem[pChD + 21]; p2 := mem[pChD + 23]
  pos := edges47(pInA, pInB, pXbA, lXbA, pYbA, lYbA, pYbB, lYbB,
    p1, l1, p2, l2, pIdxs, pCorners, pFlat, pOffs, pos)
  l1 := mem[pChD + 33]; p1 := mem[pChD + 35]
  l2 := mem[pChD + 27]; p2 := mem[pChD + 29]
  l3 := mem[pChD + 45]; p3 := mem[pChD + 47]
  l4 := mem[pChD + 39]; p4 := mem[pChD + 41]
  pos := edges811(pXbA, lXbA, pXbB, lXbB, pYbA, lYbA, pYbB, lYbB,
    p1, l1, p2, l2, p3, l3, p4, l4, pCorners, pFlat, pOffs, pos)
  return pos
}

/-- Linear cost of `lhRunHostSkelEdges`. -/
def lhRunHostSkelEdgesCost (x : LhRunHostSkelEdgesIn) : ℕ :=
  60 * (x.inXA.length + x.inXB.length + x.inYA.length + x.inYB.length) +
  1800 * (x.XbA.length + x.XbB.length + x.YbA.length + x.YbB.length) +
  160 * (x.w1Nds.length + x.w2Nds.length + x.w3Nds.length + x.w4Nds.length +
    x.sa1Nds.length + x.sa2Nds.length + x.sb1Nds.length + x.sb2Nds.length) + 7000

/-- Shared read-only tables of `lhRunHostSkelEdges`. -/
def LhRunHostSkelEdgesIn.roTabs (x : LhRunHostSkelEdgesIn) : Assn :=
  Assn.list x.pRcAD x.rcAD * Assn.list x.pRcBD x.rcBD *
  Assn.list x.pSpD x.spD * Assn.list x.pChD x.chD *
  Assn.list x.pInXA x.inXA * Assn.list x.pInXB x.inXB *
  Assn.list x.pInYA x.inYA * Assn.list x.pInYB x.inYB *
  Assn.list x.pXbA x.XbA * Assn.list x.pXbB x.XbB *
  Assn.list x.pYbA x.YbA * Assn.list x.pYbB x.YbB *
  Assn.list x.pW1N x.w1Nds * Assn.list x.pW2N x.w2Nds *
  Assn.list x.pW3N x.w3Nds * Assn.list x.pW4N x.w4Nds *
  Assn.list x.pSA1N x.sa1Nds * Assn.list x.pSA2N x.sa2Nds *
  Assn.list x.pSB1N x.sb1Nds * Assn.list x.pSB2N x.sb2Nds

/-- Specification of `lhRunHostSkelEdges`. -/
def lhRunHostSkelEdgesSpec (w : ℕ) : Spec LhRunHostSkelEdgesIn where
  pre := fun x args =>
    ⌜args = [x.pRcAD, x.pRcBD, x.pSpD, x.pIdxs, x.pCorners, x.pFlat, x.pOffs] ∧
      x.DescOk ∧ x.Ok ∧ x.Fits w⌝ *
    x.roTabs *
    Assn.list x.pIdxs x.idxs * Assn.list x.pCorners x.corners *
    Assn.free x.pFlat x.capFlat * Assn.free x.pOffs 13
  post := fun x args ret =>
    ⌜args = [x.pRcAD, x.pRcBD, x.pSpD, x.pIdxs, x.pCorners, x.pFlat, x.pOffs] ∧
      ret = x.edges.flatten.length⌝ *
    x.roTabs *
    Assn.list x.pIdxs x.idxs * Assn.list x.pCorners x.corners *
    Assn.list x.pFlat (x.edges.flatten ++ List.replicate (x.capFlat - x.edges.flatten.length) 0) *
    Assn.list x.pOffs (csrListOffs x.edges)

end

private lemma edges03_len_le (x : LhRunHostEdges03In) :
    (lhRunHostEdges03List x).flatten.length ≤
      x.inXA.length + x.inXB.length + x.XbA.length + 2 * x.XbB.length + x.YbA.length +
        x.w1Nds.length + x.w2Nds.length := by
  simp only [lhRunHostEdges03List, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append]
  have h1 : ((x.inXA.drop (x.idxs.getD 0 0 + 1)).take
      (x.idxs.getD 1 0 - x.idxs.getD 0 0 - 1)).length ≤ x.inXA.length := by simp
  have h2 : ((x.inXB.drop (x.idxs.getD 2 0 + 1)).take
      (x.idxs.getD 3 0 - x.idxs.getD 2 0 - 1)).length ≤ x.inXB.length := by simp
  have h3 := lcHostSide_length_le x.XbA (x.corners.getD 1 0) x.w1Nds x.XbB (x.corners.getD 2 0)
  have h4 := lcBankSeg_length_le x.XbA (x.corners.getD 1 0) (x.w1Nds.getLastD 0)
  have h5 := lcBankSeg_length_le x.XbB (x.w1Nds.getD 0 0) (x.corners.getD 2 0)
  have h6 := lcHostSide_length_le x.XbB (x.corners.getD 3 0) x.w2Nds x.YbA (x.corners.getD 4 0)
  have h7 := lcBankSeg_length_le x.XbB (x.corners.getD 3 0) (x.w2Nds.getLastD 0)
  have h8 := lcBankSeg_length_le x.YbA (x.w2Nds.getD 0 0) (x.corners.getD 4 0)
  wr_omega

private lemma edges47_len_le (x : LhRunHostEdges47In) :
    (lhRunHostEdges47Out x).flatten.length - x.prefEdges.flatten.length ≤
      x.inYA.length + x.inYB.length + x.XbA.length + x.YbA.length + 2 * x.YbB.length +
        x.w3Nds.length + x.w4Nds.length := by
  simp only [lhRunHostEdges47Out, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.length_append, Nat.add_sub_cancel_left]
  have h1 : ((x.inYA.drop (x.idxs.getD 4 0 + 1)).take
      (x.idxs.getD 5 0 - x.idxs.getD 4 0 - 1)).length ≤ x.inYA.length := by simp
  have h2 : ((x.inYB.drop (x.idxs.getD 6 0 + 1)).take
      (x.idxs.getD 7 0 - x.idxs.getD 6 0 - 1)).length ≤ x.inYB.length := by simp
  have h3 := lcHostSide_length_le x.YbA (x.corners.getD 5 0) x.w3Nds x.YbB (x.corners.getD 6 0)
  have h4 := lcBankSeg_length_le x.YbA (x.corners.getD 5 0) (x.w3Nds.getLastD 0)
  have h5 := lcBankSeg_length_le x.YbB (x.w3Nds.getD 0 0) (x.corners.getD 6 0)
  have h6 := lcHostSide_length_le x.YbB (x.corners.getD 7 0) x.w4Nds x.XbA (x.corners.getD 0 0)
  have h7 := lcBankSeg_length_le x.YbB (x.corners.getD 7 0) (x.w4Nds.getLastD 0)
  have h8 := lcBankSeg_length_le x.XbA (x.w4Nds.getD 0 0) (x.corners.getD 0 0)
  wr_omega

private lemma sub_sub_eq_sub {cap a b c : ℕ} (ha : a ≤ b) (hb : b ≤ c) :
    cap - a - (b - a) - (c - b) = cap - c := by wr_omega

private lemma getElem_of_getD {l : List ℕ} {i v : ℕ} (hi : i < l.length) (h : l.getD i 0 = v) :
    l[i]'hi = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

public section

/-- Every `LhRunHostSkelEdgesIn` produces 12 edge-subdivision lists. -/
theorem lhRunHostSkelEdges_length (x : LhRunHostSkelEdgesIn) : x.edges.length = 12 := rfl

/-- Total flattened edge length of `LhRunHostSkelEdgesIn` is bounded by `capFlat` under `x.Ok`. -/
theorem lhRunHostSkelEdges_flatten_le_cap (x : LhRunHostSkelEdgesIn) (hOk : x.Ok) :
    x.edges.flatten.length ≤ x.capFlat := by
  rcases hOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCap⟩
  have h1 := lcHostSide_length_le x.XbA (x.corners.getD 1 0) x.w1Nds x.XbB (x.corners.getD 2 0)
  have h2 := lcBankSeg_length_le x.XbA (x.corners.getD 1 0) (x.w1Nds.getLastD 0)
  have h3 := lcBankSeg_length_le x.XbB (x.w1Nds.getD 0 0) (x.corners.getD 2 0)
  have h4 := lcHostSide_length_le x.XbB (x.corners.getD 3 0) x.w2Nds x.YbA (x.corners.getD 4 0)
  have h5 := lcBankSeg_length_le x.XbB (x.corners.getD 3 0) (x.w2Nds.getLastD 0)
  have h6 := lcBankSeg_length_le x.YbA (x.w2Nds.getD 0 0) (x.corners.getD 4 0)
  have h7 := lcHostSide_length_le x.YbA (x.corners.getD 5 0) x.w3Nds x.YbB (x.corners.getD 6 0)
  have h8 := lcBankSeg_length_le x.YbA (x.corners.getD 5 0) (x.w3Nds.getLastD 0)
  have h9 := lcBankSeg_length_le x.YbB (x.w3Nds.getD 0 0) (x.corners.getD 6 0)
  have h10 := lcHostSide_length_le x.YbB (x.corners.getD 7 0) x.w4Nds x.XbA (x.corners.getD 0 0)
  have h11 := lcBankSeg_length_le x.YbB (x.corners.getD 7 0) (x.w4Nds.getLastD 0)
  have h12 := lcBankSeg_length_le x.XbA (x.w4Nds.getD 0 0) (x.corners.getD 0 0)
  have h13 := lcHostSide_length_le x.XbA (x.corners.getD 1 0) x.sa2Nds x.YbA (x.corners.getD 4 0)
  have h14 := lcBankSeg_length_le x.XbA (x.corners.getD 1 0) (x.sa2Nds.getLastD 0)
  have h15 := lcBankSeg_length_le x.YbA (x.sa2Nds.getD 0 0) (x.corners.getD 4 0)
  have h16 := lcHostSide_length_le x.YbA (x.corners.getD 5 0) x.sa1Nds x.XbA (x.corners.getD 0 0)
  have h17 := lcBankSeg_length_le x.YbA (x.corners.getD 5 0) (x.sa1Nds.getLastD 0)
  have h18 := lcBankSeg_length_le x.XbA (x.sa1Nds.getD 0 0) (x.corners.getD 0 0)
  have h19 := lcHostSide_length_le x.XbB (x.corners.getD 3 0) x.sb2Nds x.YbB (x.corners.getD 6 0)
  have h20 := lcBankSeg_length_le x.XbB (x.corners.getD 3 0) (x.sb2Nds.getLastD 0)
  have h21 := lcBankSeg_length_le x.YbB (x.sb2Nds.getD 0 0) (x.corners.getD 6 0)
  have h22 := lcHostSide_length_le x.YbB (x.corners.getD 7 0) x.sb1Nds x.XbB (x.corners.getD 2 0)
  have h23 := lcBankSeg_length_le x.YbB (x.corners.getD 7 0) (x.sb1Nds.getLastD 0)
  have h24 := lcBankSeg_length_le x.XbB (x.sb1Nds.getD 0 0) (x.corners.getD 2 0)
  simp only [LhRunHostSkelEdgesIn.edges, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append]
  have hiA : ((x.inXA.drop (x.idxs.getD 0 0 + 1)).take
      (x.idxs.getD 1 0 - x.idxs.getD 0 0 - 1)).length ≤ x.inXA.length := by simp
  have hiB : ((x.inXB.drop (x.idxs.getD 2 0 + 1)).take
      (x.idxs.getD 3 0 - x.idxs.getD 2 0 - 1)).length ≤ x.inXB.length := by simp
  have hjA : ((x.inYA.drop (x.idxs.getD 4 0 + 1)).take
      (x.idxs.getD 5 0 - x.idxs.getD 4 0 - 1)).length ≤ x.inYA.length := by simp
  have hjB : ((x.inYB.drop (x.idxs.getD 6 0 + 1)).take
      (x.idxs.getD 7 0 - x.idxs.getD 6 0 - 1)).length ≤ x.inYB.length := by simp
  wr_omega

attribute [local irreducible] lcHostSide

set_option maxHeartbeats 600000 in
/-- Verification of `lhRunHostSkelEdges`. -/
theorem lhRunHostSkelEdges_meets {w : ℕ} {p : Program} {fn edges03 edges47 edges811 : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostSkelEdges edges03 edges47 edges811))
    (h03 : Meets w p edges03 ((lhRunHostEdges03Spec w).withCost fun x _ => lhRunHostEdges03Cost x))
    (h47 : Meets w p edges47 ((lhRunHostEdges47Spec w).withCost fun x _ => lhRunHostEdges47Cost x))
    (h811 : Meets w p edges811 ((lhRunHostEdges811Spec w).withCost fun x _ => lhRunHostEdges811Cost x)) :
    Meets w p fn ((lhRunHostSkelEdgesSpec w).withCost fun x _ => lhRunHostSkelEdgesCost x) := by
  sep_enter x with hDesc hOk hFits
  rcases hDesc with ⟨hRcAL, hRcBL, hSpL, hChL,
    hRcA34, hRcA36, hRcB34, hRcB36,
    hSp0, hSp1, hSp3, hSp4, hSp23, hSp24, hSp25, hSp27, hSp28,
    hCh3, hCh5, hCh9, hCh11, hCh15, hCh17, hCh21, hCh23,
    hCh27, hCh29, hCh33, hCh35, hCh39, hCh41, hCh45, hCh47⟩
  rcases hOk with ⟨hIdL, hCoL, hw1, hw2, hw3, hw4, hsa1, hsa2, hsb1, hsb2,
    hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
    hw1L, hw10, hw2L, hw20, hw3L, hw30, hw4L, hw40,
    hsa2L, hsa20, hsa1L, hsa10, hsb2L, hsb20, hsb1L, hsb10, hCap⟩
  rcases hFits with ⟨hpRcA, hpRcB, hpSp, hpCh, hpInXA, hpInXB, hpInYA, hpInYB,
    hpXbA, hpXbB, hpYbA, hpYbB, hpW1, hpW2, hpW3, hpW4, hpSA1, hpSA2, hpSB1, hpSB2,
    hpId, hpCo, hpFl, hpOf, hw66⟩
  dsimp only [LhRunHostSkelEdgesIn.roTabs, lhRunHostSkelEdgesCost]
  let in03 : LhRunHostEdges03In :=
    { inXA := x.inXA, inXB := x.inXB, XbA := x.XbA, XbB := x.XbB, YbA := x.YbA,
      w1Nds := x.w1Nds, w2Nds := x.w2Nds, idxs := x.idxs, corners := x.corners,
      capF := x.capFlat, pInXA := x.pInXA, pInXB := x.pInXB,
      pXbA := x.pXbA, pXbB := x.pXbB, pYbA := x.pYbA,
      pW1N := x.pW1N, pW2N := x.pW2N, pIdxs := x.pIdxs, pCorners := x.pCorners,
      pFlat := x.pFlat, pOffs := x.pOffs }
  let e03 := lhRunHostEdges03List in03
  have h03Len : e03.flatten.length ≤
      x.inXA.length + x.inXB.length + x.XbA.length + 2 * x.XbB.length + x.YbA.length +
        x.w1Nds.length + x.w2Nds.length := edges03_len_le in03
  let in47 : LhRunHostEdges47In :=
    { inYA := x.inYA, inYB := x.inYB, XbA := x.XbA, YbA := x.YbA, YbB := x.YbB,
      w3Nds := x.w3Nds, w4Nds := x.w4Nds, idxs := x.idxs, corners := x.corners,
      prefEdges := e03, mF := x.capFlat - e03.flatten.length,
      pInYA := x.pInYA, pInYB := x.pInYB, pXbA := x.pXbA, pYbA := x.pYbA, pYbB := x.pYbB,
      pW3N := x.pW3N, pW4N := x.pW4N, pIdxs := x.pIdxs, pCorners := x.pCorners,
      pFlat := x.pFlat, pOffs := x.pOffs }
  let e47 := lhRunHostEdges47Out in47
  have h47Len : e47.flatten.length - e03.flatten.length ≤
      x.inYA.length + x.inYB.length + x.XbA.length + x.YbA.length + 2 * x.YbB.length +
        x.w3Nds.length + x.w4Nds.length := edges47_len_le in47
  let in811 : LhRunHostEdges811In :=
    { XbA := x.XbA, XbB := x.XbB, YbA := x.YbA, YbB := x.YbB,
      sa2Nds := x.sa2Nds, sa1Nds := x.sa1Nds, sb2Nds := x.sb2Nds, sb1Nds := x.sb1Nds,
      corners := x.corners, prefEdges := e47,
      mF := x.capFlat - e03.flatten.length - (e47.flatten.length - e03.flatten.length),
      pXbA := x.pXbA, pXbB := x.pXbB, pYbA := x.pYbA, pYbB := x.pYbB,
      pSA2N := x.pSA2N, pSA1N := x.pSA1N, pSB2N := x.pSB2N, pSB1N := x.pSB1N,
      pCorners := x.pCorners, pFlat := x.pFlat, pOffs := x.pOffs }
  have h811Eq : lhRunHostEdges811Out in811 = x.edges := rfl
  have he03_le_e47 : e03.flatten.length ≤ e47.flatten.length := by
    simp [e47, lhRunHostEdges47Out, in47]
  have he47_le_all : e47.flatten.length ≤ x.edges.flatten.length := by
    rw [← h811Eq]; simp [lhRunHostEdges811Out, in811]
  have hw13 : 13 < 2 ^ w := by wr_omega
  have h03Ok : in03.Ok :=
    ⟨hIdL, hCoL, hw1, hw2, hi0, hi1, hi2, hi3, hc1, hw1L, hw10, hc2, hc3, hw2L, hw20, hc4,
      show x.inXA.length + x.inXB.length + x.XbA.length + 2 * x.XbB.length + x.YbA.length +
        x.w1Nds.length + x.w2Nds.length ≤ x.capFlat by wr_omega⟩
  have h47Ok : in47.Ok :=
    ⟨rfl, hIdL, hCoL, hw3, hw4, hi4, hi5, hi6, hi7, hc5, hw3L, hw30, hc6, hc7, hw4L, hw40, hc0,
      show x.inYA.length + x.inYB.length + x.XbA.length + x.YbA.length + 2 * x.YbB.length +
        x.w3Nds.length + x.w4Nds.length ≤ x.capFlat - e03.flatten.length by wr_omega⟩
  have h47Fl : in47.pFlat + in47.prefEdges.flatten.length + in47.mF < 2 ^ w :=
    show x.pFlat + e03.flatten.length + (x.capFlat - e03.flatten.length) < 2 ^ w by wr_omega
  have h811Ok : in811.Ok :=
    ⟨rfl, hCoL, hsa2, hsa1, hsb2, hsb1, hc1, hsa2L, hsa20, hc4, hc5, hsa1L, hsa10, hc0,
      hc3, hsb2L, hsb20, hc6, hc7, hsb1L, hsb10, hc2,
      show 2 * x.XbA.length + 2 * x.XbB.length + 2 * x.YbA.length + 2 * x.YbB.length +
        x.sa2Nds.length + x.sa1Nds.length + x.sb2Nds.length + x.sb1Nds.length ≤
        x.capFlat - e03.flatten.length - (e47.flatten.length - e03.flatten.length) by wr_omega⟩
  have h811Fl : in811.pFlat + in811.prefEdges.flatten.length + in811.mF < 2 ^ w :=
    show x.pFlat + e47.flatten.length +
      (x.capFlat - e03.flatten.length - (e47.flatten.length - e03.flatten.length)) < 2 ^ w by wr_omega
  have hmF_eq : in811.mF - (x.edges.flatten.length - e47.flatten.length) =
      x.capFlat - x.edges.flatten.length :=
    sub_sub_eq_sub he03_le_e47 he47_le_all
  have hSp0' := getElem_of_getD (by wr_omega) hSp0
  have hSp1' := getElem_of_getD (by wr_omega) hSp1
  have hSp3' := getElem_of_getD (by wr_omega) hSp3
  have hSp4' := getElem_of_getD (by wr_omega) hSp4
  have hSp23' := getElem_of_getD (by wr_omega) hSp23
  have hSp24' := getElem_of_getD (by wr_omega) hSp24
  have hSp25' := getElem_of_getD (by wr_omega) hSp25
  have hSp27' := getElem_of_getD (by wr_omega) hSp27
  have hSp28' := getElem_of_getD (by wr_omega) hSp28
  have hRcA34' := getElem_of_getD (by wr_omega) hRcA34
  have hRcA36' := getElem_of_getD (by wr_omega) hRcA36
  have hRcB34' := getElem_of_getD (by wr_omega) hRcB34
  have hRcB36' := getElem_of_getD (by wr_omega) hRcB36
  have hCh3' := getElem_of_getD (by wr_omega) hCh3
  have hCh5' := getElem_of_getD (by wr_omega) hCh5
  have hCh9' := getElem_of_getD (by wr_omega) hCh9
  have hCh11' := getElem_of_getD (by wr_omega) hCh11
  have hCh15' := getElem_of_getD (by wr_omega) hCh15
  have hCh17' := getElem_of_getD (by wr_omega) hCh17
  have hCh21' := getElem_of_getD (by wr_omega) hCh21
  have hCh23' := getElem_of_getD (by wr_omega) hCh23
  have hCh27' := getElem_of_getD (by wr_omega) hCh27
  have hCh29' := getElem_of_getD (by wr_omega) hCh29
  have hCh33' := getElem_of_getD (by wr_omega) hCh33
  have hCh35' := getElem_of_getD (by wr_omega) hCh35
  have hCh39' := getElem_of_getD (by wr_omega) hCh39
  have hCh41' := getElem_of_getD (by wr_omega) hCh41
  have hCh45' := getElem_of_getD (by wr_omega) hCh45
  have hCh47' := getElem_of_getD (by wr_omega) hCh47
  sep_step; sep_step; sep_step; sep_step; sep_step
  rw [hSp0'] at hlXbA; rw [hSp1'] at hlYbA; rw [hSp3'] at hlXbB; rw [hSp4'] at hlYbB
  rw [hSp23'] at hpChD; subst pChD
  sep_step; sep_step; sep_step; sep_step
  rw [hSp24'] at hpXbA_1; rw [hSp25'] at hpYbA_1; rw [hSp27'] at hpXbB_1; rw [hSp28'] at hpYbB_1
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [hRcA34'] at hpInA; rw [hRcB34'] at hpInB
  rw [hCh3'] at hl1; rw [hCh5'] at hp1; rw [hCh9'] at hl2; rw [hCh11'] at hp2
  sep_step from in03
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [hRcA36'] at hpInA_1; rw [hRcB36'] at hpInB_1
  rw [hCh15'] at hl1_1; rw [hCh17'] at hp1_1; rw [hCh21'] at hl2_1; rw [hCh23'] at hp2_1
  sep_step from in47
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [hCh33'] at hl1_2; rw [hCh35'] at hp1_2; rw [hCh27'] at hl2_2; rw [hCh29'] at hp2_2
  rw [hCh45'] at hl3; rw [hCh47'] at hp3; rw [hCh39'] at hl4; rw [hCh41'] at hp4
  sep_step from in811
  rw [h811Eq, hmF_eq]
  rw [h811Eq] at hpos_2
  dsimp only [lhRunHostEdges03Cost, lhRunHostEdges47Cost, lhRunHostEdges811Cost, in03, in47, in811,
    lhRunHostSkelEdgesSpec, Spec.withCost, LhRunHostSkelEdgesIn.roTabs]
  sep_run

end

end MinorDecomp
