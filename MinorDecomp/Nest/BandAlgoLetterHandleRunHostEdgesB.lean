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
# Stage (e) Handle Skeleton Edges 0–3 (`BandAlgoLetterHandleRunHostEdgesB`)

Word-RAM procedure `lhRunHostEdges03` (2 calls to `lhRunHostEdgePairIdx`): populates edges `0..3`
(`sX1, sG1, sX2, sG2`) of the handle host skeleton CSR buffers `(pOffs, pFlat)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-- Input record for `lhRunHostEdges03`. -/
structure LhRunHostEdges03In where
  inXA : List ℕ
  inXB : List ℕ
  XbA : List ℕ
  XbB : List ℕ
  YbA : List ℕ
  w1Nds : List ℕ
  w2Nds : List ℕ
  idxs : List ℕ
  corners : List ℕ
  capF : ℕ
  pInXA : ℕ
  pInXB : ℕ
  pXbA : ℕ
  pXbB : ℕ
  pYbA : ℕ
  pW1N : ℕ
  pW2N : ℕ
  pIdxs : ℕ
  pCorners : ℕ
  pFlat : ℕ
  pOffs : ℕ

/-- The first 4 edge-subdivision lists `[sX1, sG1, sX2, sG2]`. -/
def lhRunHostEdges03List (x : LhRunHostEdges03In) : List (List ℕ) :=
  let inner (l : List ℕ) (i j : ℕ) : List ℕ := (l.drop (i + 1)).take (j - i - 1)
  [inner x.inXA (x.idxs.getD 0 0) (x.idxs.getD 1 0),
   lcHostSide x.XbA (x.corners.getD 1 0) x.w1Nds x.XbB (x.corners.getD 2 0),
   inner x.inXB (x.idxs.getD 2 0) (x.idxs.getD 3 0),
   lcHostSide x.XbB (x.corners.getD 3 0) x.w2Nds x.YbA (x.corners.getD 4 0)]

/-- Populate edges `0..3` via 2 calls to `lhRunHostEdgePairIdx`. -/
wram_def lhRunHostEdges03 (edgePairIdx : ℕ)
    (pInXA, pInXB, pXbA, lXbA, pXbB, lXbB, pYbA, lYbA, pW1N, lW1N, pW2N, lW2N,
     pIdxs, pCorners, pFlat, pOffs) {
  pos := edgePairIdx(pInXA, pXbA, lXbA, pW1N, lW1N, pXbB, lXbB, pIdxs, 0, pCorners, 1, 2, pFlat, pOffs, 0, 0)
  pos := edgePairIdx(pInXB, pXbB, lXbB, pW2N, lW2N, pYbA, lYbA, pIdxs, 2, pCorners, 3, 4, pFlat, pOffs, 2, pos)
  return pos
}

/-- Preconditions for `lhRunHostEdges03`. -/
def LhRunHostEdges03In.Ok (x : LhRunHostEdges03In) : Prop :=
  x.idxs.length = 8 ∧ x.corners.length = 8 ∧
  0 < x.w1Nds.length ∧ 0 < x.w2Nds.length ∧
  x.idxs.getD 0 0 < x.inXA.length ∧ x.idxs.getD 1 0 < x.inXA.length ∧
  x.idxs.getD 2 0 < x.inXB.length ∧ x.idxs.getD 3 0 < x.inXB.length ∧
  x.XbA.idxOf (x.corners.getD 1 0) < x.XbA.length ∧
  x.XbA.idxOf (x.w1Nds.getLastD 0) < x.XbA.length ∧
  x.XbB.idxOf (x.w1Nds.getD 0 0) < x.XbB.length ∧
  x.XbB.idxOf (x.corners.getD 2 0) < x.XbB.length ∧
  x.XbB.idxOf (x.corners.getD 3 0) < x.XbB.length ∧
  x.XbB.idxOf (x.w2Nds.getLastD 0) < x.XbB.length ∧
  x.YbA.idxOf (x.w2Nds.getD 0 0) < x.YbA.length ∧
  x.YbA.idxOf (x.corners.getD 4 0) < x.YbA.length ∧
  x.inXA.length + x.inXB.length + x.XbA.length + 2 * x.XbB.length + x.YbA.length +
    x.w1Nds.length + x.w2Nds.length ≤ x.capF

/-- Linear cost of `lhRunHostEdges03`. -/
def lhRunHostEdges03Cost (x : LhRunHostEdges03In) : ℕ :=
  60 * (x.inXA.length + x.inXB.length) +
  450 * (x.XbA.length + 2 * x.XbB.length + x.YbA.length) +
  160 * (x.w1Nds.length + x.w2Nds.length) + 1800

/-- Specification of `lhRunHostEdges03`. -/
def lhRunHostEdges03Spec (w : ℕ) : Spec LhRunHostEdges03In where
  pre := fun x args =>
    ⌜args = [x.pInXA, x.pInXB, x.pXbA, x.XbA.length, x.pXbB, x.XbB.length, x.pYbA, x.YbA.length,
        x.pW1N, x.w1Nds.length, x.pW2N, x.w2Nds.length,
        x.pIdxs, x.pCorners, x.pFlat, x.pOffs] ∧
      x.Ok ∧
      x.pInXA + x.inXA.length < 2 ^ w ∧ x.pInXB + x.inXB.length < 2 ^ w ∧
      x.pXbA + x.XbA.length < 2 ^ w ∧ x.pXbB + x.XbB.length < 2 ^ w ∧
      x.pYbA + x.YbA.length < 2 ^ w ∧
      x.pW1N + x.w1Nds.length < 2 ^ w ∧ x.pW2N + x.w2Nds.length < 2 ^ w ∧
      x.pIdxs + 8 < 2 ^ w ∧ x.pCorners + 8 < 2 ^ w ∧
      x.pFlat + x.capF < 2 ^ w ∧ x.pOffs + 13 < 2 ^ w ∧ 13 < 2 ^ w⌝ *
    Assn.list x.pInXA x.inXA * Assn.list x.pInXB x.inXB *
    Assn.list x.pXbA x.XbA * Assn.list x.pXbB x.XbB * Assn.list x.pYbA x.YbA *
    Assn.list x.pW1N x.w1Nds * Assn.list x.pW2N x.w2Nds *
    Assn.list x.pIdxs x.idxs * Assn.list x.pCorners x.corners *
    Assn.free x.pFlat x.capF * Assn.free x.pOffs 13
  post := fun x args ret =>
    let es := lhRunHostEdges03List x
    ⌜args = [x.pInXA, x.pInXB, x.pXbA, x.XbA.length, x.pXbB, x.XbB.length, x.pYbA, x.YbA.length,
        x.pW1N, x.w1Nds.length, x.pW2N, x.w2Nds.length,
        x.pIdxs, x.pCorners, x.pFlat, x.pOffs] ∧
      ret = es.flatten.length⌝ *
    Assn.list x.pInXA x.inXA * Assn.list x.pInXB x.inXB *
    Assn.list x.pXbA x.XbA * Assn.list x.pXbB x.XbB * Assn.list x.pYbA x.YbA *
    Assn.list x.pW1N x.w1Nds * Assn.list x.pW2N x.w2Nds *
    Assn.list x.pIdxs x.idxs * Assn.list x.pCorners x.corners *
    Assn.list x.pFlat (es.flatten ++ List.replicate (x.capF - es.flatten.length) 0) *
    Assn.list x.pOffs (lcOffsPref es ++ List.replicate 9 0)

end

private lemma sub_sub_cancel_of {a b c d : ℕ} (h : c = b + d) :
    a - b - (c - b) = a - c := by wr_omega

private lemma edge_pair_len_le (l : List ℕ) (i j : ℕ)
    (b1 : List ℕ) (u : ℕ) (nds : List ℕ) (b2 : List ℕ) (v : ℕ) :
    ((l.drop (i + 1)).take (j - i - 1)).length + (lcHostSide b1 u nds b2 v).length ≤
      l.length + b1.length + nds.length + b2.length := by
  have h0 : ((l.drop (i + 1)).take (j - i - 1)).length ≤ l.length := by simp
  have h1 := lcHostSide_length_le b1 u nds b2 v
  have h2 := lcBankSeg_length_le b1 u (nds.getLastD 0)
  have h3 := lcBankSeg_length_le b2 (nds.getD 0 0) v
  wr_omega

attribute [local irreducible] lcHostSide

public section

theorem lhRunHostEdges03_meets {w : ℕ} {p : Program} {fn edgePairIdx : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostEdges03 edgePairIdx))
    (hEP : Meets w p edgePairIdx ((lhRunHostEdgePairIdxSpec w).withCost fun x _ =>
      lhRunHostEdgePairIdxCost x)) :
    Meets w p fn ((lhRunHostEdges03Spec w).withCost fun x _ => lhRunHostEdges03Cost x) := by
  sep_enter x with hOk hpXA hpXB hpXbA hpXbB hpYbA hpW1 hpW2 hpId hpCo hpFl hpOf hw13
  rcases hOk with ⟨hIdL, hCoL, hw1p, hw2p, hi0, hi1, hi2, hi3,
    hc1, hw1e, hw1s, hc2, hc3, hw2e, hw2s, hc4, hCap⟩
  dsimp only [lhRunHostEdges03Cost]
  sep_apply (show Assn.free x.pFlat x.capF =
    Assn.list x.pFlat (([] : List (List ℕ)).flatten ++ List.replicate x.capF 0) from rfl)
  sep_apply (show Assn.free x.pOffs 13 =
    Assn.list x.pOffs (lcOffsPref [] ++ List.replicate 13 0) by
      rw [List.eq_nil_of_length_eq_zero (lcOffsPref_length [])]; rfl)
  let e0 := (x.inXA.drop (x.idxs.getD 0 0 + 1)).take (x.idxs.getD 1 0 - x.idxs.getD 0 0 - 1)
  let e1 := lcHostSide x.XbA (x.corners.getD 1 0) x.w1Nds x.XbB (x.corners.getD 2 0)
  let e2 := (x.inXB.drop (x.idxs.getD 2 0 + 1)).take (x.idxs.getD 3 0 - x.idxs.getD 2 0 - 1)
  let e3 := lcHostSide x.XbB (x.corners.getD 3 0) x.w2Nds x.YbA (x.corners.getD 4 0)
  have hl01 : e0.length + e1.length ≤ x.inXA.length + x.XbA.length + x.w1Nds.length + x.XbB.length :=
    edge_pair_len_le _ _ _ _ _ _ _ _
  have hl23 : e2.length + e3.length ≤ x.inXB.length + x.XbB.length + x.w2Nds.length + x.YbA.length :=
    edge_pair_len_le _ _ _ _ _ _ _ _
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hpId' : x.pIdxs + x.idxs.length < 2 ^ w := by wr_omega
  have hpCo' : x.pCorners + x.corners.length < 2 ^ w := by wr_omega
  have h01 : 0 + 1 < x.idxs.length := by wr_omega
  have h1c : 1 < x.corners.length := by wr_omega
  have h2c : 2 < x.corners.length := by wr_omega
  have h23 : 2 + 1 < x.idxs.length := by wr_omega
  have h3c : 3 < x.corners.length := by wr_omega
  have h4c : 4 < x.corners.length := by wr_omega
  have h2_13 : 2 ≤ 13 := by wr_omega
  have h2_11 : 2 ≤ 11 := by wr_omega
  have hCap1 : x.inXA.length + x.XbA.length + x.w1Nds.length + x.XbB.length ≤ x.capF := by wr_omega
  have hCap2 : x.inXB.length + x.XbB.length + x.w2Nds.length + x.YbA.length ≤
      x.capF - (e0.length + e1.length) := by wr_omega
  have hpF1 : x.pFlat + ([] : List (List ℕ)).flatten.length + x.capF < 2 ^ w := by
    simpa using hpFl
  have hpO1 : x.pOffs + ([] : List (List ℕ)).length + 13 < 2 ^ w := by simpa using hpOf
  let in1 : LhRunHostEdgePairIdxIn :=
    ⟨x.inXA, x.XbA, x.w1Nds, x.XbB, x.idxs, x.corners, 0, 1, 2, [], x.capF, 13⟩
  have hi0' : in1.toPair.i0 < in1.inBank.length := hi0
  have hi1' : in1.toPair.i1 < in1.inBank.length := hi1
  have hc1' : in1.bank1.idxOf in1.toPair.u < in1.bank1.length := hc1
  have hc2' : in1.bank2.idxOf in1.toPair.v < in1.bank2.length := hc2
  sep_step from in1
  have ho1 : in1.toPair.outEdges = [e0, e1] := rfl
  have hf1 : ([e0, e1] : List (List ℕ)).flatten.length = e0.length + e1.length := by simp
  have hr1 : x.capF - ([e0, e1].flatten.length - ([] : List (List ℕ)).flatten.length) =
      x.capF - (e0.length + e1.length) := by simp
  rw [ho1] at hpos ⊢; rw [hr1]
  have hpF2 : x.pFlat + ([e0, e1] : List (List ℕ)).flatten.length +
      (x.capF - (e0.length + e1.length)) < 2 ^ w := by wr_omega
  have hpO2 : x.pOffs + ([e0, e1] : List (List ℕ)).length + 11 < 2 ^ w := by
    simp only [List.length_cons, List.length_nil]; wr_omega
  let in2 : LhRunHostEdgePairIdxIn :=
    ⟨x.inXB, x.XbB, x.w2Nds, x.YbA, x.idxs, x.corners, 2, 3, 4,
     [e0, e1], x.capF - (e0.length + e1.length), 11⟩
  have hi2' : in2.toPair.i0 < in2.inBank.length := hi2
  have hi3' : in2.toPair.i1 < in2.inBank.length := hi3
  have hc3' : in2.bank1.idxOf in2.toPair.u < in2.bank1.length := hc3
  have hc4' : in2.bank2.idxOf in2.toPair.v < in2.bank2.length := hc4
  sep_step from in2
  have ho2 : in2.toPair.outEdges = lhRunHostEdges03List x := rfl
  have hfl : (lhRunHostEdges03List x).flatten.length =
      (e0.length + e1.length) + (e2.length + e3.length) := by
    simp only [lhRunHostEdges03List, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append, e0, e1, e2, e3, Nat.add_assoc]
  have hr2 : x.capF - (e0.length + e1.length) -
      ((lhRunHostEdges03List x).flatten.length - [e0, e1].flatten.length) =
      x.capF - (lhRunHostEdges03List x).flatten.length := by
    rw [hf1]; exact sub_sub_cancel_of hfl
  rw [ho2] at hpos_1 ⊢; rw [hr2]
  dsimp only [lhRunHostEdgePairIdxCost, lhRunHostEdgePairCost, lhHostAppendInnerCost,
    lhHostAppendSideCost, lcWriteHostSideCost, in1, in2, LhRunHostEdgePairIdxIn.toPair]
  sep_run

end

end MinorDecomp
