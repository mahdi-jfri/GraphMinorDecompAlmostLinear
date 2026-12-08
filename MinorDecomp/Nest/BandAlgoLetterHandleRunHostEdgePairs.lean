/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHandle
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Handle Skeleton Edge-Pair Primitives (`BandAlgoLetterHandleRunHostEdgePairs`)

Two 2-call helper procedures for assembling the 12 edges of `handleBandSkelDet`:
1. `lhRunHostEdgePair`: appends one inner boundary segment (`lhHostAppendInner`) followed by one
   gap side (`lhHostAppendSide`), covering pairs `(0,1)`, `(2,3)`, `(4,5)`, and `(6,7)`.
2. `lhRunHostSidePair`: appends two opposing rectangle sides between the same two boundaries
   (`pB1 → pB2` then `pB2 → pB1`), covering pairs `(8,9)` and `(10,11)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunHostEdgePair` (inner + side) -/

/-- Input record for `lhRunHostEdgePair`. -/
structure LhRunHostEdgePairIn where
  inBank : List ℕ
  i0 : ℕ
  i1 : ℕ
  bank1 : List ℕ
  u : ℕ
  nds : List ℕ
  bank2 : List ℕ
  v : ℕ
  edges : List (List ℕ)
  mF : ℕ
  mO : ℕ

/-- The two edges appended by `lhRunHostEdgePair`. -/
def LhRunHostEdgePairIn.outEdges (x : LhRunHostEdgePairIn) : List (List ℕ) :=
  let e0 := (x.inBank.drop (x.i0 + 1)).take (x.i1 - x.i0 - 1)
  let e1 := lcHostSide x.bank1 x.u x.nds x.bank2 x.v
  x.edges ++ [e0, e1]

/-- Append one inner boundary edge (`eIdx`) and one side edge (`eIdx + 1`) to `(pOffs, pFlat)`. -/
wram_def lhRunHostEdgePair (appInner appSide : ℕ)
    (pIn, i0, i1, pB1, lB1, u, pNds, lNds, pB2, lB2, v, pFlat, pOffs, eIdx, pos) {
  pos := appInner(pIn, i0, i1, pFlat, pOffs, eIdx, pos)
  pos := appSide(pB1, lB1, u, pNds, lNds, pB2, lB2, v, pFlat, pOffs, eIdx + 1, pos)
  return pos
}

/-- Cost of `lhRunHostEdgePair`. -/
def lhRunHostEdgePairCost (x : LhRunHostEdgePairIn) : ℕ :=
  lhHostAppendInnerCost x.inBank.length +
  lhHostAppendSideCost x.bank1.length x.nds.length x.bank2.length + 40

/-- Specification of `lhRunHostEdgePair`. -/
def lhRunHostEdgePairSpec (w : ℕ) : Spec LhRunHostEdgePairIn where
  pre := fun x args =>
    ⨆ (pIn : ℕ) (pB1 : ℕ) (pNds : ℕ) (pB2 : ℕ) (pFlat : ℕ) (pOffs : ℕ),
      ⌜args = [pIn, x.i0, x.i1, pB1, x.bank1.length, x.u, pNds, x.nds.length,
          pB2, x.bank2.length, x.v, pFlat, pOffs, x.edges.length, x.edges.flatten.length] ∧
        x.i0 < x.inBank.length ∧ x.i1 < x.inBank.length ∧
        0 < x.nds.length ∧
        x.bank1.idxOf x.u < x.bank1.length ∧
        x.bank1.idxOf (x.nds.getLastD 0) < x.bank1.length ∧
        x.bank2.idxOf (x.nds.getD 0 0) < x.bank2.length ∧
        x.bank2.idxOf x.v < x.bank2.length ∧
        x.inBank.length + x.bank1.length + x.nds.length + x.bank2.length ≤ x.mF ∧
        2 ≤ x.mO ∧
        pIn + x.inBank.length < 2 ^ w ∧
        pB1 + x.bank1.length < 2 ^ w ∧ pNds + x.nds.length < 2 ^ w ∧
        pB2 + x.bank2.length < 2 ^ w ∧
        pFlat + x.edges.flatten.length + x.mF < 2 ^ w ∧
        pOffs + x.edges.length + x.mO < 2 ^ w ∧
        x.u < 2 ^ w ∧ x.v < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pIn x.inBank * Assn.list pB1 x.bank1 * Assn.list pNds x.nds *
      Assn.list pB2 x.bank2 *
      Assn.list pFlat (x.edges.flatten ++ List.replicate x.mF 0) *
      Assn.list pOffs (lcOffsPref x.edges ++ List.replicate x.mO 0)
  post := fun x args ret =>
    let out := x.outEdges
    let added := out.flatten.length - x.edges.flatten.length
    ⨆ (pIn : ℕ) (pB1 : ℕ) (pNds : ℕ) (pB2 : ℕ) (pFlat : ℕ) (pOffs : ℕ),
      ⌜args = [pIn, x.i0, x.i1, pB1, x.bank1.length, x.u, pNds, x.nds.length,
          pB2, x.bank2.length, x.v, pFlat, pOffs, x.edges.length, x.edges.flatten.length] ∧
        ret = out.flatten.length⌝ *
      Assn.list pIn x.inBank * Assn.list pB1 x.bank1 * Assn.list pNds x.nds *
      Assn.list pB2 x.bank2 *
      Assn.list pFlat (out.flatten ++ List.replicate (x.mF - added) 0) *
      Assn.list pOffs (lcOffsPref out ++ List.replicate (x.mO - 2) 0)

/-! ## 2. `lhRunHostSidePair` (side `B1 → B2` + side `B2 → B1`) -/

/-- Input record for `lhRunHostSidePair`. -/
structure LhRunHostSidePairIn where
  bank1 : List ℕ
  bank2 : List ℕ
  u1 : ℕ
  nds1 : List ℕ
  v1 : ℕ
  u2 : ℕ
  nds2 : List ℕ
  v2 : ℕ
  edges : List (List ℕ)
  mF : ℕ
  mO : ℕ

/-- The two edges appended by `lhRunHostSidePair`. -/
def LhRunHostSidePairIn.outEdges (x : LhRunHostSidePairIn) : List (List ℕ) :=
  let e0 := lcHostSide x.bank1 x.u1 x.nds1 x.bank2 x.v1
  let e1 := lcHostSide x.bank2 x.u2 x.nds2 x.bank1 x.v2
  x.edges ++ [e0, e1]

/-- Append two opposing side edges (`B1 → B2` at `eIdx`, `B2 → B1` at `eIdx + 1`). -/
wram_def lhRunHostSidePair (appSide : ℕ)
    (pB1, lB1, pB2, lB2, u1, pNds1, lNds1, v1, u2, pNds2, lNds2, v2, pFlat, pOffs, eIdx, pos) {
  pos := appSide(pB1, lB1, u1, pNds1, lNds1, pB2, lB2, v1, pFlat, pOffs, eIdx, pos)
  pos := appSide(pB2, lB2, u2, pNds2, lNds2, pB1, lB1, v2, pFlat, pOffs, eIdx + 1, pos)
  return pos
}

/-- Cost of `lhRunHostSidePair`. -/
def lhRunHostSidePairCost (x : LhRunHostSidePairIn) : ℕ :=
  lhHostAppendSideCost x.bank1.length x.nds1.length x.bank2.length +
  lhHostAppendSideCost x.bank2.length x.nds2.length x.bank1.length + 40

/-- Specification of `lhRunHostSidePair`. -/
def lhRunHostSidePairSpec (w : ℕ) : Spec LhRunHostSidePairIn where
  pre := fun x args =>
    ⨆ (pB1 : ℕ) (pB2 : ℕ) (pNds1 : ℕ) (pNds2 : ℕ) (pFlat : ℕ) (pOffs : ℕ),
      ⌜args = [pB1, x.bank1.length, pB2, x.bank2.length,
          x.u1, pNds1, x.nds1.length, x.v1, x.u2, pNds2, x.nds2.length, x.v2,
          pFlat, pOffs, x.edges.length, x.edges.flatten.length] ∧
        0 < x.nds1.length ∧ 0 < x.nds2.length ∧
        x.bank1.idxOf x.u1 < x.bank1.length ∧
        x.bank1.idxOf (x.nds1.getLastD 0) < x.bank1.length ∧
        x.bank2.idxOf (x.nds1.getD 0 0) < x.bank2.length ∧
        x.bank2.idxOf x.v1 < x.bank2.length ∧
        x.bank2.idxOf x.u2 < x.bank2.length ∧
        x.bank2.idxOf (x.nds2.getLastD 0) < x.bank2.length ∧
        x.bank1.idxOf (x.nds2.getD 0 0) < x.bank1.length ∧
        x.bank1.idxOf x.v2 < x.bank1.length ∧
        2 * x.bank1.length + 2 * x.bank2.length + x.nds1.length + x.nds2.length ≤ x.mF ∧
        2 ≤ x.mO ∧
        pB1 + x.bank1.length < 2 ^ w ∧ pB2 + x.bank2.length < 2 ^ w ∧
        pNds1 + x.nds1.length < 2 ^ w ∧ pNds2 + x.nds2.length < 2 ^ w ∧
        pFlat + x.edges.flatten.length + x.mF < 2 ^ w ∧
        pOffs + x.edges.length + x.mO < 2 ^ w ∧
        x.u1 < 2 ^ w ∧ x.v1 < 2 ^ w ∧ x.u2 < 2 ^ w ∧ x.v2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pB1 x.bank1 * Assn.list pB2 x.bank2 *
      Assn.list pNds1 x.nds1 * Assn.list pNds2 x.nds2 *
      Assn.list pFlat (x.edges.flatten ++ List.replicate x.mF 0) *
      Assn.list pOffs (lcOffsPref x.edges ++ List.replicate x.mO 0)
  post := fun x args ret =>
    let out := x.outEdges
    let added := out.flatten.length - x.edges.flatten.length
    ⨆ (pB1 : ℕ) (pB2 : ℕ) (pNds1 : ℕ) (pNds2 : ℕ) (pFlat : ℕ) (pOffs : ℕ),
      ⌜args = [pB1, x.bank1.length, pB2, x.bank2.length,
          x.u1, pNds1, x.nds1.length, x.v1, x.u2, pNds2, x.nds2.length, x.v2,
          pFlat, pOffs, x.edges.length, x.edges.flatten.length] ∧
        ret = out.flatten.length⌝ *
      Assn.list pB1 x.bank1 * Assn.list pB2 x.bank2 *
      Assn.list pNds1 x.nds1 * Assn.list pNds2 x.nds2 *
      Assn.list pFlat (out.flatten ++ List.replicate (x.mF - added) 0) *
      Assn.list pOffs (lcOffsPref out ++ List.replicate (x.mO - 2) 0)

end

/-! ## 3. Proofs -/

private lemma inner_len_le (l : List ℕ) (i j : ℕ) :
    ((l.drop (i + 1)).take (j - i - 1)).length ≤ l.length := by simp

private lemma side_raw_le (b1 : List ℕ) (u : ℕ) (nds : List ℕ) (b2 : List ℕ) (v : ℕ) :
    (lcBankSeg b1 u (nds.getLastD 0)).length + (nds.length - 1) +
      (lcBankSeg b2 (nds.getD 0 0) v).length ≤ b1.length + nds.length + b2.length := by
  have h1 := lcBankSeg_length_le b1 u (nds.getLastD 0)
  have h2 := lcBankSeg_length_le b2 (nds.getD 0 0) v
  wr_omega

public section

theorem lhRunHostEdgePair_meets {w : ℕ} {p : Program} {fn appInner appSide : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostEdgePair appInner appSide))
    (hI : Meets w p appInner ((lhHostAppendInnerSpec w).withCost fun x _ =>
      lhHostAppendInnerCost x.bank.length))
    (hS : Meets w p appSide ((lhHostAppendSideSpec w).withCost fun x _ =>
      lhHostAppendSideCost x.bank1.length x.nds.length x.bank2.length)) :
    Meets w p fn ((lhRunHostEdgePairSpec w).withCost fun x _ => lhRunHostEdgePairCost x) := by
  sep_enter x with hi0 hi1 hnd hu1 hne1 hns2 hv2 hmF hmO hpIn hpB1 hpN hpB2 hpF hpO huW hvW hw1
  dsimp only [lhRunHostEdgePairCost]
  let e0 := (x.inBank.drop (x.i0 + 1)).take (x.i1 - x.i0 - 1)
  let e1 := lcHostSide x.bank1 x.u x.nds x.bank2 x.v
  have he0L : e0.length ≤ x.inBank.length := inner_len_le _ _ _
  have he1R := side_raw_le x.bank1 x.u x.nds x.bank2 x.v
  have he1L : e1.length ≤ x.bank1.length + x.nds.length + x.bank2.length :=
    le_trans (lcHostSide_length_le _ _ _ _ _) he1R
  have hfl0 : (x.edges ++ [e0]).flatten.length = x.edges.flatten.length + e0.length := by simp
  sep_step from (⟨x.inBank, x.i0, x.i1, x.edges, x.mF, x.mO⟩ : LhHostAppendInnerInput)
  sep_step from (⟨x.bank1, x.u, x.nds, x.bank2, x.v, x.edges ++ [e0],
    x.mF - e0.length, x.mO - 1⟩ : LhHostAppendSideInput)
  have hout : (x.edges ++ [e0]) ++ [e1] = x.outEdges := by
    simp [LhRunHostEdgePairIn.outEdges, e0, e1]
  have hsubF : x.mF - e0.length - e1.length =
      x.mF - (x.outEdges.flatten.length - x.edges.flatten.length) := by
    rw [← hout]; simp; wr_omega
  have hsubO : x.mO - 1 - 1 = x.mO - 2 := by wr_omega
  rw [hout, hsubF, hsubO]
  sep_run
  rw [hpos_1]; exact congrArg (fun l => l.flatten.length) hout

theorem lhRunHostSidePair_meets {w : ℕ} {p : Program} {fn appSide : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostSidePair appSide))
    (hS : Meets w p appSide ((lhHostAppendSideSpec w).withCost fun x _ =>
      lhHostAppendSideCost x.bank1.length x.nds.length x.bank2.length)) :
    Meets w p fn ((lhRunHostSidePairSpec w).withCost fun x _ => lhRunHostSidePairCost x) := by
  sep_enter x with hnd1 hnd2 hu1 hne1 hns1 hv1 hu2 hne2 hns2 hv2 hmF hmO
    hpB1 hpB2 hpN1 hpN2 hpF hpO hu1W hv1W hu2W hv2W hw1
  dsimp only [lhRunHostSidePairCost]
  let e0 := lcHostSide x.bank1 x.u1 x.nds1 x.bank2 x.v1
  let e1 := lcHostSide x.bank2 x.u2 x.nds2 x.bank1 x.v2
  have he0R := side_raw_le x.bank1 x.u1 x.nds1 x.bank2 x.v1
  have he0L : e0.length ≤ x.bank1.length + x.nds1.length + x.bank2.length :=
    le_trans (lcHostSide_length_le _ _ _ _ _) he0R
  have he1R := side_raw_le x.bank2 x.u2 x.nds2 x.bank1 x.v2
  have he1L : e1.length ≤ x.bank2.length + x.nds2.length + x.bank1.length :=
    le_trans (lcHostSide_length_le _ _ _ _ _) he1R
  have hfl0 : (x.edges ++ [e0]).flatten.length = x.edges.flatten.length + e0.length := by simp
  sep_step from (⟨x.bank1, x.u1, x.nds1, x.bank2, x.v1, x.edges, x.mF, x.mO⟩ :
    LhHostAppendSideInput)
  sep_step from (⟨x.bank2, x.u2, x.nds2, x.bank1, x.v2, x.edges ++ [e0],
    x.mF - e0.length, x.mO - 1⟩ : LhHostAppendSideInput)
  have hout : (x.edges ++ [e0]) ++ [e1] = x.outEdges := by
    simp [LhRunHostSidePairIn.outEdges, e0, e1]
  have hsubF : x.mF - e0.length - e1.length =
      x.mF - (x.outEdges.flatten.length - x.edges.flatten.length) := by
    rw [← hout]; simp; wr_omega
  have hsubO : x.mO - 1 - 1 = x.mO - 2 := by wr_omega
  rw [hout, hsubF, hsubO]
  sep_run
  rw [hpos_1]; exact congrArg (fun l => l.flatten.length) hout

end

end MinorDecomp
