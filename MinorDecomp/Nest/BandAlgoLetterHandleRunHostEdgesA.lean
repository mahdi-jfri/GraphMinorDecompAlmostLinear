/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostEdgePairs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Indexed Edge-Pair Wrappers (`BandAlgoLetterHandleRunHostEdgesA`)

Two 1-call wrappers around `lhRunHostEdgePair` and `lhRunHostSidePair` that read the boundary
indices from `pIdxs` and corner vertex labels from `pCorners`:
1. `lhRunHostEdgePairIdx`: reads `pIdxs[idxOff..idxOff+1]` and `pCorners[cu]`, `pCorners[cv]`,
   then calls `lhRunHostEdgePair`.
2. `lhRunHostSidePairIdx`: reads `pCorners[cu1]`, `pCorners[cv1]`, `pCorners[cu2]`, `pCorners[cv2]`,
   then calls `lhRunHostSidePair`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunHostEdgePairIdx` -/

/-- Input record for `lhRunHostEdgePairIdx`. -/
structure LhRunHostEdgePairIdxIn where
  inBank : List ℕ
  bank1 : List ℕ
  nds : List ℕ
  bank2 : List ℕ
  idxs : List ℕ
  corners : List ℕ
  idxOff : ℕ
  cu : ℕ
  cv : ℕ
  edges : List (List ℕ)
  mF : ℕ
  mO : ℕ

/-- Underlying `LhRunHostEdgePairIn` read from `idxs` and `corners`. -/
def LhRunHostEdgePairIdxIn.toPair (x : LhRunHostEdgePairIdxIn) : LhRunHostEdgePairIn :=
  { inBank := x.inBank, i0 := x.idxs.getD x.idxOff 0, i1 := x.idxs.getD (x.idxOff + 1) 0
    bank1 := x.bank1, u := x.corners.getD x.cu 0, nds := x.nds, bank2 := x.bank2,
    v := x.corners.getD x.cv 0, edges := x.edges, mF := x.mF, mO := x.mO }

/-- Read `(i0, i1)` from `pIdxs` and `(u, v)` from `pCorners`, then call `lhRunHostEdgePair`. -/
wram_def lhRunHostEdgePairIdx (edgePair : ℕ)
    (pIn, pB1, lB1, pNds, lNds, pB2, lB2, pIdxs, idxOff, pCorners, cu, cv, pFlat, pOffs, eIdx, pos) {
  i0 := mem[pIdxs + idxOff]; i1 := mem[pIdxs + idxOff + 1]
  u := mem[pCorners + cu]; v := mem[pCorners + cv]
  pos := edgePair(pIn, i0, i1, pB1, lB1, u, pNds, lNds, pB2, lB2, v, pFlat, pOffs, eIdx, pos)
  return pos
}

/-- Cost of `lhRunHostEdgePairIdx`. -/
def lhRunHostEdgePairIdxCost (x : LhRunHostEdgePairIdxIn) : ℕ :=
  lhRunHostEdgePairCost x.toPair + 60

/-- Specification of `lhRunHostEdgePairIdx`. -/
def lhRunHostEdgePairIdxSpec (w : ℕ) : Spec LhRunHostEdgePairIdxIn where
  pre := fun x args =>
    let q := x.toPair
    ⨆ (pIn : ℕ) (pB1 : ℕ) (pNds : ℕ) (pB2 : ℕ) (pIdxs : ℕ) (pCorners : ℕ)
      (pFlat : ℕ) (pOffs : ℕ),
      ⌜args = [pIn, pB1, x.bank1.length, pNds, x.nds.length, pB2, x.bank2.length,
          pIdxs, x.idxOff, pCorners, x.cu, x.cv, pFlat, pOffs,
          x.edges.length, x.edges.flatten.length] ∧
        x.idxOff + 1 < x.idxs.length ∧ x.cu < x.corners.length ∧ x.cv < x.corners.length ∧
        q.i0 < x.inBank.length ∧ q.i1 < x.inBank.length ∧
        0 < x.nds.length ∧
        x.bank1.idxOf q.u < x.bank1.length ∧
        x.bank1.idxOf (x.nds.getLastD 0) < x.bank1.length ∧
        x.bank2.idxOf (x.nds.getD 0 0) < x.bank2.length ∧
        x.bank2.idxOf q.v < x.bank2.length ∧
        x.inBank.length + x.bank1.length + x.nds.length + x.bank2.length ≤ x.mF ∧
        2 ≤ x.mO ∧
        pIn + x.inBank.length < 2 ^ w ∧
        pB1 + x.bank1.length < 2 ^ w ∧ pNds + x.nds.length < 2 ^ w ∧
        pB2 + x.bank2.length < 2 ^ w ∧
        pIdxs + x.idxs.length < 2 ^ w ∧ pCorners + x.corners.length < 2 ^ w ∧
        pFlat + x.edges.flatten.length + x.mF < 2 ^ w ∧
        pOffs + x.edges.length + x.mO < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pIn x.inBank * Assn.list pB1 x.bank1 * Assn.list pNds x.nds *
      Assn.list pB2 x.bank2 * Assn.list pIdxs x.idxs * Assn.list pCorners x.corners *
      Assn.list pFlat (x.edges.flatten ++ List.replicate x.mF 0) *
      Assn.list pOffs (lcOffsPref x.edges ++ List.replicate x.mO 0)
  post := fun x args ret =>
    let out := x.toPair.outEdges
    let added := out.flatten.length - x.edges.flatten.length
    ⨆ (pIn : ℕ) (pB1 : ℕ) (pNds : ℕ) (pB2 : ℕ) (pIdxs : ℕ) (pCorners : ℕ)
      (pFlat : ℕ) (pOffs : ℕ),
      ⌜args = [pIn, pB1, x.bank1.length, pNds, x.nds.length, pB2, x.bank2.length,
          pIdxs, x.idxOff, pCorners, x.cu, x.cv, pFlat, pOffs,
          x.edges.length, x.edges.flatten.length] ∧
        ret = out.flatten.length⌝ *
      Assn.list pIn x.inBank * Assn.list pB1 x.bank1 * Assn.list pNds x.nds *
      Assn.list pB2 x.bank2 * Assn.list pIdxs x.idxs * Assn.list pCorners x.corners *
      Assn.list pFlat (out.flatten ++ List.replicate (x.mF - added) 0) *
      Assn.list pOffs (lcOffsPref out ++ List.replicate (x.mO - 2) 0)

/-! ## 2. `lhRunHostSidePairIdx` -/

/-- Input record for `lhRunHostSidePairIdx`. -/
structure LhRunHostSidePairIdxIn where
  bank1 : List ℕ
  bank2 : List ℕ
  nds1 : List ℕ
  nds2 : List ℕ
  corners : List ℕ
  cu1 : ℕ
  cv1 : ℕ
  cu2 : ℕ
  cv2 : ℕ
  edges : List (List ℕ)
  mF : ℕ
  mO : ℕ

/-- Underlying `LhRunHostSidePairIn` read from `corners`. -/
def LhRunHostSidePairIdxIn.toPair (x : LhRunHostSidePairIdxIn) : LhRunHostSidePairIn :=
  { bank1 := x.bank1, bank2 := x.bank2,
    u1 := x.corners.getD x.cu1 0, nds1 := x.nds1, v1 := x.corners.getD x.cv1 0,
    u2 := x.corners.getD x.cu2 0, nds2 := x.nds2, v2 := x.corners.getD x.cv2 0,
    edges := x.edges, mF := x.mF, mO := x.mO }

/-- Read `(u1, v1, u2, v2)` from `pCorners`, then call `lhRunHostSidePair`. -/
wram_def lhRunHostSidePairIdx (sidePair : ℕ)
    (pB1, lB1, pB2, lB2, pNds1, lNds1, pNds2, lNds2,
     pCorners, cu1, cv1, cu2, cv2, pFlat, pOffs, eIdx, pos) {
  u1 := mem[pCorners + cu1]; v1 := mem[pCorners + cv1]
  u2 := mem[pCorners + cu2]; v2 := mem[pCorners + cv2]
  pos := sidePair(pB1, lB1, pB2, lB2, u1, pNds1, lNds1, v1, u2, pNds2, lNds2, v2,
    pFlat, pOffs, eIdx, pos)
  return pos
}

/-- Cost of `lhRunHostSidePairIdx`. -/
def lhRunHostSidePairIdxCost (x : LhRunHostSidePairIdxIn) : ℕ :=
  lhRunHostSidePairCost x.toPair + 60

/-- Specification of `lhRunHostSidePairIdx`. -/
def lhRunHostSidePairIdxSpec (w : ℕ) : Spec LhRunHostSidePairIdxIn where
  pre := fun x args =>
    let q := x.toPair
    ⨆ (pB1 : ℕ) (pB2 : ℕ) (pNds1 : ℕ) (pNds2 : ℕ) (pCorners : ℕ) (pFlat : ℕ) (pOffs : ℕ),
      ⌜args = [pB1, x.bank1.length, pB2, x.bank2.length,
          pNds1, x.nds1.length, pNds2, x.nds2.length,
          pCorners, x.cu1, x.cv1, x.cu2, x.cv2, pFlat, pOffs,
          x.edges.length, x.edges.flatten.length] ∧
        x.cu1 < x.corners.length ∧ x.cv1 < x.corners.length ∧
        x.cu2 < x.corners.length ∧ x.cv2 < x.corners.length ∧
        0 < x.nds1.length ∧ 0 < x.nds2.length ∧
        x.bank1.idxOf q.u1 < x.bank1.length ∧
        x.bank1.idxOf (x.nds1.getLastD 0) < x.bank1.length ∧
        x.bank2.idxOf (x.nds1.getD 0 0) < x.bank2.length ∧
        x.bank2.idxOf q.v1 < x.bank2.length ∧
        x.bank2.idxOf q.u2 < x.bank2.length ∧
        x.bank2.idxOf (x.nds2.getLastD 0) < x.bank2.length ∧
        x.bank1.idxOf (x.nds2.getD 0 0) < x.bank1.length ∧
        x.bank1.idxOf q.v2 < x.bank1.length ∧
        2 * x.bank1.length + 2 * x.bank2.length + x.nds1.length + x.nds2.length ≤ x.mF ∧
        2 ≤ x.mO ∧
        pB1 + x.bank1.length < 2 ^ w ∧ pB2 + x.bank2.length < 2 ^ w ∧
        pNds1 + x.nds1.length < 2 ^ w ∧ pNds2 + x.nds2.length < 2 ^ w ∧
        pCorners + x.corners.length < 2 ^ w ∧
        pFlat + x.edges.flatten.length + x.mF < 2 ^ w ∧
        pOffs + x.edges.length + x.mO < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pB1 x.bank1 * Assn.list pB2 x.bank2 *
      Assn.list pNds1 x.nds1 * Assn.list pNds2 x.nds2 *
      Assn.list pCorners x.corners *
      Assn.list pFlat (x.edges.flatten ++ List.replicate x.mF 0) *
      Assn.list pOffs (lcOffsPref x.edges ++ List.replicate x.mO 0)
  post := fun x args ret =>
    let out := x.toPair.outEdges
    let added := out.flatten.length - x.edges.flatten.length
    ⨆ (pB1 : ℕ) (pB2 : ℕ) (pNds1 : ℕ) (pNds2 : ℕ) (pCorners : ℕ) (pFlat : ℕ) (pOffs : ℕ),
      ⌜args = [pB1, x.bank1.length, pB2, x.bank2.length,
          pNds1, x.nds1.length, pNds2, x.nds2.length,
          pCorners, x.cu1, x.cv1, x.cu2, x.cv2, pFlat, pOffs,
          x.edges.length, x.edges.flatten.length] ∧
        ret = out.flatten.length⌝ *
      Assn.list pB1 x.bank1 * Assn.list pB2 x.bank2 *
      Assn.list pNds1 x.nds1 * Assn.list pNds2 x.nds2 *
      Assn.list pCorners x.corners *
      Assn.list pFlat (out.flatten ++ List.replicate (x.mF - added) 0) *
      Assn.list pOffs (lcOffsPref out ++ List.replicate (x.mO - 2) 0)

end

/-! ## 3. Proofs -/

public section

theorem lhRunHostEdgePairIdx_meets {w : ℕ} {p : Program} {fn edgePair : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostEdgePairIdx edgePair))
    (hEP : Meets w p edgePair ((lhRunHostEdgePairSpec w).withCost fun x _ =>
      lhRunHostEdgePairCost x)) :
    Meets w p fn ((lhRunHostEdgePairIdxSpec w).withCost fun x _ =>
      lhRunHostEdgePairIdxCost x) := by
  sep_enter x with hio hcu hcv hi0 hi1 hnd hu1 hne1 hns2 hv2 hmF hmO
    hpIn hpB1 hpN hpB2 hpId hpCo hpF hpO hw1
  dsimp only [lhRunHostEdgePairIdxCost]
  have hg0 : x.idxs[x.idxOff]'(by wr_omega) = x.idxs.getD x.idxOff 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hg1 : x.idxs[x.idxOff + 1]'(by wr_omega) = x.idxs.getD (x.idxOff + 1) 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hgu : x.corners[x.cu]'(by wr_omega) = x.corners.getD x.cu 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hgv : x.corners[x.cv]'(by wr_omega) = x.corners.getD x.cv 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_step; sep_step; sep_step; sep_step
  rw [hg0] at hi0_1; rw [hg1] at hi1_1; rw [hgu] at hu; rw [hgv] at hv
  subst hi0_1 hi1_1 hu hv
  sep_step from x.toPair
  sep_run
  all_goals (dsimp only [LhRunHostEdgePairIdxIn.toPair] at *; first | assumption | wr_omega)

theorem lhRunHostSidePairIdx_meets {w : ℕ} {p : Program} {fn sidePair : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostSidePairIdx sidePair))
    (hSP : Meets w p sidePair ((lhRunHostSidePairSpec w).withCost fun x _ =>
      lhRunHostSidePairCost x)) :
    Meets w p fn ((lhRunHostSidePairIdxSpec w).withCost fun x _ =>
      lhRunHostSidePairIdxCost x) := by
  sep_enter x with hcu1 hcv1 hcu2 hcv2 hnd1 hnd2 hu1 hne1 hns1 hv1 hu2 hne2 hns2 hv2
    hmF hmO hpB1 hpB2 hpN1 hpN2 hpCo hpF hpO hw1
  dsimp only [lhRunHostSidePairIdxCost]
  have hg1 : x.corners[x.cu1]'(by wr_omega) = x.corners.getD x.cu1 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hg2 : x.corners[x.cv1]'(by wr_omega) = x.corners.getD x.cv1 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hg3 : x.corners[x.cu2]'(by wr_omega) = x.corners.getD x.cu2 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hg4 : x.corners[x.cv2]'(by wr_omega) = x.corners.getD x.cv2 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_step; sep_step; sep_step; sep_step
  rw [hg1] at hu1_1; rw [hg2] at hv1_1; rw [hg3] at hu2_1; rw [hg4] at hv2_1
  subst hu1_1 hv1_1 hu2_1 hv2_1
  sep_step from x.toPair
  sep_run
  all_goals (dsimp only [LhRunHostSidePairIdxIn.toPair] at *; first | assumption | wr_omega)

end

end MinorDecomp
