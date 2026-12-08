/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunOutMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Leaf Word-RAM Procedures for Handle Stage (f) (`BandAlgoLetterHandleRunOutPrims`)

Implements and verifies the four leaf Word-RAM procedures of Stage (f) (`lhRunOut`) of the handle
Lemma 10.7 program:

1. `lhRunOutOpening`: calls `"bandOpening"` (`layerBuildOpening`) four times to write the
   16-segment handle opening `(lhOutD idx st).opening` from `pr0`, `pr1`, and `ptSp`, returning
   its length (`O(|opening| + 1)`).
2. `lhRunOutUnpackEdges`: unpacks `graphEdgeU idx.S.graph` and `graphEdgeV idx.S.graph` directly
   from `idx.cylEnc` (`O(G.m + 1)`).
3. `lhRunOutMarkGamNodes`: marks `topNodeMask := markListMask G.n (Γ_top_fin.map (M.labN · - 1))`
   from `pGamTop` and `pSphLb` (`O(|Γ_top| + 1)`).
4. `lhRunOutGapCutsJoins`: loops `k in 0 .. idx.n`, calling `"bandCut"` and `"bandJoin"` on each
   gap radial path slice inside `idx.cylEnc` to write `(lhOutD idx st).cut` and
   `(lhOutD idx st).join` (`O(|cylEnc| + n + 1)`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. `lhRunOutOpening`: 16-Segment Handle Opening via Four `bandOpening` Calls -/

@[expose] public section

/-- Build the 16-segment handle opening `(lhOutD idx st).opening` at `pOut` by calling
`openP` (`"bandOpening"`) four times on the descriptors `(pr0Desc, pr1Desc, pSpDesc)`.
Returns `out.opening.length`. -/
wram_def lhRunOutOpening (openP : ℕ) (pr0Desc, pr1Desc, pSpDesc, pOut) {
  x10 := mem[pr0Desc + 5]
  xR0 := mem[pr0Desc + 6]
  yR0 := mem[pr0Desc + 7]
  y10 := mem[pr0Desc + 8]
  lR0 := mem[pr0Desc + 10]
  lL0 := mem[pr0Desc + 12]
  pR0 := mem[pr0Desc + 35]
  pL0 := mem[pr0Desc + 37]
  x11 := mem[pr1Desc + 5]
  xR1 := mem[pr1Desc + 6]
  yR1 := mem[pr1Desc + 7]
  y11 := mem[pr1Desc + 8]
  lR1 := mem[pr1Desc + 10]
  lL1 := mem[pr1Desc + 12]
  pR1 := mem[pr1Desc + 35]
  pL1 := mem[pr1Desc + 37]
  lG1 := mem[pSpDesc + 7]
  lG2 := mem[pSpDesc + 8]
  lG3 := mem[pSpDesc + 9]
  lG4 := mem[pSpDesc + 10]
  pG1 := mem[pSpDesc + 31]
  pG2 := mem[pSpDesc + 32]
  pG3 := mem[pSpDesc + 33]
  pG4 := mem[pSpDesc + 34]
  n1 := openP(xR0, x11, pG1, lG1, pL1, lL1, pOut)
  n2 := openP(y11, x10, pG4, lG4, pL0, lL0, pOut + n1)
  n3 := openP(y10, yR1, pG3, lG3, pR1, lR1, pOut + n1 + n2)
  n4 := openP(xR1, yR0, pG2, lG2, pR0, lR0, pOut + n1 + n2 + n3)
  return n1 + n2 + n3 + n4
}

/-- Minimal input tables read by `lhRunOutOpening` (descriptors + 4 gaps + 4 rect sides). -/
noncomputable def lhRunOutOpenReadTabs (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pr0 pr1 : LhRunRectPtrs) (ptSp : LhRunSpherePtrs) : Assn :=
  let rc := lhRcD idx st
  let sp := lhSpD idx st
  Assn.list pr0.pDesc (pr0.desc (rc 0)) *
  Assn.list pr1.pDesc (pr1.desc (rc 1)) *
  Assn.list ptSp.pDesc (ptSp.desc idx sp) *
  Assn.list pr0.pInL (rc 0).inL * Assn.list pr0.pInR (rc 0).inR *
  Assn.list pr1.pInL (rc 1).inL * Assn.list pr1.pInR (rc 1).inR *
  Assn.list ptSp.pInG1 sp.inG1 * Assn.list ptSp.pInG2 sp.inG2 *
  Assn.list ptSp.pInG3 sp.inG3 * Assn.list ptSp.pInG4 sp.inG4

/-- Specification of `lhRunOutOpening`: writes `(lhOutD idx st).opening` at `pOut` and returns
its length. -/
noncomputable def lhRunOutOpeningSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × LhRunRectPtrs × LhRunRectPtrs × LhRunSpherePtrs) where
  pre := fun (idx, st, pr0, pr1, ptSp) args =>
    let rc := lhRcD idx st
    let sp := lhSpD idx st
    let op := (lhOutD idx st).opening
    ⨆ (pOut : ℕ),
      ⌜args = [pr0.pDesc, pr1.pDesc, ptSp.pDesc, pOut] ∧
        (∀ v ∈ op, v < 2 ^ w) ∧
        pr0.pDesc + 38 < 2 ^ w ∧ pr1.pDesc + 38 < 2 ^ w ∧ ptSp.pDesc + 66 < 2 ^ w ∧
        pr0.pInL + (rc 0).inL.length < 2 ^ w ∧ pr0.pInR + (rc 0).inR.length < 2 ^ w ∧
        pr1.pInL + (rc 1).inL.length < 2 ^ w ∧ pr1.pInR + (rc 1).inR.length < 2 ^ w ∧
        ptSp.pInG1 + sp.inG1.length < 2 ^ w ∧ ptSp.pInG2 + sp.inG2.length < 2 ^ w ∧
        ptSp.pInG3 + sp.inG3.length < 2 ^ w ∧ ptSp.pInG4 + sp.inG4.length < 2 ^ w ∧
        pOut + op.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      lhRunOutOpenReadTabs idx st pr0 pr1 ptSp *
      Assn.free pOut op.length
  post := fun (idx, st, pr0, pr1, ptSp) args ret =>
    let op := (lhOutD idx st).opening
    ⨆ (pOut : ℕ),
      ⌜args = [pr0.pDesc, pr1.pDesc, ptSp.pDesc, pOut] ∧ ret = op.length⌝ *
      lhRunOutOpenReadTabs idx st pr0 pr1 ptSp *
      Assn.list pOut op

/-- Cost of `lhRunOutOpening`: `O(|opening| + 1)`. -/
def lhRunOutOpeningCost (opLen : ℕ) : ℕ := 60 * opLen + 450

end

set_option maxHeartbeats 1200000 in
attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleOutDet in
public theorem lhRunOutOpening_meets {w : ℕ} {p : Program} {fn openP : ℕ}
    (hp : p.procs[fn]? = some (lhRunOutOpening openP))
    (hopen : Meets w p openP ((layerBuildOpeningSpec w).withCost fun x _ =>
      55 * (x.2.2.1.length + x.2.2.2.length) + 70)) :
    Meets w p fn ((lhRunOutOpeningSpec w).withCost fun x _ =>
      lhRunOutOpeningCost (lhOutD x.1 x.2.1).opening.length) := by
  sep_enter ⟨idx, st, pr0, pr1, ptSp⟩ with hOpW hd0 hd1 hdSp hL0 hR0 hL1 hR1 hG1 hG2 hG3 hG4 hOutW hw2
  dsimp only [lhRunOutOpeningCost]
  wr_set rc := lhRcD idx st
  wr_set sp := lhSpD idx st
  wr_set q1 := bandOpeningDet (rc 0).xR (rc 1).x1 sp.inG1 (rc 1).inL
  wr_set q2 := bandOpeningDet (rc 1).y1 (rc 0).x1 sp.inG4 (rc 0).inL
  wr_set q3 := bandOpeningDet (rc 0).y1 (rc 1).yR sp.inG3 (rc 1).inR
  wr_set q4 := bandOpeningDet (rc 1).xR (rc 0).yR sp.inG2 (rc 0).inR
  have hopEq : (lhOutD idx st).opening = q1 ++ q2 ++ q3 ++ q4 := lhRunOut_opening_eq idx st
  have hq1L : q1.length = 2 + sp.inG1.length + (rc 1).inL.length := by
    simp [q1, bandOpeningDet]; wr_omega
  have hq2L : q2.length = 2 + sp.inG4.length + (rc 0).inL.length := by
    simp [q2, bandOpeningDet]; wr_omega
  have hq3L : q3.length = 2 + sp.inG3.length + (rc 1).inR.length := by
    simp [q3, bandOpeningDet]; wr_omega
  have hq4L : q4.length = 2 + sp.inG2.length + (rc 0).inR.length := by
    simp [q4, bandOpeningDet]; wr_omega
  have hopL : (lhOutD idx st).opening.length = q1.length + q2.length + q3.length + q4.length := by
    rw [hopEq]; simp only [List.length_append]
  have hcLt : (rc 0).xR < 2 ^ w ∧ (rc 1).x1 < 2 ^ w ∧ (rc 1).y1 < 2 ^ w ∧ (rc 0).x1 < 2 ^ w ∧
      (rc 0).y1 < 2 ^ w ∧ (rc 1).yR < 2 ^ w ∧ (rc 1).xR < 2 ^ w ∧ (rc 0).yR < 2 ^ w := by
    have hmem : ∀ v, v ∈ q1 ++ q2 ++ q3 ++ q4 → v < 2 ^ w := fun v hv => hOpW v (hopEq ▸ hv)
    refine ⟨hmem _ (by simp [q1, bandOpeningDet]), hmem _ (by simp [q1, bandOpeningDet]),
      hmem _ (by simp [q2, bandOpeningDet]), hmem _ (by simp [q2, bandOpeningDet]),
      hmem _ (by simp [q3, bandOpeningDet]), hmem _ (by simp [q3, bandOpeningDet]),
      hmem _ (by simp [q4, bandOpeningDet]), hmem _ (by simp [q4, bandOpeningDet])⟩
  have hfreeSplit : Assn.free pOut (lhOutD idx st).opening.length =
      Assn.free pOut (2 + sp.inG1.length + (rc 1).inL.length) *
      Assn.free (pOut + q1.length) (2 + sp.inG4.length + (rc 0).inL.length) *
      Assn.free (pOut + q1.length + q2.length) (2 + sp.inG3.length + (rc 1).inR.length) *
      Assn.free (pOut + q1.length + q2.length + q3.length) (2 + sp.inG2.length + (rc 0).inR.length) := by
    rw [hopL, lhRunOut_free_add, lhRunOut_free_add, lhRunOut_free_add, hq1L, hq2L, hq3L, hq4L]
    simp only [Nat.add_assoc]
  have hlistJoin :
      Assn.list pOut q1 *
      Assn.list (pOut + q1.length) q2 *
      Assn.list (pOut + q1.length + q2.length) q3 *
      Assn.list (pOut + q1.length + q2.length + q3.length) q4 =
      Assn.list pOut (lhOutD idx st).opening := by
    rw [hopEq, Assn.list_append, Assn.list_append, Assn.list_append]
    simp only [List.length_append, Nat.add_assoc]
  sep_apply (show lhRunOutOpenReadTabs idx st pr0 pr1 ptSp =
      Assn.list pr0.pDesc (pr0.desc (rc 0)) *
      Assn.list pr1.pDesc (pr1.desc (rc 1)) *
      Assn.list ptSp.pDesc (ptSp.desc idx sp) *
      Assn.list pr0.pInL (rc 0).inL * Assn.list pr0.pInR (rc 0).inR *
      Assn.list pr1.pInL (rc 1).inL * Assn.list pr1.pInR (rc 1).inR *
      Assn.list ptSp.pInG1 sp.inG1 * Assn.list ptSp.pInG2 sp.inG2 *
      Assn.list ptSp.pInG3 sp.inG3 * Assn.list ptSp.pInG4 sp.inG4 from rfl)
  sep_apply hfreeSplit
  have hdl0 : (pr0.desc (rc 0)).length = 38 := rfl
  have hdl1 : (pr1.desc (rc 1)).length = 38 := rfl
  have hdlSp : (ptSp.desc idx sp).length = 66 := rfl
  iterate 24 sep_step
  obtain rfl : x10 = (rc 0).x1 := by assumption
  obtain rfl : xR0 = (rc 0).xR := by assumption
  obtain rfl : yR0 = (rc 0).yR := by assumption
  obtain rfl : y10 = (rc 0).y1 := by assumption
  obtain rfl : lR0 = (rc 0).inR.length := by assumption
  obtain rfl : lL0 = (rc 0).inL.length := by assumption
  obtain rfl : pR0 = pr0.pInR := by assumption
  obtain rfl : pL0 = pr0.pInL := by assumption
  obtain rfl : x11 = (rc 1).x1 := by assumption
  obtain rfl : xR1 = (rc 1).xR := by assumption
  obtain rfl : yR1 = (rc 1).yR := by assumption
  obtain rfl : y11 = (rc 1).y1 := by assumption
  obtain rfl : lR1 = (rc 1).inR.length := by assumption
  obtain rfl : lL1 = (rc 1).inL.length := by assumption
  obtain rfl : pR1 = pr1.pInR := by assumption
  obtain rfl : pL1 = pr1.pInL := by assumption
  obtain rfl : lG1 = sp.inG1.length := by assumption
  obtain rfl : lG2 = sp.inG2.length := by assumption
  obtain rfl : lG3 = sp.inG3.length := by assumption
  obtain rfl : lG4 = sp.inG4.length := by assumption
  obtain rfl : pG1 = ptSp.pInG1 := by assumption
  obtain rfl : pG2 = ptSp.pInG2 := by assumption
  obtain rfl : pG3 = ptSp.pInG3 := by assumption
  obtain rfl : pG4 = ptSp.pInG4 := by assumption
  sep_step from ((rc 0).xR, (rc 1).x1, sp.inG1, (rc 1).inL)
  rw [← hq1L] at hn1; subst n1
  sep_step from ((rc 1).y1, (rc 0).x1, sp.inG4, (rc 0).inL)
  rw [← hq2L] at hn2; subst n2
  sep_step from ((rc 0).y1, (rc 1).yR, sp.inG3, (rc 1).inR)
  rw [← hq3L] at hn3; subst n3
  sep_step from ((rc 1).xR, (rc 0).yR, sp.inG2, (rc 0).inR)
  rw [← hq4L] at hn4; subst n4
  sep_apply hlistJoin
  sep_apply (show Assn.list pr0.pDesc (pr0.desc (rc 0)) *
      Assn.list pr1.pDesc (pr1.desc (rc 1)) *
      Assn.list ptSp.pDesc (ptSp.desc idx sp) *
      Assn.list pr0.pInL (rc 0).inL * Assn.list pr0.pInR (rc 0).inR *
      Assn.list pr1.pInL (rc 1).inL * Assn.list pr1.pInR (rc 1).inR *
      Assn.list ptSp.pInG1 sp.inG1 * Assn.list ptSp.pInG2 sp.inG2 *
      Assn.list ptSp.pInG3 sp.inG3 * Assn.list ptSp.pInG4 sp.inG4 =
      lhRunOutOpenReadTabs idx st pr0 pr1 ptSp from rfl)
  sep_run

/-! ## 2. `lhRunOutUnpackEdges`: Unpack `graphEdgeU` and `graphEdgeV` from `idx.cylEnc` -/

@[expose] public section

/-- Unpack `graphEdgeU idx.S.graph` and `graphEdgeV idx.S.graph` directly from part 1 (`G.encode`)
of `idx.cylEnc` into `pEdgeU` and `pEdgeV`. -/
wram_def lhRunOutUnpackEdges (cylPtr, m, pEdgeU, pEdgeV) {
  s1 := mem[cylPtr + 2]
  for e in 0 .. m {
    u := mem[cylPtr + s1 + 2 + 2 * e]
    v := mem[cylPtr + s1 + 3 + 2 * e]
    mem[pEdgeU + e] := u
    mem[pEdgeV + e] := v
  }
  return 0
}

/-- Specification of `lhRunOutUnpackEdges`. -/
noncomputable def lhRunOutUnpackEdgesSpec (w : ℕ) : Spec Lemma107Idx where
  pre := fun idx args =>
    let G := idx.S.graph
    ⨆ (cylPtr : ℕ) (pEdgeU : ℕ) (pEdgeV : ℕ),
      ⌜args = [cylPtr, G.m, pEdgeU, pEdgeV] ∧
        cylPtr + idx.cylEnc.length < 2 ^ w ∧
        pEdgeU + G.m < 2 ^ w ∧ pEdgeV + G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list cylPtr idx.cylEnc * Assn.free pEdgeU G.m * Assn.free pEdgeV G.m
  post := fun idx args ret =>
    let G := idx.S.graph
    ⨆ (cylPtr : ℕ) (pEdgeU : ℕ) (pEdgeV : ℕ),
      ⌜args = [cylPtr, G.m, pEdgeU, pEdgeV] ∧ ret = 0⌝ *
      Assn.list cylPtr idx.cylEnc *
      Assn.list pEdgeU (graphEdgeU G) * Assn.list pEdgeV (graphEdgeV G)

/-- Cost of `lhRunOutUnpackEdges`: `O(G.m + 1)`. -/
def lhRunOutUnpackEdgesCost (m : ℕ) : ℕ := 80 * m + 40

end

attribute [local irreducible] Lemma107Idx.cylEnc cylParts encParts in
public theorem lhRunOutUnpackEdges_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunOutUnpackEdges) :
    Meets w p fn ((lhRunOutUnpackEdgesSpec w).withCost fun idx _ =>
      lhRunOutUnpackEdgesCost idx.S.graph.m) := by
  sep_enter idx with hcW huW hvW hw2
  dsimp only [lhRunOutUnpackEdgesCost]
  wr_set G := idx.S.graph
  obtain ⟨h2lt, hc2, hs1le, hslice⟩ := lhRunOut_cyl_part1_graph idx
  wr_set ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hUL : (graphEdgeU G).length = G.m := by simp [graphEdgeU]
  have hVL : (graphEdgeV G).length = G.m := by simp [graphEdgeV]
  have hGL : idx.S.graph.encode.length = 2 + 2 * G.m := graph_encode_length idx.S.graph
  sep_step; rw [hc2] at hs1; subst s1
  sep_apply (show Assn.free pEdgeU G.m =
      Assn.list pEdgeU ((graphEdgeU G).take 0 ++ List.replicate (G.m - 0) 0) by simp [Assn.free])
  sep_apply (show Assn.free pEdgeV G.m =
      Assn.list pEdgeV ((graphEdgeV G).take 0 ++ List.replicate (G.m - 0) 0) by simp [Assn.free])
  sep_for (fun e (st : ℕ × ℕ) =>
    ⟨[cylPtr, G.m, pEdgeU, pEdgeV, partStart ps 1, e, st.1, st.2],
     e ≤ G.m, 65 * (G.m - e) + 12,
     [Assn.list cylPtr idx.cylEnc,
      Assn.list pEdgeU ((graphEdgeU G).take e ++ List.replicate (G.m - e) 0),
      Assn.list pEdgeV ((graphEdgeV G).take e ++ List.replicate (G.m - e) 0)]⟩)
    with ⟨u0, v0⟩
  · have he : e < G.m := by wr_omega
    obtain ⟨hgu, hgv⟩ := lhRunOut_graphEncode_get idx.S.graph he
    have hbd2 : partStart ps 1 + 2 * e + 2 < idx.cylEnc.length := by wr_omega
    have hbd3 : partStart ps 1 + 2 * e + 3 < idx.cylEnc.length := by wr_omega
    have hcu : idx.cylEnc[partStart ps 1 + 2 * e + 2]'hbd2 = (graphEdgeU G)[e]'(by wr_omega) := by
      have hidx : (idx.cylEnc.drop (partStart ps 1)).take idx.S.graph.encode.length = idx.S.graph.encode := hslice
      have h1 : idx.cylEnc[partStart ps 1 + (2 + 2 * e)]'(by wr_omega) =
          idx.S.graph.encode[2 + 2 * e]'(by wr_omega) := by
        have hlt : 2 + 2 * e < ((idx.cylEnc.drop (partStart ps 1)).take idx.S.graph.encode.length).length := by
          rw [hidx]; wr_omega
        have hget : ((idx.cylEnc.drop (partStart ps 1)).take idx.S.graph.encode.length)[2 + 2 * e]'hlt =
            idx.S.graph.encode[2 + 2 * e]'(by wr_omega) := by
          simp [hidx]
        rw [List.getElem_take, List.getElem_drop] at hget
        exact hget
      have hcongr : idx.cylEnc[partStart ps 1 + 2 * e + 2]'hbd2 =
          idx.cylEnc[partStart ps 1 + (2 + 2 * e)]'(by wr_omega) := by congr 1; wr_omega
      rw [hcongr, h1, hgu]
      simp [graphEdgeU, G]
    have hcv : idx.cylEnc[partStart ps 1 + 2 * e + 3]'hbd3 = (graphEdgeV G)[e]'(by wr_omega) := by
      have hidx : (idx.cylEnc.drop (partStart ps 1)).take idx.S.graph.encode.length = idx.S.graph.encode := hslice
      have h1 : idx.cylEnc[partStart ps 1 + (3 + 2 * e)]'(by wr_omega) =
          idx.S.graph.encode[3 + 2 * e]'(by wr_omega) := by
        have hlt : 3 + 2 * e < ((idx.cylEnc.drop (partStart ps 1)).take idx.S.graph.encode.length).length := by
          rw [hidx]; wr_omega
        have hget : ((idx.cylEnc.drop (partStart ps 1)).take idx.S.graph.encode.length)[3 + 2 * e]'hlt =
            idx.S.graph.encode[3 + 2 * e]'(by wr_omega) := by
          simp [hidx]
        rw [List.getElem_take, List.getElem_drop] at hget
        exact hget
      have hcongr : idx.cylEnc[partStart ps 1 + 2 * e + 3]'hbd3 =
          idx.cylEnc[partStart ps 1 + (3 + 2 * e)]'(by wr_omega) := by congr 1; wr_omega
      rw [hcongr, h1, hgv]
      simp [graphEdgeV, G]
    have hsetU : ((graphEdgeU G).take e ++ List.replicate (G.m - e) 0).set e
        ((graphEdgeU G)[e]'(by wr_omega)) =
        (graphEdgeU G).take (e + 1) ++ List.replicate (G.m - (e + 1)) 0 := by
      have h := surf_set_acc ((graphEdgeU G).take e) (show 0 < G.m - e by wr_omega)
        ((graphEdgeU G)[e]'(by wr_omega))
      rw [List.length_take_of_le (by wr_omega)] at h
      rw [h, List.take_succ_eq_append_getElem (by wr_omega), show G.m - e - 1 = G.m - (e + 1) by wr_omega]
    have hsetV : ((graphEdgeV G).take e ++ List.replicate (G.m - e) 0).set e
        ((graphEdgeV G)[e]'(by wr_omega)) =
        (graphEdgeV G).take (e + 1) ++ List.replicate (G.m - (e + 1)) 0 := by
      have h := surf_set_acc ((graphEdgeV G).take e) (show 0 < G.m - e by wr_omega)
        ((graphEdgeV G)[e]'(by wr_omega))
      rw [List.length_take_of_le (by wr_omega)] at h
      rw [h, List.take_succ_eq_append_getElem (by wr_omega), show G.m - e - 1 = G.m - (e + 1) by wr_omega]
    sep_step; rw [hcu] at hu; subst u
    sep_step; rw [hcv] at hv; subst v
    sep_step
    sep_step
  · sep_apply (show Assn.list pEdgeU ((graphEdgeU G).take G.m ++ List.replicate (G.m - G.m) 0) =
        Assn.list pEdgeU (graphEdgeU G) by
      rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← hUL, List.take_length])
    sep_apply (show Assn.list pEdgeV ((graphEdgeV G).take G.m ++ List.replicate (G.m - G.m) 0) =
        Assn.list pEdgeV (graphEdgeV G) by
      rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← hVL, List.take_length])
    sep_run

/-! ## 3. `lhRunOutMarkGamNodes`: Mark `topNodeMask` from `Γ_top` and `nodeMapLabEnc` -/

private lemma lhRunOut_lcFlagsFin_map_lab (M : NodeMap) (gam : List ℕ)
    (hgam : ∀ f ∈ gam, f < M.F) :
    (lcFlagsFin M gam).map (fun z => M.labN z.1 - 1) = gam.map (fun f => M.labN f - 1) := by
  induction gam with
  | nil => rfl
  | cons f tl ih =>
    have hf : f < M.F := hgam f List.mem_cons_self
    have htl : ∀ g ∈ tl, g < M.F := fun g hg => hgam g (List.mem_cons_of_mem f hg)
    simp only [lcFlagsFin, List.filterMap_cons, hf, ↓reduceDIte, List.map_cons]
    congr 1
    exact ih htl

@[expose] public section

/-- Mark every vertex `M.labN f - 1 < n` for `f ∈ gam` into `pMask` (initialized to zeros). -/
wram_def lhRunOutMarkGamNodes (pGam, gamLen, pSphLb, n, pMask) {
  for i in 0 .. gamLen {
    f := mem[pGam + i]
    c := mem[pSphLb + f]
    v := c - 1
    if v < n {
      mem[pMask + v] := 1
    }
  }
  return 0
}

/-- Specification of `lhRunOutMarkGamNodes`. -/
def lhRunOutMarkGamNodesSpec (w : ℕ) : Spec (NodeMap × List ℕ × ℕ) where
  pre := fun (M, gam, n) args =>
    ⨆ (pGam : ℕ) (pSphLb : ℕ) (pMask : ℕ),
      ⌜args = [pGam, gam.length, pSphLb, n, pMask] ∧
        (∀ f ∈ gam, f < M.F) ∧
        pGam + gam.length < 2 ^ w ∧ pSphLb + M.F < 2 ^ w ∧ pMask + n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pGam gam * Assn.list pSphLb (nodeMapLabEnc M) * Assn.free pMask n
  post := fun (M, gam, n) args ret =>
    ⨆ (pGam : ℕ) (pSphLb : ℕ) (pMask : ℕ),
      ⌜args = [pGam, gam.length, pSphLb, n, pMask] ∧ ret = 0⌝ *
      Assn.list pGam gam * Assn.list pSphLb (nodeMapLabEnc M) *
      Assn.list pMask (markListMask n ((lcFlagsFin M gam).map fun z => M.labN z.1 - 1))

/-- Cost of `lhRunOutMarkGamNodes`: `O(|gam| + 1)`. -/
def lhRunOutMarkGamNodesCost (gamLen : ℕ) : ℕ := 80 * gamLen + 40

end

public theorem lhRunOutMarkGamNodes_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunOutMarkGamNodes) :
    Meets w p fn ((lhRunOutMarkGamNodesSpec w).withCost fun x _ =>
      lhRunOutMarkGamNodesCost x.2.1.length) := by
  sep_enter ⟨M, gam, n⟩ with hgam hpG hpL hpM hw2
  dsimp only [lhRunOutMarkGamNodesCost]
  let vs := gam.map fun f => M.labN f - 1
  have hlabL : (nodeMapLabEnc M).length = M.F := nodeMapLabEnc_length M
  sep_apply (show Assn.free pMask n = Assn.list pMask (markListMask n (vs.take 0)) by
    simp [Assn.free, lhRunOut_markListMask_zero])
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[pGam, gam.length, pSphLb, n, pMask, i, st.1, st.2.1, st.2.2],
     i ≤ gam.length, 65 * (gam.length - i) + 12,
     [Assn.list pGam gam, Assn.list pSphLb (nodeMapLabEnc M),
      Assn.list pMask (markListMask n (vs.take i))]⟩)
    with ⟨f0, c0, v0⟩
  · have hi : i < gam.length := by wr_omega
    have hfLt : gam[i]'hi < M.F := hgam _ (List.getElem_mem hi)
    have hlabGet : (nodeMapLabEnc M)[gam[i]'hi]'(by wr_omega) = M.labN (gam[i]'hi) := by
      simp [nodeMapLabEnc]
    have hvsL : vs.length = gam.length := by simp [vs]
    have hvsGet : vs[i]'(by wr_omega) = M.labN (gam[i]'hi) - 1 := by simp [vs]
    have htake : vs.take (i + 1) = vs.take i ++ [M.labN (gam[i]'hi) - 1] := by
      rw [List.take_succ_eq_append_getElem (by wr_omega), hvsGet]
    have hstep := lhRunOut_markListMask_append_singleton n (vs.take i) (M.labN (gam[i]'hi) - 1)
    have hmL : (markListMask n (vs.take i)).length = n := by simp [markListMask]
    sep_step
    sep_step; rw [hlabGet] at hc; subst c
    sep_step; subst v
    sep_step
    · rw [htake, ← hstep, hmL, ite_eq_left hcond]
      sep_run
    · rw [htake, ← hstep, hmL, ite_eq_right (by wr_omega)]
      sep_run
  · have hfin : vs.take gam.length = vs := List.take_of_length_le (by simp [vs])
    rw [hfin]
    dsimp only [vs]
    rw [← lhRunOut_lcFlagsFin_map_lab M gam hgam]
    sep_run

/-! ## 4. `lhRunOutGapCutsJoins`: Gap Radial Path Cuts and Joins via `bandCut` and `bandJoin` -/

private lemma lhRunOut_bandCutDet_le (P : Path) (mask : List ℕ) :
    bandCutDet P mask ≤ P.verts.length := by
  unfold bandCutDet
  cases h : (List.range P.verts.length).find? (fun j => mask.getD (P.verts.getD j 0) 0 == 1) with
  | none => simp
  | some a =>
    have ha := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp; wr_omega

@[expose] public section

/-- Compute `cut` and `join` for all `k < n` gap radial paths by locating each gap radial path
inside `idx.cylEnc` and calling `cutP` (`"bandCut"`) and `joinP` (`"bandJoin"`). -/
wram_def lhRunOutGapCutsJoins (cutP joinP : ℕ)
    (n, s, cylPtr, gapPtr, pPortsMask, pTopDMask, pTopNodeMask, pCut, pJoin) {
  for k in 0 .. n {
    rIdx := mem[gapPtr + k]
    pid := 9 + 2 * s + rIdx
    sR := mem[cylPtr + pid + 1]
    eR := mem[cylPtr + pid + 2]
    rLen := eR - sR
    c := cutP(cylPtr + sR, rLen, pPortsMask)
    mem[pCut + k] := c
    j := joinP(cylPtr + sR, c, pTopDMask, pTopNodeMask)
    mem[pJoin + k] := j
  }
  return 0
}

/-- Specification of `lhRunOutGapCutsJoins`. -/
noncomputable def lhRunOutGapCutsJoinsSpec (w : ℕ) :
    Spec (Lemma107Idx × List ℕ × List ℕ × List ℕ) where
  pre := fun (idx, portsMask, topDMask, topNodeMask) args =>
    let G := idx.S.graph
    ⨆ (cylPtr : ℕ) (gapPtr : ℕ) (pPortsMask : ℕ) (pTopDMask : ℕ) (pTopNodeMask : ℕ)
      (pCut : ℕ) (pJoin : ℕ),
      ⌜args = [idx.n, idx.s, cylPtr, gapPtr, pPortsMask, pTopDMask, pTopNodeMask, pCut, pJoin] ∧
        portsMask.length = G.n ∧ topDMask.length = G.n ∧ topNodeMask.length = G.n ∧
        StrictMono idx.gap ∧
        (∀ k : Fin idx.n, ∀ v ∈ (idx.P (idx.gap k)).verts, v < G.n) ∧
        cylPtr + idx.cylEnc.length < 2 ^ w ∧ gapPtr + idx.n < 2 ^ w ∧
        pPortsMask + G.n < 2 ^ w ∧ pTopDMask + G.n < 2 ^ w ∧ pTopNodeMask + G.n < 2 ^ w ∧
        pCut + idx.n < 2 ^ w ∧ pJoin + idx.n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list cylPtr idx.cylEnc * Assn.list gapPtr idx.gapEnc *
      Assn.list pPortsMask portsMask * Assn.list pTopDMask topDMask *
      Assn.list pTopNodeMask topNodeMask *
      Assn.free pCut idx.n * Assn.free pJoin idx.n
  post := fun (idx, portsMask, topDMask, topNodeMask) args ret =>
    let cuts := (List.range idx.n).map fun k =>
      if h : k < idx.n then bandCutDet (idx.P (idx.gap ⟨k, h⟩)) portsMask else 0
    let joins := (List.range idx.n).map fun k =>
      if h : k < idx.n then
        bandJoinDet (idx.P (idx.gap ⟨k, h⟩)) (cuts.getD k 0) topDMask topNodeMask
      else 0
    ⨆ (cylPtr : ℕ) (gapPtr : ℕ) (pPortsMask : ℕ) (pTopDMask : ℕ) (pTopNodeMask : ℕ)
      (pCut : ℕ) (pJoin : ℕ),
      ⌜args = [idx.n, idx.s, cylPtr, gapPtr, pPortsMask, pTopDMask, pTopNodeMask, pCut, pJoin] ∧
        ret = 0⌝ *
      Assn.list cylPtr idx.cylEnc * Assn.list gapPtr idx.gapEnc *
      Assn.list pPortsMask portsMask * Assn.list pTopDMask topDMask *
      Assn.list pTopNodeMask topNodeMask *
      Assn.list pCut cuts * Assn.list pJoin joins

/-- Cost of `lhRunOutGapCutsJoins`: `O(|cylEnc| + n + 1)`. -/
def lhRunOutGapCutsJoinsCost (cylLen n : ℕ) : ℕ := 200 * cylLen + 250 * n + 60

end

set_option maxHeartbeats 1200000 in
public theorem lhRunOutGapCutsJoins_meets {w : ℕ} {p : Program} {fn cutP joinP : ℕ}
    (hp : p.procs[fn]? = some (lhRunOutGapCutsJoins cutP joinP))
    (hcut : Meets w p cutP ((layerFindCutSpec w).withCost fun x _ => 80 * x.1.verts.length + 50))
    (hjoin : Meets w p joinP ((layerFindJoinSpec w).withCost fun x _ => 80 * x.2.1 + 50)) :
    Meets w p fn ((lhRunOutGapCutsJoinsSpec w).withCost fun x _ =>
      lhRunOutGapCutsJoinsCost x.1.cylEnc.length x.1.n) := by
  sep_enter ⟨idx, portsMask, topDMask, topNodeMask⟩ with
    hpmL htdL htnL hgapMono hRayLt hcW hgW hpmW htdW htnW hcutW hjoinW hw2
  dsimp only [lhRunOutGapCutsJoinsCost]
  wr_set G := idx.S.graph
  wr_set cuts := (List.range idx.n).map fun k =>
    if h : k < idx.n then bandCutDet (idx.P (idx.gap ⟨k, h⟩)) portsMask else 0
  wr_set joins := (List.range idx.n).map fun k =>
    if h : k < idx.n then
      bandJoinDet (idx.P (idx.gap ⟨k, h⟩)) (cuts.getD k 0) topDMask topNodeMask
    else 0
  have hcutsL : cuts.length = idx.n := by simp [cuts]
  have hjoinsL : joins.length = idx.n := by simp [joins]
  have hgapL : idx.gapEnc.length = idx.n := by simp [Lemma107Idx.gapEnc]
  let remRays (k : ℕ) : ℕ :=
    (((List.finRange idx.n).drop k).map fun r => (idx.P (idx.gap r)).verts.length).sum
  have hrem0 : remRays 0 ≤ idx.cylEnc.length := by
    simpa [remRays] using lhRunOut_gapRays_sum_le idx hgapMono
  sep_apply (show Assn.free pCut idx.n =
      Assn.list pCut (cuts.take 0 ++ List.replicate (idx.n - 0) 0) by simp [Assn.free])
  sep_apply (show Assn.free pJoin idx.n =
      Assn.list pJoin (joins.take 0 ++ List.replicate (idx.n - 0) 0) by simp [Assn.free])
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[idx.n, idx.s, cylPtr, gapPtr, pPortsMask, pTopDMask, pTopNodeMask, pCut, pJoin,
      k, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
     k ≤ idx.n,
     170 * remRays k + 220 * (idx.n - k) + 12,
     [Assn.list cylPtr idx.cylEnc, Assn.list gapPtr idx.gapEnc,
      Assn.list pPortsMask portsMask, Assn.list pTopDMask topDMask,
      Assn.list pTopNodeMask topNodeMask,
      Assn.list pCut (cuts.take k ++ List.replicate (idx.n - k) 0),
      Assn.list pJoin (joins.take k ++ List.replicate (idx.n - k) 0)]⟩)
    with ⟨r0, pid0, sR0, eR0, rL0, c0, j0⟩
  · have hk : k < idx.n := by wr_omega
    have hgapGet : idx.gapEnc[k]'(by wr_omega) = (idx.gap ⟨k, hk⟩).1 := by
      simp [Lemma107Idx.gapEnc]
    have hremStep : remRays k = (idx.P (idx.gap ⟨k, hk⟩)).verts.length + remRays (k + 1) := by
      dsimp only [remRays]
      have hdrop : (List.finRange idx.n).drop k =
          ⟨k, hk⟩ :: (List.finRange idx.n).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; exact hk), List.getElem_finRange]; rfl
      rw [hdrop, List.map_cons, List.sum_cons]
    obtain ⟨hpidLt, hsR_get, heR_get, heR_eq, heR_le, hslice⟩ :=
      lhRunOut_cyl_rayVerts idx (idx.gap ⟨k, hk⟩).2
    wr_set P_k := idx.P (idx.gap ⟨k, hk⟩)
    wr_set ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    wr_set pidV := 9 + 2 * idx.s + (idx.gap ⟨k, hk⟩).1
    wr_set sRV := partStart ps pidV
    have hcutVal : cuts[k]'(by wr_omega) = bandCutDet P_k portsMask := by
      simp [cuts, hk, P_k]
    have hcutGetD : cuts.getD k 0 = bandCutDet P_k portsMask := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcutVal
    have hjoinVal : joins[k]'(by wr_omega) =
        bandJoinDet P_k (bandCutDet P_k portsMask) topDMask topNodeMask := by
      simp only [joins, List.getElem_map, List.getElem_range, hk, ↓reduceDIte, hcutGetD, P_k]
    have hcutLe : bandCutDet P_k portsMask ≤ P_k.verts.length :=
      lhRunOut_bandCutDet_le P_k portsMask
    have hRayPm : ∀ v ∈ P_k.verts, v < portsMask.length := fun v hv => by
      rw [hpmL]; exact hRayLt ⟨k, hk⟩ v hv
    have hRayD : ∀ v ∈ P_k.verts, v < topDMask.length ∧ v < topNodeMask.length := fun v hv => by
      rw [htdL, htnL]; exact ⟨hRayLt ⟨k, hk⟩ v hv, hRayLt ⟨k, hk⟩ v hv⟩
    have hsetCut : (cuts.take k ++ List.replicate (idx.n - k) 0).set k (bandCutDet P_k portsMask) =
        cuts.take (k + 1) ++ List.replicate (idx.n - (k + 1)) 0 := by
      have h := surf_set_acc (cuts.take k) (show 0 < idx.n - k by wr_omega) (cuts[k]'(by wr_omega))
      rw [List.length_take_of_le (by wr_omega)] at h
      rw [← hcutVal, h, List.take_succ_eq_append_getElem (by wr_omega),
        show idx.n - k - 1 = idx.n - (k + 1) by wr_omega]
    have hsetJoin : (joins.take k ++ List.replicate (idx.n - k) 0).set k
        (bandJoinDet P_k (bandCutDet P_k portsMask) topDMask topNodeMask) =
        joins.take (k + 1) ++ List.replicate (idx.n - (k + 1)) 0 := by
      have h := surf_set_acc (joins.take k) (show 0 < idx.n - k by wr_omega) (joins[k]'(by wr_omega))
      rw [List.length_take_of_le (by wr_omega)] at h
      rw [← hjoinVal, h, List.take_succ_eq_append_getElem (by wr_omega),
        show idx.n - k - 1 = idx.n - (k + 1) by wr_omega]
    sep_step; rw [hgapGet] at hrIdx; subst rIdx
    sep_step; subst pid
    sep_step
    have hsR_eq : sR = sRV := hsR.trans (by convert hsR_get using 2; wr_omega)
    subst hsR_eq
    sep_step
    have heR_eq' : eR = partStart ps (pidV + 1) := heR.trans (by convert heR_get using 2; wr_omega)
    subst heR_eq'
    sep_step
    have hrLenEq : rLen = P_k.verts.length := by rw [hrLen, heR_eq]; wr_omega
    subst hrLenEq
    have hsplitCyl := lhRunOut_list_split3 cylPtr idx.cylEnc (off := sRV) (len := P_k.verts.length)
      (by wr_omega)
    rw [hslice] at hsplitCyl
    sep_apply hsplitCyl
    sep_step from (P_k, portsMask)
    sep_step
    sep_step from (P_k, bandCutDet P_k portsMask, topDMask, topNodeMask)
    sep_apply hsplitCyl.symm
    sep_step
  · sep_apply (show Assn.list pCut (cuts.take idx.n ++ List.replicate (idx.n - idx.n) 0) =
        Assn.list pCut cuts by
      rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← hcutsL, List.take_length])
    sep_apply (show Assn.list pJoin (joins.take idx.n ++ List.replicate (idx.n - idx.n) 0) =
        Assn.list pJoin joins by
      rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← hjoinsL, List.take_length])
    sep_run

end MinorDecomp
