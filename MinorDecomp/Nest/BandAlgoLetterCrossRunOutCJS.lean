/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap Stage (f) Helper 3b: Cut, Join, Sel, and Aux Descriptor (`BandAlgoLetterCrossRunOutCJS`)

Computes the `n` gap radial path cut indices (`"bandCut"`), join indices (`"bandJoin"`), middle-path
selection (`"bandSel"`), and writes the 7-word auxiliary descriptor
`[pOpening, pVout, pEout, pCut, pJoin, pSel, opLen]` expected by `"letterChildCylCross"`, in
`O(∑_k |rays[k].verts| + n)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Pure input bundle for `lcRunOutCutJoinSel`. -/
structure LcRunOutCJSIn where
  n : ℕ
  sCyl : ℕ
  s0 : ℕ
  cylEnc : List ℕ
  gapEnc : List ℕ
  rays : List Path
  rayStarts : List ℕ
  selAll : List ℕ
  portsMask : List ℕ
  topDMask : List ℕ
  topNodeMask : List ℕ
  pOpening : ℕ
  opLen : ℕ
  pVout : ℕ
  pEout : ℕ

/-- Cut array written by `lcRunOutCutJoinSel`. -/
def lcRunOutCutsList (x : LcRunOutCJSIn) : List ℕ :=
  x.rays.map fun P => bandCutDet P x.portsMask

/-- Join array written by `lcRunOutCutJoinSel`. -/
def lcRunOutJoinsList (x : LcRunOutCJSIn) : List ℕ :=
  x.rays.map fun P => bandJoinDet P (bandCutDet P x.portsMask) x.topDMask x.topNodeMask

/-- Total vertex length of the `n` gap radial paths. -/
def lcRunOutRaysSum (rays : List Path) : ℕ :=
  (rays.map fun P => P.verts.length).sum

/-- Time cost of `lcRunOutCutJoinSel`. -/
def lcRunOutCJSCost (n raysLenSum : ℕ) : ℕ :=
  160 * raysLenSum + 270 * n + 260

/-- Compute `cut`, `join`, `sel`, and write the 7-word `lcRunOutAuxDesc` at `pAuxDesc`. -/
wram_def lcRunOutCutJoinSel (cutP joinP selP : ℕ)
    (n, cylPtr, gapPtr, pSelAll, pPorts, pTopD, pTopNode,
     pOpening, opLen, pVout, pEout, pCut, pJoin, pSel, pAuxDesc) {
  s0 := mem[cylPtr + 1]
  sCyl := mem[cylPtr + s0]
  basePid := 9 + 2 * sCyl
  for k in 0 .. n {
    t := mem[gapPtr + k]
    t := basePid + t
    sR := mem[cylPtr + t + 1]
    rLen := mem[cylPtr + t + 2]
    rLen := rLen - sR
    t := cylPtr + sR
    c := cutP(t, rLen, pPorts)
    j := joinP(t, c, pTopD, pTopNode)
    mem[pCut + k] := c
    mem[pJoin + k] := j
  }
  r := selP(pSelAll, n, pSel)
  mem[pAuxDesc + 0] := pOpening
  mem[pAuxDesc + 1] := pVout
  mem[pAuxDesc + 2] := pEout
  mem[pAuxDesc + 3] := pCut
  mem[pAuxDesc + 4] := pJoin
  mem[pAuxDesc + 5] := pSel
  mem[pAuxDesc + 6] := opLen
  return 0
}

/-- Specification of `lcRunOutCutJoinSel`. -/
def lcRunOutCutJoinSelSpec (w : ℕ) : Spec LcRunOutCJSIn where
  pre := fun x args =>
    ⨆ (cylPtr : ℕ) (gapPtr : ℕ) (pSelAll : ℕ) (pPorts : ℕ) (pTopD : ℕ) (pTopNode : ℕ)
      (pCut : ℕ) (pJoin : ℕ) (pSel : ℕ) (pAuxDesc : ℕ),
      ⌜args = [x.n, cylPtr, gapPtr, pSelAll, pPorts, pTopD, pTopNode,
          x.pOpening, x.opLen, x.pVout, x.pEout, pCut, pJoin, pSel, pAuxDesc] ∧
        1 < x.cylEnc.length ∧ x.cylEnc.getD 1 0 = x.s0 ∧
        x.s0 < x.cylEnc.length ∧ x.cylEnc.getD x.s0 0 = x.sCyl ∧
        x.gapEnc.length = x.n ∧ x.rays.length = x.n ∧ x.rayStarts.length = x.n ∧
        (∀ k, k < x.n →
          let rIdx := x.gapEnc.getD k 0
          let pid := 9 + 2 * x.sCyl + rIdx
          let sR := x.rayStarts.getD k 0
          let P := x.rays.getD k ⟨[], []⟩
          pid + 2 < x.cylEnc.length ∧
          x.cylEnc.getD (pid + 1) 0 = sR ∧
          x.cylEnc.getD (pid + 2) 0 = sR + P.verts.length ∧
          sR + P.verts.length ≤ x.cylEnc.length ∧
          (x.cylEnc.drop sR).take P.verts.length = P.verts ∧
          (∀ v ∈ P.verts, v < x.portsMask.length ∧ v < x.topDMask.length ∧ v < x.topNodeMask.length)) ∧
        4 * x.n + 4 ≤ x.selAll.length ∧
        cylPtr + x.cylEnc.length < 2 ^ w ∧ gapPtr + x.n < 2 ^ w ∧
        pSelAll + x.selAll.length < 2 ^ w ∧
        pPorts + x.portsMask.length < 2 ^ w ∧
        pTopD + x.topDMask.length < 2 ^ w ∧
        pTopNode + x.topNodeMask.length < 2 ^ w ∧
        x.pOpening < 2 ^ w ∧ x.opLen < 2 ^ w ∧ x.pVout < 2 ^ w ∧ x.pEout < 2 ^ w ∧
        pCut + x.n < 2 ^ w ∧ pJoin + x.n < 2 ^ w ∧ pSel + x.n < 2 ^ w ∧
        pAuxDesc + 7 < 2 ^ w ∧ 9 + 2 * x.sCyl < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list cylPtr x.cylEnc * Assn.list gapPtr x.gapEnc *
      Assn.list pSelAll x.selAll * Assn.list pPorts x.portsMask *
      Assn.list pTopD x.topDMask * Assn.list pTopNode x.topNodeMask *
      Assn.free pCut x.n * Assn.free pJoin x.n * Assn.free pSel x.n *
      Assn.free pAuxDesc 7
  post := fun x args ret =>
    ⨆ (cylPtr : ℕ) (gapPtr : ℕ) (pSelAll : ℕ) (pPorts : ℕ) (pTopD : ℕ) (pTopNode : ℕ)
      (pCut : ℕ) (pJoin : ℕ) (pSel : ℕ) (pAuxDesc : ℕ),
      ⌜args = [x.n, cylPtr, gapPtr, pSelAll, pPorts, pTopD, pTopNode,
          x.pOpening, x.opLen, x.pVout, x.pEout, pCut, pJoin, pSel, pAuxDesc] ∧ ret = 0⌝ *
      Assn.list cylPtr x.cylEnc * Assn.list gapPtr x.gapEnc *
      Assn.list pSelAll x.selAll * Assn.list pPorts x.portsMask *
      Assn.list pTopD x.topDMask * Assn.list pTopNode x.topNodeMask *
      Assn.list pCut (lcRunOutCutsList x) *
      Assn.list pJoin (lcRunOutJoinsList x) *
      Assn.list pSel (bandSelDet x.selAll x.n) *
      Assn.list pAuxDesc [x.pOpening, x.pVout, x.pEout, pCut, pJoin, pSel, x.opLen]

end

private lemma bandCutDet_le_length (P : Path) (mask : List ℕ) :
    bandCutDet P mask ≤ P.verts.length := by
  unfold bandCutDet
  cases h : (List.range P.verts.length).find? fun j => mask.getD (P.verts.getD j 0) 0 == 1 with
  | none => simp
  | some j =>
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp; wr_omega

private lemma rayRemSum_succ (rays : List Path) {k : ℕ} (hk : k < rays.length) :
    ((rays.drop k).map fun P => P.verts.length).sum =
      (rays[k]'hk).verts.length + ((rays.drop (k + 1)).map fun P => P.verts.length).sum := by
  rw [List.drop_eq_getElem_cons hk, List.map_cons, List.sum_cons]

private lemma assn_list_split_slice (base : ℕ) (xs sub : List ℕ) {s : ℕ}
    (hle : s + sub.length ≤ xs.length) (hslice : (xs.drop s).take sub.length = sub) :
    Assn.list base xs =
      Assn.list base (xs.take s) *
      Assn.list (base + s) sub *
      Assn.list (base + s + sub.length) (xs.drop (s + sub.length)) := by
  have heq : xs = xs.take s ++ sub ++ xs.drop (s + sub.length) := by
    conv_lhs => rw [← List.take_append_drop s xs]
    rw [List.append_assoc]
    congr 1
    rw [← List.take_append_drop sub.length (xs.drop s), hslice, List.drop_drop, Nat.add_comm]
  conv_lhs => rw [heq]
  simp only [Assn.list_append, List.length_append, List.length_take_of_le (by wr_omega : s ≤ xs.length),
    Nat.add_assoc]

private lemma take_rep_set_cjs (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (xs.take i ++ List.replicate (xs.length - i) 0).set i (xs[i]'hi) =
      xs.take (i + 1) ++ List.replicate (xs.length - (i + 1)) 0 := by
  have h := surf_set_acc (xs.take i) (show 0 < xs.length - i by wr_omega) (xs[i]'hi)
  rw [List.length_take_of_le (le_of_lt hi)] at h
  rw [h, List.take_succ_eq_append_getElem hi, show xs.length - i - 1 = xs.length - (i + 1) by wr_omega]

private lemma free7_split (a : ℕ) :
    Assn.free a 7 =
      (a + 0 ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) *
      (a + 4 ↦ 0) * (a + 5 ↦ 0) * (a + 6 ↦ 0) := by
  simp [Assn.free, Assn.list, mul_assoc]

private lemma list7_eq (a v0 v1 v2 v3 v4 v5 v6 : ℕ) :
    (a + 0 ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2) * (a + 3 ↦ v3) *
      (a + 4 ↦ v4) * (a + 5 ↦ v5) * (a + 6 ↦ v6) =
      Assn.list a [v0, v1, v2, v3, v4, v5, v6] := by
  simp [Assn.list, mul_assoc]

set_option maxHeartbeats 1200000 in
public theorem lcRunOutCutJoinSel_meets {w : ℕ} {p : Program} {fn cutP joinP selP : ℕ}
    (hp : p.procs[fn]? = some (lcRunOutCutJoinSel cutP joinP selP))
    (hCut : Meets w p cutP ((layerFindCutSpec w).withCost fun x _ => 80 * x.1.verts.length + 50))
    (hJoin : Meets w p joinP ((layerFindJoinSpec w).withCost fun x _ => 80 * x.2.1 + 50))
    (hSel : Meets w p selP ((layerSliceSelSpec w).withCost fun x _ => 50 * x.2 + 40)) :
    Meets w p fn ((lcRunOutCutJoinSelSpec w).withCost fun x _ =>
      lcRunOutCJSCost x.n (lcRunOutRaysSum x.rays)) := by
  sep_enter x with hcyl1 hcylS0 hs0Lt hcylScyl hgapL hraysL hstartsL hraysSpec hselL
    hcylW hgapW hselW hportsW htopDW htopNW hopW hopLW hvoutW heoutW hcutW hjoinW hpselW
    hauxW hbaseW hw10
  dsimp only [lcRunOutCJSCost, lcRunOutRaysSum]
  wr_set cuts := lcRunOutCutsList x
  wr_set joins := lcRunOutJoinsList x
  have hcutsL : cuts.length = x.n := by simp [cuts, lcRunOutCutsList, hraysL]
  have hjoinsL : joins.length = x.n := by simp [joins, lcRunOutJoinsList, hraysL]
  have hs0Get : x.cylEnc[1]'hcyl1 = x.s0 := by
    rw [← List.getD_eq_getElem _ 0 hcyl1]; exact hcylS0
  have hscylGet : x.cylEnc[x.s0]'hs0Lt = x.sCyl := by
    rw [← List.getD_eq_getElem _ 0 hs0Lt]; exact hcylScyl
  sep_step; obtain rfl : s0 = x.s0 := hs0.trans hs0Get
  sep_step; obtain rfl : sCyl = x.sCyl := hsCyl.trans hscylGet
  sep_step
  have hdrop0 : ((x.rays.drop 0).map fun P => P.verts.length).sum =
      (x.rays.map fun P => P.verts.length).sum := by simp
  have hdropN : ((x.rays.drop x.n).map fun P => P.verts.length).sum = 0 := by
    rw [← hraysL]; simp
  sep_apply (show Assn.free pCut x.n =
      Assn.list pCut (cuts.take 0 ++ List.replicate (x.n - 0) 0) by simp [Assn.free])
  sep_apply (show Assn.free pJoin x.n =
      Assn.list pJoin (joins.take 0 ++ List.replicate (x.n - 0) 0) by simp [Assn.free])
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[x.n, cylPtr, gapPtr, pSelAll, pPorts, pTopD, pTopNode,
      x.pOpening, x.opLen, x.pVout, x.pEout, pCut, pJoin, pSel, pAuxDesc,
      x.s0, x.sCyl, 9 + 2 * x.sCyl,
      k, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, 0],
     k ≤ x.n,
     160 * ((x.rays.drop k).map fun P => P.verts.length).sum +
       200 * (x.n - k) + 50 * x.n + 180,
     [Assn.list cylPtr x.cylEnc, Assn.list gapPtr x.gapEnc,
      Assn.list pSelAll x.selAll, Assn.list pPorts x.portsMask,
      Assn.list pTopD x.topDMask, Assn.list pTopNode x.topNodeMask,
      Assn.list pCut (cuts.take k ++ List.replicate (x.n - k) 0),
      Assn.list pJoin (joins.take k ++ List.replicate (x.n - k) 0),
      Assn.free pSel x.n, Assn.free pAuxDesc 7]⟩) with ⟨t0, sr0, rl0, c0, j0⟩
  · have hk : k < x.n := by wr_omega
    obtain ⟨hpidLt, hsRGetD, heRGetD, hsRLe, hSlice, hVBounds⟩ := hraysSpec k hk
    wr_set rIdx := x.gapEnc.getD k 0
    wr_set pid := 9 + 2 * x.sCyl + rIdx
    wr_set sRk := x.rayStarts.getD k 0
    wr_set Pk := x.rays.getD k ⟨[], []⟩
    have hrIdxGet : x.gapEnc[k]'(by wr_omega) = rIdx := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hPkGet : x.rays[k]'(by wr_omega) = Pk := (List.getD_eq_getElem _ (⟨[], []⟩ : Path) (by wr_omega)).symm
    have hsRGet : x.cylEnc[pid + 1]'(by wr_omega) = sRk := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hsRGetD
    have heRGet : x.cylEnc[pid + 2]'(by wr_omega) = sRk + Pk.verts.length := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact heRGetD
    have hremStep := rayRemSum_succ x.rays (k := k) (by wr_omega)
    rw [hPkGet] at hremStep
    have hcutLe : bandCutDet Pk x.portsMask ≤ Pk.verts.length :=
      bandCutDet_le_length Pk x.portsMask
    have hcutGet : cuts[k]'(by wr_omega) = bandCutDet Pk x.portsMask := by
      simp [cuts, lcRunOutCutsList, hPkGet]
    have hjoinGet : joins[k]'(by wr_omega) =
        bandJoinDet Pk (bandCutDet Pk x.portsMask) x.topDMask x.topNodeMask := by
      simp [joins, lcRunOutJoinsList, hPkGet]
    sep_step; obtain rfl : t = rIdx := ht.trans hrIdxGet
    sep_step; obtain rfl : t = pid := by assumption
    sep_step; obtain rfl : sR = sRk := hsR.trans hsRGet
    sep_step; obtain rfl : rLen = sRk + Pk.verts.length := hrLen.trans heRGet
    sep_step
    sep_step
    sep_apply (assn_list_split_slice cylPtr x.cylEnc Pk.verts hsRLe hSlice)
    sep_step from (Pk, x.portsMask)
    sep_step from (Pk, bandCutDet Pk x.portsMask, x.topDMask, x.topNodeMask)
    sep_apply (assn_list_split_slice cylPtr x.cylEnc Pk.verts hsRLe hSlice).symm
    sep_step
    sep_step
    · have hcEq : c = bandCutDet Pk x.portsMask := by assumption
      rw [hcEq, ← hcutGet]
      simpa only [hcutsL] using take_rep_set_cjs cuts (i := k) (by wr_omega)
    · have hcEq : c = bandCutDet Pk x.portsMask := by assumption
      have hjEq : j = bandJoinDet Pk (bandCutDet Pk x.portsMask) x.topDMask x.topNodeMask := by
        simpa only [hcEq] using (by assumption : j = _)
      rw [hjEq, ← hjoinGet]
      simpa only [hjoinsL] using take_rep_set_cjs joins (i := k) (by wr_omega)
  · rw [show cuts.take x.n ++ List.replicate (x.n - x.n) 0 = cuts by
        rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← hcutsL, List.take_length],
      show joins.take x.n ++ List.replicate (x.n - x.n) 0 = joins by
        rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← hjoinsL, List.take_length]]
    sep_step from (x.selAll, x.n)
    sep_apply (free7_split pAuxDesc)
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_apply (list7_eq pAuxDesc x.pOpening x.pVout x.pEout pCut pJoin pSel x.opLen)
    sep_run

end MinorDecomp
