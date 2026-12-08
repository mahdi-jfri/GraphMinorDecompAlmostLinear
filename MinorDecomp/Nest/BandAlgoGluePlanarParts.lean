/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePlanarSphere
import MinorDecomp.Nest.BandAlgoSepPack
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: planar band word parts

Parts-level helpers for `lpPackBandWords` (`BandAlgoGluePlanar.lean`):

1. `PlanarBandPackInput`, `lpBandParts`, `lpBandParts_ofDet`, and `encParts_lpBandParts_ofDet`:
   exact match with `planarPicturePartsDet` / `planarPictureWordsDet` (`BandAlgoPlanarDet.lean`).
2. `lpEmitEnc1` and `lpEmitEnc2`: emit 1-word and 2-word literal parts into `encParts ps`.
3. `lpPackBandPartsA`: emits parts `0..12` (`zMask`, `[g]`, `voutMask`, `eoutMask`, `cut0/1`,
   `join0/1`, `enter0/1`, `sel`, `sph0Words`, `sph1Words`).
4. `lpPackBandPartsB`: emits the four fixed-stride inside-mask groups (`inV0`, `inV1`, `inE0`,
   `inE1`) and the seven tail parts (`coreV0/1`, `coreE0/1`, `hostEnc`, `[hole0, hole1]`,
   `[rev0, rev1]`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## Pure parts list and match with `planarPicturePartsDet` / `planarPictureWordsDet` -/

/-- All 13 part groups of a planar band output, matching `planarPicturePartsDet`, together with
the 21 pointers to their tables (entries of `pPtrsA` and `pPtrsB`), so that the postconditions
of `lpPackBandPartsA/B1/B2` and `lpPackBandWords` speak of the same tables as their preconditions. -/
structure PlanarBandPackInput where
  n : ℕ
  m : ℕ
  g : ℕ
  zMask : List ℕ
  voutMask : List ℕ
  eoutMask : List ℕ
  cut0 : List ℕ
  cut1 : List ℕ
  join0 : List ℕ
  join1 : List ℕ
  enter0 : List ℕ
  enter1 : List ℕ
  sel : List ℕ
  sph0Words : List ℕ
  sph1Words : List ℕ
  inV0 : List (List ℕ)
  inV1 : List (List ℕ)
  inE0 : List (List ℕ)
  inE1 : List (List ℕ)
  coreV0 : List ℕ
  coreV1 : List ℕ
  coreE0 : List ℕ
  coreE1 : List ℕ
  hostEnc : List ℕ
  hole0 : ℕ
  hole1 : ℕ
  rev0 : ℕ
  rev1 : ℕ
  pZ : ℕ := 0
  pVout : ℕ := 0
  pEout : ℕ := 0
  pCut0 : ℕ := 0
  pCut1 : ℕ := 0
  pJoin0 : ℕ := 0
  pJoin1 : ℕ := 0
  pEnt0 : ℕ := 0
  pEnt1 : ℕ := 0
  pSel : ℕ := 0
  pSph0 : ℕ := 0
  pSph1 : ℕ := 0
  pInV0 : ℕ := 0
  pInV1 : ℕ := 0
  pInE0 : ℕ := 0
  pInE1 : ℕ := 0
  pCV0 : ℕ := 0
  pCV1 : ℕ := 0
  pCE0 : ℕ := 0
  pCE1 : ℕ := 0
  pHost : ℕ := 0

/-- The flat list of `20 + |inV0| + |inV1| + |inE0| + |inE1|` parts packed by `lpPackBandWords`. -/
def lpBandParts (b : PlanarBandPackInput) : List (List ℕ) :=
  [b.zMask, [b.g], b.voutMask, b.eoutMask,
   b.cut0, b.cut1, b.join0, b.join1, b.enter0, b.enter1, b.sel,
   b.sph0Words, b.sph1Words] ++
  b.inV0 ++ b.inV1 ++ b.inE0 ++ b.inE1 ++
  [b.coreV0, b.coreV1, b.coreE0, b.coreE1, b.hostEnc, [b.hole0, b.hole1], [b.rev0, b.rev1]]

/-- Build a `PlanarBandPackInput` from the deterministic planar pipeline `planarPictureDet I st`. -/
@[expose] noncomputable def PlanarBandPackInput.ofDet (I : Lemma107PlanarInput)
    (st : PlanarStripOut) : PlanarBandPackInput :=
  let pic := planarPictureDet I st
  { n := I.S.graph.n, m := I.S.graph.m, g := pic.cr.g
    zMask := pic.rc2.zMask, voutMask := pic.voutMask, eoutMask := pic.eoutMask
    cut0 := pic.cut0, cut1 := pic.cut1, join0 := pic.join0, join1 := pic.join1
    enter0 := pic.enter0, enter1 := pic.enter1, sel := pic.sel
    sph0Words := lpSphereWords pic.sh.sph0, sph1Words := lpSphereWords pic.sh.sph1
    inV0 := pic.sh.sph0.insideV, inV1 := pic.sh.sph1.insideV
    inE0 := pic.sh.sph0.insideE, inE1 := pic.sh.sph1.insideE
    coreV0 := pic.sh.sph0.coreV, coreV1 := pic.sh.sph1.coreV
    coreE0 := pic.sh.sph0.coreE, coreE1 := pic.sh.sph1.coreE
    hostEnc := pic.sh.host.encode
    hole0 := pic.sh.hole0, hole1 := pic.sh.hole1
    rev0 := pic.sh.rev0.toNat, rev1 := pic.sh.rev1.toNat }

theorem lpBandParts_ofDet (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    lpBandParts (PlanarBandPackInput.ofDet I st) = planarPicturePartsDet I st := by
  simp [lpBandParts, PlanarBandPackInput.ofDet, planarPicturePartsDet, List.append_assoc]

theorem encParts_lpBandParts_ofDet (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    encParts (lpBandParts (PlanarBandPackInput.ofDet I st)) = planarPictureWordsDet I st := by
  rw [lpBandParts_ofDet]; rfl

theorem lpBandParts_length (b : PlanarBandPackInput) :
    (lpBandParts b).length = 20 + b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length := by
  simp only [lpBandParts, List.length_append, List.length_cons, List.length_nil]
  wr_omega

theorem lpBandParts_encParts_length (b : PlanarBandPackInput) :
    (encParts (lpBandParts b)).length =
      (lpBandParts b).length + 2 +
      (b.zMask.length + 1 + b.voutMask.length + b.eoutMask.length +
       b.cut0.length + b.cut1.length + b.join0.length + b.join1.length +
       b.enter0.length + b.enter1.length + b.sel.length +
       b.sph0Words.length + b.sph1Words.length) +
      (b.inV0.flatten.length + b.inV1.flatten.length +
       b.inE0.flatten.length + b.inE1.flatten.length +
       b.coreV0.length + b.coreV1.length + b.coreE0.length + b.coreE1.length +
       b.hostEnc.length + 4) := by
  rw [encParts_length, ← List.length_flatten]
  unfold lpBandParts
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.length_append,
    List.length_cons, List.length_nil]
  wr_omega

/-- The 15 scalar metadata words passed to `lpPackBandWords` in `pLens`. -/
@[expose] def lpBandLens (b : PlanarBandPackInput) : List ℕ :=
  [b.n, b.m, b.g, b.cut0.length, b.cut1.length, b.sel.length,
   b.sph0Words.length, b.sph1Words.length, b.inV0.length, b.inV1.length,
   b.hostEnc.length, b.hole0, b.hole1, b.rev0, b.rev1]

/-- Well-formedness of lengths of a `PlanarBandPackInput`. -/
@[expose] def PlanarBandPackInput.ValidLens (b : PlanarBandPackInput) : Prop :=
  b.zMask.length = b.n ∧ b.voutMask.length = b.n ∧ b.eoutMask.length = b.m ∧
  b.join0.length = b.cut0.length ∧ b.enter0.length = b.cut0.length ∧
  b.join1.length = b.cut1.length ∧ b.enter1.length = b.cut1.length ∧
  b.inE0.length = b.inV0.length ∧ b.inE1.length = b.inV1.length ∧
  (∀ v ∈ b.inV0, v.length = b.n) ∧ (∀ v ∈ b.inV1, v.length = b.n) ∧
  (∀ e ∈ b.inE0, e.length = b.m) ∧ (∀ e ∈ b.inE1, e.length = b.m) ∧
  b.coreV0.length = b.n ∧ b.coreV1.length = b.n ∧
  b.coreE0.length = b.m ∧ b.coreE1.length = b.m

end

private lemma lpBandParts_getD_inV0 (b : PlanarBandPackInput) {i : ℕ} (hi : i < b.inV0.length) :
    (lpBandParts b).getD (13 + i) [] = b.inV0[i]'hi := by
  unfold lpBandParts; simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, show 13 + i - 13 = i by wr_omega]
  rw [List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]

private lemma lpBandParts_getD_inV1 (b : PlanarBandPackInput) {i : ℕ} (hi : i < b.inV1.length) :
    (lpBandParts b).getD (13 + b.inV0.length + i) [] = b.inV1[i]'hi := by
  unfold lpBandParts; simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getD_append_right _ _ _ _ (by wr_omega),
    show 13 + b.inV0.length + i - 13 - b.inV0.length = i by wr_omega,
    List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]

private lemma lpBandParts_getD_inE0 (b : PlanarBandPackInput) {i : ℕ} (hi : i < b.inE0.length) :
    (lpBandParts b).getD (13 + b.inV0.length + b.inV1.length + i) [] = b.inE0[i]'hi := by
  unfold lpBandParts; simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getD_append_right _ _ _ _ (by wr_omega), List.getD_append_right _ _ _ _ (by wr_omega),
    show 13 + b.inV0.length + b.inV1.length + i - 13 - b.inV0.length - b.inV1.length = i by wr_omega,
    List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]

private lemma lpBandParts_getD_inE1 (b : PlanarBandPackInput) {i : ℕ} (hi : i < b.inE1.length) :
    (lpBandParts b).getD (13 + b.inV0.length + b.inV1.length + b.inE0.length + i) [] =
      b.inE1[i]'hi := by
  unfold lpBandParts; simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getD_append_right _ _ _ _ (by wr_omega), List.getD_append_right _ _ _ _ (by wr_omega),
    List.getD_append_right _ _ _ _ (by wr_omega),
    show 13 + b.inV0.length + b.inV1.length + b.inE0.length + i - 13 - b.inV0.length -
      b.inV1.length - b.inE0.length = i by wr_omega,
    List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]

private lemma lpBandParts_getD_tail (b : PlanarBandPackInput) (t : ℕ) :
    (lpBandParts b).getD (13 + b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length + t) [] =
      ([b.coreV0, b.coreV1, b.coreE0, b.coreE1, b.hostEnc,
        [b.hole0, b.hole1], [b.rev0, b.rev1]] : List (List ℕ)).getD t [] := by
  unfold lpBandParts; simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getD_append_right _ _ _ _ (by wr_omega), List.getD_append_right _ _ _ _ (by wr_omega),
    List.getD_append_right _ _ _ _ (by wr_omega), List.getD_append_right _ _ _ _ (by wr_omega),
    show 13 + b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length + t - 13 -
      b.inV0.length - b.inV1.length - b.inE0.length - b.inE1.length = t by wr_omega]

/-! ## 1. `lpEmitEnc1` and `lpEmitEnc2`: 1-word and 2-word literal parts -/

@[expose] public section

/-- Write `[v0]` as part `j` of `encParts ps` and return `cur + 1`. -/
wram_def lpEmitEnc1 (pOut, j, cur, v0) {
  mem[pOut + (j + 1)] := cur
  mem[pOut + cur] := v0
  return cur + 1
}

/-- Specification of `lpEmitEnc1`. -/
def lpEmitEnc1Spec (w : ℕ) : Spec (List (List ℕ) × ℕ × ℕ) where
  pre := fun (ps, j, v0) args =>
    ⨆ (pOut : ℕ),
      ⌜args = [pOut, j, partStart ps j, v0] ∧
        j < ps.length ∧ ps.getD j [] = [v0] ∧
        pOut + (encParts ps).length < 2 ^ w ∧ v0 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pOut (l131EncHdrPref ps j) *
      Assn.list (pOut + (ps.length + 2)) (ps.take j).flatten *
      Assn.free (pOut + partStart ps j) ((encParts ps).length - partStart ps j)
  post := fun (ps, j, v0) args ret =>
    ⨆ (pOut : ℕ),
      ⌜args = [pOut, j, partStart ps j, v0] ∧ ret = partStart ps (j + 1)⌝ *
      Assn.list pOut (l131EncHdrPref ps (j + 1)) *
      Assn.list (pOut + (ps.length + 2)) (ps.take (j + 1)).flatten *
      Assn.free (pOut + partStart ps (j + 1)) ((encParts ps).length - partStart ps (j + 1))

/-- Cost of `lpEmitEnc1`: constant `40`. -/
def lpEmitEnc1Cost : ℕ := 40

/-- Write `[v0, v1]` as part `j` of `encParts ps` and return `cur + 2`. -/
wram_def lpEmitEnc2 (pOut, j, cur, v0, v1) {
  mem[pOut + (j + 1)] := cur
  mem[pOut + cur] := v0
  mem[pOut + (cur + 1)] := v1
  return cur + 2
}

/-- Specification of `lpEmitEnc2`. -/
def lpEmitEnc2Spec (w : ℕ) : Spec (List (List ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (ps, j, v0, v1) args =>
    ⨆ (pOut : ℕ),
      ⌜args = [pOut, j, partStart ps j, v0, v1] ∧
        j < ps.length ∧ ps.getD j [] = [v0, v1] ∧
        pOut + (encParts ps).length < 2 ^ w ∧ v0 < 2 ^ w ∧ v1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pOut (l131EncHdrPref ps j) *
      Assn.list (pOut + (ps.length + 2)) (ps.take j).flatten *
      Assn.free (pOut + partStart ps j) ((encParts ps).length - partStart ps j)
  post := fun (ps, j, v0, v1) args ret =>
    ⨆ (pOut : ℕ),
      ⌜args = [pOut, j, partStart ps j, v0, v1] ∧ ret = partStart ps (j + 1)⌝ *
      Assn.list pOut (l131EncHdrPref ps (j + 1)) *
      Assn.list (pOut + (ps.length + 2)) (ps.take (j + 1)).flatten *
      Assn.free (pOut + partStart ps (j + 1)) ((encParts ps).length - partStart ps (j + 1))

/-- Cost of `lpEmitEnc2`: constant `50`. -/
def lpEmitEnc2Cost : ℕ := 50

end

set_option maxHeartbeats 4000000 in
public theorem lpEmitEnc1_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpEmitEnc1) :
    Meets w p fn ((lpEmitEnc1Spec w).withCost fun _ _ => lpEmitEnc1Cost) := by
  sep_enter x with hj heq hpOut hv0 hw1
  rcases x with ⟨ps, j, v0⟩
  dsimp only [lpEmitEnc1Cost] at *
  have hpsj : ps[j]'hj = [v0] := by rw [← List.getD_eq_getElem _ _ hj]; exact heq
  have hlen : (ps[j]'hj).length = 1 := by rw [hpsj]; rfl
  have hhdrL : (l131EncHdrPref ps j).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have hps_succ : partStart ps (j + 1) = partStart ps j + 1 := by
    rw [partStart_succ ps hj, List.getD_eq_getElem _ _ hj, hlen]
  have hps_le : partStart ps (j + 1) ≤ (encParts ps).length := partStart_le_encParts ps (j + 1)
  have hps0_le : partStart ps j ≤ (encParts ps).length := partStart_le_encParts ps j
  sep_words
  sep_step
  rw [l131EncHdrPref_set_step ps (by wr_omega)]
  sep_apply (show Assn.free (pOut + partStart ps j) ((encParts ps).length - partStart ps j) =
      Assn.list (pOut + partStart ps j) (List.replicate 1 0) *
      Assn.free (pOut + partStart ps (j + 1)) ((encParts ps).length - partStart ps (j + 1)) by
    have h := assn_encParts_step pOut ps hj; rw [hlen] at h; exact h)
  sep_step
  sep_apply (show Assn.list (pOut + partStart ps j) ((List.replicate 1 0).set 0 v0) =
      Assn.list (pOut + partStart ps j) (ps[j]'hj) by rw [hpsj]; rfl)
  sep_apply (assn_encParts_append_part pOut ps hj)
  sep_run

set_option maxHeartbeats 4000000 in
public theorem lpEmitEnc2_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpEmitEnc2) :
    Meets w p fn ((lpEmitEnc2Spec w).withCost fun _ _ => lpEmitEnc2Cost) := by
  sep_enter x with hj heq hpOut hv0 hv1 hw2
  rcases x with ⟨ps, j, v0, v1⟩
  dsimp only [lpEmitEnc2Cost] at *
  have hpsj : ps[j]'hj = [v0, v1] := by rw [← List.getD_eq_getElem _ _ hj]; exact heq
  have hlen : (ps[j]'hj).length = 2 := by rw [hpsj]; rfl
  have hhdrL : (l131EncHdrPref ps j).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have hps_succ : partStart ps (j + 1) = partStart ps j + 2 := by
    rw [partStart_succ ps hj, List.getD_eq_getElem _ _ hj, hlen]
  have hps_le : partStart ps (j + 1) ≤ (encParts ps).length := partStart_le_encParts ps (j + 1)
  have hps0_le : partStart ps j ≤ (encParts ps).length := partStart_le_encParts ps j
  sep_words
  sep_step
  rw [l131EncHdrPref_set_step ps (by wr_omega)]
  sep_apply (show Assn.free (pOut + partStart ps j) ((encParts ps).length - partStart ps j) =
      Assn.list (pOut + partStart ps j) (List.replicate 2 0) *
      Assn.free (pOut + partStart ps (j + 1)) ((encParts ps).length - partStart ps (j + 1)) by
    rw [← hlen]; exact assn_encParts_step pOut ps hj)
  sep_step
  sep_step
  sep_apply (show Assn.list (pOut + partStart ps j) (((List.replicate 2 0).set 0 v0).set 1 v1) =
      Assn.list (pOut + partStart ps j) (ps[j]'hj) by rw [hpsj]; rfl)
  sep_apply (assn_encParts_append_part pOut ps hj)
  sep_run

/-! ## 2. `lpPackBandPartsA`: emit parts `0..12` -/

@[expose] public section

/-- Emit parts `0..12` of `lpBandParts b` (`zMask`, `[g]`, `voutMask`, `eoutMask`, `cut0/1`,
`join0/1`, `enter0/1`, `sel`, `sph0Words`, `sph1Words`), returning `partStart ps 13`. -/
wram_def lpPackBandPartsA (emitPart emitEnc1 : ℕ) (pPtrsA, pLens, pOut, cur0) {
  n := mem[pLens + 0]
  m := mem[pLens + 1]
  g := mem[pLens + 2]
  nG0 := mem[pLens + 3]
  nG1 := mem[pLens + 4]
  nSel := mem[pLens + 5]
  lS0 := mem[pLens + 6]
  lS1 := mem[pLens + 7]
  p := mem[pPtrsA + 0]
  cur := emitPart(pOut, 0, cur0, p, 0, n)
  cur := emitEnc1(pOut, 1, cur, g)
  p := mem[pPtrsA + 1]
  cur := emitPart(pOut, 2, cur, p, 0, n)
  p := mem[pPtrsA + 2]
  cur := emitPart(pOut, 3, cur, p, 0, m)
  p := mem[pPtrsA + 3]
  cur := emitPart(pOut, 4, cur, p, 0, nG0)
  p := mem[pPtrsA + 4]
  cur := emitPart(pOut, 5, cur, p, 0, nG1)
  p := mem[pPtrsA + 5]
  cur := emitPart(pOut, 6, cur, p, 0, nG0)
  p := mem[pPtrsA + 6]
  cur := emitPart(pOut, 7, cur, p, 0, nG1)
  p := mem[pPtrsA + 7]
  cur := emitPart(pOut, 8, cur, p, 0, nG0)
  p := mem[pPtrsA + 8]
  cur := emitPart(pOut, 9, cur, p, 0, nG1)
  p := mem[pPtrsA + 9]
  cur := emitPart(pOut, 10, cur, p, 0, nSel)
  p := mem[pPtrsA + 10]
  cur := emitPart(pOut, 11, cur, p, 0, lS0)
  p := mem[pPtrsA + 11]
  cur := emitPart(pOut, 12, cur, p, 0, lS1)
  return cur
}

/-- Specification of `lpPackBandPartsA`. The 12 table pointers stay fixed via `b`. -/
def lpPackBandPartsASpec (w : ℕ) : Spec PlanarBandPackInput where
  pre := fun b args =>
    let ps := lpBandParts b
    let pZ := b.pZ
    let pVout := b.pVout
    let pEout := b.pEout
    let pCut0 := b.pCut0
    let pCut1 := b.pCut1
    let pJoin0 := b.pJoin0
    let pJoin1 := b.pJoin1
    let pEnt0 := b.pEnt0
    let pEnt1 := b.pEnt1
    let pSel := b.pSel
    let pSph0 := b.pSph0
    let pSph1 := b.pSph1
    ⨆ (pPtrsA : ℕ) (pLens : ℕ) (pOut : ℕ),
      ⌜args = [pPtrsA, pLens, pOut, partStart ps 0] ∧ b.ValidLens ∧
        pPtrsA + 12 < 2 ^ w ∧ pLens + 15 < 2 ^ w ∧ pOut + (encParts ps).length < 2 ^ w ∧
        pZ + b.zMask.length < 2 ^ w ∧ pVout + b.voutMask.length < 2 ^ w ∧
        pEout + b.eoutMask.length < 2 ^ w ∧ pCut0 + b.cut0.length < 2 ^ w ∧
        pCut1 + b.cut1.length < 2 ^ w ∧ pJoin0 + b.join0.length < 2 ^ w ∧
        pJoin1 + b.join1.length < 2 ^ w ∧ pEnt0 + b.enter0.length < 2 ^ w ∧
        pEnt1 + b.enter1.length < 2 ^ w ∧ pSel + b.sel.length < 2 ^ w ∧
        pSph0 + b.sph0Words.length < 2 ^ w ∧ pSph1 + b.sph1Words.length < 2 ^ w ∧
        b.g < 2 ^ w ∧ 15 < 2 ^ w⌝ *
      Assn.list pPtrsA [pZ, pVout, pEout, pCut0, pCut1, pJoin0, pJoin1, pEnt0, pEnt1, pSel, pSph0, pSph1] *
      Assn.list pLens (lpBandLens b) *
      Assn.list pZ b.zMask * Assn.list pVout b.voutMask * Assn.list pEout b.eoutMask *
      Assn.list pCut0 b.cut0 * Assn.list pCut1 b.cut1 *
      Assn.list pJoin0 b.join0 * Assn.list pJoin1 b.join1 *
      Assn.list pEnt0 b.enter0 * Assn.list pEnt1 b.enter1 *
      Assn.list pSel b.sel * Assn.list pSph0 b.sph0Words * Assn.list pSph1 b.sph1Words *
      Assn.list pOut (l131EncHdrPref ps 0) *
      Assn.list (pOut + (ps.length + 2)) (ps.take 0).flatten *
      Assn.free (pOut + partStart ps 0) ((encParts ps).length - partStart ps 0)
  post := fun b args ret =>
    let ps := lpBandParts b
    let pZ := b.pZ
    let pVout := b.pVout
    let pEout := b.pEout
    let pCut0 := b.pCut0
    let pCut1 := b.pCut1
    let pJoin0 := b.pJoin0
    let pJoin1 := b.pJoin1
    let pEnt0 := b.pEnt0
    let pEnt1 := b.pEnt1
    let pSel := b.pSel
    let pSph0 := b.pSph0
    let pSph1 := b.pSph1
    ⨆ (pPtrsA : ℕ) (pLens : ℕ) (pOut : ℕ),
      ⌜args = [pPtrsA, pLens, pOut, partStart ps 0] ∧ ret = partStart ps 13⌝ *
      Assn.list pPtrsA [pZ, pVout, pEout, pCut0, pCut1, pJoin0, pJoin1, pEnt0, pEnt1, pSel, pSph0, pSph1] *
      Assn.list pLens (lpBandLens b) *
      Assn.list pZ b.zMask * Assn.list pVout b.voutMask * Assn.list pEout b.eoutMask *
      Assn.list pCut0 b.cut0 * Assn.list pCut1 b.cut1 *
      Assn.list pJoin0 b.join0 * Assn.list pJoin1 b.join1 *
      Assn.list pEnt0 b.enter0 * Assn.list pEnt1 b.enter1 *
      Assn.list pSel b.sel * Assn.list pSph0 b.sph0Words * Assn.list pSph1 b.sph1Words *
      Assn.list pOut (l131EncHdrPref ps 13) *
      Assn.list (pOut + (ps.length + 2)) (ps.take 13).flatten *
      Assn.free (pOut + partStart ps 13) ((encParts ps).length - partStart ps 13)

/-- Cost of `lpPackBandPartsA`: linear in the total length of parts `0..12`. -/
def lpPackBandPartsACost (b : PlanarBandPackInput) : ℕ :=
  45 * (b.zMask.length + b.voutMask.length + b.eoutMask.length +
        b.cut0.length + b.cut1.length + b.join0.length + b.join1.length +
        b.enter0.length + b.enter1.length + b.sel.length +
        b.sph0Words.length + b.sph1Words.length) + 1200

end

set_option maxHeartbeats 1500000 in
public theorem lpPackBandPartsA_meets {w : ℕ} {p : Program} {fn emitPart emitEnc1 : ℕ}
    (hp : p.procs[fn]? = some (lpPackBandPartsA emitPart emitEnc1))
    (hpart : Meets w p emitPart ((lpEmitEncPartSpec w).withCost fun x _ => lpEmitEncPartCost x.len))
    (henc1 : Meets w p emitEnc1 ((lpEmitEnc1Spec w).withCost fun _ _ => lpEmitEnc1Cost)) :
    Meets w p fn ((lpPackBandPartsASpec w).withCost fun b _ => lpPackBandPartsACost b) := by
  sep_enter b with hVL hpPA hpL hpOut hpZ hpVo hpEo hpC0 hpC1 hpJ0 hpJ1 hpE0 hpE1 hpSl hpS0 hpS1 hg h15
  obtain ⟨hzL, hvoL, heoL, hj0L, he0L, hj1L, he1L, _, _, _, _, _, _, _, _, _, _⟩ := hVL
  dsimp only [lpPackBandPartsACost] at *
  wr_set ps := lpBandParts b with hpsdef
  have hpsL : 20 ≤ ps.length := by rw [hpsdef, lpBandParts_length]; wr_omega
  have hg0 : (b.zMask.drop 0).take b.n = ps.getD 0 [] := by rw [← hzL]; simp [hpsdef, lpBandParts]
  have hg1 : ps.getD 1 [] = [b.g] := rfl
  have hg2 : (b.voutMask.drop 0).take b.n = ps.getD 2 [] := by rw [← hvoL]; simp [hpsdef, lpBandParts]
  have hg3 : (b.eoutMask.drop 0).take b.m = ps.getD 3 [] := by rw [← heoL]; simp [hpsdef, lpBandParts]
  have hg4 : (b.cut0.drop 0).take b.cut0.length = ps.getD 4 [] := by simp [hpsdef, lpBandParts]
  have hg5 : (b.cut1.drop 0).take b.cut1.length = ps.getD 5 [] := by simp [hpsdef, lpBandParts]
  have hg6 : (b.join0.drop 0).take b.cut0.length = ps.getD 6 [] := by rw [← hj0L]; simp [hpsdef, lpBandParts]
  have hg7 : (b.join1.drop 0).take b.cut1.length = ps.getD 7 [] := by rw [← hj1L]; simp [hpsdef, lpBandParts]
  have hg8 : (b.enter0.drop 0).take b.cut0.length = ps.getD 8 [] := by rw [← he0L]; simp [hpsdef, lpBandParts]
  have hg9 : (b.enter1.drop 0).take b.cut1.length = ps.getD 9 [] := by rw [← he1L]; simp [hpsdef, lpBandParts]
  have hg10 : (b.sel.drop 0).take b.sel.length = ps.getD 10 [] := by simp [hpsdef, lpBandParts]
  have hg11 : (b.sph0Words.drop 0).take b.sph0Words.length = ps.getD 11 [] := by simp [hpsdef, lpBandParts]
  have hg12 : (b.sph1Words.drop 0).take b.sph1Words.length = ps.getD 12 [] := by simp [hpsdef, lpBandParts]
  clear_value ps
  sep_words
  refine se_abstract_post fun Q' hQ => ?_
  -- Phase 1: 8 loads from `pLens` (index 1) over 2 atoms.
  refine se_hide_mask [false, true] fun H0 hH0 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH0 ⊢
  sep_apply (show Assn.list pLens (lpBandLens b) =
      Assn.list pLens [b.n, b.m, b.g, b.cut0.length, b.cut1.length, b.sel.length,
        b.sph0Words.length, b.sph1Words.length, b.inV0.length, b.inV1.length,
        b.hostEnc.length, b.hole0, b.hole1, b.rev0, b.rev1] from rfl)
  iterate 8 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn hm hg_1 hnG0 hnG1 hnSel hlS0 hlS1
  subst n m g nG0 nG1 nSel lS0 lS1
  sep_apply (show Assn.list pLens [b.n, b.m, b.g, b.cut0.length, b.cut1.length, b.sel.length,
        b.sph0Words.length, b.sph1Words.length, b.inV0.length, b.inV1.length,
        b.hostEnc.length, b.hole0, b.hole1, b.rev0, b.rev1] =
      Assn.list pLens (lpBandLens b) from rfl)
  refine se_unpack_idx 1 rfl hH0 ?_; clear hH0
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Phase 2: Group 1 (parts 0..4), 9 atoms.
  refine se_hide_mask
    [false, true, true, true, true, true, false, false, false, false, false, false, false, false,
     true, true, true] fun H1 hH1 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH1 ⊢
  sep_step; simp only [List.getElem_cons_zero] at hp_1; subst p_1
  sep_step from (⟨ps, 0, b.zMask, 0, b.n⟩ : EmitEncPartInput)
  sep_step from (ps, 1, b.g)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 2, b.voutMask, 0, b.n⟩ : EmitEncPartInput)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 3, b.eoutMask, 0, b.m⟩ : EmitEncPartInput)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 4, b.cut0, 0, b.cut0.length⟩ : EmitEncPartInput)
  refine se_unpack_idx 1 rfl hH1 ?_; clear hH1
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Phase 3: Group 2 (parts 5..8), 9 atoms.
  refine se_hide_mask
    [true, false, true, true, true, true, false, false, false, false, false, false, false, false,
     true, true, true] fun H2 hH2 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH2 ⊢
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 5, b.cut1, 0, b.cut1.length⟩ : EmitEncPartInput)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 6, b.join0, 0, b.cut0.length⟩ : EmitEncPartInput)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 7, b.join1, 0, b.cut1.length⟩ : EmitEncPartInput)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 8, b.enter0, 0, b.cut0.length⟩ : EmitEncPartInput)
  refine se_unpack_idx 1 rfl hH2 ?_; clear hH2
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Phase 4: Group 3 (parts 9..12), 9 atoms.
  refine se_hide_mask
    [true, false, true, true, true, true, false, false, false, false, false, false, false, false,
     true, true, true] fun H3 hH3 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH3 ⊢
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 9, b.enter1, 0, b.cut1.length⟩ : EmitEncPartInput)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 10, b.sel, 0, b.sel.length⟩ : EmitEncPartInput)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 11, b.sph0Words, 0, b.sph0Words.length⟩ : EmitEncPartInput)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 12, b.sph1Words, 0, b.sph1Words.length⟩ : EmitEncPartInput)
  refine se_unpack_idx 1 rfl hH3 ?_; clear hH3
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  rw [hQ, ← hpsdef]
  dsimp only [lpEmitEncPartCost, lpEmitEnc1Cost]
  sep_run

/-! ## 3. `lpPackBandPartsB1` and `lpPackBandPartsB2`: emit inside-mask groups and tail parts -/

@[expose] public section

/-- Emit the four fixed-stride inside-mask groups (`inV0`, `inV1`, `inE0`, `inE1`) of
`lpBandParts b`, returning `partStart ps (13 + |inV0| + |inV1| + |inE0| + |inE1|)`. -/
wram_def lpPackBandPartsB1 (emitFixed : ℕ) (pPtrsB, pLens, pOut, cur0) {
  n := mem[pLens + 0]
  m := mem[pLens + 1]
  nL0 := mem[pLens + 8]
  nL1 := mem[pLens + 9]
  j := 13
  p := mem[pPtrsB + 0]
  cur := emitFixed(pOut, j, cur0, p, nL0, n)
  j := j + nL0
  p := mem[pPtrsB + 1]
  cur := emitFixed(pOut, j, cur, p, nL1, n)
  j := j + nL1
  p := mem[pPtrsB + 2]
  cur := emitFixed(pOut, j, cur, p, nL0, m)
  j := j + nL0
  p := mem[pPtrsB + 3]
  cur := emitFixed(pOut, j, cur, p, nL1, m)
  return cur
}

/-- Specification of `lpPackBandPartsB1`. The 4 table pointers stay fixed via `b`. -/
def lpPackBandPartsB1Spec (w : ℕ) : Spec PlanarBandPackInput where
  pre := fun b args =>
    let ps := lpBandParts b
    let pInV0 := b.pInV0
    let pInV1 := b.pInV1
    let pInE0 := b.pInE0
    let pInE1 := b.pInE1
    ⨆ (pPtrsB : ℕ) (pLens : ℕ) (pOut : ℕ),
      ⌜args = [pPtrsB, pLens, pOut, partStart ps 13] ∧ b.ValidLens ∧
        pPtrsB + 4 < 2 ^ w ∧ pLens + 15 < 2 ^ w ∧ pOut + (encParts ps).length < 2 ^ w ∧
        pInV0 + b.inV0.flatten.length < 2 ^ w ∧ pInV1 + b.inV1.flatten.length < 2 ^ w ∧
        pInE0 + b.inE0.flatten.length < 2 ^ w ∧ pInE1 + b.inE1.flatten.length < 2 ^ w ∧
        15 < 2 ^ w⌝ *
      Assn.list pPtrsB [pInV0, pInV1, pInE0, pInE1] *
      Assn.list pLens (lpBandLens b) *
      Assn.list pInV0 b.inV0.flatten * Assn.list pInV1 b.inV1.flatten *
      Assn.list pInE0 b.inE0.flatten * Assn.list pInE1 b.inE1.flatten *
      Assn.list pOut (l131EncHdrPref ps 13) *
      Assn.list (pOut + (ps.length + 2)) (ps.take 13).flatten *
      Assn.free (pOut + partStart ps 13) ((encParts ps).length - partStart ps 13)
  post := fun b args ret =>
    let ps := lpBandParts b
    let jC := 13 + b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length
    let pInV0 := b.pInV0
    let pInV1 := b.pInV1
    let pInE0 := b.pInE0
    let pInE1 := b.pInE1
    ⨆ (pPtrsB : ℕ) (pLens : ℕ) (pOut : ℕ),
      ⌜args = [pPtrsB, pLens, pOut, partStart ps 13] ∧ ret = partStart ps jC⌝ *
      Assn.list pPtrsB [pInV0, pInV1, pInE0, pInE1] *
      Assn.list pLens (lpBandLens b) *
      Assn.list pInV0 b.inV0.flatten * Assn.list pInV1 b.inV1.flatten *
      Assn.list pInE0 b.inE0.flatten * Assn.list pInE1 b.inE1.flatten *
      Assn.list pOut (l131EncHdrPref ps jC) *
      Assn.list (pOut + (ps.length + 2)) (ps.take jC).flatten *
      Assn.free (pOut + partStart ps jC) ((encParts ps).length - partStart ps jC)

/-- Cost of `lpPackBandPartsB1`. -/
def lpPackBandPartsB1Cost (b : PlanarBandPackInput) : ℕ :=
  45 * (b.inV0.flatten.length + b.inV1.flatten.length +
        b.inE0.flatten.length + b.inE1.flatten.length) +
  120 * (b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length) + 350

/-- Emit the seven tail parts (`coreV0/1`, `coreE0/1`, `hostEnc`, `[hole0, hole1]`, `[rev0, rev1]`)
of `lpBandParts b`, returning `partStart ps ps.length`. -/
wram_def lpPackBandPartsB2 (emitPart emitEnc2 : ℕ) (pPtrsB2, pLens, pOut, jC, cur0) {
  n := mem[pLens + 0]
  m := mem[pLens + 1]
  lHost := mem[pLens + 10]
  hole0 := mem[pLens + 11]
  hole1 := mem[pLens + 12]
  rev0 := mem[pLens + 13]
  rev1 := mem[pLens + 14]
  p := mem[pPtrsB2 + 0]
  cur := emitPart(pOut, jC, cur0, p, 0, n)
  p := mem[pPtrsB2 + 1]
  cur := emitPart(pOut, jC + 1, cur, p, 0, n)
  p := mem[pPtrsB2 + 2]
  cur := emitPart(pOut, jC + 2, cur, p, 0, m)
  p := mem[pPtrsB2 + 3]
  cur := emitPart(pOut, jC + 3, cur, p, 0, m)
  p := mem[pPtrsB2 + 4]
  cur := emitPart(pOut, jC + 4, cur, p, 0, lHost)
  cur := emitEnc2(pOut, jC + 5, cur, hole0, hole1)
  cur := emitEnc2(pOut, jC + 6, cur, rev0, rev1)
  return cur
}

/-- Specification of `lpPackBandPartsB2`. The 5 table pointers stay fixed via `b`. -/
def lpPackBandPartsB2Spec (w : ℕ) : Spec PlanarBandPackInput where
  pre := fun b args =>
    let ps := lpBandParts b
    let jC := 13 + b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length
    let pCV0 := b.pCV0
    let pCV1 := b.pCV1
    let pCE0 := b.pCE0
    let pCE1 := b.pCE1
    let pHost := b.pHost
    ⨆ (pPtrsB2 : ℕ) (pLens : ℕ) (pOut : ℕ),
      ⌜args = [pPtrsB2, pLens, pOut, jC, partStart ps jC] ∧ b.ValidLens ∧
        pPtrsB2 + 5 < 2 ^ w ∧ pLens + 15 < 2 ^ w ∧ pOut + (encParts ps).length < 2 ^ w ∧
        pCV0 + b.coreV0.length < 2 ^ w ∧ pCV1 + b.coreV1.length < 2 ^ w ∧
        pCE0 + b.coreE0.length < 2 ^ w ∧ pCE1 + b.coreE1.length < 2 ^ w ∧
        pHost + b.hostEnc.length < 2 ^ w ∧
        b.hole0 < 2 ^ w ∧ b.hole1 < 2 ^ w ∧ b.rev0 < 2 ^ w ∧ b.rev1 < 2 ^ w ∧ 15 < 2 ^ w⌝ *
      Assn.list pPtrsB2 [pCV0, pCV1, pCE0, pCE1, pHost] *
      Assn.list pLens (lpBandLens b) *
      Assn.list pCV0 b.coreV0 * Assn.list pCV1 b.coreV1 *
      Assn.list pCE0 b.coreE0 * Assn.list pCE1 b.coreE1 *
      Assn.list pHost b.hostEnc *
      Assn.list pOut (l131EncHdrPref ps jC) *
      Assn.list (pOut + (ps.length + 2)) (ps.take jC).flatten *
      Assn.free (pOut + partStart ps jC) ((encParts ps).length - partStart ps jC)
  post := fun b args ret =>
    let ps := lpBandParts b
    let jC := 13 + b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length
    let pCV0 := b.pCV0
    let pCV1 := b.pCV1
    let pCE0 := b.pCE0
    let pCE1 := b.pCE1
    let pHost := b.pHost
    ⨆ (pPtrsB2 : ℕ) (pLens : ℕ) (pOut : ℕ),
      ⌜args = [pPtrsB2, pLens, pOut, jC, partStart ps jC] ∧ ret = partStart ps ps.length⌝ *
      Assn.list pPtrsB2 [pCV0, pCV1, pCE0, pCE1, pHost] *
      Assn.list pLens (lpBandLens b) *
      Assn.list pCV0 b.coreV0 * Assn.list pCV1 b.coreV1 *
      Assn.list pCE0 b.coreE0 * Assn.list pCE1 b.coreE1 *
      Assn.list pHost b.hostEnc *
      Assn.list pOut (l131EncHdrPref ps ps.length) *
      Assn.list (pOut + (ps.length + 2)) (ps.take ps.length).flatten *
      Assn.free (pOut + partStart ps ps.length) ((encParts ps).length - partStart ps ps.length)

/-- Cost of `lpPackBandPartsB2`. -/
def lpPackBandPartsB2Cost (b : PlanarBandPackInput) : ℕ :=
  45 * (b.coreV0.length + b.coreV1.length + b.coreE0.length + b.coreE1.length +
        b.hostEnc.length) + 600

end

set_option maxHeartbeats 1000000 in
public theorem lpPackBandPartsB1_meets {w : ℕ} {p : Program} {fn emitFixed : ℕ}
    (hp : p.procs[fn]? = some (lpPackBandPartsB1 emitFixed))
    (hfix : Meets w p emitFixed ((lpEmitEncFixedSpec w).withCost fun x _ => lpEmitEncFixedCost x.ls)) :
    Meets w p fn ((lpPackBandPartsB1Spec w).withCost fun b _ => lpPackBandPartsB1Cost b) := by
  sep_enter b with hVL hpPB hpL hpOut hpIV0 hpIV1 hpIE0 hpIE1 h15
  obtain ⟨_, _, _, _, _, _, _, hiE0L, hiE1L, hsV0, hsV1, hsE0, hsE1, _, _, _, _⟩ := hVL
  dsimp only [lpPackBandPartsB1Cost] at *
  wr_set ps := lpBandParts b with hpsdef
  have hpsL : ps.length = 20 + b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length :=
    lpBandParts_length b
  have hpsBnd : ps.length + 2 ≤ (encParts ps).length := by rw [encParts_length]; wr_omega
  have hgV0 : ∀ i (hi : i < b.inV0.length), ps.getD (13 + i) [] = b.inV0[i]'hi :=
    fun i hi => lpBandParts_getD_inV0 b hi
  have hgV1 : ∀ i (hi : i < b.inV1.length), ps.getD (13 + b.inV0.length + i) [] = b.inV1[i]'hi :=
    fun i hi => lpBandParts_getD_inV1 b hi
  have hgE0 : ∀ i (hi : i < b.inE0.length),
      ps.getD (13 + b.inV0.length + b.inV1.length + i) [] = b.inE0[i]'hi :=
    fun i hi => lpBandParts_getD_inE0 b hi
  have hgE1 : ∀ i (hi : i < b.inE1.length),
      ps.getD (13 + b.inV0.length + b.inV1.length + b.inE0.length + i) [] = b.inE1[i]'hi :=
    fun i hi => lpBandParts_getD_inE1 b hi
  clear_value ps
  sep_words
  refine se_abstract_post fun Q' hQ => ?_
  refine se_hide_mask [false, true] fun H0 hH0 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH0 ⊢
  sep_apply (show Assn.list pLens (lpBandLens b) =
      Assn.list pLens [b.n, b.m, b.g, b.cut0.length, b.cut1.length, b.sel.length,
        b.sph0Words.length, b.sph1Words.length, b.inV0.length, b.inV1.length,
        b.hostEnc.length, b.hole0, b.hole1, b.rev0, b.rev1] from rfl)
  iterate 4 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn hm hnL0 hnL1
  subst n m nL0 nL1
  sep_apply (show Assn.list pLens [b.n, b.m, b.g, b.cut0.length, b.cut1.length, b.sel.length,
        b.sph0Words.length, b.sph1Words.length, b.inV0.length, b.inV1.length,
        b.hostEnc.length, b.hole0, b.hole1, b.rev0, b.rev1] =
      Assn.list pLens (lpBandLens b) from rfl)
  sep_step
  refine se_unpack_idx 1 rfl hH0 ?_; clear hH0
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  sep_step; simp only [List.getElem_cons_zero] at hp_1; subst p_1
  sep_step from (⟨ps, 13, b.inV0, b.n⟩ : EmitEncFixedInput)
  sep_step
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 13 + b.inV0.length, b.inV1, b.n⟩ : EmitEncFixedInput)
  sep_step
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 13 + b.inV0.length + b.inV1.length, b.inE0, b.m⟩ : EmitEncFixedInput)
  sep_step
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, 13 + b.inV0.length + b.inV1.length + b.inE0.length, b.inE1, b.m⟩ : EmitEncFixedInput)
  rw [hQ, ← hpsdef]
  dsimp only [lpEmitEncFixedCost]
  sep_run

set_option maxHeartbeats 1000000 in
public theorem lpPackBandPartsB2_meets {w : ℕ} {p : Program} {fn emitPart emitEnc2 : ℕ}
    (hp : p.procs[fn]? = some (lpPackBandPartsB2 emitPart emitEnc2))
    (hpart : Meets w p emitPart ((lpEmitEncPartSpec w).withCost fun x _ => lpEmitEncPartCost x.len))
    (henc2 : Meets w p emitEnc2 ((lpEmitEnc2Spec w).withCost fun _ _ => lpEmitEnc2Cost)) :
    Meets w p fn ((lpPackBandPartsB2Spec w).withCost fun b _ => lpPackBandPartsB2Cost b) := by
  sep_enter b with hVL hpPB hpL hpOut hpCV0 hpCV1 hpCE0 hpCE1 hpH hh0 hh1 hr0 hr1 h15
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcv0L, hcv1L, hce0L, hce1L⟩ := hVL
  dsimp only [lpPackBandPartsB2Cost] at *
  wr_set ps := lpBandParts b with hpsdef
  have hpsL : ps.length = 20 + b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length :=
    lpBandParts_length b
  have hpsBnd : ps.length + 2 ≤ (encParts ps).length := by rw [encParts_length]; wr_omega
  wr_set jC := 13 + b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length with hjCdef
  have hfin : jC + 6 + 1 = ps.length := by wr_omega
  have hgT0 : (b.coreV0.drop 0).take b.n = ps.getD jC [] := by
    rw [← hcv0L]; simpa [jC, hpsdef] using (lpBandParts_getD_tail b 0).symm
  have hgT1 : (b.coreV1.drop 0).take b.n = ps.getD (jC + 1) [] := by
    rw [← hcv1L]; simpa [jC, hpsdef] using (lpBandParts_getD_tail b 1).symm
  have hgT2 : (b.coreE0.drop 0).take b.m = ps.getD (jC + 2) [] := by
    rw [← hce0L]; simpa [jC, hpsdef] using (lpBandParts_getD_tail b 2).symm
  have hgT3 : (b.coreE1.drop 0).take b.m = ps.getD (jC + 3) [] := by
    rw [← hce1L]; simpa [jC, hpsdef] using (lpBandParts_getD_tail b 3).symm
  have hgT4 : (b.hostEnc.drop 0).take b.hostEnc.length = ps.getD (jC + 4) [] := by
    simpa [jC, hpsdef] using (lpBandParts_getD_tail b 4).symm
  have hgT5 : ps.getD (jC + 5) [] = [b.hole0, b.hole1] := by simpa [jC] using lpBandParts_getD_tail b 5
  have hgT6 : ps.getD (jC + 6) [] = [b.rev0, b.rev1] := by simpa [jC] using lpBandParts_getD_tail b 6
  clear_value ps jC
  sep_words
  refine se_abstract_post fun Q' hQ => ?_
  refine se_hide_mask [false, true] fun H0 hH0 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH0 ⊢
  sep_apply (show Assn.list pLens (lpBandLens b) =
      Assn.list pLens [b.n, b.m, b.g, b.cut0.length, b.cut1.length, b.sel.length,
        b.sph0Words.length, b.sph1Words.length, b.inV0.length, b.inV1.length,
        b.hostEnc.length, b.hole0, b.hole1, b.rev0, b.rev1] from rfl)
  iterate 7 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn hm hlHost hhole0 hhole1 hrev0 hrev1
  subst n m lHost hole0 hole1 rev0 rev1
  sep_apply (show Assn.list pLens [b.n, b.m, b.g, b.cut0.length, b.cut1.length, b.sel.length,
        b.sph0Words.length, b.sph1Words.length, b.inV0.length, b.inV1.length,
        b.hostEnc.length, b.hole0, b.hole1, b.rev0, b.rev1] =
      Assn.list pLens (lpBandLens b) from rfl)
  refine se_unpack_idx 1 rfl hH0 ?_; clear hH0
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  sep_step; simp only [List.getElem_cons_zero] at hp_1; subst p_1
  sep_step from (⟨ps, jC, b.coreV0, 0, b.n⟩ : EmitEncPartInput)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, jC + 1, b.coreV1, 0, b.n⟩ : EmitEncPartInput)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, jC + 2, b.coreE0, 0, b.m⟩ : EmitEncPartInput)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, jC + 3, b.coreE1, 0, b.m⟩ : EmitEncPartInput)
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp_1; subst p_1
  sep_step from (⟨ps, jC + 4, b.hostEnc, 0, b.hostEnc.length⟩ : EmitEncPartInput)
  sep_step from (ps, jC + 5, b.hole0, b.hole1)
  sep_step from (ps, jC + 6, b.rev0, b.rev1)
  rw [hQ, ← hpsdef, ← hjCdef, ← hfin]
  dsimp only [lpEmitEncPartCost, lpEmitEnc2Cost]
  sep_run

end MinorDecomp
