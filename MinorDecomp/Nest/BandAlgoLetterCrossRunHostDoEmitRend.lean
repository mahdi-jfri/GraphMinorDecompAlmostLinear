/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoEmitNear
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Emitter Wrapper 4: Projective-Plane Host Rendition (`lcRunHostDoEmitRend`)

Reads `cr.outer_out` from `pCrDesc` and the pasted map / tracking pointers from the 13-word
`lcRunHostCore` summary header `pCore`, then calls `lcRunHostEmitRend` (1 callee call) to assemble
`hs.H.encode` at `pHostEnc` and return `hs.H.encode.length`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Linear cost of `lcRunHostDoEmitRend`. -/
noncomputable def lcRunHostDoEmitRendCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  180000 * lcRunHostSize idx st

/-- One-call descriptor-reading wrapper around `lcRunHostEmitRend`. -/
wram_def lcRunHostDoEmitRend (emitRendP : ℕ) (pCrDesc, pCore, S, pEmitScr, pHostEnc) {
  outerOut := mem[pCrDesc + 31]
  pHMap := mem[pCore + 0]
  pMpA := mem[pCore + 1]
  pMpN := mem[pCore + 3]
  bdryN := mem[pCore + 4]
  gamLen := mem[pCore + 6]
  pOtnA := mem[pCore + 10]
  hLen := emitRendP(pHMap, pMpA, pMpN, pOtnA, outerOut, bdryN,
    pEmitScr, gamLen, pEmitScr + 254 * S, pEmitScr + 252 * S, pHostEnc)
  return hLen
}

/-- Specification of `lcRunHostDoEmitRend`. -/
noncomputable def lcRunHostDoEmitRendSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunCropPtrs) where
  pre := fun (idx, st, ptCr) args =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
    let rest := lcRunHostRestCells idx st
    let restEnc := rest.flatMap Cell.encode
    ⨆ (pCore : ℕ) (pHMap : ℕ) (pEmitScr : ℕ) (pHostEnc : ℕ),
      ⌜args = [ptCr.pDesc, pCore, S, pEmitScr, pHostEnc] ∧
        LcRunHostFacts idx st ∧
        ptCr.Fits idx w ∧
        pHMap + res.1.encode.length < 2 ^ w ∧
        pCore + 38 + 15694 * S < 2 ^ w ∧
        pEmitScr + 280 * S < 2 ^ w ∧
        pHostEnc + 2300 * S < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
      Assn.list pCore [pHMap,
        pCore + 38 + 6268 * S + 3,
        pCore + 38 + 6268 * S + 3 + farA.1.F,
        pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, pCore + 38 + 1757 * S, gt.length,
        pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
        pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
        pCore + 38 + 1627 * S, pCore + 38 + 1629 * S] *
      Assn.list pHMap res.1.encode *
      Assn.list (pCore + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
      Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
        ((List.range near.1.F).map (res.2.2.getD 2 id)) *
      Assn.list (pCore + 38 + 1579 * S) farA.2.2.1 *
      Assn.list pEmitScr (lcRunHostTopNodes idx st) *
      Assn.list (pEmitScr + 252 * S) [rest.length, restEnc.length] *
      Assn.list (pEmitScr + 254 * S) (restEnc ++ List.replicate (20 * S - restEnc.length) 0) *
      Assn.free pHostEnc (2300 * S)
  post := fun (idx, st, ptCr) args ret =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let hs := letterCrossHostDet cr rc2 rf sp
    let S := lcRunHostSize idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
    ⨆ (pCore : ℕ) (pHMap : ℕ) (pEmitScr : ℕ) (pHostEnc : ℕ),
      ⌜args = [ptCr.pDesc, pCore, S, pEmitScr, pHostEnc] ∧
        ret = hs.H.encode.length⌝ *
      Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
      Assn.list pCore [pHMap,
        pCore + 38 + 6268 * S + 3,
        pCore + 38 + 6268 * S + 3 + farA.1.F,
        pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, pCore + 38 + 1757 * S, gt.length,
        pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
        pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
        pCore + 38 + 1627 * S, pCore + 38 + 1629 * S] *
      Assn.list pHMap res.1.encode *
      Assn.list (pCore + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
      Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
        ((List.range near.1.F).map (res.2.2.getD 2 id)) *
      Assn.list (pCore + 38 + 1579 * S) farA.2.2.1 *
      Assn.block pEmitScr gt.length *
      Assn.block (pEmitScr + 252 * S) 2 *
      Assn.block (pEmitScr + 254 * S) (20 * S) *
      Assn.list pHostEnc hs.H.encode *
      Assn.block (pHostEnc + hs.H.encode.length) (2300 * S - hs.H.encode.length)

end

/-! ## Private Kernel-Opaque Abstract Proof -/

private structure DoEmitRendAuxIn where
  er : LcRunHostEmitRendIn
  S : ℕ
  DCr : List ℕ
  DHdr : List ℕ
  pCrDesc : ℕ
  pCore : ℕ
  pEmitScr : ℕ
  pHostEnc : ℕ
  pHMap : ℕ
  pMpA : ℕ
  pMpN : ℕ
  pOtnA : ℕ

private def DoEmitRendAuxIn.Ok (x : DoEmitRendAuxIn) (w : ℕ) : Prop :=
  let restEnc := x.er.rest.flatMap Cell.encode
  1 ≤ x.S ∧
  x.er.capCells = 20 * x.S ∧
  x.er.capOut = 2300 * x.S ∧
  x.er.topNodes.length ≤ 250 * x.S ∧
  restEnc.length ≤ 20 * x.S ∧
  x.er.hostRend.encode.length ≤ 2300 * x.S ∧
  x.er.H_map.encode.length ≤ 2300 * x.S ∧
  x.er.outerOut < x.er.otnA.length ∧
  (∀ u ∈ x.er.otnA, u < x.er.mpA.length) ∧
  x.er.bdryN < x.er.mpN.length ∧
  x.er.outerH < 2 ^ w ∧ x.er.holeH < 2 ^ w ∧ x.er.rest.length + 1 < 2 ^ w ∧
  x.DCr.length = 46 ∧ x.DCr.getD 31 0 = x.er.outerOut ∧
  x.DHdr.length = 13 ∧
  x.DHdr.getD 0 0 = x.pHMap ∧ x.DHdr.getD 1 0 = x.pMpA ∧
  x.DHdr.getD 3 0 = x.pMpN ∧ x.DHdr.getD 4 0 = x.er.bdryN ∧
  x.DHdr.getD 6 0 = x.er.topNodes.length ∧ x.DHdr.getD 10 0 = x.pOtnA ∧
  x.pCrDesc + 46 < 2 ^ w ∧ x.pCore + 13 < 2 ^ w ∧
  x.pHMap + x.er.H_map.encode.length < 2 ^ w ∧
  x.pMpA + x.er.mpA.length < 2 ^ w ∧ x.pMpN + x.er.mpN.length < 2 ^ w ∧
  x.pOtnA + x.er.otnA.length < 2 ^ w ∧
  x.pEmitScr + 280 * x.S < 2 ^ w ∧ x.pHostEnc + 2300 * x.S < 2 ^ w ∧ 4 < 2 ^ w

private def doEmitRendAuxSpec (w : ℕ) : Spec DoEmitRendAuxIn where
  pre := fun x args =>
    let restEnc := x.er.rest.flatMap Cell.encode
    ⌜args = [x.pCrDesc, x.pCore, x.S, x.pEmitScr, x.pHostEnc] ∧ x.Ok w⌝ *
    Assn.list x.pCrDesc x.DCr *
    Assn.list x.pCore x.DHdr *
    Assn.list x.pHMap x.er.H_map.encode *
    Assn.list x.pMpA x.er.mpA *
    Assn.list x.pMpN x.er.mpN *
    Assn.list x.pOtnA x.er.otnA *
    Assn.list x.pEmitScr x.er.topNodes *
    Assn.list (x.pEmitScr + 252 * x.S) [x.er.rest.length, restEnc.length] *
    Assn.list (x.pEmitScr + 254 * x.S) (restEnc ++ List.replicate (20 * x.S - restEnc.length) 0) *
    Assn.free x.pHostEnc (2300 * x.S)
  post := fun x args ret =>
    ⌜args = [x.pCrDesc, x.pCore, x.S, x.pEmitScr, x.pHostEnc] ∧
      ret = x.er.hostRend.encode.length⌝ *
    Assn.list x.pCrDesc x.DCr *
    Assn.list x.pCore x.DHdr *
    Assn.list x.pHMap x.er.H_map.encode *
    Assn.list x.pMpA x.er.mpA *
    Assn.list x.pMpN x.er.mpN *
    Assn.list x.pOtnA x.er.otnA *
    Assn.block x.pEmitScr x.er.topNodes.length *
    Assn.block (x.pEmitScr + 252 * x.S) 2 *
    Assn.block (x.pEmitScr + 254 * x.S) (20 * x.S) *
    Assn.list x.pHostEnc x.er.hostRend.encode *
    Assn.block (x.pHostEnc + x.er.hostRend.encode.length) (2300 * x.S - x.er.hostRend.encode.length)

private theorem getElem_eq_getD_drd {l : List ℕ} {i v : ℕ} (hi : i < l.length)
    (h : l.getD i 0 = v) : l[i]'hi = v := by
  rwa [List.getD_eq_getElem _ _ hi] at h

set_option maxHeartbeats 600000 in
private theorem doEmitRendAux_meets {w : ℕ} {p : Program} {fn emitRendP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoEmitRend emitRendP))
    (hER : Meets w p emitRendP ((lcRunHostEmitRendSpec w).withCost fun x _ =>
      lcRunHostEmitRendCost x)) :
    Meets w p fn ((doEmitRendAuxSpec w).withCost fun x _ => 180000 * x.S) := by
  sep_enter x with hOk
  obtain ⟨hS1, hCapC, hCapO, hTopLe, hRestLe, hHostLe, hMapLe,
    hOutLt, hOtnIn, hBdryLt, hOutH, hHoleH, hRestL,
    hDCrL, hc31, hDHdrL, hd0, hd1, hd3, hd4, hd6, hd10,
    hCrD, hCoreD, hHMapW, hMpAW, hMpNW, hOtnAW, hEmitW, hHostW, hw4⟩ := hOk
  have gc31 : x.DCr[31]'(by wr_omega) = x.er.outerOut := getElem_eq_getD_drd (by wr_omega) hc31
  have gd0 : x.DHdr[0]'(by wr_omega) = x.pHMap := getElem_eq_getD_drd (by wr_omega) hd0
  have gd1 : x.DHdr[1]'(by wr_omega) = x.pMpA := getElem_eq_getD_drd (by wr_omega) hd1
  have gd3 : x.DHdr[3]'(by wr_omega) = x.pMpN := getElem_eq_getD_drd (by wr_omega) hd3
  have gd4 : x.DHdr[4]'(by wr_omega) = x.er.bdryN := getElem_eq_getD_drd (by wr_omega) hd4
  have gd6 : x.DHdr[6]'(by wr_omega) = x.er.topNodes.length := getElem_eq_getD_drd (by wr_omega) hd6
  have gd10 : x.DHdr[10]'(by wr_omega) = x.pOtnA := getElem_eq_getD_drd (by wr_omega) hd10
  clear hc31 hd0 hd1 hd3 hd4 hd6 hd10
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst houterOut hpHMap hpMpA hpMpN hbdryN hgamLen hpOtnA
  simp only [gc31, gd0, gd1, gd3, gd4, gd6, gd10]
  clear gc31 gd0 gd1 gd3 gd4 gd6 gd10 hDCrL hDHdrL hCrD hCoreD
  sep_apply (show Assn.list (x.pEmitScr + 254 * x.S)
      ((x.er.rest.flatMap Cell.encode) ++ List.replicate (20 * x.S - (x.er.rest.flatMap Cell.encode).length) 0) =
      Assn.list (x.pEmitScr + 254 * x.S)
      ((x.er.rest.flatMap Cell.encode) ++ List.replicate (x.er.capCells - (x.er.rest.flatMap Cell.encode).length) 0) by
    rw [hCapC])
  sep_apply (show Assn.free x.pHostEnc (2300 * x.S) = Assn.free x.pHostEnc x.er.capOut by rw [hCapO])
  have hRestLe' : (x.er.rest.flatMap Cell.encode).length ≤ x.er.capCells := by wr_omega
  have hHostLe' : x.er.hostRend.encode.length ≤ x.er.capOut := by wr_omega
  have hTopW : x.pEmitScr + x.er.topNodes.length < 2 ^ w := by wr_omega
  have hCellsW : x.pEmitScr + 254 * x.S + x.er.capCells < 2 ^ w := by wr_omega
  have hCurW : x.pEmitScr + 252 * x.S + 2 < 2 ^ w := by wr_omega
  have hHostW' : x.pHostEnc + x.er.capOut < 2 ^ w := by wr_omega
  sep_step from x.er
  clear hOutLt hOtnIn hBdryLt hOutH hHoleH hRestL hHMapW hMpAW hMpNW hOtnAW
    hRestLe' hHostLe' hTopW hCellsW hCurW hHostW' hEmitW hHostW hw4
  rw [hCapC, hCapO]
  have hCost : lcRunHostEmitRendCost x.er + 250 ≤ 180000 * x.S := by
    dsimp only [lcRunHostEmitRendCost, lcBuildHostRendCost]; wr_omega
  dsimp only [doEmitRendAuxSpec]
  sep_run

/-! ## Bridge to `lcRunHostDoEmitRendSpec` -/

private theorem meets_adapt_drd {α β : Type} {w : ℕ} {p : Program} {fn : ℕ} {S : Spec α} {S' : Spec β}
    (hS : Meets w p fn S)
    (H : ∀ y args h c, S'.pre y args h c →
      ∃ x, S.pre x args h c ∧ ∀ v, S.post x args v ≤ S'.post y args v) :
    Meets w p fn S' := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine ⟨body, hproc, fun y args st ω h hf c hp hd hin hok hw => ?_⟩
  obtain ⟨hρ, hp⟩ := Assn.pure_mul_apply.mp hp
  obtain ⟨x, hx, hpost⟩ := H y args h c hp
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ :=
    ht x args st ω h hf c (Assn.pure_mul_apply.mpr ⟨hρ, hx⟩) hd hin hok hw
  exact ⟨o, st', k, h', c', hrun, Assn.mul_le_mul_of_le (hpost _) le_rfl _ _ hq, rest⟩

private theorem list46_drd_getD
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
     a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37,
      a38, a39, a40, a41, a42, a43, a44, a45]
    L.length = 46 ∧ L.getD 31 0 = a31 :=
  ⟨rfl, rfl⟩

private theorem list13_drd_getD (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
    L.length = 13 ∧ L.getD 0 0 = a0 ∧ L.getD 1 0 = a1 ∧ L.getD 3 0 = a3 ∧
      L.getD 4 0 = a4 ∧ L.getD 6 0 = a6 ∧ L.getD 10 0 = a10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lcRunHostSize_drd_bounds (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let S := lcRunHostSize idx st
    1 ≤ S ∧ rf.M_A.F ≤ S ∧ rf.M_R.F ≤ S ∧ cr.outerCells.length ≤ S ∧ rc2.rectCells.length ≤ S := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lhFarCells_len_le_drd (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ) :
    (lhFarCells cs fAs fBs side otn mp).length ≤ cs.length := by
  unfold lhFarCells
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

private theorem lhHostRend_map_encode_le (M : NodeMap) (oH : ℕ) (hc : Cell) (rs : List Cell) :
    M.encode.length ≤ (lhHostRend M oH hc rs).H.encode.length := by
  simp [lhHostRend, Rendition.encode]

private theorem lcFlagsFin_len_drd (M : NodeMap) (xs : List ℕ) (h : ∀ z ∈ xs, z < M.F) :
    (lcFlagsFin M xs).length = xs.length := by
  unfold lcFlagsFin
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    have ha : a < M.F := h a List.mem_cons_self
    simp only [List.filterMap_cons, ha, ↓reduceDIte, List.length_cons]
    exact congrArg (· + 1) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet lcRunHostSize lcRunHostB lcRunHostFarA
  lcRunHostFarR lcRunHostNear lcRunHostPcs lcRunHostRestCells letterPasteRingDet

private theorem topNodes_len_drd (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (h : ∀ z ∈ (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Γ.getD (3 * idx.n + 1) [],
      z < (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).A_sph.F) :
    (lcRunHostTopNodes idx st).length =
      ((letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Γ.getD (3 * idx.n + 1) []).length := by
  unfold lcRunHostTopNodes lcRunHostTopNodesOf
  rw [List.length_map]
  exact lcFlagsFin_len_drd _ _ h

private theorem restCells_len_le_drd (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    (lcRunHostRestCells idx st).length ≤
      sp.sphCells.length + cr.outerCells.length + rc2.rectCells.length := by
  unfold lcRunHostRestCells
  dsimp only
  simp only [List.length_append]
  have h1 := lhFarCells_len_le_drd
    (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).sphCells
    (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).sphFaceAs
    (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).sphFaceAs
    (lcRunHostNear idx st).2.1 (lcRunHostNear idx st).2.2.1
    ((letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).2.2.getD 2 id)
  have h2 := lhFarCells_len_le_drd (letterCrossCropDet idx).outerCells
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceAs_A
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceBs_A
    (lcRunHostFarA idx st).2.1 (lcRunHostFarA idx st).2.2.1
    ((letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).2.2.getD 0 id)
  have h3 := lhFarCells_len_le_drd (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceAs_R
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceBs_R
    (lcRunHostFarR idx st).2.1 (lcRunHostFarR idx st).2.2.1
    ((letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).2.2.getD 1 id)
  wr_omega

/-- Correctness and linear cost of `lcRunHostDoEmitRend`. -/
public theorem lcRunHostDoEmitRend_meets {w : ℕ} {p : Program} {fn emitRendP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoEmitRend emitRendP))
    (hER : Meets w p emitRendP ((lcRunHostEmitRendSpec w).withCost fun x _ =>
      lcRunHostEmitRendCost x)) :
    Meets w p fn ((lcRunHostDoEmitRendSpec w).withCost fun x _ =>
      lcRunHostDoEmitRendCost x.1 x.2.1) := by
  refine meets_adapt_drd (doEmitRendAux_meets hproc hER)
    fun ⟨idx, st, ptCr⟩ args h c hpre => ?_
  dsimp only [Spec.withCost, lcRunHostDoEmitRendSpec, lcRunHostDoEmitRendCost] at hpre ⊢
  obtain ⟨h1, h2, c1, c2, hdisj, hunion, hc, hsp, hcost⟩ := hpre
  simp only [Assn.iSup_apply] at hsp
  obtain ⟨pCore, pHMap, pEmitScr, pHostEnc, hpre'⟩ := hsp
  simp only [mul_assoc] at hpre'
  obtain ⟨⟨hargs, hFacts, hCrF, hHMapW, hCoreW, hEmitW, hHostW, hw4⟩, hmem⟩ :=
    Assn.pure_mul_apply.mp hpre'
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set hs := letterCrossHostDet cr rc2 rf sp
  wr_set S := lcRunHostSize idx st
  wr_set farA := lcRunHostFarA idx st
  wr_set farR := lcRunHostFarR idx st
  wr_set near := lcRunHostNear idx st
  wr_set gt := sp.Γ.getD (3 * idx.n + 1) []
  wr_set res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  obtain ⟨hS1, hMA_le, hMR_le, hOutCL, hRecCL⟩ := lcRunHostSize_drd_bounds idx st
  obtain ⟨_, hFA⟩ := hFacts.hFarA
  obtain ⟨_, hFR⟩ := hFacts.hFarR
  have hN := hFacts.hNear
  have hP := hFacts.hPaste
  have hA_le : farA.1.F ≤ S := le_trans hFA.2.2.2.2.2.2.2.2.2.2.2.1 hMA_le
  have hR_le : farR.1.F ≤ S := le_trans hFR.2.2.2.2.2.2.2.2.2.2.2.1 hMR_le
  have hN_le : near.1.F ≤ 250 * S := le_trans hN.2.2.2.2.2.2.2.2.1 hN.2.2.2.1
  let mpATab : List ℕ := (List.range farA.1.F).map (res.2.2.getD 0 id)
  let mpNTab : List ℕ := (List.range near.1.F).map (res.2.2.getD 2 id)
  let er : LcRunHostEmitRendIn :=
    { H_map := res.1, mpA := mpATab, mpN := mpNTab, otnA := farA.2.2.1,
      outerOut := cr.outer_out, bdryN := near.2.2.2,
      topNodes := lcRunHostTopNodes idx st, rest := lcRunHostRestCells idx st,
      capCells := 20 * S, capOut := 2300 * S }
  have hOutA_lt : cr.outer_out < farA.2.2.1.length := by
    rw [hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOtnA_lt : farA.2.2.1.getD cr.outer_out 0 < farA.1.F := by
    rw [List.getD_eq_getElem _ _ hOutA_lt]
    exact hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hOutA_lt)
  have hBdryN_lt : near.2.2.2 < near.1.F := hN.2.2.2.2.2.2.2.2.2.2.1
  have hOuterH : er.outerH = (res.2.2.getD 0 id) (farA.2.2.1.getD cr.outer_out 0) := by
    dsimp only [LcRunHostEmitRendIn.outerH, er, mpATab]
    rw [List.getD_eq_getElem _ _ (by simp; exact hOtnA_lt), List.getElem_map, List.getElem_range]
  have hHoleH : er.holeH = (res.2.2.getD 2 id) near.2.2.2 := by
    dsimp only [LcRunHostEmitRendIn.holeH, er, mpNTab]
    rw [List.getD_eq_getElem _ _ (by simp; exact hBdryN_lt), List.getElem_map, List.getElem_range]
  have hHostEq : er.hostRend = hs.H := by
    dsimp only [LcRunHostEmitRendIn.hostRend, er]
    rw [hOuterH, hHoleH]
    exact hP.2.1.symm
  have hTopLen : (lcRunHostTopNodes idx st).length = gt.length :=
    topNodes_len_drd idx st hN.2.2.2.2.2.1
  let hdr : List ℕ := [pHMap,
    pCore + 38 + 6268 * S + 3,
    pCore + 38 + 6268 * S + 3 + farA.1.F,
    pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
    near.2.2.2, pCore + 38 + 1757 * S, gt.length,
    pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
    pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
    pCore + 38 + 1627 * S, pCore + 38 + 1629 * S]
  let x : DoEmitRendAuxIn :=
    { er := er, S := S, DCr := lcRunCropDesc idx ptCr, DHdr := hdr,
      pCrDesc := ptCr.pDesc, pCore := pCore, pEmitScr := pEmitScr, pHostEnc := pHostEnc,
      pHMap := pHMap, pMpA := pCore + 38 + 6268 * S + 3,
      pMpN := pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
      pOtnA := pCore + 38 + 1579 * S }
  refine ⟨x, ?_, fun v => ?_⟩
  · refine ⟨h1, h2, c1, c2, hdisj, hunion, hc, ?_, hcost⟩
    dsimp only [doEmitRendAuxSpec]
    simp only [mul_assoc]
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, ?_⟩, hmem⟩
    have hCoreW' : pCore + 38 + 15694 * S < 2 ^ w := hCoreW
    have hEmitW' : pEmitScr + 280 * S < 2 ^ w := hEmitW
    have hHostW' : pHostEnc + 2300 * S < 2 ^ w := hHostW
    have hHMapW' : pHMap + res.1.encode.length < 2 ^ w := hHMapW
    have hHostEncLe : hs.H.encode.length ≤ 2300 * S :=
      hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hMapEncLe : res.1.encode.length ≤ 2300 * S := by
      have h1 : res.1.encode.length ≤ hs.H.encode.length := by
        rw [hP.2.1]; exact lhHostRend_map_encode_le _ _ _ _
      wr_omega
    have hMpALen : mpATab.length = farA.1.F := by simp [mpATab]
    have hMpNLen : mpNTab.length = near.1.F := by simp [mpNTab]
    have hFltW : res.1.F < 2 ^ w := by
      have h1 : res.1.encode.length = 1 + 4 * res.1.F := glueNodeMap_encode_length res.1
      wr_omega
    have hOutHW : er.outerH < 2 ^ w := by
      rw [hOuterH]
      have hlt : (res.2.2.getD 0 id) (farA.2.2.1.getD cr.outer_out 0) < res.1.F := hP.2.2.2.1
      wr_omega
    have hHoleHW : er.holeH < 2 ^ w := by
      rw [hHoleH]
      have hlt : (res.2.2.getD 2 id) near.2.2.2 < res.1.F := hP.2.2.2.2
      wr_omega
    have hRestLenW : (lcRunHostRestCells idx st).length + 1 < 2 ^ w := by
      have h1 : (lcRunHostRestCells idx st).length ≤
          sp.sphCells.length + cr.outerCells.length + rc2.rectCells.length :=
        restCells_len_le_drd idx st
      have h2 : sp.sphCells.length ≤ 2 * S := hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h3 : cr.outerCells.length ≤ S := hOutCL
      have h4 : rc2.rectCells.length ≤ S := hRecCL
      wr_omega
    have hDCr := list46_drd_getD (ptCr.pOmG) (ptCr.pVMask) (ptCr.pEMask)
      (ptCr.pOutT0) (ptCr.pOutT1) (ptCr.pOutT2) (ptCr.pOutLb)
      (ptCr.pOutFace) (ptCr.pOutNp) (ptCr.pOutPF) (ptCr.pOutPO) (ptCr.pOutVF) (ptCr.pOutVO)
      (ptCr.pOutEF) (ptCr.pOutEO) (ptCr.pSgG) (ptCr.pSgSites) (ptCr.pR0Verts)
      (ptCr.pKeptV) (ptCr.pKeptE) (ptCr.pBX0) (ptCr.pBY0) (ptCr.pXsub) (ptCr.pYsub)
      (ptCr.pPcrop) (ptCr.pMCI0) (cr.g) (cr.x0) (cr.xLast) (cr.yFirst) (cr.yLast)
      (cr.outer_out) (cr.hole_out) (cr.Ω_g.length) (cr.M_out.F) (cr.outerCells.length)
      (cr.S_g.graph.encode.length) (cr.S_g.graph.n) (cr.S_g.graph.m)
      (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0)
      (cr.X_sub.length) (cr.Y_sub.length) (cr.P_crop.encode.length)
      ((cr.outerCells.map Cell.ports).flatten.length)
      ((cr.outerCells.map Cell.verts).flatten.length)
      ((cr.outerCells.map Cell.edges).flatten.length)
    have hDHdr := list13_drd_getD pHMap (pCore + 38 + 6268 * S + 3)
      (pCore + 38 + 6268 * S + 3 + farA.1.F)
      (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
      near.2.2.2 (pCore + 38 + 1757 * S) gt.length
      (pCore + 38 + 2007 * S) (pCore + 38 + 2507 * S)
      (pCore + 38 + 1577 * S) (pCore + 38 + 1579 * S)
      (pCore + 38 + 1627 * S) (pCore + 38 + 1629 * S)
    have hCore13 : pCore + 13 < 2 ^ w := by wr_omega
    have hMpAW : pCore + 38 + 6268 * S + 3 + mpATab.length < 2 ^ w := by rw [hMpALen]; wr_omega
    have hMpNW : pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F + mpNTab.length < 2 ^ w := by
      rw [hMpNLen]; wr_omega
    have hOtnAW : pCore + 38 + 1579 * S + farA.2.2.1.length < 2 ^ w := by
      rw [hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; wr_omega
    refine ⟨hS1, rfl, rfl, hTopLen.symm ▸ hN.2.2.2.2.2.2.2.1,
      hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hHostEq.symm ▸ hHostEncLe, hMapEncLe, hOutA_lt,
      fun u hu => by rw [hMpALen]; exact hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
      by rw [hMpNLen]; exact hBdryN_lt,
      hOutHW, hHoleHW, hRestLenW,
      hDCr.1, hDCr.2,
      hDHdr.1, hDHdr.2.1, hDHdr.2.2.1, hDHdr.2.2.2.1, hDHdr.2.2.2.2.1,
      hTopLen.symm ▸ hDHdr.2.2.2.2.2.1, hDHdr.2.2.2.2.2.2,
      hCrF.1, hCore13, hHMapW', hMpAW, hMpNW, hOtnAW, hEmitW', hHostW', hw4⟩
  · intro h' c' hq
    simp only [doEmitRendAuxSpec, Assn.iSup_apply] at hq ⊢
    refine ⟨pCore, pHMap, pEmitScr, pHostEnc, ?_⟩
    dsimp only [x, er, hdr, mpATab, mpNTab] at hq
    rw [hHostEq, hTopLen] at hq
    exact hq

end MinorDecomp
