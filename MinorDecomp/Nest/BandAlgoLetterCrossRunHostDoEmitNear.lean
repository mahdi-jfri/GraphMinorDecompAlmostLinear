/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDefs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostEmit
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Emitter Wrapper 1: Top Nodes and Near Sphere Cells (`lcRunHostDoEmitNear`)

Reads the Stage (d) descriptor `pSpDesc` and the 13-word `lcRunHostCore` summary header `pCore`,
then calls `lcRunHostEmitNear` (1 callee call) to write `topNodes` at `pEmitScr`, copy `sphFaceAs`
at `pEmitScr + 250 * S`, initialize `[cnt, pos]` at `pEmitScr + 252 * S`, and emit the near sphere
cells at `pEmitScr + 254 * S`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Near sphere cells component of `lcRunHostRestCells`. -/
noncomputable def lcRunHostNearCells (idx : Lemma107Idx) (st : LetterCrossStripOut) : List Cell :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let near := lcRunHostNear idx st
  let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  lhFarCells sp.sphCells sp.sphFaceAs sp.sphFaceAs near.2.1 near.2.2.1 (res.2.2.getD 2 id)

/-- Outer annulus far cells component of `lcRunHostRestCells`. -/
noncomputable def lcRunHostFarACells (idx : Lemma107Idx) (st : LetterCrossStripOut) : List Cell :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let farA := lcRunHostFarA idx st
  let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  lhFarCells cr.outerCells rf.faceAs_A rf.faceBs_A farA.2.1 farA.2.2.1 (res.2.2.getD 0 id)

/-- Rectangle far cells component of `lcRunHostRestCells`. -/
noncomputable def lcRunHostFarRCells (idx : Lemma107Idx) (st : LetterCrossStripOut) : List Cell :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let farR := lcRunHostFarR idx st
  let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  lhFarCells rc2.rectCells rf.faceAs_R rf.faceBs_R farR.2.1 farR.2.2.1 (res.2.2.getD 1 id)

/-- Congruence: `lhFarCells` with a range-tabulated `mp` matches `mp` directly when every
`otn` entry is `< cap`. -/
theorem lcRunHost_lhFarCells_range_map (cells : List Cell) (fAs fBs side otn : List ℕ)
    (cap : ℕ) (mp : ℕ → ℕ)
    (hfAL : fAs.length = cells.length) (hfBL : fBs.length = cells.length)
    (hfAs : ∀ u ∈ fAs, u < otn.length) (hfBs : ∀ u ∈ fBs, u < otn.length)
    (hotn : ∀ u ∈ otn, u < cap) :
    lhFarCells cells fAs fBs side otn (fun z => ((List.range cap).map mp).getD z 0) =
      lhFarCells cells fAs fBs side otn mp := by
  unfold lhFarCells
  refine List.map_congr_left fun j hj => ?_
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  have h1 : ∀ u ∈ fAs, otn.getD u 0 < cap := fun u hu => by
    have hlt := hfAs u hu
    rw [List.getD_eq_getElem _ _ hlt]
    exact hotn _ (List.getElem_mem hlt)
  have h2 : ∀ u ∈ fBs, otn.getD u 0 < cap := fun u hu => by
    have hlt := hfBs u hu
    rw [List.getD_eq_getElem _ _ hlt]
    exact hotn _ (List.getElem_mem hlt)
  have hlt : otn.getD (if side.getD (fAs.getD j 0) 0 = 1 then fAs.getD j 0 else fBs.getD j 0) 0 < cap := by
    split_ifs
    · apply h1; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
    · apply h2; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  dsimp only
  congr 1
  rw [List.getD_eq_getElem ((List.range cap).map mp) 0
    (by rw [List.length_map, List.length_range]; exact hlt),
    List.getElem_map, List.getElem_range]

/-- Linear cost of `lcRunHostDoEmitNear`. -/
noncomputable def lcRunHostDoEmitNearCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  80000 * lcRunHostSize idx st

/-- One-call descriptor-reading wrapper around `lcRunHostEmitNear`. -/
wram_def lcRunHostDoEmitNear (emitNearP : ℕ) (pSpDesc, pCore, S, pEmitScr) {
  pSphLb := mem[pSpDesc + 17]
  pSphPF := mem[pSpDesc + 22]
  pSphPO := mem[pSpDesc + 23]
  pSphVF := mem[pSpDesc + 24]
  pSphVO := mem[pSpDesc + 25]
  pSphEF := mem[pSpDesc + 26]
  pSphEO := mem[pSpDesc + 27]
  pSphFA := mem[pSpDesc + 28]
  nSphC := mem[pSpDesc + 68]
  pMpN := mem[pCore + 3]
  pGamTop := mem[pCore + 5]
  gamLen := mem[pCore + 6]
  pSideN := mem[pCore + 7]
  pOtnN := mem[pCore + 8]
  d := emitNearP(pSphLb, pGamTop, gamLen, nSphC,
    pSphPF, pSphPO, pSphVF, pSphVO, pSphEF, pSphEO,
    pSphFA, pSideN, pOtnN, pMpN,
    pEmitScr, pEmitScr + 250 * S, pEmitScr + 252 * S, pEmitScr + 254 * S)
  return 0
}

/-- Specification of `lcRunHostDoEmitNear`. -/
noncomputable def lcRunHostDoEmitNearSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunSpherePtrs) where
  pre := fun (idx, st, ptSp) args =>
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
    let sps := sp.sphCells.map Cell.ports
    let svs := sp.sphCells.map Cell.verts
    let ses := sp.sphCells.map Cell.edges
    ⨆ (pCore : ℕ) (pHMap : ℕ) (pEmitScr : ℕ),
      ⌜args = [ptSp.pDesc, pCore, S, pEmitScr] ∧
        LcRunHostFacts idx st ∧
        ptSp.Fits idx st w ∧
        pCore + 38 + 15694 * S < 2 ^ w ∧
        pEmitScr + 280 * S < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
      Assn.list ptSp.pSphPF sps.flatten * Assn.list ptSp.pSphPO (csrListOffs sps) *
      Assn.list ptSp.pSphVF svs.flatten * Assn.list ptSp.pSphVO (csrListOffs svs) *
      Assn.list ptSp.pSphEF ses.flatten * Assn.list ptSp.pSphEO (csrListOffs ses) *
      Assn.list ptSp.pSphFA sp.sphFaceAs *
      Assn.list pCore [pHMap,
        pCore + 38 + 6268 * S + 3,
        pCore + 38 + 6268 * S + 3 + farA.1.F,
        pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, pCore + 38 + 1757 * S, gt.length,
        pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
        pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
        pCore + 38 + 1627 * S, pCore + 38 + 1629 * S] *
      Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
        ((List.range near.1.F).map (res.2.2.getD 2 id)) *
      Assn.list (pCore + 38 + 1757 * S) gt *
      Assn.list (pCore + 38 + 2007 * S) near.2.1 *
      Assn.list (pCore + 38 + 2507 * S) near.2.2.1 *
      Assn.free pEmitScr (250 * S) *
      Assn.free (pEmitScr + 250 * S) (2 * S) *
      Assn.free (pEmitScr + 252 * S) 2 *
      Assn.free (pEmitScr + 254 * S) (20 * S)
  post := fun (idx, st, ptSp) args ret =>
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
    let sps := sp.sphCells.map Cell.ports
    let svs := sp.sphCells.map Cell.verts
    let ses := sp.sphCells.map Cell.edges
    let emN := lcRunHostNearCells idx st
    let emEnc := emN.flatMap Cell.encode
    ⨆ (pCore : ℕ) (pHMap : ℕ) (pEmitScr : ℕ),
      ⌜args = [ptSp.pDesc, pCore, S, pEmitScr] ∧ ret = 0⌝ *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
      Assn.list ptSp.pSphPF sps.flatten * Assn.list ptSp.pSphPO (csrListOffs sps) *
      Assn.list ptSp.pSphVF svs.flatten * Assn.list ptSp.pSphVO (csrListOffs svs) *
      Assn.list ptSp.pSphEF ses.flatten * Assn.list ptSp.pSphEO (csrListOffs ses) *
      Assn.list ptSp.pSphFA sp.sphFaceAs *
      Assn.list pCore [pHMap,
        pCore + 38 + 6268 * S + 3,
        pCore + 38 + 6268 * S + 3 + farA.1.F,
        pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, pCore + 38 + 1757 * S, gt.length,
        pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
        pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
        pCore + 38 + 1627 * S, pCore + 38 + 1629 * S] *
      Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
        ((List.range near.1.F).map (res.2.2.getD 2 id)) *
      Assn.list (pCore + 38 + 1757 * S) gt *
      Assn.list (pCore + 38 + 2007 * S) near.2.1 *
      Assn.list (pCore + 38 + 2507 * S) near.2.2.1 *
      Assn.list pEmitScr (lcRunHostTopNodes idx st) *
      Assn.free (pEmitScr + gt.length) (250 * S - gt.length) *
      Assn.block (pEmitScr + 250 * S) (2 * S) *
      Assn.list (pEmitScr + 252 * S) [emN.length, emEnc.length] *
      Assn.list (pEmitScr + 254 * S) (emEnc ++ List.replicate (20 * S - emEnc.length) 0)

end

/-! ## Private Kernel-Opaque Abstract Proof -/

private structure DoEmitNearAuxIn where
  en : LcRunHostEmitNearIn
  S : ℕ
  DSp : List ℕ
  DHdr : List ℕ
  pSpDesc : ℕ
  pCore : ℕ
  pEmitScr : ℕ
  pSphLb : ℕ
  pSphPF : ℕ
  pSphPO : ℕ
  pSphVF : ℕ
  pSphVO : ℕ
  pSphEF : ℕ
  pSphEO : ℕ
  pSphFA : ℕ
  pMpN : ℕ
  pGamTop : ℕ
  pSideN : ℕ
  pOtnN : ℕ

private def DoEmitNearAuxIn.Ok (x : DoEmitNearAuxIn) (w : ℕ) : Prop :=
  let sps := x.en.sphCells.map Cell.ports
  let svs := x.en.sphCells.map Cell.verts
  let ses := x.en.sphCells.map Cell.edges
  1 ≤ x.S ∧
  x.en.capCells = 20 * x.S ∧
  x.en.Γ_top.length ≤ 250 * x.S ∧
  x.en.sphCells.length ≤ 2 * x.S ∧
  sps.flatten.length + svs.flatten.length + ses.flatten.length ≤ 2 * x.S ∧
  x.en.sphFA.length = x.en.sphCells.length ∧
  (∀ u ∈ x.en.sphFA, u < x.en.sideN.length ∧ u < x.en.otnN.length) ∧
  (∀ u ∈ x.en.otnN, u < x.en.mpN.length) ∧
  (x.en.emN.flatMap Cell.encode).length ≤ 20 * x.S ∧
  x.DSp.length = 75 ∧
  x.DSp.getD 17 0 = x.pSphLb ∧
  x.DSp.getD 22 0 = x.pSphPF ∧ x.DSp.getD 23 0 = x.pSphPO ∧
  x.DSp.getD 24 0 = x.pSphVF ∧ x.DSp.getD 25 0 = x.pSphVO ∧
  x.DSp.getD 26 0 = x.pSphEF ∧ x.DSp.getD 27 0 = x.pSphEO ∧
  x.DSp.getD 28 0 = x.pSphFA ∧ x.DSp.getD 68 0 = x.en.sphCells.length ∧
  x.DHdr.length = 13 ∧
  x.DHdr.getD 3 0 = x.pMpN ∧ x.DHdr.getD 5 0 = x.pGamTop ∧
  x.DHdr.getD 6 0 = x.en.Γ_top.length ∧
  x.DHdr.getD 7 0 = x.pSideN ∧ x.DHdr.getD 8 0 = x.pOtnN ∧
  x.pSpDesc + 75 < 2 ^ w ∧ x.pCore + 13 < 2 ^ w ∧
  x.pSphLb + x.en.A_sph.F < 2 ^ w ∧ x.pGamTop + x.en.Γ_top.length < 2 ^ w ∧
  x.pSphPF + sps.flatten.length < 2 ^ w ∧ x.pSphPO + x.en.sphCells.length + 1 < 2 ^ w ∧
  x.pSphVF + svs.flatten.length < 2 ^ w ∧ x.pSphVO + x.en.sphCells.length + 1 < 2 ^ w ∧
  x.pSphEF + ses.flatten.length < 2 ^ w ∧ x.pSphEO + x.en.sphCells.length + 1 < 2 ^ w ∧
  x.pSphFA + x.en.sphCells.length < 2 ^ w ∧
  x.pSideN + x.en.sideN.length < 2 ^ w ∧ x.pOtnN + x.en.otnN.length < 2 ^ w ∧
  x.pMpN + x.en.mpN.length < 2 ^ w ∧
  x.pEmitScr + 280 * x.S < 2 ^ w ∧ 4 < 2 ^ w

private def doEmitNearAuxSpec (w : ℕ) : Spec DoEmitNearAuxIn where
  pre := fun x args =>
    let sps := x.en.sphCells.map Cell.ports
    let svs := x.en.sphCells.map Cell.verts
    let ses := x.en.sphCells.map Cell.edges
    ⌜args = [x.pSpDesc, x.pCore, x.S, x.pEmitScr] ∧ x.Ok w⌝ *
    Assn.list x.pSpDesc x.DSp *
    Assn.list x.pSphLb (tab x.en.A_sph.F x.en.A_sph.labN) *
    Assn.list x.pSphPF sps.flatten * Assn.list x.pSphPO (csrListOffs sps) *
    Assn.list x.pSphVF svs.flatten * Assn.list x.pSphVO (csrListOffs svs) *
    Assn.list x.pSphEF ses.flatten * Assn.list x.pSphEO (csrListOffs ses) *
    Assn.list x.pSphFA x.en.sphFA *
    Assn.list x.pCore x.DHdr *
    Assn.list x.pMpN x.en.mpN *
    Assn.list x.pGamTop (x.en.Γ_top.map Fin.val) *
    Assn.list x.pSideN x.en.sideN *
    Assn.list x.pOtnN x.en.otnN *
    Assn.free x.pEmitScr (250 * x.S) *
    Assn.free (x.pEmitScr + 250 * x.S) (2 * x.S) *
    Assn.free (x.pEmitScr + 252 * x.S) 2 *
    Assn.free (x.pEmitScr + 254 * x.S) (20 * x.S)
  post := fun x args ret =>
    let sps := x.en.sphCells.map Cell.ports
    let svs := x.en.sphCells.map Cell.verts
    let ses := x.en.sphCells.map Cell.edges
    let emEnc := x.en.emN.flatMap Cell.encode
    ⌜args = [x.pSpDesc, x.pCore, x.S, x.pEmitScr] ∧ ret = 0⌝ *
    Assn.list x.pSpDesc x.DSp *
    Assn.list x.pSphLb (tab x.en.A_sph.F x.en.A_sph.labN) *
    Assn.list x.pSphPF sps.flatten * Assn.list x.pSphPO (csrListOffs sps) *
    Assn.list x.pSphVF svs.flatten * Assn.list x.pSphVO (csrListOffs svs) *
    Assn.list x.pSphEF ses.flatten * Assn.list x.pSphEO (csrListOffs ses) *
    Assn.list x.pSphFA x.en.sphFA *
    Assn.list x.pCore x.DHdr *
    Assn.list x.pMpN x.en.mpN *
    Assn.list x.pGamTop (x.en.Γ_top.map Fin.val) *
    Assn.list x.pSideN x.en.sideN *
    Assn.list x.pOtnN x.en.otnN *
    Assn.list x.pEmitScr x.en.topNodes *
    Assn.free (x.pEmitScr + x.en.Γ_top.length) (250 * x.S - x.en.Γ_top.length) *
    Assn.block (x.pEmitScr + 250 * x.S) (2 * x.S) *
    Assn.list (x.pEmitScr + 252 * x.S) [x.en.emN.length, emEnc.length] *
    Assn.list (x.pEmitScr + 254 * x.S) (emEnc ++ List.replicate (20 * x.S - emEnc.length) 0)

private theorem free_split_le_den (p a b : ℕ) (h : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by wr_omega]
  exact Assn.free_add p a (b - a)

private theorem free_le_block_den (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block (a := p) (l := List.replicate n 0) List.length_replicate

private theorem block_merge_den (p a b : ℕ) (h : a ≤ b) :
    Assn.block p a * Assn.block (p + a) (b - a) = Assn.block p b := by
  rw [← Assn.block_add p a (b - a)]; congr 1; wr_omega

private theorem getElem_eq_getD_den {l : List ℕ} {i v : ℕ} (hi : i < l.length)
    (h : l.getD i 0 = v) : l[i]'hi = v := by
  rwa [List.getD_eq_getElem _ _ hi] at h

set_option maxHeartbeats 600000 in
private theorem doEmitNearAux_meets {w : ℕ} {p : Program} {fn emitNearP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoEmitNear emitNearP))
    (hEN : Meets w p emitNearP ((lcRunHostEmitNearSpec w).withCost fun x _ =>
      lcRunHostEmitNearCost x)) :
    Meets w p fn ((doEmitNearAuxSpec w).withCost fun x _ => 80000 * x.S) := by
  sep_enter x with hOk
  obtain ⟨hS1, hCap, hGamLe, hSphCLe, hSphFLe, hFAL, hFAIn, hOtnIn, hEmLe,
    hDSpL, hs17, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs68,
    hDHdrL, hd3, hd5, hd6, hd7, hd8,
    hSpD, hCoreD, hLbW, hGamW, hPFW, hPOW, hVFW, hVOW, hEFW, hEOW, hFAW,
    hSideW, hOtnW, hMpW, hEmitW, hw4⟩ := hOk
  have gs17 : x.DSp[17]'(by wr_omega) = x.pSphLb := getElem_eq_getD_den (by wr_omega) hs17
  have gs22 : x.DSp[22]'(by wr_omega) = x.pSphPF := getElem_eq_getD_den (by wr_omega) hs22
  have gs23 : x.DSp[23]'(by wr_omega) = x.pSphPO := getElem_eq_getD_den (by wr_omega) hs23
  have gs24 : x.DSp[24]'(by wr_omega) = x.pSphVF := getElem_eq_getD_den (by wr_omega) hs24
  have gs25 : x.DSp[25]'(by wr_omega) = x.pSphVO := getElem_eq_getD_den (by wr_omega) hs25
  have gs26 : x.DSp[26]'(by wr_omega) = x.pSphEF := getElem_eq_getD_den (by wr_omega) hs26
  have gs27 : x.DSp[27]'(by wr_omega) = x.pSphEO := getElem_eq_getD_den (by wr_omega) hs27
  have gs28 : x.DSp[28]'(by wr_omega) = x.pSphFA := getElem_eq_getD_den (by wr_omega) hs28
  have gs68 : x.DSp[68]'(by wr_omega) = x.en.sphCells.length := getElem_eq_getD_den (by wr_omega) hs68
  have gd3' : x.DHdr[3]'(by wr_omega) = x.pMpN := getElem_eq_getD_den (by wr_omega) hd3
  have gd5' : x.DHdr[5]'(by wr_omega) = x.pGamTop := getElem_eq_getD_den (by wr_omega) hd5
  have gd6' : x.DHdr[6]'(by wr_omega) = x.en.Γ_top.length := getElem_eq_getD_den (by wr_omega) hd6
  have gd7' : x.DHdr[7]'(by wr_omega) = x.pSideN := getElem_eq_getD_den (by wr_omega) hd7
  have gd8' : x.DHdr[8]'(by wr_omega) = x.pOtnN := getElem_eq_getD_den (by wr_omega) hd8
  clear hs17 hs22 hs23 hs24 hs25 hs26 hs27 hs28 hs68 hd3 hd5 hd6 hd7 hd8
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst hpSphLb hpSphPF hpSphPO hpSphVF hpSphVO hpSphEF hpSphEO hpSphFA hnSphC
    hpMpN hpGamTop hgamLen hpSideN hpOtnN
  simp only [gs17, gs22, gs23, gs24, gs25, gs26, gs27, gs28, gs68, gd3', gd5', gd6', gd7', gd8']
  clear gs17 gs22 gs23 gs24 gs25 gs26 gs27 gs28 gs68 gd3' gd5' gd6' gd7' gd8' hDSpL hDHdrL hSpD hCoreD
  sep_apply (free_split_le_den x.pEmitScr x.en.Γ_top.length (250 * x.S) hGamLe)
  sep_apply (free_split_le_den (x.pEmitScr + 250 * x.S) x.en.sphCells.length (2 * x.S) hSphCLe)
  sep_apply (show Assn.free (x.pEmitScr + 254 * x.S) (20 * x.S) =
      Assn.free (x.pEmitScr + 254 * x.S) x.en.capCells by rw [hCap])
  have hEmLe' : (x.en.emN.flatMap Cell.encode).length ≤ x.en.capCells := by wr_omega
  have hSphCLt : x.en.sphCells.length < 2 ^ w := by wr_omega
  have hTopW : x.pEmitScr + x.en.Γ_top.length < 2 ^ w := by wr_omega
  have hFBW : x.pEmitScr + 250 * x.S + x.en.sphCells.length < 2 ^ w := by wr_omega
  have hCurW : x.pEmitScr + 252 * x.S + 2 < 2 ^ w := by wr_omega
  have hCellsW : x.pEmitScr + 254 * x.S + x.en.capCells < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  sep_step from x.en
  clear hFAL hFAIn hOtnIn hEmLe' hSphCLt hLbW hGamW hPFW hPOW hVFW hVOW hEFW hEOW hFAW
    hSideW hOtnW hMpW hTopW hFBW hCurW hCellsW hw2 hEmitW hw4
  sep_apply (free_le_block_den (x.pEmitScr + 250 * x.S + x.en.sphCells.length)
    (2 * x.S - x.en.sphCells.length))
  sep_apply (block_merge_den (x.pEmitScr + 250 * x.S) x.en.sphCells.length (2 * x.S) hSphCLe)
  rw [hCap]
  have hCost : lcRunHostEmitNearCost x.en + 300 ≤ 80000 * x.S := by
    dsimp only [lcRunHostEmitNearCost, lcFlagLabelsCost, lcEmitFarCellsCost]
    wr_omega
  dsimp only [doEmitNearAuxSpec]
  sep_run

/-! ## Bridge to `lcRunHostDoEmitNearSpec` -/

private theorem meets_adapt_den {α β : Type} {w : ℕ} {p : Program} {fn : ℕ} {S : Spec α} {S' : Spec β}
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

private theorem list75_den_getD
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
     a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47
     a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69 a70
     a71 a72 a73 a74 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37,
      a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56,
      a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71, a72, a73, a74]
    L.length = 75 ∧ L.getD 17 0 = a17 ∧ L.getD 22 0 = a22 ∧ L.getD 23 0 = a23 ∧
      L.getD 24 0 = a24 ∧ L.getD 25 0 = a25 ∧ L.getD 26 0 = a26 ∧ L.getD 27 0 = a27 ∧
      L.getD 28 0 = a28 ∧ L.getD 68 0 = a68 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem list13_den_getD (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
    L.length = 13 ∧ L.getD 3 0 = a3 ∧ L.getD 5 0 = a5 ∧ L.getD 6 0 = a6 ∧
      L.getD 7 0 = a7 ∧ L.getD 8 0 = a8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lcRunHostSize_pos_den (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    1 ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lcRunHostSize_MA_le_den (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lcRunHostSize_MR_le_den (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lcFlagsFin_map_val_den (M : NodeMap) (xs : List ℕ) (h : ∀ z ∈ xs, z < M.F) :
    (lcFlagsFin M xs).map Fin.val = xs := by
  unfold lcFlagsFin
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    have ha : a < M.F := h a List.mem_cons_self
    simp only [List.filterMap_cons, ha, ↓reduceDIte, List.map_cons]
    exact congrArg (a :: ·) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem nodeMapLabEnc_eq_tab_den (M : NodeMap) :
    nodeMapLabEnc M = tab M.F M.labN := by
  unfold nodeMapLabEnc tab; rfl

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet lcRunHostSize lcRunHostB lcRunHostFarA
  lcRunHostFarR lcRunHostNear lcRunHostPcs lcRunHostRestCells letterPasteRingDet

private theorem nearCells_enc_le_rest (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    ((lcRunHostNearCells idx st).flatMap Cell.encode).length ≤
      ((lcRunHostRestCells idx st).flatMap Cell.encode).length := by
  have hEq : lcRunHostRestCells idx st =
      lcRunHostNearCells idx st ++ lcRunHostFarACells idx st ++ lcRunHostFarRCells idx st := by
    unfold lcRunHostRestCells lcRunHostNearCells lcRunHostFarACells lcRunHostFarRCells; rfl
  rw [hEq, List.flatMap_append, List.flatMap_append, List.length_append, List.length_append]
  wr_omega

/-- Correctness and linear cost of `lcRunHostDoEmitNear`. -/
public theorem lcRunHostDoEmitNear_meets {w : ℕ} {p : Program} {fn emitNearP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoEmitNear emitNearP))
    (hEN : Meets w p emitNearP ((lcRunHostEmitNearSpec w).withCost fun x _ =>
      lcRunHostEmitNearCost x)) :
    Meets w p fn ((lcRunHostDoEmitNearSpec w).withCost fun x _ =>
      lcRunHostDoEmitNearCost x.1 x.2.1) := by
  refine meets_adapt_den (doEmitNearAux_meets hproc hEN)
    fun ⟨idx, st, ptSp⟩ args h c hpre => ?_
  dsimp only [Spec.withCost, lcRunHostDoEmitNearSpec, lcRunHostDoEmitNearCost] at hpre ⊢
  obtain ⟨h1, h2, c1, c2, hdisj, hunion, hc, hsp, hcost⟩ := hpre
  simp only [Assn.iSup_apply] at hsp
  obtain ⟨pCore, pHMap, pEmitScr, hpre'⟩ := hsp
  simp only [mul_assoc] at hpre'
  obtain ⟨⟨hargs, hFacts, hSpF, hCoreW, hEmitW, hw4⟩, hmem⟩ := Assn.pure_mul_apply.mp hpre'
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set S := lcRunHostSize idx st
  wr_set farA := lcRunHostFarA idx st
  wr_set farR := lcRunHostFarR idx st
  wr_set near := lcRunHostNear idx st
  wr_set gt := sp.Γ.getD (3 * idx.n + 1) []
  wr_set res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  have hN := hFacts.hNear
  obtain ⟨_, hFA⟩ := hFacts.hFarA
  obtain ⟨_, hFR⟩ := hFacts.hFarR
  have hS1 : 1 ≤ S := lcRunHostSize_pos_den idx st
  have hA_le : farA.1.F ≤ S :=
    le_trans hFA.2.2.2.2.2.2.2.2.2.2.2.1 (lcRunHostSize_MA_le_den idx st)
  have hR_le : farR.1.F ≤ S :=
    le_trans hFR.2.2.2.2.2.2.2.2.2.2.2.1 (lcRunHostSize_MR_le_den idx st)
  have hN_le : near.1.F ≤ 250 * S := le_trans hN.2.2.2.2.2.2.2.2.1 hN.2.2.2.1
  have hGtVal : (lcFlagsFin sp.A_sph gt).map Fin.val = gt :=
    lcFlagsFin_map_val_den sp.A_sph gt hN.2.2.2.2.2.1
  have hGtLen : (lcFlagsFin sp.A_sph gt).length = gt.length := by
    rw [← List.length_map Fin.val, hGtVal]
  let mpNTab : List ℕ := (List.range near.1.F).map (res.2.2.getD 2 id)
  let en : LcRunHostEmitNearIn :=
    { A_sph := sp.A_sph, Γ_top := lcFlagsFin sp.A_sph gt,
      sphCells := sp.sphCells, sphFA := sp.sphFaceAs,
      sideN := near.2.1, otnN := near.2.2.1, mpN := mpNTab, capCells := 20 * S }
  have hEmEq : en.emN = lcRunHostNearCells idx st := by
    unfold LcRunHostEmitNearIn.emN lcRunHostNearCells
    dsimp only [en, mpNTab]
    exact lcRunHost_lhFarCells_range_map sp.sphCells sp.sphFaceAs sp.sphFaceAs
      near.2.1 near.2.2.1 near.1.F (res.2.2.getD 2 id)
      hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun u hu => by rw [hN.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
      (fun u hu => by rw [hN.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
      hN.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTopEq : en.topNodes = lcRunHostTopNodes idx st := rfl
  let hdr : List ℕ := [pHMap,
    pCore + 38 + 6268 * S + 3,
    pCore + 38 + 6268 * S + 3 + farA.1.F,
    pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
    near.2.2.2, pCore + 38 + 1757 * S, gt.length,
    pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
    pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
    pCore + 38 + 1627 * S, pCore + 38 + 1629 * S]
  let x : DoEmitNearAuxIn :=
    { en := en, S := S, DSp := lcRunSphereDesc idx st ptSp, DHdr := hdr,
      pSpDesc := ptSp.pDesc, pCore := pCore, pEmitScr := pEmitScr,
      pSphLb := ptSp.pSphLb, pSphPF := ptSp.pSphPF, pSphPO := ptSp.pSphPO,
      pSphVF := ptSp.pSphVF, pSphVO := ptSp.pSphVO,
      pSphEF := ptSp.pSphEF, pSphEO := ptSp.pSphEO, pSphFA := ptSp.pSphFA,
      pMpN := pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
      pGamTop := pCore + 38 + 1757 * S,
      pSideN := pCore + 38 + 2007 * S,
      pOtnN := pCore + 38 + 2507 * S }
  refine ⟨x, ?_, fun v => ?_⟩
  · refine ⟨h1, h2, c1, c2, hdisj, hunion, hc, ?_, hcost⟩
    dsimp only [doEmitNearAuxSpec]
    simp only [mul_assoc]
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, ?_⟩, ?_⟩
    · have hDSp := list75_den_getD (ptSp.pXb) (ptSp.pYb) (ptSp.pInG1) (ptSp.pInG2)
        (ptSp.pOmC) (ptSp.pLam) (ptSp.pW1Phi) (ptSp.pW1Nds) (ptSp.pS1Phi) (ptSp.pS1Nds)
        (ptSp.pW2Phi) (ptSp.pW2Nds) (ptSp.pS2Phi) (ptSp.pS2Nds)
        (ptSp.pSphT0) (ptSp.pSphT1) (ptSp.pSphT2) (ptSp.pSphLb)
        (ptSp.pSphNodeMask) (ptSp.pSphEdgeCell) (ptSp.pSphFace) (ptSp.pSphNp)
        (ptSp.pSphPF) (ptSp.pSphPO) (ptSp.pSphVF) (ptSp.pSphVO) (ptSp.pSphEF) (ptSp.pSphEO)
        (ptSp.pSphFA) (ptSp.pSphFB) (ptSp.pSphChord)
        (ptSp.pDVFlat) (ptSp.pDVOffs) (ptSp.pDEFlat) (ptSp.pDEOffs)
        (ptSp.pGamFlat) (ptSp.pGamOffs) (ptSp.pInVAll) (ptSp.pInEAll) (ptSp.pCoreEAll)
        (ptSp.pCoreVTop) (ptSp.pCoreETop) (sp.fa) (sp.fOpen) (sp.fOut)
        (sp.Xb.length) (sp.Yb.length) (sp.inG1.length) (sp.inG2.length) (sp.Ωc.length) (sp.Λ.length)
        (sp.W1.i1) (sp.W1.i2) (sp.W1.Φ.length) (sp.W1.nds.length)
        (sp.S1.i1) (sp.S1.i2) (sp.S1.Φ.length) (sp.S1.nds.length)
        (sp.W2.i1) (sp.W2.i2) (sp.W2.Φ.length) (sp.W2.nds.length)
        (sp.S2.i1) (sp.S2.i2) (sp.S2.Φ.length) (sp.S2.nds.length)
        (sp.A_sph.F) (sp.sphCells.length) ((sp.sphCells.map Cell.ports).flatten.length)
        ((sp.sphCells.map Cell.verts).flatten.length) ((sp.sphCells.map Cell.edges).flatten.length)
        ((sp.D.map Cycle.verts).flatten.length) ((sp.D.map Cycle.edges).flatten.length)
        (sp.Γ.flatten.length)
      have hDHdr := list13_den_getD pHMap (pCore + 38 + 6268 * S + 3)
        (pCore + 38 + 6268 * S + 3 + farA.1.F)
        (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
        near.2.2.2 (pCore + 38 + 1757 * S) gt.length
        (pCore + 38 + 2007 * S) (pCore + 38 + 2507 * S)
        (pCore + 38 + 1577 * S) (pCore + 38 + 1579 * S)
        (pCore + 38 + 1627 * S) (pCore + 38 + 1629 * S)
      have hEmLe : (en.emN.flatMap Cell.encode).length ≤ 20 * S := by
        rw [hEmEq]; exact le_trans (nearCells_enc_le_rest idx st) hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hMpLen : mpNTab.length = near.1.F := by simp [mpNTab]
      have hCoreW' : pCore + 38 + 15694 * S < 2 ^ w := hCoreW
      have hGtLe : gt.length ≤ 250 * S := hN.2.2.2.2.2.2.2.1
      have hSphFLe : sp.A_sph.F ≤ 250 * S := hN.2.2.2.1
      have hGamBound : pCore + 38 + 1757 * S + gt.length < 2 ^ w := by wr_omega
      have hSideBound : pCore + 38 + 2007 * S + near.2.1.length < 2 ^ w := by
        rw [hN.2.2.2.2.2.2.2.2.2.2.2.1]; wr_omega
      have hOtnBound : pCore + 38 + 2507 * S + near.2.2.1.length < 2 ^ w := by
        rw [hN.2.2.2.2.2.2.2.2.2.2.2.2.1]; wr_omega
      have hMpBound : pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F + mpNTab.length < 2 ^ w := by
        rw [hMpLen]; wr_omega
      have hCore13 : pCore + 13 < 2 ^ w := by wr_omega
      refine ⟨hS1, rfl, hGtLen ▸ hN.2.2.2.2.2.2.2.1,
        hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun u hu => ⟨by rw [hN.2.2.2.2.2.2.2.2.2.2.2.1]; exact hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu,
          by rw [hN.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu⟩,
        fun u hu => by rw [hMpLen]; exact hN.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
        hEmLe,
        hDSp.1, hDSp.2.1, hDSp.2.2.1, hDSp.2.2.2.1, hDSp.2.2.2.2.1, hDSp.2.2.2.2.2.1,
        hDSp.2.2.2.2.2.2.1, hDSp.2.2.2.2.2.2.2.1, hDSp.2.2.2.2.2.2.2.2.1, hDSp.2.2.2.2.2.2.2.2.2,
        hDHdr.1, hDHdr.2.1, hDHdr.2.2.1, hGtLen.symm ▸ hDHdr.2.2.2.1,
        hDHdr.2.2.2.2.1, hDHdr.2.2.2.2.2,
        hSpF.1, hCore13,
        hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by dsimp only [x, en]; rw [hGtLen]; exact hGamBound,
        hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [← hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hSideBound, hOtnBound, hMpBound,
        hEmitW, hw4⟩
    · dsimp only [x, en, hdr, mpNTab]
      rw [← nodeMapLabEnc_eq_tab_den sp.A_sph, hGtVal]
      exact hmem
  · intro h' c' hq
    simp only [doEmitNearAuxSpec, Assn.iSup_apply] at hq ⊢
    refine ⟨pCore, pHMap, pEmitScr, ?_⟩
    dsimp only [x, en, hdr, mpNTab] at hq
    rw [← nodeMapLabEnc_eq_tab_den sp.A_sph, hGtVal, hGtLen, hEmEq, hTopEq] at hq
    exact hq

end MinorDecomp
