/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropC
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Restricted Linkage & Cycle `r0` Pullback (`BandAlgoLetterCrossRunCropD1`)

Implements and verifies `lcRunCropDoPostA` (first half of Stage 1 postprocessing):
1. Calls `lcPackCropTx` to write `cr.P_crop.encode` at `pPcrop`.
2. Calls `cropMapIdxSlice` to pull `C_{r0}.verts` through `vInv` at `pR0Verts`.
3. Returns `pcLen = cr.P_crop.encode.length`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Explicit linear time cost of `lcRunCropDoPostA`. -/
def lcRunCropDoPostACost (cylLen linkLen : ℕ) : ℕ :=
  300 * cylLen + 200 * linkLen + 400

/-- First half of Stage 1 postprocessing: packs `cr.P_crop` at `pPcrop` (`lcPackCropTx`), pulls
`C_{r0}.verts` through `vInv` at `pR0Verts` (`cropMapIdxSlice`), and returns `cr.P_crop.encode.length`. -/
wram_def lcRunCropDoPostA (packCropTx mapSlice : ℕ)
    (pCyl, pLink, r0, r, pTrace, pVInv, pEInv, pR0Verts, pPcrop) {
  pBX0 := mem[pTrace + 5]
  pBY0 := mem[pTrace + 6]
  stVr0 := mem[pCyl + 1 + 9 + r0]
  enVr0 := mem[pCyl + 1 + 9 + r0 + 1]
  lenR0 := enVr0 - stVr0
  pcLen := packCropTx(pLink, 0, r, pBX0, pBY0, pVInv, pEInv, pPcrop)
  t := mapSlice(pCyl, stVr0, lenR0, pVInv, pR0Verts)
  return pcLen
}

/-- Specification of `lcRunCropDoPostA`. -/
noncomputable def lcRunCropDoPostASpec (w : ℕ) :
    Spec (Lemma107Idx × LcRunCropTracePtrs × List ℕ × List ℕ) where
  pre := fun (idx, tp, vInv, eInv) args =>
    let cr := letterCrossCropDet idx
    let G := idx.S.graph
    let r0 := idx.c + 1
    let r0Len := if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts.length else 0
    ⨆ (pCyl : ℕ) (pLink : ℕ) (pVInv : ℕ) (pEInv : ℕ) (pR0Verts : ℕ) (pPcrop : ℕ),
      ⌜args = [pCyl, pLink, r0, idx.r, tp.pTrace, pVInv, pEInv, pR0Verts, pPcrop] ∧
        LcRunCropFacts idx ∧ tp.Fits idx w ∧
        vInv.length = G.n ∧ eInv.length = G.m ∧
        (∀ v < G.n, cr.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = cr.keptV.idxOf v) ∧
        (∀ e < G.m, cr.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = cr.keptE.idxOf e) ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧
        pLink + idx.linkEnc.length < 2 ^ w ∧
        pVInv + G.n < 2 ^ w ∧ pEInv + G.m < 2 ^ w ∧
        pR0Verts + r0Len < 2 ^ w ∧
        pPcrop + idx.linkEnc.length < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pLink idx.linkEnc *
      lcRunCropTraceAssn idx tp *
      Assn.list pVInv vInv * Assn.list pEInv eInv *
      Assn.free pR0Verts r0Len *
      Assn.free pPcrop idx.linkEnc.length
  post := fun (idx, tp, vInv, eInv) args ret =>
    let cr := letterCrossCropDet idx
    let r0 := idx.c + 1
    let r0Verts := (if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
    ⨆ (pCyl : ℕ) (pLink : ℕ) (pVInv : ℕ) (pEInv : ℕ) (pR0Verts : ℕ) (pPcrop : ℕ),
      ⌜args = [pCyl, pLink, r0, idx.r, tp.pTrace, pVInv, pEInv, pR0Verts, pPcrop] ∧
        ret = cr.P_crop.encode.length ∧
        cr.P_crop.encode.length ≤ idx.linkEnc.length⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pLink idx.linkEnc *
      lcRunCropTraceAssn idx tp *
      Assn.list pVInv vInv * Assn.list pEInv eInv *
      Assn.list pR0Verts r0Verts *
      Assn.list pPcrop cr.P_crop.encode * Assn.gc

end

private lemma lcRunCropDoPostA_r0_slice (idx : Lemma107Idx) (hr0_lt : idx.c + 1 < idx.s) :
    let r0f : Fin idx.s := ⟨idx.c + 1, hr0_lt⟩
    let stR0v := partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (9 + (idx.c + 1))
    idx.c + 1 + 11 < idx.cylEnc.length ∧
    idx.cylEnc.getD (idx.c + 1 + 10) 0 = stR0v ∧
    idx.cylEnc.getD (idx.c + 1 + 11) 0 = stR0v + (idx.C r0f).verts.length ∧
    (idx.cylEnc.drop stR0v).take (idx.C r0f).verts.length = (idx.C r0f).verts ∧
    stR0v + (idx.C r0f).verts.length ≤ idx.cylEnc.length := by
  intro r0f stR0v
  have hlen_ls := lcRun_cylParts_len idx
  have hringV := lcRun_cylParts_getD_ringV idx hr0_lt
  have hlen_enc : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).length < idx.cylEnc.length := by
    show _ < (encParts _).length; rw [encParts_length]; wr_omega
  have hstV := encParts_getD_start (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (i := 9 + (idx.c + 1)) (by wr_omega)
  have henV := encParts_getD_start (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (i := 9 + (idx.c + 1) + 1) (by wr_omega)
  have hsucc := partStart_succ (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (i := 9 + (idx.c + 1)) (by wr_omega)
  rw [hringV] at hsucc
  have hdt := encParts_drop_take (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (i := 9 + (idx.c + 1)) (by wr_omega)
  rw [hringV] at hdt
  have hle := partStart_add_le (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (i := 9 + (idx.c + 1)) (by wr_omega)
  rw [hringV] at hle
  refine ⟨by wr_omega, ?_, ?_, hdt, hle⟩
  · show (encParts _).getD _ 0 = _; rw [show idx.c + 1 + 10 = 9 + (idx.c + 1) + 1 by wr_omega]; exact hstV
  · show (encParts _).getD _ 0 = _; rw [show idx.c + 1 + 11 = 9 + (idx.c + 1) + 1 + 1 by wr_omega, henV, hsucc]

private def lcCropD1ARestTrace (cr : LetterCrossCropDet) (tp : LcRunCropTracePtrs) : Assn :=
  Assn.list tp.pGamG cr.Γ_gFlags * Assn.list tp.pOmG cr.Ω_g *
  Assn.list tp.pVMask cr.vMask_g * Assn.list tp.pEMask cr.eMask_g *
  Assn.list tp.pExt [cr.x0, cr.xLast, cr.yFirst, cr.yLast] * Assn.list tp.pMCI0Old cr.mCI0Old

section DoPostAProof

attribute [local irreducible] letterCrossCropDet cylParts encParts Lemma107Idx.cylEnc
  TracedMap.fullTrace lcSideMaskDet lcChordTabDet lcEdgeCellTabDet lcNodeMaskDet
  lcCropD1ARestTrace

private lemma lcRunCropDoPostA_trace_getElems (idx : Lemma107Idx) (tp : LcRunCropTracePtrs)
    {TD : List ℕ} (hTD : lcRunCropTraceDesc idx tp = TD) :
    ∃ hL : TD.length = 10,
    TD[5]'(by wr_omega) = tp.pBX0 ∧ TD[6]'(by wr_omega) = tp.pBY0 := by
  subst hTD; exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
/-- Verification of `lcRunCropDoPostA` with explicit linear cost. -/
public theorem lcRunCropDoPostA_meets {w : ℕ} {p : Program}
    {fn packCropTx mapSlice : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropDoPostA packCropTx mapSlice))
    (hPK : Meets w p packCropTx ((lcPackCropTxSpec w).withCost fun x _ => lcPackCropTxCost x))
    (hMS : Meets w p mapSlice ((cropMapIdxSliceSpec w).withCost fun x _ => cropMapIdxSliceCost x.len)) :
    Meets w p fn ((lcRunCropDoPostASpec w).withCost fun x _ =>
      lcRunCropDoPostACost x.1.cylEnc.length x.1.linkEnc.length) := by
  sep_enter ⟨idx, tp, vInv, eInv⟩ with hf htpFits hvInvL heInvL
    hvInvOk heInvOk hpCyl hpLink hpVInv hpEInv hpR0 hpPc hw10
  have hr0_lt : idx.c + 1 < idx.s := hf.hr0_lt
  let r0f : Fin idx.s := ⟨idx.c + 1, hr0_lt⟩
  obtain ⟨_, _, hn_le, hm_le, _, hs_le, _, hr_le, _, _, _, _⟩ := lcRun_cylParts_size_bounds idx hf
  have hlenR0_le : (idx.C r0f).verts.length ≤ idx.cylEnc.length := lcRun_ring_len_le_enc idx hr0_lt
  obtain ⟨hE_gt, hstV_E, henV_E, hslice_r0, hstV_add_le⟩ := lcRunCropDoPostA_r0_slice idx hr0_lt
  generalize hst_eq : partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (9 + (idx.c + 1)) = stR0v
    at hstV_E henV_E hslice_r0 hstV_add_le
  generalize hE_eq : idx.cylEnc = E at *
  generalize hTD_eq : lcRunCropTraceDesc idx tp = TD
  obtain ⟨hTDL, hTD5, hTD6⟩ := lcRunCropDoPostA_trace_getElems idx tp hTD_eq
  generalize hcr_eq : letterCrossCropDet idx = cr at *
  have hPostFacts :
      cr.keptV = ascCompactList idx.S.graph.n cr.vMask_g ∧
      cr.keptE = ascCompactList idx.S.graph.m cr.eMask_g ∧
      cr.vInv = ascInvTable idx.S.graph.n cr.keptV ∧
      cr.eInv = ascInvTable idx.S.graph.m cr.keptE ∧
      cr.P_crop = ⟨(List.range idx.r).map fun j =>
        cropLinkagePathDet (cr.bX0.getD j 0) (cr.bY0.getD j 0) cr.vInv cr.eInv (idx.L.getD j ⟨[], []⟩)⟩ ∧
      cr.bX0.length = idx.r ∧ cr.bY0.length = idx.r ∧
      (∀ v ∈ (idx.C r0f).verts, v < idx.S.graph.n ∧ cr.vMask_g.getD v 0 ≠ 0) ∧
      (∀ j < idx.r,
        let Q := idx.L.getD j ⟨[], []⟩
        let ba := cr.bX0.getD j 0
        let bb := cr.bY0.getD j 0
        Q.edges.length + 1 = Q.verts.length ∧ ba + bb + 1 < Q.verts.length ∧
        (∀ v ∈ Q.verts, v < idx.S.graph.n) ∧ (∀ e ∈ Q.edges, e < idx.S.graph.m) ∧
        (∀ v ∈ (Q.verts.drop ba).take (Q.verts.length - bb - ba), cr.vMask_g.getD v 0 ≠ 0) ∧
        (∀ e ∈ (Q.edges.drop ba).take (Q.verts.length - bb - ba - 1), cr.eMask_g.getD e 0 ≠ 0)) := by
    have hraw := hf.hRawG_eq; rw [hcr_eq] at hraw
    have hinv := hf.hInvCrop; rw [hcr_eq] at hinv
    refine ⟨hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hinv.1, hinv.2.1, hinv.2.2, ?_, ?_,
      hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · rw [hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp
    · rw [hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp
  have hLinks : idx.cylEnc = E ∧ lcRunCropTraceDesc idx tp = TD ∧ letterCrossCropDet idx = cr :=
    ⟨hE_eq, hTD_eq, hcr_eq⟩
  clear hE_eq hTD_eq hcr_eq hst_eq
  have htpT : tp.pTrace + 10 < 2 ^ w := htpFits.1
  have hTraceUnp : lcRunCropTraceAssn idx tp = Assn.list tp.pTrace TD * lcCropD1ARestTrace cr tp *
      Assn.list tp.pBX0 cr.bX0 * Assn.list tp.pBY0 cr.bY0 := by
    unfold lcRunCropTraceAssn lcCropD1ARestTrace; rw [← hLinks.2.1, ← hLinks.2.2]; ac_rfl
  sep_apply hTraceUnp
  sep_step; rw [hTD5]; sep_step; rw [hTD6]
  sep_step
  sep_step
  sep_step; have hlenR0_sub : enVr0 - stVr0 = (idx.C r0f).verts.length := by
    rw [hstVr0, henVr0, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]
    rw [show idx.c + 11 = idx.c + 1 + 10 by wr_omega,
        show idx.c + 12 = idx.c + 1 + 11 by wr_omega, hstV_E, henV_E]
    exact Nat.add_sub_cancel_left _ _
  rw [hlenR0_sub]
  have hstVr0' : stVr0 = stR0v := by
    rw [hstVr0, ← List.getD_eq_getElem _ 0, show idx.c + 11 = idx.c + 1 + 10 by wr_omega]
    exact hstV_E
  subst stVr0
  clear hTD5 hTD6 henVr0 hlenR0_sub
  obtain ⟨hKV_eq, hKE_eq, hvInv_cr, heInv_cr, hPcrop_eq, hbXL, hbYL, hr0_ok, hL_ok⟩ := hPostFacts
  obtain ⟨_, _, _, _, _, htpBX, htpBY, _, _⟩ := htpFits
  -- Call 1: `lcPackCropTx` for `cr.P_crop.encode`
  have hPcrop_det : lcCropTxDet idx.L 0 idx.r cr.bX0 cr.bY0 vInv eInv = cr.P_crop := by
    rw [hPcrop_eq, hvInv_cr, heInv_cr, hKV_eq, hKE_eq]
    exact lcRun_vInv_agree_cropTx
      (by rw [← hKV_eq]; exact hvInvOk) (by rw [← hKE_eq]; exact heInvOk) hL_ok
  have hPcrop_le : cr.P_crop.encode.length ≤ idx.linkEnc.length := by
    rw [← hPcrop_det]
    exact lcRun_cropTx_encode_le (by rw [hf.hL_len]) (fun j hj => ⟨(hL_ok j hj).1, (hL_ok j hj).2.1⟩)
  sep_apply (lcRun_free_split pPcrop cr.P_crop.encode.length idx.linkEnc.length hPcrop_le)
  rw [← hPcrop_det]
  have hL_cropOk : ∀ j < idx.r, CropPathOk (cr.bX0.getD j 0) (cr.bY0.getD j 0) vInv eInv
      (idx.L.getD (0 + j) ⟨[], []⟩) := by
    intro j hj; simp only [Nat.zero_add]
    obtain ⟨h1, h2, h3, h4, _, _⟩ := hL_ok j hj
    exact ⟨h1, h2, fun v hv => by rw [hvInvL]; exact h3 v hv, fun e he => by rw [heInvL]; exact h4 e he⟩
  have hL_len_eq : 0 + idx.r ≤ idx.L.length := by rw [hf.hL_len]; wr_omega
  have hlink_def : idx.linkEnc = (Transaction.mk idx.L).encode := rfl
  have hpLink_tx : pLink + ({ paths := idx.L } : Transaction).encode.length < 2 ^ w := hpLink
  have hpPc_det : pPcrop + (lcCropTxDet idx.L 0 idx.r cr.bX0 cr.bY0 vInv eInv).encode.length < 2 ^ w := by
    rw [hPcrop_det]; wr_omega
  sep_step from ({
    Ps := idx.L, s := 0, r := idx.r, bA := cr.bX0, bB := cr.bY0, vInv := vInv, eInv := eInv
  } : PackCropTxInput)
  rw [hPcrop_det] at *
  -- Call 2: `cropMapIdxSlice` for `r0Verts`
  have hr0Len_eq : (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0) =
      (idx.C r0f).verts.length := by simp [hr0_lt, r0f]
  rw [hr0Len_eq] at hpR0 ⊢
  have hr0_mem_lt : ∀ v ∈ (E.drop stR0v).take (idx.C r0f).verts.length, v < vInv.length := by
    rw [hslice_r0, hvInvL]; intro v hv; exact (hr0_ok v hv).1
  sep_step from ({
    src := E, off := stR0v, len := (idx.C r0f).verts.length, tbl := vInv
  } : MapIdxSliceInput)
  have hr0Verts_eq : ((E.drop stR0v).take (idx.C r0f).verts.length).map (fun v => vInv.getD v 0) =
      (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts else []).map fun v => cr.vInv.getD v 0 := by
    rw [hslice_r0, hvInv_cr, hKV_eq]
    simp only [hr0_lt, ↓reduceDIte]
    exact lcRun_vInv_agree_list (by rw [← hKV_eq]; exact hvInvOk) hr0_ok
  rw [hr0Verts_eq]
  sep_apply hTraceUnp.symm
  have hEL : idx.cylEnc.length = E.length := congrArg List.length hLinks.1
  have hlink_len : ({ paths := idx.L } : Transaction).encode.length = idx.linkEnc.length := rfl
  have hpcLen_ret : pcLen = cr.P_crop.encode.length := by assumption
  subst hpcLen_ret
  dsimp only [lcPackCropTxCost, cropMapIdxSliceCost, lcRunCropDoPostACost]
  refine SE.ret ((EvalsTo.reg 14).congr_val rfl) rfl rfl ?_
  dsimp only [Spec.withCost, lcRunCropDoPostASpec]
  rw [hLinks.1, hLinks.2.2]
  sep_exists pCyl, pLink, pVInv, pEInv, pR0Verts, pPcrop
  have ht_le : (idx.C r0f).verts.length ≤ E.length := hlenR0_le
  simp only [Expr.size]; wr_omega

end DoPostAProof

end MinorDecomp
