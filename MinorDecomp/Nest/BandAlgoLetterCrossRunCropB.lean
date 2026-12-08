/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropRays
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
public import MinorDecomp.Nest.BandAlgoLayersMain
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Cycle Tracing and `C_{r0}` Mask (`BandAlgoLetterCrossRunCropB`)

Implements the generic grounded-cycle tracer `lcRunCropTraceOne` (reused for both `C_g` and
`C_{r0}`), the Stage 1 trace output descriptor `LcRunCropTracePtrs` / `lcRunCropTraceAssn`, and
the `C_{r0}` closed inner vertex mask procedure `lcRunCropTraceR0` (`mCI0Old`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Cycle-Part Indexing Lemmas and Work-Descriptor Accessors -/

public section

theorem lcRun_cylParts_getD_ringV (idx : Lemma107Idx) {i : ℕ} (hi : i < idx.s) :
    (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + i) [] =
      (idx.C ⟨i, hi⟩).verts := by
  unfold cylParts
  wr_set hdr : List (List ℕ) :=
    [[idx.s, idx.K, idx.R.cells.length], idx.S.graph.encode, idx.S.sites, idx.R.encode,
     idx.T.map.encode, [idx.T.outerFlag.1, idx.T.centerFlag.1],
     List.ofFn (fun i => (idx.T.shrunkFace (fun _ => false) i).1),
     List.ofFn (fun i => (idx.T.shrunkFace (fun _ => true) i).1),
     List.ofFn (fun i => (idx.arcChoice i).toNat)]
  have hhdr : hdr.length = 9 := rfl
  have hlen : 9 + i <
      (hdr ++ List.ofFn (fun j => (idx.C j).verts) ++ List.ofFn (fun j => (idx.C j).edges) ++
        List.ofFn (fun k => (idx.P k).verts) ++ List.ofFn (fun k => (idx.P k).edges) ++
        List.ofFn (fun j => idx.T.innerMask idx.arcChoice
          (idx.T.fullTrace idx.hR (idx.hN.grounded j) (idx.hN.avoids_center j))) ++
        List.ofFn idx.T.chordWords).length := by simp [hhdr]; wr_omega
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by simp [hhdr]; wr_omega)]
  simp only [List.getElem_ofFn]
  congr 2; exact Fin.ext (by simp [hhdr])

theorem lcRun_cylParts_getD_ringE (idx : Lemma107Idx) {i : ℕ} (hi : i < idx.s) :
    (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + idx.s + i) [] =
      (idx.C ⟨i, hi⟩).edges := by
  unfold cylParts
  wr_set hdr : List (List ℕ) :=
    [[idx.s, idx.K, idx.R.cells.length], idx.S.graph.encode, idx.S.sites, idx.R.encode,
     idx.T.map.encode, [idx.T.outerFlag.1, idx.T.centerFlag.1],
     List.ofFn (fun i => (idx.T.shrunkFace (fun _ => false) i).1),
     List.ofFn (fun i => (idx.T.shrunkFace (fun _ => true) i).1),
     List.ofFn (fun i => (idx.arcChoice i).toNat)]
  have hhdr : hdr.length = 9 := rfl
  have hlen : 9 + idx.s + i <
      (hdr ++ List.ofFn (fun j => (idx.C j).verts) ++ List.ofFn (fun j => (idx.C j).edges) ++
        List.ofFn (fun k => (idx.P k).verts) ++ List.ofFn (fun k => (idx.P k).edges) ++
        List.ofFn (fun j => idx.T.innerMask idx.arcChoice
          (idx.T.fullTrace idx.hR (idx.hN.grounded j) (idx.hN.avoids_center j))) ++
        List.ofFn idx.T.chordWords).length := by simp [hhdr]; wr_omega
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by simp [hhdr]; wr_omega),
    List.getElem_append_left (by simp [hhdr]; wr_omega)]
  simp only [List.getElem_ofFn]
  congr 2; exact Fin.ext (by simp [hhdr]; wr_omega)

theorem lcRun_ring_len_le_enc (idx : Lemma107Idx) {i : ℕ} (hi : i < idx.s) :
    (idx.C ⟨i, hi⟩).verts.length ≤ idx.cylEnc.length := by
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hlen : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lcRun_cylParts_len idx
  have h := lcRun_part_len_le_encParts ls (i := 9 + i) (by wr_omega)
  rwa [lcRun_cylParts_getD_ringV idx hi] at h

end

/-! ## 2. Stage 1 Trace Output Pointers and Descriptor -/

@[expose] public section

/-- Pointers produced by Stage 1 tracing (`lcRunCropTrace`, calls 4–7) and consumed by
`lcRunCropBuild` (calls 8–10). -/
structure LcRunCropTracePtrs where
  pTrace : ℕ
  pGamG : ℕ
  pOmG : ℕ
  pVMask : ℕ
  pEMask : ℕ
  pBX0 : ℕ
  pBY0 : ℕ
  pExt : ℕ
  pMCI0Old : ℕ

/-- 10-word descriptor stored at `tp.pTrace`:
`[pGamG, pOmG, |Ω_g|, pVMask, pEMask, pBX0, pBY0, pExt, pMCI0Old, 0]`. -/
noncomputable def lcRunCropTraceDesc (idx : Lemma107Idx) (tp : LcRunCropTracePtrs) : List ℕ :=
  let cr := letterCrossCropDet idx
  [tp.pGamG, tp.pOmG, cr.Ω_g.length, tp.pVMask, tp.pEMask,
   tp.pBX0, tp.pBY0, tp.pExt, tp.pMCI0Old, 0]

/-- Ownership of all Stage 1 trace outputs (descriptor + 8 immutable arrays). -/
noncomputable def lcRunCropTraceAssn (idx : Lemma107Idx) (tp : LcRunCropTracePtrs) : Assn :=
  let cr := letterCrossCropDet idx
  Assn.list tp.pTrace (lcRunCropTraceDesc idx tp) *
  Assn.list tp.pGamG cr.Γ_gFlags *
  Assn.list tp.pOmG cr.Ω_g *
  Assn.list tp.pVMask cr.vMask_g *
  Assn.list tp.pEMask cr.eMask_g *
  Assn.list tp.pBX0 cr.bX0 *
  Assn.list tp.pBY0 cr.bY0 *
  Assn.list tp.pExt [cr.x0, cr.xLast, cr.yFirst, cr.yLast] *
  Assn.list tp.pMCI0Old cr.mCI0Old

/-- Word-size fit predicate for Stage 1 trace pointers. -/
def LcRunCropTracePtrs.Fits (idx : Lemma107Idx) (tp : LcRunCropTracePtrs) (w : ℕ) : Prop :=
  let cr := letterCrossCropDet idx
  let G := idx.S.graph
  tp.pTrace + 10 < 2 ^ w ∧
  tp.pGamG + cr.Γ_gFlags.length < 2 ^ w ∧
  tp.pOmG + cr.Ω_g.length < 2 ^ w ∧
  tp.pVMask + G.n < 2 ^ w ∧
  tp.pEMask + G.m < 2 ^ w ∧
  tp.pBX0 + idx.r < 2 ^ w ∧
  tp.pBY0 + idx.r < 2 ^ w ∧
  tp.pExt + 4 < 2 ^ w ∧
  tp.pMCI0Old + G.n < 2 ^ w

/-! ## 3. `lcRunCropTraceOne`: Generic Cycle Tracer + Inner Side Scan -/

/-- Explicit linear cost of `lcRunCropTraceOne`. -/
def lcRunCropTraceOneCost (cylLen : ℕ) : ℕ := 1000 * cylLen + 600

/-- Trace grounded cycle `ringIdx < s` of the cylinder into `pGamRaw`, run `peelMapScan` seeded at
`ctrF` (writing `onC` at `pOnC`, `sideIn` at `pTank`, and the aligned cycle at `pCycA`), and return
the traced cycle length `lenF`. -/
wram_def lcRunCropTraceOne (traceCycle peelScan : ℕ)
    (pCyl, ringIdx, s, F, ctrF, pPT0, pPT1, pPT2, pNode, pCh, pEC,
     pTmpIdxs, pGamRaw, pOnC, pTank, pCycA) {
  stV := mem[pCyl + 1 + 9 + ringIdx]
  enV := mem[pCyl + 1 + 9 + ringIdx + 1]
  lenC := enV - stV
  stE := mem[pCyl + 1 + 9 + s + ringIdx]
  lenF := traceCycle(pCyl + stV, pCyl + stE, lenC, pNode, pEC, pCh, pTmpIdxs, pGamRaw)
  t := peelScan(pPT0, pPT1, pPT2, F, pGamRaw, lenF, ctrF, pOnC, pTank, pCycA)
  return lenF
}

/-- Specification of `lcRunCropTraceOne` for any grounded cycle `i : Fin idx.s`. -/
noncomputable def lcRunCropTraceOneSpec (w : ℕ) : Spec (Σ idx : Lemma107Idx, Fin idx.s) where
  pre := fun ⟨idx, i⟩ args =>
    let M := idx.T.map; let G := idx.S.graph; let R := idx.R
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let nc := R.cells.length; let lenC := (idx.C i).verts.length
    let cTab := lcChordTabDet R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
    ⨆ (pCyl : ℕ) (pPT0 : ℕ) (pPT1 : ℕ) (pPT2 : ℕ) (pNode : ℕ) (pCh : ℕ) (pEC : ℕ)
      (pTmpIdxs : ℕ) (pGamRaw : ℕ) (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ),
      ⌜args = [pCyl, i.1, idx.s, M.F, idx.T.centerFlag.1,
               pPT0, pPT1, pPT2, pNode, pCh, pEC,
               pTmpIdxs, pGamRaw, pOnC, pTank, pCycA] ∧
        LcRunCropFacts idx ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧
        pPT0 + M.F < 2 ^ w ∧ pPT1 + M.F < 2 ^ w ∧ pPT2 + M.F < 2 ^ w ∧
        pNode + G.n < 2 ^ w ∧ pCh + 10 * nc < 2 ^ w ∧ pEC + G.m < 2 ^ w ∧
        pTmpIdxs + lenC < 2 ^ w ∧ pGamRaw + lenC < 2 ^ w ∧
        pOnC + M.F < 2 ^ w ∧ pTank + (M.F + M.F) < 2 ^ w ∧ pCycA + lenC < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pPT0 (mapT0Table M.toMap) * Assn.list pPT1 (mapT1Table M.toMap) *
      Assn.list pPT2 (mapT2Table M.toMap) * Assn.list pNode (lcNodeMaskDet M G.n) *
      Assn.list pCh cTab * Assn.list pEC (lcEdgeCellTabDet R.cells G.m) *
      Assn.free pTmpIdxs lenC * Assn.free pGamRaw lenC *
      Assn.free pOnC M.F * Assn.free pTank (M.F + M.F) * Assn.free pCycA lenC
  post := fun ⟨idx, i⟩ args ret =>
    let M := idx.T.map; let G := idx.S.graph; let R := idx.R
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let cTab := lcChordTabDet R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
    let F_i := idx.T.fullTrace idx.hR (idx.hN.grounded i) (idx.hN.avoids_center i)
    let sideIn := lcSideMaskDet M.toMap F_i idx.T.centerFlag
    let cycA := alignCycleBySideDet M.toMap F_i sideIn
    ⨆ (pCyl : ℕ) (pPT0 : ℕ) (pPT1 : ℕ) (pPT2 : ℕ) (pNode : ℕ) (pCh : ℕ) (pEC : ℕ)
      (pTmpIdxs : ℕ) (pGamRaw : ℕ) (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ),
      ⌜args = [pCyl, i.1, idx.s, M.F, idx.T.centerFlag.1,
               pPT0, pPT1, pPT2, pNode, pCh, pEC,
               pTmpIdxs, pGamRaw, pOnC, pTank, pCycA] ∧
        ret = F_i.length ∧ F_i.length ≤ (idx.C i).verts.length⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pPT0 (mapT0Table M.toMap) * Assn.list pPT1 (mapT1Table M.toMap) *
      Assn.list pPT2 (mapT2Table M.toMap) * Assn.list pNode (lcNodeMaskDet M G.n) *
      Assn.list pCh cTab * Assn.list pEC (lcEdgeCellTabDet R.cells G.m) *
      Assn.list pGamRaw (F_i.map Fin.val) *
      Assn.list pOnC (cycleMarkArray M.toMap F_i) *
      Assn.list pTank sideIn *
      Assn.list pCycA (cycA.map Fin.val) * Assn.gc

end

private instance lcRunCropB_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

private lemma chordTabDet_len (cells : List Cell) (cw : ℕ → List ℕ) :
    (lcChordTabDet cells cw).length = 10 * cells.length := by
  simp [lcChordTabDet]

set_option maxHeartbeats 800000 in
/-- Verification of `lcRunCropTraceOne` with explicit linear cost. -/
public theorem lcRunCropTraceOne_meets {w : ℕ} {p : Program} {fn traceCycle peelScan : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropTraceOne traceCycle peelScan))
    (hTC : Meets w p traceCycle ((layerTraceCycleSpec w).withCost fun x _ => 320 * x.D.verts.length + 80))
    (hPS : Meets w p peelScan ((peelMapScanSpec w).withCost fun s _ => peelMapScanCost s.M.F s.C.length)) :
    Meets w p fn ((lcRunCropTraceOneSpec w).withCost fun x _ => lcRunCropTraceOneCost x.1.cylEnc.length) := by
  sep_enter ⟨idx, i⟩ with hf hpCyl hpPT0 hpPT1 hpPT2 hpNode hpCh hpEC hpTmp hpGam hpOnC hpTank hpCycA hw10
  generalize hls_eq : cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P = ls
  have henc_ls : idx.cylEnc = encParts ls := by rw [← hls_eq]; rfl
  have hlen_ls : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := by
    rw [← hls_eq]; exact lcRun_cylParts_len idx
  have hringV : ls.getD (9 + i.1) [] = (idx.C i).verts := by
    rw [← hls_eq]; exact lcRun_cylParts_getD_ringV idx i.2
  have hringE : ls.getD (9 + idx.s + i.1) [] = (idx.C i).edges := by
    rw [← hls_eq]; exact lcRun_cylParts_getD_ringE idx i.2
  have htrace_eq :
      traceCycleDet (idx.C i)
        (fun v => decide ((lcNodeMaskDet idx.T.map idx.S.graph.n).getD v 0 ≠ 0))
        (fun e => (lcEdgeCellTabDet idx.R.cells idx.S.graph.m).getD e 0)
        (chordLookup10 (lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) [])) =
      (idx.T.fullTrace idx.hR (idx.hN.grounded i) (idx.hN.avoids_center i)).map Fin.val := by
    rw [← hls_eq]; exact lcRun_traceCycle_cyl_eq idx.T idx.hR hf.hCyl idx.arcChoice idx.hN idx.P i
  have hF_le : idx.T.map.F ≤ (encParts ls).length := henc_ls ▸ (lcRun_cylParts_size_bounds idx hf).1
  have hlenC_le : (idx.C i).verts.length ≤ (encParts ls).length := henc_ls ▸ lcRun_ring_len_le_enc idx i.2
  have hpCyl' : pCyl + (encParts ls).length < 2 ^ w := henc_ls ▸ hpCyl
  have hcost_eq : lcRunCropTraceOneCost idx.cylEnc.length = lcRunCropTraceOneCost (encParts ls).length := by
    rw [henc_ls]
  have hLinks : cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P = ls ∧ idx.cylEnc = encParts ls :=
    ⟨hls_eq, henc_ls⟩
  clear hls_eq henc_ls hpCyl
  have hlen_enc : ls.length < (encParts ls).length := by rw [encParts_length]; wr_omega
  have hiV : 9 + i.1 < ls.length := by wr_omega
  have hiE : 9 + idx.s + i.1 < ls.length := by wr_omega
  have hstV_eq := encParts_getD_start ls (i := 9 + i.1) (by wr_omega)
  have henV_eq := encParts_getD_start ls (i := 9 + i.1 + 1) (by wr_omega)
  have hstE_eq := encParts_getD_start ls (i := 9 + idx.s + i.1) (by wr_omega)
  have hsuccV := partStart_succ ls hiV
  have hleV := partStart_add_le ls hiV
  have hleE := partStart_add_le ls hiE
  rw [hringV] at hsuccV hleV
  rw [hringE] at hleE
  have hCE_len : (idx.C i).edges.length = (idx.C i).verts.length := (idx.hN.grounded i).1.2.1
  have hCV_lt : ∀ v ∈ (idx.C i).verts, v < (lcNodeMaskDet idx.T.map idx.S.graph.n).length := fun v hv => by
    rw [lcRun_nodeMask_length]; exact (idx.hN.grounded i).1.2.2.2.2.1 v hv
  have hCE_lt : ∀ e ∈ (idx.C i).edges,
      e < (lcEdgeCellTabDet idx.R.cells idx.S.graph.m).length ∧
      10 * (lcEdgeCellTabDet idx.R.cells idx.S.graph.m).getD e 0 + 10 ≤
        (lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []).length := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have he_m : (idx.C i).edges[j] < idx.S.graph.m := (idx.hN.grounded i).1.edge_lt ⟨j, hj⟩
    refine ⟨by rw [lcRun_edgeCellTab_length]; exact he_m, ?_⟩
    rw [chordTabDet_len]
    have hlt := lcRun_edgeCellTab_lt idx.R.cells idx.S.graph.m ((idx.C i).edges[j]) hf.hR_pos
    wr_omega
  have hch_len : (lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []).length =
      10 * idx.R.cells.length := chordTabDet_len _ _
  have hnm_len : (lcNodeMaskDet idx.T.map idx.S.graph.n).length = idx.S.graph.n := lcRun_nodeMask_length _ _
  have hec_len : (lcEdgeCellTabDet idx.R.cells idx.S.graph.m).length = idx.S.graph.m := lcRun_edgeCellTab_length _ _
  sep_apply (congrArg (Assn.list pCyl) hLinks.2)
  rw [hcost_eq]
  -- Read `stV`, `enV`, `lenC`, `stE`
  sep_step; have hstV' : stV = partStart ls (9 + i.1) := by
    rw [hstV, ← List.getD_eq_getElem _ 0, show i.1 + 10 = 9 + i.1 + 1 by wr_omega]; exact hstV_eq
  subst hstV'
  sep_step; have henV' : enV = partStart ls (9 + i.1 + 1) := by
    rw [henV, ← List.getD_eq_getElem _ 0, show i.1 + 11 = 9 + i.1 + 1 + 1 by wr_omega]; exact henV_eq
  subst henV'
  sep_step; have hlenC' : lenC = (idx.C i).verts.length := by rw [hlenC, hsuccV]; wr_omega
  subst hlenC'
  sep_step; have hstE' : stE = partStart ls (9 + idx.s + i.1) := by
    rw [hstE, ← List.getD_eq_getElem _ 0, show idx.s + i.1 + 10 = 9 + idx.s + i.1 + 1 by wr_omega]; exact hstE_eq
  subst hstE'
  -- Split `C_i.verts` and `C_i.edges` out of `encParts ls`, call `layerTraceCycle`
  have hsplit2 := lcRun_encParts_split2 pCyl ls (i := 9 + i.1) (j := 9 + idx.s + i.1) (by wr_omega) hiE
  rw [hringV, hringE] at hsplit2
  sep_apply hsplit2
  sep_step from ({
    D := idx.C i,
    isNodeTab := lcNodeMaskDet idx.T.map idx.S.graph.n,
    edgeCellTab := lcEdgeCellTabDet idx.R.cells idx.S.graph.m,
    chordTab := lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
  } : TraceCycleInput)
  sep_apply hsplit2.symm
  wr_set F_i := idx.T.fullTrace idx.hR (idx.hN.grounded i) (idx.hN.avoids_center i)
  have hgam_eq : traceCycleDet (idx.C i)
      (fun v => decide ((lcNodeMaskDet idx.T.map idx.S.graph.n).getD v 0 ≠ 0))
      (fun e => (lcEdgeCellTabDet idx.R.cells idx.S.graph.m).getD e 0)
      (chordLookup10 (lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) [])) =
      F_i.map Fin.val := htrace_eq
  have hF_len_eq : (traceCycleNodeIdxs (idx.C i)
      (fun v => decide ((lcNodeMaskDet idx.T.map idx.S.graph.n).getD v 0 ≠ 0))).length = F_i.length := by
    have h1 := congrArg List.length hgam_eq
    simpa [traceCycleDet] using h1
  have hlenF' : lenF = F_i.length := by wr_omega
  subst hlenF'
  have hFi_le : F_i.length ≤ (idx.C i).verts.length := by wr_omega
  rw [hgam_eq]
  sep_apply (lcRun_list_pad_split pGamRaw (F_i.map Fin.val) ((idx.C i).verts.length - (F_i.map Fin.val).length))
  sep_apply (lcRun_free_split pCycA F_i.length (idx.C i).verts.length hFi_le)
  sep_apply (show Assn.free pTank (idx.T.map.F + idx.T.map.F) =
      Assn.tank pTank (idx.T.map.F + idx.T.map.F + 0) *
      $ (-((idx.T.map.F + idx.T.map.F : ℕ) : ℤ)) by
    rw [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one])
  have hMval : idx.T.map.IsValid := hf.hM_val
  sep_step from ({ M := idx.T.map, C := F_i, f_side := idx.T.centerFlag, rTank := 0 } : PeelMapInput)
  -- Identify `side` with `lcSideMaskDet` and `alignCycleToSide` with `alignCycleBySideDet`
  have hside_eq : side = lcSideMaskDet idx.T.map.toMap F_i idx.T.centerFlag :=
    lcSideMaskDet_of_scan h_2 h_3 h_4
  have halign_eq : idx.T.map.toMap.alignCycleToSide F_i idx.T.centerFlag =
      alignCycleBySideDet idx.T.map.toMap F_i (lcSideMaskDet idx.T.map.toMap F_i idx.T.centerFlag) := by
    rw [← hside_eq, ← alignCycleBySide_eq_det]
    exact (alignCycleBySide_eq F_i idx.T.centerFlag side h_3).symm
  rw [hside_eq, halign_eq]
  sep_apply (congrArg (Assn.list pCyl) hLinks.2.symm)
  sep_apply (show Assn.tank (pTank + (idx.T.map.F + idx.T.map.F)) 0 = 1 by
    simp [Assn.tank, Assn.free])
  dsimp only [peelMapScanCost, markCycleFlagsCost, traceSideScanCost, alignCycleBySideCost,
    lcRunCropTraceOneCost]
  sep_step

/-! ## 4. `lcRunCropTraceR0`: Compute `cr.mCI0Old` from Cycle `c + 1` -/

@[expose] public section

/-- Scratch space (in words) needed by `lcRunCropTraceR0` for cycle `r0 = c + 1`. -/
def lcRunCropTraceR0Space (cylLen : ℕ) : ℕ := 8 * cylLen + 10

/-- Explicit linear cost of `lcRunCropTraceR0`. -/
def lcRunCropTraceR0Cost (cylLen : ℕ) : ℕ := 1800 * cylLen + 1200

/-- Compute `cr.mCI0Old` (closed inner vertex mask of cycle `r0 = c + 1`): reads pointers from
`pWork`, calls `lcRunCropTraceOne`, `lcFlagLabels`, and `lcInnerVertMask`. -/
wram_def lcRunCropTraceR0 (traceOne flagLabels innerVMask : ℕ)
    (pCyl, r0, pWork, pBuf, pMCI0Old) {
  pLb := mem[pWork + 3]
  pPT0 := mem[pWork + 4]
  pPT1 := mem[pWork + 5]
  pPT2 := mem[pWork + 6]
  pNode := mem[pWork + 8]
  pVF := mem[pWork + 13]
  pVO := mem[pWork + 14]
  pCh := mem[pWork + 17]
  pEC := mem[pWork + 18]
  pShr := mem[pWork + 19]
  s := mem[pWork + 20]
  nc := mem[pWork + 22]
  n := mem[pWork + 23]
  F := mem[pWork + 25]
  ctrF := mem[pWork + 27]
  stV := mem[pCyl + 1 + 9 + r0]
  enV := mem[pCyl + 1 + 9 + r0 + 1]
  lenC := enV - stV
  pGam := pBuf + lenC
  pOnC := pGam + lenC
  pTank := pOnC + F
  pCycA := pTank + 2 * F
  pOm := pCycA + lenC
  lenF := traceOne(pCyl, r0, s, F, ctrF, pPT0, pPT1, pPT2, pNode, pCh, pEC,
    pBuf, pGam, pOnC, pTank, pCycA)
  t := flagLabels(pLb, pCycA, lenF, pOm)
  t := innerVMask(pVF, pVO, nc, pShr, pLb, F, pTank, pOnC, pOm, lenF,
    pCyl + stV, lenC, pMCI0Old, n)
  return 0
}

/-- Specification of `lcRunCropTraceR0`. -/
noncomputable def lcRunCropTraceR0Spec (w : ℕ) : Spec (Lemma107Idx × LcRunCropWorkPtrs) where
  pre := fun (idx, wp) args =>
    let G := idx.S.graph
    ⨆ (pCyl : ℕ) (pBuf : ℕ) (pMCI0Old : ℕ),
      ⌜args = [pCyl, idx.c + 1, wp.pWork, pBuf, pMCI0Old] ∧
        LcRunCropFacts idx ∧ wp.Fits idx w ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧
        pBuf + lcRunCropTraceR0Space idx.cylEnc.length < 2 ^ w ∧
        pMCI0Old + G.n < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      lcRunCropWorkAssn idx wp *
      Assn.free pBuf (lcRunCropTraceR0Space idx.cylEnc.length) *
      Assn.free pMCI0Old G.n
  post := fun (idx, wp) args ret =>
    let cr := letterCrossCropDet idx
    ⨆ (pCyl : ℕ) (pBuf : ℕ) (pMCI0Old : ℕ),
      ⌜args = [pCyl, idx.c + 1, wp.pWork, pBuf, pMCI0Old] ∧ ret = 0⌝ *
      Assn.list pCyl idx.cylEnc *
      lcRunCropWorkAssn idx wp *
      Assn.list pMCI0Old cr.mCI0Old * Assn.gc

end

private lemma lcRunCropTraceR0_work_getElems (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs)
    {D : List ℕ} (hD : lcRunCropWorkDesc idx wp = D) :
    ∃ hL : D.length = 30,
    D[3]'(by wr_omega) = wp.pLb ∧ D[4]'(by wr_omega) = wp.pPT0 ∧ D[5]'(by wr_omega) = wp.pPT1 ∧
    D[6]'(by wr_omega) = wp.pPT2 ∧ D[8]'(by wr_omega) = wp.pNodeMask ∧ D[13]'(by wr_omega) = wp.pVF ∧
    D[14]'(by wr_omega) = wp.pVO ∧ D[17]'(by wr_omega) = wp.pChTab ∧ D[18]'(by wr_omega) = wp.pEdgeCell ∧
    D[19]'(by wr_omega) = wp.pShr ∧ D[20]'(by wr_omega) = idx.s ∧ D[22]'(by wr_omega) = idx.R.cells.length ∧
    D[23]'(by wr_omega) = idx.S.graph.n ∧ D[25]'(by wr_omega) = idx.T.map.F ∧
    D[27]'(by wr_omega) = idx.T.centerFlag.1 := by
  subst hD
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
/-- Verification of `lcRunCropTraceR0` with explicit linear space and cost. -/
public theorem lcRunCropTraceR0_meets {w : ℕ} {p : Program}
    {fn traceOne flagLabels innerVMask : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropTraceR0 traceOne flagLabels innerVMask))
    (hTO : Meets w p traceOne ((lcRunCropTraceOneSpec w).withCost fun x _ => lcRunCropTraceOneCost x.1.cylEnc.length))
    (hFL : Meets w p flagLabels ((lcFlagLabelsSpec w).withCost fun x _ => lcFlagLabelsCost x.2.2.length))
    (hIV : Meets w p innerVMask ((lcInnerVertMaskSpec w).withCost fun x _ => lcInnerVertMaskCost x)) :
    Meets w p fn ((lcRunCropTraceR0Spec w).withCost fun x _ => lcRunCropTraceR0Cost x.1.cylEnc.length) := by
  sep_enter ⟨idx, wp⟩ with hf hwpFits hpCyl hpBuf hpMCI hw10
  have hr0_lt : idx.c + 1 < idx.s := hf.hr0_lt
  let r0f : Fin idx.s := ⟨idx.c + 1, hr0_lt⟩
  obtain ⟨hF_le, hR_le, hn_le, hm_le, hnc_le, hs_le, hK_le, hr_le, hfm_le, hpF_le, hvF_le, heF_le⟩ :=
    lcRun_cylParts_size_bounds idx hf
  have hlenC_le : (idx.C r0f).verts.length ≤ idx.cylEnc.length := lcRun_ring_len_le_enc idx hr0_lt
  generalize hls_eq : cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P = ls
  have henc_ls : idx.cylEnc = encParts ls := by rw [← hls_eq]; rfl
  have hlen_ls : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := by
    rw [← hls_eq]; exact lcRun_cylParts_len idx
  have hringV : ls.getD (9 + (idx.c + 1)) [] = (idx.C r0f).verts := by
    rw [← hls_eq]; exact lcRun_cylParts_getD_ringV idx hr0_lt
  have hF_le' : idx.T.map.F ≤ (encParts ls).length := henc_ls ▸ hF_le
  have hR_le' : idx.R.encode.length ≤ (encParts ls).length := henc_ls ▸ hR_le
  have hn_le' : idx.S.graph.n ≤ (encParts ls).length := henc_ls ▸ hn_le
  have hnc_le' : idx.R.cells.length ≤ (encParts ls).length := henc_ls ▸ hnc_le
  have hlenC_le' : (idx.C r0f).verts.length ≤ (encParts ls).length := henc_ls ▸ hlenC_le
  have hpCyl' : pCyl + (encParts ls).length < 2 ^ w := henc_ls ▸ hpCyl
  have hpBuf' : pBuf + (8 * (encParts ls).length + 10) < 2 ^ w := by
    dsimp only [lcRunCropTraceR0Space] at hpBuf; exact henc_ls ▸ hpBuf
  have hcost_eq : lcRunCropTraceR0Cost idx.cylEnc.length = lcRunCropTraceR0Cost (encParts ls).length := by
    rw [henc_ls]
  have hsp_eq : lcRunCropTraceR0Space idx.cylEnc.length = lcRunCropTraceR0Space (encParts ls).length := by
    rw [henc_ls]
  generalize hD_eq : lcRunCropWorkDesc idx wp = D
  obtain ⟨hDL, hD3, hD4, hD5, hD6, hD8, hD13, hD14, hD17, hD18, hD19, hD20, hD22, hD23, hD25, hD27⟩ :=
    lcRunCropTraceR0_work_getElems idx wp hD_eq
  have hLinks : cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P = ls ∧ idx.cylEnc = encParts ls ∧
      lcRunCropWorkDesc idx wp = D := ⟨hls_eq, henc_ls, hD_eq⟩
  clear hls_eq henc_ls hD_eq hF_le hR_le hn_le hm_le hnc_le hs_le hK_le hr_le hfm_le hpF_le heF_le hlenC_le hpCyl hpBuf
  have hlen_enc : ls.length < (encParts ls).length := by rw [encParts_length]; wr_omega
  have hiV : 9 + (idx.c + 1) < ls.length := by wr_omega
  have hstV_eq := encParts_getD_start ls (i := 9 + (idx.c + 1)) (by wr_omega)
  have henV_eq := encParts_getD_start ls (i := 9 + (idx.c + 1) + 1) (by wr_omega)
  have hsuccV := partStart_succ ls hiV
  have hleV := partStart_add_le ls hiV
  rw [hringV] at hsuccV hleV
  have hwpW : wp.pWork + 30 < 2 ^ w := hwpFits.1
  -- Unfold `lcRunCropWorkAssn` only to access `D` and the needed work tables
  sep_apply (show lcRunCropWorkAssn idx wp = Assn.list wp.pWork D *
      lcRunCropMapAssn idx wp * lcRunCropCellsAssn idx wp by rw [← hLinks.2.2]; rfl)
  sep_apply (congrArg (Assn.list pCyl) hLinks.2.1)
  rw [hcost_eq, hsp_eq]
  -- Read 15 work-descriptor slots from opaque `D`
  sep_step; rw [hD3]; sep_step; rw [hD4]; sep_step; rw [hD5]; sep_step; rw [hD6]
  sep_step; rw [hD8]; sep_step; rw [hD13]; sep_step; rw [hD14]; sep_step; rw [hD17]
  sep_step; rw [hD18]; sep_step; rw [hD19]; sep_step; rw [hD20]; sep_step; rw [hD22]
  sep_step; rw [hD23]; sep_step; rw [hD25]; sep_step; rw [hD27]
  -- Read `stV, enV, lenC` from `encParts ls`
  sep_step; have hstV' : stV = partStart ls (9 + (idx.c + 1)) := by
    rw [hstV, ← List.getD_eq_getElem _ 0, show idx.c + 11 = 9 + (idx.c + 1) + 1 by wr_omega]
    exact hstV_eq
  subst hstV'
  sep_step; have henV' : enV = partStart ls (9 + (idx.c + 1) + 1) := by
    rw [henV, ← List.getD_eq_getElem _ 0, show idx.c + 12 = 9 + (idx.c + 1) + 1 + 1 by wr_omega]
    exact henV_eq
  subst henV'
  sep_step; have hlenC' : lenC = (idx.C r0f).verts.length := by rw [hlenC, hsuccV]; wr_omega
  subst hlenC'
  clear hstV henV hlenC hD3 hD4 hD5 hD6 hD8 hD13 hD14 hD17 hD18 hD19 hD20 hD22 hD23 hD25 hD27
    hstV_eq henV_eq hsuccV
  -- Compute 5 scratch pointers `pGam, pOnC, pTank, pCycA, pOm`
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- Split `pBuf` into 6 buffers + tail
  let lenCv := (idx.C r0f).verts.length
  let Fv := idx.T.map.F
  have hbuf_sz : lenCv + lenCv + Fv + (Fv + Fv) + lenCv + lenCv ≤ lcRunCropTraceR0Space (encParts ls).length := by
    dsimp only [lenCv, Fv, lcRunCropTraceR0Space]; wr_omega
  sep_apply (lcRun_free_split pBuf (lenCv + lenCv + Fv + (Fv + Fv) + lenCv + lenCv)
    (lcRunCropTraceR0Space (encParts ls).length) hbuf_sz)
  have hsplitBuf : Assn.free pBuf (lenCv + lenCv + Fv + (Fv + Fv) + lenCv + lenCv) =
      Assn.free pBuf lenCv * Assn.free pGam lenCv * Assn.free pOnC Fv *
      Assn.free pTank (Fv + Fv) * Assn.free pCycA lenCv * Assn.free pOm lenCv := by
    have hff : Fv + Fv = 2 * Fv := by wr_omega
    rw [hff]; simp only [Assn.free_add']
    repeat apply congrArg₂ (· * ·)
    all_goals first | rfl | (congr 1; dsimp only [lenCv, Fv]; wr_omega)
  sep_apply hsplitBuf
  -- Unpack `lcRunCropMapAssn` and `lcRunCropCellsAssn` to pass tables into `traceOne`
  sep_apply (show lcRunCropMapAssn idx wp =
      Assn.list wp.pT0 (tab Fv idx.T.map.t0N) * Assn.list wp.pT1 (tab Fv idx.T.map.t1N) *
      Assn.list wp.pT2 (tab Fv idx.T.map.t2N) * Assn.list wp.pLb (tab Fv idx.T.map.labN) *
      Assn.list wp.pPT0 (mapT0Table idx.T.map.toMap) * Assn.list wp.pPT1 (mapT1Table idx.T.map.toMap) *
      Assn.list wp.pPT2 (mapT2Table idx.T.map.toMap) * Assn.list wp.pPLab (nodeMapLabTable idx.T.map) *
      Assn.list wp.pNodeMask (lcNodeMaskDet idx.T.map idx.S.graph.n) from rfl)
  sep_apply (show lcRunCropCellsAssn idx wp =
      Assn.list wp.pFace (idx.R.cells.map Cell.face) *
      Assn.list wp.pNp (idx.R.cells.map fun c => c.ports.length) *
      Assn.list wp.pPF ((idx.R.cells.map Cell.ports).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.ports).flatten.length) 0) *
      Assn.list wp.pPO (csrListOffs (idx.R.cells.map Cell.ports)) *
      Assn.list wp.pVF ((idx.R.cells.map Cell.verts).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.verts).flatten.length) 0) *
      Assn.list wp.pVO (csrListOffs (idx.R.cells.map Cell.verts)) *
      Assn.list wp.pEF ((idx.R.cells.map Cell.edges).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.edges).flatten.length) 0) *
      Assn.list wp.pEO (csrListOffs (idx.R.cells.map Cell.edges)) *
      Assn.list wp.pChTab (lcChordTabDet idx.R.cells fun k =>
        (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + 3 * idx.s + 2 * idx.K + k) []) *
      Assn.list wp.pEdgeCell (lcEdgeCellTabDet idx.R.cells idx.S.graph.m) *
      Assn.list wp.pShr (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1) from rfl)
  obtain ⟨_, _, _, _, hwpLb, hwpPT0, hwpPT1, hwpPT2, _, hwpNode, _, _, _, _, hwpVF, hwpVO, _, _,
    hwpCh, hwpEC, hwpShr⟩ := hwpFits
  sep_apply (congrArg (Assn.list pCyl) hLinks.2.1.symm)
  have hpCyl0 : pCyl + idx.cylEnc.length < 2 ^ w := hLinks.2.1.symm ▸ hpCyl'
  sep_step from (⟨idx, r0f⟩ : Σ idx : Lemma107Idx, Fin idx.s)
  clear hpCyl0
  -- Now `lenF = F_r0.length ≤ lenCv`. Split `pOm` and call `lcFlagLabels`.
  wr_set F_r0 := idx.T.fullTrace idx.hR (idx.hN.grounded r0f) (idx.hN.avoids_center r0f)
  wr_set sideInR0 := lcSideMaskDet idx.T.map.toMap F_r0 idx.T.centerFlag
  wr_set cycA := alignCycleBySideDet idx.T.map.toMap F_r0 sideInR0
  have hcycA_len : cycA.length = F_r0.length := by simp [cycA, alignCycleBySideDet]
  have hlenF_eq : lenF = F_r0.length := by assumption
  have hFi_le : F_r0.length ≤ lenCv := by assumption
  subst hlenF_eq
  sep_apply (lcRun_free_split pOm F_r0.length lenCv hFi_le)
  sep_step from (⟨idx.T.map, Fv, cycA⟩ : Σ M : NodeMap, ℕ × List (Fin M.F))
  -- Split `C_{r0}.verts` from `encParts ls`, unpad `wp.pVF`, call `lcInnerVertMask`
  sep_apply (congrArg (Assn.list pCyl) hLinks.2.1)
  have hsplitV := lcRun_encParts_split1 pCyl ls hiV
  rw [hringV] at hsplitV
  sep_apply hsplitV
  sep_apply (lcRun_list_pad_split wp.pVF (idx.R.cells.map Cell.verts).flatten
    (idx.R.encode.length - (idx.R.cells.map Cell.verts).flatten.length))
  have hwpVF_flat : wp.pVF + (idx.R.cells.map Cell.verts).flatten.length < 2 ^ w := by wr_omega
  have hsh_len : (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1).length =
      idx.R.cells.length := List.length_ofFn
  have hsh_lt : ∀ u ∈ List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1,
      u < idx.T.map.F := hf.hShrunk_lt
  have hsd_len : sideInR0.length = idx.T.map.F := by simp [sideInR0, lcSideMaskDet]
  have honC_len : (cycleMarkArray idx.T.map.toMap F_r0).length = idx.T.map.F :=
    (cycleMarkArray_spec hf.hM_val.1 F_r0).1
  sep_step from ({
    M := idx.T.map, cells := idx.R.cells,
    shrunk := List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1,
    side := sideInR0, onC := cycleMarkArray idx.T.map.toMap F_r0,
    Ω := cycA.map fun z => idx.T.map.labN z.1 - 1,
    Cv := (idx.C r0f).verts, n := idx.S.graph.n
  } : InnerVertMaskInput)
  -- Reassemble `wp.pVF`, `pCyl`, `lcRunCropWorkAssn`, and identify `cr.mCI0Old`
  sep_apply (lcRun_list_pad_split wp.pVF (idx.R.cells.map Cell.verts).flatten
    (idx.R.encode.length - (idx.R.cells.map Cell.verts).flatten.length)).symm
  sep_apply hsplitV.symm
  sep_apply (congrArg (Assn.list pCyl) hLinks.2.1.symm)
  sep_apply (show Assn.list wp.pT0 (tab Fv idx.T.map.t0N) * Assn.list wp.pT1 (tab Fv idx.T.map.t1N) *
      Assn.list wp.pT2 (tab Fv idx.T.map.t2N) * Assn.list wp.pLb (tab Fv idx.T.map.labN) *
      Assn.list wp.pPT0 (mapT0Table idx.T.map.toMap) * Assn.list wp.pPT1 (mapT1Table idx.T.map.toMap) *
      Assn.list wp.pPT2 (mapT2Table idx.T.map.toMap) * Assn.list wp.pPLab (nodeMapLabTable idx.T.map) *
      Assn.list wp.pNodeMask (lcNodeMaskDet idx.T.map idx.S.graph.n) = lcRunCropMapAssn idx wp from rfl)
  sep_apply (show Assn.list wp.pFace (idx.R.cells.map Cell.face) *
      Assn.list wp.pNp (idx.R.cells.map fun c => c.ports.length) *
      Assn.list wp.pPF ((idx.R.cells.map Cell.ports).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.ports).flatten.length) 0) *
      Assn.list wp.pPO (csrListOffs (idx.R.cells.map Cell.ports)) *
      Assn.list wp.pVF ((idx.R.cells.map Cell.verts).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.verts).flatten.length) 0) *
      Assn.list wp.pVO (csrListOffs (idx.R.cells.map Cell.verts)) *
      Assn.list wp.pEF ((idx.R.cells.map Cell.edges).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.edges).flatten.length) 0) *
      Assn.list wp.pEO (csrListOffs (idx.R.cells.map Cell.edges)) *
      Assn.list wp.pChTab (lcChordTabDet idx.R.cells fun k =>
        (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + 3 * idx.s + 2 * idx.K + k) []) *
      Assn.list wp.pEdgeCell (lcEdgeCellTabDet idx.R.cells idx.S.graph.m) *
      Assn.list wp.pShr (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1) =
      lcRunCropCellsAssn idx wp from rfl)
  sep_apply (show Assn.list wp.pWork D * lcRunCropMapAssn idx wp * lcRunCropCellsAssn idx wp =
      lcRunCropWorkAssn idx wp by rw [← hLinks.2.2]; rfl)
  have hmci_eq : closedInnerVertMask idx.S.graph.n
      (innerSideVertMask idx.S.graph.n idx.R.cells
        (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1)
        (lcLabCodes idx.T.map) (cycA.map fun z => idx.T.map.labN z.1 - 1) sideInR0)
      (idx.C r0f).verts = (letterCrossCropDet idx).mCI0Old :=
    hf.hRawG_eq.2.2.2.2.2.2.2.2.2.1.symm
  sep_apply (congrArg (Assn.list pMCI0Old) hmci_eq)
  have hEL : idx.cylEnc.length = (encParts ls).length := congrArg List.length hLinks.2.1
  dsimp only [lcRunCropTraceOneCost, lcFlagLabelsCost, lcInnerVertMaskCost, lcRunCropTraceR0Cost,
    lenCv, Fv] at *
  sep_step

end MinorDecomp
