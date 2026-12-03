/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropRing2
public import MinorDecomp.Nest.BandAlgoCropMain
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Stage (a) Peel & Compact Sub-Procedures (`BandAlgoLetterHandleRunCropPeel`)

Implements and verifies two sub-procedures for call 8 of Stage (a):

1. `lhRunCropPeelBand`: reads the family-A boundary endpoints from `pts` and calls `"bandCrop"` to
   peel `M_out`, compact `S_g`, compute `keptV`/`vInv`/`keptE`/`eInv`, extract family-A boundaries
   `X_sub 0`, `Y_sub 0`, and pull `mCI0`.
2. `lhRunCropPeelFinish`: pulls `pKeptF` through `pLbt` via `"bc.mapIdxSlice"` to write the exact
   lossless `nodeMapLabEnc M_out`, and reads `outer_out` and `hole_out` from `pOTN` into a 2-word
   header.

Also provides congruence lemmas showing `keptFlagsBySide`, `oldToNewTable`, `alignCycleBySide`,
and `cropOuterCellsDet` depend on `side` only through `fun z => side.getD z.1 0 = 1`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Side-Mask Congruence Helpers -/

public section

theorem lhRun_keptFlagsBySide_congr (M : Map) {s1 s2 : List ℕ}
    (h : ∀ z : Fin M.F, s1.getD z.1 0 = 1 ↔ s2.getD z.1 0 = 1) :
    keptFlagsBySide M s1 = keptFlagsBySide M s2 := by
  unfold keptFlagsBySide
  apply List.filter_congr
  intro z _
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, h z, h (M.t2 z)]

private theorem lhRun_keptFlagsPrefix_congr (M : Map) {s1 s2 : List ℕ}
    (h : ∀ z : Fin M.F, s1.getD z.1 0 = 1 ↔ s2.getD z.1 0 = 1) (k : ℕ) :
    keptFlagsPrefix M s1 k = keptFlagsPrefix M s2 k := by
  unfold keptFlagsPrefix
  apply List.filter_congr
  intro z _
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, h z, h (M.t2 z)]

private theorem lhRun_oldToNewPrefix_congr (M : Map) {s1 s2 : List ℕ}
    (h : ∀ z : Fin M.F, s1.getD z.1 0 = 1 ↔ s2.getD z.1 0 = 1) :
    ∀ k, oldToNewPrefix M s1 k = oldToNewPrefix M s2 k
  | 0 => rfl
  | k + 1 => by
    simp only [oldToNewPrefix, lhRun_oldToNewPrefix_congr M h k]
    split_ifs with hk h1 h2 h2
    · rw [lhRun_keptFlagsPrefix_congr M h k]
    · exfalso; apply h2
      simp only [Bool.or_eq_true, beq_iff_eq] at h1 ⊢
      rwa [← h ⟨k, hk⟩, ← h (M.t2 ⟨k, hk⟩)]
    · exfalso; apply h1
      simp only [Bool.or_eq_true, beq_iff_eq] at h2 ⊢
      rwa [h ⟨k, hk⟩, h (M.t2 ⟨k, hk⟩)]
    · rfl
    · rfl

theorem lhRun_oldToNewTable_congr (M : Map) {s1 s2 : List ℕ}
    (h : ∀ z : Fin M.F, s1.getD z.1 0 = 1 ↔ s2.getD z.1 0 = 1) :
    oldToNewTable M s1 = oldToNewTable M s2 :=
  lhRun_oldToNewPrefix_congr M h M.F

theorem lhRun_alignCycleBySide_congr (M : Map) (C : List (Fin M.F)) {s1 s2 : List ℕ}
    (h : ∀ z : Fin M.F, s1.getD z.1 0 = 1 ↔ s2.getD z.1 0 = 1) :
    alignCycleBySide M C s1 = alignCycleBySide M C s2 := by
  unfold alignCycleBySide
  apply List.map_congr_left
  intro z _
  have heq : (s1.getD z.1 0 == 1) = (s2.getD z.1 0 == 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact h z
  simp only [heq]

theorem lhRun_cropOuterCellsDet_congr (cells : List Cell) (shrunk : List ℕ) (M : Map)
    {s1 s2 : List ℕ} (hsh : ∀ u ∈ shrunk, u < M.F) (hL : shrunk.length = cells.length)
    (h : ∀ z : Fin M.F, s1.getD z.1 0 = 1 ↔ s2.getD z.1 0 = 1) :
    cropOuterCellsDet cells shrunk M s1 = cropOuterCellsDet cells shrunk M s2 := by
  unfold cropOuterCellsDet
  rw [lhRun_keptFlagsBySide_congr M h]
  apply List.filterMap_congr
  intro i hi
  rw [List.mem_range] at hi
  have hsf : shrunk.getD i 0 < M.F := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact hsh _ (List.getElem_mem _)
  have heq : (s1.getD (shrunk.getD i 0) 0 == 1) = (s2.getD (shrunk.getD i 0) 0 == 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact h ⟨shrunk.getD i 0, hsf⟩
  dsimp only
  rw [heq]

private theorem lcSideMaskDet_getD_eq_one_iff (M : Map) (C : List (Fin M.F)) (f_side z : Fin M.F) :
    (lcSideMaskDet M C f_side).getD z.1 0 = 1 ↔ M.SameFaceSide C f_side z := by
  unfold lcSideMaskDet
  rw [List.getD_eq_getElem _ _ (by simp [z.2]), List.getElem_ofFn]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => (by cases h0), fun h' => absurd h' h⟩

end

/-! ## 2. `lhRunCropPeelBand`: Family-A Boundary Endpoints and `"bandCrop"` -/

@[expose] public section

/-- Read family-A boundary endpoints from `pPts` and run `"bandCrop"`. Returns `M_out.F`. -/
wram_def lhRunCropPeelBand (bandCrop : ℕ)
    (r, n, m, FT, outerFlag, gLen, pPts,
     pT0, pT1, pT2, pLabT, pGamG,
     pOnC3, pTank3, pCycA3, pKeptF, pOTN, pOutT0, pOutT1, pOutT2, pOutLbTmp,
     pG, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pSgG,
     pOmG, pSgSites, pRot2, pXSubA, pYSubA, pLensA, pMCI0Old, pMCI0, pMeta) {
  xFA := mem[pPts + 0]
  xLA := mem[pPts + (r - 1)]
  yFA := mem[pPts + 2 * r]
  yLA := mem[pPts + (3 * r - 1)]
  fOut := bandCrop(pT0, pT1, pT2, pLabT, FT, pGamG, gLen, outerFlag,
    pOnC3, pTank3, pCycA3, pKeptF, pOTN, pOutT0, pOutT1, pOutT2, pOutLbTmp,
    pG, n, m, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pSgG,
    pOmG, gLen, pSgSites, xFA, xLA, yFA, yLA, pRot2, pXSubA, pYSubA, pLensA,
    pMCI0Old, pMCI0, pMeta)
  return fOut
}

/-- Cost of `lhRunCropPeelBand`: linear in `T.map.F`, `G.n`, `G.m`, and `Ω_g.length`. -/
def lhRunCropPeelBandCost (FT n m gLen : ℕ) : ℕ :=
  peelMapSideCost FT gLen + 2 * FT +
  cropAscCompactCost n + cropAscCompactCost m +
  cropCompactGraphCost m + cropMapIdxSliceCost gLen +
  cropExtractBanksCost gLen + cropPullVertMaskCost n + 500

/-- Specification of `lhRunCropPeelBand`. -/
noncomputable def lhRunCropPeelBandSpec (w : ℕ) : Spec LhRunCropTraceGIn where
  pre := fun x args =>
    let idx := x.idx
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    let FT := idx.T.map.F
    let n := idx.S.graph.n
    let m := idx.S.graph.m
    let gLen := rc.Ω_g.length
    let pts := (List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0
    ⨆ (pPts : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLabT : ℕ) (pGamG : ℕ)
      (pOnC3 : ℕ) (pTank3 : ℕ) (pCycA3 : ℕ) (pKeptF : ℕ) (pOTN : ℕ)
      (pOutT0 : ℕ) (pOutT1 : ℕ) (pOutT2 : ℕ) (pOutLbTmp : ℕ)
      (pG : ℕ) (pVMask : ℕ) (pEMask : ℕ) (pKeptV : ℕ) (pVInv : ℕ)
      (pKeptE : ℕ) (pEInv : ℕ) (pSgG : ℕ)
      (pOmG : ℕ) (pSgSites : ℕ) (pRot2 : ℕ) (pXSubA : ℕ) (pYSubA : ℕ) (pLensA : ℕ)
      (pMCI0Old : ℕ) (pMCI0 : ℕ) (pMeta : ℕ),
      ⌜args = [idx.r, n, m, FT, idx.T.outerFlag.1, gLen, pPts,
               pT0, pT1, pT2, pLabT, pGamG,
               pOnC3, pTank3, pCycA3, pKeptF, pOTN, pOutT0, pOutT1, pOutT2, pOutLbTmp,
               pG, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pSgG,
               pOmG, pSgSites, pRot2, pXSubA, pYSubA, pLensA, pMCI0Old, pMCI0, pMeta] ∧
        pPts + 4 * idx.r < 2 ^ w ∧
        pT0 + FT < 2 ^ w ∧ pT1 + FT < 2 ^ w ∧ pT2 + FT < 2 ^ w ∧
        pLabT + FT < 2 ^ w ∧ pGamG + gLen < 2 ^ w ∧
        pOnC3 + FT < 2 ^ w ∧ pTank3 + FT + FT < 2 ^ w ∧ pCycA3 + gLen < 2 ^ w ∧
        pKeptF + FT < 2 ^ w ∧ pOTN + FT < 2 ^ w ∧
        pOutT0 + FT < 2 ^ w ∧ pOutT1 + FT < 2 ^ w ∧ pOutT2 + FT < 2 ^ w ∧
        pOutLbTmp + FT < 2 ^ w ∧
        pG + idx.S.graph.encode.length < 2 ^ w ∧
        pVMask + n < 2 ^ w ∧ pEMask + m < 2 ^ w ∧
        pKeptV + n < 2 ^ w ∧ pVInv + n < 2 ^ w ∧
        pKeptE + m < 2 ^ w ∧ pEInv + m < 2 ^ w ∧
        pSgG + (2 + 2 * m) < 2 ^ w ∧
        pOmG + gLen < 2 ^ w ∧ pSgSites + gLen < 2 ^ w ∧
        pRot2 + gLen < 2 ^ w ∧ 2 * gLen < 2 ^ w ∧
        pXSubA + gLen < 2 ^ w ∧ pYSubA + gLen < 2 ^ w ∧ pLensA + 2 < 2 ^ w ∧
        pMCI0Old + n < 2 ^ w ∧ pMCI0 + n < 2 ^ w ∧ pMeta + 4 < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pPts pts *
      Assn.list pT0 (mapT0Table idx.T.map.toMap) * Assn.list pT1 (mapT1Table idx.T.map.toMap) *
      Assn.list pT2 (mapT2Table idx.T.map.toMap) * Assn.list pLabT (nodeMapLabTable idx.T.map) *
      Assn.list pGamG rc.Γ_gFlags *
      Assn.free pOnC3 FT * Assn.free pTank3 (FT + FT) * Assn.free pCycA3 gLen *
      Assn.free pKeptF FT * Assn.free pOTN FT *
      Assn.free pOutT0 FT * Assn.free pOutT1 FT * Assn.free pOutT2 FT * Assn.free pOutLbTmp FT *
      Assn.list pG idx.S.graph.encode * Assn.list pVMask rc.vMask_g * Assn.list pEMask rc.eMask_g *
      Assn.free pKeptV n * Assn.free pVInv n * Assn.free pKeptE m * Assn.free pEInv m *
      Assn.free pSgG (2 + 2 * m) *
      Assn.list pOmG rc.Ω_g * Assn.free pSgSites gLen *
      Assn.free pRot2 gLen * Assn.free pXSubA gLen * Assn.free pYSubA gLen * Assn.free pLensA 2 *
      Assn.list pMCI0Old rc.mCI0Old * Assn.free pMCI0 n * Assn.free pMeta 4
  post := fun x args ret =>
    let idx := x.idx
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    let FT := idx.T.map.F
    let n := idx.S.graph.n
    let m := idx.S.graph.m
    let gLen := rc.Ω_g.length
    let pts := (List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0
    let keptF := keptFlagsBySide idx.T.map.toMap rc.sideOut_g
    ⨆ (pPts : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLabT : ℕ) (pGamG : ℕ)
      (pOnC3 : ℕ) (pTank3 : ℕ) (pCycA3 : ℕ) (pKeptF : ℕ) (pOTN : ℕ)
      (pOutT0 : ℕ) (pOutT1 : ℕ) (pOutT2 : ℕ) (pOutLbTmp : ℕ)
      (pG : ℕ) (pVMask : ℕ) (pEMask : ℕ) (pKeptV : ℕ) (pVInv : ℕ)
      (pKeptE : ℕ) (pEInv : ℕ) (pSgG : ℕ)
      (pOmG : ℕ) (pSgSites : ℕ) (pRot2 : ℕ) (pXSubA : ℕ) (pYSubA : ℕ) (pLensA : ℕ)
      (pMCI0Old : ℕ) (pMCI0 : ℕ) (pMeta : ℕ)
      (side : List ℕ) (cycA : List ℕ) (vInv : List ℕ) (eInv : List ℕ),
      ⌜args = [idx.r, n, m, FT, idx.T.outerFlag.1, gLen, pPts,
               pT0, pT1, pT2, pLabT, pGamG,
               pOnC3, pTank3, pCycA3, pKeptF, pOTN, pOutT0, pOutT1, pOutT2, pOutLbTmp,
               pG, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pSgG,
               pOmG, pSgSites, pRot2, pXSubA, pYSubA, pLensA, pMCI0Old, pMCI0, pMeta] ∧
        ret = rc.M_out.F ∧ rc.M_out.F ≤ FT ∧
        rc.keptV.length ≤ n ∧ rc.keptE.length ≤ m ∧
        (cr.X_sub 0).length ≤ gLen ∧ (cr.Y_sub 0).length ≤ gLen ∧
        side.length = FT ∧
        (∀ z : Fin FT, side.getD z.1 0 = 1 ↔ rc.sideOut_g.getD z.1 0 = 1) ∧
        cycA.length = gLen ∧ 0 < cycA.length ∧ cycA.getD 0 0 < FT ∧
        (oldToNewTable idx.T.map.toMap rc.sideOut_g).getD idx.T.outerFlag.1 0 = rc.outer_out ∧
        (oldToNewTable idx.T.map.toMap rc.sideOut_g).getD
          ((mapT2Table idx.T.map.toMap).getD (cycA.getD 0 0) 0) 0 = rc.hole_out ∧
        keptF.length = rc.M_out.F ∧
        nodeMapLabEnc rc.M_out = (keptF.map Fin.val).map (fun z => (tab FT idx.T.map.labN).getD z 0) ∧
        vInv.length = n ∧ eInv.length = m ∧
        (∀ v < n, rc.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = rc.keptV.idxOf v) ∧
        (∀ e < m, rc.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = rc.keptE.idxOf e)⌝ *
      Assn.list pPts pts *
      Assn.list pT0 (mapT0Table idx.T.map.toMap) * Assn.list pT1 (mapT1Table idx.T.map.toMap) *
      Assn.list pT2 (mapT2Table idx.T.map.toMap) * Assn.list pLabT (nodeMapLabTable idx.T.map) *
      Assn.list pGamG rc.Γ_gFlags *
      Assn.block pOnC3 FT * Assn.list pTank3 side * Assn.block (pTank3 + FT) FT *
      Assn.list pCycA3 cycA *
      Assn.list pKeptF (keptF.map Fin.val) * Assn.free (pKeptF + rc.M_out.F) (FT - rc.M_out.F) *
      Assn.list pOTN (oldToNewTable idx.T.map.toMap side) *
      Assn.list pOutT0 (mapT0Table rc.M_out.toMap) * Assn.free (pOutT0 + rc.M_out.F) (FT - rc.M_out.F) *
      Assn.list pOutT1 (mapT1Table rc.M_out.toMap) * Assn.free (pOutT1 + rc.M_out.F) (FT - rc.M_out.F) *
      Assn.list pOutT2 (mapT2Table rc.M_out.toMap) * Assn.free (pOutT2 + rc.M_out.F) (FT - rc.M_out.F) *
      Assn.block pOutLbTmp FT *
      Assn.list pG idx.S.graph.encode * Assn.list pVMask rc.vMask_g * Assn.list pEMask rc.eMask_g *
      Assn.list pKeptV rc.keptV * Assn.free (pKeptV + rc.keptV.length) (n - rc.keptV.length) *
      Assn.list pVInv vInv *
      Assn.list pKeptE rc.keptE * Assn.free (pKeptE + rc.keptE.length) (m - rc.keptE.length) *
      Assn.list pEInv eInv *
      Assn.list pSgG rc.S_g.graph.encode *
      Assn.free (pSgG + (2 + 2 * rc.keptE.length)) (2 + 2 * m - (2 + 2 * rc.keptE.length)) *
      Assn.list pOmG rc.Ω_g * Assn.list pSgSites rc.S_g.sites *
      Assn.block pRot2 gLen *
      Assn.list pXSubA (cr.X_sub 0) * Assn.free (pXSubA + (cr.X_sub 0).length) (gLen - (cr.X_sub 0).length) *
      Assn.list pYSubA (cr.Y_sub 0) * Assn.free (pYSubA + (cr.Y_sub 0).length) (gLen - (cr.Y_sub 0).length) *
      Assn.list pLensA [(cr.X_sub 0).length, (cr.Y_sub 0).length] *
      Assn.list pMCI0Old rc.mCI0Old *
      Assn.list pMCI0 rc.mCI0 * Assn.free (pMCI0 + rc.keptV.length) (n - rc.keptV.length) *
      Assn.list pMeta [rc.M_out.F, rc.keptV.length, rc.keptE.length, 2 + 2 * rc.keptE.length]

end

private lemma list_pad_le_block_peel (p len k : ℕ) (xs : List ℕ) (hl : xs.length = k) (hk : k ≤ len) :
    Assn.list p xs * Assn.free (p + k) (len - k) ≤ Assn.block p len := by
  subst hl
  calc Assn.list p xs * Assn.free (p + xs.length) (len - xs.length)
      ≤ Assn.block p xs.length * Assn.block (p + xs.length) (len - xs.length) :=
        mul_le_mul' (Assn.list_le_block rfl) (Assn.free_le_block _ _)
    _ = Assn.block p len := by
        rw [← Assn.block_add, Nat.add_sub_cancel' hk]

set_option maxHeartbeats 2400000 in
public theorem lhRunCropPeelBand_meets {w : ℕ} {p : Program}
    {fn bandCrop : ℕ}
    (hp : p.procs[fn]? = some (lhRunCropPeelBand bandCrop))
    (hBC : Meets w p bandCrop ((bandCropSpec w).withCost fun x _ => bandCropCost x)) :
    Meets w p fn ((lhRunCropPeelBandSpec w).withCost fun x _ =>
      lhRunCropPeelBandCost x.idx.T.map.F x.idx.S.graph.n x.idx.S.graph.m
        (letterHandleCropDet x.idx).ring.Ω_g.length) := by
  sep_enter x with hpPts hp0 hp1 hp2 hpLabT hpGamG hpOnC3 hpTank3 hpCycA3 hpKeptF hpOTN
    hpOutT0 hpOutT1 hpOutT2 hpOutLbTmp hpG hpVM hpEM hpKV hpVI hpKE hpEI hpSgG
    hpOmG hpSgS hpRot2 h2gLen hpXA hpYA hpLA hpMCI0O hpMCI0 hpMeta hw10
  rcases x with ⟨idx, hf⟩
  dsimp only [lhRunCropPeelBandSpec, Spec.withCost, lhRunCropPeelBandCost] at *
  have hΓ_cyc := hf.hCrop.2.1
  have hΓ_pos := hf.hCrop.2.2.1
  have hrc_Γ := hf.hCrop.2.2.2.2.1
  have hrc_Ω := hf.hCrop.2.2.2.2.2.1
  have hrc_sideOut := hf.hCrop.2.2.2.2.2.2.2.2.1
  have hrc_vMask := hf.hCrop.2.2.2.2.2.2.2.2.2.1
  have hrc_eMask := hf.hCrop.2.2.2.2.2.2.2.2.2.2.1
  have hrc_mCI0Old := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_Mout := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_Sg := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_kV := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_kE := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_b0 := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_mCI0 := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFam0 := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
  have hrc_outerOut := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_holeOut := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hkeptE_ok := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hΩ_ok := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  generalize hcr_def : letterHandleCropDet idx = cr at *
  generalize hrc_def : cr.ring = rc at *
  clear hcr_def hrc_def
  let g_fin : Fin idx.s := ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  let m := idx.S.graph.m
  let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  let Ω_raw := F_g.map fun z => idx.T.map.labN z.1 - 1
  let b0 := (List.range (4 * idx.r)).map fun k => lastIdxInMask (markListMask n Ω_raw) (lhRay idx k).verts
  let pt (k : ℕ) : ℕ := (lhRay idx k).verts.getD (b0.getD k 0) 0
  let Γ_dir := lcOrientDir idx.T.map F_g Ω_raw (pt 0) (pt (idx.r - 1)) (pt idx.r)
  let Γ_g_fin := alignCycleBySideDet idx.T.map.toMap Γ_dir (lcSideMaskDet idx.T.map.toMap F_g idx.T.centerFlag)
  have hr2 := hf.hr2
  have hw2 : 2 < 2 ^ w := by wr_omega
  -- Read xFA, xLA, yFA, yLA from pPts
  sep_step; subst xFA
  sep_step; subst xLA
  sep_step; subst yFA
  sep_step; subst yLA
  have hpts_get : ∀ (k : ℕ) (hk : k < ((List.range (4 * idx.r)).map fun k =>
      (lhRay idx k).verts.getD (rc.b0.getD k 0) 0).length),
      ((List.range (4 * idx.r)).map fun k =>
        (lhRay idx k).verts.getD (rc.b0.getD k 0) 0)[k]'hk = pt k := fun k hk => by
    dsimp only [pt]
    rw [List.getElem_map, List.getElem_range, hrc_b0]
  rw [hpts_get 0 (by simp; wr_omega), hpts_get (idx.r - 1) (by simp; wr_omega),
    hpts_get (2 * idx.r) (by simp; wr_omega), hpts_get (3 * idx.r - 1) (by simp; wr_omega)]
  -- Prepare bandCrop side conditions
  have hΓ_len : Γ_g_fin.length = rc.Ω_g.length := by rw [hrc_Ω, List.length_map]
  have hM_val := hf.hM_val
  have hM_chi := hf.hM_chi
  have hvMaskL : rc.vMask_g.length = n := by rw [hrc_vMask]; unfold innerSideVertMask; exact markListMask_length _ _
  have heMaskL : rc.eMask_g.length = m := by rw [hrc_eMask]; unfold innerSideEdgeMask; exact markListMask_length _ _
  have hmCI0L : rc.mCI0Old.length = n := by rw [hrc_mCI0Old]; simp [closedInnerVertMask, orMasks, n]
  have hkeptE_ok' : ∀ e ∈ ascCompactList m rc.eMask_g, ∃ h : e < m,
      (idx.S.graph.edge ⟨e, h⟩).1 < n ∧ (idx.S.graph.edge ⟨e, h⟩).2 < n ∧
      rc.vMask_g.getD (idx.S.graph.edge ⟨e, h⟩).1 0 ≠ 0 ∧
      rc.vMask_g.getD (idx.S.graph.edge ⟨e, h⟩).2 0 ≠ 0 := by
    rw [← hrc_kE]; exact hkeptE_ok
  have hFam0_idx : (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt 0))).idxOf (pt (idx.r - 1)) <
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt 0))).idxOf (pt (2 * idx.r)) ∧
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt 0))).idxOf (pt (2 * idx.r)) <
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt 0))).idxOf (pt (3 * idx.r - 1)) ∧
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt 0))).idxOf (pt (3 * idx.r - 1)) <
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt 0))).length := by
    have h := hFam0.2.2.1
    have hX0 : lhRayX idx.r 0 0 = 0 := by simp [lhRayX]
    have hXL : lhRayX idx.r 0 (idx.r - 1) = idx.r - 1 := by simp [lhRayX]
    have hYF : lhRayY idx.r 0 (idx.r - 1) = 2 * idx.r := by simp [lhRayY]; wr_omega
    have hYL : lhRayY idx.r 0 0 = 3 * idx.r - 1 := by simp [lhRayY]
    simpa only [hX0, hXL, hYF, hYL] using h
  have hixL := hFam0_idx.1
  have hiyF := hFam0_idx.2.1
  have hiyL := hFam0_idx.2.2
  have hTank3Free : Assn.free pTank3 (FT + FT) =
      Assn.tank pTank3 (FT + FT + 0) * $ (-((FT + FT : ℕ) : ℤ)) := by
    simp only [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]
  sep_apply hTank3Free
  rw [hrc_Γ]
  -- Call: bandCrop
  have hGamG_fit : pGamG + Γ_g_fin.length < 2 ^ w := by rw [hΓ_len]; exact hpGamG
  have hCycA3_fit : pCycA3 + Γ_g_fin.length < 2 ^ w := by rw [hΓ_len]; exact hpCycA3
  sep_apply (show Assn.free pCycA3 rc.Ω_g.length = Assn.free pCycA3 Γ_g_fin.length by rw [hΓ_len])
  sep_step from (⟨idx.T.map, Γ_g_fin, idx.T.outerFlag, 0, idx.S.graph, rc.vMask_g, rc.eMask_g,
    rc.Ω_g, pt 0, pt (idx.r - 1), pt (2 * idx.r), pt (3 * idx.r - 1), rc.mCI0Old⟩ : BandCropInput)
  -- Identify bandCrop outputs with rc / cr fields
  have hside_iff : ∀ z : Fin idx.T.map.F, side.getD z.1 0 = 1 ↔ rc.sideOut_g.getD z.1 0 = 1 := fun z => by
    have h1 : side.getD z.1 0 = 1 ↔ idx.T.map.toMap.SameFaceSide Γ_g_fin idx.T.outerFlag z :=
      (by assumption : ∀ z : Fin idx.T.map.F, side.getD z.1 0 = 1 ↔ _) z
    have h2 : rc.sideOut_g.getD z.1 0 = 1 ↔ idx.T.map.toMap.SameFaceSide Γ_g_fin idx.T.outerFlag z := by
      rw [hrc_sideOut]; exact lcSideMaskDet_getD_eq_one_iff idx.T.map.toMap Γ_g_fin idx.T.outerFlag z
    exact h1.trans h2.symm
  have hkeptF_eq : keptFlagsBySide idx.T.map.toMap side =
      keptFlagsBySide idx.T.map.toMap rc.sideOut_g :=
    lhRun_keptFlagsBySide_congr idx.T.map.toMap hside_iff
  have hC'_eq : idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag =
      alignCycleBySide idx.T.map.toMap Γ_g_fin rc.sideOut_g := by
    rw [← alignCycleBySide_eq Γ_g_fin idx.T.outerFlag side (by assumption)]
    exact lhRun_alignCycleBySide_congr idx.T.map.toMap Γ_g_fin hside_iff
  have hM'_eq : concretePeelMap idx.T.map (idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag)
      (keptFlagsBySide idx.T.map.toMap side) = rc.M_out := by
    rw [hC'_eq, hkeptF_eq, hrc_Mout]; rfl
  have hFout_le : rc.M_out.F ≤ FT := by
    rw [← hM'_eq]; simp [concretePeelMap, keptFlagsBySide, FT]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hkV_le : rc.keptV.length ≤ n := by
    rw [hrc_kV]; unfold ascCompactList; exact le_trans (List.length_filter_le _ _) (by simp [n])
  have hkE_le : rc.keptE.length ≤ m := by
    rw [hrc_kE]; unfold ascCompactList; exact le_trans (List.length_filter_le _ _) (by simp [m])
  have hXA_eq : (cropBanksDet rc.Ω_g (pt 0) (pt (idx.r - 1)) (pt (2 * idx.r))
      (pt (3 * idx.r - 1))).1.map rc.keptV.idxOf = cr.X_sub 0 := by
    have h := hFam0.1
    have hX0 : lhRayX idx.r 0 0 = 0 := by simp [lhRayX]
    have hXL : lhRayX idx.r 0 (idx.r - 1) = idx.r - 1 := by simp [lhRayX]
    have hYF : lhRayY idx.r 0 (idx.r - 1) = 2 * idx.r := by simp [lhRayY]; wr_omega
    have hYL : lhRayY idx.r 0 0 = 3 * idx.r - 1 := by simp [lhRayY]
    simpa only [hX0, hXL, hYF, hYL] using h.symm
  have hYA_eq : (cropBanksDet rc.Ω_g (pt 0) (pt (idx.r - 1)) (pt (2 * idx.r))
      (pt (3 * idx.r - 1))).2.map rc.keptV.idxOf = cr.Y_sub 0 := by
    have h := hFam0.2.1
    have hX0 : lhRayX idx.r 0 0 = 0 := by simp [lhRayX]
    have hXL : lhRayX idx.r 0 (idx.r - 1) = idx.r - 1 := by simp [lhRayX]
    have hYF : lhRayY idx.r 0 (idx.r - 1) = 2 * idx.r := by simp [lhRayY]; wr_omega
    have hYL : lhRayY idx.r 0 0 = 3 * idx.r - 1 := by simp [lhRayY]
    simpa only [hX0, hXL, hYF, hYL] using h.symm
  have hLrotL : (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt 0))).length = rc.Ω_g.length := List.length_rotate ..
  have hXA_le : (cr.X_sub 0).length ≤ rc.Ω_g.length := by
    rw [← hXA_eq, List.length_map]; unfold cropBanksDet; dsimp only
    rw [List.length_take]; wr_omega
  have hYA_le : (cr.Y_sub 0).length ≤ rc.Ω_g.length := by
    rw [← hYA_eq, List.length_map]; unfold cropBanksDet; dsimp only
    rw [List.length_take, List.length_drop]; wr_omega
  rw [hM'_eq, hkeptF_eq, ← hrc_kV, ← hrc_kE, ← hrc_Sg, ← hrc_mCI0, hXA_eq, hYA_eq]
  -- Collapse scratch atoms into Assn.block
  have hOnC3L : (cycleMarkArray idx.T.map.toMap Γ_g_fin).length = FT := by simp [cycleMarkArray, FT]
  have hRot2L : (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt 0))).length = rc.Ω_g.length := by simp
  sep_apply (Assn.list_le_block hOnC3L)
  sep_apply (list_pad_le_block_peel pOutLbTmp FT rc.M_out.F (nodeMapLabTable rc.M_out)
    (by simp [nodeMapLabTable]) hFout_le)
  sep_apply (Assn.list_le_block hRot2L)
  have hTank0 : Assn.tank (pTank3 + (FT + FT)) 0 = 1 := by simp [Assn.tank, Assn.free]
  sep_apply hTank0
  rw [← hrc_Γ]
  -- Pure facts for lhRunCropPeelFinish
  have hCycAL : ((idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag).map Fin.val).length =
      rc.Ω_g.length := by simp [Map.alignCycleToSide, hΓ_len]
  have hCycAPos : 0 < ((idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag).map Fin.val).length := by
    rw [hCycAL, ← hΓ_len]; exact hΓ_pos
  have hf0_eq : ((idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag).map Fin.val).getD 0 0 =
      ((idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag).getD 0 idx.T.outerFlag).1 := by
    rw [List.getD_eq_getElem _ _ hCycAPos, List.getElem_map,
      List.getD_eq_getElem _ _ (by simp [Map.alignCycleToSide]; exact hΓ_pos)]
  have hf0_lt : ((idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag).map Fin.val).getD 0 0 < FT := by
    rw [hf0_eq]; exact ((idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag).getD 0 idx.T.outerFlag).2
  have hhole_eq : (oldToNewTable idx.T.map.toMap rc.sideOut_g).getD
      ((mapT2Table idx.T.map.toMap).getD
        (((idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag).map Fin.val).getD 0 0) 0) 0 =
      rc.hole_out := by
    rw [hf0_eq]
    have h2 : ((idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag).getD 0 idx.T.outerFlag).1 <
        (mapT2Table idx.T.map.toMap).length := by
      simp [mapT2Table]
    rw [List.getD_eq_getElem _ _ h2]
    simp only [mapT2Table, List.getElem_map, List.getElem_finRange]
    exact hrc_holeOut.symm
  have houter_eq : (oldToNewTable idx.T.map.toMap rc.sideOut_g).getD idx.T.outerFlag.1 0 = rc.outer_out :=
    hrc_outerOut.symm
  have hKeptFL : (keptFlagsBySide idx.T.map.toMap rc.sideOut_g).length = rc.M_out.F := by
    rw [← hM'_eq, hkeptF_eq]; rfl
  have hLabEnc_eq : nodeMapLabEnc rc.M_out =
      ((keptFlagsBySide idx.T.map.toMap rc.sideOut_g).map Fin.val).map
        (fun z => (tab FT idx.T.map.labN).getD z 0) := by
    rw [← hM'_eq, hkeptF_eq]; exact (lhRun_peel_labN_map idx.T.map _ _).symm
  have hCostBC : bandCropCost ⟨idx.T.map, Γ_g_fin, idx.T.outerFlag, 0, idx.S.graph, rc.vMask_g, rc.eMask_g,
      rc.Ω_g, pt 0, pt (idx.r - 1), pt (2 * idx.r), pt (3 * idx.r - 1), rc.mCI0Old⟩ ≤
      peelMapSideCost FT rc.Ω_g.length + cropAscCompactCost n + cropAscCompactCost m +
      cropCompactGraphCost m + cropMapIdxSliceCost rc.Ω_g.length +
      cropExtractBanksCost rc.Ω_g.length + cropPullVertMaskCost n + 400 := by
    dsimp only [bandCropCost]; rw [hΓ_len]
  have hfOut_eq : fOut = rc.M_out.F := by rw [← hM'_eq]; assumption
  have hvInv_ok : ∀ v < idx.S.graph.n, rc.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = rc.keptV.idxOf v := by
    rw [hrc_kV]; assumption
  have heInv_ok : ∀ e < idx.S.graph.m, rc.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = rc.keptE.idxOf e := by
    rw [hrc_kE]; assumption
  dsimp only [FT, n, m] at hCostBC hFout_le hkV_le hkE_le hXA_le hYA_le hside_iff hCycAL hCycAPos hf0_lt hhole_eq houter_eq hKeptFL hLabEnc_eq
  sep_step

/-! ## 3. `lhRunCropPeelFinish`: Exact `nodeMapLabEnc M_out` and `[outer_out, hole_out]` -/

@[expose] public section

/-- Input of `lhRunCropPeelFinish`. -/
structure LhRunCropPeelFinishIn where
  M : NodeMap
  side : List ℕ
  sideRef : List ℕ
  cycA : List ℕ
  outerFlag : Fin M.F
  fOut : ℕ
  outerOut : ℕ
  holeOut : ℕ
  labOut : List ℕ

/-- Pull exact `nodeMapLabEnc M_out` via `"bc.mapIdxSlice"` and write `[outer_out, hole_out]` at
`pOutHdr`. -/
wram_def lhRunCropPeelFinish (mapIdxSlice : ℕ)
    (outerFlag, fOut, pKeptF, pLbt, pOutLb, pOTN, pCycA, pT2, pOutHdr) {
  r1 := mapIdxSlice(pKeptF, 0, fOut, pLbt, pOutLb)
  outerOut := mem[pOTN + outerFlag]
  f0 := mem[pCycA + 0]
  t2f0 := mem[pT2 + f0]
  holeOut := mem[pOTN + t2f0]
  mem[pOutHdr + 0] := outerOut
  mem[pOutHdr + 1] := holeOut
  return 0
}

/-- Cost of `lhRunCropPeelFinish`: linear in `M.F`. -/
def lhRunCropPeelFinishCost (FT : ℕ) : ℕ :=
  cropMapIdxSliceCost FT + 120

/-- Specification of `lhRunCropPeelFinish`. -/
def lhRunCropPeelFinishSpec (w : ℕ) : Spec LhRunCropPeelFinishIn where
  pre := fun x args =>
    let FT := x.M.F
    let keptF := keptFlagsBySide x.M.toMap x.sideRef
    ⨆ (pKeptF : ℕ) (pLbt : ℕ) (pOutLb : ℕ) (pOTN : ℕ) (pCycA : ℕ) (pT2 : ℕ) (pOutHdr : ℕ),
      ⌜args = [x.outerFlag.1, x.fOut, pKeptF, pLbt, pOutLb, pOTN, pCycA, pT2, pOutHdr] ∧
        x.fOut ≤ FT ∧ keptF.length = x.fOut ∧
        (∀ z : Fin FT, x.side.getD z.1 0 = 1 ↔ x.sideRef.getD z.1 0 = 1) ∧
        0 < x.cycA.length ∧ x.cycA.getD 0 0 < FT ∧
        (oldToNewTable x.M.toMap x.sideRef).getD x.outerFlag.1 0 = x.outerOut ∧
        (oldToNewTable x.M.toMap x.sideRef).getD
          ((mapT2Table x.M.toMap).getD (x.cycA.getD 0 0) 0) 0 = x.holeOut ∧
        x.labOut = (keptF.map Fin.val).map (fun z => (tab FT x.M.labN).getD z 0) ∧
        pKeptF + FT < 2 ^ w ∧ pLbt + FT < 2 ^ w ∧ pOutLb + FT < 2 ^ w ∧
        pOTN + FT < 2 ^ w ∧ pCycA + x.cycA.length < 2 ^ w ∧ pT2 + FT < 2 ^ w ∧
        pOutHdr + 2 < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pKeptF (keptF.map Fin.val) * Assn.free (pKeptF + x.fOut) (FT - x.fOut) *
      Assn.list pLbt (tab FT x.M.labN) *
      Assn.free pOutLb FT *
      Assn.list pOTN (oldToNewTable x.M.toMap x.side) *
      Assn.list pCycA x.cycA *
      Assn.list pT2 (mapT2Table x.M.toMap) *
      Assn.free pOutHdr 2
  post := fun x args ret =>
    let FT := x.M.F
    ⨆ (pKeptF : ℕ) (pLbt : ℕ) (pOutLb : ℕ) (pOTN : ℕ) (pCycA : ℕ) (pT2 : ℕ) (pOutHdr : ℕ),
      ⌜args = [x.outerFlag.1, x.fOut, pKeptF, pLbt, pOutLb, pOTN, pCycA, pT2, pOutHdr] ∧ ret = 0⌝ *
      Assn.block pKeptF FT *
      Assn.list pLbt (tab FT x.M.labN) *
      Assn.list pOutLb x.labOut * Assn.free (pOutLb + x.fOut) (FT - x.fOut) *
      Assn.list pOTN (oldToNewTable x.M.toMap x.side) *
      Assn.block pCycA x.cycA.length *
      Assn.list pT2 (mapT2Table x.M.toMap) *
      Assn.list pOutHdr [x.outerOut, x.holeOut]

end

public theorem lhRunCropPeelFinish_meets {w : ℕ} {p : Program}
    {fn mapIdxSlice : ℕ}
    (hp : p.procs[fn]? = some (lhRunCropPeelFinish mapIdxSlice))
    (hMS : Meets w p mapIdxSlice ((cropMapIdxSliceSpec w).withCost fun x _ => cropMapIdxSliceCost x.len)) :
    Meets w p fn ((lhRunCropPeelFinishSpec w).withCost fun x _ => lhRunCropPeelFinishCost x.M.F) := by
  sep_enter x with hfOutLe hKeptFL hside_iff hCycAPos hf0Lt hOuterEq hHoleEq hLabEq
    hpKF hpLbt hpOLb hpOTN hpCA hpT2 hpHdr hw10
  rcases x with ⟨M, side, sideRef, cycA, outerFlag, fOut, outerOut, holeOut, labOut⟩
  dsimp only [lhRunCropPeelFinishSpec, Spec.withCost, lhRunCropPeelFinishCost] at *
  wr_set keptF := keptFlagsBySide M.toMap sideRef
  have hKeptF_len : (keptF.map Fin.val).length = fOut := by simp [hKeptFL]
  have hLbt_len : (tab M.F M.labN).length = M.F := by simp
  have hKeptF_lt : ∀ v ∈ ((keptF.map Fin.val).drop 0).take fOut, v < (tab M.F M.labN).length := by
    intro v hv
    rw [hLbt_len]
    rw [List.drop_zero, ← hKeptF_len, List.take_length] at hv
    rcases List.mem_map.mp hv with ⟨z, _, rfl⟩; exact z.2
  sep_apply (lhRun_free_split pOutLb fOut M.F hfOutLe)
  have hpKF_f : pKeptF + (keptF.map Fin.val).length < 2 ^ w := by wr_omega
  have hpOLb_f : pOutLb + fOut < 2 ^ w := by wr_omega
  have h0fOut : 0 + fOut ≤ (keptF.map Fin.val).length := by wr_omega
  sep_step from (⟨keptF.map Fin.val, 0, fOut, tab M.F M.labN⟩ : MapIdxSliceInput)
  have hOutLb_eq : (((keptF.map Fin.val).drop 0).take fOut).map (fun v => (tab M.F M.labN).getD v 0) =
      labOut := by
    rw [List.drop_zero, ← hKeptF_len, List.take_length, hLabEq]
  rw [hOutLb_eq]
  -- Read outerOut, f0, t2f0, holeOut
  have hotn_eq : oldToNewTable M.toMap side = oldToNewTable M.toMap sideRef :=
    lhRun_oldToNewTable_congr M.toMap hside_iff
  have hotnL : (oldToNewTable M.toMap side).length = M.F := by simp [oldToNewTable, oldToNewPrefix_length]
  have hT2L : (mapT2Table M.toMap).length = M.F := by simp [mapT2Table]
  have hOutLt : outerFlag.1 < M.F := outerFlag.2
  sep_step; subst outerOut_1
  sep_step
  have hf0_eq : cycA[0]'hCycAPos = cycA.getD 0 0 := (List.getD_eq_getElem _ 0 hCycAPos).symm
  rw [hf0_eq]
  sep_step; subst t2f0
  have ht2_eq : (mapT2Table M.toMap)[cycA.getD 0 0]'(by wr_omega) =
      (mapT2Table M.toMap).getD (cycA.getD 0 0) 0 :=
    (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have ht2_lt : (mapT2Table M.toMap).getD (cycA.getD 0 0) 0 < M.F := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [mapT2Table]
  rw [ht2_eq]
  sep_step; subst holeOut_1
  have h1 : (oldToNewTable M.toMap side)[outerFlag.1]'(by wr_omega) = outerOut := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), hotn_eq, hOuterEq]
  have h2 : (oldToNewTable M.toMap side)[(mapT2Table M.toMap).getD (cycA.getD 0 0) 0]'(by wr_omega) = holeOut := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), hotn_eq, hHoleEq]
  rw [h1, h2]
  sep_apply (show Assn.free pOutHdr 2 = Assn.list pOutHdr [0, 0] by simp [Assn.free, List.replicate])
  sep_step
  sep_step
  sep_apply (list_pad_le_block_peel pKeptF M.F fOut (keptF.map Fin.val) hKeptF_len hfOutLe)
  sep_apply (Assn.list_le_block (show cycA.length = cycA.length from rfl))
  have hCostMS : cropMapIdxSliceCost fOut ≤ cropMapIdxSliceCost M.F := by
    dsimp only [cropMapIdxSliceCost]; wr_omega
  sep_step

end MinorDecomp
