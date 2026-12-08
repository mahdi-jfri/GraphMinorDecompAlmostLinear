/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropPeel
public import MinorDecomp.Nest.BandAlgoGlueOuter
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Family-B Boundaries, Restricted Transactions, `r0Verts`, and Outer Cells
(`BandAlgoLetterHandleRunCropFam`)

Implements and verifies the final two sub-procedures of Stage (a) (`lhRunCrop`):

1. `lhRunCropFam` (calls 9–10): extracts family-B boundaries `X_sub 1`, `Y_sub 1` via
   `"bc.extractBanks"`, splits `b0` into `bX0, bY0, bX1, bY1`, packs both restricted transactions
   `P_crop 0` and `P_crop 1` via `lcPackCropTx`, and maps `Cr0.verts` through `vInv` to write
   `r0Verts`.
2. `lhRunCropOuter` (call 11): calls `lcFilterOuterCells` to filter `outerCells`, reads the three
   exact flattened lengths `[nOC, ops.flatten.length, ovs.flatten.length, oes.flatten.length]`
   into a 4-word header, splits all 8 outer-cell arrays into exact lists + free tails, and
   collapses the input cell/side/OTN scratch arrays into `Assn.block`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. `lhRunCropFam`: Family-B Boundaries, `P_crop 0/1`, and `r0Verts` (Calls 9–10) -/

@[expose] public section

/-- Input of `lhRunCropFam`: `idx`, restriction facts, and the inverse vertex/edge tables from
`lhRunCropPeelBand`. -/
structure LhRunCropFamIn where
  idx : Lemma107Idx
  facts : LhRunCropFacts idx
  vInv : List ℕ
  eInv : List ℕ

/-- Extract family-B boundaries, split `b0`, pack `P_crop 0` and `P_crop 1`, and map `Cr0.verts`
through `vInv` to write `r0Verts`. -/
wram_def lhRunCropFam (extractBanks packCropTx mapIdxSlice : ℕ)
    (r, gLen, lenCr0, pPts, pB0, pOmG, pVInv, pEInv, pLink, pCr0V,
     pRot3, pXSubB, pYSubB, pLensB, pBX0, pBY0, pBX1, pBY1,
     pPcropA, pPcropB, pR0Verts, pCropLens) {
  xFB := mem[pPts + r]
  xLB := mem[pPts + (2 * r - 1)]
  yFB := mem[pPts + 3 * r]
  yLB := mem[pPts + (4 * r - 1)]
  r1 := extractBanks(pOmG, gLen, xFB, xLB, yFB, yLB, pVInv, pRot3, pXSubB, pYSubB, pLensB)
  for j in 0 .. r {
    v0 := mem[pB0 + j]
    mem[pBX0 + j] := v0
    v1 := mem[pB0 + (3 * r - 1 - j)]
    mem[pBY0 + j] := v1
    v2 := mem[pB0 + (r + j)]
    mem[pBX1 + j] := v2
    v3 := mem[pB0 + (4 * r - 1 - j)]
    mem[pBY1 + j] := v3
  }
  pc0Len := packCropTx(pLink, 0, r, pBX0, pBY0, pVInv, pEInv, pPcropA)
  pc1Len := packCropTx(pLink, r, r, pBX1, pBY1, pVInv, pEInv, pPcropB)
  mem[pCropLens + 0] := pc0Len
  mem[pCropLens + 1] := pc1Len
  r2 := mapIdxSlice(pCr0V, 0, lenCr0, pVInv, pR0Verts)
  return 0
}

/-- Cost of `lhRunCropFam`: linear in `r`, `Ω_g.length`, `linkEnc.length`, and `lenCr0`. -/
def lhRunCropFamCost (r gLen linkLen lenCr0 : ℕ) : ℕ :=
  cropExtractBanksCost gLen + (80 * r + 60) +
  (150 * r + 110 * linkLen + 50) + (200 * r + 110 * linkLen + 50) +
  cropMapIdxSliceCost lenCr0 + 200

/-- Specification of `lhRunCropFam`. -/
noncomputable def lhRunCropFamSpec (w : ℕ) : Spec LhRunCropFamIn where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    let n := idx.S.graph.n
    let m := idx.S.graph.m
    let gLen := rc.Ω_g.length
    let Cr0 := idx.C ⟨idx.c + 1, hf.hr0_lt⟩
    let lenCr0 := Cr0.verts.length
    let linkLen := idx.linkEnc.length
    let pts := (List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0
    ⨆ (pPts : ℕ) (pB0 : ℕ) (pOmG : ℕ) (pVInv : ℕ) (pEInv : ℕ) (pLink : ℕ) (pCr0V : ℕ)
      (pRot3 : ℕ) (pXSubB : ℕ) (pYSubB : ℕ) (pLensB : ℕ)
      (pBX0 : ℕ) (pBY0 : ℕ) (pBX1 : ℕ) (pBY1 : ℕ)
      (pPcropA : ℕ) (pPcropB : ℕ) (pR0Verts : ℕ) (pCropLens : ℕ),
      ⌜args = [idx.r, gLen, lenCr0, pPts, pB0, pOmG, pVInv, pEInv, pLink, pCr0V,
               pRot3, pXSubB, pYSubB, pLensB, pBX0, pBY0, pBX1, pBY1,
               pPcropA, pPcropB, pR0Verts, pCropLens] ∧
        x.vInv.length = n ∧ x.eInv.length = m ∧
        (∀ v < n, rc.vMask_g.getD v 0 ≠ 0 → x.vInv.getD v 0 = rc.keptV.idxOf v) ∧
        (∀ e < m, rc.eMask_g.getD e 0 ≠ 0 → x.eInv.getD e 0 = rc.keptE.idxOf e) ∧
        pPts + 4 * idx.r < 2 ^ w ∧ pB0 + 4 * idx.r < 2 ^ w ∧ pOmG + gLen < 2 ^ w ∧
        pVInv + n < 2 ^ w ∧ pEInv + m < 2 ^ w ∧ pLink + linkLen < 2 ^ w ∧
        pCr0V + lenCr0 < 2 ^ w ∧
        pRot3 + gLen < 2 ^ w ∧ 2 * gLen < 2 ^ w ∧
        pXSubB + gLen < 2 ^ w ∧ pYSubB + gLen < 2 ^ w ∧ pLensB + 2 < 2 ^ w ∧
        pBX0 + idx.r < 2 ^ w ∧ pBY0 + idx.r < 2 ^ w ∧
        pBX1 + idx.r < 2 ^ w ∧ pBY1 + idx.r < 2 ^ w ∧
        pPcropA + linkLen < 2 ^ w ∧ pPcropB + linkLen < 2 ^ w ∧
        pR0Verts + lenCr0 < 2 ^ w ∧ pCropLens + 2 < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pPts pts * Assn.list pB0 rc.b0 * Assn.list pOmG rc.Ω_g *
      Assn.list pVInv x.vInv * Assn.list pEInv x.eInv *
      Assn.list pLink idx.linkEnc * Assn.list pCr0V Cr0.verts *
      Assn.free pRot3 gLen * Assn.free pXSubB gLen * Assn.free pYSubB gLen * Assn.free pLensB 2 *
      Assn.free pBX0 idx.r * Assn.free pBY0 idx.r * Assn.free pBX1 idx.r * Assn.free pBY1 idx.r *
      Assn.free pPcropA linkLen * Assn.free pPcropB linkLen *
      Assn.free pR0Verts lenCr0 * Assn.free pCropLens 2
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    let gLen := rc.Ω_g.length
    let Cr0 := idx.C ⟨idx.c + 1, hf.hr0_lt⟩
    let lenCr0 := Cr0.verts.length
    let linkLen := idx.linkEnc.length
    let pts := (List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0
    let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
    ⨆ (pPts : ℕ) (pB0 : ℕ) (pOmG : ℕ) (pVInv : ℕ) (pEInv : ℕ) (pLink : ℕ) (pCr0V : ℕ)
      (pRot3 : ℕ) (pXSubB : ℕ) (pYSubB : ℕ) (pLensB : ℕ)
      (pBX0 : ℕ) (pBY0 : ℕ) (pBX1 : ℕ) (pBY1 : ℕ)
      (pPcropA : ℕ) (pPcropB : ℕ) (pR0Verts : ℕ) (pCropLens : ℕ),
      ⌜args = [idx.r, gLen, lenCr0, pPts, pB0, pOmG, pVInv, pEInv, pLink, pCr0V,
               pRot3, pXSubB, pYSubB, pLensB, pBX0, pBY0, pBX1, pBY1,
               pPcropA, pPcropB, pR0Verts, pCropLens] ∧
        ret = 0 ∧
        (cr.X_sub 1).length ≤ gLen ∧ (cr.Y_sub 1).length ≤ gLen ∧
        (cr.P_crop 0).encode.length ≤ linkLen ∧ (cr.P_crop 1).encode.length ≤ linkLen⌝ *
      Assn.list pPts pts * Assn.list pB0 rc.b0 * Assn.list pOmG rc.Ω_g *
      Assn.list pVInv x.vInv * Assn.list pEInv x.eInv *
      Assn.list pLink idx.linkEnc * Assn.list pCr0V Cr0.verts *
      Assn.block pRot3 gLen *
      Assn.list pXSubB (cr.X_sub 1) * Assn.free (pXSubB + (cr.X_sub 1).length) (gLen - (cr.X_sub 1).length) *
      Assn.list pYSubB (cr.Y_sub 1) * Assn.free (pYSubB + (cr.Y_sub 1).length) (gLen - (cr.Y_sub 1).length) *
      Assn.list pLensB [(cr.X_sub 1).length, (cr.Y_sub 1).length] *
      Assn.block pBX0 idx.r * Assn.block pBY0 idx.r * Assn.block pBX1 idx.r * Assn.block pBY1 idx.r *
      Assn.list pPcropA (cr.P_crop 0).encode *
        Assn.free (pPcropA + (cr.P_crop 0).encode.length) (linkLen - (cr.P_crop 0).encode.length) *
      Assn.list pPcropB (cr.P_crop 1).encode *
        Assn.free (pPcropB + (cr.P_crop 1).encode.length) (linkLen - (cr.P_crop 1).encode.length) *
      Assn.list pR0Verts r0Verts *
      Assn.list pCropLens [(cr.P_crop 0).encode.length, (cr.P_crop 1).encode.length]

end

private lemma list_pref_set {r j v : ℕ} (xs : List ℕ) (hL : xs.length = r) (hj : j < r)
    (hv : xs[j]'(by wr_omega) = v) :
    (xs.take j ++ List.replicate (r - j) 0).set j v =
      xs.take (j + 1) ++ List.replicate (r - (j + 1)) 0 := by
  have h1 : (xs.take j).length = j := by simp [hL]; wr_omega
  rw [List.set_append, ite_eq_right (by wr_omega), h1, Nat.sub_self]
  have hrep : List.replicate (r - j) 0 = 0 :: List.replicate (r - (j + 1)) 0 := by
    rw [show r - j = (r - (j + 1)) + 1 by wr_omega, List.replicate_succ]
  rw [hrep, List.set_cons_zero, List.take_succ_eq_append_getElem (by wr_omega), hv, List.append_assoc,
    List.singleton_append]

private lemma cropBanks_mem_fst {Ω : List ℕ} {x0 xL yF yL v : ℕ}
    (hv : v ∈ (cropBanksDet Ω x0 xL yF yL).1) : v ∈ Ω := by
  unfold cropBanksDet at hv; dsimp only at hv
  exact (List.mem_rotate).mp (List.mem_of_mem_take hv)

private lemma cropBanks_mem_snd {Ω : List ℕ} {x0 xL yF yL v : ℕ}
    (hv : v ∈ (cropBanksDet Ω x0 xL yF yL).2) : v ∈ Ω := by
  unfold cropBanksDet at hv; dsimp only at hv
  exact (List.mem_rotate).mp (List.mem_of_mem_drop (List.mem_of_mem_take hv))

set_option maxHeartbeats 1600000 in
public theorem lhRunCropFam_meets {w : ℕ} {p : Program}
    {fn extractBanks packCropTx mapIdxSlice : ℕ}
    (hp : p.procs[fn]? = some (lhRunCropFam extractBanks packCropTx mapIdxSlice))
    (hEB : Meets w p extractBanks ((cropExtractBanksSpec w).withCost fun x _ => cropExtractBanksCost x.Ω.length))
    (hPC : Meets w p packCropTx ((lcPackCropTxSpec w).withCost fun x _ => lcPackCropTxCost x))
    (hMS : Meets w p mapIdxSlice ((cropMapIdxSliceSpec w).withCost fun x _ => cropMapIdxSliceCost x.len)) :
    Meets w p fn ((lhRunCropFamSpec w).withCost fun x _ =>
      lhRunCropFamCost x.idx.r (letterHandleCropDet x.idx).ring.Ω_g.length
        x.idx.linkEnc.length (x.idx.C ⟨x.idx.c + 1, x.facts.hr0_lt⟩).verts.length) := by
  sep_enter x with hvInvL heInvL hvInv_ok heInv_ok hpPts hpB0 hpOmG hpVInv hpEInv hpLink hpCr0V
    hpRot3 h2gLen hpXB hpYB hpLB hpBX0 hpBY0 hpBX1 hpBY1 hpPCA hpPCB hpR0V hpCL hw10
  rcases x with ⟨idx, hf, vInv, eInv⟩
  dsimp only [lhRunCropFamSpec, Spec.withCost, lhRunCropFamCost] at *
  have hrc_kV := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_kE := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_vInv := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_eInv := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_b0 := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFam0 := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
  have hFam1 := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1
  have hΩ_ok := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCr0_ok := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCropPs := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  generalize hcr_def : letterHandleCropDet idx = cr at *
  generalize hrc_def : cr.ring = rc at *
  clear hcr_def hrc_def
  let g_fin : Fin idx.s := ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩
  let r0_fin : Fin idx.s := ⟨idx.c + 1, hf.hr0_lt⟩
  let Cr0 := idx.C r0_fin
  let lenCr0 := Cr0.verts.length
  let n := idx.S.graph.n
  let m := idx.S.graph.m
  let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  let Ω_raw := F_g.map fun z => idx.T.map.labN z.1 - 1
  let b0 := (List.range (4 * idx.r)).map fun k => lastIdxInMask (markListMask n Ω_raw) (lhRay idx k).verts
  let pt (k : ℕ) : ℕ := (lhRay idx k).verts.getD (b0.getD k 0) 0
  have hr2 := hf.hr2
  have hb0L : rc.b0.length = 4 * idx.r := by rw [hrc_b0]; simp
  -- Read xFB, xLB, yFB, yLB from pPts
  sep_step; subst xFB
  sep_step; subst xLB
  sep_step; subst yFB
  sep_step; subst yLB
  have hpts_get : ∀ (k : ℕ) (hk : k < ((List.range (4 * idx.r)).map fun k =>
      (lhRay idx k).verts.getD (rc.b0.getD k 0) 0).length),
      ((List.range (4 * idx.r)).map fun k =>
        (lhRay idx k).verts.getD (rc.b0.getD k 0) 0)[k]'hk = pt k := fun k hk => by
    dsimp only [pt]; rw [List.getElem_map, List.getElem_range, hrc_b0]
  rw [hpts_get idx.r (by simp; wr_omega), hpts_get (2 * idx.r - 1) (by simp; wr_omega),
    hpts_get (3 * idx.r) (by simp; wr_omega), hpts_get (4 * idx.r - 1) (by simp; wr_omega)]
  -- Call 1: extractBanks for family B
  have hFam1_idx : (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt idx.r))).idxOf (pt (2 * idx.r - 1)) <
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt idx.r))).idxOf (pt (3 * idx.r)) ∧
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt idx.r))).idxOf (pt (3 * idx.r)) <
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt idx.r))).idxOf (pt (4 * idx.r - 1)) ∧
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt idx.r))).idxOf (pt (4 * idx.r - 1)) <
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt idx.r))).length := by
    have h := hFam1.2.2.1
    have hX0 : lhRayX idx.r 1 0 = idx.r := by simp [lhRayX]
    have hXL : lhRayX idx.r 1 (idx.r - 1) = 2 * idx.r - 1 := by simp [lhRayX]; wr_omega
    have hYF : lhRayY idx.r 1 (idx.r - 1) = 3 * idx.r := by simp [lhRayY]; wr_omega
    have hYL : lhRayY idx.r 1 0 = 4 * idx.r - 1 := by simp [lhRayY]
    simpa only [hX0, hXL, hYF, hYL] using h
  have hixL := hFam1_idx.1
  have hiyF := hFam1_idx.2.1
  have hiyL := hFam1_idx.2.2
  have hΩ_lt_vInv : ∀ v ∈ rc.Ω_g, v < vInv.length := fun v hv => by rw [hvInvL]; exact (hΩ_ok v hv).1
  have hpVInv' : pVInv + vInv.length < 2 ^ w := by rw [hvInvL]; exact hpVInv
  sep_step from (⟨rc.Ω_g, pt idx.r, pt (2 * idx.r - 1), pt (3 * idx.r), pt (4 * idx.r - 1), vInv⟩ :
    CropBanksInput)
  -- Identify X_sub 1 and Y_sub 1
  have hXB_eq : (cropBanksDet rc.Ω_g (pt idx.r) (pt (2 * idx.r - 1)) (pt (3 * idx.r))
      (pt (4 * idx.r - 1))).1.map (fun v => vInv.getD v 0) = cr.X_sub 1 := by
    have h := hFam1.1
    have hX0 : lhRayX idx.r 1 0 = idx.r := by simp [lhRayX]
    have hXL : lhRayX idx.r 1 (idx.r - 1) = 2 * idx.r - 1 := by simp [lhRayX]; wr_omega
    have hYF : lhRayY idx.r 1 (idx.r - 1) = 3 * idx.r := by simp [lhRayY]; wr_omega
    have hYL : lhRayY idx.r 1 0 = 4 * idx.r - 1 := by simp [lhRayY]
    simp only [hX0, hXL, hYF, hYL] at h
    rw [h]
    apply List.map_congr_left; intro v hv
    have hm := hΩ_ok v (cropBanks_mem_fst hv)
    exact hvInv_ok v hm.1 hm.2
  have hYB_eq : (cropBanksDet rc.Ω_g (pt idx.r) (pt (2 * idx.r - 1)) (pt (3 * idx.r))
      (pt (4 * idx.r - 1))).2.map (fun v => vInv.getD v 0) = cr.Y_sub 1 := by
    have h := hFam1.2.1
    have hX0 : lhRayX idx.r 1 0 = idx.r := by simp [lhRayX]
    have hXL : lhRayX idx.r 1 (idx.r - 1) = 2 * idx.r - 1 := by simp [lhRayX]; wr_omega
    have hYF : lhRayY idx.r 1 (idx.r - 1) = 3 * idx.r := by simp [lhRayY]; wr_omega
    have hYL : lhRayY idx.r 1 0 = 4 * idx.r - 1 := by simp [lhRayY]
    simp only [hX0, hXL, hYF, hYL] at h
    rw [h]
    apply List.map_congr_left; intro v hv
    have hm := hΩ_ok v (cropBanks_mem_snd hv)
    exact hvInv_ok v hm.1 hm.2
  have hLrotL : (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt idx.r))).length = rc.Ω_g.length := List.length_rotate ..
  have hXB_le : (cr.X_sub 1).length ≤ rc.Ω_g.length := by
    rw [← hXB_eq, List.length_map]; unfold cropBanksDet; dsimp only; rw [List.length_take]; wr_omega
  have hYB_le : (cr.Y_sub 1).length ≤ rc.Ω_g.length := by
    rw [← hYB_eq, List.length_map]; unfold cropBanksDet; dsimp only
    rw [List.length_take, List.length_drop]; wr_omega
  have hr1_eq : r1 = (cr.X_sub 1).length := by rw [← hXB_eq]; assumption
  subst hr1_eq
  rw [hXB_eq, hYB_eq]
  have hlenCr0_eq : lenCr0 = (idx.C ⟨idx.c + 1, hf.hr0_lt⟩).verts.length := rfl
  -- Loop: split b0 into bX0, bY0, bX1, bY1
  let bX0 := (List.range idx.r).map fun j => rc.b0.getD (lhRayX idx.r 0 j) 0
  let bY0 := (List.range idx.r).map fun j => rc.b0.getD (lhRayY idx.r 0 j) 0
  let bX1 := (List.range idx.r).map fun j => rc.b0.getD (lhRayX idx.r 1 j) 0
  let bY1 := (List.range idx.r).map fun j => rc.b0.getD (lhRayY idx.r 1 j) 0
  have hbX0L : bX0.length = idx.r := by simp [bX0]
  have hbY0L : bY0.length = idx.r := by simp [bY0]
  have hbX1L : bX1.length = idx.r := by simp [bX1]
  have hbY1L : bY1.length = idx.r := by simp [bY1]
  let pref (xs : List ℕ) (k : ℕ) := xs.take k ++ List.replicate (idx.r - k) 0
  sep_apply (show Assn.free pBX0 idx.r = Assn.list pBX0 (pref bX0 0) by simp [Assn.free, pref])
  sep_apply (show Assn.free pBY0 idx.r = Assn.list pBY0 (pref bY0 0) by simp [Assn.free, pref])
  sep_apply (show Assn.free pBX1 idx.r = Assn.list pBX1 (pref bX1 0) by simp [Assn.free, pref])
  sep_apply (show Assn.free pBY1 idx.r = Assn.list pBY1 (pref bY1 0) by simp [Assn.free, pref])
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[idx.r, rc.Ω_g.length, lenCr0, pPts, pB0, pOmG, pVInv, pEInv, pLink, pCr0V,
      pRot3, pXSubB, pYSubB, pLensB, pBX0, pBY0, pBX1, pBY1, pPcropA, pPcropB, pR0Verts, pCropLens,
      pt idx.r, pt (2 * idx.r - 1), pt (3 * idx.r), pt (4 * idx.r - 1), (cr.X_sub 1).length,
      j, st.1, st.2.1, st.2.2.1, st.2.2.2, 0, 0, 0],
     j ≤ idx.r,
     65 * (idx.r - j) + (150 * idx.r + 110 * idx.linkEnc.length + 50) +
       (200 * idx.r + 110 * idx.linkEnc.length + 50) +
       cropMapIdxSliceCost (idx.C ⟨idx.c + 1, hf.hr0_lt⟩).verts.length + 180,
     [Assn.list pPts ((List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0),
      Assn.list pB0 rc.b0, Assn.list pOmG rc.Ω_g,
      Assn.list pVInv vInv, Assn.list pEInv eInv,
      Assn.list pLink idx.linkEnc, Assn.list pCr0V Cr0.verts,
      Assn.list pRot3 (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt idx.r))),
      Assn.list pXSubB (cr.X_sub 1), Assn.free (pXSubB + (cr.X_sub 1).length) (rc.Ω_g.length - (cr.X_sub 1).length),
      Assn.list pYSubB (cr.Y_sub 1), Assn.free (pYSubB + (cr.Y_sub 1).length) (rc.Ω_g.length - (cr.Y_sub 1).length),
      Assn.list pLensB [(cr.X_sub 1).length, (cr.Y_sub 1).length],
      Assn.list pBX0 (pref bX0 j), Assn.list pBY0 (pref bY0 j),
      Assn.list pBX1 (pref bX1 j), Assn.list pBY1 (pref bY1 j),
      Assn.free pPcropA idx.linkEnc.length, Assn.free pPcropB idx.linkEnc.length,
      Assn.free pR0Verts lenCr0, Assn.free pCropLens 2]⟩) with st
  · have hj : j < idx.r := by wr_omega
    have hprefL : ∀ xs : List ℕ, xs.length = idx.r → (pref xs j).length = idx.r := fun xs hL => by
      simp [pref, hL]; wr_omega
    have hL0 := hprefL bX0 hbX0L
    have hL1 := hprefL bY0 hbY0L
    have hL2 := hprefL bX1 hbX1L
    have hL3 := hprefL bY1 hbY1L
    have he0 : bX0[j]'(by wr_omega) = rc.b0[j]'(by wr_omega) := by
      simp only [bX0, lhRayX, Fin.val_zero, Nat.zero_mul, Nat.zero_add, List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem rc.b0 0 (by wr_omega)
    have he1 : bY0[j]'(by wr_omega) = rc.b0[3 * idx.r - 1 - j]'(by wr_omega) := by
      simp only [bY0, lhRayY, Fin.val_zero, Nat.add_zero, List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem rc.b0 0 (by wr_omega)
    have he2 : bX1[j]'(by wr_omega) = rc.b0[idx.r + j]'(by wr_omega) := by
      simp only [bX1, lhRayX, Fin.val_one, Nat.one_mul, List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem rc.b0 0 (by wr_omega)
    have he3 : bY1[j]'(by wr_omega) = rc.b0[4 * idx.r - 1 - j]'(by wr_omega) := by
      simp only [bY1, lhRayY, Fin.val_one, List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem rc.b0 0 (by wr_omega)
    have hps0 : (pref bX0 j).set j (rc.b0[j]'(by wr_omega)) = pref bX0 (j + 1) :=
      list_pref_set bX0 hbX0L hj he0
    have hps1 : (pref bY0 j).set j (rc.b0[3 * idx.r - 1 - j]'(by wr_omega)) = pref bY0 (j + 1) :=
      list_pref_set bY0 hbY0L hj he1
    have hps2 : (pref bX1 j).set j (rc.b0[idx.r + j]'(by wr_omega)) = pref bX1 (j + 1) :=
      list_pref_set bX1 hbX1L hj he2
    have hps3 : (pref bY1 j).set j (rc.b0[4 * idx.r - 1 - j]'(by wr_omega)) = pref bY1 (j + 1) :=
      list_pref_set bY1 hbY1L hj he3
    sep_step; subst v0
    sep_step
    sep_step; subst v1
    sep_step
    sep_step; subst v2
    sep_step
    sep_step; subst v3
    rw [hps0, hps1, hps2]
    sep_step
  · have hprefEnd : ∀ xs : List ℕ, xs.length = idx.r → pref xs idx.r = xs := fun xs hL => by
      simp [pref, hL]
    rw [hprefEnd bX0 hbX0L, hprefEnd bY0 hbY0L, hprefEnd bX1 hbX1L, hprefEnd bY1 hbY1L]
    -- Helper facts for packCropTx calls 0 and 1
    have hL_len := hf.hL_len
    have hlink_eq : idx.linkEnc = (Transaction.mk idx.L).encode := rfl
    have hvInv_ok' : ∀ v < n, rc.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = (ascCompactList n rc.vMask_g).idxOf v := by
      rw [← hrc_kV]; exact hvInv_ok
    have heInv_ok' : ∀ e < m, rc.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = (ascCompactList m rc.eMask_g).idxOf e := by
      rw [← hrc_kE]; exact heInv_ok
    have hgetB : ∀ (φ : Fin 2) (j : ℕ), j < idx.r →
        ((List.range idx.r).map fun j => rc.b0.getD (lhRayX idx.r φ j) 0).getD j 0 =
          b0.getD (lhRayX idx.r φ j) 0 ∧
        ((List.range idx.r).map fun j => rc.b0.getD (lhRayY idx.r φ j) 0).getD j 0 =
          b0.getD (lhRayY idx.r φ j) 0 := fun φ j hj => by
      constructor <;> (rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range, hrc_b0])
    have hPC0_eq : lcCropTxDet idx.L 0 idx.r bX0 bY0 vInv eInv = cr.P_crop 0 := by
      have hagree := lhRun_vInv_agree_cropTx (s := 0) (r := idx.r) (bA := bX0) (bB := bY0)
        (Ps := idx.L) hvInv_ok' heInv_ok' (fun j hj => by
          obtain ⟨hx, hy⟩ := hgetB 0 j hj
          have h := hCropPs 0 j hj
          simp only [Fin.val_zero, Nat.zero_mul] at h
          simpa only [bX0, bY0, hx, hy] using h)
      rw [hagree, hFam0.2.2.2, hrc_vInv, hrc_eInv, ← hrc_kV, ← hrc_kE]
      simp only [lcCropTxDet, Transaction.mk.injEq, Fin.val_zero, Nat.zero_mul]
      apply List.map_congr_left; intro j hj
      rw [List.mem_range] at hj
      obtain ⟨hx, hy⟩ := hgetB 0 j hj
      have hb0x : ((List.range idx.r).map fun j => b0.getD (lhRayX idx.r 0 j) 0).getD j 0 =
          b0.getD (lhRayX idx.r 0 j) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
      have hb0y : ((List.range idx.r).map fun j => b0.getD (lhRayY idx.r 0 j) 0).getD j 0 =
          b0.getD (lhRayY idx.r 0 j) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
      dsimp only [bX0, bY0]
      rw [hx, hy, hb0x, hb0y]
    have hPC1_eq : lcCropTxDet idx.L idx.r idx.r bX1 bY1 vInv eInv = cr.P_crop 1 := by
      have hagree := lhRun_vInv_agree_cropTx (s := idx.r) (r := idx.r) (bA := bX1) (bB := bY1)
        (Ps := idx.L) hvInv_ok' heInv_ok' (fun j hj => by
          obtain ⟨hx, hy⟩ := hgetB 1 j hj
          have h := hCropPs 1 j hj
          simp only [Fin.val_one, Nat.one_mul] at h
          simpa only [bX1, bY1, hx, hy] using h)
      rw [hagree, hFam1.2.2.2, hrc_vInv, hrc_eInv, ← hrc_kV, ← hrc_kE]
      simp only [lcCropTxDet, Transaction.mk.injEq, Fin.val_one, Nat.one_mul]
      apply List.map_congr_left; intro j hj
      rw [List.mem_range] at hj
      obtain ⟨hx, hy⟩ := hgetB 1 j hj
      have hb1x : ((List.range idx.r).map fun j => b0.getD (lhRayX idx.r 1 j) 0).getD j 0 =
          b0.getD (lhRayX idx.r 1 j) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
      have hb1y : ((List.range idx.r).map fun j => b0.getD (lhRayY idx.r 1 j) 0).getD j 0 =
          b0.getD (lhRayY idx.r 1 j) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
      dsimp only [bX1, bY1]
      rw [hx, hy, hb1x, hb1y]
    have hPC0_le : (cr.P_crop 0).encode.length ≤ idx.linkEnc.length := by
      rw [← hPC0_eq, hlink_eq]
      exact lhRun_cropTx_encode_le (by wr_omega) fun j hj => by
        obtain ⟨hx, hy⟩ := hgetB 0 j hj
        have h := hCropPs 0 j hj
        simp only [Fin.val_zero, Nat.zero_mul] at h
        simpa only [bX0, bY0, hx, hy] using ⟨h.1, h.2.1⟩
    have hPC1_le : (cr.P_crop 1).encode.length ≤ idx.linkEnc.length := by
      rw [← hPC1_eq, hlink_eq]
      exact lhRun_cropTx_encode_le (by wr_omega) fun j hj => by
        obtain ⟨hx, hy⟩ := hgetB 1 j hj
        have h := hCropPs 1 j hj
        simp only [Fin.val_one, Nat.one_mul] at h
        simpa only [bX1, bY1, hx, hy] using ⟨h.1, h.2.1⟩
    have hOk0 : ∀ j < idx.r, CropPathOk (bX0.getD j 0) (bY0.getD j 0) vInv eInv
        (idx.L.getD (0 + j) ⟨[], []⟩) := fun j hj => by
      obtain ⟨hx, hy⟩ := hgetB 0 j hj
      have h := hCropPs 0 j hj
      simp only [Fin.val_zero, Nat.zero_mul] at h
      exact ⟨h.1, by dsimp only [bX0, bY0]; rw [hx, hy]; exact h.2.1,
        fun v hv => by rw [hvInvL]; exact h.2.2.1 v hv,
        fun e he => by rw [heInvL]; exact h.2.2.2.1 e he⟩
    have hOk1 : ∀ j < idx.r, CropPathOk (bX1.getD j 0) (bY1.getD j 0) vInv eInv
        (idx.L.getD (idx.r + j) ⟨[], []⟩) := fun j hj => by
      obtain ⟨hx, hy⟩ := hgetB 1 j hj
      have h := hCropPs 1 j hj
      simp only [Fin.val_one, Nat.one_mul] at h
      exact ⟨h.1, by dsimp only [bX1, bY1]; rw [hx, hy]; exact h.2.1,
        fun v hv => by rw [hvInvL]; exact h.2.2.1 v hv,
        fun e he => by rw [heInvL]; exact h.2.2.2.1 e he⟩
    -- Call 2: packCropTx for family 0
    sep_apply (lhRun_free_split pPcropA (cr.P_crop 0).encode.length idx.linkEnc.length hPC0_le)
    sep_apply (show Assn.free pPcropA (cr.P_crop 0).encode.length =
      Assn.free pPcropA (lcCropTxDet idx.L 0 idx.r bX0 bY0 vInv eInv).encode.length by rw [hPC0_eq])
    have hpEInv' : pEInv + eInv.length < 2 ^ w := by rw [heInvL]; exact hpEInv
    have hpLink' : pLink + ({ paths := idx.L } : Transaction).encode.length < 2 ^ w := hpLink
    have hpPCA' : pPcropA + (lcCropTxDet idx.L 0 idx.r bX0 bY0 vInv eInv).encode.length < 2 ^ w := by
      rw [hPC0_eq]; wr_omega
    sep_step from (⟨idx.L, 0, idx.r, bX0, bY0, vInv, eInv⟩ : PackCropTxInput)
    rw [hPC0_eq] at *
    -- Call 3: packCropTx for family 1
    sep_apply (lhRun_free_split pPcropB (cr.P_crop 1).encode.length idx.linkEnc.length hPC1_le)
    sep_apply (show Assn.free pPcropB (cr.P_crop 1).encode.length =
      Assn.free pPcropB (lcCropTxDet idx.L idx.r idx.r bX1 bY1 vInv eInv).encode.length by rw [hPC1_eq])
    have hpPCB' : pPcropB + (lcCropTxDet idx.L idx.r idx.r bX1 bY1 vInv eInv).encode.length < 2 ^ w := by
      rw [hPC1_eq]; wr_omega
    sep_step from (⟨idx.L, idx.r, idx.r, bX1, bY1, vInv, eInv⟩ : PackCropTxInput)
    rw [hPC1_eq] at *
    -- Write pCropLens
    sep_apply (show Assn.free pCropLens 2 = Assn.list pCropLens [0, 0] by simp [Assn.free, List.replicate])
    sep_step
    sep_step
    -- Call 4: mapIdxSlice on Cr0.verts through vInv
    have hCr0_lt_vInv : ∀ v ∈ (Cr0.verts.drop 0).take lenCr0, v < vInv.length := fun v hv => by
      rw [List.drop_zero, List.take_length] at hv; rw [hvInvL]; exact (hCr0_ok v hv).1
    have h0Cr0 : 0 + lenCr0 ≤ Cr0.verts.length := by wr_omega
    sep_step from (⟨Cr0.verts, 0, lenCr0, vInv⟩ : MapIdxSliceInput)
    have hr0_eq : ((Cr0.verts.drop 0).take lenCr0).map (fun v => vInv.getD v 0) =
        (lhRing idx (idx.c + 1)).verts.map (fun v => rc.vInv.getD v 0) := by
      rw [List.drop_zero, List.take_length, lhRun_vInv_agree_list hvInv_ok' hCr0_ok,
        ← hrc_kV, ← hrc_vInv]
      simp [lhRing, hf.hr0_lt]
    rw [hr0_eq]
    -- Collapse scratch atoms into Assn.block
    sep_apply (Assn.list_le_block (show (rc.Ω_g.rotate (rc.Ω_g.idxOf (pt idx.r))).length = rc.Ω_g.length by simp))
    sep_apply (Assn.list_le_block hbX0L)
    sep_apply (Assn.list_le_block hbY0L)
    sep_apply (Assn.list_le_block hbX1L)
    sep_apply (Assn.list_le_block hbY1L)
    have hCostPC0 : lcPackCropTxCost ⟨idx.L, 0, idx.r, bX0, bY0, vInv, eInv⟩ =
        150 * idx.r + 110 * idx.linkEnc.length + 50 := by
      simp [lcPackCropTxCost, hlink_eq]
    have hCostPC1 : lcPackCropTxCost ⟨idx.L, idx.r, idx.r, bX1, bY1, vInv, eInv⟩ =
        200 * idx.r + 110 * idx.linkEnc.length + 50 := by
      simp [lcPackCropTxCost, hlink_eq]; wr_omega
    have hCostMS_eq : cropMapIdxSliceCost lenCr0 =
        cropMapIdxSliceCost (idx.C ⟨idx.c + 1, hf.hr0_lt⟩).verts.length := rfl
    sep_step

/-! ## 2. `lhRunCropOuter`: Filter Outer Cells and Read Exact Flattened Lengths (Call 11) -/

@[expose] public section

/-- Input of `lhRunCropOuter`: `idx`, restriction facts, and the `side` array from
`lhRunCropPeelBand`. -/
structure LhRunCropOuterIn where
  idx : Lemma107Idx
  facts : LhRunCropFacts idx
  side : List ℕ

/-- Filter outer cells via `lcFilterOuterCells` and record
`[nOC, ops.flatten.length, ovs.flatten.length, oes.flatten.length]` at `pOCHdr`. -/
wram_def lhRunCropOuter (filterOuter : ℕ)
    (nc, pShrunk, pSideOut, pOTN, pPF, pPO, pVF, pVO, pEF, pEO,
     pOCFace, pOCNp, pOCPF, pOCPO, pOCVF, pOCVO, pOCEF, pOCEO, pOCHdr) {
  nOC := filterOuter(nc, pShrunk, pSideOut, pOTN, pPF, pPO, pVF, pVO, pEF, pEO,
    pOCFace, pOCNp, pOCPF, pOCPO, pOCVF, pOCVO, pOCEF, pOCEO)
  pfLen := mem[pOCPO + nOC]
  vfLen := mem[pOCVO + nOC]
  efLen := mem[pOCEO + nOC]
  mem[pOCHdr + 0] := nOC
  mem[pOCHdr + 1] := pfLen
  mem[pOCHdr + 2] := vfLen
  mem[pOCHdr + 3] := efLen
  return nOC
}

/-- Cost of `lhRunCropOuter`: linear in `R.cells.length` and `R.encode.length`. -/
def lhRunCropOuterCost (nc rLen : ℕ) : ℕ :=
  300 * nc + 150 * rLen + 200

/-- Specification of `lhRunCropOuter`. -/
noncomputable def lhRunCropOuterSpec (w : ℕ) : Spec LhRunCropOuterIn where
  pre := fun x args =>
    let idx := x.idx
    let rc := (letterHandleCropDet idx).ring
    let nc := idx.R.cells.length
    let rLen := idx.R.encode.length
    let FT := idx.T.map.F
    let shrunk := List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1
    let ps := idx.R.cells.map Cell.ports
    let vs := idx.R.cells.map Cell.verts
    let es := idx.R.cells.map Cell.edges
    ⨆ (pShrunk : ℕ) (pSideOut : ℕ) (pOTN : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (pOCFace : ℕ) (pOCNp : ℕ) (pOCPF : ℕ) (pOCPO : ℕ)
      (pOCVF : ℕ) (pOCVO : ℕ) (pOCEF : ℕ) (pOCEO : ℕ) (pOCHdr : ℕ),
      ⌜args = [nc, pShrunk, pSideOut, pOTN, pPF, pPO, pVF, pVO, pEF, pEO,
               pOCFace, pOCNp, pOCPF, pOCPO, pOCVF, pOCVO, pOCEF, pOCEO, pOCHdr] ∧
        x.side.length = FT ∧
        (∀ z : Fin FT, x.side.getD z.1 0 = 1 ↔ rc.sideOut_g.getD z.1 0 = 1) ∧
        pShrunk + nc < 2 ^ w ∧ pSideOut + FT < 2 ^ w ∧ pOTN + FT < 2 ^ w ∧
        pPF + rLen < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pVF + rLen < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
        pEF + rLen < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        pOCFace + nc < 2 ^ w ∧ pOCNp + nc < 2 ^ w ∧
        pOCPF + rLen < 2 ^ w ∧ pOCPO + nc + 1 < 2 ^ w ∧
        pOCVF + rLen < 2 ^ w ∧ pOCVO + nc + 1 < 2 ^ w ∧
        pOCEF + rLen < 2 ^ w ∧ pOCEO + nc + 1 < 2 ^ w ∧
        pOCHdr + 4 < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pShrunk shrunk * Assn.list pSideOut x.side *
      Assn.list pOTN (oldToNewTable idx.T.map.toMap x.side) *
      Assn.list pPF ps.flatten * Assn.free (pPF + ps.flatten.length) (rLen - ps.flatten.length) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF vs.flatten * Assn.free (pVF + vs.flatten.length) (rLen - vs.flatten.length) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF es.flatten * Assn.free (pEF + es.flatten.length) (rLen - es.flatten.length) *
      Assn.list pEO (csrListOffs es) *
      Assn.free pOCFace nc * Assn.free pOCNp nc *
      Assn.free pOCPF rLen * Assn.free pOCPO (nc + 1) *
      Assn.free pOCVF rLen * Assn.free pOCVO (nc + 1) *
      Assn.free pOCEF rLen * Assn.free pOCEO (nc + 1) * Assn.free pOCHdr 4
  post := fun x args ret =>
    let idx := x.idx
    let rc := (letterHandleCropDet idx).ring
    let nc := idx.R.cells.length
    let rLen := idx.R.encode.length
    let shrunk := List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1
    let ps := idx.R.cells.map Cell.ports
    let vs := idx.R.cells.map Cell.verts
    let es := idx.R.cells.map Cell.edges
    let O := rc.outerCells
    let ops := O.map Cell.ports
    let ovs := O.map Cell.verts
    let oes := O.map Cell.edges
    ⨆ (pShrunk : ℕ) (pSideOut : ℕ) (pOTN : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (pOCFace : ℕ) (pOCNp : ℕ) (pOCPF : ℕ) (pOCPO : ℕ)
      (pOCVF : ℕ) (pOCVO : ℕ) (pOCEF : ℕ) (pOCEO : ℕ) (pOCHdr : ℕ),
      ⌜args = [nc, pShrunk, pSideOut, pOTN, pPF, pPO, pVF, pVO, pEF, pEO,
               pOCFace, pOCNp, pOCPF, pOCPO, pOCVF, pOCVO, pOCEF, pOCEO, pOCHdr] ∧
        ret = O.length ∧ O.length ≤ nc ∧
        ops.flatten.length ≤ rLen ∧ ovs.flatten.length ≤ rLen ∧ oes.flatten.length ≤ rLen⌝ *
      Assn.list pShrunk shrunk * Assn.list pSideOut x.side *
      Assn.list pOTN (oldToNewTable idx.T.map.toMap x.side) *
      Assn.list pPF ps.flatten * Assn.free (pPF + ps.flatten.length) (rLen - ps.flatten.length) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF vs.flatten * Assn.free (pVF + vs.flatten.length) (rLen - vs.flatten.length) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF es.flatten * Assn.free (pEF + es.flatten.length) (rLen - es.flatten.length) *
      Assn.list pEO (csrListOffs es) *
      Assn.list pOCFace (O.map Cell.face) * Assn.free (pOCFace + O.length) (nc - O.length) *
      Assn.list pOCNp (O.map fun c => c.ports.length) * Assn.free (pOCNp + O.length) (nc - O.length) *
      Assn.list pOCPF ops.flatten * Assn.free (pOCPF + ops.flatten.length) (rLen - ops.flatten.length) *
      Assn.list pOCPO (csrListOffs ops) * Assn.free (pOCPO + (O.length + 1)) (nc - O.length) *
      Assn.list pOCVF ovs.flatten * Assn.free (pOCVF + ovs.flatten.length) (rLen - ovs.flatten.length) *
      Assn.list pOCVO (csrListOffs ovs) * Assn.free (pOCVO + (O.length + 1)) (nc - O.length) *
      Assn.list pOCEF oes.flatten * Assn.free (pOCEF + oes.flatten.length) (rLen - oes.flatten.length) *
      Assn.list pOCEO (csrListOffs oes) * Assn.free (pOCEO + (O.length + 1)) (nc - O.length) *
      Assn.list pOCHdr [O.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length]

end

private lemma cropOuterCellsDet_length_le (cells : List Cell) (shrunk : List ℕ) (M : Map) (side : List ℕ) :
    (cropOuterCellsDet cells shrunk M side).length ≤ cells.length := by
  unfold cropOuterCellsDet
  exact le_trans (List.length_filterMap_le _ _) (by simp)

private lemma cropOuterCellsDet_flat_le (cells : List Cell) (shrunk : List ℕ) (M : Map) (side : List ℕ) :
    ((cropOuterCellsDet cells shrunk M side).map Cell.ports).flatten.length ≤
      (cells.map Cell.ports).flatten.length ∧
    ((cropOuterCellsDet cells shrunk M side).map Cell.verts).flatten.length ≤
      (cells.map Cell.verts).flatten.length ∧
    ((cropOuterCellsDet cells shrunk M side).map Cell.edges).flatten.length ≤
      (cells.map Cell.edges).flatten.length := by
  have hgen : ∀ (f : Cell → List ℕ) (hf : f emptyCell = []) (hf_keep : ∀ c face, f { c with face := face } = f c),
      ((cropOuterCellsDet cells shrunk M side).map f).flatten.length ≤ (cells.map f).flatten.length := by
    intro f hf hf_keep
    unfold cropOuterCellsDet
    have hsum : ∀ (xs : List Cell), (xs.map f).flatten.length = (xs.map fun c => (f c).length).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons c cs ih => simp [ih]
    rw [hsum, hsum]
    have hr : (cells.map fun c => (f c).length).sum =
        ((List.range cells.length).map fun i => (f (cells.getD i emptyCell)).length).sum := by
      congr 1; apply List.ext_getElem (by simp); intro i hi _
      have hi' : i < cells.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem cells emptyCell hi']
    rw [hr]
    clear hr hsum
    generalize List.range cells.length = idxs
    dsimp only
    induction idxs with
    | nil => simp
    | cons i is ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases h : (side.getD (shrunk.getD i 0) 0 == 1) = true
      · simp only [h, ↓reduceIte, List.map_cons, List.sum_cons, hf_keep]
        exact Nat.add_le_add_left ih _
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact le_trans ih (Nat.le_add_left _ _)
  exact ⟨hgen Cell.ports rfl (fun _ _ => rfl),
    hgen Cell.verts rfl (fun _ _ => rfl),
    hgen Cell.edges rfl (fun _ _ => rfl)⟩

set_option maxHeartbeats 1200000 in
public theorem lhRunCropOuter_meets {w : ℕ} {p : Program}
    {fn filterOuter : ℕ}
    (hp : p.procs[fn]? = some (lhRunCropOuter filterOuter))
    (hFO : Meets w p filterOuter ((lcFilterOuterCellsSpec w).withCost fun x _ => lcFilterOuterCellsCost x)) :
    Meets w p fn ((lhRunCropOuterSpec w).withCost fun x _ =>
      lhRunCropOuterCost x.idx.R.cells.length x.idx.R.encode.length) := by
  sep_enter x with hSideL hSideIff hpShr hpSide hpOTN hpPF hpPO hpVF hpVO hpEF hpEO
    hpOCF hpOCNp hpOCPF hpOCPO hpOCVF hpOCVO hpOCEF hpOCEO hpOCHdr hw10
  rcases x with ⟨idx, hf, side⟩
  dsimp only [lhRunCropOuterSpec, Spec.withCost, lhRunCropOuterCost] at *
  have hrc_outer := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  generalize hrc_def : (letterHandleCropDet idx).ring = rc at *
  clear hrc_def
  let nc := idx.R.cells.length
  let rLen := idx.R.encode.length
  let FT := idx.T.map.F
  let shrunk := List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1
  let ps := idx.R.cells.map Cell.ports
  let vs := idx.R.cells.map Cell.verts
  let es := idx.R.cells.map Cell.edges
  obtain ⟨hPfl, hVfl, hEfl, _, _, _⟩ := lhRun_cells_flat_le_rend idx.R
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hShrL : shrunk.length = nc := by simp [shrunk]
  have hShrLt : ∀ u ∈ shrunk, u < FT := hf.hShrunk_lt
  -- Pack padded input arrays for lcFilterOuterCells
  sep_apply (lhRun_list_pad_split pPF ps.flatten (rLen - ps.flatten.length)).symm
  sep_apply (lhRun_list_pad_split pVF vs.flatten (rLen - vs.flatten.length)).symm
  sep_apply (lhRun_list_pad_split pEF es.flatten (rLen - es.flatten.length)).symm
  sep_step from (⟨idx.R.cells, shrunk, idx.T.map.toMap, side, rLen⟩ : FilterOuterInput)
  -- Identify cropOuterCellsDet with rc.outerCells
  have hO_eq : cropOuterCellsDet idx.R.cells shrunk idx.T.map.toMap side = rc.outerCells := by
    rw [lhRun_cropOuterCellsDet_congr idx.R.cells shrunk idx.T.map.toMap hShrLt hShrL hSideIff,
      ← hrc_outer]
  have hO_le : rc.outerCells.length ≤ nc := by
    rw [← hO_eq]; exact cropOuterCellsDet_length_le ..
  obtain ⟨hOP_le0, hOV_le0, hOE_le0⟩ := cropOuterCellsDet_flat_le idx.R.cells shrunk idx.T.map.toMap side
  rw [hO_eq] at hOP_le0 hOV_le0 hOE_le0 ⊢
  have hnOC_eq : nOC = rc.outerCells.length := by rw [← hO_eq]; assumption
  subst hnOC_eq
  have hOP_le : (rc.outerCells.map Cell.ports).flatten.length ≤ rLen := le_trans hOP_le0 hPfl
  have hOV_le : (rc.outerCells.map Cell.verts).flatten.length ≤ rLen := le_trans hOV_le0 hVfl
  have hOE_le : (rc.outerCells.map Cell.edges).flatten.length ≤ rLen := le_trans hOE_le0 hEfl
  -- Split all 8 output arrays into exact lists + free tails
  have hspF : Assn.list pOCFace (rc.outerCells.map Cell.face ++ List.replicate (nc - rc.outerCells.length) 0) =
      Assn.list pOCFace (rc.outerCells.map Cell.face) * Assn.free (pOCFace + rc.outerCells.length) (nc - rc.outerCells.length) := by
    have h := lhRun_list_pad_split pOCFace (rc.outerCells.map Cell.face) (nc - rc.outerCells.length)
    simpa only [List.length_map] using h
  have hspNp : Assn.list pOCNp ((rc.outerCells.map fun c => c.ports.length) ++ List.replicate (nc - rc.outerCells.length) 0) =
      Assn.list pOCNp (rc.outerCells.map fun c => c.ports.length) * Assn.free (pOCNp + rc.outerCells.length) (nc - rc.outerCells.length) := by
    have h := lhRun_list_pad_split pOCNp (rc.outerCells.map fun c => c.ports.length) (nc - rc.outerCells.length)
    simpa only [List.length_map] using h
  have hspPO : Assn.list pOCPO (csrListOffs (rc.outerCells.map Cell.ports) ++ List.replicate (nc - rc.outerCells.length) 0) =
      Assn.list pOCPO (csrListOffs (rc.outerCells.map Cell.ports)) * Assn.free (pOCPO + (rc.outerCells.length + 1)) (nc - rc.outerCells.length) := by
    have h := lhRun_list_pad_split pOCPO (csrListOffs (rc.outerCells.map Cell.ports)) (nc - rc.outerCells.length)
    simpa only [csrListOffs, List.length_ofFn, List.length_map] using h
  have hspVO : Assn.list pOCVO (csrListOffs (rc.outerCells.map Cell.verts) ++ List.replicate (nc - rc.outerCells.length) 0) =
      Assn.list pOCVO (csrListOffs (rc.outerCells.map Cell.verts)) * Assn.free (pOCVO + (rc.outerCells.length + 1)) (nc - rc.outerCells.length) := by
    have h := lhRun_list_pad_split pOCVO (csrListOffs (rc.outerCells.map Cell.verts)) (nc - rc.outerCells.length)
    simpa only [csrListOffs, List.length_ofFn, List.length_map] using h
  have hspEO : Assn.list pOCEO (csrListOffs (rc.outerCells.map Cell.edges) ++ List.replicate (nc - rc.outerCells.length) 0) =
      Assn.list pOCEO (csrListOffs (rc.outerCells.map Cell.edges)) * Assn.free (pOCEO + (rc.outerCells.length + 1)) (nc - rc.outerCells.length) := by
    have h := lhRun_list_pad_split pOCEO (csrListOffs (rc.outerCells.map Cell.edges)) (nc - rc.outerCells.length)
    simpa only [csrListOffs, List.length_ofFn, List.length_map] using h
  sep_apply hspF
  sep_apply hspNp
  sep_apply (lhRun_list_pad_split pOCPF (rc.outerCells.map Cell.ports).flatten (rLen - (rc.outerCells.map Cell.ports).flatten.length))
  sep_apply hspPO
  sep_apply (lhRun_list_pad_split pOCVF (rc.outerCells.map Cell.verts).flatten (rLen - (rc.outerCells.map Cell.verts).flatten.length))
  sep_apply hspVO
  sep_apply (lhRun_list_pad_split pOCEF (rc.outerCells.map Cell.edges).flatten (rLen - (rc.outerCells.map Cell.edges).flatten.length))
  sep_apply hspEO
  -- Read pfLen, vfLen, efLen from pOCPO[nOC], pOCVO[nOC], pOCEO[nOC]
  have hPOL : (csrListOffs (rc.outerCells.map Cell.ports)).length = rc.outerCells.length + 1 := by simp [csrListOffs]
  have hVOL : (csrListOffs (rc.outerCells.map Cell.verts)).length = rc.outerCells.length + 1 := by simp [csrListOffs]
  have hEOL : (csrListOffs (rc.outerCells.map Cell.edges)).length = rc.outerCells.length + 1 := by simp [csrListOffs]
  sep_step; subst pfLen
  sep_step; subst vfLen
  sep_step; subst efLen
  have hpfEq : (csrListOffs (rc.outerCells.map Cell.ports))[rc.outerCells.length]'(by wr_omega) =
      (rc.outerCells.map Cell.ports).flatten.length := by
    simp only [csrListOffs, List.getElem_ofFn, ← List.length_map (f := Cell.ports), List.take_length]
  have hvfEq : (csrListOffs (rc.outerCells.map Cell.verts))[rc.outerCells.length]'(by wr_omega) =
      (rc.outerCells.map Cell.verts).flatten.length := by
    simp only [csrListOffs, List.getElem_ofFn, ← List.length_map (f := Cell.verts), List.take_length]
  have hefEq : (csrListOffs (rc.outerCells.map Cell.edges))[rc.outerCells.length]'(by wr_omega) =
      (rc.outerCells.map Cell.edges).flatten.length := by
    simp only [csrListOffs, List.getElem_ofFn, ← List.length_map (f := Cell.edges), List.take_length]
  rw [hpfEq, hvfEq, hefEq]
  sep_apply (show Assn.free pOCHdr 4 = Assn.list pOCHdr [0, 0, 0, 0] by simp [Assn.free, List.replicate])
  sep_step
  sep_step
  sep_step
  sep_step
  -- Restore padded input arrays into exact list + free tails
  sep_apply (lhRun_list_pad_split pPF ps.flatten (rLen - ps.flatten.length))
  sep_apply (lhRun_list_pad_split pVF vs.flatten (rLen - vs.flatten.length))
  sep_apply (lhRun_list_pad_split pEF es.flatten (rLen - es.flatten.length))
  have hCostFO : lcFilterOuterCellsCost ⟨idx.R.cells, shrunk, idx.T.map.toMap, side, rLen⟩ ≤
      300 * idx.R.cells.length + 150 * idx.R.encode.length + 60 := by
    dsimp only [lcFilterOuterCellsCost]; wr_omega
  dsimp only [nc, rLen, FT] at hO_le hOP_le hOV_le hOE_le
  sep_step

end MinorDecomp
