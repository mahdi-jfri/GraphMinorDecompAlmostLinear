/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop3B2
import MinorDecomp.Wall.L131CylEmitMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 3C: Restricted Transactions and Cycle `r0` Vertices (`BandAlgoPlanarRunCrop3C`)

Implements `lpCropTxAndR0`: invokes `lcPackCropTx` twice to pack `cr.P_crop.encode` and
`cr.Gd_crop.encode`, and `cropMapIdxSlice` once to map `(I.C ⟨c+1, hr0⟩).verts` through `vInv`
giving `r0Verts`. Writes the 6-word descriptor `[pPcrop, pGdcrop, pR0Verts, pLen, gdLen, r0Len]`
at `hp` and returns `hp + lpCropTxAndR0Space`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pure Helpers -/

private lemma lpC3C_parts_get1 (I : Lemma107PlanarInput) :
    I.parts.getD 1 [] = (Transaction.mk I.L).encode := by
  unfold Lemma107PlanarInput.parts
  simp [List.getD_eq_getElem?_getD]

private lemma lpC3C_r0Verts_eq (I : Lemma107PlanarInput) (rf : PlanarCropRunFacts I)
    (hr0 : I.c + 1 < I.s) (vInv : List ℕ) (hvL : vInv.length = I.S.graph.n)
    (hvOk : ∀ v < I.S.graph.n, (planarCropDet I).vMask_g.getD v 0 ≠ 0 →
      vInv.getD v 0 = (planarCropDet I).keptV.idxOf v) :
    (((I.C ⟨I.c + 1, hr0⟩).verts.drop 0).take (I.C ⟨I.c + 1, hr0⟩).verts.length).map
      (fun v => vInv.getD v 0) =
    (I.C ⟨I.c + 1, hr0⟩).verts.map fun v => (planarCropDet I).vInv.getD v 0 := by
  simp only [List.drop_zero, List.take_length]
  have hcr_kV : ascCompactList I.S.graph.n (planarCropDet I).vMask_g = (planarCropDet I).keptV := by
    delta planarCropDet; dsimp (config := { zeta := false }) only
  have hcr_vInvL : (planarCropDet I).vInv.length = I.S.graph.n := by
    delta planarCropDet
    simp only [ascInvTable, List.length_map, List.length_range]
  have hcr_vInvOk : ∀ v < I.S.graph.n, (planarCropDet I).vMask_g.getD v 0 ≠ 0 →
      (planarCropDet I).vInv.getD v 0 = (ascCompactList I.S.graph.n (planarCropDet I).vMask_g).idxOf v := by
    intro v hv _
    have hvEq : (planarCropDet I).vInv =
        ascInvTable I.S.graph.n (ascCompactList I.S.graph.n (planarCropDet I).vMask_g) := by
      delta planarCropDet; dsimp (config := { zeta := false }) only
    rw [hvEq, List.getD_eq_getElem _ 0 (by simp [ascInvTable, hv])]
    simp [ascInvTable]
  have h1 := rf.hr0Verts_eq vInv 0 hvL (fun v hv hm => (hvOk v hv hm).trans (by rw [hcr_kV]))
  have h2 := rf.hr0Verts_eq (planarCropDet I).vInv 0 hcr_vInvL hcr_vInvOk
  exact h1.trans h2.symm

private lemma lpC3C_r0Verts_lt (I : Lemma107PlanarInput) (hr0 : I.c + 1 < I.s) :
    ∀ v ∈ (I.C ⟨I.c + 1, hr0⟩).verts, v < I.S.graph.n := by
  intro v hv
  exact (I.hN.grounded ⟨I.c + 1, hr0⟩).1.2.2.2.2.1 v hv

private lemma lpC3C_free_split (hp a b c : ℕ) :
    Assn.free hp (6 + a + b + c) =
      Assn.list hp [0, 0, 0, 0, 0, 0] *
      Assn.free (hp + 6) a * Assn.free (hp + 6 + a) b * Assn.free (hp + 6 + a + b) c := by
  have h6 : Assn.list hp [0, 0, 0, 0, 0, 0] = Assn.free hp 6 := rfl
  rw [h6]; symm; repeat rw [lpCS_fstep (by wr_omega)]

/-! ## 2. Sub-Procedure `lpCropTxAndR0` (3 Calls: `lcPackCropTx` × 2, `cropMapIdxSlice`) -/

@[expose] public section

/-- Index for `lpCropTxAndR0Spec`. -/
structure LpCropTxAndR0Input where
  I : Lemma107PlanarInput
  hg : I.c + Wall.lemma106L I.p + 1 < I.s
  hr0 : I.c + 1 < I.s
  ptO : LpCropOrientPtrs
  d27 : List ℕ
  pVInv : ℕ
  pEInv : ℕ
  vInv : List ℕ
  eInv : List ℕ

/-- Heap space of `lpCropTxAndR0`. -/
noncomputable def lpCropTxAndR0Space (I : Lemma107PlanarInput) (hr0 : I.c + 1 < I.s) : ℕ :=
  let cr := planarCropDet I
  6 + cr.P_crop.encode.length + cr.Gd_crop.encode.length + (I.C ⟨I.c + 1, hr0⟩).verts.length

/-- Packs `P_crop`, `Gd_crop`, and `r0Verts`, stores `[pPcrop, pGdcrop, pR0Verts, pLen, gdLen,
r0Len]` at `hp + 0..5`, and returns `hp + lpCropTxAndR0Space`. -/
wram_def lpCropTxAndR0 (packTxP mapSliceP : ℕ) (r, c, inPtr, pOD, pCD, hp) {
  a0 := mem[inPtr + 1]
  pCyl := inPtr + a0
  a1 := mem[inPtr + 2]
  pL := inPtr + a1
  a2 := mem[inPtr + 3]
  pGd := inPtr + a2
  pBX0 := mem[pOD + 8]
  pBY0 := mem[pOD + 9]
  pBGdA := mem[pOD + 10]
  pBGdB := mem[pOD + 11]
  nGp := mem[pOD + 16]
  pVInv := mem[pCD + 9]
  pEInv := mem[pCD + 10]
  pPcrop := hp + 6
  pLen := packTxP(pL, 0, r, pBX0, pBY0, pVInv, pEInv, pPcrop)
  pGdcrop := pPcrop + pLen
  gdLen := packTxP(pGd, 0, nGp, pBGdA, pBGdB, pVInv, pEInv, pGdcrop)
  pR0 := pGdcrop + gdLen
  idx := 9 + c + 1
  aR0 := mem[pCyl + idx + 1]
  aR0N := mem[pCyl + idx + 2]
  pCr0V := pCyl + aR0
  r0Len := aR0N - aR0
  t := mapSliceP(pCr0V, 0, r0Len, pVInv, pR0)
  retCur := pR0 + r0Len
  mem[hp] := pPcrop
  mem[hp + 1] := pGdcrop
  mem[hp + 2] := pR0
  mem[hp + 3] := pLen
  mem[hp + 4] := gdLen
  mem[hp + 5] := r0Len
  return retCur
}

def lpCropTxAndR0Cost (E : ℕ) : ℕ := 600 * E + 600

/-- Spec of `lpCropTxAndR0`. -/
def lpCropTxAndR0Spec (w : ℕ) : Spec LpCropTxAndR0Input where
  pre := fun x args =>
    let I := x.I
    let E := I.enc.length
    let cr := planarCropDet I
    let bGdA := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0
    let bGdB := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0
    ⨆ (inPtr : ℕ) (pCD : ℕ) (hp : ℕ),
      ⌜args = [I.r, I.c, inPtr, x.ptO.pOD, pCD, hp] ∧ I.Pre lemma107PlanarD ∧
        x.d27.length = 27 ∧ x.d27.getD 9 0 = x.pVInv ∧ x.d27.getD 10 0 = x.pEInv ∧
        x.vInv.length = I.S.graph.n ∧ x.eInv.length = I.S.graph.m ∧
        (∀ v < I.S.graph.n, cr.vMask_g.getD v 0 ≠ 0 → x.vInv.getD v 0 = cr.keptV.idxOf v) ∧
        (∀ e < I.S.graph.m, cr.eMask_g.getD e 0 ≠ 0 → x.eInv.getD e 0 = cr.keptE.idxOf e) ∧
        inPtr + E < 2 ^ w ∧ x.ptO.pOD + 17 < 2 ^ w ∧
        x.ptO.pBX0 + I.r < 2 ^ w ∧ x.ptO.pBY0 + I.r < 2 ^ w ∧
        x.ptO.pBGdA + I.Gd.length < 2 ^ w ∧ x.ptO.pBGdB + I.Gd.length < 2 ^ w ∧
        pCD + 27 < 2 ^ w ∧ x.pVInv + I.S.graph.n < 2 ^ w ∧ x.pEInv + I.S.graph.m < 2 ^ w ∧
        hp + lpCropTxAndR0Space I x.hr0 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list inPtr I.enc *
      Assn.list x.ptO.pOD (lpCropOrientDesc I x.ptO) *
      Assn.list x.ptO.pBX0 cr.bX0 *
      Assn.list x.ptO.pBY0 cr.bY0 *
      Assn.list x.ptO.pBGdA bGdA *
      Assn.list x.ptO.pBGdB bGdB *
      Assn.list pCD x.d27 *
      Assn.list x.pVInv x.vInv *
      Assn.list x.pEInv x.eInv *
      Assn.free hp (lpCropTxAndR0Space I x.hr0)
  post := fun x args ret =>
    let I := x.I
    let cr := planarCropDet I
    let bGdA := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0
    let bGdB := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0
    let r0Verts := (I.C ⟨I.c + 1, x.hr0⟩).verts.map fun v => cr.vInv.getD v 0
    ⨆ (inPtr : ℕ) (pCD : ℕ) (hp : ℕ),
      let pPcrop := hp + 6
      let pGdcrop := pPcrop + cr.P_crop.encode.length
      let pR0 := pGdcrop + cr.Gd_crop.encode.length
      ⌜args = [I.r, I.c, inPtr, x.ptO.pOD, pCD, hp] ∧ ret = hp + lpCropTxAndR0Space I x.hr0 ∧
        (Assn.list hp [pPcrop, pGdcrop, pR0, cr.P_crop.encode.length, cr.Gd_crop.encode.length,
            (I.C ⟨I.c + 1, x.hr0⟩).verts.length] *
         Assn.list pPcrop cr.P_crop.encode *
         Assn.list pGdcrop cr.Gd_crop.encode *
         Assn.list pR0 r0Verts ≤ Assn.block hp (lpCropTxAndR0Space I x.hr0))⌝ *
      Assn.list inPtr I.enc *
      Assn.list x.ptO.pOD (lpCropOrientDesc I x.ptO) *
      Assn.list x.ptO.pBX0 cr.bX0 *
      Assn.list x.ptO.pBY0 cr.bY0 *
      Assn.list x.ptO.pBGdA bGdA *
      Assn.list x.ptO.pBGdB bGdB *
      Assn.list pCD x.d27 *
      Assn.list x.pVInv x.vInv *
      Assn.list x.pEInv x.eInv *
      Assn.list hp [pPcrop, pGdcrop, pR0, cr.P_crop.encode.length, cr.Gd_crop.encode.length,
        (I.C ⟨I.c + 1, x.hr0⟩).verts.length] *
      Assn.list pPcrop cr.P_crop.encode *
      Assn.list pGdcrop cr.Gd_crop.encode *
      Assn.list pR0 r0Verts

end

set_option maxHeartbeats 1200000 in
public theorem lpCropTxAndR0_meets {w : ℕ} {prog : Program} {fn packTxP mapSliceP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropTxAndR0 packTxP mapSliceP))
    (hPack : Meets w prog packTxP ((lcPackCropTxSpec w).withCost fun x _ => lcPackCropTxCost x))
    (hMap : Meets w prog mapSliceP ((cropMapIdxSliceSpec w).withCost fun x _ =>
      cropMapIdxSliceCost x.len)) :
    Meets w prog fn ((lpCropTxAndR0Spec w).withCost fun x _ => lpCropTxAndR0Cost x.I.enc.length) := by
  sep_enter ⟨I, hg, hr0, ptO, d27, pVI0, pEI0, vInv, eInv⟩ with
    hpre hd27L hd9 hd10 hvL heL hvOk heOk hinFit hpOD hpBX hpBY hpBA hpBB hpCD hpVI hpEI hhpFit hw2
  dsimp only [lpCropTxAndR0Cost]
  have hb := planarInputBounds I
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set E := I.enc.length; wr_set r := I.r; wr_set nGp := I.Gd.length
  wr_set cr := planarCropDet I with hcr_def
  wr_set cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P with hcyl_def
  wr_set Cr0V := (I.C ⟨I.c + 1, hr0⟩).verts with hCr0_def
  wr_set bGdA := (List.range nGp).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0 with hbA_def
  wr_set bGdB := (List.range nGp).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0 with hbB_def
  have hE10 : 10 ≤ E := hb.hE_pos
  have hr_le : 2 * r ≤ E := hb.hr
  have hgp_le : 2 * nGp ≤ E := by dsimp only [nGp]; rw [← rf.hgpairs_len]; exact hb.hgpairs
  have hL_enc_le : (Transaction.mk I.L).encode.length ≤ E := hb.hL_enc
  have hGd_enc_le : (Transaction.mk I.Gd).encode.length ≤ E := hb.hGd_enc
  have hCr0_le : Cr0V.length ≤ E := hb.hring_v ⟨I.c + 1, hr0⟩
  have hIpL : I.parts.length = 7 := hb.hparts_len
  have hE_enc : I.enc = encParts I.parts := rfl
  have hP0 : I.parts.getD 0 [] = encParts cylPs := by rw [hcyl_def]; exact (lpCO_parts_get I).1
  have hP1 : I.parts.getD 1 [] = (Transaction.mk I.L).encode := lpC3C_parts_get1 I
  have hP2 : I.parts.getD 2 [] = (Transaction.mk I.Gd).encode := (lpCO_parts_get I).2.1
  have hCpL : cylPs.length = 9 + 3 * I.s + 2 * I.K + I.R.cells.length := lpCS_cyl_len I
  have hCpE_ge : cylPs.length + 2 ≤ (encParts cylPs).length := by
    have := encParts_length cylPs; wr_omega
  have hCR0_v : cylPs.getD (9 + (I.c + 1)) [] = Cr0V := by
    simpa [cylPs, Cr0V] using cylParts_getD_ringVerts I.T I.hR I.arcChoice I.hN I.P ⟨I.c + 1, hr0⟩
  have hps0_le : partStart I.parts 0 + (encParts cylPs).length ≤ E := by
    have h := partStart_add_le I.parts (i := 0) (by wr_omega); rw [hP0] at h; dsimp only [E]; rw [hE_enc]; exact h
  have hps1_le : partStart I.parts 1 + (Transaction.mk I.L).encode.length ≤ E := by
    have h := partStart_add_le I.parts (i := 1) (by wr_omega); rw [hP1] at h; dsimp only [E]; rw [hE_enc]; exact h
  have hps2_le : partStart I.parts 2 + (Transaction.mk I.Gd).encode.length ≤ E := by
    have h := partStart_add_le I.parts (i := 2) (by wr_omega); rw [hP2] at h; dsimp only [E]; rw [hE_enc]; exact h
  have hpsR_le : partStart cylPs (9 + (I.c + 1)) + Cr0V.length ≤ (encParts cylPs).length := by
    have h := partStart_add_le cylPs (i := 9 + (I.c + 1)) (by wr_omega); rw [hCR0_v] at h; exact h
  have hpsR_succ : partStart cylPs (9 + (I.c + 1) + 1) = partStart cylPs (9 + (I.c + 1)) + Cr0V.length := by
    have h := partStart_succ cylPs (i := 9 + (I.c + 1)) (by wr_omega); rw [hCR0_v] at h; exact h
  have hcr_kV : ascCompactList I.S.graph.n cr.vMask_g = cr.keptV := by
    dsimp only [cr]; delta planarCropDet; dsimp (config := { zeta := false }) only
  have hcr_kE : ascCompactList I.S.graph.m cr.eMask_g = cr.keptE := by
    dsimp only [cr]; delta planarCropDet; dsimp (config := { zeta := false }) only
  have hP_eq : lcCropTxDet I.L 0 r cr.bX0 cr.bY0 vInv eInv = cr.P_crop :=
    rf.hP_crop_eq vInv eInv hvL heL (fun v hv hm => (hvOk v hv hm).trans (by rw [hcr_kV]))
      (fun e he hm => (heOk e he hm).trans (by rw [hcr_kE]))
  have hGd_eq : lcCropTxDet I.Gd 0 nGp bGdA bGdB vInv eInv = cr.Gd_crop :=
    rf.hGd_crop_eq vInv eInv hvL heL (fun v hv hm => (hvOk v hv hm).trans (by rw [hcr_kV]))
      (fun e he hm => (heOk e he hm).trans (by rw [hcr_kE]))
  have hL_len : r ≤ I.L.length := rf.hL_len
  have hbX0L : cr.bX0.length = r := by
    dsimp only [cr, r]; delta planarCropDet; simp only [List.length_map, List.length_range]
  have hbY0L : cr.bY0.length = r := by
    dsimp only [cr, r]; delta planarCropDet; simp only [List.length_map, List.length_range]
  have hbAL : bGdA.length = nGp := by simp [bGdA]
  have hbBL : bGdB.length = nGp := by simp [bGdB]
  have hL_ok : ∀ j < r, CropPathOk (cr.bX0.getD j 0) (cr.bY0.getD j 0) vInv eInv (I.L.getD (0 + j) ⟨[], []⟩) := by
    intro j hj; simpa using rf.hL_cropOk vInv eInv hvL heL j hj
  have hGd_ok : ∀ j < nGp, CropPathOk (bGdA.getD j 0) (bGdB.getD j 0) vInv eInv (I.Gd.getD (0 + j) ⟨[], []⟩) := by
    intro j hj
    have hA : bGdA.getD j 0 = cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0 := by
      rw [List.getD_eq_getElem _ 0 (by wr_omega)]; simp [bGdA]
    have hB : bGdB.getD j 0 = cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0 := by
      rw [List.getD_eq_getElem _ 0 (by wr_omega)]; simp [bGdB]
    rw [Nat.zero_add, hA, hB]; exact rf.hGd_cropOk vInv eInv hvL heL j hj
  have hr0_eq := lpC3C_r0Verts_eq I rf hr0 vInv hvL hvOk
  have hr0_lt : ∀ v ∈ (Cr0V.drop 0).take Cr0V.length, v < vInv.length := fun v hv => by
    rw [hvL]; exact lpC3C_r0Verts_lt I hr0 v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  have hsp : lpCropTxAndR0Space I hr0 =
      6 + cr.P_crop.encode.length + cr.Gd_crop.encode.length + Cr0V.length := rfl
  have hhpW : hp_1 + 6 + cr.P_crop.encode.length + cr.Gd_crop.encode.length + Cr0V.length < 2 ^ w := by
    rw [hsp] at hhpFit; wr_omega
  have hP_fit : hp_1 + 6 + (lcCropTxDet I.L 0 r cr.bX0 cr.bY0 vInv eInv).encode.length < 2 ^ w := by
    rw [hP_eq]; wr_omega
  have hGd_fit : hp_1 + 6 + cr.P_crop.encode.length +
      (lcCropTxDet I.Gd 0 nGp bGdA bGdB vInv eInv).encode.length < 2 ^ w := by
    rw [hGd_eq]; wr_omega
  have hd9' : d27[9]'(by wr_omega) = pVI0 := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd9
  have hd10' : d27[10]'(by wr_omega) = pEI0 := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd10
  -- Freeze heavy terms
  dsimp only [lpCropOrientDesc]
  rw [← hcr_def, ← hCr0_def] at hr0_eq
  rw [← hcr_def]
  clear_value cr cylPs Cr0V bGdA bGdB
  -- Split `Assn.free hp_1`
  sep_apply (show Assn.free hp_1 (lpCropTxAndR0Space I hr0) =
      Assn.list hp_1 [0, 0, 0, 0, 0, 0] *
      Assn.free (hp_1 + 6) cr.P_crop.encode.length *
      Assn.free (hp_1 + 6 + cr.P_crop.encode.length) cr.Gd_crop.encode.length *
      Assn.free (hp_1 + 6 + cr.P_crop.encode.length + cr.Gd_crop.encode.length) Cr0V.length by
    rw [hsp]; exact lpC3C_free_split hp_1 _ _ _)
  -- Read offsets from `I.enc`, `pOD`, `pCD`
  sep_step; have ha0' : a0 = partStart I.parts 0 := ha0.trans (lpCO_enc_part_get I.parts (i := 0) (by wr_omega) rfl _)
  subst ha0'; clear ha0
  sep_step; subst hpCyl
  sep_step; have ha1' : a1 = partStart I.parts 1 := ha1.trans (lpCO_enc_part_get I.parts (i := 1) (by wr_omega) rfl _)
  subst ha1'; clear ha1
  sep_step; subst hpL
  sep_step; have ha2' : a2 = partStart I.parts 2 := ha2.trans (lpCO_enc_part_get I.parts (i := 2) (by wr_omega) rfl _)
  subst ha2'; clear ha2
  sep_step; subst hpGd
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpBX0; subst hpBX0
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpBY0; subst hpBY0
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpBGdA; subst hpBGdA
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpBGdB; subst hpBGdB
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnGp_1; subst hnGp_1
  sep_step; rw [hd9']
  sep_step; rw [hd10']
  sep_step
  -- Call 1: `P_crop` (focus part 1 of `I.enc`)
  sep_apply (show Assn.list inPtr I.enc =
      Assn.list inPtr (I.enc.take (partStart I.parts 1)) *
      Assn.list (inPtr + partStart I.parts 1) (Transaction.mk I.L).encode *
      Assn.list (inPtr + partStart I.parts 1 + (Transaction.mk I.L).encode.length)
        (I.enc.drop (partStart I.parts 1 + (Transaction.mk I.L).encode.length)) by
    simpa only [hE_enc, hP1] using lp_encParts_focus inPtr I.parts (i := 1) (by wr_omega))
  sep_apply (show Assn.free (hp_1 + 6) cr.P_crop.encode.length =
      Assn.free (hp_1 + 6) (lcCropTxDet I.L 0 r cr.bX0 cr.bY0 vInv eInv).encode.length by rw [hP_eq])
  sep_step from (⟨I.L, 0, r, cr.bX0, cr.bY0, vInv, eInv⟩ : PackCropTxInput)
  rw [hP_eq]
  sep_apply (show Assn.list inPtr (I.enc.take (partStart I.parts 1)) *
      Assn.list (inPtr + partStart I.parts 1) (Transaction.mk I.L).encode *
      Assn.list (inPtr + partStart I.parts 1 + (Transaction.mk I.L).encode.length)
        (I.enc.drop (partStart I.parts 1 + (Transaction.mk I.L).encode.length)) =
      Assn.list inPtr I.enc by
    simpa only [hE_enc, hP1] using (lp_encParts_focus inPtr I.parts (i := 1) (by wr_omega)).symm)
  -- Call 2: `Gd_crop` (focus part 2 of `I.enc`)
  sep_step; have hpGd_eq : pGdcrop = hp_1 + 6 + cr.P_crop.encode.length := by rw [hP_eq] at hpLen; wr_omega
  subst hpGd_eq; clear hpGdcrop
  sep_apply (show Assn.list inPtr I.enc =
      Assn.list inPtr (I.enc.take (partStart I.parts 2)) *
      Assn.list (inPtr + partStart I.parts 2) (Transaction.mk I.Gd).encode *
      Assn.list (inPtr + partStart I.parts 2 + (Transaction.mk I.Gd).encode.length)
        (I.enc.drop (partStart I.parts 2 + (Transaction.mk I.Gd).encode.length)) by
    simpa only [hE_enc, hP2] using lp_encParts_focus inPtr I.parts (i := 2) (by wr_omega))
  sep_apply (show Assn.free (hp_1 + 6 + cr.P_crop.encode.length) cr.Gd_crop.encode.length =
      Assn.free (hp_1 + 6 + cr.P_crop.encode.length)
        (lcCropTxDet I.Gd 0 nGp bGdA bGdB vInv eInv).encode.length by rw [hGd_eq])
  sep_step from (⟨I.Gd, 0, nGp, bGdA, bGdB, vInv, eInv⟩ : PackCropTxInput)
  rw [hGd_eq]
  sep_apply (show Assn.list inPtr (I.enc.take (partStart I.parts 2)) *
      Assn.list (inPtr + partStart I.parts 2) (Transaction.mk I.Gd).encode *
      Assn.list (inPtr + partStart I.parts 2 + (Transaction.mk I.Gd).encode.length)
        (I.enc.drop (partStart I.parts 2 + (Transaction.mk I.Gd).encode.length)) =
      Assn.list inPtr I.enc by
    simpa only [hE_enc, hP2] using (lp_encParts_focus inPtr I.parts (i := 2) (by wr_omega)).symm)
  -- Call 3: `r0Verts` (focus part 0 -> `9 + (c + 1)`)
  sep_step; have hpR0_eq : pR0 = hp_1 + 6 + cr.P_crop.encode.length + cr.Gd_crop.encode.length := by
    rw [hP_eq] at hpLen; rw [hGd_eq] at hgdLen; wr_omega
  subst hpR0_eq; clear hpR0
  wr_set pCyl0 := inPtr + partStart I.parts 0
  sep_apply (show Assn.list inPtr I.enc =
      Assn.list inPtr (I.enc.take (partStart I.parts 0)) *
      Assn.list pCyl0 (encParts cylPs) *
      Assn.list (pCyl0 + (encParts cylPs).length)
        (I.enc.drop (partStart I.parts 0 + (encParts cylPs).length)) by
    simpa only [hE_enc, hP0, pCyl0] using lp_encParts_focus inPtr I.parts (i := 0) (by wr_omega))
  sep_step
  have hidx_eq : idx = 9 + (I.c + 1) := by wr_omega
  subst hidx_eq; clear hidx
  sep_step
  have haR0' : aR0 = partStart cylPs (9 + (I.c + 1)) :=
    haR0.trans (lpCO_enc_part_get cylPs (i := 9 + (I.c + 1)) (by wr_omega) (by wr_omega) _)
  subst haR0'; clear haR0
  sep_step
  have haR0N' : aR0N = partStart cylPs (9 + (I.c + 1) + 1) :=
    haR0N.trans (lpCO_enc_part_get cylPs (i := 9 + (I.c + 1) + 1) (by wr_omega) (by wr_omega) _)
  subst haR0N'; clear haR0N
  sep_step; subst hpCr0V
  sep_step
  have hr0L' : r0Len = Cr0V.length := by wr_omega
  subst hr0L'; clear hr0Len
  wr_set sR := partStart cylPs (9 + (I.c + 1))
  sep_apply (show Assn.list pCyl0 (encParts cylPs) =
      Assn.list pCyl0 ((encParts cylPs).take sR) *
      Assn.list (pCyl0 + sR) Cr0V *
      Assn.list (pCyl0 + sR + Cr0V.length) ((encParts cylPs).drop (sR + Cr0V.length)) by
    simpa only [hCR0_v, sR] using lp_encParts_focus pCyl0 cylPs (i := 9 + (I.c + 1)) (by wr_omega))
  sep_step from (⟨Cr0V, 0, Cr0V.length, vInv⟩ : MapIdxSliceInput)
  rw [hr0_eq]
  sep_apply (show Assn.list pCyl0 ((encParts cylPs).take sR) *
      Assn.list (pCyl0 + sR) Cr0V *
      Assn.list (pCyl0 + sR + Cr0V.length) ((encParts cylPs).drop (sR + Cr0V.length)) =
      Assn.list pCyl0 (encParts cylPs) by
    simpa only [hCR0_v, sR] using (lp_encParts_focus pCyl0 cylPs (i := 9 + (I.c + 1)) (by wr_omega)).symm)
  sep_apply (show Assn.list inPtr (I.enc.take (partStart I.parts 0)) *
      Assn.list pCyl0 (encParts cylPs) *
      Assn.list (pCyl0 + (encParts cylPs).length)
        (I.enc.drop (partStart I.parts 0 + (encParts cylPs).length)) =
      Assn.list inPtr I.enc by
    simpa only [hE_enc, hP0, pCyl0] using (lp_encParts_focus inPtr I.parts (i := 0) (by wr_omega)).symm)
  sep_step
  have hret_eq : retCur = hp_1 + 6 + cr.P_crop.encode.length + cr.Gd_crop.encode.length + Cr0V.length := by wr_omega
  subst hret_eq; clear hretCur
  -- Store 6 descriptor words at `hp_1 + 0..5`
  have hpLen' : pLen = cr.P_crop.encode.length := by rw [hP_eq] at hpLen; exact hpLen
  have hgdLen' : gdLen = cr.Gd_crop.encode.length := by rw [hGd_eq] at hgdLen; exact hgdLen
  subst hpLen' hgdLen'; clear hpLen hgdLen
  sep_step; dsimp only [List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  -- Block witness
  wr_set pPc := hp_1 + 6
  wr_set pGc := pPc + cr.P_crop.encode.length
  wr_set pR0 := pGc + cr.Gd_crop.encode.length
  have hT_blk : Assn.list hp_1 [pPc, pGc, pR0, cr.P_crop.encode.length, cr.Gd_crop.encode.length,
        Cr0V.length] *
      Assn.list pPc cr.P_crop.encode * Assn.list pGc cr.Gd_crop.encode *
      Assn.list pR0 (Cr0V.map fun v => cr.vInv.getD v 0) ≤
      Assn.block hp_1 (lpCropTxAndR0Space I hr0) := by
    have b0 : Assn.list hp_1 [pPc, pGc, pR0, cr.P_crop.encode.length, cr.Gd_crop.encode.length,
        Cr0V.length] ≤ Assn.block hp_1 6 := Assn.list_le_block rfl
    have b1 : Assn.list pPc cr.P_crop.encode ≤ Assn.block pPc cr.P_crop.encode.length :=
      Assn.list_le_block rfl
    have b2 : Assn.list pGc cr.Gd_crop.encode ≤ Assn.block pGc cr.Gd_crop.encode.length :=
      Assn.list_le_block rfl
    have b3 : Assn.list pR0 (Cr0V.map fun v => cr.vInv.getD v 0) ≤ Assn.block pR0 Cr0V.length :=
      Assn.list_le_block (by simp)
    rw [hsp]
    exact lpCS_bstep' (lpCS_bstep' (lpCS_bstep' b0 b1 (by wr_omega)) b2 (by wr_omega)) b3 (by wr_omega)
  refine SE.ret (v := hp_1 + 6 + cr.P_crop.encode.length + cr.Gd_crop.encode.length + Cr0V.length)
    (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropTxAndR0Spec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of inPtr (Assn.le_iSup_of pCD (Assn.le_iSup_of hp_1 le_rfl))) le_rfl)
  dsimp only [lpCropOrientDesc]
  rw [← hcr_def, ← hCr0_def, ← hbA_def, ← hbB_def]
  sep_entail
  all_goals
    try dsimp only [lcPackCropTxCost, cropMapIdxSliceCost]
    try wr_omega

end MinorDecomp
