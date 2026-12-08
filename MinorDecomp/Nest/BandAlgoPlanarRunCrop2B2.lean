/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop2A
import MinorDecomp.Wall.L131CylEmitMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 2B2: Radial Path Bounds Wrapper (`BandAlgoPlanarRunCrop2B2`)

Implements `lpCropRayWrap`: reads `pCyl, nGp, pGp, pBlk` from `I.enc`, allocates `bRay, bX0,
bY0, bGdA, bGdB`, invokes `lpCropRayBounds`, and writes `[pBRay..pBGdB, x0, xLast, yFirst,
yLast, nGp]` at `pOD + 7 .. 16`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pure Helpers -/

private lemma lpC2B2_gpairs_flatL (ps : List (ℕ × ℕ)) :
    (ps.flatMap fun x => [x.1, x.2]).length = 2 * ps.length := by
  induction ps with
  | nil => simp
  | cons _ _ ih => simp [ih]; wr_omega

private lemma lpC2B2_gd_head (I : Lemma107PlanarInput) (h : partStart I.parts 2 < I.enc.length) :
    I.enc[partStart I.parts 2]'h = I.Gd.length := by
  have hIpL : I.parts.length = 7 := (planarInputBounds I).hparts_len
  have hP2 : I.parts.getD 2 [] = (Transaction.mk I.Gd).encode := (lpCO_parts_get I).2.1
  have hGd_pos : 0 < (Transaction.mk I.Gd).encode.length := by simp [Transaction.encode]
  have h1 := encParts_drop_take I.parts (i := 2) (by wr_omega)
  rw [hP2] at h1
  rw [← List.getD_eq_getElem _ 0 h]
  have h2 : (I.enc.drop (partStart I.parts 2)).getD 0 0 = I.enc.getD (partStart I.parts 2) 0 := by
    simp [List.getD_eq_getElem?_getD]
  have h3 : ((I.enc.drop (partStart I.parts 2)).take (Transaction.mk I.Gd).encode.length).getD 0 0 =
      (I.enc.drop (partStart I.parts 2)).getD 0 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hGd_pos]
  rw [← h2, ← h3, show I.enc = encParts I.parts from rfl, h1]; rfl

private lemma lpC2B2_ray_free_split (cur K r nGp : ℕ) :
    Assn.free cur (K + 2 * r + 2 * nGp) =
      Assn.free cur K * Assn.free (cur + K) r * Assn.free (cur + K + r) r *
      Assn.free (cur + K + r + r) nGp * Assn.free (cur + K + r + r + nGp) nGp := by
  symm; repeat rw [lpCS_fstep (by wr_omega)]
  congr 1; wr_omega

private lemma lpC2B2_merge {p q : ℕ} {a b : List ℕ} (h : p + a.length = q) :
    Assn.list p a * Assn.list q b = Assn.list p (a ++ b) := by
  subst h; exact (Assn.list_append p a b).symm

/-! ## 2. Sub-Procedure `lpCropRayWrap` (1 Call: `lpCropRayBounds`) -/

@[expose] public section

/-- Index for `lpCropRayWrapSpec`: setup pointers plus `pOmMask` computed by `lpCropOmMask`. -/
structure LpCropRayWrapInput where
  I : Lemma107PlanarInput
  hg : I.c + Wall.lemma106L I.p + 1 < I.s
  hr0 : I.c + 1 < I.s
  ptS : LpCropSetupPtrs
  pOmMask : ℕ

/-- Reads `pCyl, nGp, pGp, pBlk` from `I.enc`, allocates `bRay, bX0, bY0, bGdA, bGdB` from `cur`,
runs `lpCropRayBounds`, and writes `[pBRay..pBGdB, x0, xLast, yFirst, yLast, nGp]` at `pOD + 7..16`. -/
wram_def lpCropRayWrap (rayBoundsP : ℕ) (r, inPtr, pSD, pOD, pOmMask, cur) {
  s := mem[pSD + 14]
  K := mem[pSD + 15]
  a0 := mem[inPtr + 1]
  pCyl := inPtr + a0
  a2 := mem[inPtr + 3]
  pGd := inPtr + a2
  nGp := mem[pGd]
  a3 := mem[inPtr + 4]
  pGp := inPtr + a3
  a4 := mem[inPtr + 5]
  pBlk := inPtr + a4
  pBRay := cur; cur := cur + K
  pBX0 := cur; cur := cur + r
  pBY0 := cur; cur := cur + r
  pBGdA := cur; cur := cur + nGp
  pBGdB := cur; cur := cur + nGp
  t := rayBoundsP(pCyl, s, K, pBlk, r, pGp, nGp, pOmMask, pBRay, pBX0, pBY0, pBGdA, pBGdB, pOD + 12)
  mem[pOD + 7] := pBRay
  mem[pOD + 8] := pBX0
  mem[pOD + 9] := pBY0
  mem[pOD + 10] := pBGdA
  mem[pOD + 11] := pBGdB
  mem[pOD + 16] := nGp
  return cur
}

def lpCropRayWrapSpace (I : Lemma107PlanarInput) : ℕ :=
  I.K + 2 * I.r + 2 * I.Gd.length

def lpCropRayWrapCost (E : ℕ) : ℕ := 600 * E + 500

/-- Spec of `lpCropRayWrap`. -/
def lpCropRayWrapSpec (w : ℕ) : Spec LpCropRayWrapInput where
  pre := fun x args =>
    let I := x.I
    ⨆ (inPtr : ℕ) (pOD : ℕ) (cur : ℕ),
      ⌜args = [I.r, inPtr, x.ptS.pSD, pOD, x.pOmMask, cur] ∧ I.Pre lemma107PlanarD ∧
        x.ptS.pSD + 24 < 2 ^ w ∧ inPtr + I.enc.length < 2 ^ w ∧
        pOD + 17 < 2 ^ w ∧ x.pOmMask + I.S.graph.n < 2 ^ w ∧
        cur + lpCropRayWrapSpace I < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list inPtr I.enc *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.pOmMask (planarCropDet I).omMask *
      Assn.free (pOD + 7) 10 *
      Assn.free cur (lpCropRayWrapSpace I)
  post := fun x args ret =>
    ⨆ (inPtr : ℕ) (pOD : ℕ) (cur : ℕ),
      let I := x.I
      let cr := planarCropDet I
      let bGdA := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0
      let bGdB := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0
      let pBRay := cur
      let pBX0 := pBRay + I.K
      let pBY0 := pBX0 + I.r
      let pBGdA := pBY0 + I.r
      let pBGdB := pBGdA + I.Gd.length
      ⌜args = [I.r, inPtr, x.ptS.pSD, pOD, x.pOmMask, cur] ∧ ret = cur + lpCropRayWrapSpace I ∧
        (Assn.list pBRay cr.bRay * Assn.list pBX0 cr.bX0 * Assn.list pBY0 cr.bY0 *
         Assn.list pBGdA bGdA * Assn.list pBGdB bGdB ≤
           Assn.block cur (lpCropRayWrapSpace I))⌝ *
      Assn.list inPtr I.enc *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.pOmMask cr.omMask *
      Assn.list (pOD + 7) [pBRay, pBX0, pBY0, pBGdA, pBGdB,
        cr.x0, cr.xLast, cr.yFirst, cr.yLast, I.Gd.length] *
      Assn.list pBRay cr.bRay * Assn.list pBX0 cr.bX0 * Assn.list pBY0 cr.bY0 *
      Assn.list pBGdA bGdA * Assn.list pBGdB bGdB

end

set_option maxHeartbeats 1000000 in
public theorem lpCropRayWrap_meets {w : ℕ} {prog : Program} {fn rayBoundsP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropRayWrap rayBoundsP))
    (hRay : Meets w prog rayBoundsP ((lpCropRayBoundsSpec w).withCost fun x _ =>
      lpCropRayBoundsCost x)) :
    Meets w prog fn ((lpCropRayWrapSpec w).withCost fun x _ => lpCropRayWrapCost x.I.enc.length) := by
  sep_enter ⟨I, hg, hr0, ptS, pOmMask0⟩ with hpre hpSDFit hinFit hpODFit hpOMFit hcurFit hw10
  dsimp only [lpCropRayWrapCost]
  have hb := planarInputBounds I
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set E := I.enc.length; wr_set s := I.s; wr_set K := I.K; wr_set r := I.r; wr_set nGp := I.gpairs.length
  wr_set cr := planarCropDet I
  wr_set cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P with hcyl_def
  wr_set blk : List ℕ := List.ofFn fun j : Fin (BandKind.planar.blocks * r) => (I.blk j).1
  have hgp_len : I.Gd.length = nGp := rf.hgpairs_len.symm
  have hIpL : I.parts.length = 7 := hb.hparts_len
  have hE_enc : I.enc = encParts I.parts := rfl
  obtain ⟨hP0, hP2, hP3, hP4⟩ := lpCO_parts_get I
  have hP4' : I.parts.getD 4 [] = blk := hP4
  have hCpL : cylPs.length = 9 + 3 * s + 2 * K + I.R.cells.length := lpCS_cyl_len I
  have hsp : lpCropRayWrapSpace I = K + 2 * r + 2 * nGp := by
    dsimp only [lpCropRayWrapSpace]; rw [hgp_len]
  have hcurW : cur + K + 2 * r + 2 * nGp < 2 ^ w := by rw [hsp] at hcurFit; wr_omega
  have hK_le : K ≤ E := hb.hK; have hr_le : 2 * r ≤ E := hb.hr
  have hgp_le : 2 * nGp ≤ E := hb.hgpairs
  have hE10 : 10 ≤ E := hb.hE_pos
  have homL : cr.omMask.length = I.S.graph.n := by simp [cr, planarCropDet, markListMask]
  obtain ⟨hr2, hblkL, hblk_lt, hvlt, hlast_lt, hbRay_eq, hbX0_eq, hbY0_eq, h4, hsum_rays⟩ :=
    lpCO_ray_facts I hpre rf
  have hps_le0 : partStart I.parts 0 + (encParts cylPs).length ≤ I.enc.length := by
    have h := partStart_add_le I.parts (i := 0) (by wr_omega); rw [hP0] at h; rw [hE_enc]; exact h
  have hps_le2 : partStart I.parts 2 + (Transaction.mk I.Gd).encode.length ≤ I.enc.length := by
    have h := partStart_add_le I.parts (i := 2) (by wr_omega); rw [hP2] at h; rw [hE_enc]; exact h
  have hps_le3 : partStart I.parts 3 + (I.gpairs.flatMap fun x => [x.1, x.2]).length ≤ I.enc.length := by
    have h := partStart_add_le I.parts (i := 3) (by wr_omega); rw [hP3] at h; rw [hE_enc]; exact h
  have hps_le4 : partStart I.parts 4 + blk.length ≤ I.enc.length := by
    have h := partStart_add_le I.parts (i := 4) (by wr_omega); rw [hP4] at h; rw [hE_enc]; exact h
  have hblk_fit : inPtr + partStart I.parts 4 + 2 * r < 2 ^ w := by
    have h4' : partStart I.parts 4 + 2 * I.r ≤ I.enc.length := by
      dsimp only [blk, r] at hps_le4; rw [hblkL] at hps_le4; exact hps_le4
    dsimp only [r]; wr_omega
  have hGd_pos : 0 < (Transaction.mk I.Gd).encode.length := by simp [Transaction.encode]
  have hps2_lt : partStart I.parts 2 < I.enc.length := by wr_omega
  have hgp_lt' : ∀ j < nGp, (I.gpairs.getD j (0, 0)).1 < K ∧ (I.gpairs.getD j (0, 0)).2 < K := by
    intro j hj; rw [← hgp_len] at hj; exact rf.hgpairs_lt j hj
  have hgp_flatL : (I.gpairs.flatMap fun x => [x.1, x.2]).length = 2 * nGp :=
    lpC2B2_gpairs_flatL I.gpairs
  have hpts_eq : [(cylPs.getD (9 + 2 * s + blk.getD 0 0) []).getD (cr.bRay.getD (blk.getD 0 0) 0) 0,
      (cylPs.getD (9 + 2 * s + blk.getD (r - 1) 0) []).getD (cr.bRay.getD (blk.getD (r - 1) 0) 0) 0,
      (cylPs.getD (9 + 2 * s + blk.getD r 0) []).getD (cr.bRay.getD (blk.getD r 0) 0) 0,
      (cylPs.getD (9 + 2 * s + blk.getD (2 * r - 1) 0) []).getD (cr.bRay.getD (blk.getD (2 * r - 1) 0) 0) 0] =
      [cr.x0, cr.xLast, cr.yFirst, cr.yLast] := by
    have hc0 := h4 0 (by simp)
    have hc1 := h4 (I.r - 1) (by simp)
    have hc2 := h4 I.r (by simp)
    have hc3 := h4 (2 * I.r - 1) (by simp)
    dsimp only [cylPs, s, r, blk, cr]
    rw [hc0, hc1, hc2, hc3]; rfl
  rw [← hcyl_def] at hP0 hvlt hlast_lt hbRay_eq hsum_rays
  clear h4
  clear_value cylPs
  -- Split free arenas
  dsimp only [lpCropSetupDesc]
  sep_apply (show Assn.free (pOD + 7) 10 = Assn.list (pOD + 7) [0, 0, 0, 0, 0] *
      Assn.free (pOD + 12) 4 * Assn.list (pOD + 16) [0] by
    rw [show Assn.list (pOD + 7) [0, 0, 0, 0, 0] = Assn.free (pOD + 7) 5 from rfl,
      show Assn.list (pOD + 16) [0] = Assn.free (pOD + 16) 1 from rfl,
      lpCS_fstep (by wr_omega), lpCS_fstep (by wr_omega)])
  sep_apply (show Assn.free cur (lpCropRayWrapSpace I) =
      Assn.free cur K * Assn.free (cur + K) r * Assn.free (cur + K + r) r *
      Assn.free (cur + K + r + r) nGp * Assn.free (cur + K + r + r + nGp) nGp by
    rw [hsp]; exact lpC2B2_ray_free_split cur K r nGp)
  -- Read `s, K` and `I.enc` offsets
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hs_1; subst hs_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hK_1; subst hK_1
  sep_step
  have ha0' : a0 = partStart I.parts 0 := ha0.trans (lpCO_enc_part_get I.parts (i := 0) (by wr_omega) rfl _)
  subst ha0'; clear ha0
  sep_step; subst hpCyl
  sep_step
  have ha2' : a2 = partStart I.parts 2 := ha2.trans (lpCO_enc_part_get I.parts (i := 2) (by wr_omega) rfl _)
  subst ha2'; clear ha2
  sep_step; subst hpGd
  sep_step
  have hnGp' : nGp_1 = nGp := hnGp_1.trans (by
    have hsub : inPtr + partStart I.parts 2 - inPtr = partStart I.parts 2 := by wr_omega
    rw [← hgp_len]; simpa only [hsub] using lpC2B2_gd_head I hps2_lt)
  subst hnGp'; clear hnGp_1
  sep_step
  have ha3' : a3 = partStart I.parts 3 := ha3.trans (lpCO_enc_part_get I.parts (i := 3) (by wr_omega) rfl _)
  subst ha3'; clear ha3
  sep_step; subst hpGp
  sep_step
  have ha4' : a4 = partStart I.parts 4 := ha4.trans (lpCO_enc_part_get I.parts (i := 4) (by wr_omega) rfl _)
  subst ha4'; clear ha4
  sep_step; subst hpBlk
  -- Allocate `pBRay..pBGdB`
  sep_step; sep_step
  have hc1 : cur_1 = cur + K := by wr_omega
  subst hc1; clear hcur_1
  sep_step; sep_step
  have hc2 : cur_1 = cur + K + r := by wr_omega
  subst hc2; clear hcur_1
  sep_step; sep_step
  have hc3 : cur_1 = cur + K + r + r := by wr_omega
  subst hc3; clear hcur_1
  sep_step; sep_step
  have hc4 : cur_1 = cur + K + r + r + nGp := by wr_omega
  subst hc4; clear hcur_1
  sep_step; sep_step
  have hc5 : cur_1 = cur + K + r + r + nGp + nGp := by wr_omega
  subst hc5; clear hcur_1
  subst hpBY0 hpBGdA hpBGdB
  -- Focus parts 0, 3, 4 of `I.enc` and call `lpCropRayBounds`
  wr_set s0 := partStart I.parts 0
  wr_set l0 := (encParts cylPs).length
  wr_set s3 := partStart I.parts 3
  wr_set l3 := (I.gpairs.flatMap fun x => [x.1, x.2]).length
  wr_set s4 := partStart I.parts 4
  wr_set l4 := blk.length
  wr_set t0 := I.enc.take s0
  wr_set m03 := (I.enc.drop (s0 + l0)).take (s3 - (s0 + l0))
  wr_set m34 := (I.enc.drop (s3 + l3)).take (s4 - (s3 + l3))
  wr_set t4 := I.enc.drop (s4 + l4)
  have henc_focus : Assn.list inPtr I.enc =
      Assn.list inPtr t0 *
      Assn.list (inPtr + s0) (encParts cylPs) *
      Assn.list (inPtr + s0 + l0) m03 *
      Assn.list (inPtr + s3) (I.gpairs.flatMap fun x => [x.1, x.2]) *
      Assn.list (inPtr + s3 + l3) m34 *
      Assn.list (inPtr + s4) blk *
      Assn.list (inPtr + s4 + l4) t4 := by
    simpa only [hE_enc, hP0, hP3, hP4', s0, l0, s3, l3, s4, l4, t0, m03, m34, t4] using
      lpCO_encParts_focus3 inPtr I.parts (i := 0) (j := 3) (k := 4) (by wr_omega) (by wr_omega) (by wr_omega)
  have hs03 : s0 + l0 ≤ s3 := by
    have h1 := partStart_succ I.parts (i := 0) (by wr_omega); rw [hP0] at h1
    have h2 := partStart_mono I.parts (i := 1) (j := 3) (by wr_omega)
    dsimp only [s0, l0, s3]; rw [show (0 + 1 : ℕ) = 1 from rfl] at h1; wr_omega
  have hs34 : s3 + l3 ≤ s4 := by
    have h1 := partStart_succ I.parts (i := 3) (by wr_omega); rw [hP3] at h1
    dsimp only [s3, l3, s4]; rw [show (3 + 1 : ℕ) = 4 from rfl] at h1; wr_omega
  have ht0L : t0.length = s0 := by simp [t0, s0]; wr_omega
  have hm03L : m03.length = s3 - (s0 + l0) := by simp [m03, List.length_drop]; wr_omega
  have hm34L : m34.length = s4 - (s3 + l3) := by simp [m34, List.length_drop]; wr_omega
  have henc_concat : t0 ++ encParts cylPs ++ m03 ++ (I.gpairs.flatMap fun x => [x.1, x.2]) ++
      m34 ++ blk ++ t4 = I.enc := by
    have h0 := encParts_drop_take I.parts (i := 0) (by wr_omega); rw [hP0] at h0
    have h3 := encParts_drop_take I.parts (i := 3) (by wr_omega); rw [hP3] at h3
    have h4' := encParts_drop_take I.parts (i := 4) (by wr_omega); rw [hP4'] at h4'
    have hd0 : I.enc.drop s0 = encParts cylPs ++ I.enc.drop (s0 + l0) := by
      conv_lhs => rw [← List.take_append_drop l0 (I.enc.drop s0)]
      rw [hE_enc, h0, List.drop_drop]
    have hd03 : I.enc.drop (s0 + l0) = m03 ++ I.enc.drop s3 := by
      conv_lhs => rw [← List.take_append_drop (s3 - (s0 + l0)) (I.enc.drop (s0 + l0))]
      rw [List.drop_drop, Nat.add_sub_of_le hs03]
    have hd3 : I.enc.drop s3 = (I.gpairs.flatMap fun x => [x.1, x.2]) ++ I.enc.drop (s3 + l3) := by
      conv_lhs => rw [← List.take_append_drop l3 (I.enc.drop s3)]
      rw [hE_enc, h3, List.drop_drop]
    have hd34 : I.enc.drop (s3 + l3) = m34 ++ I.enc.drop s4 := by
      conv_lhs => rw [← List.take_append_drop (s4 - (s3 + l3)) (I.enc.drop (s3 + l3))]
      rw [List.drop_drop, Nat.add_sub_of_le hs34]
    have hd4 : I.enc.drop s4 = blk ++ t4 := by
      conv_lhs => rw [← List.take_append_drop l4 (I.enc.drop s4)]
      dsimp only [t4]; rw [hE_enc, h4', List.drop_drop]
    calc t0 ++ encParts cylPs ++ m03 ++ (I.gpairs.flatMap fun x => [x.1, x.2]) ++ m34 ++ blk ++ t4
        = t0 ++ (encParts cylPs ++ (m03 ++ ((I.gpairs.flatMap fun x => [x.1, x.2]) ++
            (m34 ++ (blk ++ t4))))) := by simp only [List.append_assoc]
      _ = t0 ++ I.enc.drop s0 := by rw [← hd4, ← hd34, ← hd3, ← hd03, ← hd0]
      _ = I.enc := List.take_append_drop s0 I.enc
  sep_apply henc_focus
  sep_step from (⟨cylPs, s, K, blk, r, I.gpairs, cr.omMask⟩ : CropRayBoundsInput)
  -- Unfocus `I.enc` in 6 fast 2-atom merges
  sep_apply (lpC2B2_merge (p := inPtr) (a := t0) (b := encParts cylPs) (by wr_omega))
  sep_apply (lpC2B2_merge (p := inPtr) (a := t0 ++ encParts cylPs) (b := m03) (by simp [ht0L, l0]; wr_omega))
  sep_apply (lpC2B2_merge (p := inPtr) (a := t0 ++ encParts cylPs ++ m03)
    (b := I.gpairs.flatMap fun x => [x.1, x.2]) (by simp [ht0L, hm03L, l0]; wr_omega))
  sep_apply (lpC2B2_merge (p := inPtr) (a := t0 ++ encParts cylPs ++ m03 ++ (I.gpairs.flatMap fun x => [x.1, x.2]))
    (b := m34) (by simp [ht0L, hm03L, l0, l3]; wr_omega))
  sep_apply (lpC2B2_merge (p := inPtr) (a := t0 ++ encParts cylPs ++ m03 ++ (I.gpairs.flatMap fun x => [x.1, x.2]) ++ m34)
    (b := blk) (by simp [ht0L, hm03L, hm34L, l0, l3]; wr_omega))
  sep_apply (lpC2B2_merge (p := inPtr) (a := t0 ++ encParts cylPs ++ m03 ++ (I.gpairs.flatMap fun x => [x.1, x.2]) ++ m34 ++ blk)
    (b := t4) (by simp [ht0L, hm03L, hm34L, l0, l3, l4]; wr_omega))
  rw [henc_concat]
  rw [hbRay_eq, hbX0_eq, hbY0_eq, hpts_eq]
  -- Write descriptor words
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  wr_set pBX0 := cur + K
  wr_set pBY0 := pBX0 + r
  wr_set pBGdA := pBY0 + r
  wr_set pBGdB := pBGdA + nGp
  sep_apply (show Assn.list (pOD + 7) [cur, pBX0, pBY0, pBGdA, pBGdB] *
      Assn.list (pOD + 12) [cr.x0, cr.xLast, cr.yFirst, cr.yLast] *
      Assn.list (pOD + 16) [nGp] =
      Assn.list (pOD + 7) [cur, pBX0, pBY0, pBGdA, pBGdB,
        cr.x0, cr.xLast, cr.yFirst, cr.yLast, nGp] by
    rw [show pOD + 12 = (pOD + 7) + [cur, pBX0, pBY0, pBGdA, pBGdB].length by simp, ← Assn.list_append]
    rw [show pOD + 16 = (pOD + 7) + ([cur, pBX0, pBY0, pBGdA, pBGdB] ++
      [cr.x0, cr.xLast, cr.yFirst, cr.yLast]).length by simp, ← Assn.list_append]; rfl)
  -- Return
  refine SE.ret (v := cur + K + r + r + nGp + nGp) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropRayWrapSpec]
  wr_set bGdA := (List.range nGp).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0
  wr_set bGdB := (List.range nGp).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0
  have hRW_blk :
      Assn.list cur cr.bRay * Assn.list pBX0 cr.bX0 * Assn.list pBY0 cr.bY0 *
      Assn.list pBGdA bGdA * Assn.list pBGdB bGdB ≤
        Assn.block cur (lpCropRayWrapSpace I) := by
    have h1 : Assn.list cur cr.bRay ≤ Assn.block cur K :=
      Assn.list_le_block (by simp [cr, planarCropDet, K])
    have h2 : Assn.list pBX0 cr.bX0 ≤ Assn.block pBX0 r :=
      Assn.list_le_block (by simp [cr, planarCropDet, r])
    have h3 : Assn.list pBY0 cr.bY0 ≤ Assn.block pBY0 r :=
      Assn.list_le_block (by simp [cr, planarCropDet, r])
    have h4 : Assn.list pBGdA bGdA ≤ Assn.block pBGdA nGp := Assn.list_le_block (by simp [bGdA])
    have h5 : Assn.list pBGdB bGdB ≤ Assn.block pBGdB nGp := Assn.list_le_block (by simp [bGdB])
    rw [show lpCropRayWrapSpace I = K + r + r + nGp + nGp by wr_omega]
    exact lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' h1 h2 (by wr_omega))
      h3 (by wr_omega)) h4 (by wr_omega)) h5 (by wr_omega)
  rw [hgp_len]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of inPtr (Assn.le_iSup_of pOD (Assn.le_iSup_of cur le_rfl))) le_rfl)
  dsimp only [lpCropSetupDesc]
  sep_entail
  unfold lpCropRayBoundsCost; dsimp only [s, K, r]; wr_omega

end MinorDecomp
