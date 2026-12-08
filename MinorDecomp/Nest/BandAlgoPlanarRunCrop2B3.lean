/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop2A
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 2B3: Orientation Alignment Wrapper (`BandAlgoPlanarRunCrop2B3`)

Implements `lpCropAlignB`: reads `pT0, pT2, pLbN, pRawG, lenFg` from `pSD` and `pSideG, x0, xL,
yF, pOmRaw` from `pOD`, allocates `pRot, pD, pGamG, pOmG` (`4 * lenFg` words), invokes
`lcOrientAlign`, and stores `pGamG, pOmG` at `pOD + 5 .. 6`, completing the 17-word
`lpCropOrientDesc`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Index for `lpCropAlignBSpec`. -/
structure LpCropAlignBInput where
  I : Lemma107PlanarInput
  hg : I.c + Wall.lemma106L I.p + 1 < I.s
  hr0 : I.c + 1 < I.s
  ptS : LpCropSetupPtrs
  pOnCg : ℕ
  pSideG : ℕ
  pOnCr0 : ℕ
  pSideR0 : ℕ
  pOmR0 : ℕ
  pBRay : ℕ
  pBX0 : ℕ
  pBY0 : ℕ
  pBGdA : ℕ
  pBGdB : ℕ
  pOmRaw : ℕ

/-- Runs `lcOrientAlign` on `F_g` and writes `pGamG, pOmG` into `pOD + 5..6`. -/
wram_def lpCropAlignB (orientAlignP : ℕ) (pSD, pOD, cur) {
  pT0 := mem[pSD]
  pT2 := mem[pSD + 2]
  pLbN := mem[pSD + 4]
  pRawG := mem[pSD + 12]
  lenFg := mem[pSD + 22]
  pSideG := mem[pOD + 1]
  x0 := mem[pOD + 12]
  xL := mem[pOD + 13]
  yF := mem[pOD + 14]
  pOmRaw := mem[pOD + 17]
  pRot := cur; cur := cur + lenFg
  pD := cur; cur := cur + lenFg
  pGamG := cur; cur := cur + lenFg
  pOmG := cur; cur := cur + lenFg
  t := orientAlignP(pT0, pT2, pLbN, pRawG, lenFg, pOmRaw, lenFg, x0, xL, yF, pSideG, pRot, pD, pGamG, pOmG)
  mem[pOD + 5] := pGamG
  mem[pOD + 6] := pOmG
  return cur
}

noncomputable def lpCropAlignBSpace (x : LpCropAlignBInput) : ℕ :=
  4 * (x.I.T.fullTrace x.I.hR (x.I.hN.grounded ⟨x.I.c + Wall.lemma106L x.I.p + 1, x.hg⟩)
    (x.I.hN.avoids_center ⟨x.I.c + Wall.lemma106L x.I.p + 1, x.hg⟩)).length

def lpCropAlignBCost (E : ℕ) : ℕ := 800 * E + 500

/-- Spec of `lpCropAlignB`. -/
def lpCropAlignBSpec (w : ℕ) : Spec LpCropAlignBInput where
  pre := fun x args =>
    let I := x.I
    let F := I.T.map.F
    let cr := planarCropDet I
    let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
    let Ωraw := Fg.map fun z => I.T.map.labN z.1 - 1
    ⨆ (pOD : ℕ) (cur : ℕ),
      ⌜args = [x.ptS.pSD, pOD, cur] ∧ I.Pre lemma107PlanarD ∧
        x.ptS.pSD + 24 < 2 ^ w ∧ x.ptS.pT0 + F < 2 ^ w ∧ x.ptS.pT2 + F < 2 ^ w ∧
        x.ptS.pLbN + F < 2 ^ w ∧ x.ptS.pRawG + Fg.length < 2 ^ w ∧ pOD + 18 < 2 ^ w ∧
        x.pSideG + F < 2 ^ w ∧ x.pOmRaw + Fg.length < 2 ^ w ∧
        cur + lpCropAlignBSpace x < 2 ^ w ∧ 2 * Fg.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.ptS.pT0 (mapT0Table I.T.map.toMap) *
      Assn.list x.ptS.pT2 (mapT2Table I.T.map.toMap) *
      Assn.list x.ptS.pLbN (tab F I.T.map.labN) *
      Assn.list x.ptS.pRawG (Fg.map Fin.val) *
      Assn.list pOD [x.pOnCg, x.pSideG, x.pOnCr0, x.pSideR0, x.pOmR0] *
      Assn.free (pOD + 5) 2 *
      Assn.list (pOD + 7) [x.pBRay, x.pBX0, x.pBY0, x.pBGdA, x.pBGdB,
        cr.x0, cr.xLast, cr.yFirst, cr.yLast, I.Gd.length] *
      Assn.list (pOD + 17) [x.pOmRaw] *
      Assn.list x.pSideG cr.sideIn_g *
      Assn.list x.pOmRaw Ωraw *
      Assn.free cur (lpCropAlignBSpace x)
  post := fun x args ret =>
    ⨆ (pOD : ℕ) (cur : ℕ) (QA : Assn),
      let I := x.I
      let F := I.T.map.F
      let cr := planarCropDet I
      let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
        (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
      let Ωraw := Fg.map fun z => I.T.map.labN z.1 - 1
      let pGamG := cur + 2 * Fg.length
      let pOmG := cur + 3 * Fg.length
      let pt : LpCropOrientPtrs :=
        ⟨pOD, x.pOnCg, x.pSideG, x.pOnCr0, x.pSideR0, x.pOmR0, pGamG, pOmG,
         x.pBRay, x.pBX0, x.pBY0, x.pBGdA, x.pBGdB⟩
      ⌜args = [x.ptS.pSD, pOD, cur] ∧ ret = cur + lpCropAlignBSpace x ∧
        (Assn.list pGamG cr.Γ_gFlags * Assn.list pOmG cr.Ω_g * QA ≤
          Assn.block cur (lpCropAlignBSpace x))⌝ *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.ptS.pT0 (mapT0Table I.T.map.toMap) *
      Assn.list x.ptS.pT2 (mapT2Table I.T.map.toMap) *
      Assn.list x.ptS.pLbN (tab F I.T.map.labN) *
      Assn.list x.ptS.pRawG (Fg.map Fin.val) *
      Assn.list pOD (lpCropOrientDesc I pt) *
      Assn.list (pOD + 17) [x.pOmRaw] *
      Assn.list x.pSideG cr.sideIn_g *
      Assn.list x.pOmRaw Ωraw *
      Assn.list pGamG cr.Γ_gFlags *
      Assn.list pOmG cr.Ω_g * QA

end

private lemma lpC2B3_free_split (cur l : ℕ) :
    Assn.free cur (4 * l) =
      Assn.free cur l * Assn.free (cur + l) l *
      Assn.free (cur + 2 * l) l * Assn.free (cur + 3 * l) l := by
  symm; repeat rw [lpCS_fstep (by wr_omega)]
  congr 1; wr_omega

private lemma lpC2B3_rearr (a0 a1 a2 a3 : Assn) :
    a2 * a3 * (a0 * a1) = a0 * a1 * a2 * a3 := by ac_rfl

private lemma lpC2B3_merge {p q : ℕ} {a b : List ℕ} (h : p + a.length = q) :
    Assn.list p a * Assn.list q b = Assn.list p (a ++ b) := by
  subst h; exact (Assn.list_append p a b).symm

set_option maxHeartbeats 800000 in
public theorem lpCropAlignB_meets {w : ℕ} {prog : Program} {fn orientAlignP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropAlignB orientAlignP))
    (hOA : Meets w prog orientAlignP ((lcOrientAlignSpec w).withCost fun x _ =>
      lcOrientAlignCost x.Ω.length x.C.length)) :
    Meets w prog fn ((lpCropAlignBSpec w).withCost fun x _ => lpCropAlignBCost x.I.enc.length) := by
  sep_enter ⟨I, hg, hr0, ptS, pOnCg0, pSideG0, pOnCr00, pSideR00, pOmR00,
    pBRay0, pBX00, pBY00, pBGdA0, pBGdB0, pOmRaw0⟩ with
    hpre hpSD hpT0F hpT2F hpLbF hpRGF hpODFit hpSG hpOR hcurFit h2l hw2
  dsimp only [lpCropAlignBCost]
  have hb := planarInputBounds I
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set F := I.T.map.F
  wr_set Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩) with hFg_def
  wr_set lG := Fg.length
  wr_set Ωraw := Fg.map fun z => I.T.map.labN z.1 - 1 with hΩ_def
  wr_set cr := planarCropDet I with hcr_def
  have hlG_le : lG ≤ I.enc.length := le_trans rf.hrawG_len hb.hF
  have hsp : lpCropAlignBSpace ⟨I, hg, hr0, ptS, pOnCg0, pSideG0, pOnCr00, pSideR00, pOmR00,
      pBRay0, pBX00, pBY00, pBGdA0, pBGdB0, pOmRaw0⟩ = 4 * lG := rfl
  have hcurW : cur + 4 * lG < 2 ^ w := by rw [hsp] at hcurFit; wr_omega
  have hsideL : cr.sideIn_g.length = F := by
    rw [(lpCO_rawG_eq I hpre hg).2.1]; simp [lcSideMaskDet, F]
  have hΩL : Ωraw.length = lG := by simp [Ωraw, lG]
  have hΓ_eq := (lpCO_rawG_eq I hpre hg).2.2.2.1
  have hΩg_eq := (lpCO_rawG_eq I hpre hg).2.2.2.2
  dsimp only [lpCropSetupDesc]
  rw [← hFg_def] at hΓ_eq hΩg_eq ⊢
  rw [← hΩ_def, ← hcr_def] at hΓ_eq hΩg_eq
  clear_value Fg Ωraw cr
  sep_apply (show Assn.free (pOD + 5) 2 = Assn.list (pOD + 5) [0, 0] from rfl)
  sep_apply (show Assn.free cur (lpCropAlignBSpace ⟨I, hg, hr0, ptS, pOnCg0, pSideG0, pOnCr00,
      pSideR00, pOmR00, pBRay0, pBX00, pBY00, pBGdA0, pBGdB0, pOmRaw0⟩) =
      Assn.free cur Ωraw.length * Assn.free (cur + lG) lG *
      Assn.free (cur + 2 * lG) lG * Assn.free (cur + 3 * lG) lG by
    rw [hsp, hΩL]; exact lpC2B3_free_split cur lG)
  -- Read from `pSD` and `pOD`
  sep_step; simp only [List.getElem_cons_zero] at hpT0; subst hpT0
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpT2; subst hpT2
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpLbN; subst hpLbN
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpRawG; subst hpRawG
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenFg; subst hlenFg
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpSideG
  have hpSG_eq : pSideG0 = pSideG := hpSideG.symm; subst hpSG_eq; clear hpSideG
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hx0; subst hx0
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hxL; subst hxL
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hyF; subst hyF
  sep_step; simp only [List.getElem_cons_zero] at hpOmRaw
  have hpOR_eq : pOmRaw0 = pOmRaw := hpOmRaw.symm; subst hpOR_eq; clear hpOmRaw
  -- Allocate `pRot, pD, pGamG, pOmG`
  sep_step; sep_step
  have hc1 : cur_1 = cur + lG := by wr_omega
  subst hc1; clear hcur_1
  sep_step; sep_step
  have hc2 : cur_1 = cur + 2 * lG := by wr_omega
  subst hc2; clear hcur_1
  sep_step; sep_step
  have hc3 : cur_1 = cur + 3 * lG := by wr_omega
  subst hc3; clear hcur_1
  sep_step; sep_step
  have hc4 : cur_1 = cur + 4 * lG := by wr_omega
  subst hc4; clear hcur_1
  subst hpGamG hpOmG
  -- Call `lcOrientAlign`
  sep_step from (⟨I.T.map, F, Fg, Ωraw, cr.sideIn_g, cr.x0, cr.xLast, cr.yFirst⟩ : OrientAlignInput)
  rw [← hΓ_eq, ← hΩg_eq]
  -- Write `pGamG, pOmG` at `pOD + 5..6`
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  wr_set pGamG := cur + 2 * lG
  wr_set pOmG := cur + 3 * lG
  let pt : LpCropOrientPtrs :=
    ⟨pOD, pOnCg0, pSideG0, pOnCr00, pSideR00, pOmR00, pGamG, pOmG,
     pBRay0, pBX00, pBY00, pBGdA0, pBGdB0⟩
  sep_apply (lpC2B3_merge (p := pOD) (a := [pOnCg0, pSideG0, pOnCr00, pSideR00, pOmR00])
    (b := [pGamG, pOmG]) (by simp))
  sep_apply (lpC2B3_merge (p := pOD)
    (a := [pOnCg0, pSideG0, pOnCr00, pSideR00, pOmR00] ++ [pGamG, pOmG])
    (b := [pBRay0, pBX00, pBY00, pBGdA0, pBGdB0, cr.x0, cr.xLast, cr.yFirst, cr.yLast, I.Gd.length])
    (by simp))
  -- Block witness for `QA`
  wr_set Cd := lcOrientDir I.T.map Fg Ωraw cr.x0 cr.xLast cr.yFirst
  have hCdL : Cd.length = lG := by unfold Cd lcOrientDir; split_ifs <;> simp [Map.reverseCycle, lG]
  have hΓL : cr.Γ_gFlags.length = lG := by
    rw [hΓ_eq]; simp [alignCycleBySideDet, hCdL]
  have hΩgL : cr.Ω_g.length = lG := by
    rw [hΩg_eq]; simp [alignCycleBySideDet, hCdL]
  wr_set QA : Assn := Assn.list cur (Ωraw.rotate (Ωraw.idxOf cr.x0)) * Assn.list (cur + lG) (Cd.map Fin.val)
  have hQA_blk : Assn.list pGamG cr.Γ_gFlags * Assn.list pOmG cr.Ω_g * QA ≤
      Assn.block cur (lpCropAlignBSpace ⟨I, hg, hr0, ptS, pOnCg0, pSideG0, pOnCr00, pSideR00, pOmR00,
        pBRay0, pBX00, pBY00, pBGdA0, pBGdB0, pOmRaw0⟩) := by
    have h0 : Assn.list cur (Ωraw.rotate (Ωraw.idxOf cr.x0)) ≤ Assn.block cur lG :=
      Assn.list_le_block (by simp [List.length_rotate, hΩL])
    have h1 : Assn.list (cur + lG) (Cd.map Fin.val) ≤ Assn.block (cur + lG) lG :=
      Assn.list_le_block (by simp [hCdL])
    have h2 : Assn.list pGamG cr.Γ_gFlags ≤ Assn.block pGamG lG := Assn.list_le_block hΓL
    have h3 : Assn.list pOmG cr.Ω_g ≤ Assn.block pOmG lG := Assn.list_le_block hΩgL
    dsimp only [QA]; rw [lpC2B3_rearr]
    rw [show lpCropAlignBSpace ⟨I, hg, hr0, ptS, pOnCg0, pSideG0, pOnCr00, pSideR00, pOmR00,
        pBRay0, pBX00, pBY00, pBGdA0, pBGdB0, pOmRaw0⟩ = lG + lG + lG + lG by
      rw [hsp]; wr_omega]
    exact lpCS_bstep' (lpCS_bstep' (lpCS_bstep' h0 h1 (by wr_omega)) h2 (by wr_omega)) h3 (by wr_omega)
  refine SE.ret (v := cur + 4 * lG) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropAlignBSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of pOD (Assn.le_iSup_of cur (Assn.le_iSup_of QA le_rfl))) le_rfl)
  dsimp only [lpCropSetupDesc, lpCropOrientDesc, QA, pt]
  rw [← hFg_def, ← hΩ_def, ← hcr_def]
  sep_entail
  unfold lcOrientAlignCost; wr_omega

end MinorDecomp
