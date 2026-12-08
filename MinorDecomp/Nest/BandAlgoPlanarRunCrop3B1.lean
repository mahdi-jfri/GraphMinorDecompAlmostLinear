/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop3A
public import MinorDecomp.Nest.BandAlgoCropMain
import MinorDecomp.Wall.L131CylEmitMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 3B1: Main Restriction Call (`BandAlgoPlanarRunCrop3B1`)

Implements `lpCropCallMain`: reads the setup/orient/mask pointers and `I.S.graph.encode` from
`I.enc`, allocates the 21 working buffers of `bandCropMain` from `cur`, invokes `bandCropMain`,
stores the 18 live output pointers at `pCD + 0 .. 17`, and returns `cur + lpCropCallMainSpace`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pure Bridges for `X_sub`, `Y_sub`, and Buffer Splitting -/

private lemma lpC3B1_bank_eq {N : ℕ} {Ω keptV : List ℕ}
    (hΩ : ∀ v ∈ Ω, v < N) (bs : List ℕ) (hbs : ∀ v ∈ bs, v ∈ Ω) :
    bs.map keptV.idxOf = bs.map fun v => (ascInvTable N keptV).getD v 0 := by
  apply List.map_congr_left
  intro v hv
  have hvN : v < N := hΩ v (hbs v hv)
  have hlen : v < (ascInvTable N keptV).length := by simp [ascInvTable, hvN]
  rw [List.getD_eq_getElem _ 0 hlen]
  simp [ascInvTable]

private lemma lpC3B1_graph_enc_len (G : Graph) : G.encode.length = 2 + 2 * G.edges.length := by
  have hflat : ∀ es : List (ℕ × ℕ), (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
    intro es; induction es with
    | nil => simp
    | cons _ _ ih => simp [ih]; wr_omega
  simp [Graph.encode, encPairs, hflat]; wr_omega

private lemma lpC3B1_cropBanks_mem_len (Ω : List ℕ) (x0 xL yF yL : ℕ) :
    (∀ v ∈ (cropBanksDet Ω x0 xL yF yL).1, v ∈ Ω) ∧
    (∀ v ∈ (cropBanksDet Ω x0 xL yF yL).2, v ∈ Ω) ∧
    (cropBanksDet Ω x0 xL yF yL).1.length ≤ Ω.length ∧
    (cropBanksDet Ω x0 xL yF yL).2.length ≤ Ω.length := by
  unfold cropBanksDet
  refine ⟨fun v hv => List.mem_rotate.mp (List.mem_of_mem_take hv),
    fun v hv => List.mem_rotate.mp (List.mem_of_mem_drop (List.mem_of_mem_take hv)), ?_, ?_⟩
  · simp only [List.length_take, List.length_rotate]; wr_omega
  · simp only [List.length_take, List.length_drop, List.length_rotate]; wr_omega

private lemma lpC3B1_Xsub_Ysub_eq (I : Lemma107PlanarInput) (rf : PlanarCropRunFacts I) :
    let cr := planarCropDet I
    let banks := cropBanksDet cr.Ω_g cr.x0 cr.xLast cr.yFirst cr.yLast
    let keptV := ascCompactList I.S.graph.n cr.vMask_g
    banks.1.map keptV.idxOf = cr.X_sub ∧ banks.2.map keptV.idxOf = cr.Y_sub := by
  have hΩN : ∀ v ∈ (planarCropDet I).Ω_g, v < I.S.graph.n := fun v hv => (rf.hΩg_ok v hv).1
  have h1 : ∀ v ∈ (cropBanksDet (planarCropDet I).Ω_g (planarCropDet I).x0 (planarCropDet I).xLast
      (planarCropDet I).yFirst (planarCropDet I).yLast).1, v ∈ (planarCropDet I).Ω_g :=
    (lpC3B1_cropBanks_mem_len _ _ _ _ _).1
  have h2 : ∀ v ∈ (cropBanksDet (planarCropDet I).Ω_g (planarCropDet I).x0 (planarCropDet I).xLast
      (planarCropDet I).yFirst (planarCropDet I).yLast).2, v ∈ (planarCropDet I).Ω_g :=
    (lpC3B1_cropBanks_mem_len _ _ _ _ _).2.1
  have hX : (planarCropDet I).X_sub =
      (cropBanksDet (planarCropDet I).Ω_g (planarCropDet I).x0 (planarCropDet I).xLast
        (planarCropDet I).yFirst (planarCropDet I).yLast).1.map
        (fun v => (ascInvTable I.S.graph.n (ascCompactList I.S.graph.n (planarCropDet I).vMask_g)).getD v 0) := by
    delta planarCropDet; dsimp (config := { zeta := false }) only
  have hY : (planarCropDet I).Y_sub =
      (cropBanksDet (planarCropDet I).Ω_g (planarCropDet I).x0 (planarCropDet I).xLast
        (planarCropDet I).yFirst (planarCropDet I).yLast).2.map
        (fun v => (ascInvTable I.S.graph.n (ascCompactList I.S.graph.n (planarCropDet I).vMask_g)).getD v 0) := by
    delta planarCropDet; dsimp (config := { zeta := false }) only
  exact ⟨(lpC3B1_bank_eq hΩN _ h1).trans hX.symm, (lpC3B1_bank_eq hΩN _ h2).trans hY.symm⟩

private lemma lpC3B1_free_split (cur F lG nG mG : ℕ) :
    Assn.free cur (9 * F + 5 * lG + 3 * nG + 4 * mG + 8) =
      Assn.free cur F * Assn.free (cur + F) (F + F) * Assn.free (cur + 3 * F) lG *
      Assn.free (cur + 3 * F + lG) F * Assn.free (cur + 4 * F + lG) F *
      Assn.free (cur + 5 * F + lG) F * Assn.free (cur + 6 * F + lG) F *
      Assn.free (cur + 7 * F + lG) F * Assn.free (cur + 8 * F + lG) F *
      Assn.free (cur + 9 * F + lG) nG * Assn.free (cur + 9 * F + lG + nG) nG *
      Assn.free (cur + 9 * F + lG + 2 * nG) mG * Assn.free (cur + 9 * F + lG + 2 * nG + mG) mG *
      Assn.free (cur + 9 * F + lG + 2 * nG + 2 * mG) (2 + 2 * mG) *
      Assn.free (cur + 9 * F + lG + 2 * nG + 4 * mG + 2) lG *
      Assn.free (cur + 9 * F + 2 * lG + 2 * nG + 4 * mG + 2) lG *
      Assn.free (cur + 9 * F + 3 * lG + 2 * nG + 4 * mG + 2) lG *
      Assn.free (cur + 9 * F + 4 * lG + 2 * nG + 4 * mG + 2) lG *
      Assn.free (cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 2) 2 *
      Assn.free (cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 4) nG *
      Assn.free (cur + 9 * F + 5 * lG + 3 * nG + 4 * mG + 4) 4 := by
  symm; repeat rw [lpCS_fstep (by wr_omega)]
  congr 1; wr_omega

private lemma lpC3B1_rearr
    (aOnC aSide aSideB aCycA aKF aKFF aOTN aT0 aT0F aT1 aT1F aT2 aT2F aNL aNLF
     aKV aKVF aVI aKE aKEF aEI aG aGF aS aR aX aXF aY aYF aL aM aMF aMe : Assn) :
    (aT0 * aT1 * aT2 * aSide * aOTN * aG * aS * aKV * aKE * aVI * aEI *
      aX * aY * aM * aKF * aCycA * aL * aMe) *
    (aOnC * aSideB * aKFF * aT0F * aT1F * aT2F * aNL * aNLF *
      aKVF * aKEF * aGF * aR * aXF * aYF * aMF) =
    aOnC * (aSide * aSideB) * aCycA * (aKF * aKFF) * aOTN *
      (aT0 * aT0F) * (aT1 * aT1F) * (aT2 * aT2F) * (aNL * aNLF) *
      (aKV * aKVF) * aVI * (aKE * aKEF) * aEI * (aG * aGF) *
      aS * aR * (aX * aXF) * (aY * aYF) * aL * (aM * aMF) * aMe := by ac_rfl

private lemma lpC3B1_blk_of_pair {p n k : ℕ} {xs : List ℕ}
    (hL : xs.length = k) (hk : k ≤ n) :
    Assn.list p xs * Assn.free (p + k) (n - k) ≤ Assn.block p n := by
  have h := lpCS_bstep' (Assn.list_le_block hL) (Assn.free_le_block (p + k) (n - k)) rfl
  rwa [show k + (n - k) = n by wr_omega] at h

/-! ## 2. Sub-Procedure `lpCropCallMain` (1 Call: `bandCropMain`) -/

@[expose] public section

/-- Index for `lpCropCallMainSpec`. -/
structure LpCropCallMainInput where
  I : Lemma107PlanarInput
  hg : I.c + Wall.lemma106L I.p + 1 < I.s
  hr0 : I.c + 1 < I.s
  ptS : LpCropSetupPtrs
  ptO : LpCropOrientPtrs
  pVMask : ℕ
  pEMask : ℕ
  pMCI0Old : ℕ

/-- Buffer arena size for `lpCropCallMain`. -/
noncomputable def lpCropCallMainSpace (x : LpCropCallMainInput) : ℕ :=
  let I := x.I
  let lG := (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)).length
  9 * I.T.map.F + 5 * lG + 3 * I.S.graph.n + 4 * I.S.graph.m + 8

/-- Runs `bandCropMain`, writes the 18 live output pointers at `pCD + 0..17`, returns new `cur`. -/
wram_def lpCropCallMain (cropMainP : ℕ) (inPtr, pSD, pOD, pMD, pCD, cur) {
  a0 := mem[inPtr + 1]
  pCyl := inPtr + a0
  aG := mem[pCyl + 2]
  pG := pCyl + aG
  pT0 := mem[pSD]
  pT1 := mem[pSD + 1]
  pT2 := mem[pSD + 2]
  pLab := mem[pSD + 3]
  nG := mem[pSD + 17]
  mG := mem[pSD + 18]
  F := mem[pSD + 19]
  outerF := mem[pSD + 20]
  lG := mem[pSD + 22]
  pGamG := mem[pOD + 5]
  pOmG := mem[pOD + 6]
  x0 := mem[pOD + 12]
  xL := mem[pOD + 13]
  yF := mem[pOD + 14]
  yL := mem[pOD + 15]
  pVMask := mem[pMD]
  pEMask := mem[pMD + 1]
  pMCI0Old := mem[pMD + 2]
  pOnC := cur
  pTank := pOnC + F
  pCycA := pTank + F + F
  pKeptF := pCycA + lG
  pOTN := pKeptF + F
  pNT0 := pOTN + F
  pNT1 := pNT0 + F
  pNT2 := pNT1 + F
  pNLab := pNT2 + F
  pKeptV := pNLab + F
  pVInv := pKeptV + nG
  pKeptE := pVInv + nG
  pEInv := pKeptE + mG
  pGOut := pEInv + mG
  pSites := pGOut + 2 + 2 * mG
  pRot := pSites + lG
  pXg := pRot + lG
  pYg := pXg + lG
  pLens := pYg + lG
  pMCI0 := pLens + 2
  pMeta := pMCI0 + nG
  retCur := pMeta + 4
  F' := cropMainP(pT0, pT1, pT2, pLab, F, pGamG, lG, outerF,
    pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab,
    pG, nG, mG, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pGOut,
    pOmG, lG, pSites, x0, xL, yF, yL, pRot, pXg, pYg, pLens, pMCI0Old, pMCI0, pMeta)
  mem[pCD] := pNT0
  mem[pCD + 1] := pNT1
  mem[pCD + 2] := pNT2
  mem[pCD + 3] := pTank
  mem[pCD + 4] := pOTN
  mem[pCD + 5] := pGOut
  mem[pCD + 6] := pSites
  mem[pCD + 7] := pKeptV
  mem[pCD + 8] := pKeptE
  mem[pCD + 9] := pVInv
  mem[pCD + 10] := pEInv
  mem[pCD + 11] := pXg
  mem[pCD + 12] := pYg
  mem[pCD + 13] := pMCI0
  mem[pCD + 14] := pKeptF
  mem[pCD + 15] := pCycA
  mem[pCD + 16] := pLens
  mem[pCD + 17] := pMeta
  return retCur
}

def lpCropCallMainCost (E : ℕ) : ℕ := 3800 * E + 2200

/-- Spec of `lpCropCallMain`. -/
def lpCropCallMainSpec (w : ℕ) : Spec LpCropCallMainInput where
  pre := fun x args =>
    let I := x.I
    let E := I.enc.length
    let F := I.T.map.F
    let cr := planarCropDet I
    let lG := (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)).length
    ⨆ (inPtr : ℕ) (pMD : ℕ) (pCD : ℕ) (cur : ℕ),
      ⌜args = [inPtr, x.ptS.pSD, x.ptO.pOD, pMD, pCD, cur] ∧ I.Pre lemma107PlanarD ∧
        inPtr + E < 2 ^ w ∧
        x.ptS.pSD + 24 < 2 ^ w ∧ x.ptS.pT0 + F < 2 ^ w ∧ x.ptS.pT1 + F < 2 ^ w ∧
        x.ptS.pT2 + F < 2 ^ w ∧ x.ptS.pLab + F < 2 ^ w ∧
        x.ptO.pOD + 17 < 2 ^ w ∧ x.ptO.pGamG + lG < 2 ^ w ∧ x.ptO.pOmG + lG < 2 ^ w ∧
        pMD + 3 < 2 ^ w ∧ x.pVMask + I.S.graph.n < 2 ^ w ∧
        x.pEMask + I.S.graph.m < 2 ^ w ∧ x.pMCI0Old + I.S.graph.n < 2 ^ w ∧
        pCD + 18 < 2 ^ w ∧ cur + lpCropCallMainSpace x < 2 ^ w ∧
        2 * lG < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list inPtr I.enc *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.ptS.pT0 (mapT0Table I.T.map.toMap) *
      Assn.list x.ptS.pT1 (mapT1Table I.T.map.toMap) *
      Assn.list x.ptS.pT2 (mapT2Table I.T.map.toMap) *
      Assn.list x.ptS.pLab (nodeMapLabTable I.T.map) *
      Assn.list x.ptO.pOD (lpCropOrientDesc I x.ptO) *
      Assn.list x.ptO.pGamG cr.Γ_gFlags *
      Assn.list x.ptO.pOmG cr.Ω_g *
      Assn.list pMD [x.pVMask, x.pEMask, x.pMCI0Old] *
      Assn.list x.pVMask cr.vMask_g *
      Assn.list x.pEMask cr.eMask_g *
      Assn.list x.pMCI0Old cr.mCI0Old *
      Assn.free pCD 18 *
      Assn.free cur (lpCropCallMainSpace x)
  post := fun x args ret =>
    let I := x.I
    let F := I.T.map.F
    let nG := I.S.graph.n
    let mG := I.S.graph.m
    let cr := planarCropDet I
    let Γg := lcFlagsFin I.T.map cr.Γ_gFlags
    let lG := (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)).length
    let C' := I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag
    let keptF := keptFlagsBySide I.T.map.toMap cr.sideOut_g
    ⨆ (inPtr : ℕ) (pMD : ℕ) (pCD : ℕ) (cur : ℕ)
      (side : List ℕ) (vInv : List ℕ) (eInv : List ℕ) (Q : Assn),
      let pTank := cur + F
      let pCycA := cur + 3 * F
      let pKeptF := cur + 3 * F + lG
      let pOTN := cur + 4 * F + lG
      let pNT0 := cur + 5 * F + lG
      let pNT1 := cur + 6 * F + lG
      let pNT2 := cur + 7 * F + lG
      let pKeptV := cur + 9 * F + lG
      let pVInv := cur + 9 * F + lG + nG
      let pKeptE := cur + 9 * F + lG + 2 * nG
      let pEInv := cur + 9 * F + lG + 2 * nG + mG
      let pGOut := cur + 9 * F + lG + 2 * nG + 2 * mG
      let pSites := cur + 9 * F + lG + 2 * nG + 4 * mG + 2
      let pXg := cur + 9 * F + 3 * lG + 2 * nG + 4 * mG + 2
      let pYg := cur + 9 * F + 4 * lG + 2 * nG + 4 * mG + 2
      let pLens := cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 2
      let pMCI0 := cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 4
      let pMeta := cur + 9 * F + 5 * lG + 3 * nG + 4 * mG + 4
      ⌜args = [inPtr, x.ptS.pSD, x.ptO.pOD, pMD, pCD, cur] ∧
        ret = cur + lpCropCallMainSpace x ∧
        side.length = F ∧
        (∀ z : Fin F, side.getD z.1 0 = 1 ↔ I.T.map.toMap.SameFaceSide Γg I.T.outerFlag z) ∧
        vInv.length = nG ∧ eInv.length = mG ∧
        (∀ v < nG, cr.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = cr.keptV.idxOf v) ∧
        (∀ e < mG, cr.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = cr.keptE.idxOf e) ∧
        (Assn.list pNT0 (mapT0Table cr.M_out.toMap) *
         Assn.list pNT1 (mapT1Table cr.M_out.toMap) *
         Assn.list pNT2 (mapT2Table cr.M_out.toMap) *
         Assn.list pTank side *
         Assn.list pOTN (oldToNewTable I.T.map.toMap cr.sideOut_g) *
         Assn.list pGOut cr.S_g.graph.encode *
         Assn.list pSites cr.S_g.sites *
         Assn.list pKeptV cr.keptV *
         Assn.list pKeptE cr.keptE *
         Assn.list pVInv vInv *
         Assn.list pEInv eInv *
         Assn.list pXg cr.X_sub *
         Assn.list pYg cr.Y_sub *
         Assn.list pMCI0 cr.mCI0 *
         Assn.list pKeptF (keptF.map Fin.val) *
         Assn.list pCycA (C'.map Fin.val) *
         Assn.list pLens [cr.X_sub.length, cr.Y_sub.length] *
         Assn.list pMeta [cr.M_out.F, cr.keptV.length, cr.keptE.length, 2 + 2 * cr.keptE.length] *
         Q ≤ Assn.block cur (lpCropCallMainSpace x))⌝ *
      Assn.list inPtr I.enc *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.ptS.pT0 (mapT0Table I.T.map.toMap) *
      Assn.list x.ptS.pT1 (mapT1Table I.T.map.toMap) *
      Assn.list x.ptS.pT2 (mapT2Table I.T.map.toMap) *
      Assn.list x.ptS.pLab (nodeMapLabTable I.T.map) *
      Assn.list x.ptO.pOD (lpCropOrientDesc I x.ptO) *
      Assn.list x.ptO.pGamG cr.Γ_gFlags *
      Assn.list x.ptO.pOmG cr.Ω_g *
      Assn.list pMD [x.pVMask, x.pEMask, x.pMCI0Old] *
      Assn.list x.pVMask cr.vMask_g *
      Assn.list x.pEMask cr.eMask_g *
      Assn.list x.pMCI0Old cr.mCI0Old *
      Assn.list pCD [pNT0, pNT1, pNT2, pTank, pOTN, pGOut, pSites, pKeptV, pKeptE,
        pVInv, pEInv, pXg, pYg, pMCI0, pKeptF, pCycA, pLens, pMeta] *
      Assn.list pNT0 (mapT0Table cr.M_out.toMap) *
      Assn.list pNT1 (mapT1Table cr.M_out.toMap) *
      Assn.list pNT2 (mapT2Table cr.M_out.toMap) *
      Assn.list pTank side *
      Assn.list pOTN (oldToNewTable I.T.map.toMap cr.sideOut_g) *
      Assn.list pGOut cr.S_g.graph.encode *
      Assn.list pSites cr.S_g.sites *
      Assn.list pKeptV cr.keptV *
      Assn.list pKeptE cr.keptE *
      Assn.list pVInv vInv *
      Assn.list pEInv eInv *
      Assn.list pXg cr.X_sub *
      Assn.list pYg cr.Y_sub *
      Assn.list pMCI0 cr.mCI0 *
      Assn.list pKeptF (keptF.map Fin.val) *
      Assn.list pCycA (C'.map Fin.val) *
      Assn.list pLens [cr.X_sub.length, cr.Y_sub.length] *
      Assn.list pMeta [cr.M_out.F, cr.keptV.length, cr.keptE.length, 2 + 2 * cr.keptE.length] * Q

end

set_option maxHeartbeats 1600000 in
public theorem lpCropCallMain_meets {w : ℕ} {prog : Program} {fn cropMainP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropCallMain cropMainP))
    (hCrop : Meets w prog cropMainP ((bandCropSpec w).withCost fun x _ => bandCropCost x)) :
    Meets w prog fn ((lpCropCallMainSpec w).withCost fun x _ => lpCropCallMainCost x.I.enc.length) := by
  sep_enter ⟨I, hg, hr0, ptS, ptO, pVM0, pEM0, pMC0⟩ with
    hpre hinFit hpSD hpT0 hpT1 hpT2 hpLab hpOD hpGam hpOm hpMD hpVM hpEM hpMC hpCD hcurFit h2l hw2
  dsimp only [lpCropCallMainCost]
  have hb := planarInputBounds I
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set E := I.enc.length; wr_set F := I.T.map.F
  wr_set nG := I.S.graph.n; wr_set mG := I.S.graph.m
  wr_set cr := planarCropDet I with hcr_def
  wr_set Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩) with hFg_def
  wr_set lG := Fg.length
  wr_set Γg := lcFlagsFin I.T.map cr.Γ_gFlags with hΓg_def
  wr_set cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P with hcyl_def
  have hE10 : 10 ≤ E := hb.hE_pos
  have hF_le : F ≤ E := hb.hF; have hn_le : nG ≤ E := hb.hn; have hm_le : mG ≤ E := hb.hm
  have hlG_le : lG ≤ F := rf.hrawG_len
  have hIpL : I.parts.length = 7 := hb.hparts_len
  have hE_enc : I.enc = encParts I.parts := rfl
  have hP0 : I.parts.getD 0 [] = encParts cylPs := by rw [hcyl_def]; exact (lpCO_parts_get I).1
  have hCpL : cylPs.length = 9 + 3 * I.s + 2 * I.K + I.R.cells.length := lpCS_cyl_len I
  have hCpE_ge : cylPs.length + 2 ≤ (encParts cylPs).length := by
    have := encParts_length cylPs; wr_omega
  have hCG : cylPs.getD 1 [] = I.S.graph.encode := by
    rw [hcyl_def]; exact cylParts_getD_graph I.T I.hR I.arcChoice I.hN I.P
  have hps0_le : partStart I.parts 0 + (encParts cylPs).length ≤ E := by
    have h := partStart_add_le I.parts (i := 0) (by wr_omega); rw [hP0] at h; dsimp only [E]; rw [hE_enc]; exact h
  have hpsG_le : partStart cylPs 1 + I.S.graph.encode.length ≤ (encParts cylPs).length := by
    have h := partStart_add_le cylPs (i := 1) (by wr_omega); rw [hCG] at h; exact h
  have hΓg_val : Γg.map Fin.val = cr.Γ_gFlags := rf.hΓg_val
  have hΓgL : Γg.length = lG := by
    have h1 : Γg.length = cr.Γ_gFlags.length := by rw [← List.length_map Fin.val, hΓg_val]
    rw [h1, (lpCO_rawG_eq I hpre hg).2.2.2.1]
    simp only [alignCycleBySideDet, lcOrientDir, List.length_map]
    split_ifs <;> simp [Map.reverseCycle, lG, Fg]
  have hΩgL : cr.Ω_g.length = lG := by
    rw [rf.hΩg_len, ← hΓg_val, List.length_map, hΓgL]
  have hvMaskL : cr.vMask_g.length = nG := by simp [cr, planarCropDet, innerSideVertMask, markListMask, nG]
  have heMaskL : cr.eMask_g.length = mG := by simp [cr, planarCropDet, innerSideEdgeMask, markListMask, mG]
  have hmCI0L : cr.mCI0Old.length = nG := by simp [cr, planarCropDet, closedInnerVertMask, orMasks, nG]
  have hM_val : I.T.map.IsValid := rf.hM_valid
  have hM_sph : I.T.map.eulerChar = 2 := rf.hM_sph
  have hΓg_cyc : I.T.map.toMap.IsCycle Γg := rf.hΓg_cyc
  have hkeptE_ok := rf.hkeptE_ok
  have hΩg_ok := rf.hΩg_ok
  have hbank_ord := rf.hbank_ord
  obtain ⟨hXsub_eq, hYsub_eq⟩ := lpC3B1_Xsub_Ysub_eq I rf
  have hsp : lpCropCallMainSpace ⟨I, hg, hr0, ptS, ptO, pVM0, pEM0, pMC0⟩ =
      9 * F + 5 * lG + 3 * nG + 4 * mG + 8 := rfl
  have hcurW : cur + (9 * F + 5 * lG + 3 * nG + 4 * mG + 8) < 2 ^ w := by rw [hsp] at hcurFit; wr_omega
  have hkeptV_le : cr.keptV.length ≤ nG := by
    dsimp only [cr, planarCropDet, ascCompactList]; exact le_trans (List.length_filter_le _ _) (by simp [nG])
  have hkeptE_le : cr.keptE.length ≤ mG := by
    dsimp only [cr, planarCropDet, ascCompactList]; exact le_trans (List.length_filter_le _ _) (by simp [mG])
  have hXsub_le : cr.X_sub.length ≤ lG := by
    rw [← hXsub_eq, List.length_map, ← hΩgL]
    exact (lpC3B1_cropBanks_mem_len cr.Ω_g cr.x0 cr.xLast cr.yFirst cr.yLast).2.2.1
  have hYsub_le : cr.Y_sub.length ≤ lG := by
    rw [← hYsub_eq, List.length_map, ← hΩgL]
    exact (lpC3B1_cropBanks_mem_len cr.Ω_g cr.x0 cr.xLast cr.yFirst cr.yLast).2.2.2
  have hSgG_len : cr.S_g.graph.encode.length = 2 + 2 * cr.keptE.length := by
    rw [lpC3B1_graph_enc_len]
    have h1 : cr.S_g.graph.edges.length = cr.keptE.length := by
      simp only [cr, planarCropDet, compactSocietyDet, compactGraphDet, List.length_map]
    rw [h1]
  have hSgSites_len : cr.S_g.sites.length = lG := by
    dsimp only [cr, planarCropDet, compactSocietyDet]
    rw [List.length_map]; exact hΩgL
  have hmCI0Out_len : cr.mCI0.length = cr.keptV.length := by
    simp [cr, planarCropDet, pullVertMask]
  have hcr_Sg : compactSocietyDet I.S.graph cr.vMask_g cr.eMask_g cr.Ω_g = cr.S_g := by
    dsimp only [cr]; delta planarCropDet; dsimp (config := { zeta := false }) only
  have hcr_kV : ascCompactList I.S.graph.n cr.vMask_g = cr.keptV := by
    dsimp only [cr]; delta planarCropDet; dsimp (config := { zeta := false }) only
  have hcr_kE : ascCompactList I.S.graph.m cr.eMask_g = cr.keptE := by
    dsimp only [cr]; delta planarCropDet; dsimp (config := { zeta := false }) only
  have hcr_mCI : pullVertMask (ascCompactList I.S.graph.n cr.vMask_g) cr.mCI0Old = cr.mCI0 := by
    dsimp only [cr]; delta planarCropDet; dsimp (config := { zeta := false }) only
  -- Freeze heavy terms before `sep_step`
  dsimp only [lpCropSetupDesc, lpCropOrientDesc]
  rw [← hcr_def] at hkeptE_ok hΩg_ok hbank_ord hXsub_eq hYsub_eq
  rw [← hFg_def, ← hcr_def]
  clear_value Fg cr Γg cylPs
  -- Split `pCD` into an 18-word list
  sep_apply (show Assn.free pCD 18 = Assn.list pCD (List.replicate 18 0) from rfl)
  -- Read `pG` from `I.enc` and focus `I.S.graph.encode`
  sep_step
  have ha0' : a0 = partStart I.parts 0 := ha0.trans (lpCO_enc_part_get I.parts (i := 0) (by wr_omega) rfl _)
  subst ha0'; clear ha0
  sep_step; subst hpCyl
  wr_set pCyl0 := inPtr + partStart I.parts 0
  sep_apply (show Assn.list inPtr I.enc =
      Assn.list inPtr (I.enc.take (partStart I.parts 0)) *
      Assn.list pCyl0 (encParts cylPs) *
      Assn.list (pCyl0 + (encParts cylPs).length)
        (I.enc.drop (partStart I.parts 0 + (encParts cylPs).length)) by
    simpa only [hE_enc, hP0, pCyl0] using lp_encParts_focus inPtr I.parts (i := 0) (by wr_omega))
  sep_step
  have haG' : aG = partStart cylPs 1 := haG.trans (lpCO_enc_part_get cylPs (i := 1) (by wr_omega) rfl _)
  subst haG'; clear haG
  sep_step; subst hpG
  wr_set sG := partStart cylPs 1
  sep_apply (show Assn.list pCyl0 (encParts cylPs) =
      Assn.list pCyl0 ((encParts cylPs).take sG) *
      Assn.list (pCyl0 + sG) I.S.graph.encode *
      Assn.list (pCyl0 + sG + I.S.graph.encode.length)
        ((encParts cylPs).drop (sG + I.S.graph.encode.length)) by
    simpa only [hCG, sG] using lp_encParts_focus pCyl0 cylPs (i := 1) (by wr_omega))
  -- Read `pSD`, `pOD`, `pMD`
  sep_step; simp only [List.getElem_cons_zero] at hpT0_1; subst hpT0_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpT1_1; subst hpT1_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpT2_1; subst hpT2_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpLab_1; subst hpLab_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnG_1; subst hnG_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hmG_1; subst hmG_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hF_1; subst hF_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at houterF; subst houterF
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlG_1; subst hlG_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpGamG; subst hpGamG
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpOmG; subst hpOmG
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hx0; subst hx0
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hxL; subst hxL
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hyF; subst hyF
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hyL; subst hyL
  sep_step; simp only [List.getElem_cons_zero] at hpVMask
  have hpVM_eq : pVM0 = pVMask := hpVMask.symm; subst hpVM_eq; clear hpVMask
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpEMask
  have hpEM_eq : pEM0 = pEMask := hpEMask.symm; subst hpEM_eq; clear hpEMask
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpMCI0Old
  have hpMC_eq : pMC0 = pMCI0Old := hpMCI0Old.symm; subst hpMC_eq; clear hpMCI0Old
  -- Compute buffer pointers
  sep_step
  sep_step; have hpTk : pTank = cur + F := by wr_omega
  subst hpTk; clear hpTank
  sep_step; have hpCA : pCycA = cur + 3 * F := by wr_omega
  subst hpCA; clear hpCycA
  sep_step; have hpKF : pKeptF = cur + 3 * F + lG := by wr_omega
  subst hpKF; clear hpKeptF
  sep_step; have hpOT : pOTN = cur + 4 * F + lG := by wr_omega
  subst hpOT; clear hpOTN
  sep_step; have hpN0 : pNT0 = cur + 5 * F + lG := by wr_omega
  subst hpN0; clear hpNT0
  sep_step; have hpN1 : pNT1 = cur + 6 * F + lG := by wr_omega
  subst hpN1; clear hpNT1
  sep_step; have hpN2 : pNT2 = cur + 7 * F + lG := by wr_omega
  subst hpN2; clear hpNT2
  sep_step; have hpNL : pNLab = cur + 8 * F + lG := by wr_omega
  subst hpNL; clear hpNLab
  sep_step; have hpKV : pKeptV = cur + 9 * F + lG := by wr_omega
  subst hpKV; clear hpKeptV
  sep_step; have hpVI : pVInv = cur + 9 * F + lG + nG := by wr_omega
  subst hpVI; clear hpVInv
  sep_step; have hpKE : pKeptE = cur + 9 * F + lG + 2 * nG := by wr_omega
  subst hpKE; clear hpKeptE
  sep_step; have hpEI : pEInv = cur + 9 * F + lG + 2 * nG + mG := by wr_omega
  subst hpEI; clear hpEInv
  sep_step; have hpGO : pGOut = cur + 9 * F + lG + 2 * nG + 2 * mG := by wr_omega
  subst hpGO; clear hpGOut
  sep_step; have hpSi : pSites = cur + 9 * F + lG + 2 * nG + 4 * mG + 2 := by wr_omega
  subst hpSi; clear hpSites
  sep_step; have hpRo : pRot = cur + 9 * F + 2 * lG + 2 * nG + 4 * mG + 2 := by wr_omega
  subst hpRo; clear hpRot
  sep_step; have hpXg' : pXg = cur + 9 * F + 3 * lG + 2 * nG + 4 * mG + 2 := by wr_omega
  subst hpXg'; clear hpXg
  sep_step; have hpYg' : pYg = cur + 9 * F + 4 * lG + 2 * nG + 4 * mG + 2 := by wr_omega
  subst hpYg'; clear hpYg
  sep_step; have hpLe : pLens = cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 2 := by wr_omega
  subst hpLe; clear hpLens
  sep_step; have hpMI : pMCI0 = cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 4 := by wr_omega
  subst hpMI; clear hpMCI0
  sep_step; have hpMe : pMeta = cur + 9 * F + 5 * lG + 3 * nG + 4 * mG + 4 := by wr_omega
  subst hpMe; clear hpMeta
  sep_step; have hret : retCur = cur + 9 * F + 5 * lG + 3 * nG + 4 * mG + 8 := by wr_omega
  subst hret; clear hretCur
  -- Split `Assn.free cur` right before `bandCropMain`, prepare tank and `Γg.map Fin.val`
  sep_apply (show Assn.free cur (lpCropCallMainSpace ⟨I, hg, hr0, ptS, ptO, pVM0, pEM0, pMC0⟩) =
      Assn.free cur F * Assn.free (cur + F) (F + F) * Assn.free (cur + 3 * F) lG *
      Assn.free (cur + 3 * F + lG) F * Assn.free (cur + 4 * F + lG) F *
      Assn.free (cur + 5 * F + lG) F * Assn.free (cur + 6 * F + lG) F *
      Assn.free (cur + 7 * F + lG) F * Assn.free (cur + 8 * F + lG) F *
      Assn.free (cur + 9 * F + lG) nG * Assn.free (cur + 9 * F + lG + nG) nG *
      Assn.free (cur + 9 * F + lG + 2 * nG) mG * Assn.free (cur + 9 * F + lG + 2 * nG + mG) mG *
      Assn.free (cur + 9 * F + lG + 2 * nG + 2 * mG) (2 + 2 * mG) *
      Assn.free (cur + 9 * F + lG + 2 * nG + 4 * mG + 2) lG *
      Assn.free (cur + 9 * F + 2 * lG + 2 * nG + 4 * mG + 2) lG *
      Assn.free (cur + 9 * F + 3 * lG + 2 * nG + 4 * mG + 2) lG *
      Assn.free (cur + 9 * F + 4 * lG + 2 * nG + 4 * mG + 2) lG *
      Assn.free (cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 2) 2 *
      Assn.free (cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 4) nG *
      Assn.free (cur + 9 * F + 5 * lG + 3 * nG + 4 * mG + 4) 4 by
    rw [hsp]; exact lpC3B1_free_split cur F lG nG mG)
  sep_apply (lpCO_free_to_tank (cur + F) (F + F))
  sep_apply (show Assn.list ptO.pGamG cr.Γ_gFlags = Assn.list ptO.pGamG (Γg.map Fin.val) by rw [hΓg_val])
  sep_step from (⟨I.T.map, Γg, I.T.outerFlag, 0, I.S.graph, cr.vMask_g, cr.eMask_g,
    cr.Ω_g, cr.x0, cr.xLast, cr.yFirst, cr.yLast, cr.mCI0Old⟩ : BandCropInput)
  sep_apply (lpCO_tank_zero (cur + F + (F + F)))
  sep_apply (show Assn.list ptO.pGamG (Γg.map Fin.val) = Assn.list ptO.pGamG cr.Γ_gFlags by rw [hΓg_val])
  -- Bridge `bandCropMain` outputs to `cr`
  obtain ⟨hKF_eq, hOTN_eq, hMout_eq, -, -, -⟩ := rf.hsideOut_bridge side (by assumption)
    (by rwa [← hcr_def, ← hΓg_def])
  rw [← hcr_def] at hKF_eq hOTN_eq hMout_eq
  rw [← hΓg_def] at hMout_eq
  rw [hMout_eq, hKF_eq, hOTN_eq, hXsub_eq, hYsub_eq, hcr_Sg, hcr_mCI]
  rw [hcr_kV, hcr_kE] at *
  -- Unfocus `I.S.graph.encode` and `encParts cylPs`
  sep_apply (show Assn.list pCyl0 ((encParts cylPs).take sG) *
      Assn.list (pCyl0 + sG) I.S.graph.encode *
      Assn.list (pCyl0 + sG + I.S.graph.encode.length)
        ((encParts cylPs).drop (sG + I.S.graph.encode.length)) =
      Assn.list pCyl0 (encParts cylPs) by
    simpa only [hCG, sG] using (lp_encParts_focus pCyl0 cylPs (i := 1) (by wr_omega)).symm)
  sep_apply (show Assn.list inPtr (I.enc.take (partStart I.parts 0)) *
      Assn.list pCyl0 (encParts cylPs) *
      Assn.list (pCyl0 + (encParts cylPs).length)
        (I.enc.drop (partStart I.parts 0 + (encParts cylPs).length)) =
      Assn.list inPtr I.enc by
    simpa only [hE_enc, hP0, pCyl0] using (lp_encParts_focus inPtr I.parts (i := 0) (by wr_omega)).symm)
  -- Store the 18 pointers at `pCD + 0..17`
  dsimp only [List.replicate]
  sep_step; dsimp only [List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  -- Build `Q` and block witness
  wr_set pTank := cur + F
  wr_set pCycA := cur + 3 * F
  wr_set pKeptF := cur + 3 * F + lG
  wr_set pOTN := cur + 4 * F + lG
  wr_set pNT0 := cur + 5 * F + lG
  wr_set pNT1 := cur + 6 * F + lG
  wr_set pNT2 := cur + 7 * F + lG
  wr_set pNLab := cur + 8 * F + lG
  wr_set pKeptV := cur + 9 * F + lG
  wr_set pVInv := cur + 9 * F + lG + nG
  wr_set pKeptE := cur + 9 * F + lG + 2 * nG
  wr_set pEInv := cur + 9 * F + lG + 2 * nG + mG
  wr_set pGOut := cur + 9 * F + lG + 2 * nG + 2 * mG
  wr_set pSites := cur + 9 * F + lG + 2 * nG + 4 * mG + 2
  wr_set pRot := cur + 9 * F + 2 * lG + 2 * nG + 4 * mG + 2
  wr_set pXg := cur + 9 * F + 3 * lG + 2 * nG + 4 * mG + 2
  wr_set pYg := cur + 9 * F + 4 * lG + 2 * nG + 4 * mG + 2
  wr_set pLens := cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 2
  wr_set pMCI0 := cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 4
  wr_set pMeta := cur + 9 * F + 5 * lG + 3 * nG + 4 * mG + 4
  wr_set C' := I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag
  wr_set keptF := keptFlagsBySide I.T.map.toMap cr.sideOut_g
  have hMoutF_le : cr.M_out.F ≤ F := by
    rw [← hMout_eq, hKF_eq]; simp [concretePeelMap, F]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hKFL : keptF.length = cr.M_out.F := by rw [← hMout_eq, hKF_eq]; rfl
  wr_set Q : Assn :=
    Assn.list cur (cycleMarkArray I.T.map.toMap Γg) *
    Assn.block (pTank + F) F *
    Assn.free (pKeptF + cr.M_out.F) (F - cr.M_out.F) *
    Assn.free (pNT0 + cr.M_out.F) (F - cr.M_out.F) *
    Assn.free (pNT1 + cr.M_out.F) (F - cr.M_out.F) *
    Assn.free (pNT2 + cr.M_out.F) (F - cr.M_out.F) *
    Assn.list pNLab (nodeMapLabTable cr.M_out) *
    Assn.free (pNLab + cr.M_out.F) (F - cr.M_out.F) *
    Assn.free (pKeptV + cr.keptV.length) (nG - cr.keptV.length) *
    Assn.free (pKeptE + cr.keptE.length) (mG - cr.keptE.length) *
    Assn.free (pGOut + (2 + 2 * cr.keptE.length)) (2 + 2 * mG - (2 + 2 * cr.keptE.length)) *
    Assn.list pRot (cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)) *
    Assn.free (pXg + cr.X_sub.length) (cr.Ω_g.length - cr.X_sub.length) *
    Assn.free (pYg + cr.Y_sub.length) (cr.Ω_g.length - cr.Y_sub.length) *
    Assn.free (pMCI0 + cr.keptV.length) (nG - cr.keptV.length)
  have hQ_blk :
      Assn.list pNT0 (mapT0Table cr.M_out.toMap) *
      Assn.list pNT1 (mapT1Table cr.M_out.toMap) *
      Assn.list pNT2 (mapT2Table cr.M_out.toMap) *
      Assn.list pTank side *
      Assn.list pOTN (oldToNewTable I.T.map.toMap cr.sideOut_g) *
      Assn.list pGOut cr.S_g.graph.encode *
      Assn.list pSites cr.S_g.sites *
      Assn.list pKeptV cr.keptV *
      Assn.list pKeptE cr.keptE *
      Assn.list pVInv vInv *
      Assn.list pEInv eInv *
      Assn.list pXg cr.X_sub *
      Assn.list pYg cr.Y_sub *
      Assn.list pMCI0 cr.mCI0 *
      Assn.list pKeptF (keptF.map Fin.val) *
      Assn.list pCycA (C'.map Fin.val) *
      Assn.list pLens [cr.X_sub.length, cr.Y_sub.length] *
      Assn.list pMeta [cr.M_out.F, cr.keptV.length, cr.keptE.length, 2 + 2 * cr.keptE.length] * Q ≤
      Assn.block cur (lpCropCallMainSpace ⟨I, hg, hr0, ptS, ptO, pVM0, pEM0, pMC0⟩) := by
    have b0 : Assn.list cur (cycleMarkArray I.T.map.toMap Γg) ≤ Assn.block cur F :=
      Assn.list_le_block (by simp [cycleMarkArray, F])
    have b1 : Assn.list pTank side * Assn.block (pTank + F) F ≤ Assn.block pTank (F + F) :=
      lpCS_bstep' (Assn.list_le_block (by assumption)) le_rfl rfl
    have b2 : Assn.list pCycA (C'.map Fin.val) ≤ Assn.block pCycA lG :=
      Assn.list_le_block (by simp [C', Map.alignCycleToSide, hΓgL])
    have b3 : Assn.list pKeptF (keptF.map Fin.val) * Assn.free (pKeptF + cr.M_out.F) (F - cr.M_out.F) ≤
        Assn.block pKeptF F := lpC3B1_blk_of_pair (by simp [hKFL]) hMoutF_le
    have b4 : Assn.list pOTN (oldToNewTable I.T.map.toMap cr.sideOut_g) ≤ Assn.block pOTN F :=
      Assn.list_le_block (oldToNewPrefix_length I.T.map.toMap cr.sideOut_g F)
    have b5 : Assn.list pNT0 (mapT0Table cr.M_out.toMap) * Assn.free (pNT0 + cr.M_out.F) (F - cr.M_out.F) ≤
        Assn.block pNT0 F := lpC3B1_blk_of_pair (mapT0Table_length _) hMoutF_le
    have b6 : Assn.list pNT1 (mapT1Table cr.M_out.toMap) * Assn.free (pNT1 + cr.M_out.F) (F - cr.M_out.F) ≤
        Assn.block pNT1 F := lpC3B1_blk_of_pair (mapT1Table_length _) hMoutF_le
    have b7 : Assn.list pNT2 (mapT2Table cr.M_out.toMap) * Assn.free (pNT2 + cr.M_out.F) (F - cr.M_out.F) ≤
        Assn.block pNT2 F := lpC3B1_blk_of_pair (mapT2Table_length _) hMoutF_le
    have b8 : Assn.list pNLab (nodeMapLabTable cr.M_out) * Assn.free (pNLab + cr.M_out.F) (F - cr.M_out.F) ≤
        Assn.block pNLab F := lpC3B1_blk_of_pair (nodeMapLabTable_length _) hMoutF_le
    have b9 : Assn.list pKeptV cr.keptV * Assn.free (pKeptV + cr.keptV.length) (nG - cr.keptV.length) ≤
        Assn.block pKeptV nG := lpC3B1_blk_of_pair rfl hkeptV_le
    have b10 : Assn.list pVInv vInv ≤ Assn.block pVInv nG := Assn.list_le_block (by assumption)
    have b11 : Assn.list pKeptE cr.keptE * Assn.free (pKeptE + cr.keptE.length) (mG - cr.keptE.length) ≤
        Assn.block pKeptE mG := lpC3B1_blk_of_pair rfl hkeptE_le
    have b12 : Assn.list pEInv eInv ≤ Assn.block pEInv mG := Assn.list_le_block (by assumption)
    have b13 : Assn.list pGOut cr.S_g.graph.encode *
        Assn.free (pGOut + (2 + 2 * cr.keptE.length)) (2 + 2 * mG - (2 + 2 * cr.keptE.length)) ≤
        Assn.block pGOut (2 + 2 * mG) := lpC3B1_blk_of_pair hSgG_len (by wr_omega)
    have b14 : Assn.list pSites cr.S_g.sites ≤ Assn.block pSites lG :=
      Assn.list_le_block hSgSites_len
    have b15 : Assn.list pRot (cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)) ≤ Assn.block pRot lG :=
      Assn.list_le_block (by simp [List.length_rotate, hΩgL])
    have b16 : Assn.list pXg cr.X_sub * Assn.free (pXg + cr.X_sub.length) (cr.Ω_g.length - cr.X_sub.length) ≤
        Assn.block pXg lG := by rw [hΩgL]; exact lpC3B1_blk_of_pair rfl hXsub_le
    have b17 : Assn.list pYg cr.Y_sub * Assn.free (pYg + cr.Y_sub.length) (cr.Ω_g.length - cr.Y_sub.length) ≤
        Assn.block pYg lG := by rw [hΩgL]; exact lpC3B1_blk_of_pair rfl hYsub_le
    have b18 : Assn.list pLens [cr.X_sub.length, cr.Y_sub.length] ≤ Assn.block pLens 2 :=
      Assn.list_le_block rfl
    have b19 : Assn.list pMCI0 cr.mCI0 * Assn.free (pMCI0 + cr.keptV.length) (nG - cr.keptV.length) ≤
        Assn.block pMCI0 nG :=
      lpC3B1_blk_of_pair hmCI0Out_len hkeptV_le
    have b20 : Assn.list pMeta [cr.M_out.F, cr.keptV.length, cr.keptE.length, 2 + 2 * cr.keptE.length] ≤
        Assn.block pMeta 4 := Assn.list_le_block rfl
    dsimp only [Q]
    rw [lpC3B1_rearr]
    rw [hsp, show 9 * F + 5 * lG + 3 * nG + 4 * mG + 8 =
      F + (F + F) + lG + F + F + F + F + F + F + nG + nG + mG + mG + (2 + 2 * mG) +
        lG + lG + lG + lG + 2 + nG + 4 by wr_omega]
    exact lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep'
      (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep'
      (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep'
      (lpCS_bstep' (lpCS_bstep' b0 b1 (by wr_omega)) b2 (by wr_omega)) b3 (by wr_omega)) b4 (by wr_omega))
      b5 (by wr_omega)) b6 (by wr_omega)) b7 (by wr_omega)) b8 (by wr_omega)) b9 (by wr_omega)) b10 (by wr_omega))
      b11 (by wr_omega)) b12 (by wr_omega)) b13 (by wr_omega)) b14 (by wr_omega)) b15 (by wr_omega))
      b16 (by wr_omega)) b17 (by wr_omega)) b18 (by wr_omega)) b19 (by wr_omega)) b20 (by wr_omega)
  -- Return
  refine SE.ret (v := cur + 9 * F + 5 * lG + 3 * nG + 4 * mG + 8) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropCallMainSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of inPtr (Assn.le_iSup_of pMD (Assn.le_iSup_of pCD (Assn.le_iSup_of cur
      (Assn.le_iSup_of side (Assn.le_iSup_of vInv (Assn.le_iSup_of eInv
        (Assn.le_iSup_of Q le_rfl)))))))) le_rfl)
  dsimp only [lpCropSetupDesc, lpCropOrientDesc, Q]
  rw [← hFg_def, ← hcr_def, ← hΓg_def]
  sep_entail
  all_goals
    try dsimp only [bandCropCost, peelMapSideCost, peelMapScanCost, peelMapBuildCost,
      markCycleFlagsCost, traceSideScanCost, alignCycleBySideCost, collectKeptFlagsCost,
      copyPeeledTablesCost, rewirePeelT1Cost, cropAscCompactCost, cropCompactGraphCost,
      cropMapIdxSliceCost, cropExtractBanksCost, cropPullVertMaskCost]
    try wr_omega

end MinorDecomp
