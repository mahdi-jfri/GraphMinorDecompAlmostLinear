/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesLeafSpecs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPathsWAux
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1f: Extra-Level Chord Paths `W1, …, W4` (`lhRunSphChordPathsW`)

Verifies `lhRunSphChordPathsW` against the published specification `lhRunSphChordPathsWSpec w`
and linear runtime bound `lhRunSphChordPathsWCost x.idx`
(`Nest/BandAlgoLetterHandleRunSphereChordPiecesLeafSpecs.lean`), using 5 calls:

1. `lhRunSphPrepRays`: extract cycle `C_{g + 1 + (3n + 2)}` and the 8 radial paths of the extra
   level.
2. `lhRunSphContacts`: compute the 8 radial contact indices `ax[0..7]` and vertices `conts[0..7]`.
3. `lhRunSphChordPathsWCutsPos`: compute the 8 radial cuts `f[0..7]` and cycle contact indices
   `pos[0..7]` via the zeroed `N`-word scratch mask `pMask`.
4. `lhRunSphChordPathsWArcs4`: compute the 4 avoiding arcs along `C_{g + 1 + (3n + 2)}` in
   `640 * lenC + 3600` steps.
5. `lhRunSphChordJoin4W`: materialize the 4 joined chord paths `W1, …, W4` tightly into `pWBuf`
   and write their 12 metadata words `[pV, lenV, pE]` at `pOut12`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Build the 4 extra-level chord paths `W1, …, W4` (`lhRunChordPathWDet idx st 0..3`) in the heap
from `hp` and write their 12 summary words `[pV, |verts|, pE]` at `pOut12`. -/
wram_def lhRunSphChordPathsW (prepRaysP contactsP cutsPosP arcs4P join4WP : ℕ)
    (cylPtr, pCrD, pRc0D, pRc1D, hp, pOut12) {
  g := mem[pCrD + 0]
  s := mem[pCrD + 1]
  K := mem[pCrD + 2]
  N := mem[pCrD + 4]
  pPcropA := mem[pCrD + 41]
  r := mem[pPcropA + 0]
  pOmMask := mem[pCrD + 48]
  pB0 := mem[pCrD + 49]
  pSel0 := mem[pRc0D + 18]
  pRailsS0 := mem[pRc0D + 19]
  n8 := mem[pRailsS0 + 0]
  n := n8 / 8
  pSel1 := mem[pRc1D + 18]
  ex := 3 * n + 2
  pMask := hp + 79
  pAx := pMask + N
  pCont := pAx + 8
  pF := pCont + 8
  pPos := pF + 8
  pAv := pPos + 8
  pArcLens := pAv + 6
  pRayBuf := pArcLens + 4
  pArcBuf := prepRaysP(cylPtr, s, K, r, n, g, ex, pSel0, pSel1, pB0, hp, pRayBuf)
  pCV := mem[hp + 0]
  pCE := mem[hp + 1]
  lenC := mem[hp + 2]
  d1 := contactsP(pCV, lenC, pMask, N, hp + 3, hp + 11, pAx, pCont)
  d2 := cutsPosP(pCV, lenC, pMask, pOmMask, hp + 3, hp + 11, pCont, pF, pPos)
  d3 := arcs4P(pCV, pCE, lenC, pPos, pAv, pArcBuf, pArcLens)
  pWBuf := pArcBuf + 4 * (2 * lenC + 1)
  ret := join4WP(hp + 3, hp + 19, pAx, pF, pArcBuf, lenC, pArcLens, pOut12, pWBuf)
  return ret
}

end

attribute [local irreducible] lhRunSphPrepRaysCost lhRunSphContactsCost
  lhRunSphChordPathsWCutsPosCost lhRunSphChordPathsWArcs4Cost lhRunSphChordJoin4WCost
  lhRunSphChordPathsWCost lhRunSphChordPathsWSpace
  letterHandleCropDet letterHandleRectDet lhRunChordPathWDet
  cpwInputRest cpwCropRest cpwRect0Rest cpwRect1Rest
  lhRunSphPrepRing lhRunSphPrepRads lhRunSphPrepRadVPtrs lhRunSphPrepRadEPtrs
  lhRunSphPrepBVals lhRunSphPrepRayOff lhRunSphFourArcsOut
  lhRunSphChordPathsW4 lhRunSphChordPathsWUsed lhRunSphChordPathsWPtrs
  lhRunSphChordPathsWMeta12 lhRunSphChordPathsWAssn

public section

set_option maxHeartbeats 1200000 in
/-- Verification of `lhRunSphChordPathsW` against the published specification
`lhRunSphChordPathsWSpec w` and exact linear cost `lhRunSphChordPathsWCost x.idx`. -/
theorem lhRunSphChordPathsW_meets {w : ℕ} {p : Program}
    {fn prepRaysP contactsP cutsPosP arcs4P join4WP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphChordPathsW prepRaysP contactsP cutsPosP arcs4P join4WP))
    (hPrep : Meets w p prepRaysP ((lhRunSphPrepRaysSpec w).withCost fun x _ =>
      lhRunSphPrepRaysCost x))
    (hCont : Meets w p contactsP ((lhRunSphContactsSpec w).withCost fun x _ =>
      lhRunSphContactsCost x.ciVerts.length x.radVs.flatten.length))
    (hCuts : Meets w p cutsPosP ((lhRunSphChordPathsWCutsPosSpec w).withCost fun x _ =>
      lhRunSphChordPathsWCutsPosCost x.ciVerts.length (x.rads.map Path.verts).flatten.length))
    (hArcs : Meets w p arcs4P ((lhRunSphChordPathsWArcs4Spec w).withCost fun x _ =>
      lhRunSphChordPathsWArcs4Cost x.C.verts.length))
    (hJoin : Meets w p join4WP ((lhRunSphChordJoin4WSpec w).withCost fun x _ =>
      lhRunSphChordJoin4WCost x)) :
    Meets w p fn ((lhRunSphChordPathsWSpec w).withCost fun x _ =>
      lhRunSphChordPathsWCost x.idx) := by
  sep_enter x with hℓ hpre hst hInF hCrF hRc0F hRc1F hHpF hOutF hw128
  rcases x with ⟨idx, st, pIn, pCr, pRc0, pRc1⟩
  dsimp only at hℓ hpre hst hInF hCrF hRc0F hRc1F hHpF hOutF hw128 ⊢
  have pf := lhRunSphChordPathsWFacts_of idx hℓ hpre hst
  wr_set prepIn := lhRunSphCPW_prepIn idx st
  wr_set Ci := lhRunSphPrepRing prepIn
  wr_set rads := lhRunSphPrepRads prepIn
  wr_set rayOff8 := lhRunSphPrepRayOff prepIn 8
  wr_set space := lhRunSphChordPathsWSpace idx
  wr_set NV := idx.S.graph.n
  wr_set lenCV := Ci.verts.length
  wr_set aMask := hp + 79
  wr_set aAx := aMask + NV
  wr_set aCont := aAx + 8
  wr_set aF := aCont + 8
  wr_set aPos := aF + 8
  wr_set aAv := aPos + 8
  wr_set aArcLens := aAv + 6
  wr_set aRayBuf := aArcLens + 4
  wr_set aArcBuf := aRayBuf + rayOff8
  wr_set aWBuf := aArcBuf + 4 * (2 * lenCV + 1)
  wr_set joinCap := space - (121 + NV + rayOff8 + 4 * (2 * lenCV + 1))
  wr_set maskCi := markListMask NV Ci.verts
  wr_set axList := (rads.map Path.verts).map (lastIdxInMask maskCi)
  wr_set contList := (rads.map Path.verts).map fun vs => vs.getD (lastIdxInMask maskCi vs) 0
  wr_set fsList := rads.map fun P => bandCutDet P (letterHandleCropDet idx).ring.omMask
  wr_set posList := contList.map fun u => Ci.verts.idxOf u
  wr_set ar4 := lhRunSphFourArcsOut Ci contList
  wr_set radVP := lhRunSphPrepRadVPtrs prepIn aRayBuf
  wr_set radEP := lhRunSphPrepRadEPtrs prepIn aRayBuf
  wr_set joinIn := lhRunSphCPW_joinIn idx st aRayBuf
  have hPrepLit : (⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n,
      (letterHandleCropDet idx).ring.g, 3 * idx.n + 2, (lhRcD idx st 0).selAll,
      (lhRcD idx st 1).selAll, (letterHandleCropDet idx).ring.b0, rayOff8⟩ :
      LhRunSphPrepRaysInput) = prepIn := by
    dsimp only [prepIn, rayOff8, lhRunSphCPW_prepIn, lhRunSphCPW_prepBase]
    congr 1
    unfold lhRunSphPrepRayOff lhRunSphPrepRing lhRunSphPrepRads lhRunSphPrepRayIdxs
    rfl
  have hCapEq : prepIn.cap = lhRunSphPrepRayOff prepIn 8 := by
    dsimp only [prepIn, lhRunSphCPW_prepIn, lhRunSphCPW_prepBase]
    unfold lhRunSphPrepRayOff lhRunSphPrepRing lhRunSphPrepRads lhRunSphPrepRayIdxs
    rfl
  have hLenCVEq : (lhRunSphPrepRing prepIn).verts.length = lenCV := rfl
  have hJoinLit : (⟨rads, radVP, radEP, axList, fsList, ar4, lenCV, joinCap⟩ :
      LhRunSphChordJoin4WInput) = joinIn := rfl
  have hSp : 121 + NV + rayOff8 + 4 * (2 * lenCV + 1) + lhRunSphChordPathsWUsed joinIn ≤ space :=
    pf.hSpace_le aRayBuf
  have hPreUsedLe : 121 + NV + rayOff8 + 4 * (2 * lenCV + 1) ≤ space := by wr_omega
  have hUsedWLe : lhRunSphChordPathsWUsed joinIn ≤ joinCap := by wr_omega
  -- Split the four read-only table bundles and the workspace buffer
  sep_apply cpwInputTabs_split idx pIn
  sep_apply cpwCropTabs_split idx pCr
  sep_apply cpwRect0Tabs_split idx.S.graph (lhRcD idx st 0) pRc0
  sep_apply cpwRect1Tabs_split idx.S.graph (lhRcD idx st 1) pRc1
  sep_apply cpw_free_split hp NV rayOff8 lenCV space hPreUsedLe
  sep_apply (show Assn.list pIn.cylPtr idx.cylEnc =
      Assn.list pIn.cylPtr (encParts (lhRunSphMain_cylPs idx)) by rw [← pf.hcylEnc])
  -- Extract fit bounds and descriptor element equations, then clear heavy `Fits`
  have hCrDLen : (pCr.desc idx).length = 52 := rfl
  have hRc0DLen : (pRc0.desc (lhRcD idx st 0)).length = 38 := rfl
  have hRc1DLen : (pRc1.desc (lhRcD idx st 1)).length = 38 := rfl
  have hCrF_desc : pCr.pDesc + 52 < 2 ^ w := hCrF.1
  have hCrF_pcA : pCr.pPcropA + ((letterHandleCropDet idx).P_crop 0).encode.length < 2 ^ w :=
    hCrF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCrF_om : pCr.pOmMask + NV < 2 ^ w :=
    hCrF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCrF_b0 : pCr.pB0 + 4 * idx.r < 2 ^ w :=
    hCrF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRc0F_desc : pRc0.pDesc + 38 < 2 ^ w := hRc0F.1
  have hRc0F_sel : pRc0.pSelAll + (lhRcD idx st 0).selAll.length < 2 ^ w := hRc0F.2.2.2.1
  have hRc0F_rails : pRc0.pRailsS + (Transaction.mk (lhRcD idx st 0).rails_S).encode.length < 2 ^ w :=
    hRc0F.2.2.2.2.1
  have hRc1F_desc : pRc1.pDesc + 38 < 2 ^ w := hRc1F.1
  have hRc1F_sel : pRc1.pSelAll + (lhRcD idx st 1).selAll.length < 2 ^ w := hRc1F.2.2.2.1
  have hCylFit : pIn.cylPtr + (encParts (lhRunSphMain_cylPs idx)).length < 2 ^ w := by
    have h1 := hInF.1; rwa [← pf.hcylEnc] at h1
  have h8nLt : 8 * idx.n < 2 ^ w := by have := pf.hSel0Len; wr_omega
  have h4rLt : 4 * idx.r < 2 ^ w := by wr_omega
  have hCylPsLt : 9 + 2 * idx.s + 2 * idx.K < 2 ^ w := by
    have hlen := encParts_length (lhRunSphMain_cylPs idx)
    have hcl := pf.hCylLen
    wr_omega
  have hpcLen : 0 < ((letterHandleCropDet idx).P_crop 0).encode.length := pf.hpCrop0.1
  have hrsLen : 0 < (Transaction.mk (lhRcD idx st 0).rails_S).encode.length := pf.hRails0.1
  have hpc0 : ((letterHandleCropDet idx).P_crop 0).encode[0]'hpcLen = idx.r :=
    (List.getD_eq_getElem _ 0 hpcLen).symm.trans pf.hpCrop0.2
  have hr0 : (Transaction.mk (lhRcD idx st 0).rails_S).encode[0]'hrsLen = 8 * idx.n :=
    (List.getD_eq_getElem _ 0 hrsLen).symm.trans pf.hRails0.2
  have hDc0 : (pCr.desc idx)[0]'(by wr_omega) = (letterHandleCropDet idx).ring.g := rfl
  have hDc1 : (pCr.desc idx)[1]'(by wr_omega) = idx.s := rfl
  have hDc2 : (pCr.desc idx)[2]'(by wr_omega) = idx.K := rfl
  have hDc4 : (pCr.desc idx)[4]'(by wr_omega) = NV := rfl
  have hDc41 : (pCr.desc idx)[41]'(by wr_omega) = pCr.pPcropA := rfl
  have hDc48 : (pCr.desc idx)[48]'(by wr_omega) = pCr.pOmMask := rfl
  have hDc49 : (pCr.desc idx)[49]'(by wr_omega) = pCr.pB0 := rfl
  have hD0_18 : (pRc0.desc (lhRcD idx st 0))[18]'(by wr_omega) = pRc0.pSelAll := rfl
  have hD0_19 : (pRc0.desc (lhRcD idx st 0))[19]'(by wr_omega) = pRc0.pRailsS := rfl
  have hD1_18 : (pRc1.desc (lhRcD idx st 1))[18]'(by wr_omega) = pRc1.pSelAll := rfl
  clear hInF hCrF hRc0F hRc1F hℓ hpre hst
  -- Step through the 22 straight-line setup instructions
  sep_step; rw [hDc0] at hg
  sep_step; rw [hDc1] at hs
  sep_step; rw [hDc2] at hK
  sep_step; rw [hDc4] at hN
  sep_step; rw [hDc41] at hpPcropA; subst hpPcropA
  sep_step; rw [hpc0] at hr
  sep_step; rw [hDc48] at hpOmMask
  sep_step; rw [hDc49] at hpB0
  sep_step; rw [hD0_18] at hpSel0
  sep_step; rw [hD0_19] at hpRailsS0; subst hpRailsS0
  sep_step; rw [hr0] at hn8; subst hn8
  sep_step
  rw [show 8 * idx.n / 8 = idx.n by wr_omega] at hn
  sep_step; rw [hD1_18] at hpSel1
  subst hg hs hK hN hr hpOmMask hpB0 hpSel0 hpSel1 hn
  iterate 9 sep_step
  subst hex hpAx hpF hpAv hpRayBuf
  -- Call 1: lhRunSphPrepRays
  have hPrepVal : LhRunSphPrepRaysValid w
      ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n,
       (letterHandleCropDet idx).ring.g, 3 * idx.n + 2, (lhRcD idx st 0).selAll,
       (lhRcD idx st 1).selAll, (letterHandleCropDet idx).ring.b0, rayOff8⟩
      pIn.cylPtr pRc0.pSelAll pRc1.pSelAll pCr.pB0 hp aRayBuf := by
    refine ⟨?_, ?_, ?_, ?_, pf.hSelLt, pf.h4rK, by dsimp only; rw [pf.hb0Len], ?_,
      by dsimp only; rw [hPrepLit], hCylFit, hRc0F_sel, hRc1F_sel,
      by dsimp only; rw [pf.hb0Len]; exact hCrF_b0,
      by wr_omega, by dsimp only; wr_omega,
      ⟨h8nLt, hCylPsLt, h4rLt, by wr_omega⟩⟩
    · dsimp only; rw [pf.hCylLen]; have := pf.hg_room; wr_omega
    · dsimp only; rw [pf.hCylLen]; have := pf.hg_room; wr_omega
    · dsimp only; have := pf.hSel0Len; have := pf.hn10; wr_omega
    · dsimp only; have := pf.hSel1Len; have := pf.hn10; wr_omega
    · dsimp only; rw [pf.hCylLen]; wr_omega
  sep_step from (⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n,
      (letterHandleCropDet idx).ring.g, 3 * idx.n + 2, (lhRcD idx st 0).selAll,
      (lhRcD idx st 1).selAll, (letterHandleCropDet idx).ring.b0, rayOff8⟩ :
      LhRunSphPrepRaysInput)
  rw [hPrepLit] at *
  -- Read pCV, pCE, lenC from hp[0..2]
  iterate 3 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpCV hpCE hlenC
  subst hpArcBuf hpCV hpCE hlenC
  have hRadVFit := cpw_radVFit prepIn aRayBuf w (by wr_omega)
  have hRadEFit := cpw_radEFit prepIn aRayBuf w (by wr_omega)
  have hR8 : rads.length = 8 := by unfold rads lhRunSphPrepRads lhRunSphPrepRayIdxs; rfl
  have hRVP8 : radVP.length = 8 := by unfold radVP lhRunSphPrepRadVPtrs; simp
  have hREP8 : radEP.length = 8 := by unfold radEP lhRunSphPrepRadEPtrs; simp
  -- Call 2: lhRunSphContacts
  have hContVal : LhRunSphContactsValid w ⟨Ci.verts, NV, rads.map Path.verts, radVP⟩
      aRayBuf aMask (hp + 3) (hp + 11) aAx aCont := by
    refine ⟨by dsimp only; simp [hR8], hRVP8, fun j hj => ?_, pf.hCiLt, fun j hj => ?_,
      by dsimp only; wr_omega, by dsimp only; wr_omega, by wr_omega, by wr_omega,
      fun j hj => ?_, by wr_omega, by wr_omega, by wr_omega⟩
    · dsimp only
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hR8]; wr_omega), List.getElem_map,
        ← List.getD_eq_getElem _ ⟨[], []⟩ (by wr_omega)]
      exact pf.hRadPos j hj
    · dsimp only
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hR8]; wr_omega), List.getElem_map,
        ← List.getD_eq_getElem _ ⟨[], []⟩ (by wr_omega)]
      exact pf.hRadLt j hj
    · dsimp only
      rw [List.getD_eq_getElem (rads.map Path.verts) [] (by rw [List.length_map, hR8]; wr_omega),
        List.getElem_map, ← List.getD_eq_getElem rads ⟨[], []⟩ (by wr_omega)]
      exact hRadVFit j hj
  sep_step from (⟨Ci.verts, NV, rads.map Path.verts, radVP⟩ : LhRunSphContactsInput)
  -- Call 3: lhRunSphChordPathsWCutsPos
  have hCutsVal : LhRunSphChordPathsWCutsPosValid w
      ⟨Ci.verts, NV, (letterHandleCropDet idx).ring.omMask, rads, radVP, contList⟩
      aRayBuf aMask pCr.pOmMask (hp + 3) (hp + 11) aCont aF aPos := by
    refine ⟨pf.hCiNodup, pf.hCiLt, hR8, hRVP8, by dsimp only; simp [contList, hR8],
      pf.hContMem, fun j hj v hv => by dsimp only; rw [pf.homLen]; exact pf.hRadLt j hj v hv,
      by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; rw [pf.homLen]; exact hCrF_om,
      by wr_omega, by wr_omega, hRadVFit,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
  sep_step from (⟨Ci.verts, NV, (letterHandleCropDet idx).ring.omMask, rads, radVP, contList⟩ :
      LhRunSphChordPathsWCutsPosInput)
  -- Call 4: lhRunSphChordPathsWArcs4
  have hArcsVal : LhRunSphChordPathsWArcs4Valid w ⟨Ci, contList, posList⟩
      aRayBuf (aRayBuf + lenCV) aPos aAv aArcBuf aArcLens := by
    have hC8 : contList.length = 8 := by simp [contList, hR8]
    refine ⟨pf.hCiNodup, pf.hCiEL, pf.hCiPos, hC8, by dsimp only; simp [posList, hC8],
      fun j hj => ?_, fun j hj => ?_,
      by dsimp only; wr_omega, by dsimp only; wr_omega, by wr_omega, by wr_omega,
      by dsimp only; wr_omega, by wr_omega, by dsimp only; wr_omega, by wr_omega⟩
    · dsimp only
      have hmem : contList.getD j 0 ∈ Ci.verts := pf.hContMem j hj
      rw [show posList.getD j 0 = Ci.verts.idxOf (contList.getD j 0) by
        rw [List.getD_eq_getElem _ _ (by simp [posList, hC8]; wr_omega), List.getElem_map,
          List.getD_eq_getElem _ _ (by wr_omega)]]
      exact List.idxOf_lt_length_of_mem hmem
    · dsimp only
      have hmem : contList.getD j 0 ∈ Ci.verts := pf.hContMem j hj
      rw [show posList.getD j 0 = Ci.verts.idxOf (contList.getD j 0) by
        rw [List.getD_eq_getElem _ _ (by simp [posList, hC8]; wr_omega), List.getElem_map,
          List.getD_eq_getElem _ _ (by wr_omega)],
        List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]
  sep_step from (⟨Ci, contList, posList⟩ : LhRunSphChordPathsWArcs4Input)
  -- Step `pWBuf := pArcBuf + 4 * (2 * lenC + 1)`
  have hWBufLt : hp + 79 + NV + 8 + 8 + 8 + 8 + 6 + 4 + lhRunSphPrepRayOff prepIn 8 +
      4 * (2 * (lhRunSphPrepRing prepIn).verts.length + 1) < 2 ^ w := by
    change aRayBuf + rayOff8 + 4 * (2 * lenCV + 1) < 2 ^ w; wr_omega
  sep_step
  subst hpWBuf
  -- Call 5: lhRunSphChordJoin4W
  have hJoinVal : LhRunSphChordJoin4WValid w
      ⟨rads, radVP, radEP, axList, fsList, ar4, lenCV, joinCap⟩
      (hp + 3) (hp + 19) aAx aF aArcBuf aArcLens pOut12 aWBuf := by
    refine ⟨hR8, hRVP8, hREP8, by dsimp only; simp [axList, hR8], by dsimp only; simp [fsList, hR8],
      pf.hLegs,
      ⟨by dsimp only [ar4]; wr_omega, by dsimp only [ar4]; wr_omega⟩,
      ⟨by dsimp only [ar4]; wr_omega, by dsimp only [ar4]; wr_omega⟩,
      ⟨by dsimp only [ar4]; wr_omega, by dsimp only [ar4]; wr_omega⟩,
      ⟨by dsimp only [ar4]; wr_omega, by dsimp only [ar4]; wr_omega⟩,
      by dsimp only; rw [hJoinLit]; exact hUsedWLe,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      hRadVFit, hRadEFit, by dsimp only; wr_omega, by wr_omega, hOutF,
      by dsimp only; wr_omega, by wr_omega⟩
  sep_step from (⟨rads, radVP, radEP, axList, fsList, ar4, lenCV, joinCap⟩ :
      LhRunSphChordJoin4WInput)
  rw [hJoinLit] at *
  -- Refold read-only tables and construct exact postcondition
  sep_apply (show Assn.list pIn.cylPtr (encParts (lhRunSphMain_cylPs idx)) =
      Assn.list pIn.cylPtr idx.cylEnc by rw [pf.hcylEnc])
  sep_apply (cpwInputTabs_split idx pIn).symm
  sep_apply (cpwCropTabs_split idx pCr).symm
  sep_apply (cpwRect0Tabs_split idx.S.graph (lhRcD idx st 0) pRc0).symm
  sep_apply (cpwRect1Tabs_split idx.S.graph (lhRcD idx st 1) pRc1).symm
  wr_set usedW := lhRunSphChordPathsWUsed joinIn
  wr_set q := lhRunSphChordPathsWPtrs joinIn aWBuf
  wr_set P := lhRunChordPathWDet idx st
  have hP4 := pf.hPathsEq aRayBuf
  have hAssnEq : lhRunSphChordPathsWAssn joinIn aWBuf =
      lhRunPaths4Assn (P 0) (P 1) (P 2) (P 3) q := by
    unfold lhRunSphChordPathsWAssn lhRunPaths4Assn q lhRunSphChordPathsWPtrs
    rw [hP4]; rfl
  have hMetaEq : lhRunSphChordPathsWMeta12 joinIn aWBuf =
      lhRunPaths4Meta (P 0) (P 1) (P 2) (P 3) q := by
    unfold lhRunSphChordPathsWMeta12 lhRunPaths4Meta q lhRunSphChordPathsWPtrs
    rw [hP4]; rfl
  have hIn4 : LhRunPaths4In (P 0) (P 1) (P 2) (P 3) q (aWBuf + usedW) := by
    unfold LhRunPaths4In q usedW lhRunSphChordPathsWPtrs lhRunSphChordPathsWUsed
    rw [hP4]
    dsimp only [P]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    wr_omega
  have hFreeTail : Assn.free (aWBuf + usedW) (joinCap - usedW) =
      Assn.free (aWBuf + usedW) (hp + space - (aWBuf + usedW)) := by
    congr 1; wr_omega
  have hFree0 : Assn.free (aRayBuf + rayOff8) (rayOff8 - rayOff8) = (1 : Assn) := by
    rw [Nat.sub_self]; rfl
  sep_apply hFree0
  sep_apply hAssnEq
  sep_apply congrArg (Assn.list pOut12) hMetaEq
  sep_apply hFreeTail
  let junk : Assn :=
    Assn.list hp [aRayBuf, aRayBuf + lenCV, lenCV] *
    Assn.list (hp + 3) radVP *
    Assn.list (hp + 11) ((rads.map Path.verts).map List.length) *
    Assn.list (hp + 19) radEP *
    Assn.list (hp + 27) (lhRunSphPrepBVals prepIn) *
    Assn.block (hp + 35) 44 *
    Assn.list aMask (List.replicate NV 0) *
    Assn.list aAx axList *
    Assn.list aCont contList *
    Assn.list aF fsList *
    Assn.list aPos posList *
    Assn.block aAv 6 *
    Assn.list aArcLens [ar4.1.edges.length, ar4.2.1.edges.length,
      ar4.2.2.1.edges.length, ar4.2.2.2.edges.length] *
    Assn.list aRayBuf Ci.verts *
    Assn.list (aRayBuf + lenCV) Ci.edges *
    lhRunListArrAssn radVP (rads.map Path.verts) *
    lhRunListArrAssn radEP (rads.map Path.edges) *
    lhRunSphFourArcsAssn aArcBuf lenCV ar4
  have hJunkLe : lhRunPaths4Assn (P 0) (P 1) (P 2) (P 3) q * junk ≤
      Assn.block hp (aWBuf + usedW - hp) := by
    have hJ := cpw_junk_le_block prepIn hCapEq hp NV axList contList fsList posList ar4
      (by simp [axList, hR8]) (by simp [contList, hR8]) (by simp [fsList, hR8])
      (by simp [posList, contList, hR8])
      ⟨by dsimp only [ar4]; wr_omega, by dsimp only [ar4]; wr_omega⟩
      ⟨by dsimp only [ar4]; wr_omega, by dsimp only [ar4]; wr_omega⟩
      ⟨by dsimp only [ar4]; wr_omega, by dsimp only [ar4]; wr_omega⟩
      ⟨by dsimp only [ar4]; wr_omega, by dsimp only [ar4]; wr_omega⟩
    have hW := cpw_paths4_le_block joinIn aWBuf
    rw [hAssnEq] at hW
    calc lhRunPaths4Assn (P 0) (P 1) (P 2) (P 3) q * junk
          = junk * lhRunPaths4Assn (P 0) (P 1) (P 2) (P 3) q := mul_comm _ _
      _ ≤ Assn.block hp (121 + NV + rayOff8 + 4 * (2 * lenCV + 1)) *
            Assn.block aWBuf usedW := Assn.mul_le_mul_of_le hJ hW
      _ = Assn.block hp (aWBuf + usedW - hp) := by
          rw [lhRunSph_block_add_eq (by wr_omega)]
          congr 1; wr_omega
  have hCostTot :
      lhRunSphPrepRaysCost prepIn +
      lhRunSphContactsCost Ci.verts.length (rads.map Path.verts).flatten.length +
      lhRunSphChordPathsWCutsPosCost Ci.verts.length (rads.map Path.verts).flatten.length +
      lhRunSphChordPathsWArcs4Cost Ci.verts.length +
      lhRunSphChordJoin4WCost joinIn + 1000 ≤
      lhRunSphChordPathsWCost idx := pf.hCost_le aRayBuf
  refine SE.ret (v := aWBuf + usedW) (n := 2)
    ((EvalsTo.reg _).congr_val (by simp [argRegs]; wr_omega)) rfl rfl ?_
  sep_exists hp, pOut12, q, junk
  dsimp only [junk]
  sep_entail

end

end MinorDecomp
