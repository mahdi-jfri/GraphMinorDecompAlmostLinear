/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandA1
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Stage (c) Skeleton Dispatch (`BandAlgoPlanarRunRefBandA2a`)

Implements and verifies `lpRunRefBandA2a`, which calls `callSkelP` on the refined annulus
map and Stage (a)/(b) descriptors to produce `inG1`, `inG2`, `B.encode`, and the 8-word
skeleton metadata at `hp + 28`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- 8-word skeleton metadata list written at `c.hp + 28`. -/
def lpRunRefBandSkelMeta (c : LpRunRefBandCoreIn) : List ℕ :=
  let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
  let sR := bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩
  [c.rb.shift, c.rb.inG1.length, c.rb.inG2.length, c.xP.x1_face,
    c.hp + 47 + sA + sR, c.hp + 47 + sA + sR + c.rb.inG1.length,
    c.hp + 47 + sA + sR + c.rb.inG1.length + c.rb.inG2.length, c.rb.B.F]

/-- Explicit linear time bound of `lpRunRefBandA2a`. -/
def lpRunRefBandA2aCost (cr : PlanarCropDet) (rc2 : PlanarRectDet) (rb : PlanarRefBandDet) : ℕ :=
  lpRunRefBandCallSkelCost (lpRunRefBandSkelInputAt cr rc2 rb) + 60

/-- Stage (c) skeleton dispatch: calls `callSkelP` and returns `hpPaste`. -/
wram_def lpRunRefBandA2a (callSkelP : ℕ) (pCropDesc, pRectDesc, hp, hpSkel) {
  pSkelMeta := hp + 28
  hpA := hp + 47
  hpPaste := callSkelP(pCropDesc, pRectDesc, hpA, pSkelMeta, hpSkel)
  return hpPaste
}

/-- Specification of `lpRunRefBandA2a`. -/
def lpRunRefBandA2aSpec (w : ℕ) : Spec (LpRunRefBandCoreIn × LhRunRefOnePtrs) where
  pre := fun (c, poA) args =>
    let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
    let sR := bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩
    let sS := lpRunRefBandSkelSpace (lpRunRefBandSkelInputAt c.cr c.rc2 c.rb)
    ⌜args = [c.ptCrop.pDesc, c.ptRect.pDesc, c.hp, c.hp + 47 + sA + sR] ∧
      LpRunRefBandCoreValid c w ∧
      poA.pT0 + c.rb.M_A.F < 2 ^ w ∧ poA.pT1 + c.rb.M_A.F < 2 ^ w⌝ *
    Assn.list c.ptCrop.pDesc c.cropD * Assn.list c.ptCrop.pOmG c.cr.Ω_g *
    Assn.list c.ptRect.pDesc c.rectD * lpRunRefBandRectSides c.rc2 c.ptRect *
    Assn.list (c.hp + 47) (lpRunRefBandAnnDesc c poA) *
    Assn.list poA.pT0 (mapT0Table c.rb.M_A.toMap) *
    Assn.list poA.pT1 (mapT1Table c.rb.M_A.toMap) *
    Assn.free (c.hp + 28) 8 * Assn.free (c.hp + 47 + sA + sR) sS
  post := fun (c, poA) args ret =>
    let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
    let sR := bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩
    let sS := lpRunRefBandSkelSpace (lpRunRefBandSkelInputAt c.cr c.rc2 c.rb)
    ⌜args = [c.ptCrop.pDesc, c.ptRect.pDesc, c.hp, c.hp + 47 + sA + sR] ∧
      ret = c.hp + 47 + sA + sR + sS⌝ *
    Assn.list c.ptCrop.pDesc c.cropD * Assn.list c.ptCrop.pOmG c.cr.Ω_g *
    Assn.list c.ptRect.pDesc c.rectD * lpRunRefBandRectSides c.rc2 c.ptRect *
    Assn.list (c.hp + 47) (lpRunRefBandAnnDesc c poA) *
    Assn.list poA.pT0 (mapT0Table c.rb.M_A.toMap) *
    Assn.list poA.pT1 (mapT1Table c.rb.M_A.toMap) *
    Assn.list (c.hp + 28) (lpRunRefBandSkelMeta c) *
    Assn.list (c.hp + 47 + sA + sR) c.rb.inG1 *
    Assn.list (c.hp + 47 + sA + sR + c.rb.inG1.length) c.rb.inG2 *
    Assn.list (c.hp + 47 + sA + sR + c.rb.inG1.length + c.rb.inG2.length) c.rb.B.encode

end

private lemma refBandA2a_skel_eqs {cr : PlanarCropDet} {rc2 : PlanarRectDet}
    {rb : PlanarRefBandDet} {xP : LpRunRefBandPasteInput}
    (hrb : rb = planarRefBandDet cr rc2) (hxP : xP = lpRunRefBandPasteInputAt cr rc2 rb)
    {G : Graph} (hF : LpRunRefBandFactsAt G cr rc2) :
    let x := lpRunRefBandSkelInputAt cr rc2 rb
    x.shift = rb.shift ∧ x.inG1 = rb.inG1 ∧ x.inG2 = rb.inG2 ∧
    x.B = rb.B ∧ x.BF = rb.B.F ∧ x.x1Face = xP.x1_face ∧
    x.holeOut < x.M_A.F ∧
    x.inX.length + 2 ≤ x.iYR ∧ x.iYR + x.inY.length + 2 ≤ x.Ω.length ∧
    4 + x.inX.length + x.inG1.length + x.inY.length + x.inG2.length = x.Ω.length ∧
    x.flatL.length = rc2.inX.length + rb.inG1.length + rc2.inY.length +
      rb.inG2.length + rc2.inR.length + rc2.inL.length ∧
    (∀ u ∈ x.flatL, u < G.n) := by
  have hD := lpRunRefBand_det_fields cr rc2
  rw [← hrb] at hD
  have hsh : rb.shift = cr.Ω_g.idxOf rc2.x1 := hD.2.2.2.2.2.2.2.2.1
  have hG1 : rb.inG1 = lcSlice (cr.Ω_g.rotate rb.shift) (rc2.inX.length + 2)
      ((cr.Ω_g.rotate rb.shift).idxOf rc2.yR) := hD.2.2.2.2.2.2.2.2.2.1
  have hG2 : rb.inG2 = (cr.Ω_g.rotate rb.shift).drop
      ((cr.Ω_g.rotate rb.shift).idxOf rc2.yR + rc2.inY.length + 2) := hD.2.2.2.2.2.2.2.2.2.2.1
  have hB : rb.B = planarBandSkelDet rc2.x1 rc2.xR rc2.yR rc2.y1
      rc2.inX rb.inG1 rc2.inY rb.inG2 rc2.inR rc2.inL := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hSlice1 := hF.hSlice1; have hSlice2 := hF.hSlice2; have hOmLenEq := hF.hOmLenEq
  have hHoleLt := hF.hHoleLt; have hFlatLt := hF.hFlatLt; have hB_F := hF.hB_F
  rw [← hrb] at hSlice1 hSlice2 hOmLenEq hHoleLt hFlatLt hB_F
  dsimp only
  wr_set x := lpRunRefBandSkelInputAt cr rc2 rb
  have hx_sh : x.shift = rb.shift := hsh.symm
  have hx_rot : x.rotΩ = cr.Ω_g.rotate rb.shift := by
    dsimp only [LpRunRefBandSkelInput.rotΩ]; rw [hx_sh]; rfl
  have hx_iYR : x.iYR = (cr.Ω_g.rotate rb.shift).idxOf rc2.yR := by
    dsimp only [LpRunRefBandSkelInput.iYR]; rw [hx_rot]; rfl
  have hx_G1 : x.inG1 = rb.inG1 := by
    dsimp only [LpRunRefBandSkelInput.inG1]; rw [hx_rot, hx_iYR, hG1]; rfl
  have hx_G2 : x.inG2 = rb.inG2 := by
    dsimp only [LpRunRefBandSkelInput.inG2]; rw [hx_rot, hx_iYR, hG2]; rfl
  have hx_flat : x.flatL = rc2.inX ++ rb.inG1 ++ rc2.inY ++ rb.inG2 ++ rc2.inR ++ rc2.inL := by
    dsimp only [LpRunRefBandSkelInput.flatL]; rw [hx_G1, hx_G2]; rfl
  have hx_flatL : x.flatL.length = rc2.inX.length + rb.inG1.length + rc2.inY.length +
      rb.inG2.length + rc2.inR.length + rc2.inL.length := by
    rw [hx_flat]; simp only [List.length_append]
  have hx_B : x.B = rb.B := by
    dsimp only [LpRunRefBandSkelInput.B]; rw [hx_G1, hx_G2, hB]; rfl
  have hx_BF : x.BF = rb.B.F := by
    dsimp only [LpRunRefBandSkelInput.BF]; rw [hx_flatL, hB_F]
  have hx_x1f : x.x1Face = xP.x1_face := by
    rw [hxP]; dsimp only [lpRunRefBandPasteInputAt, LpRunRefBandSkelInput.x1Face]
    rw [hx_sh]; rfl
  refine ⟨hx_sh, hx_G1, hx_G2, hx_B, hx_BF, hx_x1f, hHoleLt,
    by rw [hx_iYR]; exact hSlice1, by rw [hx_iYR]; exact hSlice2,
    by rw [hx_G1, hx_G2]; exact hOmLenEq, hx_flatL,
    fun u hu => by rw [hx_flat] at hu; exact hFlatLt u hu⟩

private lemma refBandA2a_bounds {c : LpRunRefBandCoreIn} {w : ℕ}
    (hV : LpRunRefBandCoreValid c w) :
    let x := lpRunRefBandSkelInputAt c.cr c.rc2 c.rb
    let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
    let sR := bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩
    (∀ v ∈ [x.x1, x.xR, x.yR, x.y1], v + 1 < 2 ^ w) ∧
    (∀ u ∈ x.flatL, u + 1 < 2 ^ w) ∧
    c.hp + 47 + 11 < 2 ^ w ∧ c.hp + 28 + 8 < 2 ^ w ∧
    c.hp + 47 + sA + sR + lpRunRefBandSkelSpace x < 2 ^ w ∧
    2 * x.Ω.length < 2 ^ w ∧ x.BF + 4 < 2 ^ w ∧ 49 < 2 ^ w := by
  have hEq := refBandA2a_skel_eqs hV.hrb hV.hxP hV.hF
  have hOmEq := hEq.2.2.2.2.2.2.2.2.2.1
  have hFlatL := hEq.2.2.2.2.2.2.2.2.2.2.1
  have hFlatLt := hEq.2.2.2.2.2.2.2.2.2.2.2
  have hG1 := hEq.2.1; have hG2 := hEq.2.2.1
  have hCnrLt := hV.hF.hCornersLt
  have hSp := hV.hSpaceW
  dsimp only [lpRunRefBandSpaceAt, lpRunRefBandSpaceA] at hSp
  wr_set x := lpRunRefBandSkelInputAt c.cr c.rc2 c.rb
  have hsA : bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩ =
      4 * c.cr.M_out.F + 66 * c.cr.outerCells.length + c.G.n + c.G.m + 11 := rfl
  have hsR : bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩ =
      4 * c.rc2.M_rect.F + 66 * c.rc2.rectCells.length + c.G.n + c.G.m + 11 := rfl
  have hsS : lpRunRefBandSkelSpace x =
      x.inG1.length + x.inG2.length + (1 + 4 * x.BF) + x.Ω.length +
      59 + x.flatL.length + 4 * x.BF := rfl
  refine ⟨fun v hv => by have := hCnrLt v hv; wr_omega,
    fun u hu => by have := hFlatLt u hu; wr_omega,
    by wr_omega, by wr_omega, by wr_omega,
    by have : x.inX.length = c.rc2.inX.length := rfl
       have : x.inY.length = c.rc2.inY.length := rfl
       rw [hG1, hG2] at hOmEq; wr_omega, by wr_omega, by wr_omega⟩

/-- Verification of `lpRunRefBandA2a`. -/
public theorem lpRunRefBandA2a_meets {w : ℕ} {p : Program} {fn callSkelP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandA2a callSkelP))
    (hSkel : Meets w p callSkelP ((lpRunRefBandCallSkelSpec w).withCost fun x _ =>
      lpRunRefBandCallSkelCost x.1)) :
    Meets w p fn ((lpRunRefBandA2aSpec w).withCost fun x _ =>
      lpRunRefBandA2aCost x.1.cr x.1.rc2 x.1.rb) := by
  sep_enter ⟨c, poA⟩ with hV hT0W hT1W
  have hEq := refBandA2a_skel_eqs hV.hrb hV.hxP hV.hF
  have hBd := refBandA2a_bounds hV
  have hcDL := hV.hcSlots.1; have hc0 := hV.hcSlots.2.1
  have hc34 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc35 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrDL := hV.hrSlots.1
  have hr18 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr19 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr20 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr21 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr30 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr31 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr32 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr33 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr34 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr35 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr36 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr37 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcDescW := hV.hcFit.1; have hcOmW := hV.hcFit.2.1
  have hrDescW := hV.hrFit.1
  have hrXW := hV.hrFit.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrRW := hV.hrFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrYW := hV.hrFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrLW := hV.hrFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hx_sh, hx_G1, hx_G2, hx_B, hx_BF, hx_x1f, hHoleLt, hSl1, hSl2, hOmEq, _, _⟩ := hEq
  obtain ⟨hCnrW, hFlatW, hhpAW, hpSMW, hSkelSpW, h2Om, hBFw, h49w⟩ := hBd
  clear hV
  wr_set annD := lpRunRefBandAnnDesc c poA
  have haL : annD.length = 11 := rfl
  have ha2 : annD.getD 2 0 = poA.pT0 := rfl
  have ha3 : annD.getD 3 0 = poA.pT1 := rfl
  have hUnfSides : lpRunRefBandRectSides c.rc2 c.ptRect =
      Assn.list c.ptRect.pInX c.rc2.inX * Assn.list c.ptRect.pInR c.rc2.inR *
      Assn.list c.ptRect.pInY c.rc2.inY * Assn.list c.ptRect.pInL c.rc2.inL := rfl
  dsimp only [lpRunRefBandA2aCost]
  sep_apply hUnfSides
  sep_step; sep_step
  simp only [← hc0, ← hr18, ← hr19, ← hr20, ← hr21, ← ha2, ← ha3]
    at hcOmW hrXW hrRW hrYW hrLW hT0W hT1W ⊢
  dsimp only [lpRunRefBandSkelInputAt]
    at hHoleLt hSl1 hSl2 hOmEq hCnrW hFlatW h2Om hBFw hSkelSpW hx_sh hx_G1 hx_G2 hx_B hx_BF hx_x1f ⊢
  sep_step from (LpRunRefBandSkelInput.mk c.cr.Ω_g c.rb.M_A c.cr.hole_out
    c.rc2.x1 c.rc2.xR c.rc2.yR c.rc2.y1 c.rc2.inX c.rc2.inY c.rc2.inR c.rc2.inL,
    c.cropD, c.rectD, annD)
  try subst hpPaste
  simp only [hc0, hr18, hr19, hr20, hr21, ha2, ha3]
  rw [hx_sh, hx_G1, hx_G2, hx_B, hx_BF, hx_x1f]
  refine SE.ret ((EvalsTo.reg 6).congr_val rfl) rfl rfl ?_
  dsimp only [Spec.withCost, lpRunRefBandA2aSpec, List.foldr, lpRunRefBandRectSides,
    lpRunRefBandSkelMeta, lpRunRefBandSkelInputAt, annD]
  sep_entail
  dsimp [Expr.size]; wr_omega

end MinorDecomp
