/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresPost
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresCap
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSphAt
public import MinorDecomp.Nest.BandAlgoPlanarRunHostAt
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) of the Planar Picture (`lpRunSpheresHost`)

Stage (e) cuts the memory from `hp` into the descriptor, the slots of the two spheres, the slots
of the host and the block of the band outputs. It computes the slot size, peels the two spheres,
peels the host, writes the band outputs and then the descriptor. Each part is a procedure with
its own spec, so this proof only passes the tables from one part to the next. At the end, the
tables are the tables of stage (e) at the pointers `lpRunSpheresPtrsOf` (`lpRunSpheresTabs_eq`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-- The words of stage (e), cut into the descriptor, the two spheres, the host and the band. -/
theorem lpRunSpheres_free (hp S nI gn gm g0 g1 : ℕ) :
    Assn.free hp (67 + 2 * lpRunSphSpace S nI gn gm + 34 * S + lpRunBandSpace gn gm nI g0 g1) =
      Assn.free hp 67 * Assn.free (hp + 67) (lpRunSphSpace S nI gn gm) *
      Assn.free (hp + 67 + lpRunSphSpace S nI gn gm) (lpRunSphSpace S nI gn gm) *
      Assn.free (hp + 67 + lpRunSphSpace S nI gn gm + lpRunSphSpace S nI gn gm) (34 * S) *
      Assn.free (hp + 67 + lpRunSphSpace S nI gn gm + lpRunSphSpace S nI gn gm + 34 * S)
        (lpRunBandSpace gn gm nI g0 g1) := by
  rw [two_mul, ← Nat.add_assoc, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  simp only [Nat.add_assoc]

/-- The words of stage (e) at the slot size `z.S`. -/
theorem lpRunSpheresSpace_eq (z : LpRunSphStIn) (hzS : z.S = lpRunSpheresCapOf z.I z.st) :
    lpRunSpheresSpace z.I z.st = 67 + 2 * lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m +
      34 * z.S + lpRunBandSpace z.I.S.graph.n z.I.S.graph.m z.I.n (z.I.nG ⟨0, by decide⟩)
        (z.I.nG ⟨1, by decide⟩) := by
  rw [hzS]
  rfl

set_option maxHeartbeats 1000000 in
/-- The facts that the parts of stage (e) need, when the slots start at `b0 = hp + 67`, `b1`,
`bh` and `q` one after the other. -/
theorem lpRunSpheresHost_parts {w : ℕ} (z : LpRunSphStIn) (ptCrop : LpRunCropPtrs)
    (ptRect : LpRunRectPtrs) (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs)
    (pIn hp b0 b1 bh q : ℕ) (hzS : z.S = lpRunSpheresCapOf z.I z.st)
    (hok0 : (z.sph 0).Ok) (hok1 : (z.sph 1).Ok) (hokh : z.host.Ok)
    (hends : z.rc2.x1 < z.I.S.graph.n ∧ z.rc2.xR < z.I.S.graph.n ∧ z.rc2.yR < z.I.S.graph.n ∧
      z.rc2.y1 < z.I.S.graph.n)
    (hst : LpRunSphStFits z w ptRect ptRef ptCyc) (hfC : ptCrop.Fits z.I w)
    (hpI : pIn + z.I.enc.length < 2 ^ w) (hsp : hp + lpRunSpheresSpace z.I z.st < 2 ^ w)
    (hb0 : b0 = hp + 67) (hb1 : b1 = b0 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m)
    (hbh : bh = b1 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m)
    (hq : q = bh + 34 * z.S) :
    lpRunSpheresCapOf z.I z.st < 2 ^ w ∧ 40 < 2 ^ w ∧
      (z.sph 0).cStart < 2 ^ w ∧ (z.sph 0).cEnd < 2 ^ w ∧
      (z.sph 1).cStart < 2 ^ w ∧ (z.sph 1).cEnd < 2 ^ w ∧
      b0 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m < 2 ^ w ∧
      b1 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m < 2 ^ w ∧
      b0 + 26 * z.S + z.host.sh.sph0.topList.length < 2 ^ w ∧
      b1 + 26 * z.S + z.host.sh.sph1.topList.length < 2 ^ w ∧
      bh + 34 * z.S < 2 ^ w ∧
      LpRunSpheresBandAtFits z w pIn b0 b1 q ptCrop ptRect ptRef ptCyc ∧
      LpRunSpheresDescAtFits z w pIn hp b0 b1 bh q ptRect ptRef ptCyc ∧
      (lpRunSpheresPtrsOf z hp b0 b1 bh q).Fits z.I z.st w := by
  have hS := lpRunSpheresSpace_eq z hzS
  obtain ⟨hn0, -, -, hS0⟩ := z.sph_dims 0
  obtain ⟨-, -, -, hS1⟩ := z.sph_dims 1
  have hSE0 := hok0.hSE
  rw [hS0] at hSE0
  have hSE1 := hok1.hSE
  rw [hS1] at hSE1
  have hi0 : (z.sph 0).inSide = z.rc2.inR := by rw [LpRunSphStIn.sph, ite_eq_left rfl]
  have hg0 : (z.sph 0).inGap = z.rb.inG1 := by rw [LpRunSphStIn.sph, ite_eq_left rfl]
  have hi1 : (z.sph 1).inSide = z.rc2.inL := by rw [LpRunSphStIn.sph, ite_eq_right one_ne_zero]
  have hg1 : (z.sph 1).inGap = z.rb.inG2 := by rw [LpRunSphStIn.sph, ite_eq_right one_ne_zero]
  have hSO0 := hok0.hSO
  rw [hS0, hi0, hg0] at hSO0
  have hSO1 := hok1.hSO
  rw [hS1, hi1, hg1] at hSO1
  have hSL : 3 * z.I.n + 3 ≤ z.S := by
    have h := hok0.hSL
    rw [hn0, hS0] at h
    exact h
  have hmC : 2 * z.host.sh.sph0.topList.length + 4 + (2 * z.host.sh.sph1.topList.length + 4) ≤
      z.S := le_trans (by wr_omega) hokh.hmC
  have hgn : z.I.S.graph.n ≤ (3 * z.I.n + 2) * z.I.S.graph.n := Nat.le_mul_of_pos_left _ (by wr_omega)
  have h31 : 31 * z.S + z.I.S.graph.n ≤ lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m := by
    unfold lpRunSphSpace
    wr_omega
  have hcap : lpRunSpheresCapOf z.I z.st = z.S := hzS.symm
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hends
  have hfits := lpRunSpheresPtrsOf_fits (w := w) z hp b0 b1 bh q hok0 hok1 hokh (by wr_omega)
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
  obtain ⟨hR, hF, hY, hL⟩ := hst
  have hs0 : (z.sph 0).cStart = z.rc2.xR := by rw [LpRunSphStIn.sph, ite_eq_left rfl]
  have he0 : (z.sph 0).cEnd = z.rc2.yR := by rw [LpRunSphStIn.sph, ite_eq_left rfl]
  have hs1 : (z.sph 1).cStart = z.rc2.y1 := by rw [LpRunSphStIn.sph, ite_eq_right one_ne_zero]
  have he1 : (z.sph 1).cEnd = z.rc2.x1 := by rw [LpRunSphStIn.sph, ite_eq_right one_ne_zero]
  rw [hs0, he0, hs1, he1]
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, ?_, ?_, hfits⟩
  · exact ⟨by wr_omega, by wr_omega, hSE0, hSE1, hSO0, hSO1, by wr_omega, hfC, hR, hF, hY, hpI, by wr_omega⟩
  · exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, ⟨hR, hF, hY, hL⟩, hpI, by wr_omega, by wr_omega⟩

/-- The time of stage (e) as the times of its parts. -/
theorem lpRunSpheresHostCost_eq (z : LpRunSphStIn) (hzS : z.S = lpRunSpheresCapOf z.I z.st) :
    lpRunSpheresHostCost z.I z.st = 2 * (lpRunSpheresSphCost z.S z.I.n + 400) +
      (lpRunHostCost z.host + 200) + lpRunSpheresBandCost z.band + 2000 := by
  simp only [lpRunSpheresHostCost]
  rw [dite_eq_left z.hout, lpRunBandData_eq, ← hzS]

/-- The tables of one sphere that the band outputs read, from the tables that the sphere peel
leaves. -/
theorem lpRunSphBandTabs_fold (x : LpRunSphIn) (S b : ℕ) :
    lpRunSphTabs x.pl.sp (x.ptrsAt b) x.pl.ch *
      lpRunSphMapTabs x.pl.sp.M (b + 9 * S) (b + 10 * S) (b + 11 * S) (b + 12 * S) *
      Assn.list (b + 14 * S) [x.pl.sp.M.F, x.pl.sp.fOpen, x.pl.sp.fOut, x.pl.sp.cells.length] =
    lpRunSphBandTabs x S b := rfl

/-- The fits of the stage tables of stages (b) to (d), from the four facts of the spec. -/
theorem lpRunSphStFits_mk {w : ℕ} (z : LpRunSphStIn) (ptRect : LpRunRectPtrs)
    (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs) (hR : ptRect.Fits z.I z.st w)
    (hF : ptRef.Fits z.I z.st w) (hY : ptCyc.Fits z.I z.st w)
    (hL : z.surfCh.length = 10 * z.rb.surfCells.length) :
    LpRunSphStFits z w ptRect ptRef ptCyc :=
  ⟨hR, hF, hY, hL⟩

attribute [local irreducible] LpRunCropPtrs.Fits LpRunRectPtrs.Fits LpRunRefBandPtrs.Fits
  LpRunCyclesPtrs.Fits LpRunSpheresPtrs.Fits LpRunSphStFits LpRunSpheresBandAtFits
  LpRunSpheresDescAtFits

set_option maxHeartbeats 2000000 in
/-- Stage (e) meets its spec. -/
public theorem lpRunSpheresHost_meets {w : ℕ} {p : Program}
    {fn capP sphAtP hostAtP bandAtP descAtP : ℕ}
    (hpr : p.procs[fn]? = some (lpRunSpheresHost capP sphAtP hostAtP bandAtP descAtP))
    (hca : Meets w p capP ((lpRunSpheresCapSpec w).withCost fun _ _ => lpRunSpheresCapCost))
    (hsa : Meets w p sphAtP ((lpRunSpheresSphAtSpec w).withCost fun x _ =>
      lpRunSpheresSphAtCost x.1.S x.1.I.n))
    (hha : Meets w p hostAtP ((lpRunHostAtSpec w).withCost fun x _ => lpRunHostAtCost x.1))
    (hba : Meets w p bandAtP ((lpRunSpheresBandAtSpec w).withCost fun x _ =>
      lpRunSpheresBandAtCost x.1))
    (hda : Meets w p descAtP ((lpRunSpheresDescAtSpec w).withCost fun _ _ =>
      lpRunSpheresDescAtCost)) :
    Meets w p fn ((lpRunSpheresHostSpec w).withCost fun x _ =>
      lpRunSpheresHostCost x.1 x.2.1) := by
  sep_enter ⟨I, st, inPtr, ptCrop, ptRect, ptRef, ptCyc, surfCh⟩ with hF hlen hfC hfR hfF hfY hpI
    hsp
  obtain ⟨hout, hok0, hok1, hokh, hband, hends, hch0, hch1⟩ := hF
  sep_apply (show lpRunRectTabs I st ptRect * lpRunRefBandTabs I st ptRef surfCh *
      lpRunCyclesTabs I st ptCyc = lpRunSphStTabs (lpRunSphZ I st surfCh hout) ptRect ptRef ptCyc
    from rfl)
  have hzS : (lpRunSphZ I st surfCh hout).S =
      lpRunSpheresCapOf (lpRunSphZ I st surfCh hout).I (lpRunSphZ I st surfCh hout).st := rfl
  have hzI : (lpRunSphZ I st surfCh hout).I = I := rfl
  have hzst : (lpRunSphZ I st surfCh hout).st = st := rfl
  have hzc : (lpRunSphZ I st surfCh hout).surfCh = surfCh := rfl
  generalize lpRunSphZ I st surfCh hout = z at *
  subst hzI hzst hzc
  rw [lpRunBandData_eq] at hband
  have hst : LpRunSphStFits z w ptRect ptRef ptCyc := lpRunSphStFits_mk z ptRect ptRef ptCyc hfR
    hfF hfY hlen
  clear hlen hfR hfF hfY
  rw [lpRunSpheresHostCost_eq z hzS, lpRunSpheresSpace_eq z hzS]
  rw [lpRunSpheresSpace_eq z hzS] at hsp
  sep_apply (lpRunSpheres_free hp z.S z.I.n z.I.S.graph.n z.I.S.graph.m (z.I.nG ⟨0, by decide⟩)
    (z.I.nG ⟨1, by decide⟩))
  obtain ⟨hcap, hw40, hcs0, hce0, hcs1, hce1, hB0, hB1, ht0, ht1, hBH, hfB, hfD, hfP⟩ :=
    lpRunSpheresHost_parts z ptCrop ptRect ptRef ptCyc inPtr hp (hp + 67)
      (hp + 67 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m)
      (hp + 67 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m +
        lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m)
      (hp + 67 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m +
        lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m + 34 * z.S)
      hzS hok0 hok1 hokh hends hst hfC hpI (by rw [lpRunSpheresSpace_eq z hzS]; exact hsp)
      rfl rfl rfl rfl
  have hszE : lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m = 31 * z.S +
      (3 * z.I.n + 2) * z.I.S.graph.n + (3 * z.I.n + 2) * z.I.S.graph.m +
      (3 * z.I.n + 2) * z.I.S.graph.n + (3 * z.I.n + 2) * z.I.S.graph.m +
      (3 * z.I.n + 2) * (5 * z.S) := rfl
  have hSL : 3 * z.I.n + 3 ≤ z.S := by
    obtain ⟨hn0, -, -, hS0⟩ := z.sph_dims 0
    have h := hok0.hSL
    rw [hn0, hS0] at h
    exact h
  have h31 : 31 * z.S ≤ lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m := by
    rw [hszE]
    wr_omega
  sep_step from (z, ptRect, ptRef, ptCyc)
  clear hca
  subst hS
  rw [← hzS]
  sep_step
  rw [← hszE] at hsz
  subst hsz
  iterate 4 sep_step
  subst hq hbh hb1
  sep_step from (z, 0, ptRect, ptRef, ptCyc)
  sep_step from (z, 1, ptRect, ptRef, ptCyc)
  clear hsa hok0 hok1 hcs0 hce0 hcs1 hce1 hB0 hB1
  sep_apply (show Assn.list (hp + 67 + 26 * z.S) (z.sph 0).pl.sp.topList =
      Assn.list (hp + 67 + 26 * z.S) z.host.sh.sph0.topList by rw [lpRunHostZ_sph0])
  sep_apply (show Assn.list (hp + 67 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m +
      26 * z.S) (z.sph 1).pl.sp.topList =
      Assn.list (hp + 67 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m + 26 * z.S)
        z.host.sh.sph1.topList by rw [lpRunHostZ_sph1])
  sep_step from (z, ptRect, ptRef, ptCyc)
  clear hha hokh ht0 ht1 hBH
  sep_apply (lpRunSphBandTabs_fold (z.sph 0) z.S (hp + 67))
  sep_apply (lpRunSphBandTabs_fold (z.sph 1) z.S
    (hp + 67 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m))
  sep_step from (z, ptCrop, ptRect, ptRef, ptCyc)
  clear hba hband hfB
  unfold lpRunSphBandTabs
  sep_step from (z, ptRect, ptRef, ptCyc, z.host.sh.hole0, z.host.sh.hole1)
  clear hda hfD hst hfC hcap hw40 h31 hSL hszE
  subst hhl
  sep_step
  have hret : r = hp + lpRunSpheresSpace z.I z.st := by
    rw [hr, lpRunSpheresSpace_eq z hzS]
    wr_omega
  clear hr
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of hp
    (Assn.le_iSup_of (lpRunSpheresPtrsOf z hp (hp + 67)
      (hp + 67 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m)
      (hp + 67 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m +
        lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m)
      (hp + 67 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m +
        lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m + 34 * z.S))
    (Assn.le_iSup_of (z.sph 0).pl.ch (Assn.le_iSup_of (z.sph 1).pl.ch le_rfl)))) le_rfl)
  rw [lpRunSpheresTabs_eq, ← lpRunSpheresDesc_eq z hp _ _ _ _ h_1 h_2,
    show lpRunSphStTabs z ptRect ptRef ptCyc = lpRunRectTabs z.I z.st ptRect *
      lpRunRefBandTabs z.I z.st ptRef z.surfCh * lpRunCyclesTabs z.I z.st ptCyc from rfl]
  unfold lpRunSphMapTabs
  dsimp only [lpRunSpheresSphAtCost, lpRunHostAtCost, lpRunSpheresBandAtCost, lpRunSpheresCapCost,
    lpRunSpheresDescAtCost]
  sep_entail

end MinorDecomp
