/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropS3A2
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Assembly Part 3A: Combined Peel Band & Peel Finish (`BandAlgoLetterHandleRunCropS3A`)

Composes `lhRunCropStage3A1` and `lhRunCropStage3A2` into `lhRunCropStage3A`, returning `hp3a`
with the 18-word handoff table at `hp2`, the 18 live tables `lhRunCropS3ATabs`, and opaque
`junk3a : Assn` bounded by `Assn.block hp2 (hp3a - hp2)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Combined Stage 3A: calls `lhRunCropStage3A1` then `lhRunCropStage3A2`, returning `hp3a`. -/
wram_def lhRunCropStage3A (stage3A1 stage3A2 : ℕ) (pCyl, r, pHdr, pS1, pS2, hp2) {
  fOut := stage3A1(pCyl, r, pHdr, pS1, pS2, hp2 + 18)
  hp3a := stage3A2(pHdr, pS1, pS2, hp2, fOut)
  return hp3a
}

/-- Specification of combined `lhRunCropStage3A`. -/
noncomputable def lhRunCropStage3ASpec (w : ℕ) : Spec LhRunCropStage3AIn where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    ⨆ (pCyl : ℕ) (pHdr : ℕ) (pS1 : ℕ) (pS2 : ℕ) (hp2 : ℕ),
      ⌜args = [pCyl, idx.r, pHdr, pS1, pS2, hp2] ∧
        x.s1.Fits idx w ∧ x.s2.Fits idx w ∧
        pCyl + cylLen < 2 ^ w ∧
        pHdr + 19 < 2 ^ w ∧
        pS1 + 15 < 2 ^ w ∧
        pS2 + 9 < 2 ^ w ∧
        hp2 + lhRunCropS3ASpace cylLen + x.rem < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pS1 x.s1.toList *
      Assn.list pS2 (x.s2.toList idx) *
      lhRunCropS3AMapTabs idx x.s1 *
      lhRunCropS3AS2Tabs idx x.s2 *
      Assn.free hp2 (lhRunCropS3ASpace cylLen + x.rem)
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    let rc := (letterHandleCropDet idx).ring
    let FT := idx.T.map.F
    let n := idx.S.graph.n
    let m := idx.S.graph.m
    ⨆ (pCyl : ℕ) (pHdr : ℕ) (pS1 : ℕ) (pS2 : ℕ) (hp2 : ℕ)
      (s3a : LhRunCropS3APtrs) (side : List ℕ) (vInv : List ℕ) (eInv : List ℕ) (junk3a : Assn),
      ⌜args = [pCyl, idx.r, pHdr, pS1, pS2, hp2] ∧
        hp2 + 18 ≤ ret ∧
        ret ≤ hp2 + lhRunCropS3ASpace cylLen ∧
        s3a.Fits idx w ∧
        side.length = FT ∧
        (∀ z : Fin FT, side.getD z.1 0 = 1 ↔ rc.sideOut_g.getD z.1 0 = 1) ∧
        vInv.length = n ∧ eInv.length = m ∧
        (∀ v < n, rc.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = rc.keptV.idxOf v) ∧
        (∀ e < m, rc.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = rc.keptE.idxOf e) ∧
        (Assn.list hp2 s3a.toList * lhRunCropS3ATabs idx s3a side vInv eInv * junk3a ≤
          Assn.block hp2 (ret - hp2))⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pS1 x.s1.toList *
      Assn.list pS2 (x.s2.toList idx) *
      lhRunCropS3AMapTabs idx x.s1 *
      lhRunCropS3AS2Tabs idx x.s2 *
      Assn.list hp2 s3a.toList *
      lhRunCropS3ATabs idx s3a side vInv eInv *
      junk3a *
      Assn.free ret (hp2 + lhRunCropS3ASpace cylLen + x.rem - ret)

end

private lemma lhRun_s3a_merge_reassoc (hH mid otn lb oh bCyc bKF fLb j1 : Assn) :
    hH * (mid * otn * lb * oh) * (bCyc * bKF * fLb * j1) =
    hH * (mid * bCyc * bKF * otn * (lb * fLb) * oh * j1) := by
  ac_rfl

private lemma lhRun_s3a_pad_lb (p FT fOut : ℕ) (xs : List ℕ)
    (hxs : xs.length = fOut) (hf : fOut ≤ FT) :
    Assn.list p xs * Assn.free (p + fOut) (FT - fOut) ≤ Assn.block p FT := by
  calc _ ≤ Assn.block p fOut * Assn.block (p + fOut) (FT - fOut) :=
        mul_le_mul' (Assn.list_le_block hxs) (Assn.free_le_block _ _)
    _ = Assn.block p FT := by rw [← Assn.block_add, Nat.add_sub_cancel' hf]

set_option maxHeartbeats 400000 in
public theorem lhRunCropStage3A_meets {w : ℕ} {p : Program}
    {fn stage3A1 stage3A2 : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage3A stage3A1 stage3A2))
    (h1 : Meets w p stage3A1 ((lhRunCropStage3A1Spec w).withCost fun x _ =>
      lhRunCropS3A1Cost x.idx.cylEnc.length))
    (h2 : Meets w p stage3A2 ((lhRunCropStage3A2Spec w).withCost fun x _ =>
      lhRunCropS3A2Cost x.idx.cylEnc.length)) :
    Meets w p fn ((lhRunCropStage3ASpec w).withCost fun x _ =>
      lhRunCropS3ACost x.idx.cylEnc.length) := by
  sep_enter x with hS1Fits hS2Fits hpCyl hpHdr hpS1 hpS2 hSpFit h2cyl
  rcases x with ⟨idx, hf, s1, s2, rem⟩
  dsimp only [lhRunCropStage3ASpec, Spec.withCost, lhRunCropS3ASpace, lhRunCropS3ACost] at *
  generalize hcr_def : letterHandleCropDet idx = cr at *
  generalize hrc_def : cr.ring = rc at *
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  generalize hused_def : lhRunCropS3A1Used idx = used at *
  -- Open lhRunCropS3AMapTabs and peel Assn.free hp2 18
  have hMapOpen : lhRunCropS3AMapTabs idx s1 =
      Assn.list s1.pLbt (tab idx.T.map.F idx.T.map.labN) *
      Assn.list s1.pT0 (mapT0Table idx.T.map.toMap) *
      Assn.list s1.pT1 (mapT1Table idx.T.map.toMap) *
      Assn.list s1.pT2 (mapT2Table idx.T.map.toMap) *
      Assn.list s1.pLabT (nodeMapLabTable idx.T.map) := rfl
  sep_apply hMapOpen
  sep_apply (lhRun_free_split hp2 18 (15 * cylLen + 50 + rem) (by wr_omega))
  -- Call Stage 3A1
  have h1' := lhRun_meets_fix h1 ⟨idx, hf, s1, s2, rem⟩
  dsimp only [lhRunCropStage3A1Spec, Spec.withCost, lhRunCropS3ASpace] at h1'
  rw [hcr_def, hrc_def, hcylLen, hused_def] at h1'
  clear h1
  have hfree1 : 15 * cylLen + 50 + rem - 18 = (15 * cylLen + 50 - 18) + rem := by wr_omega
  have hSp1 : hp2 + 18 + (15 * cylLen + 50 - 18) + rem < 2 ^ w := by wr_omega
  rw [hfree1]
  sep_step from ()
  subst fOut
  clear h1' hSp1
  have hused_le : used ≤ 15 * cylLen + 50 - 18 := by assumption
  have hs3aFits : (lhRunCropS3APtrsAt (hp2 + 18) idx.T.map.F rc.Ω_g.length idx.S.graph.n idx.S.graph.m).Fits idx w := by
    assumption
  have hPure : LhRunCropS3A1Pure idx side cycA vInv eInv := by assumption
  -- Call Stage 3A2
  have h2' := lhRun_meets_fix h2 ⟨idx, hf, pCyl, s1, s2, side, cycA, vInv, eInv⟩
  dsimp only [lhRunCropStage3A2Spec, Spec.withCost] at h2'
  rw [hcr_def, hrc_def, hcylLen, hused_def] at h2'
  clear h2
  have hSp2 : hp2 + 18 + used < 2 ^ w := by wr_omega
  have hw10 : 10 < 2 ^ w := by wr_omega
  sep_step from ()
  subst hp3a
  clear h2' hSp2
  -- Re-fold S3AMapTabs and S3ATabs
  sep_apply hMapOpen.symm
  let s3a := lhRunCropS3APtrsAt (hp2 + 18) idx.T.map.F rc.Ω_g.length idx.S.graph.n idx.S.graph.m
  have hTabs3A : lhRunCropS3A1MidTabs idx s3a side vInv eInv *
      Assn.list s3a.pOTN (oldToNewTable idx.T.map.toMap side) *
      Assn.list s3a.pOutLb (nodeMapLabEnc rc.M_out) *
      Assn.list s3a.pOutHdr [rc.outer_out, rc.hole_out] =
      lhRunCropS3ATabs idx s3a side vInv eInv := by
    dsimp only [lhRunCropS3ATabs]; rw [hcr_def, hrc_def]
  sep_apply hTabs3A
  let junk3a : Assn :=
    Assn.block (hp2 + 18 + 3 * idx.T.map.F) rc.Ω_g.length *
    Assn.block (hp2 + 18 + 3 * idx.T.map.F + rc.Ω_g.length) idx.T.map.F *
    Assn.free (s3a.pOutLb + rc.M_out.F) (idx.T.map.F - rc.M_out.F) *
    junk3a1
  have hFout_le : rc.M_out.F ≤ idx.T.map.F := by
    have h := hPure.1; rw [hcr_def, hrc_def] at h; exact h
  have hj3a_le : Assn.list hp2 s3a.toList * lhRunCropS3ATabs idx s3a side vInv eInv * junk3a ≤
      Assn.block hp2 (hp2 + 18 + used - hp2) := by
    have hj1 : lhRunCropS3A1MidTabs idx s3a side vInv eInv *
        Assn.block (hp2 + 18 + 3 * idx.T.map.F) rc.Ω_g.length *
        Assn.block (hp2 + 18 + 3 * idx.T.map.F + rc.Ω_g.length) idx.T.map.F *
        Assn.list s3a.pOTN (oldToNewTable idx.T.map.toMap side) *
        Assn.block s3a.pOutLb idx.T.map.F *
        Assn.block s3a.pOutHdr 2 * junk3a1 ≤
        Assn.block (hp2 + 18) used := by assumption
    rw [show hp2 + 18 + used - hp2 = 18 + used by wr_omega,
      Assn.block_add hp2 18 used]
    have hH : Assn.list hp2 s3a.toList ≤ Assn.block hp2 18 := Assn.list_le_block rfl
    have hLb := lhRun_s3a_pad_lb s3a.pOutLb idx.T.map.F rc.M_out.F (nodeMapLabEnc rc.M_out)
      (by simp [nodeMapLabEnc]) hFout_le
    have hOH : Assn.list s3a.pOutHdr [rc.outer_out, rc.hole_out] ≤ Assn.block s3a.pOutHdr 2 :=
      Assn.list_le_block rfl
    have hM : lhRunCropS3A1MidTabs idx s3a side vInv eInv *
        Assn.block (hp2 + 18 + 3 * idx.T.map.F) rc.Ω_g.length *
        Assn.block (hp2 + 18 + 3 * idx.T.map.F + rc.Ω_g.length) idx.T.map.F *
        Assn.list s3a.pOTN (oldToNewTable idx.T.map.toMap side) *
        (Assn.list s3a.pOutLb (nodeMapLabEnc rc.M_out) *
         Assn.free (s3a.pOutLb + rc.M_out.F) (idx.T.map.F - rc.M_out.F)) *
        Assn.list s3a.pOutHdr [rc.outer_out, rc.hole_out] * junk3a1 ≤
        Assn.block (hp2 + 18) used :=
      le_trans (mul_le_mul' (mul_le_mul' (mul_le_mul' (le_refl _) hLb) hOH) (le_refl _)) hj1
    refine le_trans (le_of_eq ?_) (mul_le_mul' hH hM)
    rw [← hTabs3A]; exact lhRun_s3a_merge_reassoc _ _ _ _ _ _ _ _ _
  have hsideL : side.length = idx.T.map.F := hPure.2.1
  have hside_iff : ∀ z : Fin idx.T.map.F, side.getD z.1 0 = 1 ↔ rc.sideOut_g.getD z.1 0 = 1 := by
    have h := hPure.2.2.1; rw [hcr_def, hrc_def] at h; exact h
  have hvInvL : vInv.length = idx.S.graph.n := hPure.2.2.2.2.2.2.2.2.2.2.1
  have heInvL : eInv.length = idx.S.graph.m := hPure.2.2.2.2.2.2.2.2.2.2.2.1
  have hvInv_ok : ∀ v < idx.S.graph.n, rc.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = rc.keptV.idxOf v := by
    have h := hPure.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hcr_def, hrc_def] at h; exact h
  have heInv_ok : ∀ e < idx.S.graph.m, rc.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = rc.keptE.idxOf e := by
    have h := hPure.2.2.2.2.2.2.2.2.2.2.2.2.2; rw [hcr_def, hrc_def] at h; exact h
  have hcost : lhRunCropS3A1Cost cylLen + lhRunCropS3A2Cost cylLen + 100 ≤ 3200 * cylLen + 3200 := by
    dsimp only [lhRunCropS3A1Cost, lhRunCropS3A2Cost]; wr_omega
  have hrem_end : 15 * cylLen + 50 - 18 + rem - used =
      hp2 + (15 * cylLen + 50) + rem - (hp2 + 18 + used) := by wr_omega
  rw [hrem_end]
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    Expr.size]
  sep_exists pCyl, pHdr, pS1, pS2, hp2, s3a, side, vInv, eInv, junk3a
  rw [show junk3a =
    Assn.block (hp2 + 18 + 3 * idx.T.map.F) rc.Ω_g.length *
    Assn.block (hp2 + 18 + 3 * idx.T.map.F + rc.Ω_g.length) idx.T.map.F *
    Assn.free (s3a.pOutLb + rc.M_out.F) (idx.T.map.F - rc.M_out.F) *
    junk3a1 from rfl]
  sep_entail

end MinorDecomp
