/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostBridgeE
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Top-Level Entry Verification (`BandAlgoLetterHandleRunHost`)

Proves `lhRunHost_meets`: the 5-call Stage (e) entry `lhRunHost`
(`BandAlgoLetterHandleRunHostSpec.lean`) satisfies `lhRunHostSpec w` with linear running time
`lhRunHostCost c.idx c.st = 150000 * lhRunHostSize c.idx c.st`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Free-Space Split and Zero-`⨆` Adapter for Call 1 -/

private lemma free_add (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_split_stage_e (hp S : ℕ) :
    let pBuf := hp + 16
    Assn.free hp (16 + 3203 * S) =
    Assn.free hp 3 * Assn.free (hp + 3) 4 * Assn.free (hp + 7) 1 *
    Assn.free (hp + 8) 2 * Assn.free (hp + 10) 4 * Assn.free (hp + 14) 2 *
    Assn.free pBuf (560 * S) *
    Assn.free (pBuf + 560 * S) (210 * S) *
    Assn.free (pBuf + 770 * S) (2111 * S) *
    Assn.free (pBuf + 2881 * S) S *
    Assn.free (pBuf + 2882 * S) S *
    Assn.free (pBuf + 2883 * S) (20 * S) *
    Assn.free (pBuf + 2903 * S) (300 * S) := by
  intro pBuf
  have h1 : 16 + 3203 * S =
      3 + (4 + (1 + (2 + (4 + (2 +
        (560 * S + (210 * S + (2111 * S + (S + (S + (20 * S + 300 * S))))))))))) := by wr_omega
  rw [h1, free_add, free_add, free_add, free_add, free_add, free_add,
    free_add, free_add, free_add, free_add, free_add, free_add]
  have e1 : hp + 3 + 4 = hp + 7 := by wr_omega
  have e2 : hp + 7 + 1 = hp + 8 := by wr_omega
  have e3 : hp + 8 + 2 = hp + 10 := by wr_omega
  have e4 : hp + 10 + 4 = hp + 14 := by wr_omega
  have e5 : hp + 14 + 2 = pBuf := rfl
  have e6 : pBuf + 560 * S + 210 * S = pBuf + 770 * S := by wr_omega
  have e7 : pBuf + 770 * S + 2111 * S = pBuf + 2881 * S := by wr_omega
  have e8 : pBuf + 2881 * S + S = pBuf + 2882 * S := by wr_omega
  have e9 : pBuf + 2882 * S + S = pBuf + 2883 * S := by wr_omega
  have e10 : pBuf + 2883 * S + 20 * S = pBuf + 2903 * S := by wr_omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  ac_rfl

private noncomputable def readSizeDirectSpec (w : ℕ) : Spec LhRunHostCtx where
  pre := fun c args =>
    ⌜args = [c.ptCrop.pDesc, c.pr0.pDesc, c.pr1.pDesc,
        c.ptRef.ann.pDesc, c.ptRef.recA.pDesc, c.ptRef.recB.pDesc,
        c.ptSp.pDesc, c.ptSp.pChDesc] ∧ c.Pre w⌝ *
    c.readSizeRo
  post := fun c args ret =>
    ⌜args = [c.ptCrop.pDesc, c.pr0.pDesc, c.pr1.pDesc,
        c.ptRef.ann.pDesc, c.ptRef.recA.pDesc, c.ptRef.recB.pDesc,
        c.ptSp.pDesc, c.ptSp.pChDesc] ∧ ret = c.S⌝ *
    c.readSizeRo

private lemma readSize_arith {w hp S : ℕ} (hS12 : 12 ≤ S)
    (hHeap : hp + (16 + 3203 * S) < 2 ^ w) :
    S < 2 ^ w ∧ 48 < 2 ^ w := by wr_omega

private lemma readSizeDirect_meets {w : ℕ} {p : Program} {readSizeP : ℕ}
    (hRS : Meets w p readSizeP ((lhRunHostReadSizeSpec w).withCost fun _ _ =>
      lhRunHostReadSizeCost)) :
    Meets w p readSizeP ((readSizeDirectSpec w).withCost fun _ _ => lhRunHostReadSizeCost) := by
  refine Meets.weaken hRS ?_
  intro c args _ h c' _ hpre
  refine ⟨c.readSizeIn, ?_, ?_⟩
  · dsimp only [Spec.withCost, readSizeDirectSpec, lhRunHostReadSizeSpec] at hpre ⊢
    rw [mul_comm _ ($ _), Assn.credits_mul_apply] at hpre ⊢
    obtain ⟨⟨hargs, hPre⟩, hRo⟩ := Assn.pure_mul_apply.mp hpre
    have hCrD := lhRunHost_crDesc_slots c.ptCrop c.idx
    have hRcAD := lhRunHost_rcDesc_slots c.pr0 (c.rc 0)
    have hRcBD := lhRunHost_rcDesc_slots c.pr1 (c.rc 1)
    have hRfAD := lhRunHost_rfDesc_slots c.ptRef.ann c.cr.ring.M_out c.cr.ring.outerCells
    have hRfRAD := lhRunHost_rfDesc_slots c.ptRef.recA (c.rc 0).M_rect (c.rc 0).rectCells
    have hRfRBD := lhRunHost_rfDesc_slots c.ptRef.recB (c.rc 1).M_rect (c.rc 1).rectCells
    have hSpD := lhRunHost_spDesc_slots c.ptSp c.idx c.sp
    have hChD := lhRunHost_chDesc_slotsA c.ptSp c.sp
    have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hPre.hFacts
    have hHeap : c.hp + (16 + 3203 * c.S) < 2 ^ w := by
      have h' := hPre.hHeap; unfold lhRunHostSpace at h'; exact h'
    have hAr := readSize_arith hS12 hHeap
    refine (Assn.iSup_apply _ _ _).mpr ⟨c.ptCrop.pDesc,
      (Assn.iSup_apply _ _ _).mpr ⟨c.pr0.pDesc,
      (Assn.iSup_apply _ _ _).mpr ⟨c.pr1.pDesc,
      (Assn.iSup_apply _ _ _).mpr ⟨c.ptRef.ann.pDesc,
      (Assn.iSup_apply _ _ _).mpr ⟨c.ptRef.recA.pDesc,
      (Assn.iSup_apply _ _ _).mpr ⟨c.ptRef.recB.pDesc,
      (Assn.iSup_apply _ _ _).mpr ⟨c.ptSp.pDesc,
      (Assn.iSup_apply _ _ _).mpr ⟨c.ptSp.pChDesc, ?_⟩⟩⟩⟩⟩⟩⟩⟩
    simp only [mul_assoc]
    apply Assn.pure_mul_apply.mpr
    refine ⟨⟨hargs,
      by change 23 ≤ (c.ptCrop.desc c.idx).length; rw [hCrD.1]; decide,
      by change 16 ≤ (c.pr0.desc (c.rc 0)).length; rw [hRcAD.1]; decide,
      by change 16 ≤ (c.pr1.desc (c.rc 1)).length; rw [hRcBD.1]; decide,
      by change 1 ≤ (c.ptRef.ann.desc _ _).length; rw [hRfAD.1]; decide,
      by change 1 ≤ (c.ptRef.recA.desc _ _).length; rw [hRfRAD.1]; decide,
      by change 1 ≤ (c.ptRef.recB.desc _ _).length; rw [hRfRBD.1]; decide,
      by change 20 ≤ (c.ptSp.desc c.idx c.sp).length; rw [hSpD.1]; decide,
      by change 48 ≤ (c.ptSp.chDesc c.sp).length; rw [hChD.1],
      by change c.ptCrop.pDesc + (c.ptCrop.desc c.idx).length < 2 ^ w; rw [hCrD.1]; exact hPre.hCrop.1,
      by change c.pr0.pDesc + (c.pr0.desc _).length < 2 ^ w; rw [hRcAD.1]; exact hPre.hRc0.1,
      by change c.pr1.pDesc + (c.pr1.desc _).length < 2 ^ w; rw [hRcBD.1]; exact hPre.hRc1.1,
      by change c.ptRef.ann.pDesc + (c.ptRef.ann.desc _ _).length < 2 ^ w; rw [hRfAD.1]; exact hPre.hRef.1.1,
      by change c.ptRef.recA.pDesc + (c.ptRef.recA.desc _ _).length < 2 ^ w; rw [hRfRAD.1]; exact hPre.hRef.2.1.1,
      by change c.ptRef.recB.pDesc + (c.ptRef.recB.desc _ _).length < 2 ^ w; rw [hRfRBD.1]; exact hPre.hRef.2.2.1,
      by change c.ptSp.pDesc + (c.ptSp.desc c.idx c.sp).length < 2 ^ w; rw [hSpD.1]; exact hPre.hSp.1,
      by change c.ptSp.pChDesc + (c.ptSp.chDesc c.sp).length < 2 ^ w; rw [hChD.1]; exact hPre.hSp.2.1,
      by rw [c.readSizeVal_eq]; exact hAr.1,
      hAr.2⟩, ?_⟩
    unfold LhRunHostCtx.readSizeRo at hRo
    simpa only [mul_assoc] using hRo
  · intro v h' c'' hpost
    dsimp only [Spec.withCost, lhRunHostReadSizeSpec, readSizeDirectSpec] at hpre hpost ⊢
    rw [mul_comm _ ($ _), Assn.credits_mul_apply] at hpre
    obtain ⟨⟨hargsC, _⟩, _⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨p1, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p2, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p3, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p4, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p5, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p6, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p7, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p8, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    simp only [mul_assoc] at hpost
    obtain ⟨⟨hargsP, hret⟩, hRo⟩ := Assn.pure_mul_apply.mp hpost
    rw [hargsC] at hargsP
    simp only [List.cons.injEq, and_true] at hargsP
    rcases hargsP with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [c.readSizeVal_eq] at hret
    apply Assn.le_mul_gc
    apply Assn.pure_mul_apply.mpr
    refine ⟨⟨hargsC, hret⟩, ?_⟩
    unfold LhRunHostCtx.readSizeRo
    simpa only [mul_assoc] using hRo

/-! ## 2. Top-Level Stage (e) Verification (`lhRunHost_meets`) -/

private lemma lhRunHost_arith {w hp S : ℕ} (hS12 : 12 ≤ S)
    (hHeap : hp + (16 + 3203 * S) < 2 ^ w) :
    23 < 2 ^ w ∧ 16 < 2 ^ w ∧ 3203 < 2 ^ w ∧
    hp + 16 < 2 ^ w ∧ 3203 * S < 2 ^ w ∧
    (hp + 16) + 3203 * S < 2 ^ w ∧
    (hp + 16) + 3203 * S = hp + (16 + 3203 * S) := by
  wr_omega

private lemma getElem_of_getD_eq {l : List ℕ} {i v : ℕ} (hi : i < l.length) (h : l.getD i 0 = v) :
    l[i]'hi = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private lemma lhRunHost_load_chDesc (c : LhRunHostCtx) :
    ∃ T, c.readSizeRo = Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) * T := by
  refine ⟨Assn.list c.ptCrop.pDesc c.readSizeIn.dCr *
    Assn.list c.pr0.pDesc c.readSizeIn.dRcA *
    Assn.list c.pr1.pDesc c.readSizeIn.dRcB *
    Assn.list c.ptRef.ann.pDesc c.readSizeIn.dRfA *
    Assn.list c.ptRef.recA.pDesc c.readSizeIn.dRfRA *
    Assn.list c.ptRef.recB.pDesc c.readSizeIn.dRfRB *
    Assn.list c.ptSp.pChDesc c.readSizeIn.dCh, ?_⟩
  unfold LhRunHostCtx.readSizeRo LhRunHostCtx.readSizeIn; dsimp only; ac_rfl

private def hostFrame (A : Assn) : Assn := A

private lemma wrap_split {A B : Assn} (h : ∃ R, A = B * R) : ∃ R, A = B * hostFrame R := h

private def doPasteWrappedSpec (w : ℕ) : Spec LhRunHostDoPasteIn where
  pre := (lhRunHostDoPasteSpec w).pre
  post := fun x args ret =>
    let f := x.sl.paste.flags
    let res := letterPasteRingDet x.sl.paste.B x.sl.paste.pcs
    let hp := x.sl.hp
    let S := x.sl.S
    let pBuf := hp + 16
    let pTrack := pBuf + 770 * S
    ⨆ (pFinal : ℕ) (junk : Assn),
      ⌜args = [x.pSpD, hp, S] ∧
        pBuf + 781 * S ≤ ret ∧ ret ≤ pBuf + 781 * S + 2100 * S ∧
        pFinal + res.1.encode.length ≤ ret ∧
        Assn.list pFinal res.1.encode * junk ≤
          Assn.block (pBuf + 781 * S) (ret - (pBuf + 781 * S))⌝ *
      x.headRo * x.sl.paste.flagTabs * x.sl.paste.mapTabs *
      Assn.list (hp + 3) [f.farA_bdry.1, f.farRA_bdry.1, f.farRB_bdry.1] *
      Assn.list (hp + 10) [f.farA.F, f.farRA.F, f.farRB.F, f.nearM.F] *
      Assn.list (hp + 7) [pFinal] *
      Assn.block pTrack 4 *
      Assn.list (pTrack + 4) ((List.range f.farA.F).map (res.2.2.getD 0 id)) *
      Assn.list (pTrack + 4 + f.farA.F) ((List.range f.farRA.F).map (res.2.2.getD 1 id)) *
      Assn.list (pTrack + 4 + f.farA.F + f.farRA.F)
        ((List.range f.farRB.F).map (res.2.2.getD 2 id)) *
      Assn.list (pTrack + 4 + f.farA.F + f.farRA.F + f.farRB.F)
        ((List.range f.nearM.F).map (res.2.2.getD 3 id)) *
      Assn.block (pTrack + x.sl.paste.trackLen) (10 * S - x.sl.paste.trackLen) *
      Assn.block (pBuf + 780 * S) S *
      Assn.list pFinal res.1.encode *
      Assn.free ret (pBuf + 781 * S + 2100 * S - ret) *
      hostFrame junk

private lemma doPasteWrapped_meets {w : ℕ} {p : Program} {doPasteP : ℕ}
    (hPa : Meets w p doPasteP ((lhRunHostDoPasteSpec w).withCost fun x _ =>
      lhRunHostDoPasteCost x)) :
    Meets w p doPasteP ((doPasteWrappedSpec w).withCost fun x _ => lhRunHostDoPasteCost x) := by
  refine Meets.weaken hPa ?_
  intro x args _ h c _ hpre
  exact ⟨x, hpre, fun v h' c' hpost => Assn.le_mul_gc _ h' c' hpost⟩

private lemma doEmit_to_hostTabs_wrapped (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st)
    {pFinal ret : ℕ} {junk : Assn}
    (hJunk : Assn.list pFinal
        (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1.encode * junk ≤
      Assn.block (c.pBuf + 781 * c.S) (ret - (c.pBuf + 781 * c.S))) :
    let xE := c.doEmitIn pFinal
    let pHEnc := c.pBuf + 2903 * c.S
    let hEnc := xE.hostRend.encode
    c.pasteEmitCarry pFinal * hostFrame junk *
    Assn.list c.hp [hEnc.length, 0, pHEnc] *
    Assn.block (c.hp + 8) 2 *
    Assn.block (c.pBuf + 2881 * c.S) c.S *
    Assn.block (c.pBuf + 2882 * c.S) c.S *
    Assn.block (c.pBuf + 2883 * c.S) (20 * c.S) *
    Assn.list pHEnc hEnc *
    Assn.block (pHEnc + hEnc.length) (300 * c.S - hEnc.length) *
    Assn.free (c.hp + 14) 2 ≤
    lhRunHostTabs c.hs c.ptHost * Assn.gc :=
  c.doEmit_to_hostTabs hf hJunk

attribute [local irreducible]
  letterHandleCropDet letterHandleRectDet letterRefineDet letterHandleSphereDet letterHandleHostDet
  lhRunHostSize lhRunHostSpace lhRunHostCost hostFrame
  lcPeelDet lhFarCycleDet letterPasteRingDet lhRunHostB lhRunHostPcs
  lhRunHostFarA lhRunHostFarR lhRunHostNear lhRunHostCorners lhRunHostEdgeLists
  LhRunHostCtx.allTabs LhRunHostCtx.readSizeRo LhRunHostCtx.doPasteRoCore LhRunHostCtx.doEmitRoCore
  LhRunHostCtx.peelEmitKeep LhRunHostCtx.pasteEmitCarry lhRunHostTabs
  lhRunHostReadSizeCost lhRunHostDoSkelCost lhRunHostDoPeelsCost
  lhRunHostDoPasteCost lhRunHostDoEmitCost

set_option maxHeartbeats 800000 in
/-- Correctness and linear running time of Stage (e) (`lhRunHost`, 5 calls): builds the
projective-plane host rendition `hs := letterHandleHostDet cr rc rfA rfR sp` and writes its
3-word descriptor at `c.hp`, returning `c.hp + lhRunHostSpace c.idx c.st` in time
`lhRunHostCost c.idx c.st = 150000 * lhRunHostSize c.idx c.st`. -/
public theorem lhRunHost_meets {w : ℕ} {p : Program}
    {fn readSizeP doSkelP doPeelsP doPasteP doEmitP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHost readSizeP doSkelP doPeelsP doPasteP doEmitP))
    (hRS : Meets w p readSizeP ((lhRunHostReadSizeSpec w).withCost fun _ _ =>
      lhRunHostReadSizeCost))
    (hSk : Meets w p doSkelP ((lhRunHostDoSkelSpec w).withCost fun x _ =>
      lhRunHostDoSkelCost x))
    (hPl : Meets w p doPeelsP ((lhRunHostDoPeelsSpec w).withCost fun x _ =>
      lhRunHostDoPeelsCost x))
    (hPa : Meets w p doPasteP ((lhRunHostDoPasteSpec w).withCost fun x _ =>
      lhRunHostDoPasteCost x))
    (hEm : Meets w p doEmitP ((lhRunHostDoEmitSpec w).withCost fun x _ =>
      lhRunHostDoEmitCost x)) :
    Meets w p fn ((lhRunHostSpec w).withCost fun (c, _) _ => lhRunHostCost c.idx c.st) := by
  have hRSD := readSizeDirect_meets hRS
  clear hRS
  have hPaW := doPasteWrapped_meets hPa
  clear hPa
  sep_enter x with hP
  rcases x with ⟨c, cylPtr⟩
  dsimp only at *
  have hf := hP.hFacts
  have hSpD := lhRunHost_spDesc_slots c.ptSp c.idx c.sp
  have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hf
  have hSpaceEq : lhRunHostSpace c.idx c.st = 16 + 3203 * c.S := by
    unfold lhRunHostSpace; rfl
  have hHeap : c.hp + (16 + 3203 * c.S) < 2 ^ w := by
    have h := hP.hHeap; rwa [hSpaceEq] at h
  have hAr := lhRunHost_arith hS12 hHeap
  have hSpFit : c.ptSp.pDesc + (c.ptSp.desc c.idx c.sp).length < 2 ^ w := by
    rw [hSpD.1]; exact hP.hSp.1
  have h23lt : 23 < (c.ptSp.desc c.idx c.sp).length := by rw [hSpD.1]; decide
  have hSp23 : (c.ptSp.desc c.idx c.sp)[23]'h23lt = c.ptSp.pChDesc :=
    getElem_of_getD_eq h23lt hSpD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Split the Stage (e) free slab into header slots and Slices 1–7.
  have hFreeSplit : Assn.free c.hp (lhRunHostSpace c.idx c.st) =
      Assn.free c.hp 3 * Assn.free (c.hp + 3) 4 * Assn.free (c.hp + 7) 1 *
      Assn.free (c.hp + 8) 2 * Assn.free (c.hp + 10) 4 * Assn.free (c.hp + 14) 2 *
      Assn.free c.pBuf (560 * c.S) *
      Assn.free (c.pBuf + 560 * c.S) (210 * c.S) *
      Assn.free (c.pBuf + 770 * c.S) (2111 * c.S) *
      Assn.free (c.pBuf + 2881 * c.S) c.S *
      Assn.free (c.pBuf + 2882 * c.S) c.S *
      Assn.free (c.pBuf + 2883 * c.S) (20 * c.S) *
      Assn.free (c.pBuf + 2903 * c.S) (300 * c.S) := by
    rw [hSpaceEq]; exact free_split_stage_e c.hp c.S
  sep_apply hFreeSplit
  -- Load `pChD := mem[pSpD + 23]` and run Call 1 (`lhRunHostReadSize`).
  rcases wrap_split c.allTabs_split_readSize with ⟨R1, hR1⟩
  rcases wrap_split (lhRunHost_load_chDesc c) with ⟨T1, hT1⟩
  sep_apply hR1
  sep_apply hT1
  sep_step
  rw [hSp23] at hpChD
  sep_apply hT1.symm
  sep_step from c
  sep_apply hR1.symm
  -- Call 2 (`lhRunHostDoSkel`) on Slice 1.
  rcases wrap_split c.allTabs_split_doSkel with ⟨R2, hR2⟩
  have hSkOk := c.doSkel_ok hP
  sep_apply hR2
  sep_apply (show Assn.free c.pBuf (560 * c.S) =
      Assn.free (c.doSkelIn.hp + 16) (560 * c.doSkelIn.S) from rfl)
  sep_step from c.doSkelIn
  sep_apply (show
      Assn.list (c.doSkelIn.hp + 16) c.doSkelIn.skel.B.encode *
      Assn.block (c.doSkelIn.hp + 16 + c.doSkelIn.skel.B.encode.length)
        (260 * c.doSkelIn.S - c.doSkelIn.skel.B.encode.length) *
      Assn.block (c.doSkelIn.hp + 16 + 260 * c.doSkelIn.S) 26 *
      Assn.list (c.doSkelIn.hp + 16 + 260 * c.doSkelIn.S + 26)
        (lhHostCorners c.doSkelIn.skel.toSkelListsIn.toListsIn) *
      Assn.list (c.doSkelIn.hp + 16 + 260 * c.doSkelIn.S + 34)
        (csrListOffs c.doSkelIn.skel.toEdgesIn.edges) *
      Assn.list (c.doSkelIn.hp + 16 + 260 * c.doSkelIn.S + 47)
        c.doSkelIn.skel.toEdgesIn.edges.flatten *
      Assn.block (c.doSkelIn.hp + 16 + 260 * c.doSkelIn.S + 47 +
          c.doSkelIn.skel.toEdgesIn.edges.flatten.length)
        (300 * c.doSkelIn.S - 47 - c.doSkelIn.skel.toEdgesIn.edges.flatten.length) =
      Assn.list c.pBuf c.doSkelIn.skel.B.encode *
      Assn.block (c.pBuf + c.doSkelIn.skel.B.encode.length)
        (260 * c.S - c.doSkelIn.skel.B.encode.length) *
      Assn.block (c.pBuf + 260 * c.S) 26 *
      Assn.list (c.pBuf + 260 * c.S + 26)
        (lhHostCorners c.doSkelIn.skel.toSkelListsIn.toListsIn) *
      Assn.list (c.pBuf + 260 * c.S + 34)
        (csrListOffs c.doSkelIn.skel.toEdgesIn.edges) *
      Assn.list (c.pBuf + 260 * c.S + 47)
        c.doSkelIn.skel.toEdgesIn.edges.flatten *
      Assn.block (c.pBuf + 260 * c.S + 47 + c.doSkelIn.skel.toEdgesIn.edges.flatten.length)
        (300 * c.S - 47 - c.doSkelIn.skel.toEdgesIn.edges.flatten.length) from rfl)
  sep_apply hR2.symm
  -- Call 3 (`lhRunHostDoPeels`) on Slices 2–5.
  rcases wrap_split (c.allTabs_split_doPeels hf) with ⟨R3, hR3⟩
  have hPlOk := c.doPeels_ok hP
  sep_apply hR3
  sep_apply (show
      Assn.free (c.hp + 3) 4 * Assn.free (c.hp + 10) 4 *
      Assn.free (c.pBuf + 560 * c.S) (210 * c.S) =
      Assn.free ((c.doPeelsIn hf).doA.hp + 3) 4 * Assn.free ((c.doPeelsIn hf).doA.hp + 10) 4 *
      Assn.free ((c.doPeelsIn hf).doA.hp + 16 + 560 * (c.doPeelsIn hf).doA.sl.S)
        (210 * (c.doPeelsIn hf).doA.sl.S) from rfl)
  sep_step from (c.doPeelsIn hf)
  sep_apply (show
      Assn.block ((c.doPeelsIn hf).doA.hp + 16 + 560 * (c.doPeelsIn hf).doA.sl.S +
        10 * (c.doPeelsIn hf).doA.sl.S) (50 * (c.doPeelsIn hf).doA.sl.S) *
      Assn.block ((c.doPeelsIn hf).doA.hp + 16 + 620 * (c.doPeelsIn hf).doA.sl.S +
        10 * (c.doPeelsIn hf).doA.sl.S) (50 * (c.doPeelsIn hf).doA.sl.S) *
      Assn.block ((c.doPeelsIn hf).doA.hp + 16 + 680 * (c.doPeelsIn hf).doA.sl.S +
        10 * (c.doPeelsIn hf).doA.sl.S) (50 * (c.doPeelsIn hf).doA.sl.S) =
      Assn.block (c.pBuf + 560 * c.S + 10 * c.S) (50 * c.S) *
      Assn.block (c.pBuf + 620 * c.S + 10 * c.S) (50 * c.S) *
      Assn.block (c.pBuf + 680 * c.S + 10 * c.S) (50 * c.S) from rfl)
  sep_apply hR3.symm
  -- Call 4 (`lhRunHostDoPaste`) on Slice 6.
  rcases wrap_split c.allTabs_split_doPaste with ⟨R4, hR4⟩
  have hPaOk := c.doPaste_ok hP
  sep_apply hR4
  sep_apply (c.doSkel_doPeels_to_doPaste hf)
  sep_apply (show
      Assn.list (c.hp + 3) [(c.doPasteIn hf).sl.paste.flags.farA_bdry.1,
        (c.doPasteIn hf).sl.paste.flags.farRA_bdry.1,
        (c.doPasteIn hf).sl.paste.flags.farRB_bdry.1] *
      Assn.list (c.hp + 10) [(c.doPasteIn hf).sl.paste.flags.farA.F,
        (c.doPasteIn hf).sl.paste.flags.farRA.F,
        (c.doPasteIn hf).sl.paste.flags.farRB.F,
        (c.doPasteIn hf).sl.paste.flags.nearM.F] *
      Assn.free (c.hp + 7) 1 * Assn.free (c.pBuf + 770 * c.S) (2111 * c.S) =
      Assn.list ((c.doPasteIn hf).sl.hp + 3) [(c.doPasteIn hf).sl.paste.flags.farA_bdry.1,
        (c.doPasteIn hf).sl.paste.flags.farRA_bdry.1,
        (c.doPasteIn hf).sl.paste.flags.farRB_bdry.1] *
      Assn.list ((c.doPasteIn hf).sl.hp + 10) [(c.doPasteIn hf).sl.paste.flags.farA.F,
        (c.doPasteIn hf).sl.paste.flags.farRA.F,
        (c.doPasteIn hf).sl.paste.flags.farRB.F,
        (c.doPasteIn hf).sl.paste.flags.nearM.F] *
      Assn.free ((c.doPasteIn hf).sl.hp + 7) 1 *
      Assn.free ((c.doPasteIn hf).sl.hp + 16 + 770 * (c.doPasteIn hf).sl.S)
        (2111 * (c.doPasteIn hf).sl.S) from rfl)
  sep_step from (c.doPasteIn hf)
  -- Rewire Call 4's postcondition (`pFinal`, `junk`, `h_19..h_21`) into Call 5.
  have hRetHi' : hpOut ≤ c.pBuf + 781 * c.S + 2100 * c.S := h_19
  have hFinal' : pFinal +
      (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1.encode.length ≤
      hpOut := by
    rw [← c.doPaste_B hf, ← c.doPaste_pcs hf]; exact h_20
  have hJunk' : Assn.list pFinal
      (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1.encode * junk ≤
      Assn.block (c.pBuf + 781 * c.S) (hpOut - (c.pBuf + 781 * c.S)) := by
    rw [← c.doPaste_B hf, ← c.doPaste_pcs hf]; exact h_21
  sep_apply (show
      let xPa := c.doPasteIn hf
      let f := xPa.sl.paste.flags
      let res := letterPasteRingDet xPa.sl.paste.B xPa.sl.paste.pcs
      let pT := xPa.sl.hp + 16 + 770 * xPa.sl.S
      let pT' := c.pBuf + 770 * c.S
      Assn.list (xPa.sl.hp + 3) [f.farA_bdry.1, f.farRA_bdry.1, f.farRB_bdry.1] *
      Assn.list (xPa.sl.hp + 10) [f.farA.F, f.farRA.F, f.farRB.F, f.nearM.F] *
      Assn.list (xPa.sl.hp + 7) [pFinal] *
      Assn.block pT 4 *
      Assn.list (pT + 4) ((List.range f.farA.F).map (res.2.2.getD 0 id)) *
      Assn.list (pT + 4 + f.farA.F) ((List.range f.farRA.F).map (res.2.2.getD 1 id)) *
      Assn.list (pT + 4 + f.farA.F + f.farRA.F)
        ((List.range f.farRB.F).map (res.2.2.getD 2 id)) *
      Assn.list (pT + 4 + f.farA.F + f.farRA.F + f.farRB.F)
        ((List.range f.nearM.F).map (res.2.2.getD 3 id)) *
      Assn.block (pT + xPa.sl.paste.trackLen) (10 * xPa.sl.S - xPa.sl.paste.trackLen) *
      Assn.block (xPa.sl.hp + 16 + 780 * xPa.sl.S) xPa.sl.S *
      Assn.free hpOut (xPa.sl.hp + 16 + 781 * xPa.sl.S + 2100 * xPa.sl.S - hpOut) =
      Assn.list (c.hp + 3) [f.farA_bdry.1, f.farRA_bdry.1, f.farRB_bdry.1] *
      Assn.list (c.hp + 10) [f.farA.F, f.farRA.F, f.farRB.F, f.nearM.F] *
      Assn.list (c.hp + 7) [pFinal] *
      Assn.block pT' 4 *
      Assn.list (pT' + 4) ((List.range f.farA.F).map (res.2.2.getD 0 id)) *
      Assn.list (pT' + 4 + f.farA.F) ((List.range f.farRA.F).map (res.2.2.getD 1 id)) *
      Assn.list (pT' + 4 + f.farA.F + f.farRA.F)
        ((List.range f.farRB.F).map (res.2.2.getD 2 id)) *
      Assn.list (pT' + 4 + f.farA.F + f.farRA.F + f.farRB.F)
        ((List.range f.nearM.F).map (res.2.2.getD 3 id)) *
      Assn.block (pT' + xPa.sl.paste.trackLen) (10 * c.S - xPa.sl.paste.trackLen) *
      Assn.block (c.pBuf + 780 * c.S) c.S *
      Assn.free hpOut (c.pBuf + 781 * c.S + 2100 * c.S - hpOut) from rfl)
  sep_apply (c.doPaste_to_afterPaste hf pFinal hpOut)
  sep_apply hR4.symm
  -- Call 5 (`lhRunHostDoEmit`) on Slice 7.
  rcases wrap_split c.allTabs_split_doEmit with ⟨R5, hR5⟩
  have ⟨hEmOk, hFits⟩ := c.doEmit_ok hP hFinal' hRetHi'
  sep_apply hR5
  sep_apply (c.doEmit_roTabs_eq hf pFinal)
  sep_apply (show
      let xE := c.doEmitIn pFinal
      Assn.free c.hp 3 * Assn.free (c.hp + 8) 2 *
      Assn.free (c.pBuf + 2881 * c.S) c.S * Assn.free (c.pBuf + 2882 * c.S) c.S *
      Assn.free (c.pBuf + 2883 * c.S) (20 * c.S) * Assn.free (c.pBuf + 2903 * c.S) (300 * c.S) =
      Assn.free xE.hp 3 * Assn.free (xE.hp + 8) 2 *
      Assn.free (xE.hp + 16 + 2881 * xE.cells.S) xE.cells.S *
      Assn.free (xE.hp + 16 + 2882 * xE.cells.S) xE.cells.S *
      Assn.free (xE.hp + 16 + 2883 * xE.cells.S) (20 * xE.cells.S) *
      Assn.free (xE.hp + 16 + 2903 * xE.cells.S) (300 * xE.cells.S) from rfl)
  sep_step from (c.doEmitIn pFinal)
  sep_apply (show
      let xE := c.doEmitIn pFinal
      let pHE := xE.hp + 16 + 2903 * xE.cells.S
      let pHE' := c.pBuf + 2903 * c.S
      let hEnc := xE.hostRend.encode
      Assn.list xE.hp [hEnc.length, 0, pHE] *
      Assn.block (xE.hp + 8) 2 *
      Assn.block (xE.hp + 16 + 2881 * xE.cells.S) xE.cells.S *
      Assn.block (xE.hp + 16 + 2882 * xE.cells.S) xE.cells.S *
      Assn.block (xE.hp + 16 + 2883 * xE.cells.S) (20 * xE.cells.S) *
      Assn.list pHE hEnc *
      Assn.block (pHE + hEnc.length) (300 * xE.cells.S - hEnc.length) =
      Assn.list c.hp [hEnc.length, 0, pHE'] *
      Assn.block (c.hp + 8) 2 *
      Assn.block (c.pBuf + 2881 * c.S) c.S *
      Assn.block (c.pBuf + 2882 * c.S) c.S *
      Assn.block (c.pBuf + 2883 * c.S) (20 * c.S) *
      Assn.list pHE' hEnc *
      Assn.block (pHE' + hEnc.length) (300 * c.S - hEnc.length) from rfl)
  sep_apply (c.doEmit_roTabs_eq hf pFinal).symm
  sep_apply hR5.symm
  -- Assemble `lhRunHostTabs c.hs c.ptHost * Assn.gc` and finish.
  sep_apply (doEmit_to_hostTabs_wrapped c hf hJunk')
  have hCost := c.lhRunHost_cost_le hP pFinal
  have hPtDesc : c.ptHost.pDesc = c.hp := rfl
  clear hRSD hSk hPl hPaW hEm hSpD hHeap hSpFit h23lt hSp23 hFreeSplit
    hR1 hT1 hR2 hSkOk hR3 hPlOk hR4 hPaOk hRetHi' hFinal' hJunk' hR5 hEmOk
  dsimp only [lhRunHostSpec]
  sep_run

end MinorDecomp
