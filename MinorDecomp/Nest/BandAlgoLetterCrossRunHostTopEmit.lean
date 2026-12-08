/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostMainFacts
import MinorDecomp.Nest.BandAlgoLetterCrossRunMainFootprintBase
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Emitter Sequence (`lcRunHostEmitAll`)

Implements and verifies `lcRunHostEmitAll`, the 4-call emitter phase of Stage (e) (`lcRunHost`):
1. Saves `pHMap := mem[pCore]` before the three cell-emission calls (`lcRunHostDoEmitNear`,
   `lcRunHostDoEmitOut`, `lcRunHostDoEmitRec`), whose specifications existentially re-quantify
   the header word `mem[pCore]` in their postconditions.
2. Restores `mem[pCore] := pHMap` before calling `lcRunHostDoEmitRend`.
3. Uses `tri_dom_sub` (`lcRunHostDoEmitRend_keep_pHMap`) to preserve the exact pointer `pHMap`
   across `lcRunHostDoEmitRend` so `lcRunHostCoreLive idx st pCore pHMap` is returned intact
   for downstream reclamation into `Assn.block pCore (15800 * S)`.

Verifies `lcRunHostEmitAll_meets` against `lcRunHostEmitAllSpec` in
`lcRunHostEmitAllCost idx st = 290000 * lcRunHostSize idx st` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- 4-call emitter sequence of Stage (e) (`lcRunHost`): saves `pHMap := mem[pCore]`, invokes
`DoEmitNear`, `DoEmitOut`, `DoEmitRec`, restores `mem[pCore] := pHMap`, invokes `DoEmitRend`,
and returns `hs.H.encode.length`. -/
wram_def lcRunHostEmitAll (doEmitNearP doEmitOutP doEmitRecP doEmitRendP : ℕ)
    (pCrDesc, pRcDesc, pRfDesc, pSpDesc, pCore, S, pEmitScr, pHostEnc) {
  pHMapSaved := mem[pCore]
  r1 := doEmitNearP(pSpDesc, pCore, S, pEmitScr)
  r2 := doEmitOutP(pCrDesc, pRfDesc, pCore, S, pEmitScr)
  r3 := doEmitRecP(pRcDesc, pRfDesc, pCore, S, pEmitScr)
  mem[pCore] := pHMapSaved
  hLen := doEmitRendP(pCrDesc, pCore, S, pEmitScr, pHostEnc)
  return hLen
}

/-- Specification of `lcRunHostEmitAll`. -/
noncomputable def lcRunHostEmitAllSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunCropPtrs × LcRunRectPtrs ×
      LcRunRefinePtrs × LcRunSpherePtrs × ℕ) where
  pre := fun (idx, st, ptCr, ptRc, ptRf, ptSp, pHMap) args =>
    let S := lcRunHostSize idx st
    let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
    ⨆ (pCore : ℕ) (pEmitScr : ℕ) (pHostEnc : ℕ),
      ⌜args = [ptCr.pDesc, ptRc.pDesc, ptRf.pDesc, ptSp.pDesc, pCore, S, pEmitScr, pHostEnc] ∧
        LcRunHostFacts idx st ∧
        ptCr.Fits idx w ∧ ptRc.Fits idx st w ∧ ptRf.Fits idx st w ∧ ptSp.Fits idx st w ∧
        pHMap + res.1.encode.length < 2 ^ w ∧
        pCore + 38 + 15694 * S < 2 ^ w ∧
        pEmitScr + 280 * S < 2 ^ w ∧
        pHostEnc + 2300 * S < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      lcRunHostEmitInTabs idx st ptCr ptRc ptRf ptSp *
      lcRunHostCoreLive idx st pCore pHMap *
      Assn.free pEmitScr (280 * S) *
      Assn.free pHostEnc (2300 * S)
  post := fun (idx, st, ptCr, ptRc, ptRf, ptSp, pHMap) args ret =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let hs := letterCrossHostDet cr rc2 rf sp
    let S := lcRunHostSize idx st
    ⨆ (pCore : ℕ) (pEmitScr : ℕ) (pHostEnc : ℕ),
      ⌜args = [ptCr.pDesc, ptRc.pDesc, ptRf.pDesc, ptSp.pDesc, pCore, S, pEmitScr, pHostEnc] ∧
        ret = hs.H.encode.length⌝ *
      lcRunHostEmitInTabs idx st ptCr ptRc ptRf ptSp *
      lcRunHostCoreLive idx st pCore pHMap *
      Assn.block pEmitScr (280 * S) *
      Assn.list pHostEnc hs.H.encode *
      Assn.block (pHostEnc + hs.H.encode.length) (2300 * S - hs.H.encode.length)

end

section EmitAllProof

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet lcRunCropDesc lcRunRectDesc lcRunRefineDesc
  lcRunSphereDesc lcRunHostDesc lcRunHostB lcRunHostFarA lcRunHostFarR lcRunHostNear
  lcRunHostPcs lcRunHostTopNodes lcRunHostRestCells lcRunHostSize
  lcRunHostDoEmitNearCost lcRunHostDoEmitOutCost lcRunHostDoEmitRecCost
  lcRunHostDoEmitRendCost lcRunHostEmitAllCost
  csrListOffs nodeMapLabEnc

/-! ### Private `tri_dom_sub` Wrapper Pinning `pHMap` Across `lcRunHostDoEmitRend` -/

private lemma lcFixedDom_block_e (p n : ℕ) : LcFixedDom (Set.Ico p (p + n)) (Assn.block p n) := by
  intro h c hh a
  obtain ⟨l, hl⟩ := (Assn.iSup_apply _ _ _).mp hh
  obtain ⟨hlen, hlist⟩ := Assn.pure_mul_apply.mp hl
  simpa [hlen] using lcFixedDom_list p l h c hlist a

private lemma lcFixedDom_congr {D E : Set ℕ} {P : Assn} (hDE : D = E) (hP : LcFixedDom D P) :
    LcFixedDom E P := hDE ▸ hP

private lemma set_Ico_union_eq {p a b : ℕ} (hab : a ≤ b) :
    Set.Ico p (p + a) ∪ Set.Ico (p + a) (p + a + (b - a)) = Set.Ico p (p + b) := by
  ext x; simp only [Set.mem_union, Set.mem_Ico]; wr_omega

private lemma lcFixedDom_pin_list {D : Set ℕ} {A B C : Assn} {p q n : ℕ} {xs : List ℕ}
    {h h' : Heap} {c c' : ℤ}
    (hn : 1 ≤ n) (hlen : xs.length = n)
    (hA : LcFixedDom D A) (hB : LcFixedDom D B)
    (hpre : (A * Assn.list p xs) h c)
    (hpost : (B * Assn.list q xs * C) h' c')
    (hsub : ∀ a, h' a ≠ none → h a ≠ none) :
    q = p := by
  obtain ⟨hA0, hL0, cA0, cL0, -, rfl, -, hhA0, hhL0⟩ := hpre
  obtain ⟨hBL, hC, cBL, cC, -, rfl, -, ⟨hB1, hL1, cB1, cL1, hdBL, rfl, -, hhB1, hhL1⟩, -⟩ := hpost
  have hin : ∀ a ∈ Set.Ico q (q + n), a ∈ Set.Ico p (p + n) := by
    intro a ha
    have haL1 : hL1 a ≠ none := (lcFixedDom_list q xs hL1 cL1 hhL1 a).mpr (hlen ▸ ha)
    have haB1 : hB1 a = none := (hdBL a).resolve_right haL1
    have hnaD : a ∉ D := fun haD => ((hB hB1 cB1 hhB1 a).mpr haD) haB1
    have haA0 : hA0 a = none := by by_contra hne; exact hnaD ((hA hA0 cA0 hhA0 a).mp hne)
    have hmem : (hA0.union hL0) a ≠ none :=
      hsub a (lcUnion_ne_none_left (lcUnion_ne_none_right haL1))
    rw [Heap.union_apply, haA0] at hmem
    exact hlen ▸ (lcFixedDom_list p xs hL0 cL0 hhL0 a).mp hmem
  have h1 := hin q (by simp only [Set.mem_Ico]; wr_omega)
  have h2 := hin (q + n - 1) (by simp only [Set.mem_Ico]; wr_omega)
  simp only [Set.mem_Ico] at h1 h2
  wr_omega

/-- `lcRunHostDoEmitRendSpec` with `pHMap` promoted into the index so `post` preserves `pHMap`. -/
private noncomputable def lcRunHostDoEmitRendPinSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunCropPtrs × ℕ) where
  pre := fun (idx, st, ptCr, pHMap) args =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
    let rest := lcRunHostRestCells idx st
    let restEnc := rest.flatMap Cell.encode
    ⨆ (pCore : ℕ) (pEmitScr : ℕ) (pHostEnc : ℕ),
      ⌜args = [ptCr.pDesc, pCore, S, pEmitScr, pHostEnc] ∧
        LcRunHostFacts idx st ∧
        ptCr.Fits idx w ∧
        pHMap + res.1.encode.length < 2 ^ w ∧
        pCore + 38 + 15694 * S < 2 ^ w ∧
        pEmitScr + 280 * S < 2 ^ w ∧
        pHostEnc + 2300 * S < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
      Assn.list pCore [pHMap,
        pCore + 38 + 6268 * S + 3,
        pCore + 38 + 6268 * S + 3 + farA.1.F,
        pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, pCore + 38 + 1757 * S, gt.length,
        pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
        pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
        pCore + 38 + 1627 * S, pCore + 38 + 1629 * S] *
      Assn.list pHMap res.1.encode *
      Assn.list (pCore + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
      Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
        ((List.range near.1.F).map (res.2.2.getD 2 id)) *
      Assn.list (pCore + 38 + 1579 * S) farA.2.2.1 *
      Assn.list pEmitScr (lcRunHostTopNodes idx st) *
      Assn.list (pEmitScr + 252 * S) [rest.length, restEnc.length] *
      Assn.list (pEmitScr + 254 * S) (restEnc ++ List.replicate (20 * S - restEnc.length) 0) *
      Assn.free pHostEnc (2300 * S)
  post := fun (idx, st, ptCr, pHMap) args ret =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let hs := letterCrossHostDet cr rc2 rf sp
    let S := lcRunHostSize idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
    ⨆ (pCore : ℕ) (pEmitScr : ℕ) (pHostEnc : ℕ),
      ⌜args = [ptCr.pDesc, pCore, S, pEmitScr, pHostEnc] ∧
        ret = hs.H.encode.length⌝ *
      Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
      Assn.list pCore [pHMap,
        pCore + 38 + 6268 * S + 3,
        pCore + 38 + 6268 * S + 3 + farA.1.F,
        pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, pCore + 38 + 1757 * S, gt.length,
        pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
        pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
        pCore + 38 + 1627 * S, pCore + 38 + 1629 * S] *
      Assn.list pHMap res.1.encode *
      Assn.list (pCore + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
      Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
        ((List.range near.1.F).map (res.2.2.getD 2 id)) *
      Assn.list (pCore + 38 + 1579 * S) farA.2.2.1 *
      Assn.block pEmitScr gt.length *
      Assn.block (pEmitScr + 252 * S) 2 *
      Assn.block (pEmitScr + 254 * S) (20 * S) *
      Assn.list pHostEnc hs.H.encode *
      Assn.block (pHostEnc + hs.H.encode.length) (2300 * S - hs.H.encode.length)

private lemma filterMap_lt_length {F : ℕ} (xs : List ℕ) (h : ∀ z ∈ xs, z < F) :
    (xs.filterMap fun z => if hz : z < F then some (⟨z, hz⟩ : Fin F) else none).length =
      xs.length := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    have hx := h x List.mem_cons_self
    simp [hx, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

private lemma lcRunHostTopNodes_len_eq (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hFacts : LcRunHostFacts idx st) :
    (lcRunHostTopNodes idx st).length =
      ((letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Γ.getD (3 * idx.n + 1) []).length := by
  have hgt : ∀ z ∈ (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).Γ.getD (3 * idx.n + 1) [],
      z < (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).A_sph.F :=
    hFacts.hNear.2.2.2.2.2.1
  unfold lcRunHostTopNodes lcRunHostTopNodesOf lcFlagsFin
  rw [List.length_map]
  exact filterMap_lt_length _ hgt

private lemma nodeMap_encode_len_pos (M : NodeMap) : 1 ≤ M.encode.length := by
  unfold NodeMap.encode Map.encode
  simp

private theorem lcRunHostDoEmitRend_keep_pHMap {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lcRunHostDoEmitRendSpec w).withCost fun x _ =>
      lcRunHostDoEmitRendCost x.1 x.2.1)) :
    Meets w p f ((lcRunHostDoEmitRendPinSpec w).withCost fun x _ =>
      lcRunHostDoEmitRendCost x.1 x.2.1) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, st, ptCr, pHMap0⟩ args st0 ω h0 hf c0 hP hd hin hok hw => ?_⟩
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set hs := letterCrossHostDet cr rc2 rf sp
  wr_set S := lcRunHostSize idx st
  wr_set farA := lcRunHostFarA idx st
  wr_set farR := lcRunHostFarR idx st
  wr_set near := lcRunHostNear idx st
  wr_set gt := sp.Γ.getD (3 * idx.n + 1) []
  wr_set res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  wr_set rest := lcRunHostRestCells idx st
  wr_set restEnc := rest.flatMap Cell.encode
  -- Lift precondition from `lcRunHostDoEmitRendPinSpec` to `lcRunHostDoEmitRendSpec`
  obtain ⟨hargsOk, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lcRunHostDoEmitRendPinSpec] at hpre
  obtain ⟨hpre0, hcr, cpre0, ccr, hdcr, rfl, rfl, hpre1, hcrSpec⟩ := hpre
  obtain ⟨pCore0, hpre1⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  obtain ⟨pEmitScr0, hpre1⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  obtain ⟨pHostEnc0, hpre1⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  have hP0 : (⌜st0.regs = argRegs args⌝ *
      ((lcRunHostDoEmitRendSpec w).withCost fun x _ => lcRunHostDoEmitRendCost x.1 x.2.1).pre
        (idx, st, ptCr) args) (hpre0.union hcr) (cpre0 + ccr) := by
    refine Assn.pure_mul_apply.mpr ⟨hargsOk, hpre0, hcr, cpre0, ccr, hdcr, rfl, rfl, ?_, hcrSpec⟩
    dsimp only [lcRunHostDoEmitRendSpec]
    exact (Assn.iSup_apply _ _ _).mpr ⟨pCore0, (Assn.iSup_apply _ _ _).mpr ⟨pHMap0,
      (Assn.iSup_apply _ _ _).mpr ⟨pEmitScr0, (Assn.iSup_apply _ _ _).mpr ⟨pHostEnc0, hpre1⟩⟩⟩⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (idx, st, ptCr) args) st0 ω (hpre0.union hcr) hf (cpre0 + ccr) hP0 hd hin hok hw
  obtain ⟨rfl, -⟩ := hcrSpec
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  rw [hpre0_eq] at hsub
  -- Extract pure facts from pre and post
  have hpre2 : (⌜args = [ptCr.pDesc, pCore0, S, pEmitScr0, pHostEnc0] ∧
      LcRunHostFacts idx st ∧ ptCr.Fits idx w ∧
      pHMap0 + res.1.encode.length < 2 ^ w ∧
      pCore0 + 38 + 15694 * S < 2 ^ w ∧
      pEmitScr0 + 280 * S < 2 ^ w ∧
      pHostEnc0 + 2300 * S < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      ((Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore0 [pHMap0,
          pCore0 + 38 + 6268 * S + 3,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore0 + 38 + 1757 * S, gt.length,
          pCore0 + 38 + 2007 * S, pCore0 + 38 + 2507 * S,
          pCore0 + 38 + 1577 * S, pCore0 + 38 + 1579 * S,
          pCore0 + 38 + 1627 * S, pCore0 + 38 + 1629 * S] *
        Assn.list (pCore0 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore0 + 38 + 1579 * S) farA.2.2.1 *
        Assn.list pEmitScr0 (lcRunHostTopNodes idx st) *
        Assn.list (pEmitScr0 + 252 * S) [rest.length, restEnc.length] *
        Assn.list (pEmitScr0 + 254 * S) (restEnc ++ List.replicate (20 * S - restEnc.length) 0) *
        Assn.free pHostEnc0 (2300 * S)) *
        Assn.list pHMap0 res.1.encode)) hpre0 cpre0 := by
    have hEq :
        Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore0 [pHMap0,
          pCore0 + 38 + 6268 * S + 3,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore0 + 38 + 1757 * S, gt.length,
          pCore0 + 38 + 2007 * S, pCore0 + 38 + 2507 * S,
          pCore0 + 38 + 1577 * S, pCore0 + 38 + 1579 * S,
          pCore0 + 38 + 1627 * S, pCore0 + 38 + 1629 * S] *
        Assn.list pHMap0 res.1.encode *
        Assn.list (pCore0 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore0 + 38 + 1579 * S) farA.2.2.1 *
        Assn.list pEmitScr0 (lcRunHostTopNodes idx st) *
        Assn.list (pEmitScr0 + 252 * S) [rest.length, restEnc.length] *
        Assn.list (pEmitScr0 + 254 * S) (restEnc ++ List.replicate (20 * S - restEnc.length) 0) *
        Assn.free pHostEnc0 (2300 * S) =
        (Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore0 [pHMap0,
          pCore0 + 38 + 6268 * S + 3,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore0 + 38 + 1757 * S, gt.length,
          pCore0 + 38 + 2007 * S, pCore0 + 38 + 2507 * S,
          pCore0 + 38 + 1577 * S, pCore0 + 38 + 1579 * S,
          pCore0 + 38 + 1627 * S, pCore0 + 38 + 1629 * S] *
        Assn.list (pCore0 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore0 + 38 + 1579 * S) farA.2.2.1 *
        Assn.list pEmitScr0 (lcRunHostTopNodes idx st) *
        Assn.list (pEmitScr0 + 252 * S) [rest.length, restEnc.length] *
        Assn.list (pEmitScr0 + 254 * S) (restEnc ++ List.replicate (20 * S - restEnc.length) 0) *
        Assn.free pHostEnc0 (2300 * S)) *
        Assn.list pHMap0 res.1.encode := by ac_rfl
    have hpre1' : (⌜args = [ptCr.pDesc, pCore0, S, pEmitScr0, pHostEnc0] ∧
      LcRunHostFacts idx st ∧ ptCr.Fits idx w ∧
      pHMap0 + res.1.encode.length < 2 ^ w ∧
      pCore0 + 38 + 15694 * S < 2 ^ w ∧
      pEmitScr0 + 280 * S < 2 ^ w ∧
      pHostEnc0 + 2300 * S < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      (Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore0 [pHMap0,
          pCore0 + 38 + 6268 * S + 3,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore0 + 38 + 1757 * S, gt.length,
          pCore0 + 38 + 2007 * S, pCore0 + 38 + 2507 * S,
          pCore0 + 38 + 1577 * S, pCore0 + 38 + 1579 * S,
          pCore0 + 38 + 1627 * S, pCore0 + 38 + 1629 * S] *
        Assn.list pHMap0 res.1.encode *
        Assn.list (pCore0 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore0 + 38 + 1579 * S) farA.2.2.1 *
        Assn.list pEmitScr0 (lcRunHostTopNodes idx st) *
        Assn.list (pEmitScr0 + 252 * S) [rest.length, restEnc.length] *
        Assn.list (pEmitScr0 + 254 * S) (restEnc ++ List.replicate (20 * S - restEnc.length) 0) *
        Assn.free pHostEnc0 (2300 * S))) hpre0 cpre0 := by
      simpa only [mul_assoc] using hpre1
    rw [hEq] at hpre1'; exact hpre1'
  obtain ⟨⟨hargs0, hFacts, -⟩, hpreA⟩ := Assn.pure_mul_apply.mp hpre2
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  dsimp only [Spec.withCost, lcRunHostDoEmitRendSpec] at hq1
  obtain ⟨pCore1, hq1⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨pHMap1, hq1⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨pEmitScr1, hq1⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨pHostEnc1, hq1⟩ := (Assn.iSup_apply _ _ _).mp hq1
  have hq2 : (⌜args = [ptCr.pDesc, pCore1, S, pEmitScr1, pHostEnc1] ∧
      o.value = hs.H.encode.length⌝ *
      ((Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore1 [pHMap1,
          pCore1 + 38 + 6268 * S + 3,
          pCore1 + 38 + 6268 * S + 3 + farA.1.F,
          pCore1 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore1 + 38 + 1757 * S, gt.length,
          pCore1 + 38 + 2007 * S, pCore1 + 38 + 2507 * S,
          pCore1 + 38 + 1577 * S, pCore1 + 38 + 1579 * S,
          pCore1 + 38 + 1627 * S, pCore1 + 38 + 1629 * S] *
        Assn.list (pCore1 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore1 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore1 + 38 + 1579 * S) farA.2.2.1 *
        Assn.block pEmitScr1 gt.length *
        Assn.block (pEmitScr1 + 252 * S) 2 *
        Assn.block (pEmitScr1 + 254 * S) (20 * S) *
        (Assn.list pHostEnc1 hs.H.encode *
          Assn.block (pHostEnc1 + hs.H.encode.length) (2300 * S - hs.H.encode.length))) *
        Assn.list pHMap1 res.1.encode)) h1 c1 := by
    have hEq :
        Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore1 [pHMap1,
          pCore1 + 38 + 6268 * S + 3,
          pCore1 + 38 + 6268 * S + 3 + farA.1.F,
          pCore1 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore1 + 38 + 1757 * S, gt.length,
          pCore1 + 38 + 2007 * S, pCore1 + 38 + 2507 * S,
          pCore1 + 38 + 1577 * S, pCore1 + 38 + 1579 * S,
          pCore1 + 38 + 1627 * S, pCore1 + 38 + 1629 * S] *
        Assn.list pHMap1 res.1.encode *
        Assn.list (pCore1 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore1 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore1 + 38 + 1579 * S) farA.2.2.1 *
        Assn.block pEmitScr1 gt.length *
        Assn.block (pEmitScr1 + 252 * S) 2 *
        Assn.block (pEmitScr1 + 254 * S) (20 * S) *
        Assn.list pHostEnc1 hs.H.encode *
        Assn.block (pHostEnc1 + hs.H.encode.length) (2300 * S - hs.H.encode.length) =
        (Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore1 [pHMap1,
          pCore1 + 38 + 6268 * S + 3,
          pCore1 + 38 + 6268 * S + 3 + farA.1.F,
          pCore1 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore1 + 38 + 1757 * S, gt.length,
          pCore1 + 38 + 2007 * S, pCore1 + 38 + 2507 * S,
          pCore1 + 38 + 1577 * S, pCore1 + 38 + 1579 * S,
          pCore1 + 38 + 1627 * S, pCore1 + 38 + 1629 * S] *
        Assn.list (pCore1 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore1 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore1 + 38 + 1579 * S) farA.2.2.1 *
        Assn.block pEmitScr1 gt.length *
        Assn.block (pEmitScr1 + 252 * S) 2 *
        Assn.block (pEmitScr1 + 254 * S) (20 * S) *
        (Assn.list pHostEnc1 hs.H.encode *
          Assn.block (pHostEnc1 + hs.H.encode.length) (2300 * S - hs.H.encode.length))) *
        Assn.list pHMap1 res.1.encode := by ac_rfl
    have hq1' : (⌜args = [ptCr.pDesc, pCore1, S, pEmitScr1, pHostEnc1] ∧
      o.value = hs.H.encode.length⌝ *
      (Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore1 [pHMap1,
          pCore1 + 38 + 6268 * S + 3,
          pCore1 + 38 + 6268 * S + 3 + farA.1.F,
          pCore1 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore1 + 38 + 1757 * S, gt.length,
          pCore1 + 38 + 2007 * S, pCore1 + 38 + 2507 * S,
          pCore1 + 38 + 1577 * S, pCore1 + 38 + 1579 * S,
          pCore1 + 38 + 1627 * S, pCore1 + 38 + 1629 * S] *
        Assn.list pHMap1 res.1.encode *
        Assn.list (pCore1 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore1 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore1 + 38 + 1579 * S) farA.2.2.1 *
        Assn.block pEmitScr1 gt.length *
        Assn.block (pEmitScr1 + 252 * S) 2 *
        Assn.block (pEmitScr1 + 254 * S) (20 * S) *
        Assn.list pHostEnc1 hs.H.encode *
        Assn.block (pHostEnc1 + hs.H.encode.length) (2300 * S - hs.H.encode.length))) h1 c1 := by
      simpa only [mul_assoc] using hq1
    rw [hEq] at hq1'; exact hq1'
  obtain ⟨⟨hargs1, hret⟩, hqBody⟩ := Assn.pure_mul_apply.mp hq2
  have heqArgs := hargs0.symm.trans hargs1
  simp only [List.cons.injEq, and_true, true_and] at heqArgs
  obtain ⟨rfl, rfl, rfl⟩ := heqArgs
  -- Show `pHMap1 = pHMap0` via `lcFixedDom_pin_list`
  have hRestLe : restEnc.length ≤ 20 * S :=
    hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHostLe : hs.H.encode.length ≤ 2300 * S :=
    hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTopL : (lcRunHostTopNodes idx st).length = gt.length :=
    lcRunHostTopNodes_len_eq idx st hFacts
  have hPadL : (restEnc ++ List.replicate (20 * S - restEnc.length) 0).length = 20 * S := by
    simp; wr_omega
  have hDomA : LcFixedDom
      (Set.Ico ptCr.pDesc (ptCr.pDesc + (lcRunCropDesc idx ptCr).length) ∪
       Set.Ico pCore0 (pCore0 + 13) ∪
       Set.Ico (pCore0 + 38 + 6268 * S + 3)
         (pCore0 + 38 + 6268 * S + 3 + ((List.range farA.1.F).map (res.2.2.getD 0 id)).length) ∪
       Set.Ico (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
         (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F +
           ((List.range near.1.F).map (res.2.2.getD 2 id)).length) ∪
       Set.Ico (pCore0 + 38 + 1579 * S) (pCore0 + 38 + 1579 * S + farA.2.2.1.length) ∪
       Set.Ico pEmitScr0 (pEmitScr0 + gt.length) ∪
       Set.Ico (pEmitScr0 + 252 * S) (pEmitScr0 + 252 * S + 2) ∪
       Set.Ico (pEmitScr0 + 254 * S) (pEmitScr0 + 254 * S + 20 * S) ∪
       Set.Ico pHostEnc0 (pHostEnc0 + 2300 * S))
      (Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore0 [pHMap0,
          pCore0 + 38 + 6268 * S + 3,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore0 + 38 + 1757 * S, gt.length,
          pCore0 + 38 + 2007 * S, pCore0 + 38 + 2507 * S,
          pCore0 + 38 + 1577 * S, pCore0 + 38 + 1579 * S,
          pCore0 + 38 + 1627 * S, pCore0 + 38 + 1629 * S] *
        Assn.list (pCore0 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore0 + 38 + 1579 * S) farA.2.2.1 *
        Assn.list pEmitScr0 (lcRunHostTopNodes idx st) *
        Assn.list (pEmitScr0 + 252 * S) [rest.length, restEnc.length] *
        Assn.list (pEmitScr0 + 254 * S) (restEnc ++ List.replicate (20 * S - restEnc.length) 0) *
        Assn.free pHostEnc0 (2300 * S)) :=
    lcFixedDom_mul (lcFixedDom_mul (lcFixedDom_mul (lcFixedDom_mul (lcFixedDom_mul
      (lcFixedDom_mul (lcFixedDom_mul (lcFixedDom_mul
        (lcFixedDom_list _ _)
        (lcFixedDom_congr (by simp) (lcFixedDom_list _ _)))
        (lcFixedDom_list _ _))
        (lcFixedDom_list _ _))
        (lcFixedDom_list _ _))
        (lcFixedDom_congr (by rw [hTopL]) (lcFixedDom_list _ _)))
        (lcFixedDom_congr (by simp) (lcFixedDom_list _ _)))
        (lcFixedDom_congr (by rw [hPadL]) (lcFixedDom_list _ _)))
        (lcFixedDom_free _ _)
  have hDomB : LcFixedDom
      (Set.Ico ptCr.pDesc (ptCr.pDesc + (lcRunCropDesc idx ptCr).length) ∪
       Set.Ico pCore0 (pCore0 + 13) ∪
       Set.Ico (pCore0 + 38 + 6268 * S + 3)
         (pCore0 + 38 + 6268 * S + 3 + ((List.range farA.1.F).map (res.2.2.getD 0 id)).length) ∪
       Set.Ico (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
         (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F +
           ((List.range near.1.F).map (res.2.2.getD 2 id)).length) ∪
       Set.Ico (pCore0 + 38 + 1579 * S) (pCore0 + 38 + 1579 * S + farA.2.2.1.length) ∪
       Set.Ico pEmitScr0 (pEmitScr0 + gt.length) ∪
       Set.Ico (pEmitScr0 + 252 * S) (pEmitScr0 + 252 * S + 2) ∪
       Set.Ico (pEmitScr0 + 254 * S) (pEmitScr0 + 254 * S + 20 * S) ∪
       Set.Ico pHostEnc0 (pHostEnc0 + 2300 * S))
      (Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore0 [pHMap1,
          pCore0 + 38 + 6268 * S + 3,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore0 + 38 + 1757 * S, gt.length,
          pCore0 + 38 + 2007 * S, pCore0 + 38 + 2507 * S,
          pCore0 + 38 + 1577 * S, pCore0 + 38 + 1579 * S,
          pCore0 + 38 + 1627 * S, pCore0 + 38 + 1629 * S] *
        Assn.list (pCore0 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore0 + 38 + 1579 * S) farA.2.2.1 *
        Assn.block pEmitScr0 gt.length *
        Assn.block (pEmitScr0 + 252 * S) 2 *
        Assn.block (pEmitScr0 + 254 * S) (20 * S) *
        (Assn.list pHostEnc0 hs.H.encode *
          Assn.block (pHostEnc0 + hs.H.encode.length) (2300 * S - hs.H.encode.length))) :=
    lcFixedDom_mul (lcFixedDom_mul (lcFixedDom_mul (lcFixedDom_mul (lcFixedDom_mul
      (lcFixedDom_mul (lcFixedDom_mul (lcFixedDom_mul
        (lcFixedDom_list _ _)
        (lcFixedDom_congr (by simp) (lcFixedDom_list _ _)))
        (lcFixedDom_list _ _))
        (lcFixedDom_list _ _))
        (lcFixedDom_list _ _))
        (lcFixedDom_block_e _ _))
        (lcFixedDom_block_e _ _))
        (lcFixedDom_block_e _ _))
        (lcFixedDom_congr (set_Ico_union_eq hHostLe)
          (lcFixedDom_mul (lcFixedDom_list _ _) (lcFixedDom_block_e _ _)))
  have hqBody1 : ((Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore0 [pHMap1,
          pCore0 + 38 + 6268 * S + 3,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore0 + 38 + 1757 * S, gt.length,
          pCore0 + 38 + 2007 * S, pCore0 + 38 + 2507 * S,
          pCore0 + 38 + 1577 * S, pCore0 + 38 + 1579 * S,
          pCore0 + 38 + 1627 * S, pCore0 + 38 + 1629 * S] *
        Assn.list (pCore0 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore0 + 38 + 1579 * S) farA.2.2.1 *
        Assn.block pEmitScr0 gt.length *
        Assn.block (pEmitScr0 + 252 * S) 2 *
        Assn.block (pEmitScr0 + 254 * S) (20 * S) *
        (Assn.list pHostEnc0 hs.H.encode *
          Assn.block (pHostEnc0 + hs.H.encode.length) (2300 * S - hs.H.encode.length))) *
        Assn.list pHMap1 res.1.encode * 1) h1 c1 := by
    simpa only [mul_one] using hqBody
  have hpEq : pHMap1 = pHMap0 :=
    lcFixedDom_pin_list (nodeMap_encode_len_pos res.1) rfl hDomA hDomB hpreA hqBody1
      (fun a ha => hsub a (lcUnion_ne_none_left ha))
  subst hpEq
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lcRunHostDoEmitRendPinSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨pCore0, (Assn.iSup_apply _ _ _).mpr
    ⟨pEmitScr0, (Assn.iSup_apply _ _ _).mpr ⟨pHostEnc0, ?_⟩⟩⟩
  have hOut : (⌜args = [ptCr.pDesc, pCore0, S, pEmitScr0, pHostEnc0] ∧
      o.value = hs.H.encode.length⌝ *
      (Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore0 [pHMap1,
          pCore0 + 38 + 6268 * S + 3,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore0 + 38 + 1757 * S, gt.length,
          pCore0 + 38 + 2007 * S, pCore0 + 38 + 2507 * S,
          pCore0 + 38 + 1577 * S, pCore0 + 38 + 1579 * S,
          pCore0 + 38 + 1627 * S, pCore0 + 38 + 1629 * S] *
        Assn.list pHMap1 res.1.encode *
        Assn.list (pCore0 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore0 + 38 + 1579 * S) farA.2.2.1 *
        Assn.block pEmitScr0 gt.length *
        Assn.block (pEmitScr0 + 252 * S) 2 *
        Assn.block (pEmitScr0 + 254 * S) (20 * S) *
        Assn.list pHostEnc0 hs.H.encode *
        Assn.block (pHostEnc0 + hs.H.encode.length) (2300 * S - hs.H.encode.length))) h1 c1 := by
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs1, hret⟩, ?_⟩
    have hEq2 :
        (Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore0 [pHMap1,
          pCore0 + 38 + 6268 * S + 3,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore0 + 38 + 1757 * S, gt.length,
          pCore0 + 38 + 2007 * S, pCore0 + 38 + 2507 * S,
          pCore0 + 38 + 1577 * S, pCore0 + 38 + 1579 * S,
          pCore0 + 38 + 1627 * S, pCore0 + 38 + 1629 * S] *
        Assn.list (pCore0 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore0 + 38 + 1579 * S) farA.2.2.1 *
        Assn.block pEmitScr0 gt.length *
        Assn.block (pEmitScr0 + 252 * S) 2 *
        Assn.block (pEmitScr0 + 254 * S) (20 * S) *
        (Assn.list pHostEnc0 hs.H.encode *
          Assn.block (pHostEnc0 + hs.H.encode.length) (2300 * S - hs.H.encode.length))) *
        Assn.list pHMap1 res.1.encode =
        Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list pCore0 [pHMap1,
          pCore0 + 38 + 6268 * S + 3,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F,
          pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
          near.2.2.2, pCore0 + 38 + 1757 * S, gt.length,
          pCore0 + 38 + 2007 * S, pCore0 + 38 + 2507 * S,
          pCore0 + 38 + 1577 * S, pCore0 + 38 + 1579 * S,
          pCore0 + 38 + 1627 * S, pCore0 + 38 + 1629 * S] *
        Assn.list pHMap1 res.1.encode *
        Assn.list (pCore0 + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (pCore0 + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) *
        Assn.list (pCore0 + 38 + 1579 * S) farA.2.2.1 *
        Assn.block pEmitScr0 gt.length *
        Assn.block (pEmitScr0 + 252 * S) 2 *
        Assn.block (pEmitScr0 + 254 * S) (20 * S) *
        Assn.list pHostEnc0 hs.H.encode *
        Assn.block (pHostEnc0 + hs.H.encode.length) (2300 * S - hs.H.encode.length) := by ac_rfl
    rwa [← hEq2]
  simpa only [mul_assoc] using hOut

/-! ### Header/Array Split Helpers and Proof of `lcRunHostEmitAll_meets` -/

/-- The 11 live core arrays of `lcRunHostCoreLive` excluding the 13-word header at `pCore`. -/
private noncomputable def lcRunHostCoreArrays (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pCore pHMap : ℕ) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let S := lcRunHostSize idx st
  let B := lcRunHostB idx st
  let farA := lcRunHostFarA idx st
  let farR := lcRunHostFarR idx st
  let near := lcRunHostNear idx st
  let gt := sp.Γ.getD (3 * idx.n + 1) []
  let res := letterPasteRingDet B (lcRunHostPcs idx st)
  Assn.list pHMap res.1.encode *
  Assn.list (pCore + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
  Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F)
    ((List.range farR.1.F).map (res.2.2.getD 1 id)) *
  Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
    ((List.range near.1.F).map (res.2.2.getD 2 id)) *
  Assn.list (pCore + 38 + 1757 * S) gt *
  Assn.list (pCore + 38 + 2007 * S) near.2.1 *
  Assn.list (pCore + 38 + 2507 * S) near.2.2.1 *
  Assn.list (pCore + 38 + 1577 * S) farA.2.1 *
  Assn.list (pCore + 38 + 1579 * S) farA.2.2.1 *
  Assn.list (pCore + 38 + 1627 * S) farR.2.1 *
  Assn.list (pCore + 38 + 1629 * S) farR.2.2.1

private theorem lcRunHostCoreLive_split_hdr (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pCore pHMap : ℕ) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    lcRunHostCoreLive idx st pCore pHMap =
      Assn.list pCore [pHMap,
        pCore + 38 + 6268 * S + 3,
        pCore + 38 + 6268 * S + 3 + farA.1.F,
        pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, pCore + 38 + 1757 * S, gt.length,
        pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
        pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
        pCore + 38 + 1627 * S, pCore + 38 + 1629 * S] *
      lcRunHostCoreArrays idx st pCore pHMap := by
  unfold lcRunHostCoreLive lcRunHostCoreArrays; dsimp only; ac_rfl

private noncomputable def lcRunHostEmitNearRem (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs)
    (pCore pHMap : ℕ) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let S := lcRunHostSize idx st
  let farA := lcRunHostFarA idx st
  let farR := lcRunHostFarR idx st
  let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let resE := rc2.rectCells.map Cell.edges
  Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
  Assn.list ptCr.pOutPF ops.flatten * Assn.list ptCr.pOutPO (csrListOffs ops) *
  Assn.list ptCr.pOutVF ovs.flatten * Assn.list ptCr.pOutVO (csrListOffs ovs) *
  Assn.list ptCr.pOutEF oes.flatten * Assn.list ptCr.pOutEO (csrListOffs oes) *
  Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
  Assn.list ptRc.pRectPF rps.flatten * Assn.list ptRc.pRectPO (csrListOffs rps) *
  Assn.list ptRc.pRectVF rvs.flatten * Assn.list ptRc.pRectVO (csrListOffs rvs) *
  Assn.list ptRc.pRectEF resE.flatten * Assn.list ptRc.pRectEO (csrListOffs resE) *
  Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
  Assn.list ptRf.pFaceAsA rf.faceAs_A * Assn.list ptRf.pFaceBsA rf.faceBs_A *
  Assn.list ptRf.pFaceAsR rf.faceAs_R * Assn.list ptRf.pFaceBsR rf.faceBs_R *
  Assn.list pHMap res.1.encode *
  Assn.list (pCore + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
  Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F)
    ((List.range farR.1.F).map (res.2.2.getD 1 id)) *
  Assn.list (pCore + 38 + 1577 * S) farA.2.1 *
  Assn.list (pCore + 38 + 1579 * S) farA.2.2.1 *
  Assn.list (pCore + 38 + 1627 * S) farR.2.1 *
  Assn.list (pCore + 38 + 1629 * S) farR.2.2.1

private theorem lcRunHostEmit_split_near_noHdr (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs)
    (ptSp : LcRunSpherePtrs) (pCore pHMap : ℕ) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
    let sps := sp.sphCells.map Cell.ports
    let svs := sp.sphCells.map Cell.verts
    let ses := sp.sphCells.map Cell.edges
    lcRunHostEmitInTabs idx st ptCr ptRc ptRf ptSp *
      lcRunHostCoreArrays idx st pCore pHMap =
    Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
    Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
    Assn.list ptSp.pSphPF sps.flatten * Assn.list ptSp.pSphPO (csrListOffs sps) *
    Assn.list ptSp.pSphVF svs.flatten * Assn.list ptSp.pSphVO (csrListOffs svs) *
    Assn.list ptSp.pSphEF ses.flatten * Assn.list ptSp.pSphEO (csrListOffs ses) *
    Assn.list ptSp.pSphFA sp.sphFaceAs *
    Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
      ((List.range near.1.F).map (res.2.2.getD 2 id)) *
    Assn.list (pCore + 38 + 1757 * S) gt *
    Assn.list (pCore + 38 + 2007 * S) near.2.1 *
    Assn.list (pCore + 38 + 2507 * S) near.2.2.1 *
    lcRunHostEmitNearRem idx st ptCr ptRc ptRf pCore pHMap := by
  unfold lcRunHostEmitInTabs lcRunHostCoreArrays lcRunHostEmitNearRem; dsimp only; ac_rfl

private noncomputable def lcRunHostEmitOutRem (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs) (ptSp : LcRunSpherePtrs)
    (pCore pHMap : ℕ) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let S := lcRunHostSize idx st
  let farA := lcRunHostFarA idx st
  let farR := lcRunHostFarR idx st
  let near := lcRunHostNear idx st
  let gt := sp.Γ.getD (3 * idx.n + 1) []
  let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let resE := rc2.rectCells.map Cell.edges
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
  Assn.list ptRc.pRectPF rps.flatten * Assn.list ptRc.pRectPO (csrListOffs rps) *
  Assn.list ptRc.pRectVF rvs.flatten * Assn.list ptRc.pRectVO (csrListOffs rvs) *
  Assn.list ptRc.pRectEF resE.flatten * Assn.list ptRc.pRectEO (csrListOffs resE) *
  Assn.list ptRf.pFaceAsR rf.faceAs_R * Assn.list ptRf.pFaceBsR rf.faceBs_R *
  Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
  Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
  Assn.list ptSp.pSphPF sps.flatten * Assn.list ptSp.pSphPO (csrListOffs sps) *
  Assn.list ptSp.pSphVF svs.flatten * Assn.list ptSp.pSphVO (csrListOffs svs) *
  Assn.list ptSp.pSphEF ses.flatten * Assn.list ptSp.pSphEO (csrListOffs ses) *
  Assn.list ptSp.pSphFA sp.sphFaceAs *
  Assn.list pHMap res.1.encode *
  Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F)
    ((List.range farR.1.F).map (res.2.2.getD 1 id)) *
  Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
    ((List.range near.1.F).map (res.2.2.getD 2 id)) *
  Assn.list (pCore + 38 + 1757 * S) gt *
  Assn.list (pCore + 38 + 2007 * S) near.2.1 *
  Assn.list (pCore + 38 + 2507 * S) near.2.2.1 *
  Assn.list (pCore + 38 + 1627 * S) farR.2.1 *
  Assn.list (pCore + 38 + 1629 * S) farR.2.2.1

private theorem lcRunHostEmit_split_out_noHdr (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs)
    (ptSp : LcRunSpherePtrs) (pCore pHMap : ℕ) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let S := lcRunHostSize idx st
    let farA := lcRunHostFarA idx st
    let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
    let ops := cr.outerCells.map Cell.ports
    let ovs := cr.outerCells.map Cell.verts
    let oes := cr.outerCells.map Cell.edges
    lcRunHostEmitInTabs idx st ptCr ptRc ptRf ptSp *
      lcRunHostCoreArrays idx st pCore pHMap =
    Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
    Assn.list ptCr.pOutPF ops.flatten * Assn.list ptCr.pOutPO (csrListOffs ops) *
    Assn.list ptCr.pOutVF ovs.flatten * Assn.list ptCr.pOutVO (csrListOffs ovs) *
    Assn.list ptCr.pOutEF oes.flatten * Assn.list ptCr.pOutEO (csrListOffs oes) *
    Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
    Assn.list ptRf.pFaceAsA rf.faceAs_A * Assn.list ptRf.pFaceBsA rf.faceBs_A *
    Assn.list (pCore + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
    Assn.list (pCore + 38 + 1577 * S) farA.2.1 *
    Assn.list (pCore + 38 + 1579 * S) farA.2.2.1 *
    lcRunHostEmitOutRem idx st ptRc ptRf ptSp pCore pHMap := by
  unfold lcRunHostEmitInTabs lcRunHostCoreArrays lcRunHostEmitOutRem; dsimp only; ac_rfl

private noncomputable def lcRunHostEmitRecRem (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRf : LcRunRefinePtrs) (ptSp : LcRunSpherePtrs)
    (pCore pHMap : ℕ) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let S := lcRunHostSize idx st
  let farA := lcRunHostFarA idx st
  let farR := lcRunHostFarR idx st
  let near := lcRunHostNear idx st
  let gt := sp.Γ.getD (3 * idx.n + 1) []
  let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
  Assn.list ptCr.pOutPF ops.flatten * Assn.list ptCr.pOutPO (csrListOffs ops) *
  Assn.list ptCr.pOutVF ovs.flatten * Assn.list ptCr.pOutVO (csrListOffs ovs) *
  Assn.list ptCr.pOutEF oes.flatten * Assn.list ptCr.pOutEO (csrListOffs oes) *
  Assn.list ptRf.pFaceAsA rf.faceAs_A * Assn.list ptRf.pFaceBsA rf.faceBs_A *
  Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
  Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
  Assn.list ptSp.pSphPF sps.flatten * Assn.list ptSp.pSphPO (csrListOffs sps) *
  Assn.list ptSp.pSphVF svs.flatten * Assn.list ptSp.pSphVO (csrListOffs svs) *
  Assn.list ptSp.pSphEF ses.flatten * Assn.list ptSp.pSphEO (csrListOffs ses) *
  Assn.list ptSp.pSphFA sp.sphFaceAs *
  Assn.list pHMap res.1.encode *
  Assn.list (pCore + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
  Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
    ((List.range near.1.F).map (res.2.2.getD 2 id)) *
  Assn.list (pCore + 38 + 1757 * S) gt *
  Assn.list (pCore + 38 + 2007 * S) near.2.1 *
  Assn.list (pCore + 38 + 2507 * S) near.2.2.1 *
  Assn.list (pCore + 38 + 1577 * S) farA.2.1 *
  Assn.list (pCore + 38 + 1579 * S) farA.2.2.1

private theorem lcRunHostEmit_split_rec_noHdr (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs)
    (ptSp : LcRunSpherePtrs) (pCore pHMap : ℕ) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let S := lcRunHostSize idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
    let rps := rc2.rectCells.map Cell.ports
    let rvs := rc2.rectCells.map Cell.verts
    let resE := rc2.rectCells.map Cell.edges
    lcRunHostEmitInTabs idx st ptCr ptRc ptRf ptSp *
      lcRunHostCoreArrays idx st pCore pHMap =
    Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
    Assn.list ptRc.pRectPF rps.flatten * Assn.list ptRc.pRectPO (csrListOffs rps) *
    Assn.list ptRc.pRectVF rvs.flatten * Assn.list ptRc.pRectVO (csrListOffs rvs) *
    Assn.list ptRc.pRectEF resE.flatten * Assn.list ptRc.pRectEO (csrListOffs resE) *
    Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
    Assn.list ptRf.pFaceAsR rf.faceAs_R * Assn.list ptRf.pFaceBsR rf.faceBs_R *
    Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F)
      ((List.range farR.1.F).map (res.2.2.getD 1 id)) *
    Assn.list (pCore + 38 + 1627 * S) farR.2.1 *
    Assn.list (pCore + 38 + 1629 * S) farR.2.2.1 *
    lcRunHostEmitRecRem idx st ptCr ptRf ptSp pCore pHMap := by
  unfold lcRunHostEmitInTabs lcRunHostCoreArrays lcRunHostEmitRecRem; dsimp only; ac_rfl

private noncomputable def lcRunHostEmitRendRem (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs)
    (ptSp : LcRunSpherePtrs) (pCore : ℕ) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let S := lcRunHostSize idx st
  let farA := lcRunHostFarA idx st
  let farR := lcRunHostFarR idx st
  let near := lcRunHostNear idx st
  let gt := sp.Γ.getD (3 * idx.n + 1) []
  let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let resE := rc2.rectCells.map Cell.edges
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  Assn.list ptCr.pOutPF ops.flatten * Assn.list ptCr.pOutPO (csrListOffs ops) *
  Assn.list ptCr.pOutVF ovs.flatten * Assn.list ptCr.pOutVO (csrListOffs ovs) *
  Assn.list ptCr.pOutEF oes.flatten * Assn.list ptCr.pOutEO (csrListOffs oes) *
  Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
  Assn.list ptRc.pRectPF rps.flatten * Assn.list ptRc.pRectPO (csrListOffs rps) *
  Assn.list ptRc.pRectVF rvs.flatten * Assn.list ptRc.pRectVO (csrListOffs rvs) *
  Assn.list ptRc.pRectEF resE.flatten * Assn.list ptRc.pRectEO (csrListOffs resE) *
  Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
  Assn.list ptRf.pFaceAsA rf.faceAs_A * Assn.list ptRf.pFaceBsA rf.faceBs_A *
  Assn.list ptRf.pFaceAsR rf.faceAs_R * Assn.list ptRf.pFaceBsR rf.faceBs_R *
  Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
  Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
  Assn.list ptSp.pSphPF sps.flatten * Assn.list ptSp.pSphPO (csrListOffs sps) *
  Assn.list ptSp.pSphVF svs.flatten * Assn.list ptSp.pSphVO (csrListOffs svs) *
  Assn.list ptSp.pSphEF ses.flatten * Assn.list ptSp.pSphEO (csrListOffs ses) *
  Assn.list ptSp.pSphFA sp.sphFaceAs *
  Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F)
    ((List.range farR.1.F).map (res.2.2.getD 1 id)) *
  Assn.list (pCore + 38 + 1757 * S) gt *
  Assn.list (pCore + 38 + 2007 * S) near.2.1 *
  Assn.list (pCore + 38 + 2507 * S) near.2.2.1 *
  Assn.list (pCore + 38 + 1577 * S) farA.2.1 *
  Assn.list (pCore + 38 + 1627 * S) farR.2.1 *
  Assn.list (pCore + 38 + 1629 * S) farR.2.2.1

private theorem lcRunHostEmit_split_rend (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs)
    (ptSp : LcRunSpherePtrs) (pCore pHMap : ℕ) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
    lcRunHostEmitInTabs idx st ptCr ptRc ptRf ptSp *
      lcRunHostCoreLive idx st pCore pHMap =
    Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
    Assn.list pCore [pHMap,
      pCore + 38 + 6268 * S + 3,
      pCore + 38 + 6268 * S + 3 + farA.1.F,
      pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
      near.2.2.2, pCore + 38 + 1757 * S, gt.length,
      pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
      pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
      pCore + 38 + 1627 * S, pCore + 38 + 1629 * S] *
    Assn.list pHMap res.1.encode *
    Assn.list (pCore + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
    Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
      ((List.range near.1.F).map (res.2.2.getD 2 id)) *
    Assn.list (pCore + 38 + 1579 * S) farA.2.2.1 *
    lcRunHostEmitRendRem idx st ptCr ptRc ptRf ptSp pCore := by
  unfold lcRunHostEmitInTabs lcRunHostCoreLive lcRunHostEmitRendRem; dsimp only; ac_rfl

attribute [local irreducible] lcRunHostEmitInTabs lcRunHostCoreLive lcRunHostCoreArrays
  lcRunHostEmitNearRem lcRunHostEmitOutRem lcRunHostEmitRecRem lcRunHostEmitRendRem

private theorem lcRunHostEmitAll_cost_le (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    lcRunHostDoEmitNearCost idx st + lcRunHostDoEmitOutCost idx st +
    lcRunHostDoEmitRecCost idx st + lcRunHostDoEmitRendCost idx st + 400 ≤
      lcRunHostEmitAllCost idx st := by
  have hS : 1 ≤ lcRunHostSize idx st := by unfold lcRunHostSize; dsimp only; wr_omega
  unfold lcRunHostDoEmitNearCost lcRunHostDoEmitOutCost lcRunHostDoEmitRecCost
    lcRunHostDoEmitRendCost lcRunHostEmitAllCost
  wr_omega

private theorem lcRunHostEmitAll_size_pos (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    1 ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lcRunHostEmitAll_finish {cred : ℤ} (hcred : 0 ≤ cred)
    {pEmitScr S gtLen : ℕ} (hS : 1 ≤ S) (hgt : gtLen ≤ 250 * S)
    {T L H B : Assn} :
    $ cred *
      [T, L,
       Assn.free (pEmitScr + 252 * S + 2) (2 * S - 2),
       Assn.free (pEmitScr + 274 * S) (6 * S),
       Assn.free (pEmitScr + gtLen) (250 * S - gtLen),
       Assn.block (pEmitScr + 250 * S) (2 * S),
       Assn.block pEmitScr gtLen,
       Assn.block (pEmitScr + 252 * S) 2,
       Assn.block (pEmitScr + 254 * S) (20 * S),
       H, B].prod ≤
    (T * L * Assn.block pEmitScr (280 * S) * H * B) * Assn.gc := by
  have hjoin := lcRunHostMain_emitScr_join pEmitScr S gtLen hS hgt
  have hEq : $ cred *
      [T, L,
       Assn.free (pEmitScr + 252 * S + 2) (2 * S - 2),
       Assn.free (pEmitScr + 274 * S) (6 * S),
       Assn.free (pEmitScr + gtLen) (250 * S - gtLen),
       Assn.block (pEmitScr + 250 * S) (2 * S),
       Assn.block pEmitScr gtLen,
       Assn.block (pEmitScr + 252 * S) 2,
       Assn.block (pEmitScr + 254 * S) (20 * S),
       H, B].prod =
      ((T * L * H * B) *
        (Assn.block pEmitScr gtLen *
         Assn.free (pEmitScr + gtLen) (250 * S - gtLen) *
         Assn.block (pEmitScr + 250 * S) (2 * S) *
         Assn.block (pEmitScr + 252 * S) 2 *
         Assn.free (pEmitScr + 252 * S + 2) (2 * S - 2) *
         Assn.block (pEmitScr + 254 * S) (20 * S) *
         Assn.free (pEmitScr + 274 * S) (6 * S))) * $ cred := by
    simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  rw [hEq]
  calc _ ≤ ((T * L * H * B) * Assn.block pEmitScr (280 * S)) * Assn.gc :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hjoin) (Assn.noDebt_credits hcred)
    _ = (T * L * Assn.block pEmitScr (280 * S) * H * B) * Assn.gc := by ac_rfl

/-- Verification of `lcRunHostEmitAll` against `lcRunHostEmitAllSpec` in
`lcRunHostEmitAllCost idx st = 290000 * lcRunHostSize idx st` time. -/
public theorem lcRunHostEmitAll_meets {w : ℕ} {p : Program}
    {fn doEmitNearP doEmitOutP doEmitRecP doEmitRendP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostEmitAll doEmitNearP doEmitOutP doEmitRecP doEmitRendP))
    (hNear : Meets w p doEmitNearP ((lcRunHostDoEmitNearSpec w).withCost fun x _ =>
      lcRunHostDoEmitNearCost x.1 x.2.1))
    (hOut : Meets w p doEmitOutP ((lcRunHostDoEmitOutSpec w).withCost fun x _ =>
      lcRunHostDoEmitOutCost x.1 x.2.1))
    (hRec : Meets w p doEmitRecP ((lcRunHostDoEmitRecSpec w).withCost fun x _ =>
      lcRunHostDoEmitRecCost x.1 x.2.1))
    (hRend : Meets w p doEmitRendP ((lcRunHostDoEmitRendSpec w).withCost fun x _ =>
      lcRunHostDoEmitRendCost x.1 x.2.1)) :
    Meets w p fn ((lcRunHostEmitAllSpec w).withCost fun x _ =>
      lcRunHostEmitAllCost x.1 x.2.1) := by
  have hRendPin := lcRunHostDoEmitRend_keep_pHMap hRend
  clear hRend
  sep_enter ⟨idx, st, ptCr, ptRc, ptRf, ptSp, pHMap⟩ with
    hFacts hCrF hRcF hRfF hSpF hHMapFit hCoreFit hScrFit hHostFit hw4
  have hSpos : 1 ≤ lcRunHostSize idx st := lcRunHostEmitAll_size_pos idx st
  have hCostBud := lcRunHostEmitAll_cost_le idx st
  have hgtLe : ((letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).Γ.getD (3 * idx.n + 1) []).length ≤
      250 * lcRunHostSize idx st := hFacts.hNear.2.2.2.2.2.2.2.1
  -- 1. Split header off `lcRunHostCoreLive`, save `pHMapSaved := mem[pCore]`, split `pEmitScr`
  sep_apply (lcRunHostCoreLive_split_hdr idx st pCore pHMap)
  sep_step
  have hpHMapSaved : pHMapSaved = pHMap := by assumption
  subst pHMapSaved
  sep_apply (lcRunHostMain_emitScr_split pEmitScr (lcRunHostSize idx st) hSpos)
  -- 2. Call DoEmitNear
  sep_apply (lcRunHostEmit_split_near_noHdr idx st ptCr ptRc ptRf ptSp pCore pHMap)
  sep_step from (idx, st, ptSp)
  sep_apply (lcRunHostEmit_split_near_noHdr idx st ptCr ptRc ptRf ptSp pCore pHMap).symm
  -- 3. Call DoEmitOut
  sep_apply (lcRunHostEmit_split_out_noHdr idx st ptCr ptRc ptRf ptSp pCore pHMap)
  sep_step from (idx, st, ptCr, ptRf)
  sep_apply (lcRunHostEmit_split_out_noHdr idx st ptCr ptRc ptRf ptSp pCore pHMap).symm
  -- 4. Call DoEmitRec
  sep_apply (lcRunHostEmit_split_rec_noHdr idx st ptCr ptRc ptRf ptSp pCore pHMap)
  sep_step from (idx, st, ptRc, ptRf)
  sep_apply (lcRunHostEmit_split_rec_noHdr idx st ptCr ptRc ptRf ptSp pCore pHMap).symm
  -- 5. Restore `mem[pCore] := pHMap` and re-join `lcRunHostCoreLive`
  sep_apply (Assn.list_cons (a := pCore) (x := pHMap_3))
  sep_step
  sep_apply (fun xs => (Assn.list_cons pCore pHMap xs).symm)
  sep_apply (lcRunHostCoreLive_split_hdr idx st pCore pHMap).symm
  -- 6. Call pinned DoEmitRend
  sep_apply (lcRunHostEmit_split_rend idx st ptCr ptRc ptRf ptSp pCore pHMap)
  sep_step from (idx, st, ptCr, pHMap)
  sep_apply (lcRunHostEmit_split_rend idx st ptCr ptRc ptRf ptSp pCore pHMap).symm
  -- 7. Return hLen and merge pEmitScr blocks
  refine SE.ret (v := hLen) (n := 2) ((EvalsTo.reg 12).congr_val rfl) rfl rfl ?_
  dsimp only [Spec.withCost, lcRunHostEmitAllSpec]
  refine le_trans (lcRunHostEmitAll_finish ?_ hSpos hgtLe) ?_
  · wr_omega
  refine Assn.mul_le_mul_of_le
    (le_iSup_of_le pCore (le_iSup_of_le pEmitScr (le_iSup_of_le pHostEnc ?_))) le_rfl
  exact le_trans (Assn.le_pure_mul (And.intro (rfl : [ptCr.pDesc, ptRc.pDesc, ptRf.pDesc, ptSp.pDesc,
    pCore, lcRunHostSize idx st, pEmitScr, pHostEnc] = _) hhLen) le_rfl)
    (le_of_eq (by simp only [mul_assoc]; rfl))

end EmitAllProof

end MinorDecomp
