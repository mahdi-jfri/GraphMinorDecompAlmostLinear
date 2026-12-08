/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunMainFootprint
public import MinorDecomp.Nest.BandAlgoLetterChildEntryHSpec
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSpec
public import MinorDecomp.Nest.Lemma107ContractHandle
public import MinorDecomp.Surface.Contract
import MinorDecomp.Nest.BandAlgoLetterHandleRunStripAux
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Handle Run Helpers, Bounds, Hypothesis Specs, and Reclamation (`BandAlgoLetterHandleRunMainAux`)

Supports `bandLetterHandleRun` (`Nest/BandAlgoLetterHandleRunMain.lean`):

1. **Computed allocation sizes and combined factor** (`lhRunMainRectSz1`, `lhRunMainRectAlloc`,
   `bandLetterHandleRunC`).
2. **Hypothesis specs for Stages (d)–(f)** (`lhRunMainSphereSpec`, `lhRunMainHostSpec`,
   `lhRunMainOutSpec`): matching `BandAlgoLetterHandleRunTabs2.lean`.
3. **GC-post variant and reclamation** (`LhRunOutWitness`, `lhRunReclaimGap`, `lhRunPostCore`,
   `lemma107HandleRunGcSpec`, `bandLetterHandleRun_reclaim`) plus `lhRunCrop_drop_junk_card`.
4. **Descriptor-split helpers** (`lhRunMain_cropTabs_split_desc`, `lhRunMain_rectTabs_split_desc`,
   `lhRunMain_stripHit_split_hdr`, `lhRunMain_stripHitTail_noDebt`, `lhRunMain_cropDesc_slots`,
   `lhRunMain_rectDesc_slots`).
5. **Stage (a)–(c) pure size/cost bounds** (`lhRunMain_crop_bounds`,
   `lhRunMain_strip_rect_bounds`): linearly bounding all Stage (a)–(c) space and cost budgets in
   `idx.cylEnc.length + idx.linkEnc.length + idx.n + 1`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Computed Allocation Sizes and Combined Cost/Space Factor -/

/-- Upper bound on `bandStripRectSize (lhRunRectInput idx st 1)` using `(cr.P_crop 1).encode.length`
in place of `st.st₂.Q_orig.encode.length`, computable directly from `LhRunCropPtrs.desc` and
`out2Buf`. -/
noncomputable def lhRunMainRectSz1 (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  3 + 4 * rc.S_g.graph.m + 3 * rc.S_g.graph.n + 2 * (cr.P_crop 1).encode.length +
    st.st₂.XQ.length + st.st₂.YQ.length + st.st₂.R_st.encode.length +
    idx.S.graph.n + idx.S.graph.m + idx.n

/-- Total heap block carved by `bandLetterHandleRun` for Stage (b) (`lhRunRect`), covering both
family `0` (`2000 * lhRunRectSz0 idx st`) and family `1` (`2000 * lhRunMainRectSz1 idx st`). -/
noncomputable def lhRunMainRectAlloc (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  2000 * lhRunRectSz0 idx st + 2000 * lhRunMainRectSz1 idx st

/-- Stage (d) linear size measure for the handle case (every term is bounded by
`inSz + lhCropTabsCard + lhRectTabsCard 0 + lhRectTabsCard 1 + lhRefineTabsCard` via the
Stage (a)–(c) heap footprints). -/
noncomputable def lhRunSphereSize (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  idx.cylEnc.length + idx.n +
  cr.ring.Ω_g.length + rfA.M.F + (rfR 0).M.F + (rfR 1).M.F +
  cr.ring.outerCells.length + (rc 0).rectCells.length + (rc 1).rectCells.length +
  (cr.ring.outerCells.map Cell.ports).flatten.length +
  (cr.ring.outerCells.map Cell.verts).flatten.length +
  (cr.ring.outerCells.map Cell.edges).flatten.length +
  ((rc 0).rectCells.map Cell.ports).flatten.length +
  ((rc 0).rectCells.map Cell.verts).flatten.length +
  ((rc 0).rectCells.map Cell.edges).flatten.length +
  ((rc 1).rectCells.map Cell.ports).flatten.length +
  ((rc 1).rectCells.map Cell.verts).flatten.length +
  ((rc 1).rectCells.map Cell.edges).flatten.length +
  (Transaction.mk (rc 0).rails_S).encode.length +
  (Transaction.mk (rc 1).rails_S).encode.length +
  (rc 0).inX.length + (rc 0).inY.length + (rc 0).inR.length + (rc 0).inL.length +
  (rc 1).inX.length + (rc 1).inY.length + (rc 1).inR.length + (rc 1).inL.length +
  (rc 0).Zl.length + (rc 1).Zl.length + 1

/-- Exact linear heap-space budget of Stage (d) (`lhRunSphere`). -/
noncomputable def lhRunSphereSpace (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  (5000 * idx.n + 20000) * lhRunSphereSize idx st

/-- Exact linear time budget of Stage (d) (`lhRunSphere`). -/
noncomputable def lhRunSphereCost (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  (1000000 * idx.n + 4000000) * lhRunSphereSize idx st

/-- Computable `(p, n)` budget factor bounding both `lhRunSphereSpace` and `lhRunSphereCost`
in terms of `C_strip` (via the Stage (a)–(c) heap footprints). -/
def lhRunSphereCapC (C_strip : ℕ → ℕ) : ℕ × ℕ → ℕ :=
  fun (p, n) => (1000000 * n + 4000000) * (540000 * C_strip p + 6800000)

/-- Space budget of Stage (f) (`lhRunOut`), linear in `lhRunChildCylSpace`, `hs.H.encode.length`,
`idx.cylEnc.length`, and `idx.n`. -/
noncomputable def lhRunOutSpace (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx; let rc := lhRcD idx st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let hs := letterHandleHostDet cr rc rfA rfR sp
  let out := letterHandleOutDet idx cr rc sp
  let sphLen := (lpSphereWords (lhSphRec (idx := idx) sp out.opening)).length
  let cylSpace := lhRunChildCylSpace idx.n idx.cylEnc.length sphLen idx.n
  2 * cylSpace + 2 * hs.H.encode.length + 30 * idx.cylEnc.length + 10 * idx.n + 100

/-- Time budget of Stage (f) (`lhRunOut`), linear in `lhRunChildCylCost`, `hs.H.encode.length`,
`idx.cylEnc.length`, and `idx.n`. -/
noncomputable def lhRunOutCost (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx; let rc := lhRcD idx st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let hs := letterHandleHostDet cr rc rfA rfR sp
  let out := letterHandleOutDet idx cr rc sp
  let sphLen := (lpSphereWords (lhSphRec (idx := idx) sp out.opening)).length
  let cylCost := lhRunChildCylCost idx.n idx.cylEnc.length sphLen idx.n
  3 * cylCost + 1000 * hs.H.encode.length + 3000 * idx.cylEnc.length + 1000 * idx.n + 5000

/-- Computable `(p, n)` budget factor bounding both `lhRunOutSpace` and `lhRunOutCost`. -/
def lhRunOutCapC (C_sph C_host : ℕ × ℕ → ℕ) : ℕ × ℕ → ℕ :=
  fun (p, n) =>
    3060000 * (n + 1) * C_sph (p, n) + 1000 * C_host (p, n) + 3065000 * (n + 1)

/-- Computable `(p, n)` budget factor bounding both `lhRunHostSpace` and `lhRunHostCost`.
The size `lhRunHostSize idx st` of Stage (e) is at most twice the Stage (d) budget
`lhRunSphereSpace idx st` (by the Stage (a)–(d) heap footprints), which is at most
`lemma107Cost (lhRunSphereCapC C_strip) idx`. -/
def lhRunHostCapC (C_strip : ℕ → ℕ) : ℕ × ℕ → ℕ :=
  fun pn => 400000 * lhRunSphereCapC C_strip pn

/-- Combined computable `(p, n)` factor for `bandLetterHandleRun` in `lemma107HandleRunSpec`. -/
def bandLetterHandleRunC (C_strip : ℕ → ℕ) : ℕ × ℕ → ℕ :=
  fun (p, n) =>
    35000000 * C_strip p + 435000000 + lhRunSphereCapC C_strip (p, n) +
      lhRunHostCapC C_strip (p, n) +
      lhRunOutCapC (lhRunSphereCapC C_strip) (lhRunHostCapC C_strip) (p, n)

/-! ## 2. Hypothesis Specifications for Stages (d), (e), and (f) -/

/-- Specification for Stage (d) (`lhRunSphere`, calls 19–23):
reads `lhRunInputTabs * lhRunCropTabs * lhRunRectTabs 0 * lhRunRectTabs 1 * lhRunRefineTabs`,
carves at most `lhRunSphereSpace idx st` words from `hp`, writes `lhRunSphereTabs` with descriptor
at `hp` and `LhRunSphChordOk idx st`, and returns `newHp` with
`hp ≤ newHp ≤ hp + lhRunSphereSpace idx st`. -/
noncomputable def lhRunMainSphereSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × LhRunInputPtrs × LhRunCropPtrs ×
      LhRunRectPtrs × LhRunRectPtrs × LhRunRefinePtrs × ℕ) where
  pre := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptRef, rem) args =>
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    ⨆ (hp : ℕ),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
               ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, hp] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧ lhRunStripPost idx st ∧
        ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
        pr0.Fits idx.S.graph (rc 0) w ∧ pr1.Fits idx.S.graph (rc 1) w ∧
        ptRef.Fits idx cr rc w ∧
        hp + lhRunSphereSpace idx st + rem < 2 ^ w⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (rc 0) pr0 *
      lhRunRectTabs idx.S.graph (rc 1) pr1 *
      lhRunRefineTabs idx cr rc ptRef *
      Assn.free hp (lhRunSphereSpace idx st + rem)
  post := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptRef, rem) args ret =>
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    ⨆ (hp : ℕ) (newHp : ℕ) (ptSp : LhRunSpherePtrs),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
               ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, hp] ∧
        ret = newHp ∧ ptSp.pDesc = hp ∧ ptSp.Fits idx cr rc rfA rfR w ∧
        LhRunSphChordOk idx st ∧
        hp ≤ newHp ∧ newHp ≤ hp + lhRunSphereSpace idx st⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (rc 0) pr0 *
      lhRunRectTabs idx.S.graph (rc 1) pr1 *
      lhRunRefineTabs idx cr rc ptRef *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      Assn.free newHp rem * Assn.gc

/-- Specification for Stage (e) (`lhRunHost`, call 24):
reads the Stage (a)–(d) tables, carves at most `lhRunHostSpace idx st` words from `hp`, writes
`lhRunHostTabs` with descriptor at `hp`, and returns `newHp` with
`hp ≤ newHp ≤ hp + lhRunHostSpace idx st`. Its time budget is `lhRunHostCost idx st`
(`Nest/BandAlgoLetterHandleRunHostSpec.lean`). -/
noncomputable def lhRunMainHostSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × LhRunInputPtrs × LhRunCropPtrs ×
      LhRunRectPtrs × LhRunRectPtrs × LhRunRefinePtrs × LhRunSpherePtrs × ℕ) where
  pre := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptRef, ptSp, rem) args =>
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    ⨆ (hp : ℕ),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
               ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, ptSp.pDesc, hp] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧ lhRunStripPost idx st ∧
        LhRunSphChordOk idx st ∧
        ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
        pr0.Fits idx.S.graph (rc 0) w ∧ pr1.Fits idx.S.graph (rc 1) w ∧
        ptRef.Fits idx cr rc w ∧ ptSp.Fits idx cr rc rfA rfR w ∧
        hp + lhRunHostSpace idx st + rem < 2 ^ w⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (rc 0) pr0 *
      lhRunRectTabs idx.S.graph (rc 1) pr1 *
      lhRunRefineTabs idx cr rc ptRef *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      Assn.free hp (lhRunHostSpace idx st + rem)
  post := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptRef, ptSp, rem) args ret =>
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let hs := letterHandleHostDet cr rc rfA rfR sp
    ⨆ (hp : ℕ) (newHp : ℕ) (ptHost : LhRunHostPtrs),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
               ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, ptSp.pDesc, hp] ∧
        ret = newHp ∧ ptHost.pDesc = hp ∧ ptHost.Fits hs w ∧
        hp ≤ newHp ∧ newHp ≤ hp + lhRunHostSpace idx st⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (rc 0) pr0 *
      lhRunRectTabs idx.S.graph (rc 1) pr1 *
      lhRunRefineTabs idx cr rc ptRef *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      lhRunHostTabs hs ptHost *
      Assn.free newHp rem * Assn.gc

/-- Specification for Stage (f) (`lhRunOut`, calls 27–32):
reads the input, restriction, rect, sphere, and host tables, writes
`out = (letterHandleDet idx st).answerWords` at `outPtr` with `(outPtr, out.length)` at
`(hp, hp + 1)`, and returns `v` with
`hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + lhRunOutSpace idx st`. -/
noncomputable def lhRunMainOutSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × LhRunInputPtrs × LhRunCropPtrs ×
      LhRunRectPtrs × LhRunRectPtrs × LhRunSpherePtrs × LhRunHostPtrs × ℕ) where
  pre := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptSp, ptHost, rem) args =>
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let hs := letterHandleHostDet cr rc rfA rfR sp
    ⨆ (hp : ℕ),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptIn.gapPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
               ptSp.pDesc, ptHost.pDesc, hp] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧ lhRunStripPost idx st ∧
        LhRunSphChordOk idx st ∧
        ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
        pr0.Fits idx.S.graph (rc 0) w ∧ pr1.Fits idx.S.graph (rc 1) w ∧
        ptSp.Fits idx cr rc rfA rfR w ∧ ptHost.Fits hs w ∧
        hp + lhRunOutSpace idx st + rem < 2 ^ w⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (rc 0) pr0 *
      lhRunRectTabs idx.S.graph (rc 1) pr1 *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      lhRunHostTabs hs ptHost *
      Assn.free hp (lhRunOutSpace idx st + rem)
  post := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptSp, ptHost, rem) args ret =>
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let hs := letterHandleHostDet cr rc rfA rfR sp
    ⨆ (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptIn.gapPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
               ptSp.pDesc, ptHost.pDesc, hp] ∧
        hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ ret ∧ ret ≤ hp + lhRunOutSpace idx st ∧
        out = (letterHandleDet idx st).answerWords⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (rc 0) pr0 *
      lhRunRectTabs idx.S.graph (rc 1) pr1 *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      lhRunHostTabs hs ptHost *
      (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr out *
      Assn.block (outPtr + out.length) (ret - (outPtr + out.length)) *
      Assn.free ret rem * Assn.gc

/-! ## 3. GC-Post Variant of `lemma107HandleRunSpec` and Reclaim Record -/

/-- Witness bundle for reclaiming work memory around the emitted answer of `bandLetterHandleRun`. -/
structure LhRunOutWitness where
  cylPtr : ℕ
  linkPtr : ℕ
  gapPtr : ℕ
  hp : ℕ
  outPtr : ℕ
  out : List ℕ

/-- The cells of the work heap around the answer `(outPtr, out)` that `bandLetterHandleRun_reclaim`
turns into the two `Assn.block`s required by `lemma107HandleRunSpec`. -/
def lhRunReclaimGap (z : LhRunOutWitness) (v : ℕ) : Set ℕ :=
  Set.Ico (z.hp + 2) z.outPtr ∪ Set.Ico (z.outPtr + z.out.length) v

/-- Owned output assertion of `lemma107HandleRunSpec` without the two reclaimed work blocks. -/
noncomputable def lhRunPostCore (c : ℕ × ℕ → ℕ) (idx : Lemma107Idx) (args : List ℕ) (v : ℕ)
    (z : LhRunOutWitness) : Assn :=
  ⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, z.cylPtr, idx.cylEnc.length, z.linkPtr,
      idx.linkEnc.length, z.gapPtr, z.hp] ∧
    z.hp + 2 ≤ z.outPtr ∧ z.outPtr + z.out.length ≤ v ∧ v ≤ z.hp + lemma107Cost c idx ∧
    lemma107HandleRunPost idx z.out⌝ *
  Assn.list z.cylPtr idx.cylEnc * Assn.list z.linkPtr idx.linkEnc * Assn.list z.gapPtr idx.gapEnc *
  Assn.list z.hp [z.outPtr, z.out.length] * Assn.list z.outPtr z.out * Assn.free v idx.rem

/-- `lemma107HandleRunSpec` with `Assn.gc` in place of the two work-heap `Assn.block`s. -/
noncomputable def lemma107HandleRunGcSpec (w : ℕ) (c : ℕ × ℕ → ℕ) : Spec Lemma107Idx where
  pre := (lemma107HandleRunSpec w c).pre
  post := fun idx args v => (⨆ z : LhRunOutWitness, lhRunPostCore c idx args v z) * Assn.gc

end

/-! ## 4. Stage (a) Junk-Drop Helper and Descriptor-Split Helpers -/

private def LhZeroCredit (P : Assn) : Prop := ∀ h c, P h c → c = 0

private lemma lhZeroCredit_list (p : ℕ) (xs : List ℕ) : LhZeroCredit (Assn.list p xs) := by
  intro h c hh; rw [Assn.list_eq_cells] at hh; exact hh.2

private lemma lhZeroCredit_mul {A B : Assn} (hA : LhZeroCredit A) (hB : LhZeroCredit B) :
    LhZeroCredit (A * B) := by
  rintro h c ⟨h1, h2, c1, c2, -, -, rfl, hh1, hh2⟩
  rw [hA h1 c1 hh1, hB h2 c2 hh2]; rfl

/-- `lhRunCropTabs` holds only at zero credit (being a separating product of `Assn.list`s). -/
public lemma lhZeroCredit_cropTabs (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    ∀ h c, lhRunCropTabs idx pt h c → c = 0 := by
  change LhZeroCredit (lhRunCropTabs idx pt)
  have hd0 : LhZeroCredit (Assn.list pt.pDesc (pt.desc idx)) := lhZeroCredit_list _ _
  unfold lhRunCropTabs; dsimp only
  repeat first | exact hd0 | apply lhZeroCredit_mul
  all_goals exact lhZeroCredit_list _ _

/-- Drop the junk next to the Stage (a) restriction tables, and extract `lhCropTabsCard idx ≤ n`
when the tables and the junk fit in a block of `n` words. -/
public theorem lhRunCrop_drop_junk_card {idx : Lemma107Idx} {pt : LhRunCropPtrs} {junk : Assn}
    {p n : ℕ} (hle : lhRunCropTabs idx pt * junk ≤ Assn.block p n) :
    lhRunCropTabs idx pt * junk ≤
      ⌜lhCropTabsCard idx ≤ n⌝ * (lhRunCropTabs idx pt * Assn.gc) := by
  intro h c hh
  have hblk := hle h c hh
  have hc0 : 0 ≤ c := Assn.noDebt_block p n h c hblk
  rcases hh with ⟨h1, h2, c1, c2, hd, rfl, rfl, hh1, hh2⟩
  have hc1 : c1 = 0 := lhZeroCredit_cropTabs idx pt h1 c1 hh1
  have hcard : lhCropTabsCard idx ≤ n :=
    lcHeapCard_le_of_sub (lhHeapCard_cropTabs idx pt) (lcHeapCard_block p n) hh1 hblk
      (fun a ha => lcUnion_ne_none_left ha)
  exact Assn.pure_mul_apply.mpr ⟨hcard, h1, h2, c1, c2, hd, rfl, rfl, hh1, by change 0 ≤ c2; wr_omega⟩

/-- Tail of `lhRunCropTabs` after its 52-word descriptor. -/
public noncomputable def lhRunCropTabsTail (idx : Lemma107Idx) (pt : LhRunCropPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  Assn.list pt.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table rc.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc rc.M_out) *
  Assn.list pt.pOCFace (rc.outerCells.map Cell.face) *
  Assn.list pt.pOCNp (rc.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOCPF ops.flatten * Assn.list pt.pOCPO (csrListOffs ops) *
  Assn.list pt.pOCVF ovs.flatten * Assn.list pt.pOCVO (csrListOffs ovs) *
  Assn.list pt.pOCEF oes.flatten * Assn.list pt.pOCEO (csrListOffs oes) *
  Assn.list pt.pSgG rc.S_g.graph.encode * Assn.list pt.pSgSites rc.S_g.sites *
  Assn.list pt.pXSubA (cr.X_sub 0) * Assn.list pt.pYSubA (cr.Y_sub 0) *
  Assn.list pt.pXSubB (cr.X_sub 1) * Assn.list pt.pYSubB (cr.Y_sub 1) *
  Assn.list pt.pPcropA (cr.P_crop 0).encode * Assn.list pt.pPcropB (cr.P_crop 1).encode *
  Assn.list pt.pR0Verts r0Verts * Assn.list pt.pMCI0 rc.mCI0 *
  Assn.list pt.pKeptV rc.keptV * Assn.list pt.pKeptE rc.keptE *
  Assn.list pt.pOmG rc.Ω_g * Assn.list pt.pOmMask rc.omMask * Assn.list pt.pB0 rc.b0 *
  Assn.list pt.pVMask rc.vMask_g * Assn.list pt.pEMask rc.eMask_g

/-- Tail of `lhRunRectTabs` after its 38-word descriptor. -/
public noncomputable def lhRunRectTabsTail (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) : Assn :=
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  Assn.list pt.pZl rc.Zl * Assn.list pt.pZMask (markListMask G.n rc.Zl) *
  Assn.list pt.pSelAll rc.selAll * Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
  Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
  Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRCPF ops.flatten * Assn.list pt.pRCPO (csrListOffs ops) *
  Assn.list pt.pRCVF ovs.flatten * Assn.list pt.pRCVO (csrListOffs ovs) *
  Assn.list pt.pRCEF oes.flatten * Assn.list pt.pRCEO (csrListOffs oes) *
  Assn.list pt.pRVMask rc.rectVMask * Assn.list pt.pREMask rc.rectEMask *
  Assn.list pt.pInX rc.inX * Assn.list pt.pInR rc.inR *
  Assn.list pt.pInY rc.inY * Assn.list pt.pInL rc.inL

/-- Tail of `lhRunStripHitMem` after the three header words read by `bandLetterHandleRun`
(`outBuf + 0`, `outBuf + 1`, `outBuf + 6`). -/
public noncomputable def lhRunStripHitTail (outBuf hpEnd : ℕ) (S : Society)
    (sp : LetterStripPart) (rPtr : ℕ) : Assn :=
  let n := S.graph.n; let m := S.graph.m; let sLen := S.sites.length
  let origV := subOrigV n (markPred sp.M_V); let origE := maskOrigE S.graph sp.M_E
  (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 5 ↦ rPtr) * (outBuf + 7 ↦ hpEnd) *
  Assn.list (outBuf + 8) sp.XQ * Assn.block (outBuf + 8 + sp.XQ.length) (sLen - sp.XQ.length) *
  Assn.list (outBuf + 8 + sLen) sp.YQ *
  Assn.block (outBuf + 8 + sLen + sp.YQ.length) (sLen - sp.YQ.length) *
  Assn.list (outBuf + 8 + 2 * sLen) sp.M_V * Assn.list (outBuf + 8 + 2 * sLen + n) sp.M_E *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
  Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
  Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length) *
  Assn.list rPtr sp.R_st.encode

public theorem lhRunMain_cropTabs_split_desc (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    lhRunCropTabs idx pt = Assn.list pt.pDesc (pt.desc idx) * lhRunCropTabsTail idx pt := by
  unfold lhRunCropTabs lhRunCropTabsTail; simp only [mul_assoc]

public theorem lhRunMain_rectTabs_split_desc (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) :
    lhRunRectTabs G rc pt = Assn.list pt.pDesc (pt.desc rc) * lhRunRectTabsTail G rc pt := by
  unfold lhRunRectTabs lhRunRectTabsTail; simp only [mul_assoc]

public theorem lhRunMain_stripHit_split_hdr (outBuf hpEnd : ℕ) (S : Society)
    (sp : LetterStripPart) (rPtr : ℕ) :
    lhRunStripHitMem outBuf hpEnd S sp rPtr =
      (outBuf ↦ sp.XQ.length) * (outBuf + 1 ↦ sp.YQ.length) *
      (outBuf + 6 ↦ sp.R_st.encode.length) * lhRunStripHitTail outBuf hpEnd S sp rPtr := by
  unfold lhRunStripHitMem lhRunStripHitTail; dsimp only; ac_rfl

public lemma lhRunMain_stripHitTail_noDebt (outBuf hpEnd : ℕ) (S : Society)
    (sp : LetterStripPart) (rPtr : ℕ) :
    Assn.NoDebt (lhRunStripHitTail outBuf hpEnd S sp rPtr) := by
  unfold lhRunStripHitTail; dsimp only
  repeat apply Assn.NoDebt.mul
  all_goals first
    | exact Assn.noDebt_pointsTo _ _
    | exact Assn.noDebt_list _ _
    | exact Assn.noDebt_block _ _

public theorem lhRunMain_cropDesc_slots (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    (pt.desc idx).length = 52 ∧
    (pt.desc idx).getD 4 0 = idx.S.graph.n ∧
    (pt.desc idx).getD 5 0 = idx.S.graph.m ∧
    (pt.desc idx).getD 6 0 = rc.M_out.F ∧
    (pt.desc idx).getD 9 0 = rc.outerCells.length ∧
    (pt.desc idx).getD 10 0 = rc.keptV.length ∧
    (pt.desc idx).getD 11 0 = rc.keptE.length ∧
    (pt.desc idx).getD 18 0 = (cr.P_crop 1).encode.length :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem lhRunMain_rectDesc_slots (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) :
    (pt.desc rc).length = 38 ∧
    (pt.desc rc).getD 2 0 = rc.M_rect.F ∧
    (pt.desc rc).getD 4 0 = rc.rectCells.length :=
  ⟨rfl, rfl, rfl⟩

/-! ## 5. Pure Linear Size and Cost Bounds for Stages (a)–(c) -/

section SizeBounds

attribute [local irreducible] letterHandleCropDet letterHandleRectDet
  cylParts encParts Lemma107Idx.cylEnc

private lemma lhRunMain_graph_encode_len (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  unfold Graph.encode Graph.m encPairs; simp only [List.length_cons]
  have hf : (G.edges.flatMap fun p => [p.1, p.2]).length = 2 * G.edges.length := by
    induction G.edges with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      wr_omega
  wr_omega

private lemma lhRunMain_outerCells_le (cells : List Cell) (shrunk : List ℕ) (M : Map)
    (side : List ℕ) :
    let oc := cropOuterCellsDet cells shrunk M side
    oc.length ≤ cells.length ∧
    (oc.map Cell.edges).flatten.length ≤ (cells.map Cell.edges).flatten.length := by
  intro oc
  have haux : ∀ k (hk : k ≤ cells.length),
      let Ok := (List.range k).filterMap fun i =>
        if side.getD (shrunk.getD i 0) 0 == 1 then
          some (Cell.mk (cells.getD i emptyCell).ports (cells.getD i emptyCell).verts
            (cells.getD i emptyCell).edges
            (((keptFlagsBySide M side).map Fin.val).idxOf (shrunk.getD i 0)))
        else none
      Ok.length ≤ k ∧
      (Ok.map Cell.edges).flatten.length ≤ ((cells.take k).map Cell.edges).flatten.length := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < cells.length := by wr_omega
      obtain ⟨h1, h2⟩ := ih (by wr_omega)
      dsimp only at h1 h2 ⊢
      rw [List.range_succ, List.filterMap_append, List.take_add_one, List.getElem?_eq_getElem hk_lt]
      simp only [List.filterMap_cons, List.filterMap_nil, Option.toList_some, List.length_append,
        List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
      split_ifs
      · simp only [List.length_singleton, List.map_singleton, List.flatten_singleton,
          List.getD_eq_getElem _ _ hk_lt]
        wr_omega
      · simp only [List.length_nil, List.map_nil, List.flatten_nil, Nat.add_zero]; wr_omega
  simpa [oc, cropOuterCellsDet] using haux cells.length le_rfl

private lemma lhRunMain_cyl_size_bounds (idx : Lemma107Idx) :
    idx.S.graph.n ≤ idx.cylEnc.length ∧
    idx.S.graph.m ≤ idx.cylEnc.length ∧
    idx.T.map.F ≤ idx.cylEnc.length ∧
    idx.R.cells.length ≤ idx.cylEnc.length ∧
    (idx.R.cells.map Cell.edges).flatten.length ≤ idx.cylEnc.length ∧
    idx.s ≤ idx.cylEnc.length ∧
    (∀ i (hi : i < idx.s), (idx.C ⟨i, hi⟩).verts.length ≤ idx.cylEnc.length) := by
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hlsLen : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    cylParts_length idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hE : idx.cylEnc = encParts ls := by unfold Lemma107Idx.cylEnc encodeCylinder; rfl
  have hls_lt : ls.length < idx.cylEnc.length := by rw [hE, encParts_length]; wr_omega
  have hG_le : idx.S.graph.encode.length ≤ idx.cylEnc.length := by
    rw [hE, ← cylParts_getD_graph idx.T idx.hR idx.arcChoice idx.hN idx.P]
    exact lhRun_part_len_le_encParts ls (by wr_omega)
  have hR_le : idx.R.encode.length ≤ idx.cylEnc.length := by
    rw [hE, ← cylParts_getD_rendition idx.T idx.hR idx.arcChoice idx.hN idx.P]
    exact lhRun_part_len_le_encParts ls (by wr_omega)
  have hM_le : idx.T.map.encode.length ≤ idx.cylEnc.length := by
    rw [hE, ← cylParts_getD_map idx.T idx.hR idx.arcChoice idx.hN idx.P]
    exact lhRun_part_len_le_encParts ls (by wr_omega)
  have hGenc := lhRunMain_graph_encode_len idx.S.graph
  have hMenc : idx.T.map.encode.length = 1 + 4 * idx.T.map.F := glueNodeMap_encode_length idx.T.map
  have hnR := lhRun_n_le_rend idx.hR
  have hcf := lhRun_cells_flat_le_rend idx.R
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, fun i hi => ?_⟩
  rw [hE, ← cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨i, hi⟩]
  exact lhRun_part_len_le_encParts ls (by wr_omega)

/-- Pure linear size and cost bounds for Stages (a) and 2a in terms of
`inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1`. -/
public theorem lhRunMain_crop_bounds (C_strip : ℕ → ℕ) (idx : Lemma107Idx)
    (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx) :
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    let Elen := idx.cylEnc.length
    let Llen := idx.linkEnc.length
    let inSz := Elen + Llen + idx.n + 1
    LhRunCropFacts idx ∧
    idx.S.graph.n ≤ Elen ∧ idx.S.graph.m ≤ Elen ∧
    rc.S_g.graph.n ≤ Elen ∧ rc.S_g.graph.m ≤ Elen ∧ rc.S_g.sites.length ≤ Elen ∧
    rc.S_g.graph.encode.length = 2 + 2 * rc.S_g.graph.m ∧
    rc.keptV.length = rc.S_g.graph.n ∧ rc.keptE.length = rc.S_g.graph.m ∧
    (cr.P_crop 0).encode.length ≤ Llen ∧ (cr.P_crop 1).encode.length ≤ Llen ∧
    rc.M_out.F ≤ Elen ∧ rc.outerCells.length ≤ Elen ∧
    (rc.outerCells.map Cell.edges).flatten.length ≤ Elen ∧
    lhRunCropSpace Elen Llen ≤ 300 * inSz ∧
    lhRunCropCost Elen Llen ≤ 24000 * inSz ∧
    lhRunStripSpace C_strip idx ≤ (4 * C_strip idx.p + 25) * inSz ∧
    lhRunStripCost C_strip idx ≤ (4 * C_strip idx.p + 700) * inSz := by
  have hf : LhRunCropFacts idx := lhRunCropFacts_of idx hℓ hpre
  obtain ⟨hn_le, hm_le, hF_le, hnc_le, hce_le, hs_le, hring_le⟩ := lhRunMain_cyl_size_bounds idx
  obtain ⟨-, -, -, -, -, hΩ_eq, -, -, -, -, -, -, hMout_eq, hOc_eq, -, hKV_eq, hKE_eq, -, -,
    hb0_eq, -, -, hfam, -, -, -, -, -, -, -, hQ_ok⟩ := hf.hCrop
  have hrl := lhRunStrip_ring_lens idx
  have hKV_le : (letterHandleCropDet idx).ring.keptV.length ≤ idx.S.graph.n := by
    rw [hKV_eq]; unfold ascCompactList; exact (List.length_filter_le _ _).trans (by simp)
  have hKE_le : (letterHandleCropDet idx).ring.keptE.length ≤ idx.S.graph.m := by
    rw [hKE_eq]; unfold ascCompactList; exact (List.length_filter_le _ _).trans (by simp)
  have hΩ_le : (letterHandleCropDet idx).ring.Ω_g.length ≤ idx.cylEnc.length := by
    have h1 := hring_le (idx.c + Wall.lemma106L idx.p + 1) hf.hg_lt
    have hFg : (idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩)
        (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩)).length ≤
        (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩).verts.length := by
      rw [idx.T.fullTrace_length]; unfold Rendition.cycleNodes; exact List.length_filter_le _ _
    have hΩL : (letterHandleCropDet idx).ring.Ω_g.length = (idx.T.fullTrace idx.hR
        (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩)
        (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩)).length := by
      rw [hΩ_eq]; simp only [List.length_map, alignCycleBySideDet, lcOrientDir]
      split_ifs <;> simp [Map.reverseCycle]
    wr_omega
  have hPc_le : ∀ φ : Fin 2, ((letterHandleCropDet idx).P_crop φ).encode.length ≤ idx.linkEnc.length := by
    intro φ
    rw [(hfam φ).2.2.2, ← hb0_eq]
    have hsr : φ.1 * idx.r + idx.r ≤ idx.L.length := by
      rw [hf.hL_len]; fin_cases φ <;> dsimp only <;> wr_omega
    have hle := lhRun_cropTx_encode_le
      (bA := (List.range idx.r).map fun j => (letterHandleCropDet idx).ring.b0.getD (lhRayX idx.r φ j) 0)
      (bB := (List.range idx.r).map fun j => (letterHandleCropDet idx).ring.b0.getD (lhRayY idx.r φ j) 0)
      (vInv := (letterHandleCropDet idx).ring.vInv)
      (eInv := (letterHandleCropDet idx).ring.eInv)
      hsr (fun j hj => by
        have hq := hQ_ok φ j hj
        rw [← hb0_eq] at hq
        have hba : ((List.range idx.r).map fun j =>
            (letterHandleCropDet idx).ring.b0.getD (lhRayX idx.r φ j) 0).getD j 0 =
            (letterHandleCropDet idx).ring.b0.getD (lhRayX idx.r φ j) 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [hj])]; simp
        have hbb : ((List.range idx.r).map fun j =>
            (letterHandleCropDet idx).ring.b0.getD (lhRayY idx.r φ j) 0).getD j 0 =
            (letterHandleCropDet idx).ring.b0.getD (lhRayY idx.r φ j) 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [hj])]; simp
        dsimp only; rw [hba, hbb]; exact ⟨hq.1, hq.2.1⟩)
    simpa [Lemma107Idx.linkEnc] using hle
  have hMout_F : (letterHandleCropDet idx).ring.M_out.F ≤ idx.T.map.F := by
    rw [hMout_eq]; unfold cropOuterMapDet concretePeelMap keptFlagsBySide
    exact (List.length_filter_le _ _).trans (by simp)
  have hOc := lhRunMain_outerCells_le idx.R.cells
    (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1)
    idx.T.map.toMap (letterHandleCropDet idx).ring.sideOut_g
  rw [← hOc_eq] at hOc
  have hr0_le : (lhRing idx (idx.c + 1)).verts.length ≤ idx.cylEnc.length := by
    dsimp only [lhRing]; rw [dite_eq_left hf.hr0_lt]; exact hring_le (idx.c + 1) hf.hr0_lt
  have hStripIn : lhRunStripInSz idx ≤ 4 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    dsimp only [lhRunStripInSz, stripTwoInputSize]
    have h0 := hPc_le 0; have h1 := hPc_le 1
    wr_omega
  have hMulStrip : C_strip idx.p * lhRunStripInSz idx ≤
      4 * C_strip idx.p * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    calc C_strip idx.p * lhRunStripInSz idx
        ≤ C_strip idx.p * (4 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) :=
          Nat.mul_le_mul_left _ hStripIn
      _ = 4 * C_strip idx.p * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
  have hPc0 := hPc_le 0; have hPc1 := hPc_le 1
  refine ⟨hf, hn_le, hm_le, by wr_omega, by wr_omega, by wr_omega, lhRunMain_graph_encode_len _,
    hrl.1, hrl.2.1, hPc0, hPc1, by wr_omega, by wr_omega, by wr_omega, ?_, ?_, ?_, ?_⟩
  · dsimp only [lhRunCropSpace]; wr_omega
  · dsimp only [lhRunCropCost]; wr_omega
  · dsimp only [lhRunStripSpace, flatBlockOutSpace]
    have h1 : (4 * C_strip idx.p + 25) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) =
        4 * C_strip idx.p * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) +
        25 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
    wr_omega
  · dsimp only [lhRunStripCost]
    have h1 : (4 * C_strip idx.p + 700) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) =
        4 * C_strip idx.p * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) +
        700 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
    wr_omega

/-- Pure Stage (b) bounds from `lhRunStripPost` and the Stage 2a footprint bound
`st.st₁.R_st.encode.length + st.st₂.R_st.encode.length ≤ lhRunStripSpace C_strip idx`. -/
public theorem lhRunMain_strip_rect_bounds (C_strip : ℕ → ℕ) (idx : Lemma107Idx)
    (st : LetterHandleStripOut) (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx)
    (hst : lhRunStripPost idx st)
    (hR_le : st.st₁.R_st.encode.length + st.st₂.R_st.encode.length ≤ lhRunStripSpace C_strip idx) :
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    let inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1
    st.st₁.XQ.length ≤ rc.S_g.sites.length ∧ st.st₁.YQ.length ≤ rc.S_g.sites.length ∧
    st.st₂.XQ.length ≤ rc.S_g.sites.length ∧ st.st₂.YQ.length ≤ rc.S_g.sites.length ∧
    st.st₁.M_V.length = rc.S_g.graph.n ∧ st.st₁.M_E.length = rc.S_g.graph.m ∧
    st.st₂.M_V.length = rc.S_g.graph.n ∧ st.st₂.M_E.length = rc.S_g.graph.m ∧
    (subOrigV rc.S_g.graph.n (markPred st.st₁.M_V)).length ≤ rc.S_g.graph.n ∧
    (maskOrigE rc.S_g.graph st.st₁.M_E).length ≤ rc.S_g.graph.m ∧
    (subOrigV rc.S_g.graph.n (markPred st.st₂.M_V)).length ≤ rc.S_g.graph.n ∧
    (maskOrigE rc.S_g.graph st.st₂.M_E).length ≤ rc.S_g.graph.m ∧
    lhRunRectSpace idx st ≤ lhRunMainRectAlloc idx st ∧
    lhRunRectSz0 idx st + lhRunMainRectSz1 idx st ≤ (4 * C_strip idx.p + 50) * inSz ∧
    lhRunMainRectAlloc idx st ≤ (8000 * C_strip idx.p + 100000) * inSz ∧
    lhRunRectCost idx st ≤ (2000000 * C_strip idx.p + 25001000) * inSz := by
  obtain ⟨H, cc, M_CI0, rem, hhyp⟩ := hst
  have hBF := lhRunRect_bandStripFacts cc hhyp
  obtain ⟨hQenc, hBanks⟩ := lhRunRect_stripBounds cc hhyp
  obtain ⟨-, hn_le, hm_le, hng_le, hmg_le, hsit_le, hSgEnc, hKV, hKE, hPc0, hPc1,
    -, -, -, -, -, hStripSp, -⟩ := lhRunMain_crop_bounds C_strip idx hℓ hpre
  have hBF0 := hBF 0; have hBF1 := hBF 1
  have hQ0 : st.st₁.Q_orig.encode.length ≤ ((letterHandleCropDet idx).P_crop 0).encode.length := hQenc 0
  have hQ1 : st.st₂.Q_orig.encode.length ≤ ((letterHandleCropDet idx).P_crop 1).encode.length := hQenc 1
  have hB0 := hBanks 0; have hB1 := hBanks 1
  have hMV0 : st.st₁.M_V.length = (letterHandleCropDet idx).ring.S_g.graph.n := hBF0.hMV_len
  have hME0 : st.st₁.M_E.length = (letterHandleCropDet idx).ring.S_g.graph.m := hBF0.hME_len
  have hMV1 : st.st₂.M_V.length = (letterHandleCropDet idx).ring.S_g.graph.n := hBF1.hMV_len
  have hME1 : st.st₂.M_E.length = (letterHandleCropDet idx).ring.S_g.graph.m := hBF1.hME_len
  have hMZ : st.M_Z.length = (letterHandleCropDet idx).ring.S_g.graph.n := hBF0.hMZ_len
  have hOV0 : (subOrigV (letterHandleCropDet idx).ring.S_g.graph.n (markPred st.st₁.M_V)).length ≤
      (letterHandleCropDet idx).ring.S_g.graph.n := by
    unfold subOrigV; exact (List.length_filter_le _ _).trans (by simp)
  have hOE0 : (maskOrigE (letterHandleCropDet idx).ring.S_g.graph st.st₁.M_E).length ≤
      (letterHandleCropDet idx).ring.S_g.graph.m := by
    unfold maskOrigE; exact (List.length_filter_le _ _).trans (by simp)
  have hOV1 : (subOrigV (letterHandleCropDet idx).ring.S_g.graph.n (markPred st.st₂.M_V)).length ≤
      (letterHandleCropDet idx).ring.S_g.graph.n := by
    unfold subOrigV; exact (List.length_filter_le _ _).trans (by simp)
  have hOE1 : (maskOrigE (letterHandleCropDet idx).ring.S_g.graph st.st₂.M_E).length ≤
      (letterHandleCropDet idx).ring.S_g.graph.m := by
    unfold maskOrigE; exact (List.length_filter_le _ _).trans (by simp)
  have hSz0Le : bandStripRectSize (lhRunRectInput idx st 0) ≤ lhRunRectSz0 idx st := by
    have hp0 : st.part 0 = st.st₁ := rfl
    dsimp only [bandStripRectSize, lhRunRectSz0, lhRunRectInput]; rw [hp0]; wr_omega
  have hSz1Le : bandStripRectSize (lhRunRectInput idx st 1) ≤ lhRunMainRectSz1 idx st := by
    have hp1 : st.part 1 = st.st₂ := rfl
    dsimp only [bandStripRectSize, lhRunMainRectSz1, lhRunRectInput]; rw [hp1]; wr_omega
  have hSpLe : lhRunRectSpace idx st ≤ lhRunMainRectAlloc idx st := by
    dsimp only [lhRunRectSpace, bandStripRectSpace, lhRunMainRectAlloc]; wr_omega
  have hSumB : lhRunRectSz0 idx st + lhRunMainRectSz1 idx st ≤
      (4 * C_strip idx.p + 50) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    dsimp only [lhRunRectSz0, lhRunMainRectSz1]
    have h1 : (4 * C_strip idx.p + 50) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) =
        (4 * C_strip idx.p + 25) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) +
        25 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
    have hX0 : st.st₁.XQ.length ≤ (letterHandleCropDet idx).ring.S_g.sites.length := hB0.1
    have hY0 : st.st₁.YQ.length ≤ (letterHandleCropDet idx).ring.S_g.sites.length := hB0.2
    have hX1 : st.st₂.XQ.length ≤ (letterHandleCropDet idx).ring.S_g.sites.length := hB1.1
    have hY1 : st.st₂.YQ.length ≤ (letterHandleCropDet idx).ring.S_g.sites.length := hB1.2
    wr_omega
  have hAllocB : lhRunMainRectAlloc idx st ≤
      (8000 * C_strip idx.p + 100000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    dsimp only [lhRunMainRectAlloc]
    have h1 : (8000 * C_strip idx.p + 100000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) =
        2000 * ((4 * C_strip idx.p + 50) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) := by ring
    wr_omega
  have hCostB : lhRunRectCost idx st ≤
      (2000000 * C_strip idx.p + 25001000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    dsimp only [lhRunRectCost, bandStripRectCost]
    have h1 : (2000000 * C_strip idx.p + 25001000) *
        (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) =
        500000 * ((4 * C_strip idx.p + 50) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) +
        1000 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
    wr_omega
  exact ⟨hB0.1, hB0.2, hB1.1, hB1.2, hMV0, hME0, hMV1, hME1, hOV0, hOE0, hOV1, hOE1,
    hSpLe, hSumB, hAllocB, hCostB⟩

end SizeBounds

/-! ## 6. Reclaiming Work Memory into `lemma107HandleRunSpec` -/

/-- Upgrade any `Meets` proof for `lemma107HandleRunGcSpec w c` (dropping work memory into
`Assn.gc`) to `lemma107HandleRunSpec w c` (returning the two `Assn.block`s around `outPtr`). -/
public theorem bandLetterHandleRun_reclaim {w : ℕ} {c : ℕ × ℕ → ℕ} {p : Program} {fn : ℕ}
    (hGc : Meets w p fn (lemma107HandleRunGcSpec w c)) :
    Meets w p fn (lemma107HandleRunSpec w c) := by
  have hRec := surf_meets_reclaim hGc (Q := lhRunPostCore c) (D := fun _ _ v z => lhRunReclaimGap z v)
    (fun _ _ _ => le_rfl)
    (fun idx args h cr hpre v z h' c' hq => by
      dsimp only [lemma107HandleRunGcSpec, lemma107HandleRunSpec, lemma107LetterSpec] at hpre
      simp only [Assn.iSup_apply] at hpre
      obtain ⟨cyl0, link0, gap0, hp0, hX⟩ := hpre
      obtain ⟨h1, _hB, c1, _cB, -, rfl, -, hX1, -⟩ := hX
      obtain ⟨h2, hfr, c2, cfr, hd2, rfl, -, hX2, hfrL⟩ := hX1
      obtain ⟨h3, hgap, c3, cgap, -, rfl, -, hX3, hgapL⟩ := hX2
      obtain ⟨h4, hlink, c4, clink, -, rfl, -, hX4, hlinkL⟩ := hX3
      obtain ⟨hφ, hcylL⟩ := Assn.pure_mul_apply.mp hX4
      simp only [lhRunPostCore] at hq
      have hq' : (⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, z.cylPtr, idx.cylEnc.length,
          z.linkPtr, idx.linkEnc.length, z.gapPtr, z.hp] ∧
          z.hp + 2 ≤ z.outPtr ∧ z.outPtr + z.out.length ≤ v ∧ v ≤ z.hp + lemma107Cost c idx ∧
          lemma107HandleRunPost idx z.out⌝ *
        (Assn.list z.cylPtr idx.cylEnc * Assn.list z.linkPtr idx.linkEnc *
          Assn.list z.gapPtr idx.gapEnc * Assn.list z.hp [z.outPtr, z.out.length] *
          Assn.list z.outPtr z.out * Assn.free v idx.rem)) h' c' := by
        simpa only [mul_assoc] using hq
      obtain ⟨hψ, hrest⟩ := Assn.pure_mul_apply.mp hq'
      have e := hφ.1.symm.trans hψ.1
      simp only [List.cons.injEq, and_true, true_and] at e
      obtain ⟨ecyl, elink, egap, ehp⟩ := e
      obtain ⟨-, hout1, hout2, hvC, -⟩ := hψ
      have ofr := owns_list hp0 (List.replicate (lemma107Cost c idx + idx.rem) 0) hfr cfr hfrL
      have ocyl := owns_list cyl0 idx.cylEnc h4 c4 hcylL
      have olink := owns_list link0 idx.linkEnc hlink clink hlinkL
      have ogap := owns_list gap0 idx.gapEnc hgap cgap hgapL
      simp only [List.length_replicate] at ofr
      have hsub : lhRunReclaimGap z v ⊆ Set.Ico hp0 (hp0 + (lemma107Cost c idx + idx.rem)) := by
        intro b hb
        simp only [lhRunReclaimGap, Set.mem_union, Set.mem_Ico] at hb
        simp only [Set.mem_Ico]; wr_omega
      have dCyl : Disjoint (lhRunReclaimGap z v) (Set.Ico z.cylPtr (z.cylPtr + idx.cylEnc.length)) := by
        rw [← ecyl]
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        rcases hd2 b with hn | hn
        · exact lcUnion_ne_none_left (lcUnion_ne_none_left (ocyl b hb')) hn
        · exact ofr b (hsub hb) hn
      have dLink : Disjoint (lhRunReclaimGap z v) (Set.Ico z.linkPtr (z.linkPtr + idx.linkEnc.length)) := by
        rw [← elink]
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        rcases hd2 b with hn | hn
        · exact lcUnion_ne_none_left (lcUnion_ne_none_right (olink b hb')) hn
        · exact ofr b (hsub hb) hn
      have dGap : Disjoint (lhRunReclaimGap z v) (Set.Ico z.gapPtr (z.gapPtr + idx.gapEnc.length)) := by
        rw [← egap]
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        rcases hd2 b with hn | hn
        · exact lcUnion_ne_none_right (ogap b hb') hn
        · exact ofr b (hsub hb) hn
      have dHp : Disjoint (lhRunReclaimGap z v) (Set.Ico z.hp (z.hp + [z.outPtr, z.out.length].length)) := by
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        simp only [lhRunReclaimGap, Set.mem_union, Set.mem_Ico, List.length_cons, List.length_nil] at hb hb'
        wr_omega
      have dOut : Disjoint (lhRunReclaimGap z v) (Set.Ico z.outPtr (z.outPtr + z.out.length)) := by
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        simp only [lhRunReclaimGap, Set.mem_union, Set.mem_Ico] at hb hb'; wr_omega
      have dFree : Disjoint (lhRunReclaimGap z v) (Set.Ico v (v + (List.replicate idx.rem 0).length)) := by
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        simp only [lhRunReclaimGap, Set.mem_union, Set.mem_Ico] at hb hb'; wr_omega
      have av := Avoids.mul (Avoids.mul (Avoids.mul (Avoids.mul (Avoids.mul
        (avoids_list _ _ dCyl) (avoids_list _ _ dLink)) (avoids_list _ _ dGap))
        (avoids_list _ _ dHp)) (avoids_list _ _ dOut)) (avoids_list v (List.replicate idx.rem 0) dFree)
      intro b hb
      exact ⟨lcUnion_ne_none_left (lcUnion_ne_none_right (ofr b (hsub hb))), av h' c' hrest b hb⟩)
  obtain ⟨body, hb, ht⟩ := hRec
  refine ⟨body, hb, fun idx args => (ht idx args).mono_post fun o _ => ?_⟩
  refine iSup_le fun z => ?_
  dsimp only [lhRunPostCore, lhRunReclaimGap, lemma107HandleRunSpec]
  have hAssoc : ⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, z.cylPtr, idx.cylEnc.length,
        z.linkPtr, idx.linkEnc.length, z.gapPtr, z.hp] ∧
      z.hp + 2 ≤ z.outPtr ∧ z.outPtr + z.out.length ≤ o.value ∧ o.value ≤ z.hp + lemma107Cost c idx ∧
      lemma107HandleRunPost idx z.out⌝ *
    Assn.list z.cylPtr idx.cylEnc * Assn.list z.linkPtr idx.linkEnc * Assn.list z.gapPtr idx.gapEnc *
    Assn.list z.hp [z.outPtr, z.out.length] * Assn.list z.outPtr z.out * Assn.free o.value idx.rem *
    (⨆ m, Assn.cells (Set.Ico (z.hp + 2) z.outPtr ∪ Set.Ico (z.outPtr + z.out.length) o.value) m) =
    ⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, z.cylPtr, idx.cylEnc.length,
        z.linkPtr, idx.linkEnc.length, z.gapPtr, z.hp] ∧
      z.hp + 2 ≤ z.outPtr ∧ z.outPtr + z.out.length ≤ o.value ∧ o.value ≤ z.hp + lemma107Cost c idx ∧
      lemma107HandleRunPost idx z.out⌝ *
    ((Assn.list z.cylPtr idx.cylEnc * Assn.list z.linkPtr idx.linkEnc * Assn.list z.gapPtr idx.gapEnc *
      Assn.list z.hp [z.outPtr, z.out.length] * Assn.list z.outPtr z.out * Assn.free o.value idx.rem) *
      (⨆ m, Assn.cells (Set.Ico (z.hp + 2) z.outPtr ∪ Set.Ico (z.outPtr + z.out.length) o.value) m)) := by
    ac_rfl
  rw [hAssoc, Assn.pure_mul_le]
  rintro ⟨hargs, hout1, hout2, hvC, hpost⟩
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (surf_cells_two_blocks (by wr_omega))) ?_
  simp only [Assn.list_cons, Assn.list_nil, mul_one]
  refine le_iSup_of_le z.cylPtr (le_iSup_of_le z.linkPtr (le_iSup_of_le z.gapPtr
    (le_iSup_of_le z.hp (le_iSup_of_le z.outPtr (le_iSup_of_le z.out ?_)))))
  refine le_trans
    (Assn.le_pure_mul (And.intro hargs (And.intro hout1 (And.intro hout2 (And.intro hvC hpost)))) le_rfl)
    (le_of_eq (by ac_rfl))

end MinorDecomp
