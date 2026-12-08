/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunMainFootprint
public import MinorDecomp.Nest.BandAlgoLetterCrossRunRefineFacts
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDefs
public import MinorDecomp.Nest.Lemma107ContractCross
public import MinorDecomp.Surface.Contract
import all MinorDecomp.Nest.BandAlgoLetterCrossCertStrip
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Crosscap Run Helpers, Bounds, Hypothesis Specs, and Reclamation (`BandAlgoLetterCrossRunMainAux`)

Supports `bandLetterCrossRun` (`Nest/BandAlgoLetterCrossRunMain.lean`):

1. **Cylinder header read (`lcRunMain_cyl_gn_gm`)** and descriptor-split lemmas for fast
   `sep_step` reads on `lcRunCropTabs`, `lcRunRectTabs`, and `lcRunStripHitMem`.
2. **Stage (a)–(c) pure size/cost bounds**: bounds `lcRunCropSpace`, `lcRunCropCost`,
   `lcRunStripSpace`, `lcRunStripCost`, `lcRunMainRectAlloc`, `lcRunRectCost`, `lcRunRefineSpace`,
   and `lcRunRefineCost` linearly in `idx.cylEnc.length + idx.linkEnc.length + idx.n + 1`, and
   defines the computable combined factor `bandLetterCrossRunC`.
3. **Hypothesis specs for Stages (d)–(f)** (`lcRunMainSphereSpec`, `lcRunMainHostSpec`,
   `lcRunMainOutSpec`): matching `BandAlgoLetterCrossRunTabs2.lean`.
4. **Memory reclamation (`lemma107CrossRunGcSpec`, `bandLetterCrossRun_reclaim`)**: upgrades a
   `Meets` proof with `Assn.gc` to `lemma107CrossRunSpec` via `surf_meets_reclaim` and
   `surf_cells_two_blocks`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Computed Allocation Sizes and Combined Cost/Space Factor -/

/-- Upper bound on `bandStripRectSize (lcRunStripRectInput idx st)` using `cr.P_crop.encode.length`
in place of `st.Q_orig.encode.length`, computable directly from `lcRunCropDesc` and `outBuf`. -/
noncomputable def lcRunMainRectSz (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  let cr := letterCrossCropDet idx
  3 + 4 * cr.S_g.graph.m + 3 * cr.S_g.graph.n + 2 * cr.P_crop.encode.length +
    st.XQ.length + st.YQ.length + st.R_st.encode.length +
    idx.S.graph.n + idx.S.graph.m + idx.n

/-- Heap block carved by `bandLetterCrossRun` for Stage (b) (`lcRunRect`). -/
noncomputable def lcRunMainRectAlloc (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  38 + 2000 * lcRunMainRectSz idx st

/-- Stage (d) linear size measure (identical to `lcRunStageSize idx st` without
`idx.linkEnc.length`, so every term is readable in `O(1)` time from `ptIn.cylPtr` and the
Stage (a)–(c) descriptors). -/
noncomputable def lcRunSphereSize (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  idx.cylEnc.length + idx.n +
  cr.Ω_g.length + rf.M_A.F + rf.M_R.F +
  cr.outerCells.length + rc2.rectCells.length +
  (cr.outerCells.map Cell.ports).flatten.length +
  (cr.outerCells.map Cell.verts).flatten.length +
  (cr.outerCells.map Cell.edges).flatten.length +
  (rc2.rectCells.map Cell.ports).flatten.length +
  (rc2.rectCells.map Cell.verts).flatten.length +
  (rc2.rectCells.map Cell.edges).flatten.length +
  (Transaction.mk rc2.rails_S).encode.length +
  rc2.inX.length + rc2.inY.length + rc2.inR.length + rc2.inL.length +
  rc2.Zl.length + 1

/-- Exact linear heap-space budget of Stage (d) (`lcRunSphere`). -/
noncomputable def lcRunSphereSpace (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  (2000 * idx.n + 8000) * lcRunSphereSize idx st

/-- Exact linear time budget of Stage (d) (`lcRunSphere`). -/
noncomputable def lcRunSphereCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  (500000 * idx.n + 2000000) * lcRunSphereSize idx st

/-- Computable `(p, n)` budget factor bounding both `lcRunSphereSpace` and `lcRunSphereCost`
in terms of `C_strip` (via the Stage (a)–(c) heap footprints). -/
def lcRunSphereCapC (C_strip : ℕ → ℕ) : ℕ × ℕ → ℕ :=
  fun (p, n) => (500000 * n + 2000000) * (700000 * C_strip p + 4100000)

/-- Exact linear heap-space budget of Stage (e) (`lcRunHost`): 3-word descriptor plus
`2300 * S` host encoding buffer plus `280 * S` emitter scratch plus `15800 * S` core workspace. -/
noncomputable def lcRunHostSpace (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  3 + 18380 * lcRunHostSize idx st

/-- Exact linear time budget of Stage (e) (`lcRunHost`). -/
noncomputable def lcRunHostCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  1850000 * lcRunHostSize idx st

/-- Computable `(p, n)` budget factor bounding both `lcRunHostSpace` and `lcRunHostCost`
in terms of `C_strip` (via `lcRunHostSize idx st ≤ lcRunSphereSize idx st` and the Stage (a)–(c)
heap footprints). -/
def lcRunHostCapC (C_strip : ℕ → ℕ) : ℕ × ℕ → ℕ :=
  fun (p, _) => 1850000 * (700000 * C_strip p + 4100000)

/-- Space budget of Stage (f) (`lcRunOut`), linear in `lcRunChildCylSpace`, `hs.H.encode.length`,
`idx.cylEnc.length`, and `idx.n`. -/
noncomputable def lcRunOutSpace (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let hs := letterCrossHostDet cr rc2 rf sp
  let out := letterCrossOutDet idx cr rc2 sp
  let sphLen := (lpSphereWords (lcSphRec idx.n sp out.opening)).length
  let cylSpace := lcRunChildCylSpace idx.n idx.cylEnc.length sphLen idx.n
  2 * cylSpace + 2 * hs.H.encode.length + 30 * idx.cylEnc.length + 10 * idx.n + 100

/-- Time budget of Stage (f) (`lcRunOut`), linear in `lcRunChildCylCost`, `hs.H.encode.length`,
`idx.cylEnc.length`, and `idx.n`. -/
noncomputable def lcRunOutCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let hs := letterCrossHostDet cr rc2 rf sp
  let out := letterCrossOutDet idx cr rc2 sp
  let sphLen := (lpSphereWords (lcSphRec idx.n sp out.opening)).length
  let cylCost := lcRunChildCylCost idx.n idx.cylEnc.length sphLen idx.n
  3 * cylCost + 1000 * hs.H.encode.length + 3000 * idx.cylEnc.length + 1000 * idx.n + 5000

/-- Computable `(p, n)` budget factor bounding both `lcRunOutSpace` and `lcRunOutCost` in terms
of the Stage (d) and Stage (e) factors `C_sph` and `C_host`. -/
def lcRunOutCapC (C_sph C_host : ℕ × ℕ → ℕ) : ℕ × ℕ → ℕ :=
  fun (p, n) =>
    3060000 * (n + 1) * C_sph (p, n) + 1000 * C_host (p, n) + 3065000 * (n + 1)

/-- Combined computable `(p, n)` factor for `bandLetterCrossRun` in `lemma107CrossRunSpec`. -/
def bandLetterCrossRunC (C_strip : ℕ → ℕ) : ℕ × ℕ → ℕ :=
  fun (p, n) =>
    43000000 * C_strip p + 260000000 + lcRunSphereCapC C_strip (p, n) +
      lcRunHostCapC C_strip (p, n) +
      lcRunOutCapC (lcRunSphereCapC C_strip) (lcRunHostCapC C_strip) (p, n)

/-! ## 2. Hypothesis Specifications for Stages (d), (e), and (f) -/

/-- Specification for Stage (d) (`lcRunSphere`, calls 18–21):
reads `lcRunInputTabs * lcRunCropTabs * lcRunRectTabs * lcRunRefineTabs`, carves at most
`lcRunSphereSpace idx st` words from `hp`, writes `lcRunSphereTabs` with descriptor at `hp` and
`LcRunSphChordOk idx st`, and returns `newHp` with `hp ≤ newHp ≤ hp + lcRunSphereSpace idx st`. -/
noncomputable def lcRunMainSphereSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunInputPtrs × LcRunCropPtrs ×
      LcRunRectPtrs × LcRunRefinePtrs × ℕ) where
  pre := fun (idx, st, ptIn, ptCrop, ptRect, ptRef, rem) args =>
    ⨆ (hp : ℕ),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, ptRect.pDesc, ptRef.pDesc, hp] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .crosscap ∧ LcRunValidStrip idx st ∧
        ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧ ptRect.Fits idx st w ∧ ptRef.Fits idx st w ∧
        hp + lcRunSphereSpace idx st + rem < 2 ^ w⌝ *
      lcRunInputTabs idx ptIn *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      lcRunRefineTabs idx st ptRef *
      Assn.free hp (lcRunSphereSpace idx st + rem)
  post := fun (idx, st, ptIn, ptCrop, ptRect, ptRef, rem) args ret =>
    ⨆ (hp : ℕ) (newHp : ℕ) (ptSp : LcRunSpherePtrs),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, ptRect.pDesc, ptRef.pDesc, hp] ∧
        ret = newHp ∧ ptSp.pDesc = hp ∧ ptSp.Fits idx st w ∧ LcRunSphChordOk idx st ∧
        hp ≤ newHp ∧ newHp ≤ hp + lcRunSphereSpace idx st⌝ *
      lcRunInputTabs idx ptIn *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      lcRunRefineTabs idx st ptRef *
      lcRunSphereTabs idx st ptSp *
      Assn.free newHp rem * Assn.gc

/-- Specification for Stage (e) (`lcRunHost`, calls 22–24):
reads the Stage (a)–(d) tables, carves at most `lcRunHostSpace idx st` words from `hp`, writes
`lcRunHostTabs` with descriptor at `hp`, and returns `newHp` with
`hp ≤ newHp ≤ hp + lcRunHostSpace idx st`. -/
noncomputable def lcRunMainHostSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunInputPtrs × LcRunCropPtrs ×
      LcRunRectPtrs × LcRunRefinePtrs × LcRunSpherePtrs × ℕ) where
  pre := fun (idx, st, ptIn, ptCrop, ptRect, ptRef, ptSp, rem) args =>
    ⨆ (hp : ℕ),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, ptRect.pDesc, ptRef.pDesc, ptSp.pDesc, hp] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .crosscap ∧ LcRunValidStrip idx st ∧
        LcRunSphChordOk idx st ∧
        ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧ ptRect.Fits idx st w ∧
        ptRef.Fits idx st w ∧ ptSp.Fits idx st w ∧
        hp + lcRunHostSpace idx st + rem < 2 ^ w⌝ *
      lcRunInputTabs idx ptIn *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      lcRunRefineTabs idx st ptRef *
      lcRunSphereTabs idx st ptSp *
      Assn.free hp (lcRunHostSpace idx st + rem)
  post := fun (idx, st, ptIn, ptCrop, ptRect, ptRef, ptSp, rem) args ret =>
    ⨆ (hp : ℕ) (newHp : ℕ) (ptHost : LcRunHostPtrs),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, ptRect.pDesc, ptRef.pDesc, ptSp.pDesc, hp] ∧
        ret = newHp ∧ ptHost.pDesc = hp ∧ ptHost.Fits idx st w ∧
        hp ≤ newHp ∧ newHp ≤ hp + lcRunHostSpace idx st⌝ *
      lcRunInputTabs idx ptIn *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      lcRunRefineTabs idx st ptRef *
      lcRunSphereTabs idx st ptSp *
      lcRunHostTabs idx st ptHost *
      Assn.free newHp rem * Assn.gc

/-- Specification for Stage (f) (`lcRunOut`, calls 25–30):
reads the input, restriction, rect, sphere, and host tables, writes
`out = (letterCrossDet idx st).answerWords` at `outPtr` with `(outPtr, out.length)` at
`(hp, hp + 1)`, and returns `v` with
`hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + lcRunOutSpace idx st`. -/
noncomputable def lcRunMainOutSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunInputPtrs × LcRunCropPtrs ×
      LcRunRectPtrs × LcRunSpherePtrs × LcRunHostPtrs × ℕ) where
  pre := fun (idx, st, ptIn, ptCrop, ptRect, ptSp, ptHost, rem) args =>
    ⨆ (hp : ℕ),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptIn.gapPtr, ptCrop.pDesc, ptRect.pDesc,
               ptSp.pDesc, ptHost.pDesc, hp] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .crosscap ∧ LcRunValidStrip idx st ∧
        LcRunSphChordOk idx st ∧
        ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧ ptRect.Fits idx st w ∧
        ptSp.Fits idx st w ∧ ptHost.Fits idx st w ∧
        hp + lcRunOutSpace idx st + rem < 2 ^ w⌝ *
      lcRunInputTabs idx ptIn *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      lcRunSphereTabs idx st ptSp *
      lcRunHostTabs idx st ptHost *
      Assn.free hp (lcRunOutSpace idx st + rem)
  post := fun (idx, st, ptIn, ptCrop, ptRect, ptSp, ptHost, rem) args ret =>
    ⨆ (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptIn.gapPtr, ptCrop.pDesc, ptRect.pDesc,
               ptSp.pDesc, ptHost.pDesc, hp] ∧
        hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ ret ∧ ret ≤ hp + lcRunOutSpace idx st ∧
        out = (letterCrossDet idx st).answerWords⌝ *
      lcRunInputTabs idx ptIn *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      lcRunSphereTabs idx st ptSp *
      lcRunHostTabs idx st ptHost *
      (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr out *
      Assn.block (outPtr + out.length) (ret - (outPtr + out.length)) *
      Assn.free ret rem * Assn.gc

/-! ## 3. GC-Post Variant of `lemma107CrossRunSpec` and Reclaim Record -/

/-- Witness bundle for reclaiming work memory around the emitted answer of `bandLetterCrossRun`. -/
structure LcRunOutWitness where
  cylPtr : ℕ
  linkPtr : ℕ
  gapPtr : ℕ
  hp : ℕ
  outPtr : ℕ
  out : List ℕ

/-- The cells of the work heap around the answer `(outPtr, out)` that `bandLetterCrossRun_reclaim`
turns into the two `Assn.block`s required by `lemma107CrossRunSpec`. -/
def lcRunReclaimGap (z : LcRunOutWitness) (v : ℕ) : Set ℕ :=
  Set.Ico (z.hp + 2) z.outPtr ∪ Set.Ico (z.outPtr + z.out.length) v

/-- Owned output assertion of `lemma107CrossRunSpec` without the two reclaimed work blocks. -/
noncomputable def lcRunPostCore (c : ℕ × ℕ → ℕ) (idx : Lemma107Idx) (args : List ℕ) (v : ℕ)
    (z : LcRunOutWitness) : Assn :=
  ⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, z.cylPtr, idx.cylEnc.length, z.linkPtr,
      idx.linkEnc.length, z.gapPtr, z.hp] ∧
    z.hp + 2 ≤ z.outPtr ∧ z.outPtr + z.out.length ≤ v ∧ v ≤ z.hp + lemma107Cost c idx ∧
    lemma107CrossRunPost idx z.out⌝ *
  Assn.list z.cylPtr idx.cylEnc * Assn.list z.linkPtr idx.linkEnc * Assn.list z.gapPtr idx.gapEnc *
  Assn.list z.hp [z.outPtr, z.out.length] * Assn.list z.outPtr z.out * Assn.free v idx.rem

/-- `lemma107CrossRunSpec` with `Assn.gc` in place of the two work-heap `Assn.block`s. -/
noncomputable def lemma107CrossRunGcSpec (w : ℕ) (c : ℕ × ℕ → ℕ) : Spec Lemma107Idx where
  pre := (lemma107CrossRunSpec w c).pre
  post := fun idx args v => (⨆ z : LcRunOutWitness, lcRunPostCore c idx args v z) * Assn.gc

end

/-! ## 4. Descriptor-Split Helpers for `bandLetterCrossRun` -/

/-- Tail of `lcRunCropTabs` after its 46-word descriptor. -/
public noncomputable def lcRunCropTabsTail (idx : Lemma107Idx) (pt : LcRunCropPtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let r0 := idx.c + 1
  let r0Verts := (if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  Assn.list pt.pOmG cr.Ω_g * Assn.list pt.pVMask cr.vMask_g * Assn.list pt.pEMask cr.eMask_g *
  Assn.list pt.pOutT0 (mapT0Table cr.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table cr.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table cr.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc cr.M_out) *
  Assn.list pt.pOutFace (cr.outerCells.map Cell.face) *
  Assn.list pt.pOutNp (cr.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOutPF ops.flatten * Assn.list pt.pOutPO (csrListOffs ops) *
  Assn.list pt.pOutVF ovs.flatten * Assn.list pt.pOutVO (csrListOffs ovs) *
  Assn.list pt.pOutEF oes.flatten * Assn.list pt.pOutEO (csrListOffs oes) *
  Assn.list pt.pSgG cr.S_g.graph.encode * Assn.list pt.pSgSites cr.S_g.sites *
  Assn.list pt.pR0Verts r0Verts * Assn.list pt.pKeptV cr.keptV * Assn.list pt.pKeptE cr.keptE *
  Assn.list pt.pBX0 cr.bX0 * Assn.list pt.pBY0 cr.bY0 *
  Assn.list pt.pXsub cr.X_sub * Assn.list pt.pYsub cr.Y_sub *
  Assn.list pt.pPcrop cr.P_crop.encode * Assn.list pt.pMCI0 cr.mCI0

/-- Tail of `lcRunRectTabs` after its 38-word descriptor. -/
public noncomputable def lcRunRectTabsTail (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  Assn.list pt.pZl rc2.Zl * Assn.list pt.pZMask (markListMask idx.S.graph.n rc2.Zl) *
  Assn.list pt.pSelAll rc2.selAll * Assn.list pt.pRailsS (Transaction.mk rc2.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
  Assn.list pt.pRectFace (rc2.rectCells.map Cell.face) *
  Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRectPF rps.flatten * Assn.list pt.pRectPO (csrListOffs rps) *
  Assn.list pt.pRectVF rvs.flatten * Assn.list pt.pRectVO (csrListOffs rvs) *
  Assn.list pt.pRectEF res.flatten * Assn.list pt.pRectEO (csrListOffs res) *
  Assn.list pt.pRectVMask rc2.rectVMask * Assn.list pt.pRectEMask rc2.rectEMask *
  Assn.list pt.pInX rc2.inX * Assn.list pt.pInR rc2.inR *
  Assn.list pt.pInY rc2.inY * Assn.list pt.pInL rc2.inL

/-- Tail of `lcRunStripHitMem` after the three header words read by `bandLetterCrossRun`
(`outBuf + 0`, `outBuf + 1`, `outBuf + 6`). -/
public noncomputable def lcRunStripHitTail (outBuf newHp : ℕ) (S : Society)
    (st : LetterCrossStripOut) (rPtr : ℕ) : Assn :=
  let n := S.graph.n; let m := S.graph.m; let sLen := S.sites.length
  let origV := subOrigV n (markPred st.M_V); let origE := maskOrigE S.graph st.M_E
  (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 5 ↦ rPtr) * (outBuf + 7 ↦ newHp) *
  Assn.list (outBuf + 8) st.XQ * Assn.block (outBuf + 8 + st.XQ.length) (sLen - st.XQ.length) *
  Assn.list (outBuf + 8 + sLen) st.YQ.reverse *
  Assn.block (outBuf + 8 + sLen + st.YQ.reverse.length) (sLen - st.YQ.reverse.length) *
  Assn.list (outBuf + 8 + 2 * sLen) st.M_V * Assn.list (outBuf + 8 + 2 * sLen + n) st.M_E *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
  Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
  Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length) *
  Assn.list rPtr st.R_st.encode

public theorem lcRunMain_cropTabs_split_desc (idx : Lemma107Idx) (pt : LcRunCropPtrs) :
    lcRunCropTabs idx pt = Assn.list pt.pDesc (lcRunCropDesc idx pt) * lcRunCropTabsTail idx pt := by
  unfold lcRunCropTabs lcRunCropTabsTail; simp only [mul_assoc]

public theorem lcRunMain_rectTabs_split_desc (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) :
    lcRunRectTabs idx st pt =
      Assn.list pt.pDesc (lcRunRectDesc idx st pt) * lcRunRectTabsTail idx st pt := by
  unfold lcRunRectTabs lcRunRectTabsTail; simp only [mul_assoc]

public theorem lcRunMain_stripHit_split_hdr (outBuf newHp : ℕ) (S : Society)
    (st : LetterCrossStripOut) (rPtr : ℕ) :
    lcRunStripHitMem outBuf newHp S st rPtr =
      (outBuf ↦ st.XQ.length) * (outBuf + 1 ↦ st.YQ.reverse.length) *
      (outBuf + 6 ↦ st.R_st.encode.length) * lcRunStripHitTail outBuf newHp S st rPtr := by
  unfold lcRunStripHitMem lcRunStripHitTail; dsimp only; ac_rfl

public theorem lcRunMain_stripHitTail_noDebt (outBuf newHp : ℕ) (S : Society)
    (st : LetterCrossStripOut) (rPtr : ℕ) :
    (lcRunStripHitTail outBuf newHp S st rPtr).NoDebt := by
  unfold lcRunStripHitTail; dsimp only
  repeat apply Assn.NoDebt.mul
  all_goals first
    | exact Assn.noDebt_pointsTo _ _
    | exact Assn.noDebt_list _ _
    | exact Assn.noDebt_block _ _

/-! ## 5. Cylinder Header Read and Pure Size/Cost Bounds -/

/-- Reads the graph vertex and edge counts `(idx.S.graph.n, idx.S.graph.m)` from `idx.cylEnc`. -/
public theorem lcRunMain_cyl_gn_gm (idx : Lemma107Idx) :
    ∃ (sG : ℕ) (h2 : 2 < idx.cylEnc.length) (hG : sG + 1 < idx.cylEnc.length),
      idx.cylEnc[2]'h2 = sG ∧
      idx.cylEnc[sG]'(by wr_omega) = idx.S.graph.n ∧
      idx.cylEnc[sG + 1]'hG = idx.S.graph.m := by
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hlen_ls : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lcRun_cylParts_len idx
  have hE : idx.cylEnc = encParts ls := rfl
  have hls_lt : ls.length < idx.cylEnc.length := by rw [hE, encParts_length]; wr_omega
  have hGenc_len : idx.S.graph.encode.length = 2 + 2 * idx.S.graph.m := lcRun_graph_encode_len idx.S.graph
  have hG_add : partStart ls 1 + idx.S.graph.encode.length ≤ idx.cylEnc.length := by
    rw [hE]; exact partStart_add_le ls (i := 1) (by wr_omega)
  have h2 : idx.cylEnc.getD 2 0 = partStart ls 1 := by
    rw [hE]; exact encParts_getD_start ls (i := 1) (by wr_omega)
  have h0 : idx.cylEnc.getD (partStart ls 1 + 0) 0 = idx.S.graph.encode.getD 0 0 := by
    rw [hE]; exact encParts_getD_part ls (i := 1) (by wr_omega) (j := 0) (by change 0 < idx.S.graph.encode.length; wr_omega)
  have h1 : idx.cylEnc.getD (partStart ls 1 + 1) 0 = idx.S.graph.encode.getD 1 0 := by
    rw [hE]; exact encParts_getD_part ls (i := 1) (by wr_omega) (j := 1) (by change 1 < idx.S.graph.encode.length; wr_omega)
  refine ⟨partStart ls 1, by wr_omega, by wr_omega, ?_, ?_, ?_⟩
  · rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact h2
  · rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; simpa [Graph.encode] using h0
  · rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; simpa [Graph.encode, encPairs, Graph.m] using h1

section SizeBounds

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  cylParts encParts Lemma107Idx.cylEnc

private lemma lcRunMain_outerCells_le (cells : List Cell) (shrunk : List ℕ) (M : Map)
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

/-- Pure linear size and cost bounds for Stages (a) and 2a in terms of
`inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1`. -/
public theorem lcRunMain_crop_bounds (C_strip : ℕ → ℕ) (idx : Lemma107Idx)
    (hℓ : idx.ℓ = .crosscap) (hpre : Lemma107Pre wallBandStepD idx) :
    let cr := letterCrossCropDet idx
    let Elen := idx.cylEnc.length
    let Llen := idx.linkEnc.length
    let inSz := Elen + Llen + idx.n + 1
    LcRunCropFacts idx ∧
    idx.S.graph.n ≤ Elen ∧ idx.S.graph.m ≤ Elen ∧ idx.s ≤ Elen ∧ idx.r ≤ Elen ∧
    idx.c + idx.p + 20 = idx.c + Wall.lemma106L idx.p + 1 ∧
    idx.c + Wall.lemma106L idx.p + 1 < idx.s ∧
    cr.S_g.graph.n ≤ Elen ∧ cr.S_g.graph.m ≤ Elen ∧ cr.S_g.sites.length ≤ Elen ∧
    cr.S_g.graph.encode.length = 2 + 2 * cr.S_g.graph.m ∧
    cr.keptV.length = cr.S_g.graph.n ∧ cr.keptE.length = cr.S_g.graph.m ∧
    cr.P_crop.encode.length ≤ Llen ∧
    cr.M_out.F ≤ Elen ∧ cr.outerCells.length ≤ Elen ∧
    (cr.outerCells.map Cell.edges).flatten.length ≤ Elen ∧
    lcRunCropSpace Elen Llen ≤ 200 * inSz ∧
    lcRunCropCost Elen Llen ≤ 20000 * inSz ∧
    lcRunStripSpace C_strip idx ≤ (5 * C_strip idx.p + 15) * inSz ∧
    lcRunStripCost C_strip idx ≤ (5 * C_strip idx.p + 500) * inSz := by
  have hf : LcRunCropFacts idx := lcRunCropFacts_of idx hℓ hpre
  obtain ⟨hF_le, hR_le, hn_le, hm_le, hnc_le, hs_le, _, hr_le, _, _, _, hce_le⟩ :=
    lcRun_cylParts_size_bounds idx hf
  have hraw := hf.hRawG_eq
  have hinv := hf.hInvCrop
  have hKV_le : (letterCrossCropDet idx).keptV.length ≤ idx.S.graph.n := by
    rw [hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; unfold ascCompactList
    exact (List.length_filter_le _ _).trans (by simp)
  have hKE_le : (letterCrossCropDet idx).keptE.length ≤ idx.S.graph.m := by
    rw [hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; unfold ascCompactList
    exact (List.length_filter_le _ _).trans (by simp)
  have hSg_n : (letterCrossCropDet idx).S_g.graph.n = (letterCrossCropDet idx).keptV.length := by
    rw [hraw.2.2.2.2.2.2.2.2.2.2.2.2.1, hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [compactSocietyDet, compactGraphDet]
  have hSg_m : (letterCrossCropDet idx).S_g.graph.m = (letterCrossCropDet idx).keptE.length := by
    rw [hraw.2.2.2.2.2.2.2.2.2.2.2.2.1, hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [compactSocietyDet, compactGraphDet, Graph.m]
  have hSg_sites : (letterCrossCropDet idx).S_g.sites.length = (letterCrossCropDet idx).Ω_g.length := by
    rw [hraw.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp [compactSocietyDet]
  have hOm_le : (letterCrossCropDet idx).Ω_g.length ≤ idx.cylEnc.length := by
    have hg_lt := hf.hg_lt
    have h1 := lcRun_ring_len_le_enc idx hg_lt
    have hFg : (idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩)
        (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩)).length ≤
        (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩).verts.length := by
      rw [idx.T.fullTrace_length]; unfold Rendition.cycleNodes; exact List.length_filter_le _ _
    have hΩL : (letterCrossCropDet idx).Ω_g.length = (idx.T.fullTrace idx.hR
        (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩)
        (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩)).length := by
      rw [hraw.2.2.2.2.1]; simp only [List.length_map, alignCycleBySideDet, lcOrientDir]
      split_ifs <;> simp [Map.reverseCycle]
    wr_omega
  have hPc_le : (letterCrossCropDet idx).P_crop.encode.length ≤ idx.linkEnc.length := by
    rw [hinv.2.2]
    have hLlen : idx.r ≤ idx.L.length := by rw [hf.hL_len]
    have hle := lcRun_cropTx_encode_le (r := idx.r) (bA := (letterCrossCropDet idx).bX0)
      (bB := (letterCrossCropDet idx).bY0) (vInv := (letterCrossCropDet idx).vInv)
      (eInv := (letterCrossCropDet idx).eInv) (Ps := idx.L) hLlen
      (fun j hj => by
        have hq := hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj
        exact ⟨hq.1, hq.2.1⟩)
    simpa [lcCropTxDet, Lemma107Idx.linkEnc] using hle
  have hMout_F : (letterCrossCropDet idx).M_out.F ≤ idx.T.map.F := by
    rw [hraw.2.2.2.2.2.2.2.2.2.2.1]
    unfold cropOuterMapDet
    rw [lcRun_concretePeelMap_F]
    exact lcRun_keptFlags_len_le _ _
  have hOc := lcRunMain_outerCells_le idx.R.cells
    (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1)
    idx.T.map.toMap (letterCrossCropDet idx).sideOut_g
  rw [← hraw.2.2.2.2.2.2.2.2.2.2.2.1] at hOc
  have hr0_le : (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0) ≤
      idx.cylEnc.length := by
    simp only [hf.hr0_lt, dite_true]; exact lcRun_ring_len_le_enc idx hf.hr0_lt
  have hStripIn : lcRunStripInSz idx ≤ 5 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    have hGE : (Transaction.mk []).encode.length = 1 := rfl
    dsimp only [lcRunStripInSz, stripSingleInputSize]
    rw [hGE]
    have h1 : (letterCrossCropDet idx).S_g.graph.n ≤ idx.cylEnc.length := by wr_omega
    have h2 : (letterCrossCropDet idx).S_g.graph.m ≤ idx.cylEnc.length := by wr_omega
    have h3 : (letterCrossCropDet idx).S_g.sites.length ≤ idx.cylEnc.length := by wr_omega
    wr_omega
  have hMulStrip : C_strip idx.p * lcRunStripInSz idx ≤
      5 * C_strip idx.p * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    calc C_strip idx.p * lcRunStripInSz idx
        ≤ C_strip idx.p * (5 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) :=
          Nat.mul_le_mul_left _ hStripIn
      _ = 5 * C_strip idx.p * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
  refine ⟨hf, hn_le, hm_le, hs_le, hr_le, by simp [Wall.lemma106L]; wr_omega, hf.hg_lt,
    by wr_omega, by wr_omega, by wr_omega, lcRun_graph_encode_len _, hSg_n.symm, hSg_m.symm,
    hPc_le, by wr_omega, by wr_omega, by wr_omega, ?_, ?_, ?_, ?_⟩
  · dsimp only [lcRunCropSpace]; wr_omega
  · dsimp only [lcRunCropCost]; wr_omega
  · dsimp only [lcRunStripSpace, flatBlockOutSpace]
    have h1 : (5 * C_strip idx.p + 15) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) =
        5 * C_strip idx.p * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) +
        15 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
    wr_omega
  · dsimp only [lcRunStripCost]
    have h1 : (5 * C_strip idx.p + 500) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) =
        5 * C_strip idx.p * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) +
        500 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
    wr_omega

/-- Pure Stage (b) and (c) facts and linear size/cost bounds from `LcRunValidStrip` and the
footprint bound `st.R_st.encode.length ≤ lcRunStripSpace C_strip idx`. -/
public theorem lcRunMain_strip_rect_bounds (C_strip : ℕ → ℕ) (idx : Lemma107Idx)
    (st : LetterCrossStripOut) (hℓ : idx.ℓ = .crosscap) (hpre : Lemma107Pre wallBandStepD idx)
    (hval : LcRunValidStrip idx st) (hR_le : st.R_st.encode.length ≤ lcRunStripSpace C_strip idx) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1
    LcRunStripFacts idx st ∧
    LcRunRefineMapFacts idx.S.graph cr.M_out cr.outerCells ∧
    LcRunRefineMapFacts idx.S.graph rc2.M_rect rc2.rectCells ∧
    st.XQ.length ≤ cr.S_g.sites.length ∧ st.YQ.length ≤ cr.S_g.sites.length ∧
    (subOrigV cr.S_g.graph.n (markPred st.M_V)).length ≤ cr.S_g.graph.n ∧
    (maskOrigE cr.S_g.graph st.M_E).length ≤ cr.S_g.graph.m ∧
    lcRunRectSpace idx st ≤ lcRunMainRectAlloc idx st ∧
    lcRunMainRectSz idx st ≤ (5 * C_strip idx.p + 30) * inSz ∧
    lcRunMainRectAlloc idx st ≤ (10000 * C_strip idx.p + 60050) * inSz ∧
    lcRunRectCost idx st ≤ (2500000 * C_strip idx.p + 15003000) * inSz := by
  obtain ⟨hn, hs, hc_room, hK, cc, hValid⟩ := hval
  have hsf : LcRunStripFacts idx st := lcRunStripFacts_of_valid idx hn hs hc_room hK cc st hValid
  obtain ⟨hRefA, hRefR⟩ := lcRunRefineFacts_of_valid idx hℓ hpre hn hs hc_room hK cc st hValid
  have hCB := lcRunMain_crop_bounds C_strip idx hℓ hpre
  obtain ⟨-, hn_le, hm_le, -, -, -, -, hng_le, hmg_le, hsit_le, hSgEnc, hKV, hKE, hPc_le,
    -, -, -, -, -, hStripSp, -⟩ := hCB
  have hQ_le : st.Q_orig.encode.length ≤ (letterCrossCropDet idx).P_crop.encode.length := by
    have hP : (letterCrossStripInput idx hn hs hc_room hK cc 0).P = (letterCrossCropDet idx).P_crop :=
      cc.hP_crop_eq.symm
    rw [← hP]; exact hValid.post.holds.2.2.2.2.2.1
  have hBanks : st.XQ.length ≤ (letterCrossCropDet idx).S_g.sites.length ∧
      st.YQ.length ≤ (letterCrossCropDet idx).S_g.sites.length := by
    obtain ⟨sd, _, hX, hY, _, _, _, _, _⟩ := hsf.strip
    constructor
    · obtain ⟨r, hr⟩ := sd.hX'_seg; rw [← hX]; simpa [List.length_rotate] using hr.length_le
    · have hY' : st.YQ.reverse.length ≤ (letterCrossCropDet idx).S_g.sites.length := by
        rw [← hY]
        rcases sd.hY'_seg with ⟨r, hr⟩ | ⟨r, hr⟩
        · simpa [List.length_rotate] using hr.length_le
        · simpa [List.length_rotate, List.length_reverse] using hr.length_le
      simpa using hY'
  have hOV : (subOrigV (letterCrossCropDet idx).S_g.graph.n (markPred st.M_V)).length ≤
      (letterCrossCropDet idx).S_g.graph.n := by
    unfold subOrigV; exact (List.length_filter_le _ _).trans (by simp)
  have hOE : (maskOrigE (letterCrossCropDet idx).S_g.graph st.M_E).length ≤
      (letterCrossCropDet idx).S_g.graph.m := by
    unfold maskOrigE; exact (List.length_filter_le _ _).trans (by simp)
  have hSzLe : bandStripRectSize (lcRunStripRectInput idx st) ≤ lcRunMainRectSz idx st := by
    have hMZ := hsf.hMZ_len; have hMV := hsf.hMV_len; have hME := hsf.hME_len
    dsimp only [bandStripRectSize, lcRunStripRectInput, lcRunStripPart, lcRunMainRectSz]
    rw [List.length_reverse, hSgEnc, hKV, hKE, hMZ, hMV, hME]; wr_omega
  have hSpLe : lcRunRectSpace idx st ≤ lcRunMainRectAlloc idx st := by
    dsimp only [lcRunRectSpace, bandStripRectSpace, lcRunMainRectAlloc]; wr_omega
  have hSzB : lcRunMainRectSz idx st ≤
      (5 * C_strip idx.p + 30) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    dsimp only [lcRunMainRectSz]
    have h1 : (5 * C_strip idx.p + 30) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) =
        (5 * C_strip idx.p + 15) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) +
        15 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
    wr_omega
  have hAllocB : lcRunMainRectAlloc idx st ≤
      (10000 * C_strip idx.p + 60050) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    dsimp only [lcRunMainRectAlloc]
    have h1 : (10000 * C_strip idx.p + 60050) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) =
        2000 * ((5 * C_strip idx.p + 30) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) +
        50 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
    wr_omega
  have hCostB : lcRunRectCost idx st ≤
      (2500000 * C_strip idx.p + 15003000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    dsimp only [lcRunRectCost, bandStripRectCost, lcRunRectDescPermCost]
    have h1 : (2500000 * C_strip idx.p + 15003000) *
        (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) =
        500000 * ((5 * C_strip idx.p + 30) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) +
        3000 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
    wr_omega
  exact ⟨hsf, hRefA, hRefR, hBanks.1, hBanks.2, hOV, hOE, hSpLe, hSzB, hAllocB, hCostB⟩

/-- Pure Stage (c) exact space formula and linear space/cost bounds from the Stage (b) footprint
bound `hrcBound`. -/
public theorem lcRunMain_refine_bounds (C_strip : ℕ → ℕ) (idx : Lemma107Idx)
    (st : LetterCrossStripOut) (hℓ : idx.ℓ = .crosscap) (hpre : Lemma107Pre wallBandStepD idx)
    (hrcBound :
      (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect.F +
      (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.length +
      ((letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.map Cell.edges).flatten.length ≤
        lcRunRectSpace idx st)
    (hRectLe : lcRunRectSpace idx st ≤
      (10000 * C_strip idx.p + 60050) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1
    lcRunRefineSpace idx st =
      38 + 4 * cr.M_out.F + 66 * cr.outerCells.length +
      4 * rc2.M_rect.F + 66 * rc2.rectCells.length + 2 * idx.S.graph.n + 2 * idx.S.graph.m ∧
    lcRunRefineSpace idx st ≤ (660000 * C_strip idx.p + 3964000) * inSz ∧
    lcRunRefineCost idx st ≤ (40000000 * C_strip idx.p + 240210000) * inSz := by
  have hCB := lcRunMain_crop_bounds C_strip idx hℓ hpre
  obtain ⟨-, hn_le, hm_le, -, -, -, -, -, -, -, -, -, -, -, hMF, hOcL, hOcE, -, -, -, -⟩ := hCB
  have hEq : lcRunRefineSpace idx st =
      38 + 4 * (letterCrossCropDet idx).M_out.F + 66 * (letterCrossCropDet idx).outerCells.length +
      4 * (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect.F +
      66 * (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.length +
      2 * idx.S.graph.n + 2 * idx.S.graph.m := by
    dsimp only [lcRunRefineSpace, bandRefineMapSpace, lcRunRefAnnInput, lcRunRefRectInput]; wr_omega
  refine ⟨hEq, ?_, ?_⟩
  · have h1 : (660000 * C_strip idx.p + 3964000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) =
        66 * ((10000 * C_strip idx.p + 60050) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) +
        700 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
    wr_omega
  · dsimp only [lcRunRefineCost, bandRefineMapCost, lcRunRefAnnInput, lcRunRefRectInput,
      lcRunRefineDescBuildCost]
    have h1 : (40000000 * C_strip idx.p + 240210000) *
        (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) =
        4000 * ((10000 * C_strip idx.p + 60050) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) +
        10000 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by ring
    wr_omega

end SizeBounds

/-! ## 6. Reclaiming Work Memory into `lemma107CrossRunSpec` -/

/-- Upgrade any `Meets` proof for `lemma107CrossRunGcSpec w c` (dropping work memory into `Assn.gc`)
to `lemma107CrossRunSpec w c` (returning the two `Assn.block`s around `outPtr`). -/
public theorem bandLetterCrossRun_reclaim {w : ℕ} {c : ℕ × ℕ → ℕ} {p : Program} {fn : ℕ}
    (hGc : Meets w p fn (lemma107CrossRunGcSpec w c)) :
    Meets w p fn (lemma107CrossRunSpec w c) := by
  have hRec := surf_meets_reclaim hGc (Q := lcRunPostCore c) (D := fun _ _ v z => lcRunReclaimGap z v)
    (fun _ _ _ => le_rfl)
    (fun idx args h cr hpre v z h' c' hq => by
      dsimp only [lemma107CrossRunGcSpec, lemma107CrossRunSpec, lemma107LetterSpec] at hpre
      simp only [Assn.iSup_apply] at hpre
      obtain ⟨cyl0, link0, gap0, hp0, hX⟩ := hpre
      obtain ⟨h1, _hB, c1, _cB, -, rfl, -, hX1, -⟩ := hX
      obtain ⟨h2, hfr, c2, cfr, hd2, rfl, -, hX2, hfrL⟩ := hX1
      obtain ⟨h3, hgap, c3, cgap, -, rfl, -, hX3, hgapL⟩ := hX2
      obtain ⟨h4, hlink, c4, clink, -, rfl, -, hX4, hlinkL⟩ := hX3
      obtain ⟨hφ, hcylL⟩ := Assn.pure_mul_apply.mp hX4
      simp only [lcRunPostCore] at hq
      have hq' : (⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, z.cylPtr, idx.cylEnc.length,
          z.linkPtr, idx.linkEnc.length, z.gapPtr, z.hp] ∧
          z.hp + 2 ≤ z.outPtr ∧ z.outPtr + z.out.length ≤ v ∧ v ≤ z.hp + lemma107Cost c idx ∧
          lemma107CrossRunPost idx z.out⌝ *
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
      have hsub : lcRunReclaimGap z v ⊆ Set.Ico hp0 (hp0 + (lemma107Cost c idx + idx.rem)) := by
        intro b hb
        simp only [lcRunReclaimGap, Set.mem_union, Set.mem_Ico] at hb
        simp only [Set.mem_Ico]; wr_omega
      have dCyl : Disjoint (lcRunReclaimGap z v) (Set.Ico z.cylPtr (z.cylPtr + idx.cylEnc.length)) := by
        rw [← ecyl]
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        rcases hd2 b with hn | hn
        · exact lcUnion_ne_none_left (lcUnion_ne_none_left (ocyl b hb')) hn
        · exact ofr b (hsub hb) hn
      have dLink : Disjoint (lcRunReclaimGap z v) (Set.Ico z.linkPtr (z.linkPtr + idx.linkEnc.length)) := by
        rw [← elink]
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        rcases hd2 b with hn | hn
        · exact lcUnion_ne_none_left (lcUnion_ne_none_right (olink b hb')) hn
        · exact ofr b (hsub hb) hn
      have dGap : Disjoint (lcRunReclaimGap z v) (Set.Ico z.gapPtr (z.gapPtr + idx.gapEnc.length)) := by
        rw [← egap]
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        rcases hd2 b with hn | hn
        · exact lcUnion_ne_none_right (ogap b hb') hn
        · exact ofr b (hsub hb) hn
      have dHp : Disjoint (lcRunReclaimGap z v) (Set.Ico z.hp (z.hp + [z.outPtr, z.out.length].length)) := by
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        simp only [lcRunReclaimGap, Set.mem_union, Set.mem_Ico, List.length_cons, List.length_nil] at hb hb'
        wr_omega
      have dOut : Disjoint (lcRunReclaimGap z v) (Set.Ico z.outPtr (z.outPtr + z.out.length)) := by
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        simp only [lcRunReclaimGap, Set.mem_union, Set.mem_Ico] at hb hb'; wr_omega
      have dFree : Disjoint (lcRunReclaimGap z v) (Set.Ico v (v + (List.replicate idx.rem 0).length)) := by
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        simp only [lcRunReclaimGap, Set.mem_union, Set.mem_Ico] at hb hb'; wr_omega
      have av := Avoids.mul (Avoids.mul (Avoids.mul (Avoids.mul (Avoids.mul
        (avoids_list _ _ dCyl) (avoids_list _ _ dLink)) (avoids_list _ _ dGap))
        (avoids_list _ _ dHp)) (avoids_list _ _ dOut)) (avoids_list v (List.replicate idx.rem 0) dFree)
      intro b hb
      exact ⟨lcUnion_ne_none_left (lcUnion_ne_none_right (ofr b (hsub hb))), av h' c' hrest b hb⟩)
  obtain ⟨body, hb, ht⟩ := hRec
  refine ⟨body, hb, fun idx args => (ht idx args).mono_post fun o _ => ?_⟩
  refine iSup_le fun z => ?_
  dsimp only [lcRunPostCore, lcRunReclaimGap, lemma107CrossRunSpec]
  have hAssoc : ⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, z.cylPtr, idx.cylEnc.length,
        z.linkPtr, idx.linkEnc.length, z.gapPtr, z.hp] ∧
      z.hp + 2 ≤ z.outPtr ∧ z.outPtr + z.out.length ≤ o.value ∧ o.value ≤ z.hp + lemma107Cost c idx ∧
      lemma107CrossRunPost idx z.out⌝ *
    Assn.list z.cylPtr idx.cylEnc * Assn.list z.linkPtr idx.linkEnc * Assn.list z.gapPtr idx.gapEnc *
    Assn.list z.hp [z.outPtr, z.out.length] * Assn.list z.outPtr z.out * Assn.free o.value idx.rem *
    (⨆ m, Assn.cells (Set.Ico (z.hp + 2) z.outPtr ∪ Set.Ico (z.outPtr + z.out.length) o.value) m) =
    ⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, z.cylPtr, idx.cylEnc.length,
        z.linkPtr, idx.linkEnc.length, z.gapPtr, z.hp] ∧
      z.hp + 2 ≤ z.outPtr ∧ z.outPtr + z.out.length ≤ o.value ∧ o.value ≤ z.hp + lemma107Cost c idx ∧
      lemma107CrossRunPost idx z.out⌝ *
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
