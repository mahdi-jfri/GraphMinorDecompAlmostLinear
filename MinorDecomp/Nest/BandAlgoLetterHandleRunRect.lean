/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoRunRect
public import MinorDecomp.Nest.BandAlgoLetterHandleRunStrip
public import MinorDecomp.Nest.BandAlgoLetterHandleRunRectFacts
import MinorDecomp.Nest.BandAlgoLetterHandleRunStripAux
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (b) of the Handle Lemma 10.7 Program (`lhRunRect`)

Instantiates the unified two-family Stage (b) runner `BandRunRectPairCase` (`BandAlgoRunRect.lean`)
for the handle letter pipeline:

- `lhRunRect`: `bandRunRectPair`.
- `lhRunRectSpec` and `lhRunRect_meets`: direct corollary of `BandRunRectPairCase.meets`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Upper bound on `bandStripRectSize (lhRunRectInput idx st 0)` using `(cr.P_crop 0).encode.length`
in place of `st.st₁.Q_orig.encode.length`, computable directly from `LhRunCropPtrs.desc` and
`out1Buf`. -/
noncomputable def lhRunRectSz0 (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  3 + 4 * rc.S_g.graph.m + 3 * rc.S_g.graph.n + 2 * (cr.P_crop 0).encode.length +
    st.st₁.XQ.length + st.st₁.YQ.length + st.st₁.R_st.encode.length +
    idx.S.graph.n + idx.S.graph.m + idx.n

/-- Free heap space (words from `hp`) used by `lhRunRect`: `2000 * lhRunRectSz0 idx st` words for
family `0` at `hp` followed by `bandStripRectSpace (lhRunRectInput idx st 1)` words for family `1`
at `hp + 2000 * lhRunRectSz0 idx st`. -/
noncomputable def lhRunRectSpace (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  2000 * lhRunRectSz0 idx st + bandStripRectSpace (lhRunRectInput idx st 1)

/-- Explicit linear time bound of `lhRunRect`. -/
noncomputable def lhRunRectCost (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  bandStripRectCost (lhRunRectInput idx st 0) + bandStripRectCost (lhRunRectInput idx st 1) + 600

/-- Stage (b) wrapper procedure of the handle Lemma 10.7 program: instantiates `bandRunRectPair`. -/
abbrev lhRunRect (stripRectP : ℕ) : Stmt := bandRunRectPair stripRectP

/-- Specification of `lhRunRect`: takes the postcondition of `lhRunStripSpec` (`lhRunCropTabs`,
the 6-word strip descriptor, `M_Z`, both `Q_orig.encode` buffers, and both `lhRunStripHitMem`
records under `LetterHandleStripHyp`), preserves all of them intact, and produces both
`lhRunRectTabs` records in the exact form consumed by `lhRunRefineSpec`. -/
noncomputable def lhRunRectSpec (w : ℕ) : Spec (Lemma107Idx × LetterHandleStripOut) where
  pre := fun (idx, st) args =>
    let rc := (letterHandleCropDet idx).ring
    ⨆ (ptCrop : LhRunCropPtrs) (pStripDesc : ℕ) (mzOut : ℕ) (q1Out : ℕ) (out1Buf : ℕ)
      (q2Out : ℕ) (out2Buf : ℕ) (hp3 : ℕ) (newHp : ℕ) (rPtr1 : ℕ) (rPtr2 : ℕ) (hp : ℕ),
      ⌜args = [idx.n, ptCrop.pDesc, pStripDesc, hp] ∧
        (∃ (H : LetterHandlePre idx) (cc : LetterHandleCropCert H) (M_CI0 : List ℕ) (rem : ℕ),
          LetterHandleStripHyp (letterHandleStripInput cc M_CI0 rem) st) ∧
        ptCrop.Fits idx w ∧
        pStripDesc + 6 < 2 ^ w ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        q1Out + st.st₁.Q_orig.encode.length < 2 ^ w ∧
        out1Buf + 8 + 2 * rc.S_g.sites.length + rc.S_g.graph.n + rc.S_g.graph.m < 2 ^ w ∧
        rPtr1 + st.st₁.R_st.encode.length < 2 ^ w ∧
        q2Out + st.st₂.Q_orig.encode.length < 2 ^ w ∧
        out2Buf + 8 + 2 * rc.S_g.sites.length + rc.S_g.graph.n + rc.S_g.graph.m < 2 ^ w ∧
        rPtr2 + st.st₂.R_st.encode.length < 2 ^ w ∧
        hp + lhRunRectSpace idx st < 2 ^ w⌝ *
      lhRunCropTabs idx ptCrop *
      Assn.list pStripDesc [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
      Assn.list mzOut st.M_Z *
      Assn.list q1Out st.st₁.Q_orig.encode *
      lhRunStripHitMem out1Buf hp3 rc.S_g st.st₁ rPtr1 *
      Assn.list q2Out st.st₂.Q_orig.encode *
      lhRunStripHitMem out2Buf newHp rc.S_g st.st₂ rPtr2 *
      Assn.free hp (lhRunRectSpace idx st)
  post := fun (idx, st) args ret =>
    let rc := (letterHandleCropDet idx).ring
    ⨆ (ptCrop : LhRunCropPtrs) (pStripDesc : ℕ) (mzOut : ℕ) (q1Out : ℕ) (out1Buf : ℕ)
      (q2Out : ℕ) (out2Buf : ℕ) (hp3 : ℕ) (newHp : ℕ) (rPtr1 : ℕ) (rPtr2 : ℕ) (hp : ℕ)
      (pr0 : LhRunRectPtrs) (pr1 : LhRunRectPtrs),
      ⌜args = [idx.n, ptCrop.pDesc, pStripDesc, hp] ∧
        ret = hp + 2000 * lhRunRectSz0 idx st ∧
        pr0.pDesc = hp ∧
        pr1.pDesc = hp + 2000 * lhRunRectSz0 idx st ∧
        pr0.Fits idx.S.graph (lhRcD idx st 0) w ∧
        pr1.Fits idx.S.graph (lhRcD idx st 1) w⌝ *
      lhRunCropTabs idx ptCrop *
      Assn.list pStripDesc [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
      Assn.list mzOut st.M_Z *
      Assn.list q1Out st.st₁.Q_orig.encode *
      lhRunStripHitMem out1Buf hp3 rc.S_g st.st₁ rPtr1 *
      Assn.list q2Out st.st₂.Q_orig.encode *
      lhRunStripHitMem out2Buf newHp rc.S_g st.st₂ rPtr2 *
      lhRunRectTabs idx.S.graph (lhRcD idx st 0) pr0 *
      lhRunRectTabs idx.S.graph (lhRcD idx st 1) pr1

end

private noncomputable def lhRunRectCropTabsRest (idx : Lemma107Idx) (pt : LhRunCropPtrs) : Assn :=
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
  Assn.list pt.pOCPF ops.flatten *
  Assn.list pt.pOCPO (csrListOffs ops) *
  Assn.list pt.pOCVF ovs.flatten *
  Assn.list pt.pOCVO (csrListOffs ovs) *
  Assn.list pt.pOCEF oes.flatten *
  Assn.list pt.pOCEO (csrListOffs oes) *
  Assn.list pt.pSgSites rc.S_g.sites *
  Assn.list pt.pXSubA (cr.X_sub 0) *
  Assn.list pt.pYSubA (cr.Y_sub 0) *
  Assn.list pt.pXSubB (cr.X_sub 1) *
  Assn.list pt.pYSubB (cr.Y_sub 1) *
  Assn.list pt.pR0Verts r0Verts *
  Assn.list pt.pMCI0 rc.mCI0 *
  Assn.list pt.pOmG rc.Ω_g *
  Assn.list pt.pOmMask rc.omMask *
  Assn.list pt.pB0 rc.b0 *
  Assn.list pt.pVMask rc.vMask_g *
  Assn.list pt.pEMask rc.eMask_g

private theorem lhRunRect_cropTabs_split (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    lhRunCropTabs idx pt =
      Assn.list pt.pDesc (pt.desc idx) *
      Assn.list pt.pSgG rc.S_g.graph.encode *
      Assn.list pt.pKeptV rc.keptV *
      Assn.list pt.pKeptE rc.keptE *
      Assn.list pt.pPcropA (cr.P_crop 0).encode *
      Assn.list pt.pPcropB (cr.P_crop 1).encode *
      lhRunRectCropTabsRest idx pt := by
  apply le_antisymm <;> (dsimp only [lhRunCropTabs, lhRunRectCropTabsRest]; sep_entail)

public section

/-- Case instance of `BandRunRectPairCase` for the handle pipeline. -/
noncomputable def lhRunRectCase : BandRunRectPairCase where
  Input := Lemma107Idx × LetterHandleStripOut
  CropPtrs := LhRunCropPtrs
  rectIn := fun x φ => lhRunRectInput x.1 x.2 φ
  stripHyp := fun x =>
    ∃ (H : LetterHandlePre x.1) (cc : LetterHandleCropCert H) (M_CI0 : List ℕ) (rem : ℕ),
      LetterHandleStripHyp (letterHandleStripInput cc M_CI0 rem) x.2
  pCropDesc := LhRunCropPtrs.pDesc
  pSgG := LhRunCropPtrs.pSgG
  pKeptV := LhRunCropPtrs.pKeptV
  pKeptE := LhRunCropPtrs.pKeptE
  pPcropA := LhRunCropPtrs.pPcropA
  pPcropB := LhRunCropPtrs.pPcropB
  cropDesc := fun x pt => pt.desc x.1
  cropTabs := fun x pt => lhRunCropTabs x.1 pt
  cropTabsRest := fun x pt => lhRunRectCropTabsRest x.1 pt
  cropFits := fun x pt w => pt.Fits x.1 w
  hSharedN := fun _ => rfl
  hSharedG := fun _ => rfl
  hSharedSg := fun _ => rfl
  hSharedKV := fun _ => rfl
  hSharedKE := fun _ => rfl
  hSharedMZ := fun _ => rfl
  hCropDescLen := fun x _ => by
    dsimp only [LhRunCropPtrs.desc]
    generalize letterHandleCropDet x.1 = cr
    rfl
  hCropSlots := fun x _ => by
    have hlens := lhRunStrip_ring_lens x.1
    dsimp only [LhRunCropPtrs.desc, lhRunRectInput]
    generalize letterHandleCropDet x.1 = cr at hlens ⊢
    exact ⟨rfl, rfl, hlens.1, hlens.2.1, hlens.2.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  hCropTabsSplit := fun x pt => lhRunRect_cropTabs_split x.1 pt
  hCropFitsExtract := fun _ _ _ h =>
    ⟨h.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  hStripFacts := fun x hHyp => by
    obtain ⟨H, cc, M_CI0, rem, hst⟩ := hHyp
    have hBF := lhRunRect_bandStripFacts cc hst
    have hBnds := lhRunRect_stripBounds cc hst
    have hlens := lhRunStrip_ring_lens x.1
    exact ⟨hBF, hBnds.2, hlens.1, hlens.2.1, hBnds.1 0⟩

/-- **Verification of `lhRunRect`:** takes the Stage 2a strip postcondition (`lhRunStripSpec`),
invokes `bandStripRect` once for each handle family `φ : Fin 2`, and delivers both
`lhRunRectTabs` records in the exact form consumed by `lhRunRefineSpec` in explicit linear time
`lhRunRectCost idx st`. -/
theorem lhRunRect_meets {w : ℕ} {p : Program} {fn stripRectP : ℕ}
    (hproc : p.procs[fn]? = some (lhRunRect stripRectP))
    (hSR : Meets w p stripRectP ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x)) :
    Meets w p fn ((lhRunRectSpec w).withCost fun x _ => lhRunRectCost x.1 x.2) :=
  lhRunRectCase.meets hproc hSR

end

end MinorDecomp
