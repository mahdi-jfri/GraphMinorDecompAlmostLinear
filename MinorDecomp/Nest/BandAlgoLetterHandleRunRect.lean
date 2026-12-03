/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunStrip
public import MinorDecomp.Nest.BandAlgoLetterHandleRunRectFacts
import MinorDecomp.Nest.BandAlgoLetterHandleRunStripAux
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Stage (b) of the Handle Lemma 10.7 Program (`lhRunRect`)

Wraps the generic strip-to-rectangle procedure `bandStripRect` (`Nest/BandAlgoStripRectRunSpec.lean`)
twice — once for family `0` (`st.st₁`) and once for family `1` (`st.st₂`) — to produce the exact
two-rectangle input expected by Stage (c) (`lhRunRefineSpec`, `Nest/BandAlgoLhRunRefine.lean`):

- `lhRunRectSz0`, `lhRunRectSpace`, `lhRunRectCost`: upper bound `lhRunRectSz0` on
  `bandStripRectSize (lhRunRectInput idx st 0)` computable directly from `LhRunCropPtrs.desc` and
  `out1Buf`, total heap space `2000 * lhRunRectSz0 idx st + bandStripRectSpace (lhRunRectInput idx st 1)`,
  and explicit linear time bound `bandStripRectCost x₀ + bandStripRectCost x₁ + 600`.
- `lhRunRect`: reads the Stage (a) and Stage 2a pointers and sizes from `pCropDesc` and
  `pStripDesc`, calls `bandStripRect` for family `0` at `hp`, computes `hpB := hp + 2000 * sz0`,
  calls `bandStripRect` for family `1` at `hpB`, and returns `hpB`.
- `lhRunRectSpec` and `lhRunRect_meets`: consumes the postcondition of `lhRunStripSpec`, preserves
  all input/strip tables intact, and delivers
  `lhRunRectTabs idx.S.graph (lhRcD idx st 0) pr0 * lhRunRectTabs idx.S.graph (lhRcD idx st 1) pr1`
  with `pr0.pDesc = hp`, `pr1.pDesc = ret = hpB`, and both `Fits` bounds.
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

/-- Stage (b) wrapper procedure of the handle Lemma 10.7 program: reads restriction and strip
pointers from `pCropDesc` and `pStripDesc`, invokes `stripRectP` (`bandStripRect`) for family `0` at
`hp` and for family `1` at `hpB := hp + 2000 * sz0`, and returns `hpB`. -/
wram_def lhRunRect (stripRectP : ℕ) (n, pCropDesc, pStripDesc, hp) {
  gn := mem[pCropDesc + 4]
  gm := mem[pCropDesc + 5]
  ng := mem[pCropDesc + 10]
  mg := mem[pCropDesc + 11]
  sLen := mem[pCropDesc + 12]
  tx1Len := mem[pCropDesc + 15]
  pSgG := mem[pCropDesc + 35]
  pPcrop := mem[pCropDesc + 41]
  pKeptV := mem[pCropDesc + 45]
  pKeptE := mem[pCropDesc + 46]
  mzOut := mem[pStripDesc + 0]
  qOut := mem[pStripDesc + 1]
  outBuf := mem[pStripDesc + 2]
  xqLen := mem[outBuf + 0]
  yqLen := mem[outBuf + 1]
  pR := mem[outBuf + 5]
  r1Len := mem[outBuf + 6]
  pXQ := outBuf + 8
  pYQ := pXQ + sLen
  pMV := pYQ + sLen
  pME := pMV + ng
  u := stripRectP(pSgG, pKeptV, pKeptE, pPcrop, mzOut, qOut,
    pXQ, xqLen, pYQ, yqLen, pMV, pME, pR, n, gn, gm, hp)
  sz0 := 3 + 4 * mg
  sz0 := sz0 + 3 * ng
  sz0 := sz0 + 2 * tx1Len
  sz0 := sz0 + xqLen
  sz0 := sz0 + yqLen
  sz0 := sz0 + r1Len
  sz0 := sz0 + gn
  sz0 := sz0 + gm
  sz0 := sz0 + n
  hpB := hp + 2000 * sz0
  pPcrop := mem[pCropDesc + 42]
  qOut := mem[pStripDesc + 3]
  outBuf := mem[pStripDesc + 4]
  xqLen := mem[outBuf + 0]
  yqLen := mem[outBuf + 1]
  pR := mem[outBuf + 5]
  pXQ := outBuf + 8
  pYQ := pXQ + sLen
  pMV := pYQ + sLen
  pME := pMV + ng
  u := stripRectP(pSgG, pKeptV, pKeptE, pPcrop, mzOut, qOut,
    pXQ, xqLen, pYQ, yqLen, pMV, pME, pR, n, gn, gm, hpB)
  return hpB
}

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

/-! ## Private Helpers -/

private lemma lhGraph_encode_length (G : Graph) :
    G.encode.length = 2 + 2 * G.m := by
  unfold Graph.encode Graph.m encPairs
  simp only [List.length_cons]
  have hf : (G.edges.flatMap fun p => [p.1, p.2]).length = 2 * G.edges.length := by
    induction G.edges with
    | nil => simp
    | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢; wr_omega
  wr_omega

private theorem lhRunRect_sz0_ge {idx : Lemma107Idx} {st : LetterHandleStripOut}
    (hBF0 : BandStripFacts (lhRunRectInput idx st 0))
    (hQ1_enc : st.st₁.Q_orig.encode.length ≤ ((letterHandleCropDet idx).P_crop 0).encode.length) :
    bandStripRectSize (lhRunRectInput idx st 0) ≤ lhRunRectSz0 idx st := by
  have hlens := lhRunStrip_ring_lens idx
  have hgEnc := lhGraph_encode_length (letterHandleCropDet idx).ring.S_g.graph
  have hMZ : st.M_Z.length = (letterHandleCropDet idx).ring.S_g.graph.n := hBF0.hMZ_len
  have hMV : st.st₁.M_V.length = (letterHandleCropDet idx).ring.S_g.graph.n := hBF0.hMV_len
  have hME : st.st₁.M_E.length = (letterHandleCropDet idx).ring.S_g.graph.m := hBF0.hME_len
  have hpart : st.part 0 = st.st₁ := rfl
  dsimp only [bandStripRectSize, lhRunRectSz0, lhRunRectInput]
  rw [hpart]
  wr_omega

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

private def lhRunRectHitMemRest (outBuf hpEnd : ℕ) (S : Society) (sp : LetterStripPart) : Assn :=
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let origV := subOrigV n (markPred sp.M_V)
  let origE := maskOrigE S.graph sp.M_E
  (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 7 ↦ hpEnd) *
  Assn.block (outBuf + 8 + sp.XQ.length) (sLen - sp.XQ.length) *
  Assn.block (outBuf + 8 + sLen + sp.YQ.length) (sLen - sp.YQ.length) *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
  Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
  Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length)

private def lhRunRectStripFam (outBuf : ℕ) (S : Society) (sp : LetterStripPart) (rPtr : ℕ) : Assn :=
  let n := S.graph.n
  let sLen := S.sites.length
  (outBuf ↦ sp.XQ.length) * (outBuf + 1 ↦ sp.YQ.length) *
  (outBuf + 5 ↦ rPtr) * (outBuf + 6 ↦ sp.R_st.encode.length) *
  Assn.list (outBuf + 8) sp.XQ *
  Assn.list (outBuf + 8 + sLen) sp.YQ *
  Assn.list (outBuf + 8 + 2 * sLen) sp.M_V *
  Assn.list (outBuf + 8 + 2 * sLen + n) sp.M_E *
  Assn.list rPtr sp.R_st.encode

private theorem lhRunRect_hitMem_split (outBuf hpEnd : ℕ) (S : Society) (sp : LetterStripPart)
    (rPtr : ℕ) :
    lhRunStripHitMem outBuf hpEnd S sp rPtr =
      lhRunRectStripFam outBuf S sp rPtr *
      lhRunRectHitMemRest outBuf hpEnd S sp := by
  apply le_antisymm <;>
    (dsimp only [lhRunStripHitMem, lhRunRectStripFam, lhRunRectHitMemRest]; sep_entail)

private theorem lhRunRectStripFam_unfold (outBuf : ℕ) (S : Society) (sp : LetterStripPart)
    (rPtr : ℕ) :
    lhRunRectStripFam outBuf S sp rPtr =
      (outBuf ↦ sp.XQ.length) * (outBuf + 1 ↦ sp.YQ.length) *
      (outBuf + 5 ↦ rPtr) * (outBuf + 6 ↦ sp.R_st.encode.length) *
      Assn.list (outBuf + 8) sp.XQ *
      Assn.list (outBuf + 8 + S.sites.length) sp.YQ *
      Assn.list (outBuf + 8 + 2 * S.sites.length) sp.M_V *
      Assn.list (outBuf + 8 + 2 * S.sites.length + S.graph.n) sp.M_E *
      Assn.list rPtr sp.R_st.encode := rfl

private theorem lhRunRect_list52_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
     a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43
     a44 a45 a46 a47 a48 a49 a50 a51 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51]
    ∃ (_ : L.length = 52),
      L[4]'(by wr_omega) = a4 ∧ L[5]'(by wr_omega) = a5 ∧
      L[10]'(by wr_omega) = a10 ∧ L[11]'(by wr_omega) = a11 ∧ L[12]'(by wr_omega) = a12 ∧
      L[15]'(by wr_omega) = a15 ∧ L[35]'(by wr_omega) = a35 ∧
      L[41]'(by wr_omega) = a41 ∧ L[42]'(by wr_omega) = a42 ∧
      L[45]'(by wr_omega) = a45 ∧ L[46]'(by wr_omega) = a46 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lhRunRect_cropDesc_slots (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    ∃ (D : List ℕ) (_ : D.length = 52),
      D = pt.desc idx ∧
      D[4]'(by wr_omega) = idx.S.graph.n ∧ D[5]'(by wr_omega) = idx.S.graph.m ∧
      D[10]'(by wr_omega) = rc.S_g.graph.n ∧ D[11]'(by wr_omega) = rc.S_g.graph.m ∧
      D[12]'(by wr_omega) = rc.S_g.sites.length ∧
      D[15]'(by wr_omega) = (cr.P_crop 0).encode.length ∧
      D[35]'(by wr_omega) = pt.pSgG ∧
      D[41]'(by wr_omega) = pt.pPcropA ∧ D[42]'(by wr_omega) = pt.pPcropB ∧
      D[45]'(by wr_omega) = pt.pKeptV ∧ D[46]'(by wr_omega) = pt.pKeptE := by
  have hlens := lhRunStrip_ring_lens idx
  obtain ⟨hL, h4, h5, h10, h11, h12, h15, h35, h41, h42, h45, h46⟩ :=
    lhRunRect_list52_slots
      (letterHandleCropDet idx).ring.g idx.s idx.K idx.R.cells.length idx.S.graph.n idx.S.graph.m
      (letterHandleCropDet idx).ring.M_out.F (letterHandleCropDet idx).ring.outer_out
      (letterHandleCropDet idx).ring.hole_out (letterHandleCropDet idx).ring.outerCells.length
      (letterHandleCropDet idx).ring.keptV.length (letterHandleCropDet idx).ring.keptE.length
      (letterHandleCropDet idx).ring.Ω_g.length
      ((letterHandleCropDet idx).X_sub 0).length ((letterHandleCropDet idx).Y_sub 0).length
      ((letterHandleCropDet idx).P_crop 0).encode.length
      ((letterHandleCropDet idx).X_sub 1).length ((letterHandleCropDet idx).Y_sub 1).length
      ((letterHandleCropDet idx).P_crop 1).encode.length
      (lhRing idx (idx.c + 1)).verts.length
      ((letterHandleCropDet idx).ring.outerCells.map Cell.ports).flatten.length
      ((letterHandleCropDet idx).ring.outerCells.map Cell.verts).flatten.length
      ((letterHandleCropDet idx).ring.outerCells.map Cell.edges).flatten.length
      pt.pOutT0 pt.pOutT1 pt.pOutT2 pt.pOutLb
      pt.pOCFace pt.pOCNp pt.pOCPF pt.pOCPO pt.pOCVF pt.pOCVO pt.pOCEF pt.pOCEO
      pt.pSgG pt.pSgSites pt.pXSubA pt.pYSubA pt.pXSubB pt.pYSubB
      pt.pPcropA pt.pPcropB pt.pR0Verts pt.pMCI0
      pt.pKeptV pt.pKeptE pt.pOmG pt.pOmMask pt.pB0 pt.pVMask pt.pEMask
  exact ⟨pt.desc idx, hL, rfl, h4, h5, h10.trans hlens.1, h11.trans hlens.2.1,
    h12.trans hlens.2.2, h15, h35, h41, h42, h45, h46⟩

private theorem lhRunRect_free_split (hp sp0 sz0 sp1 : ℕ) (hle : sp0 ≤ 2000 * sz0) :
    Assn.free hp (2000 * sz0 + sp1) ≤
      Assn.free hp sp0 * Assn.free (hp + 2000 * sz0) sp1 * Assn.gc := by
  have h1 : 2000 * sz0 + sp1 = sp0 + ((2000 * sz0 - sp0) + sp1) := by wr_omega
  rw [h1, Assn.free_add', Assn.free_add']
  have ha : hp + sp0 + (2000 * sz0 - sp0) = hp + 2000 * sz0 := by wr_omega
  rw [ha]
  have hgc : Assn.free (hp + sp0) (2000 * sz0 - sp0) ≤ Assn.gc := Assn.noDebt_free _ _
  have hstep :
      Assn.free hp sp0 * (Assn.free (hp + sp0) (2000 * sz0 - sp0) * Assn.free (hp + 2000 * sz0) sp1) ≤
      Assn.free hp sp0 * (Assn.gc * Assn.free (hp + 2000 * sz0) sp1) :=
    Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le hgc le_rfl)
  refine le_trans hstep ?_
  sep_entail

/-! ## Private Body Execution -/

private def lhBandStripRectUnfoldedSpec (w : ℕ) : Spec BandStripRectInput where
  pre := fun x args =>
    ⨆ (pSgG : ℕ) (pKeptV : ℕ) (pKeptE : ℕ) (pPcrop : ℕ) (pMZ : ℕ) (pQOrig : ℕ) (pXQ : ℕ)
      (pYQd : ℕ) (pMV : ℕ) (pME : ℕ) (pR : ℕ) (hp : ℕ),
      let pt : BandStripPartPtrs := ⟨pSgG, pKeptV, pKeptE, pPcrop, pMZ, pQOrig, pXQ, pYQd, pMV,
        pME, pR⟩
      ⌜args = [pSgG, pKeptV, pKeptE, pPcrop, pMZ, pQOrig, pXQ, x.sp.XQ.length, pYQd,
          x.YQd.length, pMV, pME, pR, x.n, x.G.n, x.G.m, hp] ∧
        BandStripFacts x ∧ pt.Fits x w ∧ hp + bandStripRectSpace x < 2 ^ w⌝ *
      Assn.list pSgG x.Sg.graph.encode *
      Assn.list pKeptV x.keptV * Assn.list pKeptE x.keptE *
      Assn.list pPcrop x.P_crop.encode * Assn.list pMZ x.M_Z *
      Assn.list pQOrig x.sp.Q_orig.encode *
      Assn.list pXQ x.sp.XQ * Assn.list pYQd x.YQd *
      Assn.list pMV x.sp.M_V * Assn.list pME x.sp.M_E *
      Assn.list pR x.sp.R_st.encode *
      Assn.free hp (bandStripRectSpace x)
  post := fun x args ret =>
    ⨆ (pSgG : ℕ) (pKeptV : ℕ) (pKeptE : ℕ) (pPcrop : ℕ) (pMZ : ℕ) (pQOrig : ℕ) (pXQ : ℕ)
      (pYQd : ℕ) (pMV : ℕ) (pME : ℕ) (pR : ℕ) (hp : ℕ) (po : LhRunRectPtrs),
      ⌜args = [pSgG, pKeptV, pKeptE, pPcrop, pMZ, pQOrig, pXQ, x.sp.XQ.length, pYQd,
          x.YQd.length, pMV, pME, pR, x.n, x.G.n, x.G.m, hp] ∧
        ret = hp ∧ po.pDesc = hp ∧ po.Fits x.G x.rect w⌝ *
      Assn.list pSgG x.Sg.graph.encode *
      Assn.list pKeptV x.keptV * Assn.list pKeptE x.keptE *
      Assn.list pPcrop x.P_crop.encode * Assn.list pMZ x.M_Z *
      Assn.list pQOrig x.sp.Q_orig.encode *
      Assn.list pXQ x.sp.XQ * Assn.list pYQd x.YQd *
      Assn.list pMV x.sp.M_V * Assn.list pME x.sp.M_E *
      Assn.list pR x.sp.R_st.encode *
      lhRunRectTabs x.G x.rect po

private theorem lhBandStripRectUnfolded_meets {w : ℕ} {p : Program} {stripRectP : ℕ}
    (hSR : Meets w p stripRectP ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x)) :
    Meets w p stripRectP ((lhBandStripRectUnfoldedSpec w).withCost fun x _ => bandStripRectCost x) := by
  have hpre : (lhBandStripRectUnfoldedSpec w).pre = (bandStripRectSpec w).pre := by
    funext x args
    dsimp only [lhBandStripRectUnfoldedSpec, bandStripRectSpec, bandStripPartTabs]
    refine iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ =>
      iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ =>
      iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => ?_
    simp only [mul_assoc]
  have hpost : (lhBandStripRectUnfoldedSpec w).post = (bandStripRectSpec w).post := by
    funext x args ret
    dsimp only [lhBandStripRectUnfoldedSpec, bandStripRectSpec, bandStripPartTabs]
    refine iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ =>
      iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ =>
      iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ =>
      iSup_congr fun _ => ?_
    simp only [mul_assoc]
  have heq : lhBandStripRectUnfoldedSpec w = bandStripRectSpec w := by
    cases h1 : lhBandStripRectUnfoldedSpec w
    cases h2 : bandStripRectSpec w
    rw [h1, h2] at hpre hpost
    dsimp only at hpre hpost
    rw [hpre, hpost]
  rw [heq]; exact hSR

set_option maxHeartbeats 800000 in
/-- Symbolic execution of `lhRunRect`'s body with `x0, x1 : BandStripRectInput`, `D : List ℕ`,
and frames `F1, F2, F3 : Assn` kept opaque so `sep_step` never unfolds `letterHandleCropDet` or
`lhRcD`. -/
private theorem lhRunRect_body {w : ℕ} {p : Program} {stripRectP : ℕ}
    (hSR : Meets w p stripRectP ((lhBandStripRectUnfoldedSpec w).withCost fun x _ => bandStripRectCost x))
    (x0 x1 : BandStripRectInput)
    (pCropDesc pStripDesc hp : ℕ)
    (sgGP keptVP keptEP pcropAP pcropBP : ℕ)
    (mzP q1P out1P q2P out2P newHpP rPtr1 rPtr2 : ℕ)
    (D : List ℕ) (hDL : D.length = 52)
    (hd4 : D[4]'(by wr_omega) = x0.G.n) (hd5 : D[5]'(by wr_omega) = x0.G.m)
    (hd10 : D[10]'(by wr_omega) = x0.Sg.graph.n) (hd11 : D[11]'(by wr_omega) = x0.Sg.graph.m)
    (hd12 : D[12]'(by wr_omega) = x0.Sg.sites.length)
    (hd15 : D[15]'(by wr_omega) = x0.P_crop.encode.length)
    (hd35 : D[35]'(by wr_omega) = sgGP)
    (hd41 : D[41]'(by wr_omega) = pcropAP) (hd42 : D[42]'(by wr_omega) = pcropBP)
    (hd45 : D[45]'(by wr_omega) = keptVP) (hd46 : D[46]'(by wr_omega) = keptEP)
    (hSharedN : x1.n = x0.n) (hSharedG : x1.G = x0.G) (hSharedSg : x1.Sg = x0.Sg)
    (hSharedKV : x1.keptV = x0.keptV) (hSharedKE : x1.keptE = x0.keptE) (hSharedMZ : x1.M_Z = x0.M_Z)
    (hYQ0 : x0.YQd = x0.sp.YQ) (hYQ1 : x1.YQd = x1.sp.YQ)
    (hBF0 : BandStripFacts x0) (hBF1 : BandStripFacts x1)
    (hPartFit0 : BandStripPartPtrs.Fits
      ⟨sgGP, keptVP, keptEP, pcropAP, mzP, q1P,
        out1P + 8, out1P + 8 + x0.Sg.sites.length,
        out1P + 8 + 2 * x0.Sg.sites.length,
        out1P + 8 + 2 * x0.Sg.sites.length + x0.Sg.graph.n, rPtr1⟩ x0 w)
    (hPartFit1 : BandStripPartPtrs.Fits
      ⟨sgGP, keptVP, keptEP, pcropBP, mzP, q2P,
        out2P + 8, out2P + 8 + x1.Sg.sites.length,
        out2P + 8 + 2 * x1.Sg.sites.length,
        out2P + 8 + 2 * x1.Sg.sites.length + x1.Sg.graph.n, rPtr2⟩ x1 w)
    (_hDescFit : pCropDesc + 52 < 2 ^ w)
    (_hStripDescFit : pStripDesc + 6 < 2 ^ w)
    (hOut1Fit : out1P + 8 + 2 * x0.Sg.sites.length + x0.Sg.graph.n + x0.Sg.graph.m < 2 ^ w)
    (hOut2Fit : out2P + 8 + 2 * x0.Sg.sites.length + x0.Sg.graph.n + x0.Sg.graph.m < 2 ^ w)
    (hSz0Le : bandStripRectSpace x0 ≤
      2000 * (3 + 4 * x0.Sg.graph.m + 3 * x0.Sg.graph.n + 2 * x0.P_crop.encode.length +
        x0.sp.XQ.length + x0.YQd.length + x0.sp.R_st.encode.length + x0.G.n + x0.G.m + x0.n))
    (hHpFit :
      let sz0 := 3 + 4 * x0.Sg.graph.m + 3 * x0.Sg.graph.n + 2 * x0.P_crop.encode.length +
        x0.sp.XQ.length + x0.YQd.length + x0.sp.R_st.encode.length + x0.G.n + x0.G.m + x0.n
      hp + (2000 * sz0 + bandStripRectSpace x1) < 2 ^ w)
    (F1 F2 F3 : Assn) (Q : Outcome → Regs → Assn)
    (hQ : ∀ (pr0 pr1 : LhRunRectPtrs) (regs : Regs),
      let sz0 := 3 + 4 * x0.Sg.graph.m + 3 * x0.Sg.graph.n + 2 * x0.P_crop.encode.length +
        x0.sp.XQ.length + x0.YQd.length + x0.sp.R_st.encode.length + x0.G.n + x0.G.m + x0.n
      pr0.pDesc = hp →
      pr1.pDesc = hp + 2000 * sz0 →
      pr0.Fits x0.G x0.rect w →
      pr1.Fits x1.G x1.rect w →
      Assn.list pCropDesc D *
      Assn.list sgGP x0.Sg.graph.encode *
      Assn.list keptVP x0.keptV * Assn.list keptEP x0.keptE *
      Assn.list pcropAP x0.P_crop.encode * Assn.list pcropBP x1.P_crop.encode * F1 *
      Assn.list pStripDesc [mzP, q1P, out1P, q2P, out2P, newHpP] *
      Assn.list mzP x0.M_Z *
      Assn.list q1P x0.sp.Q_orig.encode *
      lhRunRectStripFam out1P x0.Sg x0.sp rPtr1 * F2 *
      Assn.list q2P x1.sp.Q_orig.encode *
      lhRunRectStripFam out2P x0.Sg x1.sp rPtr2 * F3 *
      lhRunRectTabs x0.G x0.rect pr0 * lhRunRectTabs x1.G x1.rect pr1 * Assn.gc ≤
        Q (Outcome.returned (hp + 2000 * sz0)) regs * Assn.gc) :
    let sz0 := 3 + 4 * x0.Sg.graph.m + 3 * x0.Sg.graph.n + 2 * x0.P_crop.encode.length +
      x0.sp.XQ.length + x0.YQd.length + x0.sp.R_st.encode.length + x0.G.n + x0.G.m + x0.n
    let names := ["n", "pCropDesc", "pStripDesc", "hp",
      "gn", "gm", "ng", "mg", "sLen", "tx1Len", "pSgG", "pPcrop", "pKeptV", "pKeptE",
      "mzOut", "qOut", "outBuf", "xqLen", "yqLen", "pR", "r1Len",
      "pXQ", "pYQ", "pMV", "pME", "u", "sz0", "hpB"]
    let args := [x0.n, pCropDesc, pStripDesc, hp,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0]
    let Hs : List Assn :=
      [Assn.list pCropDesc D,
       Assn.list sgGP x0.Sg.graph.encode,
       Assn.list keptVP x0.keptV, Assn.list keptEP x0.keptE,
       Assn.list pcropAP x0.P_crop.encode, Assn.list pcropBP x1.P_crop.encode, F1,
       Assn.list pStripDesc [mzP, q1P, out1P, q2P, out2P, newHpP],
       Assn.list mzP x0.M_Z,
       Assn.list q1P x0.sp.Q_orig.encode,
       lhRunRectStripFam out1P x0.Sg x0.sp rPtr1, F2,
       Assn.list q2P x1.sp.Q_orig.encode,
       lhRunRectStripFam out2P x0.Sg x1.sp rPtr2, F3,
       Assn.free hp (bandStripRectSpace x0),
       Assn.free (hp + 2000 * sz0) (bandStripRectSpace x1)]
    SE w p names args (↑(bandStripRectCost x0 + bandStripRectCost x1 + 600)) Hs
      (lhRunRect stripRectP) Q := by
  dsimp only [lhRunRect]
  -- 10 reads from `pCropDesc`
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [hd4, hd5, hd10, hd11, hd12, hd15, hd35, hd41, hd45, hd46]
  -- 3 reads from `pStripDesc`
  sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hmzOut hqOut houtBuf
  rw [hmzOut, hqOut, houtBuf]
  -- Unfold family 0 strip buffer, read 4 header words, compute 4 addresses, call `stripRectP`
  sep_apply (lhRunRectStripFam_unfold out1P x0.Sg x0.sp rPtr1)
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  have hpYQ' : pYQ = out1P + 8 + x0.Sg.sites.length := hpYQ
  have hpMV' : pMV = out1P + 8 + 2 * x0.Sg.sites.length := by wr_omega
  have hpME' : pME = out1P + 8 + 2 * x0.Sg.sites.length + x0.Sg.graph.n := by wr_omega
  rw [hxqLen, hyqLen, hpYQ', hpMV', hpME', ← hYQ0]
  have hHp0Fit : hp + bandStripRectSpace x0 < 2 ^ w := by dsimp only at hHpFit; wr_omega
  sep_step from x0 with hpr0Desc hpr0Fit
  rw [hYQ0]
  sep_apply (lhRunRectStripFam_unfold out1P x0.Sg x0.sp rPtr1).symm
  -- Compute `sz0` (9 short steps) and `hpB`
  dsimp only at hHpFit
  rw [hYQ0] at hHpFit
  rw [hr1Len]
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hhpB' : hpB = hp + 2000 * (3 + 4 * x0.Sg.graph.m + 3 * x0.Sg.graph.n +
      2 * x0.P_crop.encode.length + x0.sp.XQ.length + x0.sp.YQ.length +
      x0.sp.R_st.encode.length + x0.G.n + x0.G.m + x0.n) := by
    wr_omega
  -- Load family 1 pointers from `pCropDesc` and `pStripDesc`
  sep_step; sep_step; sep_step
  simp only [hd42]
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hqOut houtBuf
  rw [hqOut, houtBuf]
  -- Unfold family 1 strip buffer, read 3 header words, compute 4 addresses, call `stripRectP`
  sep_apply (lhRunRectStripFam_unfold out2P x0.Sg x1.sp rPtr2)
  sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  have hpYQ2' : pYQ_1 = out2P + 8 + x1.Sg.sites.length := by rw [hSharedSg]; exact hpYQ_1
  have hpMV2' : pMV_1 = out2P + 8 + 2 * x1.Sg.sites.length := by rw [hSharedSg]; wr_omega
  have hpME2' : pME_1 = out2P + 8 + 2 * x1.Sg.sites.length + x1.Sg.graph.n := by
    rw [hSharedSg]; wr_omega
  rw [hxqLen, hyqLen, hpYQ2', hpMV2', hpME2', hhpB', ← hYQ1,
    ← hSharedSg, ← hSharedKV, ← hSharedKE, ← hSharedMZ]
  have hHp1Fit :
      hp + 2000 * (3 + 4 * x1.Sg.graph.m + 3 * x1.Sg.graph.n + 2 * x0.P_crop.encode.length +
        x0.sp.XQ.length + x0.sp.YQ.length + x0.sp.R_st.encode.length + x0.G.n + x0.G.m + x0.n) +
        bandStripRectSpace x1 < 2 ^ w := by
    rw [hSharedSg]; wr_omega
  have hCall1Args :
      [sgGP, keptVP, keptEP, pcropBP, mzP, q2P,
        out2P + 8, x1.sp.XQ.length,
        out2P + 8 + x1.Sg.sites.length, x1.YQd.length,
        out2P + 8 + 2 * x1.Sg.sites.length,
        out2P + 8 + 2 * x1.Sg.sites.length + x1.Sg.graph.n,
        rPtr2, x0.n, x0.G.n, x0.G.m,
        hp + 2000 * (3 + 4 * x1.Sg.graph.m + 3 * x1.Sg.graph.n + 2 * x0.P_crop.encode.length +
          x0.sp.XQ.length + x0.sp.YQ.length + x0.sp.R_st.encode.length + x0.G.n + x0.G.m + x0.n)] =
      [sgGP, keptVP, keptEP, pcropBP, mzP, q2P,
        out2P + 8, x1.sp.XQ.length,
        out2P + 8 + x1.Sg.sites.length, x1.YQd.length,
        out2P + 8 + 2 * x1.Sg.sites.length,
        out2P + 8 + 2 * x1.Sg.sites.length + x1.Sg.graph.n,
        rPtr2, x1.n, x1.G.n, x1.G.m,
        hp + 2000 * (3 + 4 * x1.Sg.graph.m + 3 * x1.Sg.graph.n + 2 * x0.P_crop.encode.length +
          x0.sp.XQ.length + x0.sp.YQ.length + x0.sp.R_st.encode.length + x0.G.n + x0.G.m + x0.n)] := by
    rw [hSharedN, hSharedG]
  sep_step from x1 with _ _ _ hpr1Desc hpr1Fit _
  rw [hSharedSg, hSharedKV, hSharedKE, hSharedMZ, hYQ1, ← hYQ0]
  sep_apply (lhRunRectStripFam_unfold out2P x0.Sg x1.sp rPtr2).symm
  sep_step
  dsimp only at hQ
  refine le_trans ?_ (hQ po po_1 _ hpr0Desc (by rw [hYQ0, ← hSharedSg]; exact hpr1Desc) hpr0Fit hpr1Fit)
  sep_entail

/-! ## Main Verification Theorem (`lhRunRect_meets`) -/

public section

/-- **Verification of `lhRunRect`:** takes the Stage 2a strip postcondition (`lhRunStripSpec`),
invokes `bandStripRect` once for each handle family `φ : Fin 2`, and delivers both
`lhRunRectTabs` records in the exact form consumed by `lhRunRefineSpec` in explicit linear time
`lhRunRectCost idx st`. -/
theorem lhRunRect_meets {w : ℕ} {p : Program} {fn stripRectP : ℕ}
    (hproc : p.procs[fn]? = some (lhRunRect stripRectP))
    (hSR : Meets w p stripRectP ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x)) :
    Meets w p fn ((lhRunRectSpec w).withCost fun x _ => lhRunRectCost x.1 x.2) := by
  sep_enter ⟨idx, st⟩ with hHypEx hCropFit hStripDescFit hMZFit hQ1Fit hOut1Fit hR1Fit
    hQ2Fit hOut2Fit hR2Fit hHpFit
  dsimp only [lhRunRectCost, lhRunRectSpace] at hHpFit ⊢
  obtain ⟨H, cc, M_CI0, rem, hst⟩ := hHypEx
  have hBF := lhRunRect_bandStripFacts cc hst
  have hBnds := lhRunRect_stripBounds cc hst
  have hBF0 := hBF 0
  have hBF1 := hBF 1
  have hSz0Le : bandStripRectSpace (lhRunRectInput idx st 0) ≤ 2000 * lhRunRectSz0 idx st := by
    have h1 := lhRunRect_sz0_ge hBF0 (hBnds.1 0)
    dsimp only [bandStripRectSpace]
    wr_omega
  -- Extract word-size bounds from `ptCrop.Fits idx w`.
  have hDescFit : ptCrop.pDesc + 52 < 2 ^ w := hCropFit.1
  have hSgGFit : ptCrop.pSgG + (letterHandleCropDet idx).ring.S_g.graph.encode.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPcropAFit : ptCrop.pPcropA + ((letterHandleCropDet idx).P_crop 0).encode.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPcropBFit : ptCrop.pPcropB + ((letterHandleCropDet idx).P_crop 1).encode.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKeptVFit : ptCrop.pKeptV + (letterHandleCropDet idx).ring.keptV.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKeptEFit : ptCrop.pKeptE + (letterHandleCropDet idx).ring.keptE.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPartFit0 :
      BandStripPartPtrs.Fits
        ⟨ptCrop.pSgG, ptCrop.pKeptV, ptCrop.pKeptE, ptCrop.pPcropA, mzOut, q1Out,
          out1Buf + 8, out1Buf + 8 + (letterHandleCropDet idx).ring.S_g.sites.length,
          out1Buf + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length,
          out1Buf + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length +
            (letterHandleCropDet idx).ring.S_g.graph.n, rPtr1⟩ (lhRunRectInput idx st 0) w := by
    have hBanks := hBnds.2 0
    have hMVl := hBF0.hMV_len
    have hMEl := hBF0.hME_len
    refine ⟨hSgGFit, hKeptVFit, hKeptEFit, hPcropAFit, hMZFit, hQ1Fit, ?_, ?_, ?_, ?_, hR1Fit⟩ <;>
      dsimp only [lhRunRectInput, LetterHandleStripOut.part] at hBanks hMVl hMEl ⊢ <;> wr_omega
  have hPartFit1 :
      BandStripPartPtrs.Fits
        ⟨ptCrop.pSgG, ptCrop.pKeptV, ptCrop.pKeptE, ptCrop.pPcropB, mzOut, q2Out,
          out2Buf + 8, out2Buf + 8 + (letterHandleCropDet idx).ring.S_g.sites.length,
          out2Buf + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length,
          out2Buf + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length +
            (letterHandleCropDet idx).ring.S_g.graph.n, rPtr2⟩ (lhRunRectInput idx st 1) w := by
    have hBanks := hBnds.2 1
    have hMVl := hBF1.hMV_len
    have hMEl := hBF1.hME_len
    refine ⟨hSgGFit, hKeptVFit, hKeptEFit, hPcropBFit, hMZFit, hQ2Fit, ?_, ?_, ?_, ?_, hR2Fit⟩ <;>
      dsimp only [lhRunRectInput, LetterHandleStripOut.part] at hBanks hMVl hMEl ⊢ <;> wr_omega
  obtain ⟨D, hDL, hD, hd4, hd5, hd10, hd11, hd12, hd15, hd35, hd41, hd42, hd45, hd46⟩ :=
    lhRunRect_cropDesc_slots idx ptCrop
  sep_apply (lhRunRect_cropTabs_split idx ptCrop)
  sep_apply (lhRunRect_hitMem_split out1Buf hp3 (letterHandleCropDet idx).ring.S_g st.st₁ rPtr1)
  sep_apply (lhRunRect_hitMem_split out2Buf newHp (letterHandleCropDet idx).ring.S_g st.st₂ rPtr2)
  sep_apply (show Assn.list ptCrop.pDesc (ptCrop.desc idx) = Assn.list ptCrop.pDesc D by
    rw [← hD])
  sep_apply (lhRunRect_free_split hp (bandStripRectSpace (lhRunRectInput idx st 0))
    (lhRunRectSz0 idx st) (bandStripRectSpace (lhRunRectInput idx st 1)) hSz0Le)
  dsimp only [lhRunRectSz0] at hSz0Le hHpFit ⊢
  refine lhRunRect_body (lhBandStripRectUnfolded_meets hSR) (lhRunRectInput idx st 0) (lhRunRectInput idx st 1)
    ptCrop.pDesc pStripDesc hp
    ptCrop.pSgG ptCrop.pKeptV ptCrop.pKeptE ptCrop.pPcropA ptCrop.pPcropB
    mzOut q1Out out1Buf q2Out out2Buf newHp rPtr1 rPtr2
    D hDL hd4 hd5 hd10 hd11 hd12 hd15 hd35 hd41 hd42 hd45 hd46
    rfl rfl rfl rfl rfl rfl rfl rfl
    hBF0 hBF1 hPartFit0 hPartFit1 hDescFit hStripDescFit hOut1Fit hOut2Fit
    hSz0Le hHpFit
    (lhRunRectCropTabsRest idx ptCrop)
    (lhRunRectHitMemRest out1Buf hp3 (letterHandleCropDet idx).ring.S_g st.st₁)
    (lhRunRectHitMemRest out2Buf newHp (letterHandleCropDet idx).ring.S_g st.st₂) _ ?_
  dsimp only
  intro pr0 pr1 regs hpr0Desc hpr1Desc hpr0Fit hpr1Fit
  have hpr1Desc' : pr1.pDesc = hp + 2000 * lhRunRectSz0 idx st := hpr1Desc
  have hpr0Fit' : pr0.Fits idx.S.graph (lhRcD idx st 0) w := hpr0Fit
  have hpr1Fit' : pr1.Fits idx.S.graph (lhRcD idx st 1) w := hpr1Fit
  have hLHS :
      Assn.list ptCrop.pDesc D *
      Assn.list ptCrop.pSgG (lhRunRectInput idx st 0).Sg.graph.encode *
      Assn.list ptCrop.pKeptV (lhRunRectInput idx st 0).keptV *
      Assn.list ptCrop.pKeptE (lhRunRectInput idx st 0).keptE *
      Assn.list ptCrop.pPcropA (lhRunRectInput idx st 0).P_crop.encode *
      Assn.list ptCrop.pPcropB (lhRunRectInput idx st 1).P_crop.encode *
      lhRunRectCropTabsRest idx ptCrop *
      Assn.list pStripDesc [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
      Assn.list mzOut (lhRunRectInput idx st 0).M_Z *
      Assn.list q1Out (lhRunRectInput idx st 0).sp.Q_orig.encode *
      lhRunRectStripFam out1Buf (lhRunRectInput idx st 0).Sg (lhRunRectInput idx st 0).sp rPtr1 *
      lhRunRectHitMemRest out1Buf hp3 (letterHandleCropDet idx).ring.S_g st.st₁ *
      Assn.list q2Out (lhRunRectInput idx st 1).sp.Q_orig.encode *
      lhRunRectStripFam out2Buf (lhRunRectInput idx st 0).Sg (lhRunRectInput idx st 1).sp rPtr2 *
      lhRunRectHitMemRest out2Buf newHp (letterHandleCropDet idx).ring.S_g st.st₂ *
      lhRunRectTabs (lhRunRectInput idx st 0).G (lhRunRectInput idx st 0).rect pr0 *
      lhRunRectTabs (lhRunRectInput idx st 1).G (lhRunRectInput idx st 1).rect pr1 * Assn.gc ≤
      lhRunCropTabs idx ptCrop *
      Assn.list pStripDesc [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
      Assn.list mzOut st.M_Z *
      Assn.list q1Out st.st₁.Q_orig.encode *
      lhRunStripHitMem out1Buf hp3 (letterHandleCropDet idx).ring.S_g st.st₁ rPtr1 *
      Assn.list q2Out st.st₂.Q_orig.encode *
      lhRunStripHitMem out2Buf newHp (letterHandleCropDet idx).ring.S_g st.st₂ rPtr2 *
      lhRunRectTabs idx.S.graph (lhRcD idx st 0) pr0 *
      lhRunRectTabs idx.S.graph (lhRcD idx st 1) pr1 * Assn.gc := by
    rw [lhRunRect_cropTabs_split idx ptCrop, ← hD,
      lhRunRect_hitMem_split out1Buf hp3 (letterHandleCropDet idx).ring.S_g st.st₁ rPtr1,
      lhRunRect_hitMem_split out2Buf newHp (letterHandleCropDet idx).ring.S_g st.st₂ rPtr2]
    dsimp only [lhRunRectInput, LetterHandleStripOut.part]
    sep_entail
  refine le_trans hLHS ?_
  dsimp only [Spec.withCost, lhRunRectSpec]
  sep_exists ptCrop, pStripDesc, mzOut, q1Out, out1Buf, q2Out, out2Buf, hp3, newHp, rPtr1, rPtr2,
    hp, pr0, pr1

end

end MinorDecomp
