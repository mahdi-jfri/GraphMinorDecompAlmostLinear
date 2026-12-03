/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunSpec
public import MinorDecomp.Nest.BandAlgoPlanarRunRectDesc
public import MinorDecomp.Nest.BandAlgoPlanarRunRectFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Stage (b) of the Planar Lemma 10.7 Program (`lpRunRect`)

Wraps the generic strip-to-rectangle procedure `bandStripRect` (`Nest/BandAlgoStripRectRunSpec.lean`)
for the planar Lemma 10.7 pipeline (`planarRectDet`):

- `lpRunRectSpace`, `lpRunRectCost`: exact heap space (`38 + bandStripRectSpace`) and explicit
  linear time bound (`bandStripRectCost + lpRunRectDescPermCost + 300`).
- `lpRunRect`: reads the Stage (a) restriction and Stage 2a strip pointers and lengths from
  `lpRunCropDesc` and `outBuf`, calls `bandStripRect` at `hp + 38`, permutes the 38-word descriptor
  to `hp` via `lpRunRectDescPerm`, and returns `hp`.
- `lpRunRectSpec` and `lpRunRect_meets`: consumes the Stage 2a strip postcondition
  (`PlanarStripPost`, `lpRunCropTabs`, `M_Z`, `Q_orig.encode`, `lpRunStripHitMem`), preserves those
  tables intact, and delivers `lpRunRectTabs I st ptRect` (including `zMask`, passed through
  zero-copy from `lhRunRectTabs`) with `ptRect.pDesc = hp` and `ptRect.Fits I st w`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Free heap space (words from `hp`) used by `lpRunRect`: 38 words for `lpRunRectDesc` at `hp`
followed by `bandStripRectSpace` words at `hp + 38`. -/
noncomputable def lpRunRectSpace (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  38 + bandStripRectSpace (lpRunRectInput I st)

/-- Explicit linear time bound of `lpRunRect`. -/
noncomputable def lpRunRectCost (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  bandStripRectCost (lpRunRectInput I st) + lpRunRectDescPermCost + 300

/-- Stage (b) wrapper procedure of the planar Lemma 10.7 program: reads crop/strip pointers from
`pCropDesc` and `outBuf`, calls `stripRectP` (`bandStripRect`) at `hp + 38`, permutes the 38-word
descriptor to `hp` via `descPermP` (`lpRunRectDescPerm`), and returns `hp`. -/
wram_def lpRunRect (stripRectP descPermP : ℕ)
    (n, gn, gm, pCropDesc, mzOut, qOut, outBuf, hp) {
  pSgG := mem[pCropDesc + 15]
  pKeptV := mem[pCropDesc + 18]
  pKeptE := mem[pCropDesc + 19]
  pPcrop := mem[pCropDesc + 25]
  sLen := mem[pCropDesc + 35]
  ng := mem[pCropDesc + 39]
  xqLen := mem[outBuf + 0]
  yqLen := mem[outBuf + 1]
  pR := mem[outBuf + 5]
  pXQ := outBuf + 8
  pYQd := pXQ + sLen
  pMV := pYQd + sLen
  pME := pMV + ng
  pLhDesc := stripRectP(pSgG, pKeptV, pKeptE, pPcrop, mzOut, qOut,
    pXQ, xqLen, pYQd, yqLen, pMV, pME, pR, n, gn, gm, hp + 38)
  u := descPermP(pLhDesc, hp)
  return hp
}

/-- Specification of `lpRunRect`: takes the postcondition of `lpRunStrip` (`PlanarStripPost`,
`lpRunCropTabs`, `M_Z`, `Q_orig.encode`, and `lpRunStripHitMem`), keeps those tables intact, and
produces `lpRunRectTabs I st ptRect` with its 38-word descriptor at `hp` and
`ptRect.Fits I st w`. -/
def lpRunRectSpec (w : ℕ) : Spec (Lemma107PlanarInput × PlanarStripOut) where
  pre := fun (I, st) args =>
    let cr := planarCropDet I
    ⨆ (ptCrop : LpRunCropPtrs) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (hp : ℕ),
      ⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop.pDesc, mzOut, qOut, outBuf, hp] ∧
        (∃ (cc : PlanarCropCert I) (rem : ℕ),
          PlanarStripPost (planarStripInput cc cr.Gd_crop cr.mCI0 rem) st) ∧
        ptCrop.Fits I w ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        qOut + st.Q_orig.encode.length < 2 ^ w ∧
        outBuf + 8 + 2 * cr.S_g.sites.length + cr.S_g.graph.n + cr.S_g.graph.m < 2 ^ w ∧
        rPtr + st.R_st.encode.length < 2 ^ w ∧
        hp + lpRunRectSpace I st < 2 ^ w⌝ *
      lpRunCropTabs I ptCrop *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      lpRunStripHitMem outBuf newHp cr.S_g st rPtr *
      Assn.free hp (lpRunRectSpace I st)
  post := fun (I, st) args ret =>
    let cr := planarCropDet I
    ⨆ (ptCrop : LpRunCropPtrs) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (hp : ℕ) (ptRect : LpRunRectPtrs),
      ⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop.pDesc, mzOut, qOut, outBuf, hp] ∧
        ret = hp ∧ ptRect.pDesc = hp ∧ ptRect.Fits I st w⌝ *
      lpRunCropTabs I ptCrop *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      lpRunStripHitMem outBuf newHp cr.S_g st rPtr *
      lpRunRectTabs I st ptRect

end

/-! ## Private Helpers -/

@[irreducible] private noncomputable def lpLhRectTabsTail (G : Graph) (rc : LetterCrossRectDet)
    (po : LhRunRectPtrs) : Assn :=
  let rps := rc.rectCells.map Cell.ports
  let rvs := rc.rectCells.map Cell.verts
  let res := rc.rectCells.map Cell.edges
  Assn.list po.pZl rc.Zl *
  Assn.list po.pZMask (markListMask G.n rc.Zl) *
  Assn.list po.pSelAll rc.selAll *
  Assn.list po.pRailsS (Transaction.mk rc.rails_S).encode *
  Assn.list po.pRectT0 (mapT0Table rc.M_rect.toMap) *
  Assn.list po.pRectT1 (mapT1Table rc.M_rect.toMap) *
  Assn.list po.pRectT2 (mapT2Table rc.M_rect.toMap) *
  Assn.list po.pRectLb (nodeMapLabEnc rc.M_rect) *
  Assn.list po.pRCFace (rc.rectCells.map Cell.face) *
  Assn.list po.pRCNp (rc.rectCells.map fun c => c.ports.length) *
  Assn.list po.pRCPF rps.flatten *
  Assn.list po.pRCPO (csrListOffs rps) *
  Assn.list po.pRCVF rvs.flatten *
  Assn.list po.pRCVO (csrListOffs rvs) *
  Assn.list po.pRCEF res.flatten *
  Assn.list po.pRCEO (csrListOffs res) *
  Assn.list po.pRVMask rc.rectVMask *
  Assn.list po.pREMask rc.rectEMask *
  Assn.list po.pInX rc.inX *
  Assn.list po.pInR rc.inR *
  Assn.list po.pInY rc.inY *
  Assn.list po.pInL rc.inL

private theorem lpLhRectTabs_split_desc (G : Graph) (rc : LetterCrossRectDet) (po : LhRunRectPtrs) :
    lhRunRectTabs G rc po = Assn.list po.pDesc (po.desc rc) * lpLhRectTabsTail G rc po := by
  unfold lhRunRectTabs lpLhRectTabsTail
  simp only [mul_assoc]

private theorem lpRunRect_banks_len_le {I : Lemma107PlanarInput} {st : PlanarStripOut}
    (hF : LpRunRectStripFacts I st) :
    st.XQ.length ≤ (planarCropDet I).S_g.sites.length ∧
    st.YQ.length ≤ (planarCropDet I).S_g.sites.length := by
  obtain ⟨sd, _, hX, hY, _, _, _, _, _⟩ := hF.strip
  constructor
  · obtain ⟨r, hr⟩ := sd.hX'_seg
    rw [← hX]
    simpa [List.length_rotate] using hr.length_le
  · rw [← hY]
    rcases sd.hY'_seg with ⟨r, hr⟩ | ⟨r, hr⟩
    · simpa [List.length_rotate] using hr.length_le
    · simpa [List.length_rotate, List.length_reverse] using hr.length_le

private theorem lpRunRect_list49_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
     a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43
     a44 a45 a46 a47 a48 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48]
    ∃ (_ : L.length = 49),
      L[15]'(by wr_omega) = a15 ∧ L[18]'(by wr_omega) = a18 ∧ L[19]'(by wr_omega) = a19 ∧
      L[25]'(by wr_omega) = a25 ∧ L[35]'(by wr_omega) = a35 ∧ L[39]'(by wr_omega) = a39 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lpRunRect_cropDesc_slots (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    ∃ (D : List ℕ) (_ : D.length = 49),
      D = lpRunCropDesc I pt ∧
      D[15]'(by wr_omega) = pt.pSgG ∧ D[18]'(by wr_omega) = pt.pKeptV ∧
      D[19]'(by wr_omega) = pt.pKeptE ∧ D[25]'(by wr_omega) = pt.pPcrop ∧
      D[35]'(by wr_omega) = (planarCropDet I).S_g.sites.length ∧
      D[39]'(by wr_omega) = (planarCropDet I).S_g.graph.n := by
  obtain ⟨hL, h15, h18, h19, h25, h35, h39⟩ :=
    lpRunRect_list49_slots pt.pOmG pt.pVMask pt.pEMask
      pt.pOutT0 pt.pOutT1 pt.pOutT2 pt.pOutLb
      pt.pOutFace pt.pOutNp pt.pOutPF pt.pOutPO pt.pOutVF pt.pOutVO pt.pOutEF pt.pOutEO
      pt.pSgG pt.pSgSites pt.pR0Verts
      pt.pKeptV pt.pKeptE pt.pBRay pt.pBX0 pt.pBY0 pt.pXsub pt.pYsub
      pt.pPcrop pt.pGdcrop pt.pMCI0
      (planarCropDet I).g (planarCropDet I).x0 (planarCropDet I).xLast
      (planarCropDet I).yFirst (planarCropDet I).yLast
      (planarCropDet I).outer_out (planarCropDet I).hole_out
      (planarCropDet I).Ω_g.length (planarCropDet I).M_out.F
      (planarCropDet I).outerCells.length (planarCropDet I).S_g.graph.encode.length
      (planarCropDet I).S_g.graph.n (planarCropDet I).S_g.graph.m
      (if h : I.c + 1 < I.s then (I.C ⟨I.c + 1, h⟩).verts.length else 0)
      (planarCropDet I).X_sub.length (planarCropDet I).Y_sub.length
      (planarCropDet I).P_crop.encode.length (planarCropDet I).Gd_crop.encode.length
      ((planarCropDet I).outerCells.map Cell.ports).flatten.length
      ((planarCropDet I).outerCells.map Cell.verts).flatten.length
      ((planarCropDet I).outerCells.map Cell.edges).flatten.length
  exact ⟨lpRunCropDesc I pt, hL, rfl, h15, h18, h19, h25,
    h35.trans (lpRunRect_sites_len I).symm, h39⟩

/-- Symbolic execution of `lpRunRect`'s body with `x : BandStripRectInput` and `D : List ℕ` kept
as opaque free variables so `sep_step` never unfolds `planarCropDet` or `planarRectDet`. -/
private theorem lpRunRect_body {w : ℕ} {p : Program} {stripRectP descPermP : ℕ}
    (hSR : Meets w p stripRectP ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x))
    (hDP : Meets w p descPermP ((lpRunRectDescPermSpec w).withCost fun _ _ => lpRunRectDescPermCost))
    (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (x : BandStripRectInput) (pCropDesc pSgG pKeptV pKeptE pPcrop mzOut qOut outBuf rPtr hp : ℕ)
    (D : List ℕ) (hDL : D.length = 49)
    (hd15 : D[15]'(by wr_omega) = pSgG) (hd18 : D[18]'(by wr_omega) = pKeptV)
    (hd19 : D[19]'(by wr_omega) = pKeptE) (hd25 : D[25]'(by wr_omega) = pPcrop)
    (hd35 : D[35]'(by wr_omega) = x.Sg.sites.length)
    (hd39 : D[39]'(by wr_omega) = x.Sg.graph.n)
    (hBF : BandStripFacts x)
    (hPartFit : BandStripPartPtrs.Fits
      ⟨pSgG, pKeptV, pKeptE, pPcrop, mzOut, qOut,
        outBuf + 8, outBuf + 8 + x.Sg.sites.length,
        outBuf + 8 + 2 * x.Sg.sites.length,
        outBuf + 8 + 2 * x.Sg.sites.length + x.Sg.graph.n, rPtr⟩ x w)
    (_hDescFit : pCropDesc + 49 < 2 ^ w)
    (hOutFit : outBuf + 8 + 2 * x.Sg.sites.length + x.Sg.graph.n + x.Sg.graph.m < 2 ^ w)
    (hHp38 : hp + 38 < 2 ^ w)
    (hHp38Fit : hp + 38 + bandStripRectSpace x < 2 ^ w)
    (hxG : x.G = I.S.graph)
    (hxEq : LpRunRectEq I (planarRectDet I (planarCropDet I) st) x.rect)
    (F1 F2 : Assn) (Q : Outcome → Regs → Assn)
    (hQ : ∀ (po : LhRunRectPtrs) (regs : Regs),
      po.pDesc = hp + 38 →
      po.Fits I.S.graph x.rect w →
      Assn.list pCropDesc D *
      bandStripPartTabs x
        ⟨pSgG, pKeptV, pKeptE, pPcrop, mzOut, qOut,
          outBuf + 8, outBuf + 8 + x.Sg.sites.length,
          outBuf + 8 + 2 * x.Sg.sites.length,
          outBuf + 8 + 2 * x.Sg.sites.length + x.Sg.graph.n, rPtr⟩ *
      F1 * (outBuf ↦ x.sp.XQ.length) * (outBuf + 1 ↦ x.YQd.length) * (outBuf + 5 ↦ rPtr) * F2 *
      lpRunRectTabs I st (lpRunRectPtrsOfLh hp po) * Assn.gc ≤ Q (Outcome.returned hp) regs * Assn.gc) :
    let names := ["n", "gn", "gm", "pCropDesc", "mzOut", "qOut", "outBuf", "hp",
      "pSgG", "pKeptV", "pKeptE", "pPcrop", "sLen", "ng", "xqLen", "yqLen", "pR",
      "pXQ", "pYQd", "pMV", "pME", "pLhDesc", "u"]
    let args := [x.n, x.G.n, x.G.m, pCropDesc, mzOut, qOut, outBuf, hp,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let Hs : List Assn :=
      [Assn.list pCropDesc D,
       bandStripPartTabs x
         ⟨pSgG, pKeptV, pKeptE, pPcrop, mzOut, qOut,
           outBuf + 8, outBuf + 8 + x.Sg.sites.length,
           outBuf + 8 + 2 * x.Sg.sites.length,
           outBuf + 8 + 2 * x.Sg.sites.length + x.Sg.graph.n, rPtr⟩,
       F1, (outBuf ↦ x.sp.XQ.length), (outBuf + 1 ↦ x.YQd.length), (outBuf + 5 ↦ rPtr), F2,
       Assn.free (hp + 38) (bandStripRectSpace x), Assn.free hp 38]
    SE w p names args (↑(bandStripRectCost x + lpRunRectDescPermCost + 300)) Hs
      (lpRunRect stripRectP descPermP) Q := by
  dsimp only [lpRunRect]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  simp only [hd15, hd18, hd19, hd25, hd35, hd39]
  sep_step; sep_step; sep_step; sep_step
  have hpYQd' : pYQd = outBuf + 8 + x.Sg.sites.length := hpYQd
  have hpMV' : pMV = outBuf + 8 + 2 * x.Sg.sites.length := by wr_omega
  have hpME' : pME = outBuf + 8 + 2 * x.Sg.sites.length + x.Sg.graph.n := by wr_omega
  rw [hxqLen, hyqLen, hpYQd', hpMV', hpME']
  sep_step from x with hpoDesc hpoFit
  rw [hxG] at hpoFit
  sep_apply (show lhRunRectTabs x.G x.rect po = lhRunRectTabs I.S.graph x.rect po by rw [hxG])
  sep_apply (lpLhRectTabs_split_desc I.S.graph x.rect po)
  have hpoDescFit : po.pDesc + 38 < 2 ^ w := hpoFit.1
  sep_step from (I, st, x.rect, po)
  sep_apply (lpLhRectTabs_split_desc I.S.graph x.rect po).symm
  sep_apply (lpRunRectTabs_of_lh I st x.rect po hp hxEq)
  sep_step
  refine le_trans ?_ (hQ po _ hpoDesc hpoFit)
  sep_entail

/-! ## Main Verification Theorem (`lpRunRect_meets`) -/

public section

/-- **Verification of `lpRunRect`:** takes the Stage 2a strip postcondition (`PlanarStripPost`),
calls `bandStripRect` and `lpRunRectDescPerm` to compute `lpRunRectTabs` (including `zMask`
zero-copy) in explicit linear time `lpRunRectCost I st`. -/
theorem lpRunRect_meets {w : ℕ} {p : Program} {fn stripRectP descPermP : ℕ}
    (hproc : p.procs[fn]? = some (lpRunRect stripRectP descPermP))
    (hSR : Meets w p stripRectP ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x))
    (hDP : Meets w p descPermP ((lpRunRectDescPermSpec w).withCost fun _ _ => lpRunRectDescPermCost)) :
    Meets w p fn ((lpRunRectSpec w).withCost fun x _ => lpRunRectCost x.1 x.2) := by
  sep_enter ⟨I, st⟩ with hPostEx hCropFit hMZFit hQFit hOutFit hRFit hHpFit
  dsimp only [lpRunRectCost, lpRunRectSpace] at hHpFit ⊢
  obtain ⟨cc, rem, hst⟩ := hPostEx
  have hF : LpRunRectStripFacts I st := lpRunRectStripFacts_of_post cc hst
  have hDescFit : ptCrop.pDesc + 49 < 2 ^ w := hCropFit.1
  have hSgGFit : ptCrop.pSgG + (planarCropDet I).S_g.graph.encode.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKeptVFit : ptCrop.pKeptV + (planarCropDet I).keptV.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKeptEFit : ptCrop.pKeptE + (planarCropDet I).keptE.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPcropFit : ptCrop.pPcrop + (planarCropDet I).P_crop.encode.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBF : BandStripFacts (lpRunRectInput I st) := hF.toBandStripFacts
  have hEq : LpRunRectEq I (planarRectDet I (planarCropDet I) st) (lpRunRectInput I st).rect :=
    lpRunRectEq_of_facts I st hF
  have hMasks := lpRunRect_masks_len_of_facts I st hF
  have hPartFit :
      BandStripPartPtrs.Fits
        ⟨ptCrop.pSgG, ptCrop.pKeptV, ptCrop.pKeptE, ptCrop.pPcrop, mzOut, qOut,
          outBuf + 8, outBuf + 8 + (planarCropDet I).S_g.sites.length,
          outBuf + 8 + 2 * (planarCropDet I).S_g.sites.length,
          outBuf + 8 + 2 * (planarCropDet I).S_g.sites.length +
            (planarCropDet I).S_g.graph.n, rPtr⟩ (lpRunRectInput I st) w := by
    have hBanksLe := lpRunRect_banks_len_le hF
    have hMVl := hF.hMV_len
    have hMEl := hF.hME_len
    refine ⟨hSgGFit, hKeptVFit, hKeptEFit, hPcropFit, hMZFit, hQFit, ?_, ?_, ?_, ?_, hRFit⟩ <;>
      dsimp only [lpRunRectInput, lpRunRectStripPart] <;> wr_omega
  have hHp38 : hp + 38 < 2 ^ w := by wr_omega
  have hHp38Fit : hp + 38 + bandStripRectSpace (lpRunRectInput I st) < 2 ^ w := by wr_omega
  obtain ⟨D, hDL, hD, hd15, hd18, hd19, hd25, hd35, hd39⟩ := lpRunRect_cropDesc_slots I ptCrop
  have hPartEq :
      bandStripPartTabs (lpRunRectInput I st)
        ⟨ptCrop.pSgG, ptCrop.pKeptV, ptCrop.pKeptE, ptCrop.pPcrop, mzOut, qOut,
          outBuf + 8, outBuf + 8 + (planarCropDet I).S_g.sites.length,
          outBuf + 8 + 2 * (planarCropDet I).S_g.sites.length,
          outBuf + 8 + 2 * (planarCropDet I).S_g.sites.length +
            (planarCropDet I).S_g.graph.n, rPtr⟩ =
        Assn.list ptCrop.pSgG (planarCropDet I).S_g.graph.encode *
        Assn.list ptCrop.pKeptV (planarCropDet I).keptV *
        Assn.list ptCrop.pKeptE (planarCropDet I).keptE *
        Assn.list ptCrop.pPcrop (planarCropDet I).P_crop.encode *
        Assn.list mzOut st.M_Z * Assn.list qOut st.Q_orig.encode *
        Assn.list (outBuf + 8) st.XQ *
        Assn.list (outBuf + 8 + (planarCropDet I).S_g.sites.length) st.YQ *
        Assn.list (outBuf + 8 + 2 * (planarCropDet I).S_g.sites.length) st.M_V *
        Assn.list (outBuf + 8 + 2 * (planarCropDet I).S_g.sites.length +
          (planarCropDet I).S_g.graph.n) st.M_E *
        Assn.list rPtr st.R_st.encode := rfl
  sep_apply (lpRunRect_cropTabs_split I ptCrop)
  sep_apply (lpRunRect_hitMem_split outBuf newHp (planarCropDet I).S_g st rPtr)
  sep_apply (show Assn.list ptCrop.pDesc (lpRunCropDesc I ptCrop) = Assn.list ptCrop.pDesc D by
    rw [← hD])
  sep_apply hPartEq.symm
  sep_apply (show Assn.free hp (38 + bandStripRectSpace (lpRunRectInput I st)) =
      Assn.free (hp + 38) (bandStripRectSpace (lpRunRectInput I st)) * Assn.free hp 38 by
    rw [Assn.free_add', mul_comm])
  refine lpRunRect_body hSR hDP I st (lpRunRectInput I st)
    ptCrop.pDesc ptCrop.pSgG ptCrop.pKeptV ptCrop.pKeptE ptCrop.pPcrop
    mzOut qOut outBuf rPtr hp D hDL hd15 hd18 hd19 hd25 hd35 hd39
    hBF hPartFit hDescFit hOutFit hHp38 hHp38Fit rfl hEq
    (lpRunRectCropTabsRest I ptCrop)
    (lpRunRectHitMemRest outBuf newHp (planarCropDet I).S_g st) _ ?_
  intro po regs _ hpoFit
  have hRectFit : (lpRunRectPtrsOfLh hp po).Fits I st w :=
    lpRunRectPtrs_fits_of_lh I st (lpRunRectInput I st).rect po hp w hEq hpoFit hHp38
      hMasks.1 hMasks.2
  dsimp only [Spec.withCost, lpRunRectSpec]
  sep_exists ptCrop, mzOut, qOut, outBuf, newHp, rPtr, hp, (lpRunRectPtrsOfLh hp po)
  rw [hD, lpRunRect_cropTabs_split I ptCrop,
    lpRunRect_hitMem_split outBuf newHp (planarCropDet I).S_g st rPtr]
  dsimp only [bandStripPartTabs, lpRunRectInput, lpRunRectStripPart]
  sep_entail

end

end MinorDecomp
