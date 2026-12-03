/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunSpec
public import MinorDecomp.Nest.BandAlgoLetterCrossRunRectDesc
public import MinorDecomp.Nest.BandAlgoLetterCrossRunRectFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Stage (b) of the Crosscap Lemma 10.7 Program (`lcRunRect`)

Wraps the generic strip-to-rectangle procedure `bandStripRect` (`Nest/BandAlgoStripRectRunSpec.lean`)
for the crosscap letter pipeline:

- `lcRunStripRectInput idx st`: packages the crosscap Stage (a) restriction tables and Stage 2a
  strip output (with `YQd := st.YQ.reverse`, already stored at `outBuf + 8 + sLen` by
  `stripCutsCrosscapSpec`) as a `BandStripRectInput`.
- `LcRunStripFacts.toBandStripFacts`: derives `BandStripFacts (lcRunStripRectInput idx st)` from
  `LcRunStripFacts idx st`.
- `lcRunRect`: reads the needed pointers and sizes from `lcRunCropDesc` and `outBuf`, calls
  `bandStripRect` at `hp + 38`, permutes the 38-word descriptor to `hp` via `lcRunRectDescPerm`,
  and returns `hp`.
- `lcRunRectSpec` and `lcRunRect_meets`: proves full correctness and explicit linear cost
  `lcRunRectCost idx st`, delivering `lcRunRectTabs idx st ptRect` with `ptRect.Fits idx st w`
  while preserving `lcRunCropTabs`, `M_Z`, `Q_orig.encode`, and `lcRunStripHitMem`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Package the crosscap restriction and strip output as a `BandStripRectInput`, passing
`st.YQ.reverse` as the drawing-order boundary `YQd`. -/
noncomputable def lcRunStripRectInput (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    BandStripRectInput where
  n := idx.n
  G := idx.S.graph
  Sg := (letterCrossCropDet idx).S_g
  keptV := (letterCrossCropDet idx).keptV
  keptE := (letterCrossCropDet idx).keptE
  P_crop := (letterCrossCropDet idx).P_crop
  M_Z := st.M_Z
  sp := lcRunStripPart st
  YQd := st.YQ.reverse

/-- Free heap space (words from `hp`) used by `lcRunRect`: 38 words for `lcRunRectDesc` at `hp`
followed by `bandStripRectSpace` words at `hp + 38`. -/
noncomputable def lcRunRectSpace (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  38 + bandStripRectSpace (lcRunStripRectInput idx st)

/-- Explicit linear time bound of `lcRunRect`. -/
noncomputable def lcRunRectCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  bandStripRectCost (lcRunStripRectInput idx st) + lcRunRectDescPermCost + 300

/-- Stage (b) wrapper procedure: reads crop/strip pointers from `pCropDesc` and `outBuf`, calls
`stripRectP` (`bandStripRect`) at `hp + 38`, permutes the 38-word descriptor to `hp` via
`descPermP` (`lcRunRectDescPerm`), and returns `hp`. -/
wram_def lcRunRect (stripRectP descPermP : ℕ)
    (n, gn, gm, pCropDesc, mzOut, qOut, outBuf, hp) {
  pSgG := mem[pCropDesc + 15]
  pKeptV := mem[pCropDesc + 18]
  pKeptE := mem[pCropDesc + 19]
  pPcrop := mem[pCropDesc + 24]
  sLen := mem[pCropDesc + 33]
  ng := mem[pCropDesc + 37]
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

/-- Specification of `lcRunRect`: reads `lcRunCropTabs`, `M_Z`, `Q_orig.encode`, and the unpacked
strip-hit buffer `lcRunStripHitMem`, keeps them intact, and produces `lcRunRectTabs` with its
38-word descriptor at `hp` and `ptRect.Fits idx st w`. -/
def lcRunRectSpec (w : ℕ) : Spec (Lemma107Idx × LetterCrossStripOut) where
  pre := fun (idx, st) args =>
    let cr := letterCrossCropDet idx
    ⨆ (ptCrop : LcRunCropPtrs) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (hp : ℕ),
      ⌜args = [idx.n, idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, mzOut, qOut, outBuf, hp] ∧
        LcRunStripFacts idx st ∧
        ptCrop.Fits idx w ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        qOut + st.Q_orig.encode.length < 2 ^ w ∧
        outBuf + 8 + 2 * cr.S_g.sites.length + cr.S_g.graph.n + cr.S_g.graph.m < 2 ^ w ∧
        rPtr + st.R_st.encode.length < 2 ^ w ∧
        hp + lcRunRectSpace idx st < 2 ^ w⌝ *
      lcRunCropTabs idx ptCrop *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      lcRunStripHitMem outBuf newHp cr.S_g st rPtr *
      Assn.free hp (lcRunRectSpace idx st)
  post := fun (idx, st) args ret =>
    let cr := letterCrossCropDet idx
    ⨆ (ptCrop : LcRunCropPtrs) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (hp : ℕ) (ptRect : LcRunRectPtrs),
      ⌜args = [idx.n, idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, mzOut, qOut, outBuf, hp] ∧
        ret = hp ∧ ptRect.pDesc = hp ∧ ptRect.Fits idx st w⌝ *
      lcRunCropTabs idx ptCrop *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      lcRunStripHitMem outBuf newHp cr.S_g st rPtr *
      lcRunRectTabs idx st ptRect

end

/-! ## Private Helpers -/

@[irreducible] private noncomputable def lhRectTabsTail (G : Graph) (rc : LetterCrossRectDet)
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

private theorem lhRectTabs_split_desc (G : Graph) (rc : LetterCrossRectDet) (po : LhRunRectPtrs) :
    lhRunRectTabs G rc po = Assn.list po.pDesc (po.desc rc) * lhRectTabsTail G rc po := by
  unfold lhRunRectTabs lhRectTabsTail
  simp only [mul_assoc]

private theorem lcRunStrip_banks_len_le {idx : Lemma107Idx} {st : LetterCrossStripOut}
    (hF : LcRunStripFacts idx st) :
    st.XQ.length ≤ (letterCrossCropDet idx).S_g.sites.length ∧
    st.YQ.reverse.length ≤ (letterCrossCropDet idx).S_g.sites.length := by
  obtain ⟨sd, _, hX, hY, _, _, _, _, _⟩ := hF.strip
  constructor
  · obtain ⟨r, hr⟩ := sd.hX'_seg
    rw [← hX]
    simpa [List.length_rotate] using hr.length_le
  · rw [← hY]
    rcases sd.hY'_seg with ⟨r, hr⟩ | ⟨r, hr⟩
    · simpa [List.length_rotate] using hr.length_le
    · simpa [List.length_rotate, List.length_reverse] using hr.length_le

private theorem list46_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
     a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37, a38, a39, a40, a41, a42, a43, a44, a45]
    ∃ (_ : L.length = 46),
      L[15]'(by wr_omega) = a15 ∧ L[18]'(by wr_omega) = a18 ∧ L[19]'(by wr_omega) = a19 ∧
      L[24]'(by wr_omega) = a24 ∧ L[33]'(by wr_omega) = a33 ∧ L[37]'(by wr_omega) = a37 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lcRunCropDesc_slots (idx : Lemma107Idx) (pt : LcRunCropPtrs) :
    ∃ (D : List ℕ) (_ : D.length = 46),
      D = lcRunCropDesc idx pt ∧
      D[15]'(by wr_omega) = pt.pSgG ∧ D[18]'(by wr_omega) = pt.pKeptV ∧
      D[19]'(by wr_omega) = pt.pKeptE ∧ D[24]'(by wr_omega) = pt.pPcrop ∧
      D[33]'(by wr_omega) = (letterCrossCropDet idx).S_g.sites.length ∧
      D[37]'(by wr_omega) = (letterCrossCropDet idx).S_g.graph.n := by
  obtain ⟨hL, h15, h18, h19, h24, h33, h37⟩ :=
    list46_slots pt.pOmG pt.pVMask pt.pEMask
      pt.pOutT0 pt.pOutT1 pt.pOutT2 pt.pOutLb
      pt.pOutFace pt.pOutNp pt.pOutPF pt.pOutPO pt.pOutVF pt.pOutVO pt.pOutEF pt.pOutEO
      pt.pSgG pt.pSgSites pt.pR0Verts
      pt.pKeptV pt.pKeptE pt.pBX0 pt.pBY0 pt.pXsub pt.pYsub pt.pPcrop pt.pMCI0
      (letterCrossCropDet idx).g (letterCrossCropDet idx).x0 (letterCrossCropDet idx).xLast
      (letterCrossCropDet idx).yFirst (letterCrossCropDet idx).yLast
      (letterCrossCropDet idx).outer_out (letterCrossCropDet idx).hole_out
      (letterCrossCropDet idx).Ω_g.length (letterCrossCropDet idx).M_out.F
      (letterCrossCropDet idx).outerCells.length (letterCrossCropDet idx).S_g.graph.encode.length
      (letterCrossCropDet idx).S_g.graph.n (letterCrossCropDet idx).S_g.graph.m
      (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0)
      (letterCrossCropDet idx).X_sub.length (letterCrossCropDet idx).Y_sub.length
      (letterCrossCropDet idx).P_crop.encode.length
      ((letterCrossCropDet idx).outerCells.map Cell.ports).flatten.length
      ((letterCrossCropDet idx).outerCells.map Cell.verts).flatten.length
      ((letterCrossCropDet idx).outerCells.map Cell.edges).flatten.length
  exact ⟨lcRunCropDesc idx pt, hL, rfl, h15, h18, h19, h24,
    h33.trans (lcRunCrop_sites_len idx).symm, h37⟩

/-- Symbolic execution of `lcRunRect`'s body with `x : BandStripRectInput` and `D : List ℕ` kept
as opaque free variables so `sep_step` never unfolds `letterCrossCropDet` or `letterCrossRectDet`. -/
private theorem lcRunRect_body {w : ℕ} {p : Program} {stripRectP descPermP : ℕ}
    (hSR : Meets w p stripRectP ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x))
    (hDP : Meets w p descPermP ((lcRunRectDescPermSpec w).withCost fun _ _ => lcRunRectDescPermCost))
    (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (x : BandStripRectInput) (pCropDesc pSgG pKeptV pKeptE pPcrop mzOut qOut outBuf rPtr hp : ℕ)
    (D : List ℕ) (hDL : D.length = 46)
    (hd15 : D[15]'(by wr_omega) = pSgG) (hd18 : D[18]'(by wr_omega) = pKeptV)
    (hd19 : D[19]'(by wr_omega) = pKeptE) (hd24 : D[24]'(by wr_omega) = pPcrop)
    (hd33 : D[33]'(by wr_omega) = x.Sg.sites.length)
    (hd37 : D[37]'(by wr_omega) = x.Sg.graph.n)
    (hBF : BandStripFacts x)
    (hPartFit : BandStripPartPtrs.Fits
      ⟨pSgG, pKeptV, pKeptE, pPcrop, mzOut, qOut,
        outBuf + 8, outBuf + 8 + x.Sg.sites.length,
        outBuf + 8 + 2 * x.Sg.sites.length,
        outBuf + 8 + 2 * x.Sg.sites.length + x.Sg.graph.n, rPtr⟩ x w)
    (_hDescFit : pCropDesc + 46 < 2 ^ w)
    (hOutFit : outBuf + 8 + 2 * x.Sg.sites.length + x.Sg.graph.n + x.Sg.graph.m < 2 ^ w)
    (hHp38 : hp + 38 < 2 ^ w)
    (hHp38Fit : hp + 38 + bandStripRectSpace x < 2 ^ w)
    (hxG : x.G = idx.S.graph)
    (hxRect : x.rect = letterCrossRectDet idx (letterCrossCropDet idx) st)
    (F1 F2 : Assn) (Q : Outcome → Regs → Assn)
    (hQ : ∀ (po : LhRunRectPtrs) (regs : Regs),
      po.pDesc = hp + 38 →
      po.Fits idx.S.graph (letterCrossRectDet idx (letterCrossCropDet idx) st) w →
      Assn.list pCropDesc D *
      bandStripPartTabs x
        ⟨pSgG, pKeptV, pKeptE, pPcrop, mzOut, qOut,
          outBuf + 8, outBuf + 8 + x.Sg.sites.length,
          outBuf + 8 + 2 * x.Sg.sites.length,
          outBuf + 8 + 2 * x.Sg.sites.length + x.Sg.graph.n, rPtr⟩ *
      F1 * (outBuf ↦ x.sp.XQ.length) * (outBuf + 1 ↦ x.YQd.length) * (outBuf + 5 ↦ rPtr) * F2 *
      lcRunRectTabs idx st (lcRunRectPtrsOfLh hp po) * Assn.gc ≤ Q (Outcome.returned hp) regs * Assn.gc) :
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
    SE w p names args (↑(bandStripRectCost x + lcRunRectDescPermCost + 300)) Hs
      (lcRunRect stripRectP descPermP) Q := by
  dsimp only [lcRunRect]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  simp only [hd15, hd18, hd19, hd24, hd33, hd37]
  sep_step; sep_step; sep_step; sep_step
  have hpYQd' : pYQd = outBuf + 8 + x.Sg.sites.length := hpYQd
  have hpMV' : pMV = outBuf + 8 + 2 * x.Sg.sites.length := by wr_omega
  have hpME' : pME = outBuf + 8 + 2 * x.Sg.sites.length + x.Sg.graph.n := by wr_omega
  rw [hxqLen, hyqLen, hpYQd', hpMV', hpME']
  sep_step from x with hpoDesc hpoFit
  rw [hxG, hxRect] at hpoFit
  sep_apply (show lhRunRectTabs x.G x.rect po =
      lhRunRectTabs idx.S.graph (letterCrossRectDet idx (letterCrossCropDet idx) st) po by
    rw [hxG, hxRect])
  sep_apply (lhRectTabs_split_desc idx.S.graph
    (letterCrossRectDet idx (letterCrossCropDet idx) st) po)
  have hpoDescFit : po.pDesc + 38 < 2 ^ w := hpoFit.1
  sep_step from (idx, st, po)
  sep_apply (lhRectTabs_split_desc idx.S.graph
    (letterCrossRectDet idx (letterCrossCropDet idx) st) po).symm
  sep_apply (lcRunRectTabs_of_lh idx st po hp)
  sep_step
  refine le_trans ?_ (hQ po _ hpoDesc hpoFit)
  sep_entail

public section

/-- Convert `LcRunStripFacts idx st` to `BandStripFacts (lcRunStripRectInput idx st)`. -/
theorem LcRunStripFacts.toBandStripFacts {idx : Lemma107Idx} {st : LetterCrossStripOut}
    (hF : LcRunStripFacts idx st) :
    BandStripFacts (lcRunStripRectInput idx st) where
  hn := hF.hn
  hS := hF.hS
  strip :=
    let ⟨sd, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hF.strip
    ⟨sd, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  hR := hF.hR
  hR_ord := hF.hR_ord
  hQ_len := hF.hQ_len
  hQ := hF.hQ
  hQ_miss := hF.hQ_miss
  hP_crop := hF.hP_crop
  hMZ_len := hF.hMZ_len
  hMV_len := hF.hMV_len
  hME_len := hF.hME_len
  hkeptV_len := hF.hkeptV_len
  hkeptE_len := hF.hkeptE_len
  hkeptV_lt := hF.hkeptV_lt
  hkeptE_lt := hF.hkeptE_lt

/-- The rectangle computed by `bandStripRect` on `lcRunStripRectInput idx st` equals
`letterCrossRectDet idx (letterCrossCropDet idx) st` under `LcRunStripFacts`. -/
theorem lcRunStripRectInput_rect (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hF : LcRunStripFacts idx st) :
    (lcRunStripRectInput idx st).rect = letterCrossRectDet idx (letterCrossCropDet idx) st :=
  (lcRunRectEq_of_facts idx st hF).symm

/-- **Verification of `lcRunRect`:** calls `bandStripRect` and `lcRunRectDescPerm` to compute
`lcRunRectTabs` in explicit linear time `lcRunRectCost idx st`. -/
theorem lcRunRect_meets {w : ℕ} {p : Program} {fn stripRectP descPermP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunRect stripRectP descPermP))
    (hSR : Meets w p stripRectP ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x))
    (hDP : Meets w p descPermP ((lcRunRectDescPermSpec w).withCost fun _ _ => lcRunRectDescPermCost)) :
    Meets w p fn ((lcRunRectSpec w).withCost fun x _ => lcRunRectCost x.1 x.2) := by
  sep_enter ⟨idx, st⟩ with hF hCropFit hMZFit hQFit hOutFit hRFit hHpFit
  dsimp only [lcRunRectCost, lcRunRectSpace] at hHpFit ⊢
  have hDescFit : ptCrop.pDesc + 46 < 2 ^ w := hCropFit.1
  have hSgGFit : ptCrop.pSgG + (letterCrossCropDet idx).S_g.graph.encode.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKeptVFit : ptCrop.pKeptV + (letterCrossCropDet idx).keptV.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKeptEFit : ptCrop.pKeptE + (letterCrossCropDet idx).keptE.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPcropFit : ptCrop.pPcrop + (letterCrossCropDet idx).P_crop.encode.length < 2 ^ w :=
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBF : BandStripFacts (lcRunStripRectInput idx st) := hF.toBandStripFacts
  have hRectEq : (lcRunStripRectInput idx st).rect =
      letterCrossRectDet idx (letterCrossCropDet idx) st := lcRunStripRectInput_rect idx st hF
  have hMasks := lcRunRect_masks_len_of_facts idx st hF
  have hPartFit :
      BandStripPartPtrs.Fits
        ⟨ptCrop.pSgG, ptCrop.pKeptV, ptCrop.pKeptE, ptCrop.pPcrop, mzOut, qOut,
          outBuf + 8, outBuf + 8 + (letterCrossCropDet idx).S_g.sites.length,
          outBuf + 8 + 2 * (letterCrossCropDet idx).S_g.sites.length,
          outBuf + 8 + 2 * (letterCrossCropDet idx).S_g.sites.length +
            (letterCrossCropDet idx).S_g.graph.n, rPtr⟩ (lcRunStripRectInput idx st) w := by
    have hBanksLe := lcRunStrip_banks_len_le hF
    have hMVl := hF.hMV_len
    have hMEl := hF.hME_len
    refine ⟨hSgGFit, hKeptVFit, hKeptEFit, hPcropFit, hMZFit, hQFit, ?_, ?_, ?_, ?_, hRFit⟩ <;>
      dsimp only [lcRunStripRectInput, lcRunStripPart] <;> wr_omega
  have hHp38 : hp + 38 < 2 ^ w := by wr_omega
  have hHp38Fit : hp + 38 + bandStripRectSpace (lcRunStripRectInput idx st) < 2 ^ w := by wr_omega
  obtain ⟨D, hDL, hD, hd15, hd18, hd19, hd24, hd33, hd37⟩ := lcRunCropDesc_slots idx ptCrop
  have hPartEq :
      bandStripPartTabs (lcRunStripRectInput idx st)
        ⟨ptCrop.pSgG, ptCrop.pKeptV, ptCrop.pKeptE, ptCrop.pPcrop, mzOut, qOut,
          outBuf + 8, outBuf + 8 + (letterCrossCropDet idx).S_g.sites.length,
          outBuf + 8 + 2 * (letterCrossCropDet idx).S_g.sites.length,
          outBuf + 8 + 2 * (letterCrossCropDet idx).S_g.sites.length +
            (letterCrossCropDet idx).S_g.graph.n, rPtr⟩ =
        Assn.list ptCrop.pSgG (letterCrossCropDet idx).S_g.graph.encode *
        Assn.list ptCrop.pKeptV (letterCrossCropDet idx).keptV *
        Assn.list ptCrop.pKeptE (letterCrossCropDet idx).keptE *
        Assn.list ptCrop.pPcrop (letterCrossCropDet idx).P_crop.encode *
        Assn.list mzOut st.M_Z * Assn.list qOut st.Q_orig.encode *
        Assn.list (outBuf + 8) st.XQ *
        Assn.list (outBuf + 8 + (letterCrossCropDet idx).S_g.sites.length) st.YQ.reverse *
        Assn.list (outBuf + 8 + 2 * (letterCrossCropDet idx).S_g.sites.length) st.M_V *
        Assn.list (outBuf + 8 + 2 * (letterCrossCropDet idx).S_g.sites.length +
          (letterCrossCropDet idx).S_g.graph.n) st.M_E *
        Assn.list rPtr st.R_st.encode := rfl
  sep_apply (lcRunCropTabs_split_rect idx ptCrop)
  sep_apply (lcRunStripHitMem_split outBuf newHp (letterCrossCropDet idx).S_g st rPtr)
  sep_apply (show Assn.list ptCrop.pDesc (lcRunCropDesc idx ptCrop) = Assn.list ptCrop.pDesc D by
    rw [← hD])
  sep_apply hPartEq.symm
  sep_apply (show Assn.free hp (38 + bandStripRectSpace (lcRunStripRectInput idx st)) =
      Assn.free (hp + 38) (bandStripRectSpace (lcRunStripRectInput idx st)) * Assn.free hp 38 by
    rw [Assn.free_add', mul_comm])
  refine lcRunRect_body hSR hDP idx st (lcRunStripRectInput idx st)
    ptCrop.pDesc ptCrop.pSgG ptCrop.pKeptV ptCrop.pKeptE ptCrop.pPcrop
    mzOut qOut outBuf rPtr hp D hDL hd15 hd18 hd19 hd24 hd33 hd37
    hBF hPartFit hDescFit hOutFit hHp38 hHp38Fit rfl hRectEq
    (lcRunCropTabsRestRect idx ptCrop)
    (lcRunStripHitMemRest outBuf newHp (letterCrossCropDet idx).S_g st) _ ?_
  intro po regs _ hpoFit
  have hRectFit : (lcRunRectPtrsOfLh hp po).Fits idx st w :=
    lcRunRectPtrs_fits_of_lh idx st po hp w hpoFit hHp38 hMasks.1 hMasks.2
  dsimp only [Spec.withCost, lcRunRectSpec]
  sep_exists ptCrop, mzOut, qOut, outBuf, newHp, rPtr, hp, (lcRunRectPtrsOfLh hp po)
  rw [hD, lcRunCropTabs_split_rect idx ptCrop,
    lcRunStripHitMem_split outBuf newHp (letterCrossCropDet idx).S_g st rPtr]
  dsimp only [bandStripPartTabs, lcRunStripRectInput, lcRunStripPart]
  sep_entail

end

end MinorDecomp
