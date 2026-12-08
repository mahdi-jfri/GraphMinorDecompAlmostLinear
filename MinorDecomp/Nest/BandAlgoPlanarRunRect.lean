/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoRunRect
public import MinorDecomp.Nest.BandAlgoPlanarRunRectDesc
public import MinorDecomp.Nest.BandAlgoPlanarRunRectFacts
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (b) of the Planar Lemma 10.7 Program (`lpRunRect`)

Instantiates the unified single-family Stage (b) runner `BandRunRectSingleCase`
(`BandAlgoRunRect.lean`) for the planar Lemma 10.7 pipeline (`planarRectDet`):

- `lpRunRect`: `bandRunRectSingle 25 35 39`.
- `lpRunRectSpec` and `lpRunRect_meets`: direct corollary of `BandRunRectSingleCase.meets`.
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

/-- Stage (b) wrapper procedure of the planar Lemma 10.7 program: instantiates
`bandRunRectSingle` with the planar crop-descriptor offsets `(25, 35, 39)`. -/
abbrev lpRunRect (stripRectP descPermP : ℕ) : Stmt :=
  bandRunRectSingle 25 35 39 stripRectP descPermP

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

/-- Case instance of `BandRunRectSingleCase` for the planar pipeline. -/
noncomputable def lpRunRectCase : BandRunRectSingleCase where
  Input := Lemma107PlanarInput × PlanarStripOut
  CropPtrs := LpRunCropPtrs
  OutPtrs := LpRunRectPtrs
  rectIn := fun x => lpRunRectInput x.1 x.2
  stripHyp := fun x =>
    let cr := planarCropDet x.1
    ∃ (cc : PlanarCropCert x.1) (rem : ℕ),
      PlanarStripPost (planarStripInput cc cr.Gd_crop cr.mCI0 rem) x.2
  cropDescLen := 49
  offPcrop := 25
  offSLen := 35
  offNg := 39
  pCropDesc := LpRunCropPtrs.pDesc
  pSgG := LpRunCropPtrs.pSgG
  pKeptV := LpRunCropPtrs.pKeptV
  pKeptE := LpRunCropPtrs.pKeptE
  pPcrop := LpRunCropPtrs.pPcrop
  cropDesc := fun x pt => lpRunCropDesc x.1 pt
  cropTabs := fun x pt => lpRunCropTabs x.1 pt
  cropTabsRest := fun x pt => lpRunRectCropTabsRest x.1 pt
  cropFits := fun x pt w => pt.Fits x.1 w
  outPtrsOfLh := lpRunRectPtrsOfLh
  outTabs := fun x pt => lpRunRectTabs x.1 x.2 pt
  outFits := fun x pt w => pt.Fits x.1 x.2 w
  pOutDesc := LpRunRectPtrs.pDesc
  hOutPDesc := fun _ _ => rfl
  hOffLt := by decide
  hCropDescLen := fun x _ => by
    dsimp only [lpRunCropDesc]
    generalize planarCropDet x.1 = cr
    rfl
  hCropSlots := fun x _ => by
    have hs := lpRunRect_sites_len x.1
    dsimp only [lpRunCropDesc, lpRunRectInput]
    generalize planarCropDet x.1 = cr at hs ⊢
    exact ⟨rfl, rfl, rfl, rfl, hs.symm, rfl⟩
  hCropTabsSplit := fun x pt => lpRunRect_cropTabs_split x.1 pt
  hCropFitsExtract := fun _ _ _ h =>
    ⟨h.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  hStripFacts := fun x hPostEx => by
    obtain ⟨cc, rem, hst⟩ := hPostEx
    have hF := lpRunRectStripFacts_of_post cc hst
    refine ⟨hF.toBandStripFacts, ?_, ?_⟩
    · obtain ⟨sd, _, hX, _, _, _, _, _, _⟩ := hF.strip
      obtain ⟨r, hr⟩ := sd.hX'_seg
      dsimp only [lpRunRectInput, lpRunRectStripPart]
      rw [← hX]; simpa [List.length_rotate] using hr.length_le
    · obtain ⟨sd, _, _, hY, _, _, _, _, _⟩ := hF.strip
      dsimp only [lpRunRectInput, lpRunRectStripPart]
      rw [← hY]
      rcases sd.hY'_seg with ⟨r, hr⟩ | ⟨r, hr⟩
      · simpa [List.length_rotate] using hr.length_le
      · simpa [List.length_rotate, List.length_reverse] using hr.length_le
  hOutTabsOfLh := fun x po pOut hPostEx => by
    obtain ⟨cc, rem, hst⟩ := hPostEx
    have hEq := lpRunRectEq_of_facts x.1 x.2 (lpRunRectStripFacts_of_post cc hst)
    exact lpRunRectTabs_of_lh x.1 x.2 (lpRunRectInput x.1 x.2).rect po pOut hEq
  hOutFitsOfLh := fun x po pOut w hPostEx hpoFit hpOut => by
    obtain ⟨cc, rem, hst⟩ := hPostEx
    have hF := lpRunRectStripFacts_of_post cc hst
    have hEq := lpRunRectEq_of_facts x.1 x.2 hF
    have hMasks := lpRunRect_masks_len_of_facts x.1 x.2 hF
    exact lpRunRectPtrs_fits_of_lh x.1 x.2 (lpRunRectInput x.1 x.2).rect po pOut w hEq hpoFit
      hpOut hMasks.1 hMasks.2

/-- **Verification of `lpRunRect`:** calls `bandStripRect` and `lpRunRectDescPerm` to compute
`lpRunRectTabs` (including `zMask` zero-copy) in explicit linear time `lpRunRectCost I st`. -/
theorem lpRunRect_meets {w : ℕ} {p : Program} {fn stripRectP descPermP : ℕ}
    (hproc : p.procs[fn]? = some (lpRunRect stripRectP descPermP))
    (hSR : Meets w p stripRectP ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x))
    (hDP : Meets w p descPermP ((lpRunRectDescPermSpec w).withCost fun _ _ => lpRunRectDescPermCost)) :
    Meets w p fn ((lpRunRectSpec w).withCost fun x _ => lpRunRectCost x.1 x.2) :=
  lpRunRectCase.meets hproc hSR hDP

end

end MinorDecomp
