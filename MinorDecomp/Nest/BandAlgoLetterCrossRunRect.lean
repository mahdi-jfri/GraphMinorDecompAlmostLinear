/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoRunRect
public import MinorDecomp.Nest.BandAlgoLetterCrossRunRectDesc
public import MinorDecomp.Nest.BandAlgoLetterCrossRunRectFacts
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (b) of the Crosscap Lemma 10.7 Program (`lcRunRect`)

Instantiates the unified single-family Stage (b) runner `BandRunRectSingleCase`
(`BandAlgoRunRect.lean`) for the crosscap letter pipeline:

- `lcRunStripRectInput idx st`: packages the crosscap Stage (a) restriction tables and Stage 2a
  strip output (with `YQd := st.YQ.reverse`) as a `BandStripRectInput`.
- `lcRunRect`: `bandRunRectSingle 24 33 37`.
- `lcRunRectSpec` and `lcRunRect_meets`: direct corollary of `BandRunRectSingleCase.meets`.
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

/-- Stage (b) wrapper procedure of the crosscap Lemma 10.7 program: instantiates
`bandRunRectSingle` with the crosscap crop-descriptor offsets `(24, 33, 37)`. -/
abbrev lcRunRect (stripRectP descPermP : ℕ) : Stmt :=
  bandRunRectSingle 24 33 37 stripRectP descPermP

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

/-- Case instance of `BandRunRectSingleCase` for the crosscap pipeline. -/
noncomputable def lcRunRectCase : BandRunRectSingleCase where
  Input := Lemma107Idx × LetterCrossStripOut
  CropPtrs := LcRunCropPtrs
  OutPtrs := LcRunRectPtrs
  rectIn := fun x => lcRunStripRectInput x.1 x.2
  stripHyp := fun x => LcRunStripFacts x.1 x.2
  cropDescLen := 46
  offPcrop := 24
  offSLen := 33
  offNg := 37
  pCropDesc := LcRunCropPtrs.pDesc
  pSgG := LcRunCropPtrs.pSgG
  pKeptV := LcRunCropPtrs.pKeptV
  pKeptE := LcRunCropPtrs.pKeptE
  pPcrop := LcRunCropPtrs.pPcrop
  cropDesc := fun x pt => lcRunCropDesc x.1 pt
  cropTabs := fun x pt => lcRunCropTabs x.1 pt
  cropTabsRest := fun x pt => lcRunCropTabsRestRect x.1 pt
  cropFits := fun x pt w => pt.Fits x.1 w
  outPtrsOfLh := lcRunRectPtrsOfLh
  outTabs := fun x pt => lcRunRectTabs x.1 x.2 pt
  outFits := fun x pt w => pt.Fits x.1 x.2 w
  pOutDesc := LcRunRectPtrs.pDesc
  hOutPDesc := fun _ _ => rfl
  hOffLt := by decide
  hCropDescLen := fun x _ => by
    dsimp only [lcRunCropDesc]
    generalize letterCrossCropDet x.1 = cr
    rfl
  hCropSlots := fun x _ => by
    have hs := lcRunCrop_sites_len x.1
    dsimp only [lcRunCropDesc, lcRunStripRectInput]
    generalize letterCrossCropDet x.1 = cr at hs ⊢
    exact ⟨rfl, rfl, rfl, rfl, hs.symm, rfl⟩
  hCropTabsSplit := fun x pt => lcRunCropTabs_split_rect x.1 pt
  hCropFitsExtract := fun _ _ _ h =>
    ⟨h.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  hStripFacts := fun x hF => by
    refine ⟨hF.toBandStripFacts, ?_, ?_⟩
    · obtain ⟨sd, _, hX, _, _, _, _, _, _⟩ := hF.strip
      obtain ⟨r, hr⟩ := sd.hX'_seg
      dsimp only [lcRunStripRectInput, lcRunStripPart]
      rw [← hX]; simpa [List.length_rotate] using hr.length_le
    · obtain ⟨sd, _, _, hY, _, _, _, _, _⟩ := hF.strip
      dsimp only [lcRunStripRectInput, lcRunStripPart]
      rw [← hY]
      rcases sd.hY'_seg with ⟨r, hr⟩ | ⟨r, hr⟩
      · simpa [List.length_rotate] using hr.length_le
      · simpa [List.length_rotate, List.length_reverse] using hr.length_le
  hOutTabsOfLh := fun x po pOut hF => by
    rw [lcRunStripRectInput_rect x.1 x.2 hF]
    exact lcRunRectTabs_of_lh x.1 x.2 po pOut
  hOutFitsOfLh := fun x po pOut w hF hpoFit hpOut => by
    rw [lcRunStripRectInput_rect x.1 x.2 hF] at hpoFit
    have hMasks := lcRunRect_masks_len_of_facts x.1 x.2 hF
    exact lcRunRectPtrs_fits_of_lh x.1 x.2 po pOut w hpoFit hpOut hMasks.1 hMasks.2

/-- **Verification of `lcRunRect`:** calls `bandStripRect` and `lcRunRectDescPerm` to compute
`lcRunRectTabs` in explicit linear time `lcRunRectCost idx st`. -/
theorem lcRunRect_meets {w : ℕ} {p : Program} {fn stripRectP descPermP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunRect stripRectP descPermP))
    (hSR : Meets w p stripRectP ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x))
    (hDP : Meets w p descPermP ((lcRunRectDescPermSpec w).withCost fun _ _ => lcRunRectDescPermCost)) :
    Meets w p fn ((lcRunRectSpec w).withCost fun x _ => lcRunRectCost x.1 x.2) :=
  lcRunRectCase.meets hproc hSR hDP

end

end MinorDecomp
