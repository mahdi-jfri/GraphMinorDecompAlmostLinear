/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunSpec
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Stage (b) Strip-to-Rectangle Runner (`BandAlgoRunRect`)

Unifies the Stage (b) (`RunRect`) wrapper layer across all three Lemma 10.7 cases (crosscap,
planar, and handle) on top of `bandStripRect` (`BandAlgoStripRectRunSpec.lean`):

- **Unified strip-hit memory (`bandStripHitMem`, `bandStripHitActive`, `bandStripHitMemRest`):**
  one layout and splitting lemma for the unpacked `flatBlockHitOut` buffer, parameterized by the
  drawing-order boundary `YQd` (`st.YQ.reverse` for crosscap, `st.YQ` for planar, `sp.YQ` for
  handle).
- **Unified `bandStripPartTabs` packing (`bandRunRectPartPtrs`, `bandRunRectPartPtrs_fits`,
  `bandStripPartTabs_of_active`):** packs the 6 caller tables and 5 strip-hit arrays into the
  single opaque `bandStripPartTabs` atom expected by `bandStripRectSpec`, avoiding spec unfolding
  and repeated 11-way pointer-fit proofs.
- **Unified 38-word descriptor permutation (`bandRectDescPerm`, `bandRectDescPermSpec`,
  `bandRectDescPerm_meets`):** one `O(1)` procedure and proof permuting `LhRunRectPtrs.desc` into
  the crosscap/planar descriptor layout, plus `bandLhRectTabs_split_desc`.
- **Parameterized Stage (b) runners (`BandRunRectSingleCase` / `bandRunRectSingle` for the
  one-family crosscap and planar cases; `BandRunRectPairCase` / `bandRunRectPair` for the
  two-family handle case):** each family instantiates a small structure of descriptor offsets,
  table splits, and strip-fact bridges and obtains its `*_meets` theorem directly without any
  per-case symbolic execution.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Unified Strip-Hit Memory and `bandStripPartTabs` Bridge -/

/-- Unpacked memory footprint of `flatBlockHitOut` for one strip family, parameterized by the
drawing-order boundary `YQd` stored at `outBuf + 8 + sLen`. -/
def bandStripHitMem (outBuf newHp : ℕ) (S : Society)
    (XQ YQd M_V M_E : List ℕ) (R_st : Rendition) (rPtr : ℕ) : Assn :=
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let origV := subOrigV n (markPred M_V)
  let origE := maskOrigE S.graph M_E
  (outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQd.length) *
  (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 5 ↦ rPtr) * (outBuf + 6 ↦ R_st.encode.length) * (outBuf + 7 ↦ newHp) *
  Assn.list (outBuf + 8) XQ * Assn.block (outBuf + 8 + XQ.length) (sLen - XQ.length) *
  Assn.list (outBuf + 8 + sLen) YQd *
  Assn.block (outBuf + 8 + sLen + YQd.length) (sLen - YQd.length) *
  Assn.list (outBuf + 8 + 2 * sLen) M_V *
  Assn.list (outBuf + 8 + 2 * sLen + n) M_E *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
  Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
  Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length) *
  Assn.list rPtr R_st.encode

/-- The three header cells and five strip arrays of `bandStripHitMem` read by `bandStripRect`. -/
def bandStripHitActive (outBuf : ℕ) (S : Society)
    (XQ YQd M_V M_E : List ℕ) (R_st : Rendition) (rPtr : ℕ) : Assn :=
  let n := S.graph.n
  let sLen := S.sites.length
  (outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQd.length) * (outBuf + 5 ↦ rPtr) *
  Assn.list (outBuf + 8) XQ *
  Assn.list (outBuf + 8 + sLen) YQd *
  Assn.list (outBuf + 8 + 2 * sLen) M_V *
  Assn.list (outBuf + 8 + 2 * sLen + n) M_E *
  Assn.list rPtr R_st.encode

/-- Remainder of `bandStripHitMemRest` after exposing `(outBuf + 6 ↦ R_st.encode.length)`. -/
def bandStripHitMemRestNoRLen (outBuf newHp : ℕ) (S : Society)
    (XQ YQd M_V M_E : List ℕ) : Assn :=
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let origV := subOrigV n (markPred M_V)
  let origE := maskOrigE S.graph M_E
  (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 7 ↦ newHp) *
  Assn.block (outBuf + 8 + XQ.length) (sLen - XQ.length) *
  Assn.block (outBuf + 8 + sLen + YQd.length) (sLen - YQd.length) *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
  Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
  Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length)

/-- Opaque remainder of `bandStripHitMem` untouched by `bandStripRect`. -/
def bandStripHitMemRest (outBuf newHp : ℕ) (S : Society)
    (XQ YQd M_V M_E : List ℕ) (R_st : Rendition) : Assn :=
  (outBuf + 6 ↦ R_st.encode.length) *
  bandStripHitMemRestNoRLen outBuf newHp S XQ YQd M_V M_E

/-- Split `bandStripHitMem` into `bandStripHitActive` and `bandStripHitMemRest`. -/
theorem bandStripHitMem_split (outBuf newHp : ℕ) (S : Society)
    (XQ YQd M_V M_E : List ℕ) (R_st : Rendition) (rPtr : ℕ) :
    bandStripHitMem outBuf newHp S XQ YQd M_V M_E R_st rPtr =
      bandStripHitActive outBuf S XQ YQd M_V M_E R_st rPtr *
      bandStripHitMemRest outBuf newHp S XQ YQd M_V M_E R_st := by
  apply le_antisymm <;>
    (dsimp only [bandStripHitMem, bandStripHitActive, bandStripHitMemRest,
      bandStripHitMemRestNoRLen]; sep_entail)

/-- Expose `(outBuf + 6 ↦ R_st.encode.length)` from `bandStripHitMemRest`. -/
theorem bandStripHitMemRest_split_rLen (outBuf newHp : ℕ) (S : Society)
    (XQ YQd M_V M_E : List ℕ) (R_st : Rendition) :
    bandStripHitMemRest outBuf newHp S XQ YQd M_V M_E R_st =
      (outBuf + 6 ↦ R_st.encode.length) *
      bandStripHitMemRestNoRLen outBuf newHp S XQ YQd M_V M_E := rfl

/-- `BandStripPartPtrs` layout for a strip-hit buffer at `outBuf` with society `Sg`. -/
def bandRunRectPartPtrs (pSgG pKeptV pKeptE pPcrop pMZ pQOrig outBuf rPtr : ℕ)
    (Sg : Society) : BandStripPartPtrs where
  pSgG := pSgG
  pKeptV := pKeptV
  pKeptE := pKeptE
  pPcrop := pPcrop
  pMZ := pMZ
  pQOrig := pQOrig
  pXQ := outBuf + 8
  pYQd := outBuf + 8 + Sg.sites.length
  pMV := outBuf + 8 + 2 * Sg.sites.length
  pME := outBuf + 8 + 2 * Sg.sites.length + Sg.graph.n
  pR := rPtr

/-- Word-size fit for `bandRunRectPartPtrs`, shared across all three Lemma 10.7 cases. -/
theorem bandRunRectPartPtrs_fits {x : BandStripRectInput} {w : ℕ}
    {pSgG pKeptV pKeptE pPcrop pMZ pQOrig outBuf rPtr : ℕ}
    (hBF : BandStripFacts x)
    (hXle : x.sp.XQ.length ≤ x.Sg.sites.length)
    (hYle : x.YQd.length ≤ x.Sg.sites.length)
    (hSgG : pSgG + x.Sg.graph.encode.length < 2 ^ w)
    (hKV : pKeptV + x.keptV.length < 2 ^ w)
    (hKE : pKeptE + x.keptE.length < 2 ^ w)
    (hPc : pPcrop + x.P_crop.encode.length < 2 ^ w)
    (hMZ : pMZ + x.M_Z.length < 2 ^ w)
    (hQ : pQOrig + x.sp.Q_orig.encode.length < 2 ^ w)
    (hOut : outBuf + 8 + 2 * x.Sg.sites.length + x.Sg.graph.n + x.Sg.graph.m < 2 ^ w)
    (hR : rPtr + x.sp.R_st.encode.length < 2 ^ w) :
    (bandRunRectPartPtrs pSgG pKeptV pKeptE pPcrop pMZ pQOrig outBuf rPtr x.Sg).Fits x w := by
  have hMV := hBF.hMV_len
  have hME := hBF.hME_len
  refine ⟨hSgG, hKV, hKE, hPc, hMZ, hQ, ?_, ?_, ?_, ?_, hR⟩ <;>
    dsimp only [bandRunRectPartPtrs] <;> wr_omega

/-- Pack the 6 caller tables and `bandStripHitActive` into the 3 header cells plus the single
opaque `bandStripPartTabs` atom expected by `bandStripRectSpec`. -/
theorem bandStripPartTabs_of_active (x : BandStripRectInput)
    (pSgG pKeptV pKeptE pPcrop pMZ pQOrig outBuf rPtr : ℕ) :
    Assn.list pSgG x.Sg.graph.encode *
    Assn.list pKeptV x.keptV * Assn.list pKeptE x.keptE *
    Assn.list pPcrop x.P_crop.encode * Assn.list pMZ x.M_Z *
    Assn.list pQOrig x.sp.Q_orig.encode *
    bandStripHitActive outBuf x.Sg x.sp.XQ x.YQd x.sp.M_V x.sp.M_E x.sp.R_st rPtr =
      (outBuf ↦ x.sp.XQ.length) * (outBuf + 1 ↦ x.YQd.length) * (outBuf + 5 ↦ rPtr) *
      bandStripPartTabs x
        (bandRunRectPartPtrs pSgG pKeptV pKeptE pPcrop pMZ pQOrig outBuf rPtr x.Sg) := by
  apply le_antisymm <;>
    (dsimp only [bandStripHitActive, bandStripPartTabs, bandRunRectPartPtrs]; sep_entail)

/-- Graph encoding length identity `G.encode.length = 2 + 2 * G.m`. -/
theorem bandGraph_encode_length (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  unfold Graph.encode Graph.m encPairs
  simp only [List.length_cons]
  have hf : (G.edges.flatMap fun p => [p.1, p.2]).length = 2 * G.edges.length := by
    induction G.edges with
    | nil => simp
    | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; wr_omega
  rw [hf]; wr_omega

/-! ## 2. Unified 38-Word Descriptor Permutation and `lhRunRectTabs` Splitting -/

/-- The 22 data tables of `lhRunRectTabs` without the 38-word descriptor at `po.pDesc`. -/
@[irreducible] noncomputable def bandLhRectTabsTail (G : Graph) (rc : LetterCrossRectDet)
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

/-- Split `lhRunRectTabs` into its 38-word descriptor and `bandLhRectTabsTail`. -/
theorem bandLhRectTabs_split_desc (G : Graph) (rc : LetterCrossRectDet) (po : LhRunRectPtrs) :
    lhRunRectTabs G rc po = Assn.list po.pDesc (po.desc rc) * bandLhRectTabsTail G rc po := by
  unfold lhRunRectTabs bandLhRectTabsTail
  simp only [mul_assoc]

/-- Block permutation mapping the 38-word `LhRunRectPtrs.desc` layout (`[0..4], [5..12], [13..15],
[16..37]`) into the crosscap/planar descriptor layout (`[16..37], [0..4], [13..15], [5..12]`). -/
def bandRectDescPermList (S : List ℕ) : List ℕ :=
  (S.drop 16).take 22 ++ (S.drop 0).take 5 ++ (S.drop 13).take 3 ++ (S.drop 5).take 8

/-- Permute any 38-word `LhRunRectPtrs.desc` at `pLhDesc` into the crosscap/planar layout at
`pOutDesc` using four contiguous `layerCopyOff` calls (`O(1)` time). -/
wram_def bandRectDescPerm (copyOff : ℕ) (pLhDesc, pOutDesc) {
  r := copyOff(pLhDesc, 16, pOutDesc, 0, 22)
  r := copyOff(pLhDesc, 0, pOutDesc, 22, 5)
  r := copyOff(pLhDesc, 13, pOutDesc, 27, 3)
  r := copyOff(pLhDesc, 5, pOutDesc, 30, 8)
  return 0
}

/-- Constant time bound of `bandRectDescPerm`. -/
abbrev bandRectDescPermCost : ℕ := 2000

/-- Specification of `bandRectDescPerm`: reads any 38-word list `S` at `pLhDesc` and writes
`bandRectDescPermList S` into 38 free words at `pOutDesc`. -/
def bandRectDescPermSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun S args =>
    ⨆ (pLhDesc : ℕ) (pOutDesc : ℕ),
      ⌜args = [pLhDesc, pOutDesc] ∧ S.length = 38 ∧
        pLhDesc + 38 < 2 ^ w ∧ pOutDesc + 38 < 2 ^ w⌝ *
      Assn.list pLhDesc S * Assn.free pOutDesc 38
  post := fun S args ret =>
    ⨆ (pLhDesc : ℕ) (pOutDesc : ℕ),
      ⌜args = [pLhDesc, pOutDesc] ∧ ret = 0⌝ *
      Assn.list pLhDesc S * Assn.list pOutDesc (bandRectDescPermList S)

private theorem bandRectDescPerm_list_eq {S : List ℕ} (hSL : S.length = 38) :
    let d0 := List.replicate 38 0
    let d1 := d0.take 0 ++ (S.drop 16).take 22 ++ d0.drop (0 + 22)
    let d2 := d1.take 22 ++ (S.drop 0).take 5 ++ d1.drop (22 + 5)
    let d3 := d2.take 27 ++ (S.drop 13).take 3 ++ d2.drop (27 + 3)
    let d4 := d3.take 30 ++ (S.drop 5).take 8 ++ d3.drop (30 + 8)
    d4 = bandRectDescPermList S := by
  intro d0 d1 d2 d3 d4
  have h1 : ((S.drop 16).take 22).length = 22 := by simp [hSL]
  have h2 : ((S.drop 0).take 5).length = 5 := by simp [hSL]
  have h3 : ((S.drop 13).take 3).length = 3 := by simp [hSL]
  have hd1 : d1 = (S.drop 16).take 22 ++ List.replicate 16 0 := by
    simp [d1, d0]
  have hd2 : d2 = (S.drop 16).take 22 ++ (S.drop 0).take 5 ++ List.replicate 11 0 := by
    simp [d2, hd1, List.drop_append, h1, List.append_assoc]
  have hd3 : d3 = (S.drop 16).take 22 ++ (S.drop 0).take 5 ++ (S.drop 13).take 3 ++
      List.replicate 8 0 := by
    simp [d3, hd2, List.take_append, List.drop_append, List.take_take, List.drop_take,
      h1, hSL, List.append_assoc]
  have hd4 : d4 = (S.drop 16).take 22 ++ (S.drop 0).take 5 ++ (S.drop 13).take 3 ++
      (S.drop 5).take 8 := by
    simp [d4, hd3, List.take_append, List.drop_append, List.take_take, List.drop_take,
      h1, h3, hSL, List.append_assoc]
  exact hd4

/-- **Verification of `bandRectDescPerm`:** permutes any 38-word list into `bandRectDescPermList S`
in constant time `2000`. -/
theorem bandRectDescPerm_meets {w : ℕ} {p : Program} {fn copyOff : ℕ}
    (hp : p.procs[fn]? = some (bandRectDescPerm copyOff))
    (hCopy : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((bandRectDescPermSpec w).withCost fun _ _ => bandRectDescPermCost) := by
  sep_enter S with hSL hpLh hpOut
  dsimp only [bandRectDescPermCost]
  let d0 : List ℕ := List.replicate 38 0
  let d1 : List ℕ := d0.take 0 ++ (S.drop 16).take 22 ++ d0.drop (0 + 22)
  let d2 : List ℕ := d1.take 22 ++ (S.drop 0).take 5 ++ d1.drop (22 + 5)
  let d3 : List ℕ := d2.take 27 ++ (S.drop 13).take 3 ++ d2.drop (27 + 3)
  let d4 : List ℕ := d3.take 30 ++ (S.drop 5).take 8 ++ d3.drop (30 + 8)
  have hd0L : d0.length = 38 := rfl
  have hd1L : d1.length = 38 := by simp [d1, d0, hSL]
  have hd2L : d2.length = 38 := by simp [d2, hd1L, hSL]
  have hd3L : d3.length = 38 := by simp [d3, hd2L, hSL]
  have hFinal : d4 = bandRectDescPermList S := bandRectDescPerm_list_eq hSL
  sep_apply (show Assn.free pOutDesc 38 = Assn.list pOutDesc d0 from rfl)
  sep_step from (S, 16, 22, d0, 0)
  sep_step from (S, 0, 5, d1, 22)
  sep_step from (S, 13, 3, d2, 27)
  sep_step from (S, 5, 8, d3, 30)
  rw [show d3.take 30 ++ (S.drop 5).take 8 ++ d3.drop (30 + 8) = d4 from rfl, hFinal]
  sep_run

/-! ## 3. Parameterized Single-Family Stage (b) Runner (Crosscap and Planar) -/

/-- Unified Stage (b) wrapper for single-family bands (crosscap with offsets `(24, 33, 37)` and
planar with offsets `(25, 35, 39)`): reads crop/strip pointers, invokes `stripRectP` at `hp + 38`,
permutes the 38-word descriptor to `hp` via `descPermP`, and returns `hp`. -/
wram_def bandRunRectSingle (offPcrop offSLen offNg stripRectP descPermP : ℕ)
    (n, gn, gm, pCropDesc, mzOut, qOut, outBuf, hp) {
  pSgG := mem[pCropDesc + 15]
  pKeptV := mem[pCropDesc + 18]
  pKeptE := mem[pCropDesc + 19]
  pPcrop := mem[pCropDesc + offPcrop]
  sLen := mem[pCropDesc + offSLen]
  ng := mem[pCropDesc + offNg]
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

set_option genInjectivity false in
/-- Case-parameter structure for a single-family Stage (b) band (`lcRunRect` or `lpRunRect`). -/
structure BandRunRectSingleCase where
  Input : Type
  CropPtrs : Type
  OutPtrs : Type
  rectIn : Input → BandStripRectInput
  stripHyp : Input → Prop
  cropDescLen : ℕ
  offPcrop : ℕ
  offSLen : ℕ
  offNg : ℕ
  pCropDesc : CropPtrs → ℕ
  pSgG : CropPtrs → ℕ
  pKeptV : CropPtrs → ℕ
  pKeptE : CropPtrs → ℕ
  pPcrop : CropPtrs → ℕ
  cropDesc : Input → CropPtrs → List ℕ
  cropTabs : Input → CropPtrs → Assn
  cropTabsRest : Input → CropPtrs → Assn
  cropFits : Input → CropPtrs → ℕ → Prop
  outPtrsOfLh : ℕ → LhRunRectPtrs → OutPtrs
  outTabs : Input → OutPtrs → Assn
  outFits : Input → OutPtrs → ℕ → Prop
  pOutDesc : OutPtrs → ℕ
  hOutPDesc : ∀ pOut po, pOutDesc (outPtrsOfLh pOut po) = pOut
  hOffLt : 19 < cropDescLen ∧ offPcrop < cropDescLen ∧ offSLen < cropDescLen ∧ offNg < cropDescLen
  hCropDescLen : ∀ x pt, (cropDesc x pt).length = cropDescLen
  hCropSlots : ∀ x pt,
    (cropDesc x pt).getD 15 0 = pSgG pt ∧
    (cropDesc x pt).getD 18 0 = pKeptV pt ∧
    (cropDesc x pt).getD 19 0 = pKeptE pt ∧
    (cropDesc x pt).getD offPcrop 0 = pPcrop pt ∧
    (cropDesc x pt).getD offSLen 0 = (rectIn x).Sg.sites.length ∧
    (cropDesc x pt).getD offNg 0 = (rectIn x).Sg.graph.n
  hCropTabsSplit : ∀ x pt,
    cropTabs x pt =
      Assn.list (pCropDesc pt) (cropDesc x pt) *
      Assn.list (pSgG pt) (rectIn x).Sg.graph.encode *
      Assn.list (pKeptV pt) (rectIn x).keptV *
      Assn.list (pKeptE pt) (rectIn x).keptE *
      Assn.list (pPcrop pt) (rectIn x).P_crop.encode *
      cropTabsRest x pt
  hCropFitsExtract : ∀ x pt w, cropFits x pt w →
    pCropDesc pt + cropDescLen < 2 ^ w ∧
    pSgG pt + (rectIn x).Sg.graph.encode.length < 2 ^ w ∧
    pKeptV pt + (rectIn x).keptV.length < 2 ^ w ∧
    pKeptE pt + (rectIn x).keptE.length < 2 ^ w ∧
    pPcrop pt + (rectIn x).P_crop.encode.length < 2 ^ w
  hStripFacts : ∀ x, stripHyp x →
    BandStripFacts (rectIn x) ∧
    (rectIn x).sp.XQ.length ≤ (rectIn x).Sg.sites.length ∧
    (rectIn x).YQd.length ≤ (rectIn x).Sg.sites.length
  hOutTabsOfLh : ∀ x po pOut, stripHyp x →
    Assn.list pOut (bandRectDescPermList (po.desc (rectIn x).rect)) *
      lhRunRectTabs (rectIn x).G (rectIn x).rect po ≤
    outTabs x (outPtrsOfLh pOut po) * Assn.gc
  hOutFitsOfLh : ∀ x po pOut w,
    stripHyp x → po.Fits (rectIn x).G (rectIn x).rect w → pOut + 38 < 2 ^ w →
    outFits x (outPtrsOfLh pOut po) w

/-- Unified Stage (b) specification for any single-family case `C`. -/
def BandRunRectSingleCase.spec (C : BandRunRectSingleCase) (w : ℕ) : Spec C.Input where
  pre := fun x args =>
    let rx := C.rectIn x
    ⨆ (ptCrop : C.CropPtrs) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (hp : ℕ),
      ⌜args = [rx.n, rx.G.n, rx.G.m, C.pCropDesc ptCrop, mzOut, qOut, outBuf, hp] ∧
        C.stripHyp x ∧
        C.cropFits x ptCrop w ∧
        mzOut + rx.M_Z.length < 2 ^ w ∧
        qOut + rx.sp.Q_orig.encode.length < 2 ^ w ∧
        outBuf + 8 + 2 * rx.Sg.sites.length + rx.Sg.graph.n + rx.Sg.graph.m < 2 ^ w ∧
        rPtr + rx.sp.R_st.encode.length < 2 ^ w ∧
        hp + (38 + bandStripRectSpace rx) < 2 ^ w⌝ *
      C.cropTabs x ptCrop *
      Assn.list mzOut rx.M_Z *
      Assn.list qOut rx.sp.Q_orig.encode *
      bandStripHitMem outBuf newHp rx.Sg rx.sp.XQ rx.YQd rx.sp.M_V rx.sp.M_E rx.sp.R_st rPtr *
      Assn.free hp (38 + bandStripRectSpace rx)
  post := fun x args ret =>
    let rx := C.rectIn x
    ⨆ (ptCrop : C.CropPtrs) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (hp : ℕ) (ptRect : C.OutPtrs),
      ⌜args = [rx.n, rx.G.n, rx.G.m, C.pCropDesc ptCrop, mzOut, qOut, outBuf, hp] ∧
        ret = hp ∧ C.pOutDesc ptRect = hp ∧ C.outFits x ptRect w⌝ *
      C.cropTabs x ptCrop *
      Assn.list mzOut rx.M_Z *
      Assn.list qOut rx.sp.Q_orig.encode *
      bandStripHitMem outBuf newHp rx.Sg rx.sp.XQ rx.YQd rx.sp.M_V rx.sp.M_E rx.sp.R_st rPtr *
      C.outTabs x ptRect

/-- **Unified verification of `bandRunRectSingle`:** discharges Stage (b) for any single-family
case `C : BandRunRectSingleCase` (crosscap or planar) in explicit linear time. -/
theorem BandRunRectSingleCase.meets (C : BandRunRectSingleCase)
    {w : ℕ} {p : Program} {fn stripRectP descPermP : ℕ}
    (hproc : p.procs[fn]? =
      some (bandRunRectSingle C.offPcrop C.offSLen C.offNg stripRectP descPermP))
    (hSR : Meets w p stripRectP ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x))
    (hDP : Meets w p descPermP ((bandRectDescPermSpec w).withCost fun _ _ => bandRectDescPermCost)) :
    Meets w p fn ((C.spec w).withCost fun x _ =>
      bandStripRectCost (C.rectIn x) + bandRectDescPermCost + 300) := by
  sep_enter x with hHyp hCropFit hMZFit hQFit hOutFit hRFit hHpFit
  obtain ⟨hBF, hXle, hYle⟩ := C.hStripFacts x hHyp
  obtain ⟨hDescFit, hSgGFit, hKVFit, hKEFit, hPcFit⟩ := C.hCropFitsExtract x ptCrop w hCropFit
  have hPartFit := bandRunRectPartPtrs_fits hBF hXle hYle
    hSgGFit hKVFit hKEFit hPcFit hMZFit hQFit hOutFit hRFit
  have hOffLt := C.hOffLt
  have hDL := C.hCropDescLen x ptCrop
  obtain ⟨h15, h18, h19, hPc, hSL, hNg⟩ := C.hCropSlots x ptCrop
  have hHp38 : hp + 38 < 2 ^ w := by wr_omega
  have hHpRect : hp + 38 + bandStripRectSpace (C.rectIn x) < 2 ^ w := by wr_omega
  sep_apply (C.hCropTabsSplit x ptCrop)
  sep_apply (bandStripHitMem_split outBuf newHp (C.rectIn x).Sg (C.rectIn x).sp.XQ
    (C.rectIn x).YQd (C.rectIn x).sp.M_V (C.rectIn x).sp.M_E (C.rectIn x).sp.R_st rPtr)
  sep_apply (bandStripPartTabs_of_active (C.rectIn x)
    (C.pSgG ptCrop) (C.pKeptV ptCrop) (C.pKeptE ptCrop) (C.pPcrop ptCrop)
    mzOut qOut outBuf rPtr)
  sep_apply (show Assn.free hp (38 + bandStripRectSpace (C.rectIn x)) =
      Assn.free (hp + 38) (bandStripRectSpace (C.rectIn x)) * Assn.free hp 38 by
    rw [Assn.free_add']; ac_rfl)
  -- Execute `bandRunRectSingle` with `C` opaque.
  rw [List.getD_eq_getElem _ _ (by wr_omega)] at h15 h18 h19 hPc hSL hNg
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [h15, h18, h19, hPc, hSL, hNg] at *
  rw [hpSgG, hpKeptV, hpKeptE, hpPcrop, hsLen, hng]
  sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  have hpYQd' : pYQd = outBuf + 8 + (C.rectIn x).Sg.sites.length := hpYQd
  have hpMV' : pMV = outBuf + 8 + 2 * (C.rectIn x).Sg.sites.length := by wr_omega
  have hpME' : pME = outBuf + 8 + 2 * (C.rectIn x).Sg.sites.length + (C.rectIn x).Sg.graph.n := by
    wr_omega
  rw [hxqLen, hyqLen, hpYQd', hpMV', hpME']
  sep_step from (C.rectIn x) with hpoDesc hpoFit
  sep_apply (bandLhRectTabs_split_desc (C.rectIn x).G (C.rectIn x).rect po)
  have hpoDescFit : po.pDesc + 38 < 2 ^ w := hpoFit.1
  have hpoDL : (po.desc (C.rectIn x).rect).length = 38 := rfl
  sep_step from (po.desc (C.rectIn x).rect)
  sep_apply (bandLhRectTabs_split_desc (C.rectIn x).G (C.rectIn x).rect po).symm
  sep_apply (C.hOutTabsOfLh x po hp hHyp)
  sep_apply (bandStripPartTabs_of_active (C.rectIn x)
    (C.pSgG ptCrop) (C.pKeptV ptCrop) (C.pKeptE ptCrop) (C.pPcrop ptCrop)
    mzOut qOut outBuf rPtr).symm
  sep_apply (bandStripHitMem_split outBuf newHp (C.rectIn x).Sg (C.rectIn x).sp.XQ
    (C.rectIn x).YQd (C.rectIn x).sp.M_V (C.rectIn x).sp.M_E (C.rectIn x).sp.R_st rPtr).symm
  sep_apply (C.hCropTabsSplit x ptCrop).symm
  have hOutFit' : C.outFits x (C.outPtrsOfLh hp po) w :=
    C.hOutFitsOfLh x po hp w hHyp hpoFit hHp38
  have hOutPDesc' : C.pOutDesc (C.outPtrsOfLh hp po) = hp := C.hOutPDesc hp po
  sep_step

/-! ## 4. Parameterized Two-Family Stage (b) Runner (Handle) -/

/-- Upper bound `sz0` on `bandStripRectSize x0` using `x0.P_crop.encode.length` in place of
`x0.sp.Q_orig.encode.length`, computable from the crop descriptor and family-0 strip header. -/
def bandRunRectPairSz0 (x0 : BandStripRectInput) : ℕ :=
  3 + 4 * x0.Sg.graph.m + 3 * x0.Sg.graph.n + 2 * x0.P_crop.encode.length +
    x0.sp.XQ.length + x0.YQd.length + x0.sp.R_st.encode.length +
    x0.G.n + x0.G.m + x0.n

/-- `bandRunRectPairSz0 x0` upper-bounds `bandStripRectSize x0` whenever `Q_orig` is at most as
long as `P_crop` and `keptV`/`keptE` have the sizes of `Sg`. -/
theorem bandRunRectPairSz0_ge {x0 : BandStripRectInput}
    (hBF : BandStripFacts x0)
    (hKV : x0.keptV.length = x0.Sg.graph.n)
    (hKE : x0.keptE.length = x0.Sg.graph.m)
    (hQle : x0.sp.Q_orig.encode.length ≤ x0.P_crop.encode.length) :
    bandStripRectSize x0 ≤ bandRunRectPairSz0 x0 := by
  have hGe := bandGraph_encode_length x0.Sg.graph
  have hMZ := hBF.hMZ_len
  have hMV := hBF.hMV_len
  have hME := hBF.hME_len
  dsimp only [bandStripRectSize, bandRunRectPairSz0]
  wr_omega

/-- Free-buffer split for the two-family Stage (b) runner: carves `bandStripRectSpace x0` at `hp`
and `bandStripRectSpace x1` at `hp + 2000 * sz0`, discarding the slack in between into `Assn.gc`. -/
theorem bandRunRectPair_free_split (hp sp0 sz0 sp1 : ℕ) (h : sp0 ≤ 2000 * sz0) :
    Assn.free hp (2000 * sz0 + sp1) ≤
      Assn.free hp sp0 * Assn.free (hp + 2000 * sz0) sp1 * Assn.gc := by
  have heq : 2000 * sz0 + sp1 = sp0 + ((2000 * sz0 - sp0) + sp1) := by wr_omega
  rw [heq, Assn.free_add', Assn.free_add']
  have haddr : hp + sp0 + (2000 * sz0 - sp0) = hp + 2000 * sz0 := by wr_omega
  rw [haddr]
  have hgc : Assn.free (hp + sp0) (2000 * sz0 - sp0) ≤ Assn.gc := Assn.noDebt_free _ _
  exact le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le hgc le_rfl))
    (by sep_entail)

/-- Unified Stage (b) wrapper for two-family bands (handle): reads crop and strip-pair pointers,
invokes `stripRectP` for family `0` at `hp`, advances `hpB := hp + 2000 * sz0`, invokes
`stripRectP` for family `1` at `hpB`, and returns `hpB`. -/
wram_def bandRunRectPair (stripRectP : ℕ) (n, pCropDesc, pStripDesc, hp) {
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
  sz0 := 3 + 4 * mg + 3 * ng + 2 * tx1Len
  sz0 := sz0 + xqLen + yqLen + r1Len
  sz0 := sz0 + gn + gm + n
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

set_option genInjectivity false in
/-- Case-parameter structure for a two-family Stage (b) band (`lhRunRect`). -/
structure BandRunRectPairCase where
  Input : Type
  CropPtrs : Type
  rectIn : Input → Fin 2 → BandStripRectInput
  stripHyp : Input → Prop
  pCropDesc : CropPtrs → ℕ
  pSgG : CropPtrs → ℕ
  pKeptV : CropPtrs → ℕ
  pKeptE : CropPtrs → ℕ
  pPcropA : CropPtrs → ℕ
  pPcropB : CropPtrs → ℕ
  cropDesc : Input → CropPtrs → List ℕ
  cropTabs : Input → CropPtrs → Assn
  cropTabsRest : Input → CropPtrs → Assn
  cropFits : Input → CropPtrs → ℕ → Prop
  hSharedN : ∀ x, (rectIn x 1).n = (rectIn x 0).n
  hSharedG : ∀ x, (rectIn x 1).G = (rectIn x 0).G
  hSharedSg : ∀ x, (rectIn x 1).Sg = (rectIn x 0).Sg
  hSharedKV : ∀ x, (rectIn x 1).keptV = (rectIn x 0).keptV
  hSharedKE : ∀ x, (rectIn x 1).keptE = (rectIn x 0).keptE
  hSharedMZ : ∀ x, (rectIn x 1).M_Z = (rectIn x 0).M_Z
  hCropDescLen : ∀ x pt, (cropDesc x pt).length = 52
  hCropSlots : ∀ x pt,
    let x0 := rectIn x 0
    (cropDesc x pt).getD 4 0 = x0.G.n ∧
    (cropDesc x pt).getD 5 0 = x0.G.m ∧
    (cropDesc x pt).getD 10 0 = x0.Sg.graph.n ∧
    (cropDesc x pt).getD 11 0 = x0.Sg.graph.m ∧
    (cropDesc x pt).getD 12 0 = x0.Sg.sites.length ∧
    (cropDesc x pt).getD 15 0 = x0.P_crop.encode.length ∧
    (cropDesc x pt).getD 35 0 = pSgG pt ∧
    (cropDesc x pt).getD 41 0 = pPcropA pt ∧
    (cropDesc x pt).getD 42 0 = pPcropB pt ∧
    (cropDesc x pt).getD 45 0 = pKeptV pt ∧
    (cropDesc x pt).getD 46 0 = pKeptE pt
  hCropTabsSplit : ∀ x pt,
    let x0 := rectIn x 0
    let x1 := rectIn x 1
    cropTabs x pt =
      Assn.list (pCropDesc pt) (cropDesc x pt) *
      Assn.list (pSgG pt) x0.Sg.graph.encode *
      Assn.list (pKeptV pt) x0.keptV *
      Assn.list (pKeptE pt) x0.keptE *
      Assn.list (pPcropA pt) x0.P_crop.encode *
      Assn.list (pPcropB pt) x1.P_crop.encode *
      cropTabsRest x pt
  hCropFitsExtract : ∀ x pt w, cropFits x pt w →
    let x0 := rectIn x 0
    let x1 := rectIn x 1
    pCropDesc pt + 52 < 2 ^ w ∧
    pSgG pt + x0.Sg.graph.encode.length < 2 ^ w ∧
    pPcropA pt + x0.P_crop.encode.length < 2 ^ w ∧
    pPcropB pt + x1.P_crop.encode.length < 2 ^ w ∧
    pKeptV pt + x0.keptV.length < 2 ^ w ∧
    pKeptE pt + x0.keptE.length < 2 ^ w
  hStripFacts : ∀ x, stripHyp x →
    (∀ φ : Fin 2, BandStripFacts (rectIn x φ)) ∧
    (∀ φ : Fin 2, (rectIn x φ).sp.XQ.length ≤ (rectIn x φ).Sg.sites.length ∧
      (rectIn x φ).YQd.length ≤ (rectIn x φ).Sg.sites.length) ∧
    (rectIn x 0).keptV.length = (rectIn x 0).Sg.graph.n ∧
    (rectIn x 0).keptE.length = (rectIn x 0).Sg.graph.m ∧
    (rectIn x 0).sp.Q_orig.encode.length ≤ (rectIn x 0).P_crop.encode.length

/-- Unified Stage (b) specification for any two-family case `C`. -/
noncomputable def BandRunRectPairCase.spec (C : BandRunRectPairCase) (w : ℕ) : Spec C.Input where
  pre := fun x args =>
    let x0 := C.rectIn x 0
    let x1 := C.rectIn x 1
    let sp := 2000 * bandRunRectPairSz0 x0 + bandStripRectSpace x1
    ⨆ (ptCrop : C.CropPtrs) (pStripDesc : ℕ) (mzOut : ℕ) (q1Out : ℕ) (out1Buf : ℕ)
      (q2Out : ℕ) (out2Buf : ℕ) (hp3 : ℕ) (newHp : ℕ) (rPtr1 : ℕ) (rPtr2 : ℕ) (hp : ℕ),
      ⌜args = [x0.n, C.pCropDesc ptCrop, pStripDesc, hp] ∧
        C.stripHyp x ∧
        C.cropFits x ptCrop w ∧
        pStripDesc + 6 < 2 ^ w ∧
        mzOut + x0.M_Z.length < 2 ^ w ∧
        q1Out + x0.sp.Q_orig.encode.length < 2 ^ w ∧
        out1Buf + 8 + 2 * x0.Sg.sites.length + x0.Sg.graph.n + x0.Sg.graph.m < 2 ^ w ∧
        rPtr1 + x0.sp.R_st.encode.length < 2 ^ w ∧
        q2Out + x1.sp.Q_orig.encode.length < 2 ^ w ∧
        out2Buf + 8 + 2 * x0.Sg.sites.length + x0.Sg.graph.n + x0.Sg.graph.m < 2 ^ w ∧
        rPtr2 + x1.sp.R_st.encode.length < 2 ^ w ∧
        hp + sp < 2 ^ w⌝ *
      C.cropTabs x ptCrop *
      Assn.list pStripDesc [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
      Assn.list mzOut x0.M_Z *
      Assn.list q1Out x0.sp.Q_orig.encode *
      bandStripHitMem out1Buf hp3 x0.Sg x0.sp.XQ x0.YQd x0.sp.M_V x0.sp.M_E x0.sp.R_st rPtr1 *
      Assn.list q2Out x1.sp.Q_orig.encode *
      bandStripHitMem out2Buf newHp x0.Sg x1.sp.XQ x1.YQd x1.sp.M_V x1.sp.M_E x1.sp.R_st rPtr2 *
      Assn.free hp sp
  post := fun x args ret =>
    let x0 := C.rectIn x 0
    let x1 := C.rectIn x 1
    let sz0 := bandRunRectPairSz0 x0
    ⨆ (ptCrop : C.CropPtrs) (pStripDesc : ℕ) (mzOut : ℕ) (q1Out : ℕ) (out1Buf : ℕ)
      (q2Out : ℕ) (out2Buf : ℕ) (hp3 : ℕ) (newHp : ℕ) (rPtr1 : ℕ) (rPtr2 : ℕ) (hp : ℕ)
      (pr0 : LhRunRectPtrs) (pr1 : LhRunRectPtrs),
      ⌜args = [x0.n, C.pCropDesc ptCrop, pStripDesc, hp] ∧
        ret = hp + 2000 * sz0 ∧
        pr0.pDesc = hp ∧
        pr1.pDesc = hp + 2000 * sz0 ∧
        pr0.Fits x0.G x0.rect w ∧
        pr1.Fits x1.G x1.rect w⌝ *
      C.cropTabs x ptCrop *
      Assn.list pStripDesc [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
      Assn.list mzOut x0.M_Z *
      Assn.list q1Out x0.sp.Q_orig.encode *
      bandStripHitMem out1Buf hp3 x0.Sg x0.sp.XQ x0.YQd x0.sp.M_V x0.sp.M_E x0.sp.R_st rPtr1 *
      Assn.list q2Out x1.sp.Q_orig.encode *
      bandStripHitMem out2Buf newHp x0.Sg x1.sp.XQ x1.YQd x1.sp.M_V x1.sp.M_E x1.sp.R_st rPtr2 *
      lhRunRectTabs x0.G x0.rect pr0 *
      lhRunRectTabs x1.G x1.rect pr1

/-- **Unified verification of `bandRunRectPair`:** discharges Stage (b) for any two-family case
`C : BandRunRectPairCase` (handle) in explicit linear time. -/
theorem BandRunRectPairCase.meets (C : BandRunRectPairCase)
    {w : ℕ} {p : Program} {fn stripRectP : ℕ}
    (hproc : p.procs[fn]? = some (bandRunRectPair stripRectP))
    (hSR : Meets w p stripRectP ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x)) :
    Meets w p fn ((C.spec w).withCost fun x _ =>
      bandStripRectCost (C.rectIn x 0) + bandStripRectCost (C.rectIn x 1) + 600) := by
  sep_enter x with hHyp hCropFit hStripDescFit hMZFit hQ1Fit hOut1Fit hR1Fit
    hQ2Fit hOut2Fit hR2Fit hHpFit
  obtain ⟨hBF, hBanks, hKVlen, hKElen, hQle⟩ := C.hStripFacts x hHyp
  have hBF0 := hBF 0
  have hBF1 := hBF 1
  have hSz0Le : bandStripRectSpace (C.rectIn x 0) ≤
      2000 * bandRunRectPairSz0 (C.rectIn x 0) := by
    have h1 := bandRunRectPairSz0_ge hBF0 hKVlen hKElen hQle
    dsimp only [bandStripRectSpace]; wr_omega
  obtain ⟨hDescFit, hSgGFit, hPcropAFit, hPcropBFit, hKVFit, hKEFit⟩ :=
    C.hCropFitsExtract x ptCrop w hCropFit
  have hPartFit0 := bandRunRectPartPtrs_fits hBF0 (hBanks 0).1 (hBanks 0).2
    hSgGFit hKVFit hKEFit hPcropAFit hMZFit hQ1Fit hOut1Fit hR1Fit
  have hPartFit1 := bandRunRectPartPtrs_fits hBF1 (hBanks 1).1 (hBanks 1).2
    (by rw [C.hSharedSg]; exact hSgGFit)
    (by rw [C.hSharedKV]; exact hKVFit)
    (by rw [C.hSharedKE]; exact hKEFit)
    hPcropBFit
    (by rw [C.hSharedMZ]; exact hMZFit)
    hQ2Fit
    (by rw [C.hSharedSg]; exact hOut2Fit)
    hR2Fit
  have hSharedN := C.hSharedN x
  have hSharedG := C.hSharedG x
  have hSharedSg := C.hSharedSg x
  have hSharedKV := C.hSharedKV x
  have hSharedKE := C.hSharedKE x
  have hSharedMZ := C.hSharedMZ x
  have hDL := C.hCropDescLen x ptCrop
  obtain ⟨hd4, hd5, hd10, hd11, hd12, hd15, hd35, hd41, hd42, hd45, hd46⟩ := C.hCropSlots x ptCrop
  have hHp0Fit : hp + bandStripRectSpace (C.rectIn x 0) < 2 ^ w := by wr_omega
  have hSz0Bound : hp + 2000 * (3 + 4 * (C.rectIn x 0).Sg.graph.m +
      3 * (C.rectIn x 0).Sg.graph.n + 2 * (C.rectIn x 0).P_crop.encode.length +
      (C.rectIn x 0).sp.XQ.length + (C.rectIn x 0).YQd.length +
      (C.rectIn x 0).sp.R_st.encode.length + (C.rectIn x 0).G.n +
      (C.rectIn x 0).G.m + (C.rectIn x 0).n) < 2 ^ w := by
    dsimp only [bandRunRectPairSz0] at hHpFit; wr_omega
  have hHp1Fit : hp + 2000 * bandRunRectPairSz0 (C.rectIn x 0) +
      bandStripRectSpace (C.rectIn x 1) < 2 ^ w := by wr_omega
  -- Split crop and strip tables, pack family 0 into `bandStripPartTabs`.
  sep_apply (C.hCropTabsSplit x ptCrop)
  sep_apply (bandStripHitMem_split out1Buf hp3 (C.rectIn x 0).Sg (C.rectIn x 0).sp.XQ
    (C.rectIn x 0).YQd (C.rectIn x 0).sp.M_V (C.rectIn x 0).sp.M_E (C.rectIn x 0).sp.R_st rPtr1)
  sep_apply (bandStripHitMemRest_split_rLen out1Buf hp3 (C.rectIn x 0).Sg (C.rectIn x 0).sp.XQ
    (C.rectIn x 0).YQd (C.rectIn x 0).sp.M_V (C.rectIn x 0).sp.M_E (C.rectIn x 0).sp.R_st)
  sep_apply (bandStripHitMem_split out2Buf newHp (C.rectIn x 0).Sg (C.rectIn x 1).sp.XQ
    (C.rectIn x 1).YQd (C.rectIn x 1).sp.M_V (C.rectIn x 1).sp.M_E (C.rectIn x 1).sp.R_st rPtr2)
  sep_apply (bandStripPartTabs_of_active (C.rectIn x 0)
    (C.pSgG ptCrop) (C.pKeptV ptCrop) (C.pKeptE ptCrop) (C.pPcropA ptCrop)
    mzOut q1Out out1Buf rPtr1)
  sep_apply (bandRunRectPair_free_split hp (bandStripRectSpace (C.rectIn x 0))
    (bandRunRectPairSz0 (C.rectIn x 0)) (bandStripRectSpace (C.rectIn x 1)) hSz0Le)
  -- Drop consumed hypotheses so `wr_omega` sees only active bounds during symbolic execution.
  clear hHyp hCropFit hBF hBanks hKVlen hKElen hQle hSz0Le hHpFit
    hSgGFit hPcropAFit hPcropBFit hKVFit hKEFit hMZFit hQ1Fit hR1Fit hQ2Fit hR2Fit
  -- Execute `bandRunRectPair` with `C` opaque.
  rw [List.getD_eq_getElem _ _ (by wr_omega)] at hd4 hd5 hd10 hd11 hd12 hd15 hd35 hd41 hd42 hd45 hd46
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [hd4, hd5, hd10, hd11, hd12, hd15, hd35, hd41, hd45, hd46] at *
  rw [hgn, hgm, hng, hmg, hsLen, htx1Len, hpSgG, hpPcrop, hpKeptV, hpKeptE]
  clear hgn hgm hng hmg hsLen htx1Len hpSgG hpPcrop hpKeptV hpKeptE
    hd4 hd5 hd10 hd11 hd12 hd15 hd35 hd41 hd45 hd46
  sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  rw [hmzOut_1, hqOut, houtBuf]
  clear hmzOut_1 hqOut houtBuf
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  have hpYQ0 : pYQ = out1Buf + 8 + (C.rectIn x 0).Sg.sites.length := hpYQ
  have hpMV0 : pMV = out1Buf + 8 + 2 * (C.rectIn x 0).Sg.sites.length := by wr_omega
  have hpME0 : pME = out1Buf + 8 + 2 * (C.rectIn x 0).Sg.sites.length +
      (C.rectIn x 0).Sg.graph.n := by wr_omega
  rw [hxqLen, hyqLen, hpYQ0, hpMV0, hpME0]
  sep_step from (C.rectIn x 0) with hpr0Desc hpr0Fit
  rw [hr1Len]
  clear hBF0 hPartFit0 hOut1Fit hHp0Fit hpYQ hpMV hpME hpYQ0 hpMV0 hpME0 hxqLen hyqLen hr1Len
  sep_step
  sep_step
  sep_step
  sep_step
  have hhpB' : hpB = hp + 2000 * bandRunRectPairSz0 (C.rectIn x 0) := by
    dsimp only [bandRunRectPairSz0]; wr_omega
  clear hSz0Bound hhpB hsz0 hsz0_1 hsz0_2 sz0 sz0_1
  sep_step; sep_step; sep_step
  simp only [hd42, List.getElem_cons_zero, List.getElem_cons_succ] at *
  rw [hpPcrop_1, hqOut_1, houtBuf_1]
  clear hd42 hpPcrop_1 hqOut_1 houtBuf_1 hDescFit hStripDescFit hDL pPcrop_1 qOut_1 outBuf_1
  -- Swap `bandStripPartTabs` from family 0 to family 1.
  sep_apply (bandStripPartTabs_of_active (C.rectIn x 0)
    (C.pSgG ptCrop) (C.pKeptV ptCrop) (C.pKeptE ptCrop) (C.pPcropA ptCrop)
    mzOut q1Out out1Buf rPtr1).symm
  sep_apply (show Assn.list (C.pSgG ptCrop) (C.rectIn x 0).Sg.graph.encode *
      Assn.list (C.pKeptV ptCrop) (C.rectIn x 0).keptV *
      Assn.list (C.pKeptE ptCrop) (C.rectIn x 0).keptE *
      Assn.list (C.pPcropB ptCrop) (C.rectIn x 1).P_crop.encode *
      Assn.list mzOut (C.rectIn x 0).M_Z *
      Assn.list q2Out (C.rectIn x 1).sp.Q_orig.encode *
      bandStripHitActive out2Buf (C.rectIn x 0).Sg (C.rectIn x 1).sp.XQ (C.rectIn x 1).YQd
        (C.rectIn x 1).sp.M_V (C.rectIn x 1).sp.M_E (C.rectIn x 1).sp.R_st rPtr2 =
      (out2Buf ↦ (C.rectIn x 1).sp.XQ.length) * (out2Buf + 1 ↦ (C.rectIn x 1).YQd.length) *
      (out2Buf + 5 ↦ rPtr2) *
      bandStripPartTabs (C.rectIn x 1)
        (bandRunRectPartPtrs (C.pSgG ptCrop) (C.pKeptV ptCrop) (C.pKeptE ptCrop)
          (C.pPcropB ptCrop) mzOut q2Out out2Buf rPtr2 (C.rectIn x 1).Sg) by
    rw [← hSharedSg, ← hSharedKV, ← hSharedKE, ← hSharedMZ]
    exact bandStripPartTabs_of_active (C.rectIn x 1)
      (C.pSgG ptCrop) (C.pKeptV ptCrop) (C.pKeptE ptCrop) (C.pPcropB ptCrop)
      mzOut q2Out out2Buf rPtr2)
  sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  have hpYQ1 : pYQ_1 = out2Buf + 8 + (C.rectIn x 1).Sg.sites.length := by
    rw [hSharedSg]; exact hpYQ_1
  have hpMV1 : pMV_1 = out2Buf + 8 + 2 * (C.rectIn x 1).Sg.sites.length := by
    rw [hSharedSg]; wr_omega
  have hpME1 : pME_1 = out2Buf + 8 + 2 * (C.rectIn x 1).Sg.sites.length +
      (C.rectIn x 1).Sg.graph.n := by
    rw [hSharedSg]; wr_omega
  rw [hxqLen_1, hyqLen_1, hpYQ1, hpMV1, hpME1, hhpB']
  have hCall1Args :
      [C.pSgG ptCrop, C.pKeptV ptCrop, C.pKeptE ptCrop, C.pPcropB ptCrop, mzOut, q2Out,
        out2Buf + 8, (C.rectIn x 1).sp.XQ.length,
        out2Buf + 8 + (C.rectIn x 1).Sg.sites.length, (C.rectIn x 1).YQd.length,
        out2Buf + 8 + 2 * (C.rectIn x 1).Sg.sites.length,
        out2Buf + 8 + 2 * (C.rectIn x 1).Sg.sites.length + (C.rectIn x 1).Sg.graph.n,
        rPtr2, (C.rectIn x 0).n, (C.rectIn x 0).G.n, (C.rectIn x 0).G.m,
        hp + 2000 * bandRunRectPairSz0 (C.rectIn x 0)] =
      [C.pSgG ptCrop, C.pKeptV ptCrop, C.pKeptE ptCrop, C.pPcropB ptCrop, mzOut, q2Out,
        out2Buf + 8, (C.rectIn x 1).sp.XQ.length,
        out2Buf + 8 + (C.rectIn x 1).Sg.sites.length, (C.rectIn x 1).YQd.length,
        out2Buf + 8 + 2 * (C.rectIn x 1).Sg.sites.length,
        out2Buf + 8 + 2 * (C.rectIn x 1).Sg.sites.length + (C.rectIn x 1).Sg.graph.n,
        rPtr2, (C.rectIn x 1).n, (C.rectIn x 1).G.n, (C.rectIn x 1).G.m,
        hp + 2000 * bandRunRectPairSz0 (C.rectIn x 0)] := by
    rw [hSharedN, hSharedG]
  sep_step from (C.rectIn x 1) with _ _ _ hpr1Desc hpr1Fit _
  -- Restore crop and strip tables.
  sep_apply (show (out2Buf ↦ (C.rectIn x 1).sp.XQ.length) *
      (out2Buf + 1 ↦ (C.rectIn x 1).YQd.length) * (out2Buf + 5 ↦ rPtr2) *
      bandStripPartTabs (C.rectIn x 1)
        (bandRunRectPartPtrs (C.pSgG ptCrop) (C.pKeptV ptCrop) (C.pKeptE ptCrop)
          (C.pPcropB ptCrop) mzOut q2Out out2Buf rPtr2 (C.rectIn x 1).Sg) =
      Assn.list (C.pSgG ptCrop) (C.rectIn x 0).Sg.graph.encode *
      Assn.list (C.pKeptV ptCrop) (C.rectIn x 0).keptV *
      Assn.list (C.pKeptE ptCrop) (C.rectIn x 0).keptE *
      Assn.list (C.pPcropB ptCrop) (C.rectIn x 1).P_crop.encode *
      Assn.list mzOut (C.rectIn x 0).M_Z *
      Assn.list q2Out (C.rectIn x 1).sp.Q_orig.encode *
      bandStripHitActive out2Buf (C.rectIn x 0).Sg (C.rectIn x 1).sp.XQ (C.rectIn x 1).YQd
        (C.rectIn x 1).sp.M_V (C.rectIn x 1).sp.M_E (C.rectIn x 1).sp.R_st rPtr2 by
    rw [← hSharedSg, ← hSharedKV, ← hSharedKE, ← hSharedMZ]
    exact (bandStripPartTabs_of_active (C.rectIn x 1)
      (C.pSgG ptCrop) (C.pKeptV ptCrop) (C.pKeptE ptCrop) (C.pPcropB ptCrop)
      mzOut q2Out out2Buf rPtr2).symm)
  sep_apply (bandStripHitMemRest_split_rLen out1Buf hp3 (C.rectIn x 0).Sg (C.rectIn x 0).sp.XQ
    (C.rectIn x 0).YQd (C.rectIn x 0).sp.M_V (C.rectIn x 0).sp.M_E (C.rectIn x 0).sp.R_st).symm
  sep_apply (bandStripHitMem_split out1Buf hp3 (C.rectIn x 0).Sg (C.rectIn x 0).sp.XQ
    (C.rectIn x 0).YQd (C.rectIn x 0).sp.M_V (C.rectIn x 0).sp.M_E (C.rectIn x 0).sp.R_st rPtr1).symm
  sep_apply (bandStripHitMem_split out2Buf newHp (C.rectIn x 0).Sg (C.rectIn x 1).sp.XQ
    (C.rectIn x 1).YQd (C.rectIn x 1).sp.M_V (C.rectIn x 1).sp.M_E (C.rectIn x 1).sp.R_st rPtr2).symm
  sep_apply (C.hCropTabsSplit x ptCrop).symm
  sep_step

end

end MinorDecomp
