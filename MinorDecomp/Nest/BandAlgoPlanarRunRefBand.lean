/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandB
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Stage (c) Runner (`BandAlgoPlanarRunRefBand`)

Implements and verifies Stage (c) of the Lemma 10.7 planar algorithm (`planarRefBandDet cr rc2`),
composing `lpRunRefBandA` and `lpRunRefBandB` into the two-call procedure `lpRunRefBand`.
Consumes the Stage (a) and Stage (b) tables (`lpRunCropTabs * lpRunRectTabs`) together with
`Assn.free hp (lpRunRefBandSpace I st)` and delivers `lpRunRefBandTabs I st ptRef surfCh`
with `ptRef.pDesc = hp`, `LpSurfChordOk rb surfCh`, and `ptRef.Fits I st w`, while preserving
`lpRunCropTabs * lpRunRectTabs`.

Every callee in the entire call chain (`bandRefineMap`, `cropFindIdx`, `cropRotateCopy`,
`layerCopyOff`, `lcWalkFace`, `bandBuildSkelMain`, `bandEmitEncodedMap`, `lbSimplePaste`,
`lcUnpackMap`, `lcMapSliceOff`, `lpRemapChordRow`, plus our Stage (c) helpers) is fully verified.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Total free heap space (words from `hp`) used by Stage (c) (`lpRunRefBand`). -/
noncomputable def lpRunRefBandSpace (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  lpRunRefBandSpaceAt I.S.graph cr rc2 rb (lpRunRefBandPasteInputAt cr rc2 rb)

/-- Explicit linear time bound of Stage (c) (`lpRunRefBand`) parameterized by `(G, cr, rc2, rb, xP)`. -/
noncomputable def lpRunRefBandCostAt (G : Graph) (cr : PlanarCropDet) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (xP : LpRunRefBandPasteInput) : ℕ :=
  lpRunRefBandACost G cr rc2 rb xP + lpRunRefBandBCost cr rc2 + 60

/-- Explicit linear time bound of Stage (c) (`lpRunRefBand`). -/
noncomputable def lpRunRefBandCost (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  lpRunRefBandCostAt I.S.graph cr rc2 rb (lpRunRefBandPasteInputAt cr rc2 rb)

/-- Planar Stage (c) runner: invokes `lpRunRefBandA` (refine both maps, extract skeleton and
gaps, double-paste `M_ref`) followed by `lpRunRefBandB` (write `outD`, concatenate surface-cell
CSRs, remap surface-cell faces and 10-word chord table), and returns `hp`. -/
wram_def lpRunRefBand (partAP partBP : ℕ) (gn, gm, pCropDesc, pRectDesc, hp) {
  hpCells := partAP(gn, gm, pCropDesc, pRectDesc, hp)
  u := partBP(pCropDesc, pRectDesc, hp, hpCells)
  return hp
}

/-- Specification of Stage (c) (`lpRunRefBand`): preserves `lpRunCropTabs * lpRunRectTabs` and
delivers `lpRunRefBandTabs I st ptRef surfCh` with `ptRef.pDesc = hp`, `LpSurfChordOk rb surfCh`,
and `ptRef.Fits I st w`. -/
def lpRunRefBandSpec (w : ℕ) : Spec (Lemma107PlanarInput × PlanarStripOut) where
  pre := fun (I, st) args =>
    ⨆ (ptCrop : LpRunCropPtrs) (ptRect : LpRunRectPtrs) (hp : ℕ),
      ⌜args = [I.S.graph.n, I.S.graph.m, ptCrop.pDesc, ptRect.pDesc, hp] ∧
        I.Pre lemma107PlanarD ∧
        (∃ (cc : PlanarCropCert I) (rem : ℕ),
          PlanarStripPost
            (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st) ∧
        ptCrop.Fits I w ∧ ptRect.Fits I st w ∧
        hp + lpRunRefBandSpace I st < 2 ^ w⌝ *
      lpRunCropTabs I ptCrop *
      lpRunRectTabs I st ptRect *
      Assn.free hp (lpRunRefBandSpace I st)
  post := fun (I, st) args ret =>
    let cr := planarCropDet I
    let rc2 := planarRectDet I cr st
    let rb := planarRefBandDet cr rc2
    ⨆ (ptCrop : LpRunCropPtrs) (ptRect : LpRunRectPtrs) (hp : ℕ)
      (ptRef : LpRunRefBandPtrs) (surfCh : List ℕ),
      ⌜args = [I.S.graph.n, I.S.graph.m, ptCrop.pDesc, ptRect.pDesc, hp] ∧
        ret = hp ∧ ptRef.pDesc = hp ∧
        LpSurfChordOk rb surfCh ∧
        ptRef.Fits I st w⌝ *
      lpRunCropTabs I ptCrop *
      lpRunRectTabs I st ptRect *
      lpRunRefBandTabs I st ptRef surfCh

end

/-! ## Private Core Composition & Bridge to `lpRunRefBandSpec` -/

private noncomputable def refBandCoreSpec (w : ℕ) : Spec (LpRunRefBandCoreIn × Assn) where
  pre := fun (c, rest) args =>
    ⌜args = [c.G.n, c.G.m, c.ptCrop.pDesc, c.ptRect.pDesc, c.hp] ∧
      LpRunRefBandCoreValid c w⌝ *
    lpRunRefBandCropUsed c.cr c.ptCrop c.cropD *
    lpRunRefBandRectUsed c.rc2 c.ptRect c.rectD *
    Assn.free c.hp (lpRunRefBandSpaceAt c.G c.cr c.rc2 c.rb c.xP) *
    rest
  post := fun (c, rest) args ret =>
    ⨆ (ptRef : LpRunRefBandPtrs) (surfCh : List ℕ),
      ⌜args = [c.G.n, c.G.m, c.ptCrop.pDesc, c.ptRect.pDesc, c.hp] ∧
        ret = c.hp ∧ ptRef.pDesc = c.hp ∧
        LpSurfChordOk c.rb surfCh ∧
        lpRunRefBandOutFits c.rb ptRef w⌝ *
      lpRunRefBandCropUsed c.cr c.ptCrop c.cropD *
      lpRunRefBandRectUsed c.rc2 c.ptRect c.rectD *
      rest *
      lpRunRefBandOutTabs c.rb ptRef surfCh

private lemma refBand_free_split3 (hp sA sB : ℕ) :
    Assn.free hp (28 + sA + sB) =
      Assn.free hp 28 * Assn.free (hp + 28) sA * Assn.free (hp + 28 + sA) sB := by
  have hjoin : ∀ a m n, Assn.free a m * Assn.free (a + m) n = Assn.free a (m + n) :=
    fun a m n => (Assn.free_add' a m n).symm
  rw [show hp + 28 + sA = hp + (28 + sA) by wr_omega, hjoin, hjoin]

private theorem lpRunRefBand_core_meets {w : ℕ} {p : Program} {fn partAP partBP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBand partAP partBP))
    (hA : Meets w p partAP ((lpRunRefBandASpec w).withCost fun c _ =>
      lpRunRefBandACost c.G c.cr c.rc2 c.rb c.xP))
    (hB : Meets w p partBP ((lpRunRefBandBSpec w).withCost fun x _ =>
      lpRunRefBandBCost x.1.cr x.1.rc2)) :
    Meets w p fn ((refBandCoreSpec w).withCost fun x _ =>
      lpRunRefBandCostAt x.1.G x.1.cr x.1.rc2 x.1.rb x.1.xP) := by
  sep_enter ⟨c, rest⟩ with hV
  dsimp only [lpRunRefBandCostAt, lpRunRefBandSpaceAt]
  sep_apply (refBand_free_split3 c.hp _ _)
  sep_step from c with hMidOk
  try subst hpCells
  sep_step from (c, m) with hpDescEq hChordOk hFits
  refine SE.ret ((EvalsTo.reg 4).congr_val rfl) rfl rfl ?_
  dsimp only [Spec.withCost, refBandCoreSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (le_iSup_of_le ptRef (le_iSup_of_le surfCh le_rfl)) le_rfl)
  sep_entail
  dsimp [Expr.size]; wr_omega

private lemma refBandCropTabs_perm
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : Assn) :
    a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 *
      a16 * a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27 * a28 =
    (a0 * a1 * (a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15)) *
    (a2 * a3 * a16 * a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27 * a28) := by
  ac_rfl

private lemma refBandRectTabs_perm
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     a16 a17 a18 a19 a20 a21 a22 : Assn) :
    a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 *
      a16 * a17 * a18 * a19 * a20 * a21 * a22 =
    (a0 * (a19 * a20 * a21 * a22) * (a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16)) *
    (a1 * a2 * a3 * a4 * a17 * a18) := by
  ac_rfl

private lemma refBandCropTabs_split (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    ∃ rest : Assn, lpRunCropTabs I pt =
      lpRunRefBandCropUsed (planarCropDet I) pt (lpRunCropDesc I pt) * rest :=
  ⟨_, refBandCropTabs_perm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

private lemma refBandRectTabs_split (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) :
    ∃ rest : Assn, lpRunRectTabs I st pt =
      lpRunRefBandRectUsed (planarRectDet I (planarCropDet I) st) pt (lpRunRectDesc I st pt) * rest :=
  ⟨_, refBandRectTabs_perm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

private lemma refBand_list49_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
     a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39
     a40 a41 a42 a43 a44 a45 a46 a47 a48 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39,
      a40, a41, a42, a43, a44, a45, a46, a47, a48]
    L.length = 49 ∧ L.getD 0 0 = a0 ∧ L.getD 3 0 = a3 ∧ L.getD 4 0 = a4 ∧ L.getD 5 0 = a5 ∧
    L.getD 6 0 = a6 ∧ L.getD 7 0 = a7 ∧ L.getD 8 0 = a8 ∧ L.getD 9 0 = a9 ∧ L.getD 10 0 = a10 ∧
    L.getD 11 0 = a11 ∧ L.getD 12 0 = a12 ∧ L.getD 13 0 = a13 ∧ L.getD 14 0 = a14 ∧
    L.getD 33 0 = a33 ∧ L.getD 34 0 = a34 ∧ L.getD 35 0 = a35 ∧ L.getD 36 0 = a36 ∧
    L.getD 37 0 = a37 ∧ L.getD 46 0 = a46 ∧ L.getD 47 0 = a47 ∧ L.getD 48 0 = a48 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma refBand_list38_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
     a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37]
    L.length = 38 ∧ L.getD 4 0 = a4 ∧ L.getD 5 0 = a5 ∧ L.getD 6 0 = a6 ∧ L.getD 7 0 = a7 ∧
    L.getD 8 0 = a8 ∧ L.getD 9 0 = a9 ∧ L.getD 10 0 = a10 ∧ L.getD 11 0 = a11 ∧
    L.getD 12 0 = a12 ∧ L.getD 13 0 = a13 ∧ L.getD 14 0 = a14 ∧ L.getD 15 0 = a15 ∧
    L.getD 18 0 = a18 ∧ L.getD 19 0 = a19 ∧ L.getD 20 0 = a20 ∧ L.getD 21 0 = a21 ∧
    L.getD 24 0 = a24 ∧ L.getD 25 0 = a25 ∧ L.getD 26 0 = a26 ∧ L.getD 27 0 = a27 ∧
    L.getD 28 0 = a28 ∧ L.getD 29 0 = a29 ∧ L.getD 30 0 = a30 ∧ L.getD 31 0 = a31 ∧
    L.getD 32 0 = a32 ∧ L.getD 33 0 = a33 ∧ L.getD 34 0 = a34 ∧ L.getD 35 0 = a35 ∧
    L.getD 36 0 = a36 ∧ L.getD 37 0 = a37 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma refBand_pre_extract {P Q : Prop} {a b c d e f : Assn} {h : Heap} {k : ℤ}
    (hMem : (⌜P⌝ * (⌜Q⌝ * (a * b) * (c * d) * e * f)) h k) :
    Q ∧ (⌜P⌝ * ((a * b) * (c * d) * e * f)) h k := by
  obtain ⟨h1, h2, k1, k2, hd1, rfl, rfl, hP, hR⟩ := hMem
  have hQ : Q := by
    have hEq : ⌜Q⌝ * (a * b) * (c * d) * e * f = ⌜Q⌝ * ((a * b) * (c * d) * e * f) := by ac_rfl
    rw [hEq] at hR
    obtain ⟨_, _, _, _, _, _, _, hq, _⟩ := hR
    exact hq.1
  have hle : ⌜Q⌝ * (a * b) * (c * d) * e * f ≤ (a * b) * (c * d) * e * f := by sep_entail
  exact ⟨hQ, Assn.mul_intro hd1 hP (hle _ _ hR)⟩

private lemma refBand_pre_repack {P Q : Prop} (hQ : Q) (a b c d e f : Assn) :
    ⌜P⌝ * ((a * b) * (c * d) * e * f) ≤ (⌜P⌝ * ((⌜Q⌝ * a * c * e * (b * d)) * f)) * Assn.gc := by
  sep_entail

private lemma refBand_post_conseq {P Q : Prop} (hPQ : P → Q) (a b c d e : Assn) :
    ⌜P⌝ * a * c * (b * d) * e ≤ (⌜Q⌝ * (a * b) * (c * d) * e) * Assn.gc := by
  have hP : ⌜P⌝ ≤ ⌜Q⌝ := fun _ _ ⟨h1, h2⟩ => ⟨hPQ h1, h2⟩
  have hle : ⌜P⌝ * a * c * (b * d) * e ≤ ⌜Q⌝ * (a * b) * (c * d) * e := by
    have hAC : a * c * (b * d) * e = (a * b) * (c * d) * e := by ac_rfl
    calc ⌜P⌝ * a * c * (b * d) * e = ⌜P⌝ * (a * c * (b * d) * e) := by ac_rfl
      _ = ⌜P⌝ * ((a * b) * (c * d) * e) := by rw [hAC]
      _ ≤ ⌜Q⌝ * ((a * b) * (c * d) * e) := Assn.mul_le_mul_of_le hP le_rfl
      _ = ⌜Q⌝ * (a * b) * (c * d) * e := by ac_rfl
  exact hle.trans (Assn.le_mul_gc _)

private lemma refBand_iSup5_le {α β γ δ ε : Type*} (f : α → β → γ → δ → ε → Assn)
    (a : α) (b : β) (c : γ) (d : δ) (e : ε) :
    f a b c d e ≤ ⨆ (a : α) (b : β) (c : γ) (d : δ) (e : ε), f a b c d e :=
  le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le c (le_iSup_of_le d (le_iSup_of_le e le_rfl))))

/-- Verification of planar Stage (c) (`lpRunRefBand`): preserves `lpRunCropTabs * lpRunRectTabs`
and delivers `lpRunRefBandTabs I st ptRef surfCh` with `ptRef.pDesc = hp`, `LpSurfChordOk rb surfCh`,
and `ptRef.Fits I st w` in explicit linear time `lpRunRefBandCost I st`. -/
public theorem lpRunRefBand_meets {w : ℕ} {p : Program} {fn partAP partBP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBand partAP partBP))
    (hA : Meets w p partAP ((lpRunRefBandASpec w).withCost fun c _ =>
      lpRunRefBandACost c.G c.cr c.rc2 c.rb c.xP))
    (hB : Meets w p partBP ((lpRunRefBandBSpec w).withCost fun x _ =>
      lpRunRefBandBCost x.1.cr x.1.rc2)) :
    Meets w p fn ((lpRunRefBandSpec w).withCost fun x _ => lpRunRefBandCost x.1 x.2) := by
  have hCore := lpRunRefBand_core_meets hp hA hB
  refine ⟨_, hp, fun ⟨I, st⟩ args st0 ω h hf k hPreMem hd hin hok hw => ?_⟩
  simp only [Spec.withCost, lpRunRefBandSpec, Assn.mul_iSup, Assn.iSup_mul, Assn.iSup_apply] at hPreMem
  obtain ⟨ptCrop, ptRect, hp_1, hPreMem⟩ := hPreMem
  obtain ⟨restC, hCropSplit⟩ := refBandCropTabs_split I ptCrop
  obtain ⟨restR, hRectSplit⟩ := refBandRectTabs_split I st ptRect
  rw [hCropSplit, hRectSplit] at hPreMem
  obtain ⟨⟨hargs, hPre, hStrip, hCropFits, hRectFits, hSpaceW⟩, hPreMem'⟩ :=
    refBand_pre_extract hPreMem
  subst hargs
  have hF : LpRunRefBandFacts I st := lpRunRefBandFacts_of_pre hPre hStrip
  obtain ⟨hcDescW, hcOmW, _, _, hcT0W, hcT1W, hcT2W, hcLbW, hcFaceW, hcNpW, hcPFW, hcPOW,
    hcVFW, hcVOW, hcEFW, hcEOW, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hCropFits
  obtain ⟨hrDescW, _, _, _, _, hrT0W, hrT1W, hrT2W, hrLbW, hrFaceW, hrNpW, hrPFW, hrPOW,
    hrVFW, hrVOW, hrEFW, hrEOW, _, _, hrXW, hrRW, hrYW, hrLW⟩ := hRectFits
  let c : LpRunRefBandCoreIn :=
    ⟨I.S.graph, planarCropDet I, planarRectDet I (planarCropDet I) st,
      planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st),
      lpRunRefBandPasteInputAt (planarCropDet I) (planarRectDet I (planarCropDet I) st)
        (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)),
      ptCrop, ptRect, hp_1, lpRunCropDesc I ptCrop, lpRunRectDesc I st ptRect⟩
  have hValid : LpRunRefBandCoreValid c w :=
    { hrb := by dsimp only [c]
      hxP := by dsimp only [c]
      hF := hF
      hcSlots := refBand_list49_slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hrSlots := refBand_list38_slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hcFit := ⟨hcDescW, hcOmW, hcT0W, hcT1W, hcT2W, hcLbW, hcFaceW, hcNpW, hcPFW, hcPOW,
        hcVFW, hcVOW, hcEFW, hcEOW⟩
      hrFit := ⟨hrDescW, hrT0W, hrT1W, hrT2W, hrLbW, hrFaceW, hrNpW, hrPFW, hrPOW,
        hrVFW, hrVOW, hrEFW, hrEOW, hrXW, hrRW, hrYW, hrLW⟩
      hSpaceW := hSpaceW }
  have hSpEq : lpRunRefBandSpace I st = lpRunRefBandSpaceAt c.G c.cr c.rc2 c.rb c.xP := by
    dsimp only [lpRunRefBandSpace, c]
  have hCoEq : lpRunRefBandCost I st = lpRunRefBandCostAt c.G c.cr c.rc2 c.rb c.xP := by
    dsimp only [lpRunRefBandCost, c]
  rw [hSpEq, hCoEq] at hPreMem'
  have hTri := (hCore.tri hp (c, restC * restR)
    [c.G.n, c.G.m, c.ptCrop.pDesc, c.ptRect.pDesc, c.hp]).conseq
    (P' := fun ρ => ⌜ρ = argRegs [c.G.n, c.G.m, c.ptCrop.pDesc, c.ptRect.pDesc, c.hp]⌝ *
      ((lpRunRefBandCropUsed c.cr c.ptCrop c.cropD * restC) *
       (lpRunRefBandRectUsed c.rc2 c.ptRect c.rectD * restR) *
       Assn.free c.hp (lpRunRefBandSpaceAt c.G c.cr c.rc2 c.rb c.xP) *
       Assn.credits (lpRunRefBandCostAt c.G c.cr c.rc2 c.rb c.xP)))
    (Q' := fun o _ => ((lpRunRefBandSpec w).withCost fun x _ => lpRunRefBandCost x.1 x.2).post
      (I, st) [I.S.graph.n, I.S.graph.m, ptCrop.pDesc, ptRect.pDesc, hp_1] o.value)
    (fun ρ => by
      dsimp only [Spec.withCost, refBandCoreSpec]
      exact refBand_pre_repack (⟨rfl, hValid⟩ :
        [c.G.n, c.G.m, c.ptCrop.pDesc, c.ptRect.pDesc, c.hp] =
          [c.G.n, c.G.m, c.ptCrop.pDesc, c.ptRect.pDesc, c.hp] ∧
        LpRunRefBandCoreValid c w) _ _ _ _ _ _)
    (fun o _ => by
      dsimp only [Spec.withCost, lpRunRefBandSpec, refBandCoreSpec]
      apply iSup_le; intro ptRef
      apply iSup_le; intro surfCh
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (refBand_iSup5_le _ ptCrop ptRect hp_1 ptRef surfCh) le_rfl)
      have hCropEq : lpRunCropTabs I ptCrop = lpRunRefBandCropUsed c.cr c.ptCrop c.cropD * restC := by
        dsimp only [c]; exact hCropSplit
      have hRectEq : lpRunRectTabs I st ptRect = lpRunRefBandRectUsed c.rc2 c.ptRect c.rectD * restR := by
        dsimp only [c]; exact hRectSplit
      have hOutEq : lpRunRefBandTabs I st ptRef surfCh = lpRunRefBandOutTabs c.rb ptRef surfCh := by
        dsimp only [lpRunRefBandTabs, lpRunRefBandDesc, lpRunRefBandOutTabs, lpRunRefBandOutDesc, c]
      have hFitsEq : ptRef.Fits I st w = lpRunRefBandOutFits c.rb ptRef w := by
        dsimp only [LpRunRefBandPtrs.Fits, lpRunRefBandOutFits, c]
      have hOkEq : LpSurfChordOk (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)) surfCh =
          LpSurfChordOk c.rb surfCh := by
        dsimp only [c]
      rw [hCropEq, hRectEq, hOutEq, hFitsEq, hOkEq]
      exact refBand_post_conseq (fun h => ⟨rfl, h.2⟩) _ _ _ _ _)
  exact hTri st0 ω h hf k hPreMem' hd hin hok hw

end MinorDecomp
