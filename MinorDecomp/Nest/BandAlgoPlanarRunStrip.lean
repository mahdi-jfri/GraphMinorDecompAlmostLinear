/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunTabs
public import MinorDecomp.Nest.BandAlgoPlanarCertStrip
public import MinorDecomp.Wall.StripCutsAlgoSingle
import MinorDecomp.Nest.BandAlgoPlanarRunCropFacts
import all MinorDecomp.Nest.BandAlgoPlanarCertStrip
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 2a Strip Call of the Planar Lemma 10.7 Program (`lpRunStrip`)

Implements and specifies Call 11 of the planar Lemma 10.7 Word-RAM program (`bandPlanarPictureRun`):
between Stage (a) (`lpCropStage`, producing `lpRunCropTabs`) and Stage (b) (`lpRunRect`, consuming
`M_Z`, `Q_orig.encode`, and the unpacked strip hit tables).

- `lpRunStripHitMem`: unpacked memory footprint of `flatBlockHitOut` for `st : PlanarStripOut`,
  exposing `st.XQ`, `st.YQ`, `st.M_V`, `st.M_E`, `st.R_st.encode`, and the 8-word header directly
  for `bandStripPartTabs`.
- `lpRunStripInSz`, `lpRunStripSpace`, `lpRunStripCost`: exact input size, heap space, and
  explicit time bound (with the strip entry's cost `C I.p * lpRunStripInSz I` as a term).
- `lpRunStrip`: reads the 15 Stage (a) restriction pointers and lengths from the 49-word descriptor
  `lpRunCropDesc`, carves the 4-word pointer record `[mzOut, qOut, outBuf, newHp]`, `M_Z`,
  `Q_orig`, `outBuf`, and strip heap from `hp`, calls the single-family strip entry
  (`stripCutsSingleSpec w C`), writes the 4-word descriptor at `hp`, and returns `newHp`.
- `lpRunStripSpec`: preserves `Assn.list inPtr I.enc * lpRunCropTabs I ptCrop`, delivers a decoded
  strip output `st : PlanarStripOut` satisfying
  `PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st`
  for the Stage 1 restriction certificate `cc`, and owns `M_Z`, `Q_orig.encode` with its trailing
  block, `lpRunStripHitMem`, and `Assn.free newHp rem`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Unpacked memory footprint of `flatBlockHitOut` for a planar strip output `st : PlanarStripOut`
(storing `st.XQ` at `outBuf + 8`, `st.YQ` at `outBuf + 8 + S.sites.length`, `st.M_V`, `st.M_E`,
`origV`, `origE`, the 8-word header, and `Assn.list rPtr st.R_st.encode`). -/
def lpRunStripHitMem (outBuf newHp : ℕ) (S : Society) (st : PlanarStripOut)
    (rPtr : ℕ) : Assn :=
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let origV := subOrigV n (markPred st.M_V)
  let origE := maskOrigE S.graph st.M_E
  (outBuf ↦ st.XQ.length) * (outBuf + 1 ↦ st.YQ.length) *
  (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 5 ↦ rPtr) * (outBuf + 6 ↦ st.R_st.encode.length) * (outBuf + 7 ↦ newHp) *
  Assn.list (outBuf + 8) st.XQ * Assn.block (outBuf + 8 + st.XQ.length) (sLen - st.XQ.length) *
  Assn.list (outBuf + 8 + sLen) st.YQ *
  Assn.block (outBuf + 8 + sLen + st.YQ.length) (sLen - st.YQ.length) *
  Assn.list (outBuf + 8 + 2 * sLen) st.M_V *
  Assn.list (outBuf + 8 + 2 * sLen + n) st.M_E *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
  Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
  Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length) *
  Assn.list rPtr st.R_st.encode

/-- Input size of `stripCutsSingleSpec` on the Stage (a) restricted society, transaction, and
guards, matching `stripSingleInputSize` on `planarStripInput`. -/
noncomputable def lpRunStripInSz (I : Lemma107PlanarInput) : ℕ :=
  let cr := planarCropDet I
  let r0Len := if h : I.c + 1 < I.s then (I.C ⟨I.c + 1, h⟩).verts.length else 0
  stripSingleInputSize cr.S_g cr.P_crop r0Len cr.Gd_crop

/-- Free heap words (from `hp`) consumed by `lpRunStrip`: 4-word descriptor `[mzOut, qOut,
outBuf, newHp]` at `hp`, `M_Z` (`ng`), `Q_orig` buffer (`txLen`), `flatBlockOutSpace ng mg sLen`,
and `C I.p * lpRunStripInSz I` for `stripCutsSingle`. -/
noncomputable def lpRunStripSpace (C : ℕ → ℕ) (I : Lemma107PlanarInput) : ℕ :=
  let cr := planarCropDet I
  let ng := cr.S_g.graph.n
  let mg := cr.S_g.graph.m
  let sLen := cr.S_g.sites.length
  let txLen := cr.P_crop.encode.length
  4 + ng + txLen + flatBlockOutSpace ng mg sLen + C I.p * lpRunStripInSz I

/-- Explicit time bound of `lpRunStrip`, with the cost `C I.p * lpRunStripInSz I` of the
single-family strip entry as a term. -/
noncomputable def lpRunStripCost (C : ℕ → ℕ) (I : Lemma107PlanarInput) : ℕ :=
  C I.p * lpRunStripInSz I + 500

/-- Call 11 of the planar Lemma 10.7 program: reads the Stage (a) restriction pointers and lengths
from `pCropDesc`, allocates `M_Z`, `Q_orig`, `outBuf`, and strip heap from `hp + 4`, invokes the
single-family strip entry `stripP`, stores `[mzOut, qOut, outBuf, newHp]` at `hp .. hp + 3`, and
returns `newHp`. -/
wram_def lpRunStrip (stripP : ℕ) (pParam, n, pCropDesc, hp) {
  g := mem[pCropDesc + 15]
  sp := mem[pCropDesc + 16]
  r0Ptr := mem[pCropDesc + 17]
  xp := mem[pCropDesc + 23]
  yp := mem[pCropDesc + 24]
  tx := mem[pCropDesc + 25]
  gd := mem[pCropDesc + 26]
  mci := mem[pCropDesc + 27]
  sLen := mem[pCropDesc + 35]
  ng := mem[pCropDesc + 39]
  mg := mem[pCropDesc + 40]
  r0Len := mem[pCropDesc + 41]
  xLen := mem[pCropDesc + 42]
  yLen := mem[pCropDesc + 43]
  txLen := mem[pCropDesc + 44]
  mzOut := hp + 4
  qOut := mzOut + ng
  outBuf := qOut + txLen
  curHp := outBuf + 8 + 2 * sLen + 2 * ng + 2 * mg
  nTarget := 8 * n
  newHp := stripP(g, sp, sLen, xp, xLen, yp, yLen, tx, txLen, r0Ptr, r0Len, mci, gd,
    pParam, nTarget, mzOut, qOut, outBuf, curHp)
  mem[hp] := mzOut
  mem[hp + 1] := qOut
  mem[hp + 2] := outBuf
  mem[hp + 3] := newHp
  return newHp
}

/-- Specification of `lpRunStrip` (Call 11 of the planar Lemma 10.7 program).
Takes `Assn.list inPtr I.enc * lpRunCropTabs I ptCrop` and
`Assn.free hp (lpRunStripSpace C I + rem)` under `I.Pre lemma107PlanarD`. Preserves the input and
restriction tables, writes the 4-word pointer record `[mzOut, qOut, outBuf, newHp]` at `hp`, returns
`newHp`, and produces a decoded strip output `st : PlanarStripOut` satisfying the exact strip
postcondition `PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st`
for the Stage 1 restriction certificate `cc`, with its output tables in the form of
`stripCutsSingleSpec`'s postcondition. -/
noncomputable def lpRunStripSpec (w : ℕ) (C : ℕ → ℕ) :
    Spec (Lemma107PlanarInput × ℕ × LpRunCropPtrs × ℕ) where
  pre := fun (I, inPtr, ptCrop, rem) args =>
    ⨆ (hp : ℕ),
      ⌜args = [I.p, I.n, ptCrop.pDesc, hp] ∧
        I.Pre lemma107PlanarD ∧
        inPtr + I.enc.length < 2 ^ w ∧
        ptCrop.Fits I w ∧
        hp + lpRunStripSpace C I + rem < 2 ^ w⌝ *
      Assn.list inPtr I.enc *
      lpRunCropTabs I ptCrop *
      Assn.free hp (lpRunStripSpace C I + rem)
  post := fun (I, inPtr, ptCrop, rem) args ret =>
    ⨆ (hp : ℕ) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (st : PlanarStripOut),
      let cr := planarCropDet I
      ⌜args = [I.p, I.n, ptCrop.pDesc, hp] ∧
        ret = newHp ∧
        hp + 4 < 2 ^ w ∧
        mzOut = hp + 4 ∧
        qOut = mzOut + cr.S_g.graph.n ∧
        outBuf = qOut + cr.P_crop.encode.length ∧
        newHp ≤ hp + lpRunStripSpace C I ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        qOut + st.Q_orig.encode.length < 2 ^ w ∧
        outBuf + 8 + 2 * cr.S_g.sites.length + cr.S_g.graph.n + cr.S_g.graph.m < 2 ^ w ∧
        (∃ cc : PlanarCropCert I,
          PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st)⌝ *
      Assn.list inPtr I.enc *
      lpRunCropTabs I ptCrop *
      Assn.list hp [mzOut, qOut, outBuf, newHp] *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      Assn.block (qOut + st.Q_orig.encode.length)
        (cr.P_crop.encode.length - st.Q_orig.encode.length) *
      lpRunStripHitMem outBuf newHp cr.S_g st rPtr *
      Assn.free newHp rem

/-- Unpack `flatBlockHitOut` from `stripCutsSingleSpec.post` into the eight pure facts of
`PlanarStripPost` and `lpRunStripHitMem`. -/
theorem lpRunStripHitOut_unpack (outBuf newHp : ℕ) (S : Society) (Z : Finset ℕ) (Q : Transaction)
    (M_Z : List ℕ) (Q_orig : Transaction) (XQ YQ : List ℕ) :
    flatBlockHitOut outBuf newHp S Z Q XQ YQ =
      ⨆ (M_V : List ℕ) (M_E : List ℕ) (R_st : Rendition) (rPtr : ℕ),
        let n := S.graph.n
        let m := S.graph.m
        let SZ := deleteVertsSociety S Z
        let S_st := stripRenumberedSociety S.graph M_V M_E XQ YQ
        let origV := subOrigV n (markPred M_V)
        let origE := maskOrigE S.graph M_E
        ⌜M_V.length = n ∧ M_E.length = m ∧
          (∀ v < n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q XQ YQ).verts) ∧
          (∀ e < m, M_E.getD e 0 ≠ 0 ↔
            ∃ (_ : edgeMissesZ S.graph Z e = true),
              delEdgeNewId S.graph Z e ∈ (stripSubgraph SZ Q XQ YQ).edges) ∧
          R_st.IsRendition S_st ∧ R_st.IsOrdinary ∧
          (liftRendition origV origE R_st).IsRenditionOn S.graph
            (stripSubgraph SZ Q XQ YQ).verts {e | e < m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ) ∧
          (liftRendition origV origE R_st).IsOrdinary⌝ *
        lpRunStripHitMem outBuf newHp S ⟨M_Z, Q_orig, XQ, YQ, M_V, M_E, R_st⟩ rPtr := by
  unfold flatBlockHitOut lpRunStripHitMem
  refine iSup_congr fun M_V => iSup_congr fun M_E => iSup_congr fun R_st => iSup_congr fun rPtr => ?_
  dsimp only
  simp only [mul_assoc]

end

/-! ## Private Helpers -/

private lemma lpRunStrip_tx_paths_succ_le_encode (T : Transaction) :
    T.paths.length + 1 ≤ T.encode.length := by
  have hflat : ∀ ps : List Path, ps.length ≤ (ps.flatMap Path.encode).length := by
    intro ps
    induction ps with
    | nil => simp
    | cons P rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hP : 2 ≤ P.encode.length := by simp [Path.encode, encList]; wr_omega
      wr_omega
  have := hflat T.paths
  simp only [Transaction.encode, List.length_cons]
  wr_omega

private lemma lpRunStrip_sites_len (I : Lemma107PlanarInput) :
    (planarCropDet I).S_g.sites.length = (planarCropDet I).Ω_g.length := by
  dsimp only [planarCropDet, compactSocietyDet]
  exact List.length_map _

private lemma lpRunStrip_r0Verts_eq {I : Lemma107PlanarInput} (cc : PlanarCropCert I) (rem : ℕ) :
    let cr := planarCropDet I
    let r0 := I.c + 1
    let r0Verts := (if h : r0 < I.s then (I.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
    let x := planarStripInput cc cr.Gd_crop cr.mCI0 rem
    r0Verts = (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts ∧
    (if h : r0 < I.s then (I.C ⟨r0, h⟩).verts.length else 0) =
      (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length := by
  have hg_lt : I.c + Wall.lemma106L I.p + 1 < I.s := bandStep_g_lt cc.hn cc.hc_room
  have hr0 : I.c + 1 < I.s := by
    have : 0 < Wall.lemma106L I.p := by simp [Wall.lemma106L]
    wr_omega
  have hC0 : (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem).C
        ⟨0, by simp [Wall.lemma106L]⟩ =
      pullCycle cc.rc.vInv cc.rc.eInv (I.C ⟨I.c + 1, hr0⟩) := by
    dsimp only [planarStripInput]
    rw [cc.rc.hC_sub]
  have hverts : (if h : I.c + 1 < I.s then (I.C ⟨I.c + 1, h⟩).verts else []).map
      (fun v => (planarCropDet I).vInv.getD v 0) =
      ((planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem).C
        ⟨0, by simp [Wall.lemma106L]⟩).verts := by
    rw [dite_eq_left hr0, hC0]
    dsimp only [pullCycle]
    apply List.map_congr_left
    intro v hv
    have hvlt : v < I.S.graph.n := (I.hN.grounded ⟨I.c + 1, hr0⟩).1.2.2.2.2.1 v hv
    exact cc.hvInv_getD v hvlt
  refine ⟨hverts, ?_⟩
  rw [dite_eq_left hr0, hC0]
  simp [pullCycle]

private lemma lpRunStrip_inSz_eq {I : Lemma107PlanarInput} (cc : PlanarCropCert I) (rem : ℕ) :
    let cr := planarCropDet I
    let x := planarStripInput cc cr.Gd_crop cr.mCI0 rem
    stripSingleInputSize x.S x.P (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards =
      lpRunStripInSz I := by
  have hr0 := (lpRunStrip_r0Verts_eq cc rem).2
  change stripSingleInputSize cc.rc.S_g (planarCropTx cc.rc cc.bRay)
      ((planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem).C
        ⟨0, by simp [Wall.lemma106L]⟩).verts.length
      (planarCropDet I).Gd_crop = lpRunStripInSz I
  dsimp only [lpRunStripInSz]
  rw [← cc.hS_g_eq, ← cc.hP_crop_eq, ← hr0]

private noncomputable def lpRunStrip_cropTabsRest (I : Lemma107PlanarInput)
    (pt : LpRunCropPtrs) : Assn :=
  let cr := planarCropDet I
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  Assn.list pt.pOmG cr.Ω_g *
  Assn.list pt.pVMask cr.vMask_g *
  Assn.list pt.pEMask cr.eMask_g *
  Assn.list pt.pOutT0 (mapT0Table cr.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table cr.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table cr.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc cr.M_out) *
  Assn.list pt.pOutFace (cr.outerCells.map Cell.face) *
  Assn.list pt.pOutNp (cr.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOutPF ops.flatten *
  Assn.list pt.pOutPO (csrListOffs ops) *
  Assn.list pt.pOutVF ovs.flatten *
  Assn.list pt.pOutVO (csrListOffs ovs) *
  Assn.list pt.pOutEF oes.flatten *
  Assn.list pt.pOutEO (csrListOffs oes) *
  Assn.list pt.pKeptV cr.keptV *
  Assn.list pt.pKeptE cr.keptE *
  Assn.list pt.pBRay cr.bRay *
  Assn.list pt.pBX0 cr.bX0 *
  Assn.list pt.pBY0 cr.bY0

private theorem lpRunStrip_cropTabs_split (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    let cr := planarCropDet I
    let r0 := I.c + 1
    let r0Verts := (if h : r0 < I.s then (I.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
    lpRunCropTabs I pt =
      Assn.list pt.pDesc (lpRunCropDesc I pt) *
      Assn.list pt.pSgG cr.S_g.graph.encode *
      Assn.list pt.pSgSites cr.S_g.sites *
      Assn.list pt.pR0Verts r0Verts *
      Assn.list pt.pXsub cr.X_sub *
      Assn.list pt.pYsub cr.Y_sub *
      Assn.list pt.pPcrop cr.P_crop.encode *
      Assn.list pt.pGdcrop cr.Gd_crop.encode *
      Assn.list pt.pMCI0 cr.mCI0 *
      lpRunStrip_cropTabsRest I pt := by
  apply le_antisymm <;> (dsimp only [lpRunCropTabs, lpRunStrip_cropTabsRest]; sep_entail)

private theorem lpRunStrip_free4 (a : ℕ) :
    Assn.free a 4 = (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) := by
  have h1 : Assn.free a 4 = Assn.list a [0, 0, 0, 0] := rfl
  rw [h1]
  simp only [Assn.list, mul_one, mul_assoc]

private theorem lpRunStrip_list4 (a x0 x1 x2 x3 : ℕ) :
    Assn.list a [x0, x1, x2, x3] =
      (a ↦ x0) * (a + 1 ↦ x1) * (a + 2 ↦ x2) * (a + 3 ↦ x3) := by
  simp only [Assn.list, mul_one, mul_assoc]

private theorem lpRunStrip_free_split (hp ng txLen fb spc rem : ℕ) :
    Assn.free hp (4 + ng + txLen + fb + spc + rem) ≤
      ((hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0)) *
      Assn.free (hp + 4) ng *
      Assn.free (hp + 4 + ng) txLen *
      Assn.block (hp + 4 + ng + txLen) fb *
      Assn.free (hp + 4 + ng + txLen + fb) (spc + rem) := by
  have h1 : 4 + ng + txLen + fb + spc + rem = 4 + (ng + (txLen + (fb + (spc + rem)))) := by wr_omega
  rw [h1, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  rw [lpRunStrip_free4 hp]
  have hblk : Assn.free (hp + 4 + ng + txLen) fb ≤ Assn.block (hp + 4 + ng + txLen) fb :=
    Assn.free_le_block _ _
  have hmul :
      ((hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0)) *
      (Assn.free (hp + 4) ng *
        (Assn.free (hp + 4 + ng) txLen *
          (Assn.free (hp + 4 + ng + txLen) fb *
            Assn.free (hp + 4 + ng + txLen + fb) (spc + rem)))) ≤
      ((hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0)) *
      (Assn.free (hp + 4) ng *
        (Assn.free (hp + 4 + ng) txLen *
          (Assn.block (hp + 4 + ng + txLen) fb *
            Assn.free (hp + 4 + ng + txLen + fb) (spc + rem)))) :=
    Assn.mul_le_mul_of_le le_rfl
      (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le hblk le_rfl)))
  refine le_trans hmul ?_
  sep_entail

private theorem lpRunStrip_list49_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
     a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43
     a44 a45 a46 a47 a48 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48]
    ∃ (_ : L.length = 49),
      L[15]'(by wr_omega) = a15 ∧ L[16]'(by wr_omega) = a16 ∧ L[17]'(by wr_omega) = a17 ∧
      L[23]'(by wr_omega) = a23 ∧ L[24]'(by wr_omega) = a24 ∧ L[25]'(by wr_omega) = a25 ∧
      L[26]'(by wr_omega) = a26 ∧ L[27]'(by wr_omega) = a27 ∧ L[35]'(by wr_omega) = a35 ∧
      L[39]'(by wr_omega) = a39 ∧ L[40]'(by wr_omega) = a40 ∧ L[41]'(by wr_omega) = a41 ∧
      L[42]'(by wr_omega) = a42 ∧ L[43]'(by wr_omega) = a43 ∧ L[44]'(by wr_omega) = a44 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lpRunStrip_cropDesc_slots (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    let cr := planarCropDet I
    let r0 := I.c + 1
    let r0Len := if h : r0 < I.s then (I.C ⟨r0, h⟩).verts.length else 0
    ∃ (D : List ℕ) (_ : D.length = 49),
      D = lpRunCropDesc I pt ∧
      D[15]'(by wr_omega) = pt.pSgG ∧ D[16]'(by wr_omega) = pt.pSgSites ∧
      D[17]'(by wr_omega) = pt.pR0Verts ∧ D[23]'(by wr_omega) = pt.pXsub ∧
      D[24]'(by wr_omega) = pt.pYsub ∧ D[25]'(by wr_omega) = pt.pPcrop ∧
      D[26]'(by wr_omega) = pt.pGdcrop ∧ D[27]'(by wr_omega) = pt.pMCI0 ∧
      D[35]'(by wr_omega) = cr.S_g.sites.length ∧
      D[39]'(by wr_omega) = cr.S_g.graph.n ∧ D[40]'(by wr_omega) = cr.S_g.graph.m ∧
      D[41]'(by wr_omega) = r0Len ∧ D[42]'(by wr_omega) = cr.X_sub.length ∧
      D[43]'(by wr_omega) = cr.Y_sub.length ∧ D[44]'(by wr_omega) = cr.P_crop.encode.length := by
  obtain ⟨hL, h15, h16, h17, h23, h24, h25, h26, h27, h35, h39, h40, h41, h42, h43, h44⟩ :=
    lpRunStrip_list49_slots pt.pOmG pt.pVMask pt.pEMask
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
  exact ⟨lpRunCropDesc I pt, hL, rfl, h15, h16, h17, h23, h24, h25, h26, h27,
    h35.trans (lpRunStrip_sites_len I).symm, h39, h40, h41, h42, h43, h44⟩

/-! ## Private Body Execution -/

/-- Symbolic execution of `lpRunStrip`'s body with `x : StripCutsSingleInput`, `D : List ℕ`, and
frames `F1, F2 : Assn` kept opaque so `sep_step` never unfolds `planarCropDet` or
`Lemma107PlanarInput`. -/
private theorem lpRunStrip_body {w : ℕ} {C : ℕ → ℕ} {p : Program} {stripP : ℕ}
    (hStrip : Meets w p stripP (stripCutsSingleSpec w C))
    (x : StripCutsSingleInput) (n pCropDesc hp : ℕ)
    (gP spP r0P xpP ypP txP gdP mciP : ℕ)
    (D : List ℕ) (hDL : D.length = 49)
    (hd15 : D[15]'(by wr_omega) = gP) (hd16 : D[16]'(by wr_omega) = spP)
    (hd17 : D[17]'(by wr_omega) = r0P) (hd23 : D[23]'(by wr_omega) = xpP)
    (hd24 : D[24]'(by wr_omega) = ypP) (hd25 : D[25]'(by wr_omega) = txP)
    (hd26 : D[26]'(by wr_omega) = gdP) (hd27 : D[27]'(by wr_omega) = mciP)
    (hd35 : D[35]'(by wr_omega) = x.S.sites.length)
    (hd39 : D[39]'(by wr_omega) = x.S.graph.n)
    (hd40 : D[40]'(by wr_omega) = x.S.graph.m)
    (hd41 : D[41]'(by wr_omega) = (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length)
    (hd42 : D[42]'(by wr_omega) = x.X.length)
    (hd43 : D[43]'(by wr_omega) = x.Y.length)
    (hd44 : D[44]'(by wr_omega) = x.P.encode.length)
    (hnTarget : x.nTarget = 8 * n)
    (h8n : 8 * n < 2 ^ w)
    (_hDescFit : pCropDesc + 49 < 2 ^ w)
    (hHpFit :
      let ng := x.S.graph.n; let mg := x.S.graph.m; let sLen := x.S.sites.length
      let fb := flatBlockOutSpace ng mg sLen
      let inSz := stripSingleInputSize x.S x.P (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards
      hp + (4 + ng + x.P.encode.length + fb + C x.p * inSz) + x.rem < 2 ^ w)
    (hxPre : StripCutsSinglePre x)
    (hxFit :
      let ng := x.S.graph.n; let mg := x.S.graph.m; let sLen := x.S.sites.length
      let mzOut := hp + 4
      let qOut := mzOut + ng
      let outBuf := qOut + x.P.encode.length
      let curHp := outBuf + flatBlockOutSpace ng mg sLen
      StripCutsSingleFit w C x gP spP xpP ypP txP r0P mciP gdP mzOut qOut outBuf curHp)
    (F1 F2 : Assn) (Q : Outcome → Regs → Assn)
    (hQ : ∀ (newHp rPtr : ℕ) (M_Z : List ℕ) (Q_orig : Transaction)
      (XQ YQ M_V M_E : List ℕ) (R_st : Rendition) (regs : Regs),
      let ng := x.S.graph.n; let mg := x.S.graph.m; let sLen := x.S.sites.length
      let mzOut := hp + 4
      let qOut := mzOut + ng
      let outBuf := qOut + x.P.encode.length
      let curHp := outBuf + flatBlockOutSpace ng mg sLen
      let inSz := stripSingleInputSize x.S x.P (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards
      let Z : Finset ℕ := (Finset.range ng).filter fun v => M_Z.getD v 0 ≠ 0
      let SZ := deleteVertsSociety x.S Z
      let Q_tx := canonicalLiftTx x.S.graph Z Q_orig
      let S_st := stripRenumberedSociety x.S.graph M_V M_E XQ YQ
      let origV := subOrigV ng (markPred M_V)
      let origE := maskOrigE x.S.graph M_E
      newHp ≤ curHp + C x.p * inSz →
      StripCutsSinglePost x M_Z Q_orig XQ YQ →
      M_V.length = ng → M_E.length = mg →
      (∀ v < ng, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q_tx XQ YQ).verts) →
      (∀ e < mg, M_E.getD e 0 ≠ 0 ↔
        ∃ (_ : edgeMissesZ x.S.graph Z e = true),
          delEdgeNewId x.S.graph Z e ∈ (stripSubgraph SZ Q_tx XQ YQ).edges) →
      R_st.IsRendition S_st → R_st.IsOrdinary →
      (liftRendition origV origE R_st).IsRenditionOn x.S.graph
        (stripSubgraph SZ Q_tx XQ YQ).verts {e | e < mg ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ) →
      (liftRendition origV origE R_st).IsOrdinary →
      F1 * Assn.list pCropDesc D *
      Assn.list gP x.S.graph.encode * Assn.list spP x.S.sites *
      Assn.list r0P (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts *
      Assn.list xpP x.X * Assn.list ypP x.Y * Assn.list txP x.P.encode *
      Assn.list gdP x.guards.encode * Assn.list mciP x.M_CI0 * F2 *
      Assn.list hp [mzOut, qOut, outBuf, newHp] *
      Assn.list mzOut M_Z *
      Assn.list qOut Q_orig.encode *
      Assn.block (qOut + Q_orig.encode.length) (x.P.encode.length - Q_orig.encode.length) *
      lpRunStripHitMem outBuf newHp x.S ⟨M_Z, Q_orig, XQ, YQ, M_V, M_E, R_st⟩ rPtr *
      Assn.free newHp x.rem * Assn.gc ≤ Q (Outcome.returned newHp) regs * Assn.gc) :
    let ng := x.S.graph.n; let mg := x.S.graph.m; let sLen := x.S.sites.length
    let fb := flatBlockOutSpace ng mg sLen
    let inSz := stripSingleInputSize x.S x.P (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards
    let names := ["pParam", "n", "pCropDesc", "hp",
      "g", "sp", "r0Ptr", "xp", "yp", "tx", "gd", "mci",
      "sLen", "ng", "mg", "r0Len", "xLen", "yLen", "txLen",
      "mzOut", "qOut", "outBuf", "curHp", "nTarget", "newHp"]
    let args := [x.p, n, pCropDesc, hp,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0]
    let Hs : List Assn :=
      [F1, Assn.list pCropDesc D,
       Assn.list gP x.S.graph.encode, Assn.list spP x.S.sites,
       Assn.list r0P (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts,
       Assn.list xpP x.X, Assn.list ypP x.Y, Assn.list txP x.P.encode,
       Assn.list gdP x.guards.encode, Assn.list mciP x.M_CI0, F2,
       (hp ↦ 0), (hp + 1 ↦ 0), (hp + 2 ↦ 0), (hp + 3 ↦ 0),
       Assn.free (hp + 4) ng,
       Assn.free (hp + 4 + ng) x.P.encode.length,
       Assn.block (hp + 4 + ng + x.P.encode.length) fb,
       Assn.free (hp + 4 + ng + x.P.encode.length + fb) (C x.p * inSz + x.rem)]
    SE w p names args (↑(C x.p * inSz + 500)) Hs (lpRunStrip stripP) Q := by
  dsimp only [lpRunStrip]
  dsimp only [flatBlockOutSpace] at hHpFit
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [hd15, hd16, hd17, hd23, hd24, hd25, hd26, hd27,
    hd35, hd39, hd40, hd41, hd42, hd43, hd44]
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hcurHp_eq : curHp =
      hp + 4 + x.S.graph.n + x.P.encode.length +
        flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length := by
    dsimp only [flatBlockOutSpace]; wr_omega
  rw [hcurHp_eq, ← hnTarget]
  sep_step from x with hnewHp_le hPost
  sep_apply (lpRunStripHitOut_unpack _ _ _ _ _ M_Z Q_orig)
  have hMV_len : M_V.length = x.S.graph.n := by assumption
  have hME_len : M_E.length = x.S.graph.m := by assumption
  have hMV_iff :
      let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
      let SZ := deleteVertsSociety x.S Z
      let Q_tx := canonicalLiftTx x.S.graph Z Q_orig
      ∀ v < x.S.graph.n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q_tx XQ YQ).verts := by
    assumption
  have hME_iff :
      let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
      let SZ := deleteVertsSociety x.S Z
      let Q_tx := canonicalLiftTx x.S.graph Z Q_orig
      ∀ e < x.S.graph.m, M_E.getD e 0 ≠ 0 ↔
        ∃ (_ : edgeMissesZ x.S.graph Z e = true),
          delEdgeNewId x.S.graph Z e ∈ (stripSubgraph SZ Q_tx XQ YQ).edges := by
    assumption
  have hR_rend : R_st.IsRendition (stripRenumberedSociety x.S.graph M_V M_E XQ YQ) := by assumption
  have hR_ord : R_st.IsOrdinary := by assumption
  have hR_lift_rend :
      let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
      let SZ := deleteVertsSociety x.S Z
      let Q_tx := canonicalLiftTx x.S.graph Z Q_orig
      (liftRendition (subOrigV x.S.graph.n (markPred M_V)) (maskOrigE x.S.graph M_E) R_st).IsRenditionOn
        x.S.graph (stripSubgraph SZ Q_tx XQ YQ).verts
        {e | e < x.S.graph.m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ) := by assumption
  have hR_lift_ord :
      (liftRendition (subOrigV x.S.graph.n (markPred M_V)) (maskOrigE x.S.graph M_E) R_st).IsOrdinary := by
    assumption
  have hnewHp_lt : newHp < 2 ^ w := by
    have : flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length =
        8 + 2 * x.S.sites.length + 2 * x.S.graph.n + 2 * x.S.graph.m := rfl
    wr_omega
  sep_step; sep_step; sep_step; sep_step
  sep_step
  dsimp only at hQ
  refine le_trans ?_ (hQ newHp rPtr M_Z Q_orig XQ YQ M_V M_E R_st _ hnewHp_le hPost
    hMV_len hME_len hMV_iff hME_iff hR_rend hR_ord hR_lift_rend hR_lift_ord)
  rw [lpRunStrip_list4]
  sep_entail

/-! ## Main Verification Theorem (`lpRunStrip_meets`) -/

public section

/-- **Verification of `lpRunStrip`:** builds the single-family strip input directly from the
Stage (a) tables `lpRunCropTabs`, calls the single-family strip entry (`stripCutsSingleSpec w C`),
stores the 4-word pointer record `[mzOut, qOut, outBuf, newHp]` at `hp`, and delivers
`PlanarStripPost` (matching `planarPictureDet_certifies`) together with the unpacked
`lpRunStripHitMem` in explicit time `C I.p * lpRunStripInSz I + 500`. -/
theorem lpRunStrip_meets {w : ℕ} {C : ℕ → ℕ} {p : Program} {fn stripP : ℕ}
    (hproc : p.procs[fn]? = some (lpRunStrip stripP))
    (hStrip : Meets w p stripP (stripCutsSingleSpec w C)) :
    Meets w p fn ((lpRunStripSpec w C).withCost fun x _ => lpRunStripCost C x.1) := by
  sep_enter ⟨I, inPtr, ptCrop, rem⟩ with hpre hInFit hCropFit hHpFit
  dsimp only [lpRunStripCost, lpRunStripSpace] at hHpFit ⊢
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  let cc := rf.cc
  let x := planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem
  have hxPre : StripCutsSinglePre x := rf.hstrip_pre rem
  have hr0 := lpRunStrip_r0Verts_eq cc rem
  have hinSz := lpRunStrip_inSz_eq cc rem
  have hSg : x.S = (planarCropDet I).S_g := cc.hS_g_eq.symm
  have hX : x.X = (planarCropDet I).X_sub := cc.hX_sub_eq.symm
  have hY : x.Y = (planarCropDet I).Y_sub := cc.hY_sub_eq.symm
  have hP : x.P = (planarCropDet I).P_crop := cc.hP_crop_eq.symm
  have hGd : x.guards = (planarCropDet I).Gd_crop := rfl
  have hMCI_len : x.M_CI0.length = x.S.graph.n := hxPre.holds.2.2.2.2.2.2.2.2.2.2.2.1
  -- Extract word-size bounds from `ptCrop.Fits I w` and `hHpFit`.
  have hDescFit : ptCrop.pDesc + 49 < 2 ^ w := hCropFit.1
  have hSgGFit : ptCrop.pSgG + x.S.graph.encode.length < 2 ^ w := by
    rw [hSg]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSgSitesFit : ptCrop.pSgSites + x.S.sites.length < 2 ^ w := by
    rw [hSg]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR0Fit : ptCrop.pR0Verts + (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length < 2 ^ w := by
    rw [← hr0.2]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXFit : ptCrop.pXsub + x.X.length < 2 ^ w := by
    rw [hX]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYFit : ptCrop.pYsub + x.Y.length < 2 ^ w := by
    rw [hY]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPFit : ptCrop.pPcrop + x.P.encode.length < 2 ^ w := by
    rw [hP]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGdFit : ptCrop.pGdcrop + x.guards.encode.length < 2 ^ w := by
    rw [hGd]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMCIFit : ptCrop.pMCI0 + x.S.graph.n < 2 ^ w := by
    rw [← hMCI_len]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hPpaths_fit : x.P.paths.length + 1 < 2 ^ w := by
    have := lpRunStrip_tx_paths_succ_le_encode x.P; wr_omega
  have h8n_fit : 8 * I.n < 2 ^ w := by
    have hord : lemma106A I.p * (8 * I.n) ≤ x.P.paths.length := hxPre.holds.2.2.2.2.2.1
    have ha : 1 ≤ lemma106A I.p := by dsimp only [lemma106A, lemma106B]; wr_omega
    have h1 : 1 * (8 * I.n) ≤ lemma106A I.p * (8 * I.n) := Nat.mul_le_mul_right _ ha
    wr_omega
  have hHpFit_x :
      let ng := x.S.graph.n; let mg := x.S.graph.m; let sLen := x.S.sites.length
      let fb := flatBlockOutSpace ng mg sLen
      let inSz := stripSingleInputSize x.S x.P (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards
      hp + (4 + ng + x.P.encode.length + fb + C x.p * inSz) + x.rem < 2 ^ w := by
    dsimp only
    have hp_eq : x.p = I.p := rfl
    have hrem_eq : x.rem = rem := rfl
    rw [hinSz, hp_eq, hrem_eq, hSg, hP]; exact hHpFit
  have hxFit :
      let ng := x.S.graph.n; let mg := x.S.graph.m; let sLen := x.S.sites.length
      let mzOut := hp + 4
      let qOut := mzOut + ng
      let outBuf := qOut + x.P.encode.length
      let curHp := outBuf + flatBlockOutSpace ng mg sLen
      StripCutsSingleFit w C x ptCrop.pSgG ptCrop.pSgSites ptCrop.pXsub ptCrop.pYsub ptCrop.pPcrop
        ptCrop.pR0Verts ptCrop.pMCI0 ptCrop.pGdcrop mzOut qOut outBuf curHp :=
    ⟨⟨hSgGFit, hSgSitesFit, hXFit, hYFit, hPFit, hR0Fit, hMCIFit, hGdFit,
      by dsimp only at hHpFit_x ⊢; wr_omega,
      by dsimp only at hHpFit_x ⊢; wr_omega,
      by dsimp only at hHpFit_x ⊢; wr_omega,
      by dsimp only at hHpFit_x ⊢; wr_omega,
      hPpaths_fit, by wr_omega⟩⟩
  -- Split `lpRunCropTabs`, unpack descriptor slots, split heap, and run body.
  obtain ⟨D, hDL, hD, hd15, hd16, hd17, hd23, hd24, hd25, hd26, hd27,
    hd35, hd39, hd40, hd41, hd42, hd43, hd44⟩ := lpRunStrip_cropDesc_slots I ptCrop
  have hd35' : D[35]'(by wr_omega) = x.S.sites.length := hd35.trans (by rw [hSg])
  have hd39' : D[39]'(by wr_omega) = x.S.graph.n := hd39.trans (by rw [hSg])
  have hd40' : D[40]'(by wr_omega) = x.S.graph.m := hd40.trans (by rw [hSg])
  have hd41' : D[41]'(by wr_omega) = (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length :=
    hd41.trans hr0.2
  have hd42' : D[42]'(by wr_omega) = x.X.length := hd42.trans (by rw [hX])
  have hd43' : D[43]'(by wr_omega) = x.Y.length := hd43.trans (by rw [hY])
  have hd44' : D[44]'(by wr_omega) = x.P.encode.length := hd44.trans (by rw [hP])
  sep_apply (lpRunStrip_cropTabs_split I ptCrop)
  sep_apply (show Assn.list ptCrop.pDesc (lpRunCropDesc I ptCrop) = Assn.list ptCrop.pDesc D by
    rw [← hD])
  sep_apply (show Assn.list ptCrop.pSgG (planarCropDet I).S_g.graph.encode =
      Assn.list ptCrop.pSgG x.S.graph.encode by rw [hSg])
  sep_apply (show Assn.list ptCrop.pSgSites (planarCropDet I).S_g.sites =
      Assn.list ptCrop.pSgSites x.S.sites by rw [hSg])
  sep_apply (show Assn.list ptCrop.pR0Verts
        ((if h : I.c + 1 < I.s then (I.C ⟨I.c + 1, h⟩).verts else []).map
          fun v => (planarCropDet I).vInv.getD v 0) =
      Assn.list ptCrop.pR0Verts (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts by rw [hr0.1])
  sep_apply (show Assn.list ptCrop.pXsub (planarCropDet I).X_sub =
      Assn.list ptCrop.pXsub x.X by rw [hX])
  sep_apply (show Assn.list ptCrop.pYsub (planarCropDet I).Y_sub =
      Assn.list ptCrop.pYsub x.Y by rw [hY])
  sep_apply (show Assn.list ptCrop.pPcrop (planarCropDet I).P_crop.encode =
      Assn.list ptCrop.pPcrop x.P.encode by rw [hP])
  sep_apply (show Assn.free hp
        (4 + (planarCropDet I).S_g.graph.n + (planarCropDet I).P_crop.encode.length +
          flatBlockOutSpace (planarCropDet I).S_g.graph.n (planarCropDet I).S_g.graph.m
            (planarCropDet I).S_g.sites.length +
          C I.p * lpRunStripInSz I + rem) =
      Assn.free hp (4 + x.S.graph.n + x.P.encode.length +
        flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length +
        C x.p * stripSingleInputSize x.S x.P (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards +
        x.rem) by
    have hp_eq : x.p = I.p := rfl
    have hrem_eq : x.rem = rem := rfl
    rw [hinSz, hp_eq, hrem_eq, hSg, hP])
  sep_apply (lpRunStrip_free_split hp x.S.graph.n x.P.encode.length
    (flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length)
    (C x.p * stripSingleInputSize x.S x.P (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards)
    x.rem)
  have hCostEq :
      (↑(C I.p * lpRunStripInSz I + 500) : ℤ) =
        ↑(C x.p * stripSingleInputSize x.S x.P
          (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards + 500) := by
    have hp_eq : x.p = I.p := rfl
    rw [hinSz, hp_eq]
  rw [hCostEq]
  refine lpRunStrip_body hStrip x I.n ptCrop.pDesc hp
    ptCrop.pSgG ptCrop.pSgSites ptCrop.pR0Verts ptCrop.pXsub ptCrop.pYsub
    ptCrop.pPcrop ptCrop.pGdcrop ptCrop.pMCI0 D hDL
    hd15 hd16 hd17 hd23 hd24 hd25 hd26 hd27
    hd35' hd39' hd40' hd41' hd42' hd43' hd44'
    rfl h8n_fit hDescFit hHpFit_x hxPre hxFit
    (Assn.list inPtr I.enc) (lpRunStrip_cropTabsRest I ptCrop) _ ?_
  intro newHp rPtr M_Z Q_orig XQ YQ M_V M_E R_st regs
  dsimp only
  intro hnewHp_le hPost hMV_len hME_len hMV_iff hME_iff hR_rend hR_ord hR_lift_rend hR_lift_ord
  let st : PlanarStripOut := ⟨M_Z, Q_orig, XQ, YQ, M_V, M_E, R_st⟩
  have hPlanarPost : PlanarStripPost x st :=
    ⟨hPost, hMV_len, hME_len, hMV_iff, hME_iff, hR_rend, hR_ord, hR_lift_rend, hR_lift_ord⟩
  have hMZ_len : M_Z.length = x.S.graph.n := hPost.holds.1
  have hQ_enc : Q_orig.encode.length ≤ x.P.encode.length := hPost.holds.2.2.2.2.2.1
  have hnewHp_spc : newHp ≤ hp + lpRunStripSpace C I := by
    dsimp only [lpRunStripSpace]
    have hp_eq : x.p = I.p := rfl
    rw [hinSz, hp_eq, hSg, hP] at hnewHp_le
    wr_omega
  have hhp4_fit : hp + 4 < 2 ^ w := by wr_omega
  have hmz_fit : (hp + 4) + st.M_Z.length < 2 ^ w := by
    change (hp + 4) + M_Z.length < 2 ^ w; rw [hMZ_len, hSg]; wr_omega
  have hq_fit : (hp + 4 + (planarCropDet I).S_g.graph.n) + st.Q_orig.encode.length < 2 ^ w := by
    change (hp + 4 + (planarCropDet I).S_g.graph.n) + Q_orig.encode.length < 2 ^ w
    rw [hP] at hQ_enc; wr_omega
  have hout_fit :
      (hp + 4 + (planarCropDet I).S_g.graph.n + (planarCropDet I).P_crop.encode.length) + 8 +
        2 * (planarCropDet I).S_g.sites.length + (planarCropDet I).S_g.graph.n +
        (planarCropDet I).S_g.graph.m < 2 ^ w := by
    dsimp only [flatBlockOutSpace] at hHpFit ⊢; wr_omega
  have hPostEx : ∃ cc : PlanarCropCert I,
      PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st :=
    ⟨cc, hPlanarPost⟩
  dsimp only [Spec.withCost, lpRunStripSpec]
  rw [lpRunStrip_cropTabs_split I ptCrop, ← hD, hSg, hX, hY, hP, hr0.1]
  dsimp only [x, planarStripInput]
  sep_exists hp, (hp + 4), (hp + 4 + (planarCropDet I).S_g.graph.n),
    (hp + 4 + (planarCropDet I).S_g.graph.n + (planarCropDet I).P_crop.encode.length),
    newHp, rPtr, st

end

end MinorDecomp
