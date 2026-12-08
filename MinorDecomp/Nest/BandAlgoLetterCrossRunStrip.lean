/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunRectDesc
public import MinorDecomp.Nest.BandAlgoLetterCrossCertStrip
import all MinorDecomp.Nest.BandAlgoLetterCrossCertStrip
public import MinorDecomp.Wall.StripCutsCrosscapAlgo
import MinorDecomp.Nest.BandAlgoLetterCrossRunRectFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 2a Strip Call of the Crosscap Lemma 10.7 Program (`lcRunStrip`)

Implements and specifies Call 11 of the crosscap Lemma 10.7 Word-RAM program
(`bandLetterCrossRun`): between Stage (a) (`lcRunCrop`, producing `lcRunCropTabs`) and
Stage (b) (`lcRunRect`, consuming `M_Z`, `Q_orig.encode`, and `lcRunStripHitMem`).

- `lcRunStripInSz`, `lcRunStripSpace`, `lcRunStripCost`: exact input size, heap space, and
  explicit time bound (with the strip entry's cost `C idx.p * lcRunStripInSz idx` as a term).
- `lcRunStrip`: reads the pointers and sizes of the Stage (a) restricted society, boundaries,
  transaction, inner cycle `C_{c+1}`, and `M_CI0` from the 46-word descriptor `lcRunCropDesc`,
  carves the empty-guards word `[0]`, `M_Z`, `Q_orig`, `outBuf`, and strip heap from `hp`,
  calls the crosscap strip entry (`stripCutsCrosscapSpec w C`), writes the 4-word descriptor
  `[mzOut, qOut, outBuf, newHp]` at `hp`, and returns `newHp`.
- `lcRunStripSpec`: preserves `lcRunInputTabs * lcRunCropTabs`, delivers a decoded strip output
  `st : LetterCrossStripOut` meeting the strip hypothesis of `letterCrossDet_certifies`
  (`LetterCrossStripValid`), and exposes `M_Z`, `Q_orig.encode`, `lcRunStripHitMem`, and the
  remaining free heap `Assn.free newHp rem` ready for `lcRunRect`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input size of `stripCutsCrosscapSpec` on the Stage (a) restricted society and transaction,
matching `stripSingleInputSize` on `letterCrossStripInput`. -/
noncomputable def lcRunStripInSz (idx : Lemma107Idx) : ℕ :=
  let cr := letterCrossCropDet idx
  let r0Len := if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0
  stripSingleInputSize cr.S_g cr.P_crop r0Len ⟨[]⟩

/-- Free heap words (from `hp`) consumed by `lcRunStrip`: 4-word descriptor `[mzOut, qOut,
outBuf, newHp]` at `hp`, 1-word empty guards `[0]` at `hp + 4`, `M_Z` (`ng`), `Q_orig` buffer
(`txLen`), `flatBlockOutSpace ng mg sLen`, and `C idx.p * lcRunStripInSz idx` for the strip
entry. -/
noncomputable def lcRunStripSpace (C : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  let cr := letterCrossCropDet idx
  let ng := cr.S_g.graph.n
  let mg := cr.S_g.graph.m
  let sLen := cr.S_g.sites.length
  let txLen := cr.P_crop.encode.length
  5 + ng + txLen + flatBlockOutSpace ng mg sLen + C idx.p * lcRunStripInSz idx

/-- Explicit time bound of `lcRunStrip`, with the cost `C idx.p * lcRunStripInSz idx` of the
crosscap strip entry as a term. -/
noncomputable def lcRunStripCost (C : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  C idx.p * lcRunStripInSz idx + 500

/-- Call 11 of the crosscap Lemma 10.7 program: reads the Stage (a) restriction pointers and lengths
from `pCropDesc`, allocates the empty-guards word, `M_Z`, `Q_orig`, `outBuf`, and strip heap
from `hp`, invokes the crosscap strip entry `stripP`, stores `[mzOut, qOut, outBuf, newHp]` at
`hp .. hp + 3`, and returns `newHp`. -/
wram_def lcRunStrip (stripP : ℕ) (pParam, n, pCropDesc, hp) {
  g := mem[pCropDesc + 15]
  sp := mem[pCropDesc + 16]
  r0Ptr := mem[pCropDesc + 17]
  xp := mem[pCropDesc + 22]
  yp := mem[pCropDesc + 23]
  tx := mem[pCropDesc + 24]
  mci := mem[pCropDesc + 25]
  sLen := mem[pCropDesc + 33]
  ng := mem[pCropDesc + 37]
  mg := mem[pCropDesc + 38]
  r0Len := mem[pCropDesc + 39]
  xLen := mem[pCropDesc + 40]
  yLen := mem[pCropDesc + 41]
  txLen := mem[pCropDesc + 42]
  gd := hp + 4
  mzOut := gd + 1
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

/-- Specification of `lcRunStrip` (Call 11 of the crosscap Lemma 10.7 program).
Takes `lcRunInputTabs * lcRunCropTabs` and `Assn.free hp (lcRunStripSpace C idx + rem)` under
`Lemma107Pre wallBandStepD idx` and `idx.ℓ = .crosscap`. Preserves the input and restriction tables,
writes the 4-word pointer record `[mzOut, qOut, outBuf, newHp]` at `hp`, returns `newHp`, and
produces a decoded strip output `st : LetterCrossStripOut` satisfying the exact strip hypothesis
of `letterCrossDet_certifies` with its output tables in the form consumed by `lcRunRect`. -/
noncomputable def lcRunStripSpec (w : ℕ) (C : ℕ → ℕ) :
    Spec (Lemma107Idx × LcRunInputPtrs × LcRunCropPtrs × ℕ) where
  pre := fun (idx, ptIn, ptCrop, rem) args =>
    ⨆ (hp : ℕ),
      ⌜args = [idx.p, idx.n, ptCrop.pDesc, hp] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .crosscap ∧
        ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
        hp + lcRunStripSpace C idx + rem < 2 ^ w⌝ *
      lcRunInputTabs idx ptIn *
      lcRunCropTabs idx ptCrop *
      Assn.free hp (lcRunStripSpace C idx + rem)
  post := fun (idx, ptIn, ptCrop, rem) args ret =>
    ⨆ (hp : ℕ) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (st : LetterCrossStripOut),
      let cr := letterCrossCropDet idx
      ⌜args = [idx.p, idx.n, ptCrop.pDesc, hp] ∧
        ret = newHp ∧
        hp + 4 < 2 ^ w ∧
        mzOut = hp + 5 ∧
        qOut = mzOut + cr.S_g.graph.n ∧
        outBuf = qOut + cr.P_crop.encode.length ∧
        newHp ≤ hp + lcRunStripSpace C idx ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        qOut + st.Q_orig.encode.length < 2 ^ w ∧
        outBuf + 8 + 2 * cr.S_g.sites.length + cr.S_g.graph.n + cr.S_g.graph.m < 2 ^ w ∧
        (∃ (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
          (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
          (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
          (cc : LetterCrossCropCert idx hn hs hc_room hK),
          LetterCrossStripValid idx hn hs hc_room hK cc st)⌝ *
      lcRunInputTabs idx ptIn *
      lcRunCropTabs idx ptCrop *
      Assn.list hp [mzOut, qOut, outBuf, newHp] *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      Assn.block (qOut + st.Q_orig.encode.length)
        (cr.P_crop.encode.length - st.Q_orig.encode.length) *
      lcRunStripHitMem outBuf newHp cr.S_g st rPtr *
      Assn.free newHp rem

end

/-! ## Private Helpers -/

private lemma tx_paths_succ_le_encode (T : Transaction) :
    T.paths.length + 1 ≤ T.encode.length := by
  have hflat : ∀ ps : List Path, ps.length ≤ (ps.flatMap Path.encode).length := by
    intro ps
    induction ps with
    | nil => simp
    | cons P rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hP : 2 ≤ P.encode.length := by
        simp [Path.encode, encList]; wr_omega
      wr_omega
  have := hflat T.paths
  simp only [Transaction.encode, List.length_cons]
  wr_omega

private lemma lcRunStrip_r0Verts_eq (idx : Lemma107Idx)
    (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) :
    let cr := letterCrossCropDet idx
    let r0 := idx.c + 1
    let r0Verts := (if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
    r0Verts = (letterBandRings hn hc_room cc.rc ⟨0, by simp [Wall.lemma106L]⟩).verts ∧
    (if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts.length else 0) =
      (letterBandRings hn hc_room cc.rc ⟨0, by simp [Wall.lemma106L]⟩).verts.length := by
  have hg_lt : idx.c + Wall.lemma106L idx.p + 1 < idx.s := bandStep_g_lt hn hc_room
  have hr0 : idx.c + 1 < idx.s := by wr_omega
  have hC0 : letterBandRings hn hc_room cc.rc ⟨0, by simp [Wall.lemma106L]⟩ =
      pullCycle cc.rc.vInv cc.rc.eInv (idx.C ⟨idx.c + 1, hr0⟩) := by
    dsimp only [letterBandRings]
    rw [cc.rc.hC_sub]
  have hverts : (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts else []).map
      (fun v => (letterCrossCropDet idx).vInv.getD v 0) =
      (letterBandRings hn hc_room cc.rc ⟨0, by simp [Wall.lemma106L]⟩).verts := by
    rw [dite_eq_left hr0, hC0]
    dsimp only [pullCycle]
    apply List.map_congr_left
    intro v hv
    have hvlt : v < idx.S.graph.n := (idx.hN.grounded ⟨idx.c + 1, hr0⟩).1.2.2.2.2.1 v hv
    exact cc.hvInv_getD v hvlt
  refine ⟨hverts, ?_⟩
  rw [dite_eq_left hr0, hC0]
  simp [pullCycle]

private lemma lcRunStrip_inSz_eq (idx : Lemma107Idx)
    (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (rem : ℕ) :
    let x := letterCrossStripInput idx hn hs hc_room hK cc rem
    stripSingleInputSize x.S x.P (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards =
      lcRunStripInSz idx := by
  have hr0 := (lcRunStrip_r0Verts_eq idx hn hs hc_room hK cc).2
  change stripSingleInputSize cc.rc.S_g
      (letterCropTx cc.rc (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩) cc.bX0 cc.bY0)
      (letterBandRings hn hc_room cc.rc ⟨0, by simp [Wall.lemma106L]⟩).verts.length ⟨[]⟩ =
    lcRunStripInSz idx
  dsimp only [lcRunStripInSz]
  rw [← cc.hS_g_eq, ← cc.hP_crop_eq, ← hr0]

private noncomputable def lcRunCropTabsRestStrip (idx : Lemma107Idx) (pt : LcRunCropPtrs) : Assn :=
  let cr := letterCrossCropDet idx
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
  Assn.list pt.pBX0 cr.bX0 *
  Assn.list pt.pBY0 cr.bY0

private theorem lcRunCropTabs_split_strip (idx : Lemma107Idx) (pt : LcRunCropPtrs) :
    let cr := letterCrossCropDet idx
    let r0 := idx.c + 1
    let r0Verts := (if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
    lcRunCropTabs idx pt =
      Assn.list pt.pDesc (lcRunCropDesc idx pt) *
      Assn.list pt.pSgG cr.S_g.graph.encode *
      Assn.list pt.pSgSites cr.S_g.sites *
      Assn.list pt.pR0Verts r0Verts *
      Assn.list pt.pXsub cr.X_sub *
      Assn.list pt.pYsub cr.Y_sub *
      Assn.list pt.pPcrop cr.P_crop.encode *
      Assn.list pt.pMCI0 cr.mCI0 *
      lcRunCropTabsRestStrip idx pt := by
  apply le_antisymm <;> (dsimp only [lcRunCropTabs, lcRunCropTabsRestStrip]; sep_entail)

private theorem lcRunStrip_free4 (hp : ℕ) :
    Assn.free hp 4 = (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) := by
  change Assn.list hp [0, 0, 0, 0] = _
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private theorem lcRunStrip_list4 (hp a b c d : ℕ) :
    (hp ↦ a) * (hp + 1 ↦ b) * (hp + 2 ↦ c) * (hp + 3 ↦ d) = Assn.list hp [a, b, c, d] := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private theorem lcRunStrip_free_split (hp ng mg sLen txLen stripHeap rem : ℕ) :
    Assn.free hp ((5 + ng + txLen + flatBlockOutSpace ng mg sLen + stripHeap) + rem) ≤
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) *
      Assn.list (hp + 4) [0] *
      Assn.free (hp + 5) ng *
      Assn.free (hp + 5 + ng) txLen *
      Assn.block (hp + 5 + ng + txLen) (flatBlockOutSpace ng mg sLen) *
      Assn.free (hp + 5 + ng + txLen + flatBlockOutSpace ng mg sLen) (stripHeap + rem) := by
  have heq : (5 + ng + txLen + flatBlockOutSpace ng mg sLen + stripHeap) + rem =
      4 + (1 + (ng + (txLen + (flatBlockOutSpace ng mg sLen + (stripHeap + rem))))) := by wr_omega
  rw [heq, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  have e1 : hp + 4 + 1 = hp + 5 := by wr_omega
  have e2 : hp + 4 + 1 + ng = hp + 5 + ng := by wr_omega
  have e3 : hp + 4 + 1 + ng + txLen = hp + 5 + ng + txLen := by wr_omega
  have e4 : hp + 4 + 1 + ng + txLen + flatBlockOutSpace ng mg sLen =
      hp + 5 + ng + txLen + flatBlockOutSpace ng mg sLen := by wr_omega
  rw [e4, e3, e2, e1, lcRunStrip_free4]
  have hfree1 : Assn.free (hp + 4) 1 = Assn.list (hp + 4) [0] := rfl
  rw [hfree1]
  have hblk := Assn.free_le_block (hp + 5 + ng + txLen) (flatBlockOutSpace ng mg sLen)
  simp only [mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
    (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
      (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le hblk le_rfl)))))))

private theorem list46_strip_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
     a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37, a38, a39, a40, a41, a42, a43, a44, a45]
    ∃ (_ : L.length = 46),
      L[15]'(by wr_omega) = a15 ∧ L[16]'(by wr_omega) = a16 ∧ L[17]'(by wr_omega) = a17 ∧
      L[22]'(by wr_omega) = a22 ∧ L[23]'(by wr_omega) = a23 ∧ L[24]'(by wr_omega) = a24 ∧
      L[25]'(by wr_omega) = a25 ∧ L[33]'(by wr_omega) = a33 ∧ L[37]'(by wr_omega) = a37 ∧
      L[38]'(by wr_omega) = a38 ∧ L[39]'(by wr_omega) = a39 ∧ L[40]'(by wr_omega) = a40 ∧
      L[41]'(by wr_omega) = a41 ∧ L[42]'(by wr_omega) = a42 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lcRunCropDesc_strip_slots (idx : Lemma107Idx) (pt : LcRunCropPtrs) :
    let cr := letterCrossCropDet idx
    let r0Len := if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0
    ∃ (D : List ℕ) (_ : D.length = 46),
      D = lcRunCropDesc idx pt ∧
      D[15]'(by wr_omega) = pt.pSgG ∧ D[16]'(by wr_omega) = pt.pSgSites ∧
      D[17]'(by wr_omega) = pt.pR0Verts ∧ D[22]'(by wr_omega) = pt.pXsub ∧
      D[23]'(by wr_omega) = pt.pYsub ∧ D[24]'(by wr_omega) = pt.pPcrop ∧
      D[25]'(by wr_omega) = pt.pMCI0 ∧ D[33]'(by wr_omega) = cr.S_g.sites.length ∧
      D[37]'(by wr_omega) = cr.S_g.graph.n ∧ D[38]'(by wr_omega) = cr.S_g.graph.m ∧
      D[39]'(by wr_omega) = r0Len ∧ D[40]'(by wr_omega) = cr.X_sub.length ∧
      D[41]'(by wr_omega) = cr.Y_sub.length ∧ D[42]'(by wr_omega) = cr.P_crop.encode.length := by
  obtain ⟨hL, h15, h16, h17, h22, h23, h24, h25, h33, h37, h38, h39, h40, h41, h42⟩ :=
    list46_strip_slots pt.pOmG pt.pVMask pt.pEMask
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
  exact ⟨lcRunCropDesc idx pt, hL, rfl, h15, h16, h17, h22, h23, h24, h25,
    h33.trans (lcRunCrop_sites_len idx).symm, h37, h38, h39, h40, h41, h42⟩

/-- Symbolic execution of `lcRunStrip`'s body with `x : StripCutsCrosscapInput`, `D : List ℕ`,
and frame `F : Assn` kept opaque so `sep_step` never unfolds `letterCrossCropDet` or
`Lemma107Idx`. -/
private theorem lcRunStrip_body {w : ℕ} {C : ℕ → ℕ} {p : Program} {stripP : ℕ}
    (hStrip : Meets w p stripP (stripCutsCrosscapSpec w C))
    (x : StripCutsCrosscapInput) (n pCropDesc hp : ℕ)
    (g sp r0Ptr xp yp tx mci : ℕ)
    (D : List ℕ) (hDL : D.length = 46)
    (hd15 : D[15]'(by wr_omega) = g) (hd16 : D[16]'(by wr_omega) = sp)
    (hd17 : D[17]'(by wr_omega) = r0Ptr) (hd22 : D[22]'(by wr_omega) = xp)
    (hd23 : D[23]'(by wr_omega) = yp) (hd24 : D[24]'(by wr_omega) = tx)
    (hd25 : D[25]'(by wr_omega) = mci)
    (hd33 : D[33]'(by wr_omega) = x.S.sites.length)
    (hd37 : D[37]'(by wr_omega) = x.S.graph.n)
    (hd38 : D[38]'(by wr_omega) = x.S.graph.m)
    (hd39 : D[39]'(by wr_omega) = (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length)
    (hd40 : D[40]'(by wr_omega) = x.X.length)
    (hd41 : D[41]'(by wr_omega) = x.Y.length)
    (hd42 : D[42]'(by wr_omega) = x.P.encode.length)
    (hnTarget : x.nTarget = 8 * n)
    (hPre : StripCutsCrosscapPre x)
    (hFit : StripCutsCrosscapFit w C x g sp xp yp tx r0Ptr mci (hp + 4) (hp + 5)
      (hp + 5 + x.S.graph.n) (hp + 5 + x.S.graph.n + x.P.encode.length)
      (hp + 5 + x.S.graph.n + x.P.encode.length +
        flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length))
    (hDescFit : pCropDesc + 46 < 2 ^ w)
    (hHpFit : hp + (5 + x.S.graph.n + x.P.encode.length +
        flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length +
        C x.p * stripSingleInputSize x.S x.P
          (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards) + x.rem < 2 ^ w)
    (h8n : 8 * n < 2 ^ w)
    (F1 F2 : Assn) (Q : Outcome → Regs → Assn)
    (hQ : ∀ (newHp rPtr : ℕ) (M_Z : List ℕ) (Q_orig : Transaction)
      (XQ YQ M_V M_E : List ℕ) (R_st : Rendition) (regs : Regs),
      let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
      let ng := x.S.graph.n
      let mg := x.S.graph.m
      let sLen := x.S.sites.length
      let txLen := x.P.encode.length
      let inSz := stripSingleInputSize x.S x.P (x.C r0).verts.length x.guards
      let mzOut := hp + 5
      let qOut := mzOut + ng
      let outBuf := qOut + txLen
      let curHp := outBuf + flatBlockOutSpace ng mg sLen
      let Z : Finset ℕ := (Finset.range ng).filter fun v => M_Z.getD v 0 ≠ 0
      let SZ := deleteVertsSociety x.S Z
      let Q_tx := canonicalLiftTx x.S.graph Z Q_orig
      let st : LetterCrossStripOut := ⟨M_Z, Q_orig, XQ, YQ, M_V, M_E, R_st⟩
      newHp ≤ curHp + C x.p * inSz →
      StripCutsCrosscapPost x M_Z Q_orig XQ YQ →
      M_V.length = ng →
      M_E.length = mg →
      (∀ v < ng, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q_tx XQ YQ.reverse).verts) →
      (∀ e < mg, M_E.getD e 0 ≠ 0 ↔
        ∃ (_ : edgeMissesZ x.S.graph Z e = true),
          delEdgeNewId x.S.graph Z e ∈ (stripSubgraph SZ Q_tx XQ YQ.reverse).edges) →
      R_st.IsRendition (stripRenumberedSociety x.S.graph M_V M_E XQ YQ.reverse) →
      R_st.IsOrdinary →
      (liftRendition (subOrigV ng (markPred M_V)) (maskOrigE x.S.graph M_E) R_st).IsRenditionOn
        x.S.graph (stripSubgraph SZ Q_tx XQ YQ.reverse).verts
        {e | e < mg ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ.reverse) →
      (liftRendition (subOrigV ng (markPred M_V)) (maskOrigE x.S.graph M_E) R_st).IsOrdinary →
      F1 * Assn.list pCropDesc D *
      Assn.list g x.S.graph.encode * Assn.list sp x.S.sites *
      Assn.list r0Ptr (x.C r0).verts *
      Assn.list xp x.X * Assn.list yp x.Y *
      Assn.list tx x.P.encode * Assn.list mci x.M_CI0 * F2 *
      Assn.list hp [mzOut, qOut, outBuf, newHp] *
      Assn.list mzOut M_Z *
      Assn.list qOut Q_orig.encode *
      Assn.block (qOut + Q_orig.encode.length) (txLen - Q_orig.encode.length) *
      lcRunStripHitMem outBuf newHp x.S st rPtr *
      Assn.free newHp x.rem * Assn.gc ≤ Q (Outcome.returned newHp) regs * Assn.gc) :
    let r0 : Fin (lemma106L x.p) := ⟨0, by simp [lemma106L]⟩
    let ng := x.S.graph.n
    let mg := x.S.graph.m
    let sLen := x.S.sites.length
    let txLen := x.P.encode.length
    let inSz := stripSingleInputSize x.S x.P (x.C r0).verts.length x.guards
    let names := ["pParam", "n", "pCropDesc", "hp",
      "g", "sp", "r0Ptr", "xp", "yp", "tx", "mci",
      "sLen", "ng", "mg", "r0Len", "xLen", "yLen", "txLen",
      "gd", "mzOut", "qOut", "outBuf", "curHp", "nTarget", "newHp"]
    let args := [x.p, n, pCropDesc, hp,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0]
    let Hs : List Assn :=
      [F1, Assn.list pCropDesc D,
       Assn.list g x.S.graph.encode, Assn.list sp x.S.sites,
       Assn.list r0Ptr (x.C r0).verts,
       Assn.list xp x.X, Assn.list yp x.Y,
       Assn.list tx x.P.encode, Assn.list mci x.M_CI0, F2,
       (hp ↦ 0), (hp + 1 ↦ 0), (hp + 2 ↦ 0), (hp + 3 ↦ 0),
       Assn.list (hp + 4) x.guards.encode,
       Assn.free (hp + 5) ng,
       Assn.free (hp + 5 + ng) txLen,
       Assn.block (hp + 5 + ng + txLen) (flatBlockOutSpace ng mg sLen),
       Assn.free (hp + 5 + ng + txLen + flatBlockOutSpace ng mg sLen) (C x.p * inSz + x.rem)]
    SE w p names args (↑(C x.p * inSz + 500)) Hs (lcRunStrip stripP) Q := by
  dsimp only [lcRunStrip]
  have hFB : flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length =
      8 + 2 * x.S.sites.length + 2 * x.S.graph.n + 2 * x.S.graph.m := rfl
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [hd15, hd16, hd17, hd22, hd23, hd24, hd25, hd33, hd37, hd38, hd39, hd40, hd41, hd42]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have emz : mzOut = hp + 5 := by wr_omega
  have eqo : qOut = hp + 5 + x.S.graph.n := by wr_omega
  have eob : outBuf = hp + 5 + x.S.graph.n + x.P.encode.length := by wr_omega
  have ecur : curHp = hp + 5 + x.S.graph.n + x.P.encode.length +
      flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length := by rw [hFB]; wr_omega
  have ent : 8 * n = x.nTarget := hnTarget.symm
  rw [emz, eqo, eob, ecur, ent]
  sep_step from x with hnewHp_le hPost
  sep_apply (lcRunHitOut_unpack (hp + 5 + x.S.graph.n + x.P.encode.length) newHp x.S
    ((Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0)
    (canonicalLiftTx x.S.graph ((Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0) Q_orig)
    M_Z Q_orig XQ YQ)
  have hMV_len : M_V.length = x.S.graph.n := by assumption
  have hME_len : M_E.length = x.S.graph.m := by assumption
  have hMV_iff :
      let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
      let SZ := deleteVertsSociety x.S Z
      let Q_tx := canonicalLiftTx x.S.graph Z Q_orig
      ∀ v < x.S.graph.n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q_tx XQ YQ.reverse).verts := by
    assumption
  have hME_iff :
      let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
      let SZ := deleteVertsSociety x.S Z
      let Q_tx := canonicalLiftTx x.S.graph Z Q_orig
      ∀ e < x.S.graph.m, M_E.getD e 0 ≠ 0 ↔
        ∃ (_ : edgeMissesZ x.S.graph Z e = true),
          delEdgeNewId x.S.graph Z e ∈ (stripSubgraph SZ Q_tx XQ YQ.reverse).edges := by
    assumption
  have hR_rend : R_st.IsRendition
      (stripRenumberedSociety x.S.graph M_V M_E XQ YQ.reverse) := by assumption
  have hR_ord : R_st.IsOrdinary := by assumption
  have hR_lift_rend :
      let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
      let SZ := deleteVertsSociety x.S Z
      let Q_tx := canonicalLiftTx x.S.graph Z Q_orig
      (liftRendition (subOrigV x.S.graph.n (markPred M_V)) (maskOrigE x.S.graph M_E) R_st).IsRenditionOn
        x.S.graph (stripSubgraph SZ Q_tx XQ YQ.reverse).verts
        {e | e < x.S.graph.m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ.reverse) := by assumption
  have hR_lift_ord :
      (liftRendition (subOrigV x.S.graph.n (markPred M_V)) (maskOrigE x.S.graph M_E) R_st).IsOrdinary := by
    assumption
  have hnewHp_lt : newHp < 2 ^ w := by wr_omega
  sep_step; sep_step; sep_step; sep_step
  sep_step
  refine le_trans ?_ (hQ newHp rPtr M_Z Q_orig XQ YQ M_V M_E R_st _ hnewHp_le hPost
    hMV_len hME_len hMV_iff hME_iff hR_rend hR_ord hR_lift_rend hR_lift_ord)
  rw [← lcRunStrip_list4]
  have hdrop : Assn.list (hp + 4) x.guards.encode ≤ Assn.gc := Assn.noDebt_list _ _
  have hblk_drop : Assn.NoDebt (Assn.block (hp + 5 + x.S.graph.n + Q_orig.encode.length)
      (x.P.encode.length - Q_orig.encode.length)) := Assn.noDebt_block _ _
  sep_entail

public section

/-- **Verification of `lcRunStrip`:** builds the crosscap strip input directly from the Stage (a)
tables `lcRunCropTabs`, calls the crosscap strip entry (`stripCutsCrosscapSpec w C`), stores the
4-word pointer record `[mzOut, qOut, outBuf, newHp]` at `hp`, and delivers `LetterCrossStripValid`
and `lcRunStripHitMem` in explicit time `C idx.p * lcRunStripInSz idx + 500`. -/
theorem lcRunStrip_meets {w : ℕ} {C : ℕ → ℕ} {p : Program} {fn stripP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunStrip stripP))
    (hStrip : Meets w p stripP (stripCutsCrosscapSpec w C)) :
    Meets w p fn ((lcRunStripSpec w C).withCost fun x _ => lcRunStripCost C x.1) := by
  sep_enter ⟨idx, ptIn, ptCrop, rem⟩ with hPre107 hℓ hInFit hCropFit hHpFit
  dsimp only [lcRunStripCost, lcRunStripSpace] at hHpFit ⊢
  have hn : 10 ≤ idx.n := hPre107.2.1
  have hs : 0 < idx.s := hPre107.2.2.2.2.2.choose
  have hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s :=
    hPre107.2.2.2.2.2.choose_spec.choose_spec.2.1
  have hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K := by
    have h := hPre107.2.2.2.2.2.choose_spec.choose_spec.2.2.2.1
    rw [hℓ] at h
    simpa [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps,
      letterCross_blocks] using h
  obtain ⟨cc⟩ := letterCrossCropDet_cert idx hℓ hPre107
  let x := letterCrossStripInput idx hn hs hc_room hK cc rem
  have hxPre : StripCutsCrosscapPre x := letterCrossStripInput_pre idx hPre107 hn hs hc_room hK cc rem
  have hr0 := lcRunStrip_r0Verts_eq idx hn hs hc_room hK cc
  have hinSz := lcRunStrip_inSz_eq idx hn hs hc_room hK cc rem
  have hSg : x.S = (letterCrossCropDet idx).S_g := cc.hS_g_eq.symm
  have hX : x.X = (letterCrossCropDet idx).X_sub := cc.hX_sub_eq.symm
  have hY : x.Y = (letterCrossCropDet idx).Y_sub := cc.hY_sub_eq.symm
  have hP : x.P = (letterCrossCropDet idx).P_crop := cc.hP_crop_eq.symm
  have hMCI_len : (letterCrossCropDet idx).mCI0.length = x.S.graph.n := cc.hmCI0_len
  -- Extract fit inequalities from `ptCrop.Fits idx w`.
  have hDescFit : ptCrop.pDesc + 46 < 2 ^ w := hCropFit.1
  have hSgGFit : ptCrop.pSgG + x.S.graph.encode.length < 2 ^ w := by
    rw [hSg]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSgSitesFit : ptCrop.pSgSites + x.S.sites.length < 2 ^ w := by
    rw [hSg]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR0Fit : ptCrop.pR0Verts + (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length < 2 ^ w := by
    change ptCrop.pR0Verts +
      (letterBandRings hn hc_room cc.rc ⟨0, by simp [Wall.lemma106L]⟩).verts.length < 2 ^ w
    rw [← hr0.2]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXFit : ptCrop.pXsub + x.X.length < 2 ^ w := by
    rw [hX]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYFit : ptCrop.pYsub + x.Y.length < 2 ^ w := by
    rw [hY]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPFit : ptCrop.pPcrop + x.P.encode.length < 2 ^ w := by
    rw [hP]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMCIFit : ptCrop.pMCI0 + x.S.graph.n < 2 ^ w := by
    rw [← hMCI_len]; exact hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hPpaths_fit : x.P.paths.length + 1 < 2 ^ w := by
    have := tx_paths_succ_le_encode x.P; wr_omega
  have h8n_fit : 8 * idx.n < 2 ^ w := by
    have hord : lemma106A idx.p * (8 * idx.n) ≤ x.P.paths.length := hxPre.holds.2.2.2.2.2.1
    have ha : 1 ≤ lemma106A idx.p := by dsimp only [lemma106A, lemma106B]; wr_omega
    have h1 : 1 * (8 * idx.n) ≤ lemma106A idx.p * (8 * idx.n) := Nat.mul_le_mul_right _ ha
    wr_omega
  have hHpFit_x : hp + (5 + x.S.graph.n + x.P.encode.length +
      flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length +
      C x.p * stripSingleInputSize x.S x.P
        (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards) + x.rem < 2 ^ w := by
    have hp_eq : x.p = idx.p := rfl
    have hrem_eq : x.rem = rem := rfl
    rw [hinSz, hp_eq, hrem_eq, hSg, hP]; exact hHpFit
  have hglen : x.guards.encode.length = 1 := rfl
  have hxFit : StripCutsCrosscapFit w C x ptCrop.pSgG ptCrop.pSgSites ptCrop.pXsub ptCrop.pYsub
      ptCrop.pPcrop ptCrop.pR0Verts ptCrop.pMCI0 (hp + 4) (hp + 5)
      (hp + 5 + x.S.graph.n) (hp + 5 + x.S.graph.n + x.P.encode.length)
      (hp + 5 + x.S.graph.n + x.P.encode.length +
        flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length) := by
    refine ⟨⟨hSgGFit, hSgSitesFit, hXFit, hYFit, hPFit, hR0Fit, hMCIFit,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hPpaths_fit, by wr_omega⟩⟩
  obtain ⟨D, hDL, hD, hd15, hd16, hd17, hd22, hd23, hd24, hd25, hd33, hd37, hd38, hd39,
    hd40, hd41, hd42⟩ := lcRunCropDesc_strip_slots idx ptCrop
  have hd33' : D[33]'(by wr_omega) = x.S.sites.length := hd33.trans (by rw [hSg])
  have hd37' : D[37]'(by wr_omega) = x.S.graph.n := hd37.trans (by rw [hSg])
  have hd38' : D[38]'(by wr_omega) = x.S.graph.m := hd38.trans (by rw [hSg])
  have hd39' : D[39]'(by wr_omega) = (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length :=
    hd39.trans hr0.2
  have hd40' : D[40]'(by wr_omega) = x.X.length := hd40.trans (by rw [hX])
  have hd41' : D[41]'(by wr_omega) = x.Y.length := hd41.trans (by rw [hY])
  have hd42' : D[42]'(by wr_omega) = x.P.encode.length := hd42.trans (by rw [hP])
  sep_apply (lcRunCropTabs_split_strip idx ptCrop)
  sep_apply (show Assn.list ptCrop.pDesc (lcRunCropDesc idx ptCrop) = Assn.list ptCrop.pDesc D by
    rw [← hD])
  sep_apply (show Assn.list ptCrop.pSgG (letterCrossCropDet idx).S_g.graph.encode =
      Assn.list ptCrop.pSgG x.S.graph.encode by rw [hSg])
  sep_apply (show Assn.list ptCrop.pSgSites (letterCrossCropDet idx).S_g.sites =
      Assn.list ptCrop.pSgSites x.S.sites by rw [hSg])
  sep_apply (show Assn.list ptCrop.pR0Verts
      ((if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts else []).map
        fun v => (letterCrossCropDet idx).vInv.getD v 0) =
      Assn.list ptCrop.pR0Verts (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts by rw [hr0.1]; rfl)
  sep_apply (show Assn.list ptCrop.pXsub (letterCrossCropDet idx).X_sub =
      Assn.list ptCrop.pXsub x.X by rw [hX])
  sep_apply (show Assn.list ptCrop.pYsub (letterCrossCropDet idx).Y_sub =
      Assn.list ptCrop.pYsub x.Y by rw [hY])
  sep_apply (show Assn.list ptCrop.pPcrop (letterCrossCropDet idx).P_crop.encode =
      Assn.list ptCrop.pPcrop x.P.encode by rw [hP])
  sep_apply (lcRunStrip_free_split hp (letterCrossCropDet idx).S_g.graph.n
    (letterCrossCropDet idx).S_g.graph.m (letterCrossCropDet idx).S_g.sites.length
    (letterCrossCropDet idx).P_crop.encode.length (C idx.p * lcRunStripInSz idx) rem)
  sep_apply (show Assn.list (hp + 4) [0] = Assn.list (hp + 4) x.guards.encode from rfl)
  sep_apply (show Assn.free (hp + 5) (letterCrossCropDet idx).S_g.graph.n =
      Assn.free (hp + 5) x.S.graph.n by rw [hSg])
  sep_apply (show Assn.free (hp + 5 + (letterCrossCropDet idx).S_g.graph.n)
      (letterCrossCropDet idx).P_crop.encode.length =
      Assn.free (hp + 5 + x.S.graph.n) x.P.encode.length by rw [hSg, hP])
  sep_apply (show Assn.block (hp + 5 + (letterCrossCropDet idx).S_g.graph.n +
      (letterCrossCropDet idx).P_crop.encode.length)
      (flatBlockOutSpace (letterCrossCropDet idx).S_g.graph.n
        (letterCrossCropDet idx).S_g.graph.m (letterCrossCropDet idx).S_g.sites.length) =
      Assn.block (hp + 5 + x.S.graph.n + x.P.encode.length)
        (flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length) by rw [hSg, hP])
  sep_apply (show Assn.free (hp + 5 + (letterCrossCropDet idx).S_g.graph.n +
      (letterCrossCropDet idx).P_crop.encode.length +
      flatBlockOutSpace (letterCrossCropDet idx).S_g.graph.n
        (letterCrossCropDet idx).S_g.graph.m (letterCrossCropDet idx).S_g.sites.length)
      (C idx.p * lcRunStripInSz idx + rem) =
      Assn.free (hp + 5 + x.S.graph.n + x.P.encode.length +
        flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length)
      (C x.p * stripSingleInputSize x.S x.P
        (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards + x.rem) by
    rw [hinSz, hSg, hP]; rfl)
  have hcred : (↑(C idx.p * lcRunStripInSz idx + 500) : ℤ) =
      ↑(C x.p * stripSingleInputSize x.S x.P
        (x.C ⟨0, by simp [Wall.lemma106L]⟩).verts.length x.guards + 500) := by
    rw [hinSz]; rfl
  rw [hcred]
  refine lcRunStrip_body hStrip x idx.n ptCrop.pDesc hp
    ptCrop.pSgG ptCrop.pSgSites ptCrop.pR0Verts ptCrop.pXsub ptCrop.pYsub ptCrop.pPcrop ptCrop.pMCI0
    D hDL hd15 hd16 hd17 hd22 hd23 hd24 hd25 hd33' hd37' hd38' hd39' hd40' hd41' hd42'
    rfl hxPre hxFit hDescFit hHpFit_x h8n_fit
    (lcRunInputTabs idx ptIn) (lcRunCropTabsRestStrip idx ptCrop) _ ?_
  intro newHp rPtr M_Z Q_orig XQ YQ M_V M_E R_st regs
  dsimp only
  intro hnewHp_le hPost hMV_len hME_len hMV_iff hME_iff hR_rend hR_ord hR_lift_rend hR_lift_ord
  let st : LetterCrossStripOut := ⟨M_Z, Q_orig, XQ, YQ, M_V, M_E, R_st⟩
  have hValid : LetterCrossStripValid idx hn hs hc_room hK cc st :=
    lcRunStripValid_of_hitOut idx hn hs hc_room hK cc rem M_Z Q_orig XQ YQ M_V M_E R_st
      hPost hMV_len hME_len hMV_iff hME_iff hR_rend hR_ord hR_lift_rend hR_lift_ord
  have hMZ_len : M_Z.length = (letterCrossCropDet idx).S_g.graph.n := by
    rw [← hSg]; exact hPost.holds.1
  have hQ_enc_le : Q_orig.encode.length ≤ (letterCrossCropDet idx).P_crop.encode.length := by
    rw [← hP]; exact hPost.holds.2.2.2.2.2.1
  have hnewHp_bound : newHp ≤ hp + lcRunStripSpace C idx := by
    dsimp only [lcRunStripSpace]
    have hp_eq : x.p = idx.p := rfl
    rw [hinSz, hp_eq, hSg, hP] at hnewHp_le
    wr_omega
  have hhp4 : hp + 4 < 2 ^ w := by wr_omega
  have hmz_fit : (hp + 5) + st.M_Z.length < 2 ^ w := by
    change (hp + 5) + M_Z.length < 2 ^ w; wr_omega
  have hq_fit : (hp + 5 + (letterCrossCropDet idx).S_g.graph.n) + st.Q_orig.encode.length < 2 ^ w := by
    change (hp + 5 + (letterCrossCropDet idx).S_g.graph.n) + Q_orig.encode.length < 2 ^ w; wr_omega
  have hout_fit : (hp + 5 + (letterCrossCropDet idx).S_g.graph.n +
      (letterCrossCropDet idx).P_crop.encode.length) + 8 +
      2 * (letterCrossCropDet idx).S_g.sites.length +
      (letterCrossCropDet idx).S_g.graph.n + (letterCrossCropDet idx).S_g.graph.m < 2 ^ w := by
    dsimp only [flatBlockOutSpace] at hHpFit; wr_omega
  dsimp only [Spec.withCost, lcRunStripSpec]
  have hValidEx :
      ∃ (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
        (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
        (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
        (cc : LetterCrossCropCert idx hn hs hc_room hK),
        LetterCrossStripValid idx hn hs hc_room hK cc st :=
    ⟨hn, hs, hc_room, hK, cc, hValid⟩
  rw [lcRunCropTabs_split_strip idx ptCrop, ← hD, hSg, hX, hY, hP, hr0.1]
  dsimp only [x, letterCrossStripInput]
  sep_exists hp, (hp + 5), (hp + 5 + (letterCrossCropDet idx).S_g.graph.n),
    (hp + 5 + (letterCrossCropDet idx).S_g.graph.n + (letterCrossCropDet idx).P_crop.encode.length),
    newHp, rPtr, st

end

end MinorDecomp
