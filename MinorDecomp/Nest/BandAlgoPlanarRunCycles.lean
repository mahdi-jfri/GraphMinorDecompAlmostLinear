/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesFacts
public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesPrep
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) of the Planar Picture Program (`lpRunCycles`, call 20)

Stage (d) computes the level cycles `D1`, `D2` and their traces `Γ1`, `Γ2` of `planarCyclesDet`.
`lpRunCycles` reads the pointers it needs from the descriptors of stages (a), (b), (c) and from the
head of the input words, and then makes two calls:

1. `lpRunCyclesPrep` builds the node mask of `M_ref`, the edge-cell table of the surface cells,
   and the starts of the paths;
2. `lpRunCyclesRun` lays out the six tables, runs the loop over the `3n + 2` levels, and writes
   the descriptor at `hp`.

The spec of `lpRunCycles` is `lpRunCyclesKeepSpec` (`BandAlgoPlanarRunMainCyclesKeep.lean`). It
takes the tables of stages (a)–(c) (`lpRunCropTabs`, `lpRunRectTabs`, `lpRunRefBandTabs`), the
input words and free memory, and the facts `LpRunCyclesFacts`. It keeps the tables and adds
`lpRunCyclesTabs I st ptCyc` with `ptCyc.pDesc = hp` and `ptCyc.Fits I st w`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Stage (d): the level cycles and traces of `planarCyclesDet`. -/
wram_def lpRunCycles (prepP runP : ℕ)
    (n, r, s, K, gn, gm, E, inPtr, pCropDesc, pRectDesc, pRefDesc, hp) {
  pBX0 := mem[pCropDesc + 21]
  pBY0 := mem[pCropDesc + 22]
  g := mem[pCropDesc + 28]
  pSel := mem[pRectDesc + 2]
  pTx := mem[pRectDesc + 3]
  txLen := mem[pRectDesc + 23]
  cnt := mem[pTx]
  pLb := mem[pRefDesc + 3]
  pEF := mem[pRefDesc + 10]
  pEO := mem[pRefDesc + 11]
  pCh := mem[pRefDesc + 14]
  F := mem[pRefDesc + 17]
  nC := mem[pRefDesc + 21]
  cylOff := mem[inPtr + 1]
  blkOff := mem[inPtr + 5]
  cap := 3 * E + txLen + 8
  pNode := hp + 18
  pEC := pNode + gn
  pOffs := pEC + gm
  z := prepP(pLb, F, gn, pEF, pEO, nC, gm, pTx, cnt, pNode, pEC, pOffs)
  z2 := runP(inPtr + cylOff, pSel, inPtr + blkOff, pBX0, pBY0, pTx, pOffs, pNode, pEC, pCh,
    n, r, s, K, g, gn, cap, pOffs + cnt, hp)
  return hp
}

end

/-! ## Helper lemmas -/

/-- The free words of stage (d) in five blocks. -/
private theorem lpRunCyc_free5b (hp a b c d : ℕ) :
    Assn.free hp (18 + a + b + c + d) =
      Assn.free hp 18 * Assn.free (hp + 18) a * Assn.free (hp + 18 + a) b *
      Assn.free (hp + 18 + a + b) c * Assn.free (hp + 18 + a + b + c) d := by
  rw [Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  simp only [← add_assoc]

/-- Parts `0` and `4` lie inside the input words. -/
private theorem lpRunCyc_parts_le (I : Lemma107PlanarInput) :
    partStart I.parts 0 + (encParts (cylParts I.T I.hR I.arcChoice I.hN I.P)).length ≤
        I.enc.length ∧
      partStart I.parts 4 + (List.ofFn (fun j => (I.blk j).1)).length ≤ I.enc.length := by
  obtain ⟨h0, h4⟩ := lpRunCyc_parts I
  have hL := lpRunCyc_parts_length I
  have a := partStart_add_le I.parts (i := 0) (by wr_omega)
  have b := partStart_add_le I.parts (i := 4) (by wr_omega)
  rw [h0] at a
  rw [h4] at b
  exact ⟨a, b⟩

/-- The pointers of the call of `lpRunCyclesRun` fit in a word. -/
private theorem lpRunCyc_run_fits {I : Lemma107PlanarInput} {st : PlanarStripOut}
    {surfCh : List ℕ} {w inPtr hp : ℕ} {ptCrop : LpRunCropPtrs} {ptRect : LpRunRectPtrs}
    {ptRef : LpRunRefBandPtrs}
    (hch : LpSurfChordOk (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
      surfCh)
    (hfc : ptCrop.Fits I w) (hfr : ptRect.Fits I st w) (hff : ptRef.Fits I st w)
    (hin : inPtr + I.enc.length < 2 ^ w) (hsp : hp + lpRunCyclesSpace I st < 2 ^ w) :
    LpRunCycRunFits ⟨lpRunCycData I st surfCh, lpRunCyclesCap I st⟩ w
      (inPtr + partStart I.parts 0) ptRect.pSelAll (inPtr + partStart I.parts 4) ptCrop.pBX0
      ptCrop.pBY0 ptRect.pRailsS
      (hp + 18 + I.S.graph.n + I.S.graph.m) (hp + 18) (hp + 18 + I.S.graph.n) ptRef.pSurfCh
      (hp + 18 + I.S.graph.n + I.S.graph.m +
        (planarRectDet I (planarCropDet I) st).rails_S.length) hp := by
  obtain ⟨a, b⟩ := lpRunCyc_parts_le I
  have hn := lcRun_nodeMask_length
    (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)).M_ref I.S.graph.n
  have hm := lcRun_edgeCellTab_length
    (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)).surfCells
    I.S.graph.m
  have hc := hch.1
  unfold LpRunCropPtrs.Fits at hfc
  unfold LpRunRectPtrs.Fits at hfr
  unfold LpRunRefBandPtrs.Fits at hff
  unfold lpRunCyclesSpace at hsp
  dsimp only at hfc hfr hff
  unfold LpRunCycRunFits LpRunCycRunIn.space
  simp only [lpRunCycData, LpRunCycIn.railLen, LpRunCycIn.nLev]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals wr_omega

/-- The first word of the paths is their number. -/
private theorem lpRunCyc_tx_head (rails : List Path) :
    0 < (Transaction.mk rails).encode.length ∧
      (Transaction.mk rails).encode.getD 0 0 = rails.length := by
  simp [Transaction.encode]

/-- The names of the registers of `lpRunCycles`. -/
private def lpRunCycNames : List String :=
  ["n", "r", "s", "K", "gn", "gm", "E", "inPtr", "pCropDesc", "pRectDesc", "pRefDesc", "hp",
    "pBX0", "pBY0", "g", "pSel", "pTx", "txLen", "cnt", "pLb", "pEF", "pEO", "pCh", "F", "nC",
    "cylOff", "blkOff", "cap", "pNode", "pEC", "pOffs", "z", "z2"]

set_option maxHeartbeats 1000000 in
/-- The run of `lpRunCycles` on plain data. The descriptors `Dc`, `Dr`, `Df` and the head `H` of
the input words are lists whose slots hold the pointers and the sizes. The tables that the run
reads are given as lists equal to the fields of `x`, and `Rin`, `Rc`, `Rr`, `Rf` are the rest of
the memory. The atoms are in the order that the split lemmas give. -/
private theorem lpRunCycles_body {w : ℕ} {p : Program} {prepP runP : ℕ}
    (hprep : Meets w p prepP ((lpRunCyclesPrepSpec w).withCost fun x _ => lpRunCyclesPrepCost x))
    (hrun : Meets w p runP ((lpRunCyclesRunSpec w).withCost fun y _ =>
      lpRunCyclesRunCost y.x.nLev y.cap))
    (x : LpRunCycIn) (M : NodeMap) (cells : List Cell)
    (n r s K gn gm E inPtr pCD pRD pFD hp : ℕ) (Dc Dr Df H : List ℕ)
    (cylL : List (List ℕ)) (blkL bX0L bY0L selL : List ℕ) (railsL : List Path) (chL : List ℕ)
    (gL qBX0 qBY0 qSel qTx qLb qEF qEO qCh c0 c4 cp : ℕ) (Rin Rc Rr Rf : Assn)
    (hxn : x.n = n) (hxr : x.r = r) (hxs : x.s = s) (hxK : x.K = K) (hxgn : x.gn = gn)
    (hxE : x.E = E) (hcyl : x.cylPs = cylL) (hblk : x.blk = blkL) (hbx : x.bX0 = bX0L)
    (hby : x.bY0 = bY0L) (hsel : x.selAll = selL) (hrl : x.rails = railsL) (hchl : x.chTab = chL)
    (hgl : x.g = gL) (hcp : 3 * E + (Transaction.mk railsL).encode.length + 8 = cp)
    (hDc : Dc.length = 49) (hc21 : Dc.getD 21 0 = qBX0) (hc22 : Dc.getD 22 0 = qBY0)
    (hc28 : Dc.getD 28 0 = gL)
    (hDr : Dr.length = 38) (hr2 : Dr.getD 2 0 = qSel) (hr3 : Dr.getD 3 0 = qTx)
    (hr23 : Dr.getD 23 0 = (Transaction.mk railsL).encode.length)
    (hDf : Df.length = 28) (hf3 : Df.getD 3 0 = qLb) (hf10 : Df.getD 10 0 = qEF)
    (hf11 : Df.getD 11 0 = qEO) (hf14 : Df.getD 14 0 = qCh) (hf17 : Df.getD 17 0 = M.F)
    (hf21 : Df.getD 21 0 = cells.length)
    (hH9 : H.length = 9) (hH1 : H.getD 1 0 = c0) (hH5 : H.getD 5 0 = c4)
    (hnode : lcNodeMaskDet M gn = x.isNode) (hec : lcEdgeCellTabDet cells gm = x.edgeCell)
    (hok : x.Ok)
    (hRF : LpRunCycRunFits ⟨x, cp⟩ w (inPtr + c0) qSel (inPtr + c4) qBX0 qBY0 qTx
      (hp + 18 + gn + gm) (hp + 18) (hp + 18 + gn) qCh (hp + 18 + gn + gm + railsL.length) hp)
    (hPF : qLb + M.F < 2 ^ w ∧ qEF + (cells.map Cell.edges).flatten.length < 2 ^ w ∧
      qEO + cells.length + 1 < 2 ^ w ∧ qTx + (Transaction.mk railsL).encode.length < 2 ^ w ∧
      hp + 18 + gn < 2 ^ w ∧ hp + 18 + gn + gm < 2 ^ w ∧
      hp + 18 + gn + gm + railsL.length < 2 ^ w ∧ cells.length < 2 ^ w ∧ 2 < 2 ^ w)
    (hw : inPtr + c0 < 2 ^ w ∧ inPtr + c4 < 2 ^ w ∧ cp < 2 ^ w)
    (B : ℤ)
    (hB : (lpRunCyclesPrepCost ⟨M, cells, gn, gm, railsL⟩ : ℤ) +
      (lpRunCyclesRunCost x.nLev cp : ℤ) + 700 ≤ B)
    (Q : Outcome → Regs → Assn)
    (hQ : ∀ regs, Assn.list inPtr H * Assn.list (inPtr + c0) (encParts cylL) *
      Assn.list (inPtr + c4) blkL * Rin * Assn.list pCD Dc * Assn.list qBX0 bX0L *
      Assn.list qBY0 bY0L * Rc * Assn.list pRD Dr * Assn.list qSel selL *
      Assn.list qTx (Transaction.mk railsL).encode * Rr * Assn.list pFD Df *
      Assn.list qLb (nodeMapLabEnc M) * Assn.list qEF (cells.map Cell.edges).flatten *
      Assn.list qEO (csrListOffs (cells.map Cell.edges)) * Assn.list qCh chL * Rf *
      Assn.list (hp + 18) (lcNodeMaskDet M gn) *
      Assn.list (hp + 18 + gn) (lcEdgeCellTabDet cells gm) *
      Assn.list (hp + 18 + gn + gm) (lhRunTxOffsList railsL) *
      lpRunCycOut x (lpRunCycOutPtrs hp (hp + 18 + gn + gm + railsL.length) (x.nLev * cp)
        x.nLev) * Assn.gc ≤ Q (Outcome.returned hp) regs * Assn.gc) :
    SE w p lpRunCycNames [n, r, s, K, gn, gm, E, inPtr, pCD, pRD, pFD, hp,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] B
      [Assn.list inPtr H, Assn.list (inPtr + c0) (encParts cylL), Assn.list (inPtr + c4) blkL, Rin,
        Assn.list pCD Dc, Assn.list qBX0 bX0L, Assn.list qBY0 bY0L, Rc, Assn.list pRD Dr,
        Assn.list qSel selL, Assn.list qTx (Transaction.mk railsL).encode, Rr, Assn.list pFD Df,
        Assn.list qLb (nodeMapLabEnc M), Assn.list qEF (cells.map Cell.edges).flatten,
        Assn.list qEO (csrListOffs (cells.map Cell.edges)), Assn.list qCh chL, Rf,
        Assn.free hp 18, Assn.free (hp + 18) gn, Assn.free (hp + 18 + gn) gm,
        Assn.free (hp + 18 + gn + gm) railsL.length,
        Assn.free (hp + 18 + gn + gm + railsL.length) (⟨x, cp⟩ : LpRunCycRunIn).space]
      (lpRunCycles prepP runP) Q := by
  subst hxn hxr hxs hxK hxgn hxE hcyl hblk hbx hby hsel hrl hchl hgl
  dsimp only [lpRunCycNames]
  obtain ⟨hTx, hTx0⟩ := lpRunCyc_tx_head x.rails
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩ := hPF
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hcap' : x.capOf ≤ cp := by unfold LpRunCycIn.capOf LpRunCycIn.railLen; wr_omega
  dsimp only [lpRunCycles]
  sep_step; rw [← List.getD_eq_getElem _ 0, hc21]
  sep_step; rw [← List.getD_eq_getElem _ 0, hc22]
  sep_step; rw [← List.getD_eq_getElem _ 0, hc28]
  sep_step; rw [← List.getD_eq_getElem _ 0, hr2]
  sep_step; rw [← List.getD_eq_getElem _ 0, hr3]
  sep_step; rw [← List.getD_eq_getElem _ 0, hr23]
  sep_step; rw [← List.getD_eq_getElem _ 0, hTx0] at hcnt; subst hcnt
  sep_step; rw [← List.getD_eq_getElem _ 0, hf3]
  sep_step; rw [← List.getD_eq_getElem _ 0, hf10]
  sep_step; rw [← List.getD_eq_getElem _ 0, hf11]
  sep_step; rw [← List.getD_eq_getElem _ 0, hf14]
  sep_step; rw [← List.getD_eq_getElem _ 0, hf17]
  sep_step; rw [← List.getD_eq_getElem _ 0, hf21]
  sep_step; rw [← List.getD_eq_getElem _ 0, hH1]
  sep_step; rw [← List.getD_eq_getElem _ 0, hH5]
  sep_step; rw [hcp] at hcap; subst hcap
  sep_step
  sep_step; subst hpEC
  sep_step; subst hpOffs
  sep_step from (⟨M, cells, x.gn, gm, x.rails⟩ : LpRunCycPrepIn)
  sep_apply (show Assn.list (hp + 18) (lcNodeMaskDet M x.gn) = Assn.list (hp + 18) x.isNode by
    rw [hnode])
  sep_apply (show Assn.list (hp + 18 + x.gn) (lcEdgeCellTabDet cells gm) =
      Assn.list (hp + 18 + x.gn) x.edgeCell by rw [hec])
  sep_apply (show Assn.list qSel x.selAll * Assn.list (inPtr + c4) x.blk * Assn.list qBX0 x.bX0 *
      Assn.list qBY0 x.bY0 * Assn.list qTx (Transaction.mk x.rails).encode *
      Assn.list (hp + 18 + x.gn + gm) (lhRunTxOffsList x.rails) =
      lpRunCycRRIns x qSel (inPtr + c4) qBX0 qBY0 qTx (hp + 18 + x.gn + gm) from rfl)
  sep_apply (show Assn.list (hp + 18) x.isNode * Assn.list (hp + 18 + x.gn) x.edgeCell *
      Assn.list qCh x.chTab = lpRunCycTabs3 x (hp + 18) (hp + 18 + x.gn) qCh from rfl)
  sep_step from (⟨x, cap⟩ : LpRunCycRunIn)
  sep_step
  refine le_trans ?_ (hQ _)
  simp only [lpRunCycRRIns, lpRunCycTabs3]
  rw [hnode, hec]
  sep_entail

-- The refined band of stage (c) and the rectangle cut of stage (b), in the proof below.
set_option hygiene false in
local notation "RBd" => planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)

set_option hygiene false in
local notation "RCd" => planarRectDet I (planarCropDet I) st

end MinorDecomp
