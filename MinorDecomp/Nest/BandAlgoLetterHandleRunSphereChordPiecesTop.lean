/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesTopBlock
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: The Chord Pieces of a Handle Band (`lhRunBuildChordPieces`)

Item 1 of Stage (d) builds the eight chord pieces of a handle band, with their boundaries, gaps,
glue flags and the skeleton of the prism over the octagon. Its spec is
`lhRunBuildChordPiecesSpec` (`Nest/BandAlgoLetterHandleRunSphereBase1.lean`). The program makes
five calls:

1. `lhRunSphChordBanks`: the boundaries `Xb`, `Yb`, `Λ` of the two rectangles, the rotated hole `Ωc`
   and the four gaps, from `hp + 145`, with their summary words at `pMeta`, `pMeta + 14`.
2. `lhRunSphChordPathsW`: the four paths of the chords `W`, after the boundaries.
3. `lhRunSphChordCopyRails`: the paths `3 n + 4` and `5 n - 5` of the two rectangles, the paths
   of the chords `S`, after the paths `W`.
4. `lhRunChordEight`: the eight chords, after the paths. Their descriptors and the glue flags,
   pieces, sides and `otn` tables go to the first 80 words from `hp`.
5. `lhRunSphChordSkel`: the corners, offsets and flat edge list of the skeleton, at `hp + 80`,
   `hp + 96` and after the chords.

Then it writes the last nine summary words. The pure facts that the calls need come from one
hypothesis, `LhRunChordPiecesNeedsOfPre`
(`Nest/BandAlgoLetterHandleRunSphereChordPiecesNeeds.lean`). The word bounds of the calls are in
`Nest/BandAlgoLetterHandleRunSphereChordPiecesTopFits.lean`, and the block of the tables left
behind is `lhRunChordTop_block` (`Nest/BandAlgoLetterHandleRunSphereChordPiecesTopBlock.lean`).
The main result is `lhRunBuildChordPieces_meets`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet

@[expose] public section

/-- **The chord pieces of a handle band.** Five calls: the boundaries, the paths `W`, the paths, the
eight chords and the skeleton. Then the nine last summary words. -/
wram_def lhRunBuildChordPieces (banksP pathsWP copyRailsP eightP skelP : ℕ)
    (pCyl, pCrD, pRc0D, pRc1D, pAnnD, pRecAD, pRecBD, hp, pMeta) {
  h1 := banksP(pCrD, pRc0D, pRc1D, pAnnD, hp + 145, pMeta, pMeta + 14)
  h2 := pathsWP(pCyl, pCrD, pRc0D, pRc1D, h1, hp + 121)
  pR0 := mem[pRc0D + 19]
  pR1 := mem[pRc1D + 19]
  k := mem[pR0 + 0]
  n := k / 8
  h3 := copyRailsP(pR0, pR1, 3 * n + 4, 5 * n - 5, hp + 133, h2)
  pOmC := mem[pMeta + 20]
  pLam0 := mem[pMeta + 16]
  pLam1 := mem[pMeta + 19]
  h4 := eightP(pAnnD, pRecAD, pRecBD, pRc0D, pRc1D, pMeta, pOmC, pLam0, pLam1, hp + 121,
    hp + 133, hp, h3)
  ret := skelP(hp, pMeta, pMeta + 14, pRc0D, pRc1D, hp + 80, hp + 96, h4)
  flat := mem[hp + 120]
  mem[pMeta + 12] := flat
  mem[pMeta + 13] := hp
  mem[pMeta + 25] := hp + 48
  mem[pMeta + 26] := hp + 80
  mem[pMeta + 27] := hp + 96
  mem[pMeta + 28] := h4
  mem[pMeta + 29] := hp + 56
  mem[pMeta + 30] := hp + 64
  mem[pMeta + 31] := hp + 72
  return ret
}

end

set_option maxHeartbeats 2000000 in
/-- **The chord pieces meet their published spec**, given the five callees by their specs and
the pure facts `LhRunChordPiecesNeedsOfPre`. -/
public theorem lhRunBuildChordPieces_meets {w : ℕ} {p : Program}
    {fn banksP pathsWP copyRailsP eightP skelP : ℕ}
    (hNeeds : LhRunChordPiecesNeedsOfPre)
    (hfn : p.procs[fn]? = some (lhRunBuildChordPieces banksP pathsWP copyRailsP eightP skelP))
    (hBanks : Meets w p banksP ((lhRunSphChordBanksSpec w).withCost fun x _ =>
      lhRunSphChordBanksCost x.rc0 x.rc1 x.Ω_g.length))
    (hPaths : Meets w p pathsWP ((lhRunSphChordPathsWSpec w).withCost fun x _ =>
      lhRunSphChordPathsWCost x.idx))
    (hRails : Meets w p copyRailsP ((lhRunSphChordCopyRailsSpec w).withCost fun x _ =>
      lhRunSphChordCopyRailsCost x))
    (hEight : Meets w p eightP ((lhRunChordEightSpec w).withCost fun x _ => x.d.cost))
    (hSkel : Meets w p skelP ((lhRunSphChordSkelSpec w).withCost fun x _ =>
      lhRunSphChordSkelCost x.idx x.st)) :
    Meets w p fn ((lhRunBuildChordPiecesSpec w).withCost fun x _ =>
      lhRunBuildChordPiecesCost x.idx x.st) := by
  sep_enter x with hhd hL107 hstr hFin hFcr hF0 hF1 hFrf hhp hpM hw
  have hN := hNeeds w x.idx x.st x.pIn x.pCr x.pRc0 x.pRc1 x.pRf hp x.rem hhd hL107 hstr hFin
    hFcr hF0 hF1 hFrf hhp hw
  have hS := hN.space
  have hn8 : 8 * x.idx.n < 2 ^ w := by
    have h1 := lhRunChordTop_encode_len (lhRcD x.idx x.st 0).rails_S
    have h2 := (lhRunChordTop_rectFits hF0).2.2.1
    rw [hN.rails_len 0] at h1
    wr_omega
  have hn10 := hN.n_ge
  sep_apply lhRunChordTop_meta_split pMeta
  sep_apply lhRunChordTop_heap_split hp (lhRunBuildChordPiecesSpace x.idx x.st) x.rem
    (lhRunSphChordBanksSpace (lhRcD x.idx x.st 0) (lhRcD x.idx x.st 1)
      (letterHandleCropDet x.idx).ring.Ω_g.length) (by wr_omega)
  -- 1. The boundaries.
  have hV := lhRunChordTop_banksValid x hN hFcr hF0 hF1 hFrf (hp + 145) pMeta (by wr_omega) hpM hw
  have hBF := lhRunChordTop_banks_fit x.idx x.st hN (hp + 145) (by wr_omega)
  sep_apply lhRunChordTop_banks_in x hN.hole_lt
  sep_step from (lhRunChordTopBanksIn x hN.hole_lt)
  subst hh1
  have hBk : lhRunChordBanksKeep (lhSpD x.idx x.st)
      (lhRunSphChordBanksMeta14 (hp + 145) (lhRcD x.idx x.st 0) (lhRcD x.idx x.st 1)
        (letterHandleCropDet x.idx).ring.Ω_g.length) * junk ≤
      Assn.block (hp + 145) (lhRunSphChordBanksSpace (lhRcD x.idx x.st 0) (lhRcD x.idx x.st 1)
        (letterHandleCropDet x.idx).ring.Ω_g.length) := by
    rw [← hN.banks]; exact h_1
  clear h_1 hV
  sep_apply (lhRunChordTop_banks_in x hN.hole_lt).symm
  sep_apply hN.banks (hp + 145)
  sep_apply congrArg (Assn.list pMeta) hN.meta0
  generalize hBdef : lhRunSphChordBanksSpace (lhRcD x.idx x.st 0) (lhRcD x.idx x.st 1)
    (letterHandleCropDet x.idx).ring.Ω_g.length = B at hS hBk ⊢
  -- 2. The paths `W`.
  sep_apply lhRunChordTop_free_take (hp + 145 + B) (lhRunSphChordPathsWSpace x.idx)
    (lhRunBuildChordPiecesSpace x.idx x.st + x.rem - 145 - B) (by wr_omega)
  have hW1 : hp + 145 + B + lhRunSphChordPathsWSpace x.idx < 2 ^ w := by wr_omega
  have hO1 : hp + 121 + 12 < 2 ^ w := by wr_omega
  sep_step from (lhRunChordTopPathsIn x)
  have hq1 := h
  have hq2 := h_1
  have hqIn := h_2
  have hPW := h_3
  clear h h_1 h_2 h_3
  generalize hWdef : lhRunSphChordPathsWSpace x.idx = W at hS hW1 hq2 ⊢
  sep_apply lhRunChordTop_free_merge h2 (hp + 145 + B + W - h2) (hp + 145 + B + W)
    (lhRunBuildChordPiecesSpace x.idx x.st + x.rem - 145 - B - W) (by wr_omega)
  -- 3. The paths.
  sep_apply lhRunChordTop_rails_in x.idx.S.graph (lhRcD x.idx x.st 0) (lhRcD x.idx x.st 1)
    x.pRc0 x.pRc1
  have hl0 : (x.pRc0.desc (lhRcD x.idx x.st 0)).length = 38 := rfl
  have hl1 : (x.pRc1.desc (lhRcD x.idx x.st 1)).length = 38 := rfl
  have he0 : 0 < (Transaction.mk (lhRcD x.idx x.st 0).rails_S).encode.length := by
    simp [Transaction.encode]
  sep_step
  sep_step
  obtain rfl : pR0 = x.pRc0.pRailsS := hpR0
  obtain rfl : pR1 = x.pRc1.pRailsS := hpR1
  sep_step
  obtain rfl : k = (lhRcD x.idx x.st 0).rails_S.length := hk
  sep_step
  obtain rfl : n = x.idx.n := by rw [hn, hN.rails_len 0]; wr_omega
  clear hn he0
  sep_apply lhRunChordTop_free_take h2 (lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st))
    (hp + 145 + B + W - h2 + (lhRunBuildChordPiecesSpace x.idx x.st + x.rem - 145 - B - W))
    (by wr_omega)
  have hRV := lhRunChordTop_railsValid x hN hF0 hF1 (hp + 133) h2 (by wr_omega) (by wr_omega) hw
  sep_step from (lhRunChordTopRailsIn x)
  have hUe : lhRunSphChordRailsUsed (lhRunChordTopRailsIn x) =
      lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st) := rfl
  clear hRV
  -- 4. The eight chords.
  have hm14 : (lhRunSphChordBanksMeta14 (hp + 145) (lhRcD x.idx x.st 0) (lhRcD x.idx x.st 1)
      (letterHandleCropDet x.idx).ring.Ω_g.length).length = 11 := rfl
  sep_step
  sep_step
  sep_step
  obtain rfl : pOmC = (lhRunSphChordBanksMeta14 (hp + 145) (lhRcD x.idx x.st 0)
      (lhRcD x.idx x.st 1) (letterHandleCropDet x.idx).ring.Ω_g.length).getD 6 0 := hpOmC
  obtain rfl : pLam0 = (lhRunSphChordBanksMeta14 (hp + 145) (lhRcD x.idx x.st 0)
      (lhRcD x.idx x.st 1) (letterHandleCropDet x.idx).ring.Ω_g.length).getD 2 0 := hpLam0
  obtain rfl : pLam1 = (lhRunSphChordBanksMeta14 (hp + 145) (lhRcD x.idx x.st 0)
      (lhRcD x.idx x.st 1) (letterHandleCropDet x.idx).ring.Ω_g.length).getD 5 0 := hpLam1
  sep_apply lhRunChordTop_keep_split
  sep_apply lhRunChordTop_eight_in x q h2 pMeta hp _ _ _
  sep_apply (show Assn.free (h2 + lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st))
      (hp + 145 + B + W - h2 + (lhRunBuildChordPiecesSpace x.idx x.st + x.rem - 145 - B - W) -
        lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st)) =
      Assn.free h3
      (hp + 145 + B + W - h2 + (lhRunBuildChordPiecesSpace x.idx x.st + x.rem - 145 - B - W) -
        lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st)) by rw [hh3, hUe])
  sep_apply lhRunChordTop_free_take h3 (lhRunChordEightD x.idx x.st).space _ (by wr_omega)
  have hOk : (lhRunChordEightD x.idx x.st).Ok w := hN.ok
  have hFa : x.pRf.ann.Fits (lhRunChordEightD x.idx x.st).G (lhRunChordEightD x.idx x.st).MA
      (lhRunChordEightD x.idx x.st).cellsA w := hFrf.1
  have hFA : x.pRf.recA.Fits (lhRunChordEightD x.idx x.st).G
      ((lhRunChordEightD x.idx x.st).rc 0).M_rect ((lhRunChordEightD x.idx x.st).rc 0).rectCells
      w := hFrf.2.1
  have hFB : x.pRf.recB.Fits (lhRunChordEightD x.idx x.st).G
      ((lhRunChordEightD x.idx x.st).rc 1).M_rect ((lhRunChordEightD x.idx x.st).rc 1).rectCells
      w := hFrf.2.2
  have hd0 : x.pRc0.pDesc + 38 < 2 ^ w := (lhRunChordTop_rectFits hF0).1
  have hd1 : x.pRc1.pDesc + 38 < 2 ^ w := (lhRunChordTop_rectFits hF1).1
  have hM12 : pMeta + 12 < 2 ^ w := by wr_omega
  have hOm : (lhRunSphChordBanksMeta14 (hp + 145) (lhRcD x.idx x.st 0) (lhRcD x.idx x.st 1)
      (letterHandleCropDet x.idx).ring.Ω_g.length).getD 6 0 +
      (lhRunChordEightD x.idx x.st).sp.Ωc.length < 2 ^ w := hBF.2.2.2.2.2.2.1
  have hL0 : (lhRunSphChordBanksMeta14 (hp + 145) (lhRcD x.idx x.st 0) (lhRcD x.idx x.st 1)
      (letterHandleCropDet x.idx).ring.Ω_g.length).getD 2 0 +
      ((lhRunChordEightD x.idx x.st).sp.Λ 0).length < 2 ^ w := hBF.2.2.1
  have hL1 : (lhRunSphChordBanksMeta14 (hp + 145) (lhRcD x.idx x.st 0) (lhRcD x.idx x.st 1)
      (letterHandleCropDet x.idx).ring.Ω_g.length).getD 5 0 +
      ((lhRunChordEightD x.idx x.st).sp.Λ 1).length < 2 ^ w := hBF.2.2.2.2.2.1
  have hqW : LhRunPaths4Fits ((lhRunChordEightD x.idx x.st).P 0)
      ((lhRunChordEightD x.idx x.st).P 1) ((lhRunChordEightD x.idx x.st).P 2)
      ((lhRunChordEightD x.idx x.st).P 3) q w :=
    lhRunChordTop_paths4Fits hqIn (by wr_omega)
  have hqS : LhRunPaths4Fits ((lhRunChordEightD x.idx x.st).P 4)
      ((lhRunChordEightD x.idx x.st).P 5) ((lhRunChordEightD x.idx x.st).P 6)
      ((lhRunChordEightD x.idx x.st).P 7) (lhRunChordTopQS (lhRunChordTopRailsIn x) h2) w :=
    lhRunChordTop_paths4Fits (lhRunChordTop_qS_in (lhRunChordTopRailsIn x) h2) (by wr_omega)
  have hO2 : hp + 133 + 12 < 2 ^ w := by wr_omega
  have hO3 : hp + 80 < 2 ^ w := by wr_omega
  have hE3 : h3 + (lhRunChordEightD x.idx x.st).space < 2 ^ w := by wr_omega
  sep_step from (lhRunChordTopEightIn x q h2)
  have h8 := h_1
  clear h_1 hOk hFa hFA hFB hd0 hd1 hM12 hOm hL0 hL1 hqW hqS hO2
  sep_apply (lhRunChordTop_eight_in x q h2 pMeta hp _ _ _).symm
  sep_apply (lhRunChordTop_keep_split _ _).symm
  have hm := lhRunChordTop_meta14 (lhRunChordEightD x.idx x.st) (lhRcD x.idx x.st 0)
    (lhRcD x.idx x.st 1) (letterHandleCropDet x.idx).ring.Ω_g.length (hp + 145) hp h3 h4
  generalize hmdef : lhRunSphChordBanksMeta14 (hp + 145) (lhRcD x.idx x.st 0)
    (lhRcD x.idx x.st 1) (letterHandleCropDet x.idx).ring.Ω_g.length = m at hBF hBk hm hm14 ⊢
  -- 5. The skeleton.
  sep_apply (lhRunChordTop_rails_in x.idx.S.graph (lhRcD x.idx x.st 0) (lhRcD x.idx x.st 1)
    x.pRc0 x.pRc1).symm
  sep_apply lhRunChordTop_skel_in_run x.idx x.st m hp h3 h4
  sep_apply congrArg (Assn.list (pMeta + 14)) hm.symm
  sep_apply (show Assn.free (h3 + (lhRunChordEightD x.idx x.st).space)
      (hp + 145 + B + W - h2 + (lhRunBuildChordPiecesSpace x.idx x.st + x.rem - 145 - B - W) -
        lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st) -
        (lhRunChordEightD x.idx x.st).space) =
      Assn.free h4
      (hp + 145 + B + W - h2 + (lhRunBuildChordPiecesSpace x.idx x.st + x.rem - 145 - B - W) -
        lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st) -
        (lhRunChordEightD x.idx x.st).space) by rw [hh4])
  sep_apply lhRunChordTop_free_take h4 (lhRunSphChordSkelSpace x.idx x.st) _ (by wr_omega)
  have hFlat : (lhRunSphSkelEdges (lhRcD x.idx x.st) (lhSpD x.idx x.st)).flatten.length ≤
      lhRunSphChordSkelSpace x.idx x.st := by
    unfold lhRunSphChordSkelSpace; wr_omega
  have h4e : h4 + (lhRunSphSkelEdges (lhRcD x.idx x.st) (lhSpD x.idx x.st)).flatten.length <
      2 ^ w := by wr_omega
  have hK4 : h4 + lhRunSphChordSkelSpace x.idx x.st < 2 ^ w := by wr_omega
  have hPo : (lhRunChordTopPo (lhRunChordEightD x.idx x.st) m hp h3 h4).Fits (lhRcD x.idx x.st)
      (lhSpD x.idx x.st) w :=
    lhRunChordTop_po_fits _ m hp h3 h4 hN.ok hN.room hBF (by wr_omega) hE3 h4e
  have hM12 : pMeta + 12 < 2 ^ w := by wr_omega
  have hM25 : pMeta + 14 + 11 < 2 ^ w := by wr_omega
  sep_step from (lhRunChordTopSkelIn x (lhRunChordTopPo (lhRunChordEightD x.idx x.st) m hp h3 h4))
  have hS1 := h
  have hS2 := h_1
  have hSk := h_2
  clear h h_1 h_2 hM25 hBF
  -- 6. The summary words.
  sep_apply congrArg (Assn.list (pMeta + 14)) hm
  have hEl := hN.edges_len
  have hoL := lhRunChordTop_offs_len _ hEl
  sep_step
  obtain rfl : flat = (lhRunSphSkelEdges (lhRcD x.idx x.st) (lhSpD x.idx x.st)).flatten.length := by
    rw [hflat]; exact lhRunChordTop_offs_24 _ hEl _
  sep_apply lhRunChordTop_metaEnd_open pMeta
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply lhRunChordTop_meta_join_run x.idx x.st m pMeta hp h3 h4 hm hm14
  -- 7. The end.
  sep_apply (lhRunChordTop_skel_tabs x.idx x.st m hp h3 h4).symm
  rw [show junk = lhRunChordJunk junk from rfl, show junk_1 = lhRunChordJunk junk_1 from rfl,
    show junk_2 = lhRunChordJunk junk_2 from rfl, show junk_3 = lhRunChordJunk junk_3 from rfl]
  sep_apply lhRunChordTop_junk_fold x q hp h2 (lhRunChordJunk junk) (lhRunChordJunk junk_1)
    (lhRunChordJunk junk_2) (lhRunChordJunk junk_3)
  sep_apply lhRunChordTop_free_merge ret (h4 + lhRunSphChordSkelSpace x.idx x.st - ret)
    (h4 + lhRunSphChordSkelSpace x.idx x.st) _ (by wr_omega)
  sep_apply lhRunChordTop_free_eq ret _ (hp + lhRunBuildChordPiecesSpace x.idx x.st + x.rem - ret)
    (by wr_omega)
  have hBlk := lhRunChordTop_block x m q hp B h2 h3 h4 ret (lhRunChordJunk junk)
    (lhRunChordJunk junk_1) (lhRunChordJunk junk_2) (lhRunChordJunk junk_3) hBk hPW h8 hSk hEl hq1
    (by rw [hh3, hUe]) hh4 (by wr_omega)
  have hCe : lhRunSphChordCopyRailsCost (lhRunChordTopRailsIn x) =
      lhRunSphChordCopyRailsCost (lhRunChordRailsD x.idx x.st) := rfl
  have hC := hN.cost
  refine SE.ret (v := ret) (n := 2) ((EvalsTo.reg _).congr_val (by simp [argRegs])) rfl rfl ?_
  sep_exists hp, pMeta, (lhRunChordTopPo (lhRunChordEightD x.idx x.st) m hp h3 h4),
    (lhRunChordTopJunk x q hp h2 (lhRunChordJunk junk) (lhRunChordJunk junk_1)
      (lhRunChordJunk junk_2) (lhRunChordJunk junk_3))

end MinorDecomp
