/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostPaste
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostWriteHdr
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Step 5 Abstract Core: `lcRunHostDoPaste` and `lcRunHostDoPasteAux_meets`

Defines the 2-call descriptor-reading paste wrapper `lcRunHostDoPaste` (`lcRunHostPaste` +
`lcRunHostWriteHdr`) and verifies it against the kernel-opaque abstract specification
`lcRunHostDoPasteAuxSpec` (free of `letterCross*Det`). The `meets_adapt` bridge to
`lcRunHostDoPasteSpec` lives in `BandAlgoLetterCrossRunHostDoPaste.lean`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Descriptor-reading wrapper around `lcRunHostPaste` + `lcRunHostWriteHdr` (2 callee calls). -/
wram_def lcRunHostDoPaste (hostPasteP writeHdrP : ℕ) (pSpDesc, S, hp, fAF, fRF, fNF) {
  pBuf := hp + 38
  pXb := mem[pSpDesc + 0]
  lenXb := mem[pSpDesc + 45]
  pW2N := mem[pSpDesc + 11]
  pS1N := mem[pSpDesc + 9]
  fOut := mem[pSpDesc + 44]
  w2Start := mem[pW2N + 0]
  s1Start := mem[pS1N + 0]
  c0 := mem[hp + 13]
  c1 := mem[hp + 14]
  c3 := mem[hp + 16]
  bdryA := mem[hp + 24]
  bdryR := mem[hp + 25]
  bdryN := mem[hp + 26]
  gamLen := mem[hp + 27]
  fOutNear := mem[pBuf + 2507 * S + fOut]
  hpOut := hostPasteP(pXb, lenXb, w2Start, s1Start, c0, c1, c3, pBuf, hp + 17,
    pBuf + 1580 * S, pBuf + 1581 * S, bdryA, fAF, pBuf + 1582 * S,
    pBuf + 1630 * S, pBuf + 1631 * S, bdryR, fRF, pBuf + 1632 * S,
    pBuf + 2757 * S, pBuf + 3007 * S, pBuf + 3257 * S, fNF, fOutNear, pBuf + 3507 * S,
    pBuf + 40 * S, pBuf + 6268 * S, pBuf + 6524 * S, hp + 28, hp + 29)
  pHMap := mem[hp + 28]
  dHdr := writeHdrP(hp, S, pHMap, fAF, fRF, bdryN, gamLen)
  return hpOut
}

/-- Kernel-opaque input bundle for `lcRunHostDoPasteAuxSpec`. -/
structure LcRunHostDoPasteAuxIn where
  pin : LcRunHostPasteIn
  S : ℕ
  Gn : ℕ
  DSp : List ℕ
  pSpDesc : ℕ
  pXb : ℕ
  pW2Nds : ℕ
  pS1Nds : ℕ
  w2Nds : List ℕ
  s1Nds : List ℕ
  cs : List ℕ
  fOut : ℕ
  nearOtn : List ℕ
  gamLen : ℕ
  nearBdry : ℕ
  hp : ℕ

/-- Pure preconditions for `lcRunHostDoPasteAuxSpec`. -/
def LcRunHostDoPasteAuxIn.Ok (x : LcRunHostDoPasteAuxIn) (w : ℕ) : Prop :=
  let f := x.pin.flags
  1 ≤ x.S ∧
  f.capA = f.farA.F ∧ f.capR = f.farR.F ∧ f.capN = f.nearM.F ∧
  x.pin.rem = 9170 * x.S - lcRunHostPasteSpace x.pin ∧
  lcRunHostPasteSpace x.pin ≤ 9170 * x.S ∧
  x.pin.B.F ≤ 184 * x.S ∧ 16 ≤ x.pin.B.F ∧
  f.Xb.length ≤ 3 * x.S ∧
  f.farA.F ≤ x.S ∧ f.farR.F ≤ x.S ∧ f.nearM.F ≤ 250 * x.S ∧
  f.edgesFlat.length = 40 * x.S ∧
  f.edgesOffs.length = 7 ∧
  (f.edgesFlat.drop (f.edgesOffs.getD 4 0)).take
    (f.edgesOffs.getD 5 0 - f.edgesOffs.getD 4 0) = f.sR ∧
  f.edgesOffs.getD 4 0 ≤ f.edgesOffs.getD 5 0 ∧
  f.edgesOffs.getD 5 0 ≤ f.edgesFlat.length ∧
  LhRunPasteRingValid x.pin.B x.pin.pcs ∧
  0 < x.w2Nds.length ∧ 0 < x.s1Nds.length ∧
  x.w2Nds.getD 0 0 = f.w2Start ∧ x.s1Nds.getD 0 0 = f.s1Start ∧
  x.cs.length = 4 ∧ x.cs.getD 0 0 = f.c0 ∧ x.cs.getD 1 0 = f.c1 ∧ x.cs.getD 3 0 = f.c3 ∧
  x.fOut < x.nearOtn.length ∧ x.nearOtn.length ≤ 250 * x.S ∧
  x.nearOtn.getD x.fOut 0 = f.fOut_near.1 ∧
  x.DSp.length = 75 ∧
  x.DSp.getD 0 0 = x.pXb ∧ x.DSp.getD 9 0 = x.pS1Nds ∧
  x.DSp.getD 11 0 = x.pW2Nds ∧ x.DSp.getD 44 0 = x.fOut ∧
  x.DSp.getD 45 0 = f.Xb.length ∧
  f.Xb.idxOf f.w2Start < f.Xb.length ∧ f.Xb.idxOf f.s1Start < f.Xb.length ∧
  f.Xb.idxOf f.c0 < f.Xb.length ∧
  f.w2Start < x.Gn ∧ f.s1Start < x.Gn ∧ f.c0 < x.Gn ∧ f.c1 < x.Gn ∧ f.c3 < x.Gn ∧
  (f.sR ++ [f.c3]).headD 0 < x.Gn ∧
  x.pSpDesc + 75 < 2 ^ w ∧ x.pXb + f.Xb.length < 2 ^ w ∧
  x.pW2Nds + x.w2Nds.length < 2 ^ w ∧ x.pS1Nds + x.s1Nds.length < 2 ^ w ∧
  x.nearBdry < 2 ^ w ∧ x.gamLen < 2 ^ w ∧
  x.hp + 38 + 15694 * x.S < 2 ^ w ∧ x.Gn + 1 < 2 ^ w ∧ 16 < 2 ^ w

/-- Kernel-opaque specification of `lcRunHostDoPaste`. -/
def lcRunHostDoPasteAuxSpec (w : ℕ) : Spec LcRunHostDoPasteAuxIn where
  pre := fun x args =>
    let f := x.pin.flags
    ⌜args = [x.pSpDesc, x.S, x.hp, f.farA.F, f.farR.F, f.nearM.F] ∧ x.Ok w⌝ *
    Assn.list x.pSpDesc x.DSp *
    Assn.list x.pXb f.Xb *
    Assn.list x.pW2Nds x.w2Nds *
    Assn.list x.pS1Nds x.s1Nds *
    Assn.free x.hp 13 *
    Assn.list (x.hp + 13) x.cs *
    Assn.list (x.hp + 17) f.edgesOffs *
    Assn.list (x.hp + 24) [f.farA_bdry.1] *
    Assn.list (x.hp + 25) [f.farR_bdry.1] *
    Assn.list (x.hp + 26) [x.nearBdry, x.gamLen] *
    Assn.free (x.hp + 28) 1 * Assn.free (x.hp + 29) 9 *
    Assn.list (x.hp + 38) f.edgesFlat *
    Assn.list (x.hp + 38 + 40 * x.S) x.pin.B.encode *
    Assn.list (x.hp + 38 + 1580 * x.S) (tab f.farA.F f.farA.t0N) *
    Assn.list (x.hp + 38 + 1581 * x.S) (tab f.farA.F f.farA.t1N) *
    Assn.list (x.hp + 38 + 1582 * x.S) f.farA.encode *
    Assn.list (x.hp + 38 + 1630 * x.S) (tab f.farR.F f.farR.t0N) *
    Assn.list (x.hp + 38 + 1631 * x.S) (tab f.farR.F f.farR.t1N) *
    Assn.list (x.hp + 38 + 1632 * x.S) f.farR.encode *
    Assn.list (x.hp + 38 + 2507 * x.S) x.nearOtn *
    Assn.list (x.hp + 38 + 2757 * x.S) (tab f.nearM.F f.nearM.t0N) *
    Assn.list (x.hp + 38 + 3007 * x.S) (tab f.nearM.F f.nearM.t1N) *
    Assn.list (x.hp + 38 + 3257 * x.S) (tab f.nearM.F f.nearM.labN) *
    Assn.list (x.hp + 38 + 3507 * x.S) f.nearM.encode *
    Assn.free (x.hp + 38 + 6268 * x.S) (9426 * x.S)
  post := fun x args _ =>
    let f := x.pin.flags
    let res := letterPasteRingDet x.pin.B x.pin.pcs
    ⨆ (pHMap : ℕ) (junkP : Assn),
      ⌜args = [x.pSpDesc, x.S, x.hp, f.farA.F, f.farR.F, f.nearM.F] ∧
        pHMap + res.1.encode.length < 2 ^ w ∧
        Assn.list pHMap res.1.encode *
        Assn.list (x.hp + 38 + 6268 * x.S + 3) ((List.range f.farA.F).map (res.2.2.getD 0 id)) *
        Assn.list (x.hp + 38 + 6268 * x.S + 3 + f.farA.F)
          ((List.range f.farR.F).map (res.2.2.getD 1 id)) *
        Assn.list (x.hp + 38 + 6268 * x.S + 3 + f.farA.F + f.farR.F)
          ((List.range f.nearM.F).map (res.2.2.getD 2 id)) * junkP ≤
          Assn.block (x.hp + 38 + 6268 * x.S) (9426 * x.S)⌝ *
      Assn.list x.pSpDesc x.DSp *
      Assn.list x.pXb f.Xb *
      Assn.list x.pW2Nds x.w2Nds *
      Assn.list x.pS1Nds x.s1Nds *
      Assn.list x.hp [pHMap,
        x.hp + 38 + 6268 * x.S + 3,
        x.hp + 38 + 6268 * x.S + 3 + f.farA.F,
        x.hp + 38 + 6268 * x.S + 3 + f.farA.F + f.farR.F,
        x.nearBdry, x.hp + 38 + 1757 * x.S, x.gamLen,
        x.hp + 38 + 2007 * x.S, x.hp + 38 + 2507 * x.S,
        x.hp + 38 + 1577 * x.S, x.hp + 38 + 1579 * x.S,
        x.hp + 38 + 1627 * x.S, x.hp + 38 + 1629 * x.S] *
      Assn.list (x.hp + 13) x.cs *
      Assn.list (x.hp + 17) f.edgesOffs *
      Assn.list (x.hp + 24) [f.farA_bdry.1] *
      Assn.list (x.hp + 25) [f.farR_bdry.1] *
      Assn.list (x.hp + 26) [x.nearBdry, x.gamLen] *
      Assn.block (x.hp + 28) 10 *
      Assn.list (x.hp + 38) f.edgesFlat *
      Assn.list (x.hp + 38 + 40 * x.S) x.pin.B.encode *
      Assn.list (x.hp + 38 + 1580 * x.S) (tab f.farA.F f.farA.t0N) *
      Assn.list (x.hp + 38 + 1581 * x.S) (tab f.farA.F f.farA.t1N) *
      Assn.list (x.hp + 38 + 1582 * x.S) f.farA.encode *
      Assn.list (x.hp + 38 + 1630 * x.S) (tab f.farR.F f.farR.t0N) *
      Assn.list (x.hp + 38 + 1631 * x.S) (tab f.farR.F f.farR.t1N) *
      Assn.list (x.hp + 38 + 1632 * x.S) f.farR.encode *
      Assn.list (x.hp + 38 + 2507 * x.S) x.nearOtn *
      Assn.list (x.hp + 38 + 2757 * x.S) (tab f.nearM.F f.nearM.t0N) *
      Assn.list (x.hp + 38 + 3007 * x.S) (tab f.nearM.F f.nearM.t1N) *
      Assn.list (x.hp + 38 + 3257 * x.S) (tab f.nearM.F f.nearM.labN) *
      Assn.list (x.hp + 38 + 3507 * x.S) f.nearM.encode *
      Assn.list pHMap res.1.encode *
      Assn.list (x.hp + 38 + 6268 * x.S + 3) ((List.range f.farA.F).map (res.2.2.getD 0 id)) *
      Assn.list (x.hp + 38 + 6268 * x.S + 3 + f.farA.F)
        ((List.range f.farR.F).map (res.2.2.getD 1 id)) *
      Assn.list (x.hp + 38 + 6268 * x.S + 3 + f.farA.F + f.farR.F)
        ((List.range f.nearM.F).map (res.2.2.getD 2 id)) *
      junkP

end

private theorem free_split_le_dpa (p a b : ℕ) (h : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by wr_omega]
  exact Assn.free_add p a (b - a)

private theorem free_le_block_dpa (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block (a := p) (l := List.replicate n 0) List.length_replicate

private theorem block_merge_dpa (p a b : ℕ) {q : ℕ} (hq : q = p + a) :
    Assn.block p a * Assn.block q b = Assn.block p (a + b) := by
  subst hq; exact (Assn.block_add p a b).symm

private theorem getElem_eq_getD_dpa {l : List ℕ} {i v : ℕ} (hi : i < l.length)
    (h : l.getD i 0 = v) : l[i]'hi = v := by
  rwa [List.getD_eq_getElem _ _ hi] at h

private theorem paste_totF_le_dpa (pin : LcRunHostPasteIn) (S : ℕ)
    (hB : pin.B.F ≤ 184 * S) (hA : pin.flags.farA.F ≤ S)
    (hR : pin.flags.farR.F ≤ S) (hN : pin.flags.nearM.F ≤ 250 * S) :
    lhRunPasteTotF pin.B pin.pcs ≤ 436 * S := by
  dsimp only [lhRunPasteTotF, LcRunHostPasteIn.pcs]; simp only [List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]; wr_omega

public theorem lcRunHostPasteSpace_le_9170 (pin : LcRunHostPasteIn) (S : ℕ) (hS : 1 ≤ S)
    (hB : pin.B.F ≤ 184 * S) (hA : pin.flags.farA.F ≤ S)
    (hR : pin.flags.farR.F ≤ S) (hN : pin.flags.nearM.F ≤ 250 * S) :
    lcRunHostPasteSpace pin ≤ 9170 * S := by
  have hT := paste_totF_le_dpa pin S hB hA hR hN
  dsimp only [lcRunHostPasteSpace, lhRunPasteRingSpace]
  have hL : pin.pcs.length = 3 := rfl
  rw [hL]; wr_omega

private theorem paste_cost_le_dpa (pin : LcRunHostPasteIn) (S : ℕ) (hS : 1 ≤ S)
    (hB : pin.B.F ≤ 184 * S) (hXb : pin.flags.Xb.length ≤ 3 * S)
    (hA : pin.flags.farA.F ≤ S) (hR : pin.flags.farR.F ≤ S) (hN : pin.flags.nearM.F ≤ 250 * S) :
    lcRunHostPasteCost pin + 500 ≤ 1080000 * S := by
  have hT := paste_totF_le_dpa pin S hB hA hR hN
  dsimp only [lcRunHostPasteCost, lcCrossHostFlagsCost, LcRunHostPasteIn.trackLen]; wr_omega

private theorem paste_pack_block_dpa (pTr S fAF fRF fNF pHMap ret : ℕ)
    (lH lA lR lN : List ℕ) (junk : Assn)
    (hA : lA.length = fAF) (hR : lR.length = fRF) (hN : lN.length = fNF)
    (htr : 3 + fAF + fRF + fNF ≤ 256 * S)
    (hlo : pTr + 256 * S ≤ ret) (hhi : ret ≤ pTr + 256 * S + 9170 * S)
    (hJ : Assn.list pHMap lH * junk ≤ Assn.block (pTr + 256 * S) (ret - (pTr + 256 * S))) :
    Assn.list pHMap lH *
    Assn.list (pTr + 3) lA *
    Assn.list (pTr + 3 + fAF) lR *
    Assn.list (pTr + 3 + fAF + fRF) lN *
    (Assn.block pTr 3 *
     Assn.block (pTr + (3 + fAF + fRF + fNF)) (256 * S - (3 + fAF + fRF + fNF)) *
     Assn.block ret (pTr + 256 * S + 9170 * S - ret) *
     junk) ≤
    Assn.block pTr (9426 * S) := by
  have hL : Assn.list pHMap lH * Assn.list (pTr + 3) lA * Assn.list (pTr + 3 + fAF) lR *
      Assn.list (pTr + 3 + fAF + fRF) lN *
      (Assn.block pTr 3 * Assn.block (pTr + (3 + fAF + fRF + fNF)) (256 * S - (3 + fAF + fRF + fNF)) *
       Assn.block ret (pTr + 256 * S + 9170 * S - ret) * junk) =
      (Assn.block pTr 3 * Assn.list (pTr + 3) lA * Assn.list (pTr + 3 + fAF) lR *
       Assn.list (pTr + 3 + fAF + fRF) lN *
       Assn.block (pTr + (3 + fAF + fRF + fNF)) (256 * S - (3 + fAF + fRF + fNF))) *
      ((Assn.list pHMap lH * junk) * Assn.block ret (pTr + 256 * S + 9170 * S - ret)) := by ac_rfl
  rw [hL]
  calc _ ≤ (Assn.block pTr 3 * Assn.block (pTr + 3) fAF * Assn.block (pTr + 3 + fAF) fRF *
          Assn.block (pTr + 3 + fAF + fRF) fNF *
          Assn.block (pTr + (3 + fAF + fRF + fNF)) (256 * S - (3 + fAF + fRF + fNF))) *
         (Assn.block (pTr + 256 * S) (ret - (pTr + 256 * S)) *
          Assn.block ret (pTr + 256 * S + 9170 * S - ret)) := by
        gcongr
        · exact Assn.list_le_block hA
        · exact Assn.list_le_block hR
        · exact Assn.list_le_block hN
    _ = Assn.block pTr (9426 * S) := by
        rw [block_merge_dpa pTr 3 fAF rfl,
          block_merge_dpa pTr (3 + fAF) fRF (by wr_omega),
          block_merge_dpa pTr (3 + fAF + fRF) fNF (by wr_omega),
          block_merge_dpa pTr (3 + fAF + fRF + fNF) (256 * S - (3 + fAF + fRF + fNF)) (by wr_omega),
          show 3 + fAF + fRF + fNF + (256 * S - (3 + fAF + fRF + fNF)) = 256 * S by wr_omega,
          block_merge_dpa (pTr + 256 * S) (ret - (pTr + 256 * S)) (pTr + 256 * S + 9170 * S - ret)
            (by wr_omega),
          show ret - (pTr + 256 * S) + (pTr + 256 * S + 9170 * S - ret) = 9170 * S by wr_omega,
          block_merge_dpa pTr (256 * S) (9170 * S) rfl]
        congr 1; wr_omega

private theorem paste_trackLen_eq_dpa (pin : LcRunHostPasteIn) :
    pin.trackLen = 3 + pin.flags.farA.F + pin.flags.farR.F + pin.flags.nearM.F := rfl

attribute [local irreducible] LcRunHostPasteIn.pcs LcRunHostPasteIn.trackLen
  lcRunHostPasteSpace lcRunHostPasteCost lhRunPasteTotF lhRunPasteRingSpace letterPasteRingDet

set_option maxHeartbeats 800000 in
/-- Kernel-opaque abstract verification of `lcRunHostDoPaste`. -/
public theorem lcRunHostDoPasteAux_meets {w : ℕ} {p : Program} {fn hostPasteP writeHdrP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoPaste hostPasteP writeHdrP))
    (hPaste : Meets w p hostPasteP ((lcRunHostPasteSpec w).withCost fun x _ =>
      lcRunHostPasteCost x))
    (hHdr : Meets w p writeHdrP ((lcRunHostWriteHdrSpec w).withCost fun _ _ =>
      lcRunHostWriteHdrCost)) :
    Meets w p fn ((lcRunHostDoPasteAuxSpec w).withCost fun x _ => 1080000 * x.S) := by
  sep_enter x with hOk
  obtain ⟨hS_pos, hCapA, hCapR, hCapN, hRem, hSpLe, hB_le, hB16, hXb_le, hA_le, hR_le, hN_le,
    hFlatL, hOffsL, hsR_eq, ho45, ho5fl, hValid, hw2p, hs1p, hw20, hs10, hcsL, hc0, hc1, hc3,
    hfOutLt, hOtnL, hfOut0, hDSpL, hSp0, hSp9, hSp11, hSp44, hSp45,
    hXbW2, hXbS1, hXbC0, hw2G, hs1G, hc0G, hc1G, hc3G, hsRG,
    hSpD, hXbW, hW2W, hS1W, hBdryNW, hGamLW, hhpW, hGnW, hw16⟩ := hOk
  have hSp0' : x.DSp[0]'(by wr_omega) = x.pXb := getElem_eq_getD_dpa (by wr_omega) hSp0
  have hSp9' : x.DSp[9]'(by wr_omega) = x.pS1Nds := getElem_eq_getD_dpa (by wr_omega) hSp9
  have hSp11' : x.DSp[11]'(by wr_omega) = x.pW2Nds := getElem_eq_getD_dpa (by wr_omega) hSp11
  have hSp44' : x.DSp[44]'(by wr_omega) = x.fOut := getElem_eq_getD_dpa (by wr_omega) hSp44
  have hSp45' : x.DSp[45]'(by wr_omega) = x.pin.flags.Xb.length := getElem_eq_getD_dpa (by wr_omega) hSp45
  have hw20' : x.w2Nds[0]'hw2p = x.pin.flags.w2Start := getElem_eq_getD_dpa hw2p hw20
  have hs10' : x.s1Nds[0]'hs1p = x.pin.flags.s1Start := getElem_eq_getD_dpa hs1p hs10
  have hc0' : x.cs[0]'(by wr_omega) = x.pin.flags.c0 := getElem_eq_getD_dpa (by wr_omega) hc0
  have hc1' : x.cs[1]'(by wr_omega) = x.pin.flags.c1 := getElem_eq_getD_dpa (by wr_omega) hc1
  have hc3' : x.cs[3]'(by wr_omega) = x.pin.flags.c3 := getElem_eq_getD_dpa (by wr_omega) hc3
  have hfOut0' : x.nearOtn[x.fOut]'hfOutLt = x.pin.flags.fOut_near.1 :=
    getElem_eq_getD_dpa hfOutLt hfOut0
  clear hSp0 hSp9 hSp11 hSp44 hSp45 hw20 hs10 hc0 hc1 hc3 hfOut0
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst hpBuf hpXb hlenXb hpW2N hpS1N hfOut hw2Start hs1Start hc0 hc1 hc3
    hbdryA hbdryR hbdryN hgamLen hfOutNear
  simp only [hSp0', hSp45', hSp11', hSp9', hSp44', hw20', hs10', hc0', hc1', hc3',
    List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_sub_cancel_left, hfOut0']
  clear hSpD hDSpL hSp0' hSp9' hSp11' hSp44' hSp45' hw20' hs10' hc0' hc1' hc3' hfOut0'
    hW2W hS1W hw2p hs1p hcsL hfOutLt hOtnL
  have hTrEq : x.pin.trackLen = 3 + x.pin.flags.farA.F + x.pin.flags.farR.F + x.pin.flags.nearM.F :=
    paste_trackLen_eq_dpa x.pin
  have hTrLe : x.pin.trackLen ≤ 256 * x.S := by wr_omega
  have hTotF : lhRunPasteTotF x.pin.B x.pin.pcs ≤ 436 * x.S :=
    paste_totF_le_dpa x.pin x.S hB_le hA_le hR_le hN_le
  sep_apply (free_split_le_dpa (x.hp + 38 + 6268 * x.S) (256 * x.S) (9426 * x.S) (by wr_omega))
  have eP1 : x.hp + 38 + 6268 * x.S + 256 * x.S = x.hp + 38 + 6524 * x.S := by wr_omega
  have eP2 : 9426 * x.S - 256 * x.S = 9170 * x.S := by wr_omega
  rw [eP1, eP2]
  sep_apply (free_split_le_dpa (x.hp + 38 + 6268 * x.S) x.pin.trackLen (256 * x.S) hTrLe)
  have eSpRem : lcRunHostPasteSpace x.pin + x.pin.rem = 9170 * x.S := by wr_omega
  sep_apply (show Assn.free (x.hp + 38 + 6524 * x.S) (9170 * x.S) =
      Assn.free (x.hp + 38 + 6524 * x.S) (lcRunHostPasteSpace x.pin + x.pin.rem) by rw [eSpRem])
  sep_apply (show Assn.list (x.hp + 38 + 1580 * x.S) (tab x.pin.flags.farA.F x.pin.flags.farA.t0N) =
      Assn.list (x.hp + 38 + 1580 * x.S) (tab x.pin.flags.capA x.pin.flags.farA.t0N) by rw [hCapA])
  sep_apply (show Assn.list (x.hp + 38 + 1581 * x.S) (tab x.pin.flags.farA.F x.pin.flags.farA.t1N) =
      Assn.list (x.hp + 38 + 1581 * x.S) (tab x.pin.flags.capA x.pin.flags.farA.t1N) by rw [hCapA])
  sep_apply (show Assn.list (x.hp + 38 + 1630 * x.S) (tab x.pin.flags.farR.F x.pin.flags.farR.t0N) =
      Assn.list (x.hp + 38 + 1630 * x.S) (tab x.pin.flags.capR x.pin.flags.farR.t0N) by rw [hCapR])
  sep_apply (show Assn.list (x.hp + 38 + 1631 * x.S) (tab x.pin.flags.farR.F x.pin.flags.farR.t1N) =
      Assn.list (x.hp + 38 + 1631 * x.S) (tab x.pin.flags.capR x.pin.flags.farR.t1N) by rw [hCapR])
  sep_apply (show Assn.list (x.hp + 38 + 2757 * x.S) (tab x.pin.flags.nearM.F x.pin.flags.nearM.t0N) =
      Assn.list (x.hp + 38 + 2757 * x.S) (tab x.pin.flags.capN x.pin.flags.nearM.t0N) by rw [hCapN])
  sep_apply (show Assn.list (x.hp + 38 + 3007 * x.S) (tab x.pin.flags.nearM.F x.pin.flags.nearM.t1N) =
      Assn.list (x.hp + 38 + 3007 * x.S) (tab x.pin.flags.capN x.pin.flags.nearM.t1N) by rw [hCapN])
  sep_apply (show Assn.list (x.hp + 38 + 3257 * x.S) (tab x.pin.flags.nearM.F x.pin.flags.nearM.labN) =
      Assn.list (x.hp + 38 + 3257 * x.S) (tab x.pin.flags.capN x.pin.flags.nearM.labN) by rw [hCapN])
  have hFlatW : x.hp + 38 + x.pin.flags.edgesFlat.length < 2 ^ w := by wr_omega
  have hOffsW : x.hp + 17 + 7 < 2 ^ w := by wr_omega
  have hAT0W : x.hp + 38 + 1580 * x.S + x.pin.flags.capA < 2 ^ w := by wr_omega
  have hAT1W : x.hp + 38 + 1581 * x.S + x.pin.flags.capA < 2 ^ w := by wr_omega
  have hEncAW : x.hp + 38 + 1582 * x.S + 1 + 4 * x.pin.flags.farA.F < 2 ^ w := by wr_omega
  have hRT0W : x.hp + 38 + 1630 * x.S + x.pin.flags.capR < 2 ^ w := by wr_omega
  have hRT1W : x.hp + 38 + 1631 * x.S + x.pin.flags.capR < 2 ^ w := by wr_omega
  have hEncRW : x.hp + 38 + 1632 * x.S + 1 + 4 * x.pin.flags.farR.F < 2 ^ w := by wr_omega
  have hNT0W : x.hp + 38 + 2757 * x.S + x.pin.flags.capN < 2 ^ w := by wr_omega
  have hNT1W : x.hp + 38 + 3007 * x.S + x.pin.flags.capN < 2 ^ w := by wr_omega
  have hNLbW : x.hp + 38 + 3257 * x.S + x.pin.flags.capN < 2 ^ w := by wr_omega
  have hEncNW : x.hp + 38 + 3507 * x.S + 1 + 4 * x.pin.flags.nearM.F < 2 ^ w := by wr_omega
  have hBW : x.hp + 38 + 40 * x.S + 1 + 4 * x.pin.B.F < 2 ^ w := by wr_omega
  have hTrW : x.hp + 38 + 6268 * x.S + x.pin.trackLen < 2 ^ w := by wr_omega
  have hHp0W : x.hp + 38 + 6524 * x.S + lcRunHostPasteSpace x.pin + x.pin.rem < 2 ^ w := by wr_omega
  have hOutPW : x.hp + 28 + 1 < 2 ^ w := by wr_omega
  have hScrPW : x.hp + 29 + 9 < 2 ^ w := by wr_omega
  have hTotFW : 2 * lhRunPasteTotF x.pin.B x.pin.pcs + 2 < 2 ^ w := by wr_omega
  have hw2W : x.pin.flags.w2Start < 2 ^ w := by wr_omega
  have hs1W : x.pin.flags.s1Start < 2 ^ w := by wr_omega
  have hc0W : x.pin.flags.c0 < 2 ^ w := by wr_omega
  have hc1W : x.pin.flags.c1 + 1 < 2 ^ w := by wr_omega
  have hc3W : x.pin.flags.c3 + 1 < 2 ^ w := by wr_omega
  have hsRW : (x.pin.flags.sR ++ [x.pin.flags.c3]).headD 0 + 1 < 2 ^ w := by wr_omega
  have hcapALe : x.pin.flags.farA.F ≤ x.pin.flags.capA := by wr_omega
  have hcapRLe : x.pin.flags.farR.F ≤ x.pin.flags.capR := by wr_omega
  have hcapNLe : x.pin.flags.nearM.F ≤ x.pin.flags.capN := by wr_omega
  sep_step from x.pin with hretLo hretHi hpFinLe hJunkLe
  clear hFlatL hOffsL hsR_eq ho45 ho5fl hValid hXbW2 hXbS1 hXbC0 hw2G hs1G hc0G hc1G hc3G hsRG
    hXbW hGnW hw16 hFlatW hOffsW hAT0W hAT1W hEncAW hRT0W hRT1W hEncRW hNT0W hNT1W hNLbW hEncNW
    hBW hTrW hHp0W hOutPW hScrPW hTotFW hw2W hs1W hc0W hc1W hc3W hsRW hcapALe hcapRLe hcapNLe
    hB16 hTotF
  rw [hCapA, hCapR, hCapN]
  sep_step
  simp only [List.getElem_cons_zero] at hpHMap
  subst pHMap
  have hHdrW : x.hp + 38 + 6268 * x.S + 3 + x.pin.flags.farA.F + x.pin.flags.farR.F < 2 ^ w := by
    wr_omega
  have hpFinW : pFinal < 2 ^ w := by wr_omega
  sep_step from (x.hp, x.S, pFinal, x.pin.flags.farA.F, x.pin.flags.farR.F, x.nearBdry, x.gamLen)
  sep_apply (show Assn.list (x.hp + 28) [pFinal] ≤ Assn.block (x.hp + 28) 1 from
    Assn.list_le_block rfl)
  sep_apply (block_merge_dpa (x.hp + 28) 1 9 rfl)
  sep_apply (free_le_block_dpa (x.hp + 38 + 6268 * x.S + x.pin.trackLen)
    (256 * x.S - x.pin.trackLen))
  sep_apply (free_le_block_dpa hpOut
    (x.hp + 38 + 6524 * x.S + lcRunHostPasteSpace x.pin + x.pin.rem - hpOut))
  have hFinW : pFinal + (letterPasteRingDet x.pin.B x.pin.pcs).1.encode.length < 2 ^ w := by wr_omega
  have hOffEq : x.hp + 38 + 6524 * x.S + lcRunHostPasteSpace x.pin + x.pin.rem - hpOut =
      x.hp + 38 + 6268 * x.S + 256 * x.S + 9170 * x.S - hpOut := by wr_omega
  rw [hOffEq, hTrEq]
  obtain ⟨junkP, hjEq, hjLe⟩ : ∃ J : Assn,
      (Assn.block (x.hp + 38 + 6268 * x.S) 3 *
       Assn.block (x.hp + 38 + 6268 * x.S + (3 + x.pin.flags.farA.F + x.pin.flags.farR.F + x.pin.flags.nearM.F))
         (256 * x.S - (3 + x.pin.flags.farA.F + x.pin.flags.farR.F + x.pin.flags.nearM.F)) *
       Assn.block hpOut (x.hp + 38 + 6268 * x.S + 256 * x.S + 9170 * x.S - hpOut) *
       junk) = J ∧
      Assn.list pFinal (letterPasteRingDet x.pin.B x.pin.pcs).1.encode *
      Assn.list (x.hp + 38 + 6268 * x.S + 3)
        ((List.range x.pin.flags.farA.F).map ((letterPasteRingDet x.pin.B x.pin.pcs).2.2.getD 0 id)) *
      Assn.list (x.hp + 38 + 6268 * x.S + 3 + x.pin.flags.farA.F)
        ((List.range x.pin.flags.farR.F).map ((letterPasteRingDet x.pin.B x.pin.pcs).2.2.getD 1 id)) *
      Assn.list (x.hp + 38 + 6268 * x.S + 3 + x.pin.flags.farA.F + x.pin.flags.farR.F)
        ((List.range x.pin.flags.nearM.F).map ((letterPasteRingDet x.pin.B x.pin.pcs).2.2.getD 2 id)) * J ≤
        Assn.block (x.hp + 38 + 6268 * x.S) (9426 * x.S) := by
    refine ⟨_, rfl, ?_⟩
    exact paste_pack_block_dpa (x.hp + 38 + 6268 * x.S) x.S
      x.pin.flags.farA.F x.pin.flags.farR.F x.pin.flags.nearM.F pFinal hpOut
      (letterPasteRingDet x.pin.B x.pin.pcs).1.encode
      ((List.range x.pin.flags.farA.F).map ((letterPasteRingDet x.pin.B x.pin.pcs).2.2.getD 0 id))
      ((List.range x.pin.flags.farR.F).map ((letterPasteRingDet x.pin.B x.pin.pcs).2.2.getD 1 id))
      ((List.range x.pin.flags.nearM.F).map ((letterPasteRingDet x.pin.B x.pin.pcs).2.2.getD 2 id))
      junk (by simp) (by simp) (by simp) (by wr_omega) (by wr_omega) (by wr_omega)
      (by rw [eP1]; exact hJunkLe)
  have hCost : lcRunHostPasteCost x.pin + lcRunHostWriteHdrCost + 350 ≤ 1080000 * x.S := by
    have := paste_cost_le_dpa x.pin x.S hS_pos hB_le hXb_le hA_le hR_le hN_le
    dsimp only [lcRunHostWriteHdrCost]; wr_omega
  refine SE.ret (v := hpOut) (n := 2) ((EvalsTo.reg 22).congr_val rfl) rfl rfl ?_
  dsimp only [lcRunHostDoPasteAuxSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (le_iSup_of_le pFinal (le_iSup_of_le junkP le_rfl)) le_rfl)
  refine le_trans (Assn.mul_le_mul_of_le (Assn.noDebt_credits (by wr_omega)) le_rfl) ?_
  refine le_trans (le_of_eq (mul_comm _ _)) ?_
  refine Assn.mul_le_mul_of_le ?_ le_rfl
  simp only [mul_assoc]
  refine Assn.le_pure_mul (And.intro trivial (And.intro hFinW (by simpa only [mul_assoc] using hjLe))) ?_
  rw [← hjEq]
  simp only [List.prod_cons, List.prod_nil, mul_one, show (1 : ℕ) + 9 = 10 from rfl]
  exact le_of_eq (by ac_rfl)

end MinorDecomp
