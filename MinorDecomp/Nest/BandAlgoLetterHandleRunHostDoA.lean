/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostPeelFar
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostPeelPack
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSkel
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Slice 1, Shared Far-Peel Slice, & Slice 2 Wrappers (`BandAlgoLetterHandleRunHostDoA`)

Three compact 1–2 call wrappers for Stage (e):

1. `lhRunHostDoSkel` (1 call to `lhRunHostSkel`): builds `B_host.encode` at `pBuf + 0` and keeps
   `corners`, `csrListOffs edges`, and `edges.flatten` at `pBuf + 260 * S + {26, 34, 47}`.
2. `lhRunHostPeelFarSlice` (1 call to `lhRunHostPeelFar`): shared descriptor-reading far-peel
   slice wrapper reading `(F, pT0, pT1, pT2, pLab)` from `pRfD`, peeling on `pSlice[0..10S]` and
   `pSlice[20S..60S]`, and storing `F'` at `pFOut`. Reused for `farA`, `farRA`, and `farRB`.
3. `lhRunHostDoPeelA` (2 calls: `lhRunHostPackCh4`, `lhRunHostPeelFarSlice`): packs `W1..W4` and
   peels `farA` on Slice 2 (`pBuf + 560 * S`, size `60 * S`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunHostDoSkel`: Slice 1 Wrapper (`pBuf + 0`, size `560 * S`) -/

/-- Input record for `lhRunHostDoSkel`. -/
structure LhRunHostDoSkelIn where
  skel : LhRunHostSkelIn
  hp : ℕ
  S : ℕ

/-- Run `lhRunHostSkel` on Slice 1 (`pBOut = hp + 16`, `pScr = hp + 16 + 260 * S`) (1 call). -/
wram_def lhRunHostDoSkel (skelP : ℕ) (pRcAD, pRcBD, pSpD, hp, S) {
  pBOut := hp + 16
  pScr := pBOut + 260 * S
  bLen := skelP(pRcAD, pRcBD, pSpD, pBOut, pScr, 4 * S, 64 * S)
  return bLen
}

/-- Linear cost of `lhRunHostDoSkel`. -/
def lhRunHostDoSkelCost (x : LhRunHostDoSkelIn) : ℕ :=
  lhRunHostSkelCost x.skel + 100

/-- Preconditions for `lhRunHostDoSkel`. -/
structure LhRunHostDoSkelIn.Ok (x : LhRunHostDoSkelIn) (w : ℕ) : Prop where
  hS4 : 4 ≤ x.S
  hSkelOk : x.skel.Ok w
  hpBOut : x.skel.pBOut = x.hp + 16
  hpScr : x.skel.pScr = x.hp + 16 + 260 * x.S
  hCapFlat : x.skel.capFlat = 4 * x.S
  hCapF : x.skel.capF = 64 * x.S
  hSliceW : x.hp + 16 + 560 * x.S < 2 ^ w

/-- Specification of `lhRunHostDoSkel`. -/
def lhRunHostDoSkelSpec (w : ℕ) : Spec LhRunHostDoSkelIn where
  pre := fun x args =>
    ⌜args = [x.skel.pRcAD, x.skel.pRcBD, x.skel.pSpD, x.hp, x.S] ∧ x.Ok w⌝ *
    x.skel.toEdgesIn.roTabs *
    Assn.free (x.hp + 16) (560 * x.S)
  post := fun x args ret =>
    let pBuf := x.hp + 16
    let pScr := pBuf + 260 * x.S
    let fl := x.skel.toEdgesIn.edges.flatten
    ⌜args = [x.skel.pRcAD, x.skel.pRcBD, x.skel.pSpD, x.hp, x.S] ∧
      ret = x.skel.B.encode.length ∧ fl.length ≤ 4 * x.S⌝ *
    x.skel.toEdgesIn.roTabs *
    Assn.list pBuf x.skel.B.encode *
    Assn.block (pBuf + x.skel.B.encode.length) (260 * x.S - x.skel.B.encode.length) *
    Assn.block pScr 26 *
    Assn.list (pScr + 26) (lhHostCorners x.skel.toSkelListsIn.toListsIn) *
    Assn.list (pScr + 34) (csrListOffs x.skel.toEdgesIn.edges) *
    Assn.list (pScr + 47) fl *
    Assn.block (pScr + 47 + fl.length) (300 * x.S - 47 - fl.length)

/-! ## 2. `lhRunHostPeelFarSlice`: Shared Far-Peel Slice Wrapper -/

/-- Input record for `lhRunHostPeelFarSlice`. -/
structure LhRunHostPeelFarSliceIn where
  peel : LhRunHostPeelFarIn
  rfD : List ℕ
  pRfD : ℕ
  pSlice : ℕ
  pFOut : ℕ
  S : ℕ

/-- Read `(F, pT0, pT1, pT2, pLab)` from `pRfD`, run `lhRunHostPeelFar` on `pSlice`, and store
`F'` at `pFOut` (1 call). -/
wram_def lhRunHostPeelFarSlice (peelFarP : ℕ)
    (pRfD, f, len, k, pI1, pI2, pPhiF, pPhiO, pSlice, pBdry, pFOut, S) {
  F := mem[pRfD + 0]
  pT0 := mem[pRfD + 2]
  pT1 := mem[pRfD + 3]
  pT2 := mem[pRfD + 4]
  pLab := mem[pRfD + 5]
  F' := peelFarP(pT0, pT1, pT2, pLab, F, f, len, k, pI1, pI2, pPhiF, pPhiO,
    pSlice, pSlice + 2 * S, pSlice + 3 * S, pSlice + 4 * S,
    pBdry, pSlice + 5 * S, pSlice + 20 * S, 8 * S)
  mem[pFOut] := F'
  return F'
}

/-- Linear cost of `lhRunHostPeelFarSlice`. -/
def lhRunHostPeelFarSliceCost (x : LhRunHostPeelFarSliceIn) : ℕ :=
  lhRunHostPeelFarCost x.peel + 160

/-- Read-only refinement map tables of `lhRunHostPeelFarSlice`. -/
def LhRunHostPeelFarSliceIn.mapRo (x : LhRunHostPeelFarSliceIn) : Assn :=
  Assn.list x.pRfD x.rfD *
  Assn.list x.peel.pT0 (mapT0Table x.peel.M.toMap) *
  Assn.list x.peel.pT1 (mapT1Table x.peel.M.toMap) *
  Assn.list x.peel.pT2 (mapT2Table x.peel.M.toMap) *
  Assn.list x.peel.pLab (nodeMapLabEnc x.peel.M)

/-- Output peeled tables on `pSlice[0..10S]` plus `[bdry]` and `[F']`. -/
def LhRunHostPeelFarSliceIn.outTabs (x : LhRunHostPeelFarSliceIn) : Assn :=
  let pl := x.peel.peel
  Assn.list x.peel.pBdry [pl.2.2.2] *
  Assn.list x.pFOut [pl.1.F] *
  Assn.list x.pSlice pl.2.1 * Assn.block (x.pSlice + x.peel.M.F) (2 * x.S - x.peel.M.F) *
  Assn.list (x.pSlice + 2 * x.S) pl.2.2.1 *
  Assn.block (x.pSlice + 2 * x.S + x.peel.M.F) (x.S - x.peel.M.F) *
  Assn.list (x.pSlice + 3 * x.S) (tab pl.1.F pl.1.t0N) *
  Assn.block (x.pSlice + 3 * x.S + pl.1.F) (x.S - pl.1.F) *
  Assn.list (x.pSlice + 4 * x.S) (tab pl.1.F pl.1.t1N) *
  Assn.block (x.pSlice + 4 * x.S + pl.1.F) (x.S - pl.1.F) *
  Assn.list (x.pSlice + 5 * x.S) pl.1.encode *
  Assn.block (x.pSlice + 5 * x.S + pl.1.encode.length) (5 * x.S - pl.1.encode.length)

/-- Preconditions for `lhRunHostPeelFarSlice`. -/
structure LhRunHostPeelFarSliceIn.Ok (x : LhRunHostPeelFarSliceIn) (w : ℕ) : Prop where
  hS4 : 4 ≤ x.S
  hFS : x.peel.M.F ≤ x.S
  hPeelOk : x.peel.Ok w
  hRfDL : 6 ≤ x.rfD.length
  hRf0 : x.rfD.getD 0 0 = x.peel.M.F
  hRf2 : x.rfD.getD 2 0 = x.peel.pT0
  hRf3 : x.rfD.getD 3 0 = x.peel.pT1
  hRf4 : x.rfD.getD 4 0 = x.peel.pT2
  hRf5 : x.rfD.getD 5 0 = x.peel.pLab
  hpSide : x.peel.pSide = x.pSlice
  hpOTN : x.peel.pOTN = x.pSlice + 2 * x.S
  hpNT0 : x.peel.pNT0 = x.pSlice + 3 * x.S
  hpNT1 : x.peel.pNT1 = x.pSlice + 4 * x.S
  hpEnc : x.peel.pEnc = x.pSlice + 5 * x.S
  hpScr : x.peel.pScr = x.pSlice + 20 * x.S
  hCapCyc : x.peel.capCyc = 8 * x.S
  hpRfDW : x.pRfD + x.rfD.length < 2 ^ w
  hpFOutW : x.pFOut + 1 < 2 ^ w
  hSliceW : x.pSlice + 60 * x.S < 2 ^ w

/-- Specification of `lhRunHostPeelFarSlice`. -/
def lhRunHostPeelFarSliceSpec (w : ℕ) : Spec LhRunHostPeelFarSliceIn where
  pre := fun x args =>
    let phis := x.peel.chs.map (·.2.2)
    ⌜args = [x.pRfD, x.peel.f.1, x.peel.len, x.peel.chs.length,
        x.peel.pI1, x.peel.pI2, x.peel.pPhiF, x.peel.pPhiO,
        x.pSlice, x.peel.pBdry, x.pFOut, x.S] ∧ x.Ok w⌝ *
    x.mapRo *
    Assn.list x.peel.pI1 (x.peel.chs.map (·.1)) *
    Assn.list x.peel.pI2 (x.peel.chs.map (·.2.1)) *
    Assn.list x.peel.pPhiF phis.flatten *
    Assn.list x.peel.pPhiO (csrListOffs phis) *
    Assn.free x.peel.pBdry 1 *
    Assn.free x.pFOut 1 *
    Assn.free x.pSlice (10 * x.S) *
    Assn.free (x.pSlice + 20 * x.S) (40 * x.S)
  post := fun x args ret =>
    let phis := x.peel.chs.map (·.2.2)
    let pl := x.peel.peel
    ⌜args = [x.pRfD, x.peel.f.1, x.peel.len, x.peel.chs.length,
        x.peel.pI1, x.peel.pI2, x.peel.pPhiF, x.peel.pPhiO,
        x.pSlice, x.peel.pBdry, x.pFOut, x.S] ∧
      ret = pl.1.F ∧ pl.1.F ≤ x.peel.M.F ∧ pl.1.encode.length = 1 + 4 * pl.1.F⌝ *
    x.mapRo *
    Assn.list x.peel.pI1 (x.peel.chs.map (·.1)) *
    Assn.list x.peel.pI2 (x.peel.chs.map (·.2.1)) *
    Assn.list x.peel.pPhiF phis.flatten *
    Assn.list x.peel.pPhiO (csrListOffs phis) *
    x.outTabs *
    Assn.block (x.pSlice + 20 * x.S) (40 * x.S)

/-! ## 3. `lhRunHostDoPeelA`: Slice 2 Wrapper (`pBuf + 560 * S`, size `60 * S`) -/

/-- Input record for `lhRunHostDoPeelA`. -/
structure LhRunHostDoPeelAIn where
  pack : LhRunHostPackCh4In
  sl : LhRunHostPeelFarSliceIn
  spD : List ℕ
  pSpD : ℕ
  hp : ℕ

/-- Pack `W1..W4` and peel `farA` on Slice 2 (`hp + 16 + 560 * S`) (2 calls). -/
wram_def lhRunHostDoPeelA (packCh4P peelSliceP : ℕ) (pRfAD, pSpD, hp, S) {
  pSlice := (hp + 16) + 560 * S
  len := mem[pSpD + 6]
  fa := mem[pSpD + 11]
  pChD := mem[pSpD + 23]
  pPack := pSlice + 10 * S
  d := packCh4P(pChD, pPack, pPack + 4, pPack + 8, pPack + 13)
  F' := peelSliceP(pRfAD, fa, len, 4, pPack, pPack + 4, pPack + 13, pPack + 8,
    pSlice, hp + 3, hp + 10, S)
  return F'
}

/-- Linear cost of `lhRunHostDoPeelA`. -/
def lhRunHostDoPeelACost (x : LhRunHostDoPeelAIn) : ℕ :=
  lhRunHostPackCh4Cost x.pack + lhRunHostPeelFarSliceCost x.sl + 200

/-- Read-only tables kept intact by `lhRunHostDoPeelA`. -/
def LhRunHostDoPeelAIn.roTabs (x : LhRunHostDoPeelAIn) : Assn :=
  x.sl.mapRo * Assn.list x.pSpD x.spD *
  Assn.list x.pack.pChD x.pack.chD *
  Assn.list x.pack.pPhi0 x.pack.Φ0 * Assn.list x.pack.pPhi1 x.pack.Φ1 *
  Assn.list x.pack.pPhi2 x.pack.Φ2 * Assn.list x.pack.pPhi3 x.pack.Φ3

/-- Preconditions for `lhRunHostDoPeelA`. -/
structure LhRunHostDoPeelAIn.Ok (x : LhRunHostDoPeelAIn) (w : ℕ) : Prop where
  hPackOk : x.pack.Ok w
  hSlOk : x.sl.Ok w
  hChsEq : x.sl.peel.chs = x.pack.chs
  hSpDL : 24 ≤ x.spD.length
  hSp6 : x.spD.getD 6 0 = x.sl.peel.len
  hSp11 : x.spD.getD 11 0 = x.sl.peel.f.1
  hSp23 : x.spD.getD 23 0 = x.pack.pChD
  hpSlice : x.sl.pSlice = x.hp + 16 + 560 * x.sl.S
  hpBdry : x.sl.peel.pBdry = x.hp + 3
  hpFOut : x.sl.pFOut = x.hp + 10
  hPackCap : x.pack.cap = 2 * x.sl.S
  hpI1 : x.pack.pI1 = x.sl.pSlice + 10 * x.sl.S
  hpI2 : x.pack.pI2 = x.sl.pSlice + 10 * x.sl.S + 4
  hpPhiO : x.pack.pPhiO = x.sl.pSlice + 10 * x.sl.S + 8
  hpPhiF : x.pack.pPhiF = x.sl.pSlice + 10 * x.sl.S + 13
  hpPeelI1 : x.sl.peel.pI1 = x.pack.pI1
  hpPeelI2 : x.sl.peel.pI2 = x.pack.pI2
  hpPeelPhiF : x.sl.peel.pPhiF = x.pack.pPhiF
  hpPeelPhiO : x.sl.peel.pPhiO = x.pack.pPhiO
  hpSpDW : x.pSpD + x.spD.length < 2 ^ w

/-- Specification of `lhRunHostDoPeelA`. -/
def lhRunHostDoPeelASpec (w : ℕ) : Spec LhRunHostDoPeelAIn where
  pre := fun x args =>
    let S := x.sl.S
    ⌜args = [x.sl.pRfD, x.pSpD, x.hp, S] ∧ x.Ok w⌝ *
    x.roTabs *
    Assn.free (x.hp + 3) 1 *
    Assn.free (x.hp + 10) 1 *
    Assn.free (x.hp + 16 + 560 * S) (60 * S)
  post := fun x args ret =>
    let S := x.sl.S
    let pSlice := x.hp + 16 + 560 * S
    let pl := x.sl.peel.peel
    ⌜args = [x.sl.pRfD, x.pSpD, x.hp, S] ∧
      ret = pl.1.F ∧ pl.1.F ≤ x.sl.peel.M.F ∧ pl.1.encode.length = 1 + 4 * pl.1.F⌝ *
    x.roTabs *
    x.sl.outTabs *
    Assn.block (pSlice + 10 * S) (50 * S)

end

/-! ## 4. Proofs -/

private lemma getElem_of_getD {l : List ℕ} {i v : ℕ} (hi : i < l.length) (h : l.getD i 0 = v) :
    l[i]'hi = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private lemma free_split_le (a m n : ℕ) (h : m ≤ n) :
    Assn.free a n = Assn.free a m * Assn.free (a + m) (n - m) := by
  conv_lhs => rw [show n = m + (n - m) by wr_omega]
  exact lhRunSph_free_peel a m (n - m)

private lemma doSkel_slice_split (pBuf S : ℕ) (hS4 : 4 ≤ S) :
    Assn.free pBuf (560 * S) =
      Assn.free pBuf (1 + 4 * (64 * S)) *
      Assn.free (pBuf + (1 + 4 * (64 * S))) (260 * S - (1 + 4 * (64 * S))) *
      Assn.free (pBuf + 260 * S) (lhRunHostSkelScrSize (4 * S) (64 * S)) *
      Assn.free (pBuf + 260 * S + lhRunHostSkelScrSize (4 * S) (64 * S))
        (300 * S - lhRunHostSkelScrSize (4 * S) (64 * S)) := by
  have h1 : 1 + 4 * (64 * S) ≤ 260 * S := by wr_omega
  have h2 : lhRunHostSkelScrSize (4 * S) (64 * S) ≤ 300 * S := by
    unfold lhRunHostSkelScrSize; wr_omega
  have h560 : 560 * S = 260 * S + 300 * S := by wr_omega
  rw [h560, lhRunSph_free_peel pBuf (260 * S) (300 * S),
    free_split_le pBuf (1 + 4 * (64 * S)) (260 * S) h1,
    free_split_le (pBuf + 260 * S) (lhRunHostSkelScrSize (4 * S) (64 * S)) (300 * S) h2]
  ac_rfl

private lemma doSkel_merge_bOut (pBuf S bLen : ℕ) (hb : bLen ≤ 1 + 4 * (64 * S)) (hS4 : 4 ≤ S) :
    Assn.free (pBuf + bLen) (1 + 4 * (64 * S) - bLen) *
      Assn.free (pBuf + (1 + 4 * (64 * S))) (260 * S - (1 + 4 * (64 * S))) ≤
    Assn.block (pBuf + bLen) (260 * S - bLen) := by
  calc _
      ≤ Assn.block (pBuf + bLen) (1 + 4 * (64 * S) - bLen) *
        Assn.block (pBuf + (1 + 4 * (64 * S))) (260 * S - (1 + 4 * (64 * S))) := by
        gcongr <;> exact Assn.free_le_block _ _
    _ = Assn.block (pBuf + bLen) (260 * S - bLen) := by
        rw [lhRunSph_block_add_eq (by wr_omega)]; congr 1; wr_omega

private lemma doSkel_merge_scr (pScr S flLen : ℕ) (hfl : flLen ≤ 4 * S) (hS4 : 4 ≤ S) :
    Assn.block (pScr + 47 + flLen) (4 * S - flLen) *
      Assn.block (pScr + 47 + 4 * S) (96 + 4 * (64 * S)) *
      Assn.free (pScr + lhRunHostSkelScrSize (4 * S) (64 * S))
        (300 * S - lhRunHostSkelScrSize (4 * S) (64 * S)) ≤
    Assn.block (pScr + 47 + flLen) (300 * S - 47 - flLen) := by
  unfold lhRunHostSkelScrSize
  calc _
      ≤ Assn.block (pScr + 47 + flLen) (4 * S - flLen) *
        Assn.block (pScr + 47 + 4 * S) (96 + 4 * (64 * S)) *
        Assn.block (pScr + (143 + 4 * S + 4 * (64 * S)))
          (300 * S - (143 + 4 * S + 4 * (64 * S))) := by
        gcongr; exact Assn.free_le_block _ _
    _ = Assn.block (pScr + 47 + flLen) (300 * S - 47 - flLen) := by
        rw [lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega)]
        congr 1; wr_omega

private lemma doSkel_arith {w hp S : ℕ} (hS4 : 4 ≤ S) (hSliceW : hp + 16 + 560 * S < 2 ^ w) :
    4 < 2 ^ w ∧ 64 < 2 ^ w ∧ 260 < 2 ^ w ∧
    4 * S < 2 ^ w ∧ 64 * S < 2 ^ w ∧ 260 * S < 2 ^ w ∧
    hp + 16 < 2 ^ w ∧ hp + 16 + 260 * S < 2 ^ w := by
  wr_omega

attribute [local irreducible] LhRunHostSkelIn.Ok LhRunHostSkelEdgesIn.roTabs
  LhRunHostSkelIn.B lhRunHostSkelCost LhRunHostPackCh4In.Ok LhRunHostPeelFarIn.Ok
  LhRunHostPeelFarIn.peel lhRunHostPackCh4Cost lhRunHostPeelFarCost

set_option maxHeartbeats 400000 in
/-- Correctness and linear cost of `lhRunHostDoSkel`. -/
public theorem lhRunHostDoSkel_meets {w : ℕ} {p : Program} {fn skelP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostDoSkel skelP))
    (hSk : Meets w p skelP ((lhRunHostSkelSpec w).withCost fun y _ => lhRunHostSkelCost y)) :
    Meets w p fn ((lhRunHostDoSkelSpec w).withCost fun x _ => lhRunHostDoSkelCost x) := by
  sep_enter x with hOk
  have hS4 := hOk.hS4
  have hSkelOk := hOk.hSkelOk
  have hpBOut := hOk.hpBOut; have hpScr := hOk.hpScr
  have hCapFlat := hOk.hCapFlat; have hCapF := hOk.hCapF
  obtain ⟨_, _, _, _, _, _, _, _⟩ := doSkel_arith hS4 hOk.hSliceW
  dsimp only [lhRunHostDoSkelCost] at *
  sep_apply (doSkel_slice_split (x.hp + 16) x.S hS4)
  sep_step; subst hpBOut_1
  sep_step; subst hpScr_1
  rw [← hpScr, ← hpBOut, ← hCapFlat, ← hCapF]
  sep_step from x.skel
  subst hbLen
  have hflLen : x.skel.toEdgesIn.edges.flatten.length ≤ 4 * x.S := by
    rwa [← hCapFlat]
  rw [hpBOut, hpScr, hCapFlat, hCapF]
  have hbLe : x.skel.B.encode.length ≤ 1 + 4 * (64 * x.S) := by
    have h1 := hSkelOk; rw [LhRunHostSkelIn.Ok] at h1
    have h2 : x.skel.B.F = 48 + 4 * x.skel.toEdgesIn.edges.flatten.length := by
      rw [LhRunHostSkelIn.B]
      exact lcRun_mkBandSkelDet_F handleBaseMap handleBaseVCls _ _ _
    have h3 : x.skel.B.encode.length = 1 + 4 * x.skel.B.F := glueNodeMap_encode_length _
    wr_omega
  sep_apply (doSkel_merge_bOut (x.hp + 16) x.S x.skel.B.encode.length hbLe hS4)
  sep_apply (doSkel_merge_scr (x.hp + 16 + 260 * x.S) x.S
    x.skel.toEdgesIn.edges.flatten.length hflLen hS4)
  dsimp only [lhRunHostDoSkelSpec]
  sep_run

/-! ### Proof of `lhRunHostPeelFarSlice_meets` -/

private lemma peelSlice_out_split (pSlice F S : ℕ) (hS4 : 4 ≤ S) (hFS : F ≤ S) :
    Assn.free pSlice (10 * S) =
      Assn.free pSlice (F + F) * Assn.free (pSlice + (F + F)) (2 * S - (F + F)) *
      Assn.free (pSlice + 2 * S) F * Assn.free (pSlice + 2 * S + F) (S - F) *
      Assn.free (pSlice + 3 * S) F * Assn.free (pSlice + 3 * S + F) (S - F) *
      Assn.free (pSlice + 4 * S) F * Assn.free (pSlice + 4 * S + F) (S - F) *
      Assn.free (pSlice + 5 * S) (1 + 4 * F) *
      Assn.free (pSlice + 5 * S + (1 + 4 * F)) (5 * S - (1 + 4 * F)) := by
  have h10 : 10 * S = 2 * S + (S + (S + (S + 5 * S))) := by wr_omega
  rw [h10,
    lhRunSph_free_peel pSlice (2 * S),
    lhRunSph_free_peel (pSlice + 2 * S) S,
    lhRunSph_free_peel (pSlice + 2 * S + S) S,
    lhRunSph_free_peel (pSlice + 2 * S + S + S) S,
    show pSlice + 2 * S + S = pSlice + 3 * S by wr_omega,
    show pSlice + 3 * S + S = pSlice + 4 * S by wr_omega,
    show pSlice + 4 * S + S = pSlice + 5 * S by wr_omega,
    free_split_le pSlice (F + F) (2 * S) (by wr_omega),
    free_split_le (pSlice + 2 * S) F S hFS,
    free_split_le (pSlice + 3 * S) F S hFS,
    free_split_le (pSlice + 4 * S) F S hFS,
    free_split_le (pSlice + 5 * S) (1 + 4 * F) (5 * S) (by wr_omega)]
  ac_rfl

private lemma peelSlice_scr_split (pSlice F S : ℕ) (hS4 : 4 ≤ S) (hFS : F ≤ S) :
    Assn.free (pSlice + 20 * S) (40 * S) =
      Assn.free (pSlice + 20 * S) (lhRunHostPeelFarScrSize F (8 * S)) *
      Assn.free (pSlice + 20 * S + lhRunHostPeelFarScrSize F (8 * S))
        (40 * S - lhRunHostPeelFarScrSize F (8 * S)) :=
  free_split_le (pSlice + 20 * S) (lhRunHostPeelFarScrSize F (8 * S)) (40 * S)
    (by unfold lhRunHostPeelFarScrSize; wr_omega)

private lemma peelSlice_merge_side (p F S : ℕ) (hFS : F ≤ S) :
    Assn.block (p + F) F * Assn.free (p + (F + F)) (2 * S - (F + F)) ≤
    Assn.block (p + F) (2 * S - F) := by
  calc _
      ≤ Assn.block (p + F) F * Assn.block (p + (F + F)) (2 * S - (F + F)) := by
        gcongr; exact Assn.free_le_block _ _
    _ = Assn.block (p + F) (2 * S - F) := by
        rw [lhRunSph_block_add_eq (by wr_omega)]; congr 1; wr_omega

private lemma peelSlice_merge_sub (p a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    Assn.block (p + a) (b - a) * Assn.free (p + b) (c - b) ≤ Assn.block (p + a) (c - a) := by
  calc _
      ≤ Assn.block (p + a) (b - a) * Assn.block (p + b) (c - b) := by
        gcongr; exact Assn.free_le_block _ _
    _ = Assn.block (p + a) (c - a) := by
        rw [lhRunSph_block_add_eq (by wr_omega)]; congr 1; wr_omega

private lemma peelSlice_merge_scr (pSlice F S : ℕ) (hS4 : 4 ≤ S) (hFS : F ≤ S) :
    Assn.block (pSlice + 20 * S) (lhRunHostPeelFarScrSize F (8 * S)) *
    Assn.free (pSlice + 20 * S + lhRunHostPeelFarScrSize F (8 * S))
      (40 * S - lhRunHostPeelFarScrSize F (8 * S)) ≤
    Assn.block (pSlice + 20 * S) (40 * S) := by
  have hScr : lhRunHostPeelFarScrSize F (8 * S) ≤ 40 * S := by
    unfold lhRunHostPeelFarScrSize; wr_omega
  calc _
      ≤ Assn.block (pSlice + 20 * S) (lhRunHostPeelFarScrSize F (8 * S)) *
        Assn.block (pSlice + 20 * S + lhRunHostPeelFarScrSize F (8 * S))
          (40 * S - lhRunHostPeelFarScrSize F (8 * S)) := by
        gcongr; exact Assn.free_le_block _ _
    _ = Assn.block (pSlice + 20 * S) (40 * S) := by
        rw [lhRunSph_block_add_eq (by wr_omega)]; congr 1; wr_omega

private lemma peelSlice_arith {w pSlice S : ℕ} (hS4 : 4 ≤ S) (hSliceW : pSlice + 60 * S < 2 ^ w) :
    20 < 2 ^ w ∧ 8 < 2 ^ w ∧ 5 < 2 ^ w ∧ 4 < 2 ^ w ∧ 3 < 2 ^ w ∧ 2 < 2 ^ w ∧
    2 * S < 2 ^ w ∧ 3 * S < 2 ^ w ∧ 4 * S < 2 ^ w ∧ 5 * S < 2 ^ w ∧
    8 * S < 2 ^ w ∧ 20 * S < 2 ^ w ∧
    pSlice + 2 * S < 2 ^ w ∧ pSlice + 3 * S < 2 ^ w ∧ pSlice + 4 * S < 2 ^ w ∧
    pSlice + 5 * S < 2 ^ w ∧ pSlice + 20 * S < 2 ^ w := by
  wr_omega

private lemma peelSlice_lt_w {a b S pSlice w : ℕ} (h1 : a ≤ b) (h2 : b ≤ S)
    (h3 : pSlice + 60 * S < 2 ^ w) : a < 2 ^ w := by wr_omega

private lemma peelSlice_enc_le {e f F S : ℕ} (he : e = 1 + 4 * f) (hf : f ≤ F) (hF : F ≤ S)
    (hS4 : 4 ≤ S) : e ≤ 1 + 4 * F ∧ 1 + 4 * F ≤ 5 * S := by wr_omega

set_option maxHeartbeats 600000 in
/-- Correctness and linear cost of `lhRunHostPeelFarSlice`. -/
public theorem lhRunHostPeelFarSlice_meets {w : ℕ} {p : Program} {fn peelFarP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostPeelFarSlice peelFarP))
    (hPF : Meets w p peelFarP ((lhRunHostPeelFarSpec w).withCost fun y _ =>
      lhRunHostPeelFarCost y)) :
    Meets w p fn ((lhRunHostPeelFarSliceSpec w).withCost fun x _ =>
      lhRunHostPeelFarSliceCost x) := by
  sep_enter x with hOk
  have hS4 := hOk.hS4; have hFS := hOk.hFS; have hPeelOk := hOk.hPeelOk
  have hRfDL := hOk.hRfDL; have hpRfDW := hOk.hpRfDW; have hpFOutW := hOk.hpFOutW
  have hpSide := hOk.hpSide; have hpOTN := hOk.hpOTN
  have hpNT0 := hOk.hpNT0; have hpNT1 := hOk.hpNT1
  have hpEnc := hOk.hpEnc; have hpScr := hOk.hpScr; have hCapCyc := hOk.hCapCyc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := peelSlice_arith hS4 hOk.hSliceW
  dsimp only [LhRunHostPeelFarSliceIn.mapRo, lhRunHostPeelFarSliceCost] at *
  sep_apply (show Assn.free x.pFOut 1 = Assn.list x.pFOut [0] from rfl)
  -- Load 5 fields from `pRfD`
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hRf0] at hF; subst hF
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hRf2] at hpT0; subst hpT0
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hRf3] at hpT1; subst hpT1
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hRf4] at hpT2; subst hpT2
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hRf5] at hpLab; subst hpLab
  -- Split `10*S` and `40*S` into exact `lhRunHostPeelFar` free buffers
  sep_apply (show Assn.free x.pSlice (10 * x.S) * Assn.free (x.pSlice + 20 * x.S) (40 * x.S) =
      Assn.free x.peel.pSide (x.peel.M.F + x.peel.M.F) *
      Assn.free (x.pSlice + (x.peel.M.F + x.peel.M.F)) (2 * x.S - (x.peel.M.F + x.peel.M.F)) *
      Assn.free x.peel.pOTN x.peel.M.F *
      Assn.free (x.pSlice + 2 * x.S + x.peel.M.F) (x.S - x.peel.M.F) *
      Assn.free x.peel.pNT0 x.peel.M.F *
      Assn.free (x.pSlice + 3 * x.S + x.peel.M.F) (x.S - x.peel.M.F) *
      Assn.free x.peel.pNT1 x.peel.M.F *
      Assn.free (x.pSlice + 4 * x.S + x.peel.M.F) (x.S - x.peel.M.F) *
      Assn.free x.peel.pEnc (1 + 4 * x.peel.M.F) *
      Assn.free (x.pSlice + 5 * x.S + (1 + 4 * x.peel.M.F)) (5 * x.S - (1 + 4 * x.peel.M.F)) *
      Assn.free x.peel.pScr (lhRunHostPeelFarScrSize x.peel.M.F x.peel.capCyc) *
      Assn.free (x.pSlice + 20 * x.S + lhRunHostPeelFarScrSize x.peel.M.F (8 * x.S))
        (40 * x.S - lhRunHostPeelFarScrSize x.peel.M.F (8 * x.S)) by
    rw [peelSlice_out_split _ _ _ hS4 hFS, peelSlice_scr_split _ _ _ hS4 hFS,
      hpSide, hpOTN, hpNT0, hpNT1, hpEnc, hpScr, hCapCyc]; ac_rfl)
  -- Call `peelFarP`
  sep_step from x.peel
  subst hF'
  have hF'Le : x.peel.peel.1.F ≤ x.peel.M.F := by assumption
  have hEncLen : x.peel.peel.1.encode.length = 1 + 4 * x.peel.peel.1.F := by assumption
  have hF'W : x.peel.peel.1.F < 2 ^ w := peelSlice_lt_w hF'Le hFS hOk.hSliceW
  obtain ⟨hEncLe1, hEncLe2⟩ := peelSlice_enc_le hEncLen hF'Le hFS hS4
  -- Store `F'` at `pFOut`
  sep_step
  -- Merge trailing free halves into blocks
  rw [hpSide, hpOTN, hpNT0, hpNT1, hpEnc, hpScr, hCapCyc]
  sep_apply (peelSlice_merge_side x.pSlice x.peel.M.F x.S hFS)
  sep_apply (Assn.free_le_block (x.pSlice + 2 * x.S + x.peel.M.F) (x.S - x.peel.M.F))
  sep_apply (peelSlice_merge_sub (x.pSlice + 3 * x.S) x.peel.peel.1.F x.peel.M.F x.S hF'Le hFS)
  sep_apply (peelSlice_merge_sub (x.pSlice + 4 * x.S) x.peel.peel.1.F x.peel.M.F x.S hF'Le hFS)
  sep_apply (peelSlice_merge_sub (x.pSlice + 5 * x.S) x.peel.peel.1.encode.length
    (1 + 4 * x.peel.M.F) (5 * x.S) hEncLe1 hEncLe2)
  sep_apply (peelSlice_merge_scr x.pSlice x.peel.M.F x.S hS4 hFS)
  dsimp only [lhRunHostPeelFarSliceSpec, LhRunHostPeelFarSliceIn.mapRo,
    LhRunHostPeelFarSliceIn.outTabs]
  sep_run

/-! ### Proof of `lhRunHostDoPeelA_meets` -/

private lemma doPeelA_slice_top (pSlice S : ℕ) :
    Assn.free pSlice (60 * S) =
      Assn.free pSlice (10 * S) * Assn.free (pSlice + 10 * S) (10 * S) *
      Assn.free (pSlice + 20 * S) (40 * S) := by
  have h60 : 60 * S = 10 * S + (10 * S + 40 * S) := by wr_omega
  rw [h60, lhRunSph_free_peel pSlice (10 * S), lhRunSph_free_peel (pSlice + 10 * S) (10 * S),
      show pSlice + 10 * S + 10 * S = pSlice + 20 * S by wr_omega]
  ac_rfl

private lemma free_split_10S (a S : ℕ) (hS4 : 4 ≤ S) :
    Assn.free a (10 * S) =
      Assn.free a 4 * Assn.free (a + 4) 4 * Assn.free (a + 8) 5 *
      Assn.free (a + 13) (2 * S) * Assn.free (a + 13 + 2 * S) (10 * S - 13 - 2 * S) := by
  have h10 : 10 * S = 4 + (4 + (5 + (2 * S + (10 * S - 13 - 2 * S)))) := by wr_omega
  conv_lhs => rw [h10]
  rw [lhRunSph_free_peel a 4, lhRunSph_free_peel (a + 4) 4,
      lhRunSph_free_peel (a + 4 + 4) 5, lhRunSph_free_peel (a + 4 + 4 + 5) (2 * S),
      show a + 4 + 4 = a + 8 by wr_omega, show a + 8 + 5 = a + 13 by wr_omega]
  ac_rfl

private lemma doPeelA_merge_50S (pSlice S : ℕ) (l1 l2 lO lF : List ℕ)
    (h1 : l1.length = 4) (h2 : l2.length = 4) (hO : lO.length = 5) (hF : lF.length ≤ 2 * S)
    (hS4 : 4 ≤ S) :
    Assn.list (pSlice + 10 * S) l1 * Assn.list (pSlice + 10 * S + 4) l2 *
    Assn.list (pSlice + 10 * S + 8) lO * Assn.list (pSlice + 10 * S + 13) lF *
    Assn.free (pSlice + 10 * S + 13 + lF.length) (2 * S - lF.length) *
    Assn.free (pSlice + 10 * S + 13 + 2 * S) (10 * S - 13 - 2 * S) *
    Assn.block (pSlice + 20 * S) (40 * S) ≤
    Assn.block (pSlice + 10 * S) (50 * S) := by
  calc _
      ≤ Assn.block (pSlice + 10 * S) 4 * Assn.block (pSlice + 10 * S + 4) 4 *
        Assn.block (pSlice + 10 * S + 8) 5 * Assn.block (pSlice + 10 * S + 13) lF.length *
        Assn.block (pSlice + 10 * S + 13 + lF.length) (2 * S - lF.length) *
        Assn.block (pSlice + 10 * S + 13 + 2 * S) (10 * S - 13 - 2 * S) *
        Assn.block (pSlice + 20 * S) (40 * S) := by
        gcongr
        · exact Assn.list_le_block h1
        · exact Assn.list_le_block h2
        · exact Assn.list_le_block hO
        · exact Assn.list_le_block rfl
        · exact Assn.free_le_block _ _
        · exact Assn.free_le_block _ _
    _ = Assn.block (pSlice + 10 * S) (50 * S) := by
        rw [lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
            lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
            lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega)]
        congr 1; wr_omega

private lemma doPeelA_phi_le (x : LhRunHostDoPeelAIn) (w : ℕ) (hOk : x.Ok w) :
    (x.sl.peel.chs.map (·.2.2)).flatten.length ≤ 2 * x.sl.S := by
  have h1 := hOk.hPackOk; rw [LhRunHostPackCh4In.Ok] at h1
  rw [hOk.hChsEq]
  have h2 : (x.pack.chs.map (·.2.2)).flatten.length =
      x.pack.Φ0.length + x.pack.Φ1.length + x.pack.Φ2.length + x.pack.Φ3.length := by
    simp [LhRunHostPackCh4In.chs]; wr_omega
  have h3 := hOk.hPackCap
  wr_omega

private lemma doPeelA_arith {w hp pSlice S : ℕ} (hS4 : 4 ≤ S)
    (hpSlice : pSlice = hp + 16 + 560 * S) (hSliceW : pSlice + 60 * S < 2 ^ w) :
    560 < 2 ^ w ∧ 23 < 2 ^ w ∧ 13 < 2 ^ w ∧ 10 < 2 ^ w ∧ 8 < 2 ^ w ∧ 4 < 2 ^ w ∧
    10 * S < 2 ^ w ∧ 560 * S < 2 ^ w ∧
    hp + 16 < 2 ^ w ∧ hp + 3 < 2 ^ w ∧ hp + 10 < 2 ^ w ∧
    pSlice < 2 ^ w ∧ pSlice + 10 * S < 2 ^ w ∧ pSlice + 10 * S + 4 < 2 ^ w ∧
    pSlice + 10 * S + 8 < 2 ^ w ∧ pSlice + 10 * S + 13 < 2 ^ w := by
  wr_omega

attribute [local irreducible] LhRunHostPeelFarSliceIn.mapRo LhRunHostPeelFarSliceIn.outTabs
  lhRunHostPeelFarSliceCost

set_option maxHeartbeats 400000 in
/-- Correctness and linear cost of `lhRunHostDoPeelA`. -/
public theorem lhRunHostDoPeelA_meets {w : ℕ} {p : Program} {fn packCh4P peelSliceP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostDoPeelA packCh4P peelSliceP))
    (hPk : Meets w p packCh4P ((lhRunHostPackCh4Spec w).withCost fun y _ =>
      lhRunHostPackCh4Cost y))
    (hPS : Meets w p peelSliceP ((lhRunHostPeelFarSliceSpec w).withCost fun y _ =>
      lhRunHostPeelFarSliceCost y)) :
    Meets w p fn ((lhRunHostDoPeelASpec w).withCost fun x _ => lhRunHostDoPeelACost x) := by
  sep_enter x with hOk
  have hPackOk := hOk.hPackOk; have hSlOk := hOk.hSlOk
  have hS4 := hSlOk.hS4
  have hChsEq := hOk.hChsEq
  have hSpDL := hOk.hSpDL; have hpSpDW := hOk.hpSpDW
  have hpSliceEq := hOk.hpSlice; have hpBdry := hOk.hpBdry; have hpFOut := hOk.hpFOut
  have hPackCap := hOk.hPackCap
  have hpI1 := hOk.hpI1; have hpI2 := hOk.hpI2
  have hpPhiO := hOk.hpPhiO; have hpPhiF := hOk.hpPhiF
  have hpPeelI1 := hOk.hpPeelI1; have hpPeelI2 := hOk.hpPeelI2
  have hpPeelPhiF := hOk.hpPeelPhiF; have hpPeelPhiO := hOk.hpPeelPhiO
  have hChsLen : x.sl.peel.chs.length = 4 := by rw [hChsEq]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    doPeelA_arith hS4 hpSliceEq hSlOk.hSliceW
  dsimp only [LhRunHostDoPeelAIn.roTabs, lhRunHostDoPeelACost] at *
  sep_apply (show Assn.free (x.hp + 16 + 560 * x.sl.S) (60 * x.sl.S) =
      Assn.free x.sl.pSlice (10 * x.sl.S) *
      Assn.free x.pack.pI1 4 * Assn.free x.pack.pI2 4 * Assn.free x.pack.pPhiO 5 *
      Assn.free x.pack.pPhiF x.pack.cap *
      Assn.free (x.sl.pSlice + 10 * x.sl.S + 13 + 2 * x.sl.S)
        (10 * x.sl.S - 13 - 2 * x.sl.S) *
      Assn.free (x.sl.pSlice + 20 * x.sl.S) (40 * x.sl.S) by
    rw [← hpSliceEq, doPeelA_slice_top, free_split_10S (x.sl.pSlice + 10 * x.sl.S) x.sl.S hS4,
      hpI1, hpI2, hpPhiO, hpPhiF, hPackCap]; ac_rfl)
  -- Compute `pSlice`, load 3 fields from `pSpD`, compute `pPack`
  sep_step; rw [← hpSliceEq] at hpSlice; subst hpSlice
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp6] at hlen; subst hlen
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp11] at hfa; subst hfa
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp23] at hpChD; subst hpChD
  sep_step; subst hpPack
  -- Call 1: `packCh4P`
  sep_step from x.pack
  -- Prepare packed lists + `pBdry`/`pFOut` for Call 2
  sep_apply (show Assn.list x.pack.pI1 (x.pack.chs.map (·.1)) *
      Assn.list x.pack.pI2 (x.pack.chs.map (·.2.1)) *
      Assn.list x.pack.pPhiO (csrListOffs (x.pack.chs.map (·.2.2))) *
      Assn.list x.pack.pPhiF (x.pack.chs.map (·.2.2)).flatten *
      Assn.free (x.hp + 3) 1 * Assn.free (x.hp + 10) 1 =
      Assn.list x.sl.peel.pI1 (x.sl.peel.chs.map (·.1)) *
      Assn.list x.sl.peel.pI2 (x.sl.peel.chs.map (·.2.1)) *
      Assn.list x.sl.peel.pPhiO (csrListOffs (x.sl.peel.chs.map (·.2.2))) *
      Assn.list x.sl.peel.pPhiF (x.sl.peel.chs.map (·.2.2)).flatten *
      Assn.free x.sl.peel.pBdry 1 * Assn.free x.sl.pFOut 1 by
    rw [hpPeelI1, hpPeelI2, hpPeelPhiO, hpPeelPhiF, hChsEq, hpBdry, hpFOut])
  -- Call 2: `peelSliceP`
  sep_step from x.sl
  -- Merge pack + scratch into `block (pSlice + 10 * S) (50 * S)`
  have hPhiLen : (x.sl.peel.chs.map (·.2.2)).flatten.length ≤ 2 * x.sl.S :=
    doPeelA_phi_le x w hOk
  have hI1L : (x.sl.peel.chs.map (·.1)).length = 4 := by simp [hChsLen]
  have hI2L : (x.sl.peel.chs.map (·.2.1)).length = 4 := by simp [hChsLen]
  have hPhiOL : (csrListOffs (x.sl.peel.chs.map (·.2.2))).length = 5 := by
    rw [hChsEq]; simp [LhRunHostPackCh4In.chs, csrListOffs]
  rw [hpPeelI1, hpPeelI2, hpPeelPhiO, hpPeelPhiF, hpI1, hpI2, hpPhiO, hpPhiF, hPackCap, ← hChsEq]
  sep_apply (doPeelA_merge_50S x.sl.pSlice x.sl.S
    (x.sl.peel.chs.map (·.1)) (x.sl.peel.chs.map (·.2.1))
    (csrListOffs (x.sl.peel.chs.map (·.2.2))) (x.sl.peel.chs.map (·.2.2)).flatten
    hI1L hI2L hPhiOL hPhiLen hS4)
  rw [hpSliceEq]
  dsimp only [lhRunHostDoPeelASpec, LhRunHostDoPeelAIn.roTabs]
  sep_run

end MinorDecomp
