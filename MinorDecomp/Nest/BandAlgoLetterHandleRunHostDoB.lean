/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDoA
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostPeelNear
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Slice 3, Slice 4, & Slice 5 Wrappers (`BandAlgoLetterHandleRunHostDoB`)

Two compact 1–2 call wrappers completing the peeling phase of Stage (e):

1. `lhRunHostDoPeelR` (2 calls: `lhRunHostPackCh2`, `lhRunHostPeelFarSlice`): packs 2 rectangle
   chords `(S2 φ, S1 φ)` and peels `farR φ` on Slice 3 (`pBuf + 620 * S`, `φ = 0`) or Slice 4
   (`pBuf + 680 * S`, `φ = 1`).
2. `lhRunHostDoPeelN` (1 call to `lhRunHostPeelNear`): reads `sp.A_sph` and `Γ_top` from `pSpD`,
   peels `nearM` on Slice 5 (`pBuf + 740 * S`, size `30 * S`), writes `bdryN` at `hp + 6` and
   `nearM.F` at `hp + 13`, and merges scratch into `block (pSlice + 11 * S) (19 * S)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunHostDoPeelR`: Slices 3 & 4 Wrapper (`pSlice`, size `60 * S`) -/

/-- Input record for `lhRunHostDoPeelR`. -/
structure LhRunHostDoPeelRIn where
  pack : LhRunHostPackCh2In
  sl : LhRunHostPeelFarSliceIn
  rcD : List ℕ
  spD : List ℕ
  pRcD : ℕ
  pSpD : ℕ
  oLam : ℕ

/-- Pack 2 chords `(o0, o1)` and peel `farR φ` on `pSlice` (2 calls). -/
wram_def lhRunHostDoPeelR (packCh2P peelSliceP : ℕ)
    (pRcD, pRfRD, pSpD, oLam, o0, o1, pSlice, pBdry, pFOut, S) {
  fr := mem[pRcD + 3]
  len := mem[pSpD + oLam]
  pChD := mem[pSpD + 23]
  pPack := pSlice + 10 * S
  d := packCh2P(pChD, o0, o1, pPack, pPack + 2, pPack + 4, pPack + 7)
  F' := peelSliceP(pRfRD, fr, len, 2, pPack, pPack + 2, pPack + 7, pPack + 4,
    pSlice, pBdry, pFOut, S)
  return F'
}

/-- Linear cost of `lhRunHostDoPeelR`. -/
def lhRunHostDoPeelRCost (x : LhRunHostDoPeelRIn) : ℕ :=
  lhRunHostPackCh2Cost x.pack + lhRunHostPeelFarSliceCost x.sl + 200

/-- Read-only tables kept intact by `lhRunHostDoPeelR`. -/
def LhRunHostDoPeelRIn.roTabs (x : LhRunHostDoPeelRIn) : Assn :=
  x.sl.mapRo * Assn.list x.pRcD x.rcD * Assn.list x.pSpD x.spD *
  Assn.list x.pack.pChD x.pack.chD *
  Assn.list x.pack.pPhi0 x.pack.Φ0 * Assn.list x.pack.pPhi1 x.pack.Φ1

/-- Preconditions for `lhRunHostDoPeelR`. -/
structure LhRunHostDoPeelRIn.Ok (x : LhRunHostDoPeelRIn) (w : ℕ) : Prop where
  hPackOk : x.pack.Ok w
  hSlOk : x.sl.Ok w
  hChsEq : x.sl.peel.chs = x.pack.chs
  hRcDL : 4 ≤ x.rcD.length
  hRc3 : x.rcD.getD 3 0 = x.sl.peel.f.1
  hSpDL : 24 ≤ x.spD.length
  hoLam : x.oLam < x.spD.length
  hSpLam : x.spD.getD x.oLam 0 = x.sl.peel.len
  hSp23 : x.spD.getD 23 0 = x.pack.pChD
  hPackCap : x.pack.cap = 2 * x.sl.S
  hpI1 : x.pack.pI1 = x.sl.pSlice + 10 * x.sl.S
  hpI2 : x.pack.pI2 = x.sl.pSlice + 10 * x.sl.S + 2
  hpPhiO : x.pack.pPhiO = x.sl.pSlice + 10 * x.sl.S + 4
  hpPhiF : x.pack.pPhiF = x.sl.pSlice + 10 * x.sl.S + 7
  hpPeelI1 : x.sl.peel.pI1 = x.pack.pI1
  hpPeelI2 : x.sl.peel.pI2 = x.pack.pI2
  hpPeelPhiF : x.sl.peel.pPhiF = x.pack.pPhiF
  hpPeelPhiO : x.sl.peel.pPhiO = x.pack.pPhiO
  hpRcDW : x.pRcD + x.rcD.length < 2 ^ w
  hpSpDW : x.pSpD + x.spD.length < 2 ^ w

/-- Specification of `lhRunHostDoPeelR`. -/
def lhRunHostDoPeelRSpec (w : ℕ) : Spec LhRunHostDoPeelRIn where
  pre := fun x args =>
    let S := x.sl.S
    ⌜args = [x.pRcD, x.sl.pRfD, x.pSpD, x.oLam, x.pack.o0, x.pack.o1,
        x.sl.pSlice, x.sl.peel.pBdry, x.sl.pFOut, S] ∧ x.Ok w⌝ *
    x.roTabs *
    Assn.free x.sl.peel.pBdry 1 *
    Assn.free x.sl.pFOut 1 *
    Assn.free x.sl.pSlice (60 * S)
  post := fun x args ret =>
    let S := x.sl.S
    let pl := x.sl.peel.peel
    ⌜args = [x.pRcD, x.sl.pRfD, x.pSpD, x.oLam, x.pack.o0, x.pack.o1,
        x.sl.pSlice, x.sl.peel.pBdry, x.sl.pFOut, S] ∧
      ret = pl.1.F ∧ pl.1.F ≤ x.sl.peel.M.F ∧ pl.1.encode.length = 1 + 4 * pl.1.F⌝ *
    x.roTabs *
    x.sl.outTabs *
    Assn.block (x.sl.pSlice + 10 * S) (50 * S)

/-! ## 2. `lhRunHostDoPeelN`: Slice 5 Wrapper (`pBuf + 740 * S`, size `30 * S`) -/

/-- Input record for `lhRunHostDoPeelN`. -/
structure LhRunHostDoPeelNIn where
  peel : LhRunHostPeelNearIn
  spD : List ℕ
  pSpD : ℕ
  hp : ℕ
  S : ℕ

/-- Read `A_sph` and `Γ_top` from `pSpD`, peel `nearM` on Slice 5, and store `F'` at `hp + 13`
(1 call). -/
wram_def lhRunHostDoPeelN (peelNearP : ℕ) (pSpD, hp, S) {
  pSlice := (hp + 16) + 740 * S
  F := mem[pSpD + 12]
  fOut := mem[pSpD + 14]
  gamLen := mem[pSpD + 19]
  pT0 := mem[pSpD + 35]
  pT1 := mem[pSpD + 36]
  pT2 := mem[pSpD + 37]
  pLab := mem[pSpD + 38]
  pGamTop := mem[pSpD + 64]
  F' := peelNearP(pT0, pT1, pT2, pLab, F, pGamTop, gamLen, fOut,
    pSlice, pSlice + 2 * S, pSlice + 3 * S, pSlice + 4 * S, pSlice + 5 * S,
    hp + 6, pSlice + 6 * S, pSlice + 11 * S)
  mem[hp + 13] := F'
  return F'
}

/-- Linear cost of `lhRunHostDoPeelN`. -/
def lhRunHostDoPeelNCost (x : LhRunHostDoPeelNIn) : ℕ :=
  lhRunHostPeelNearCost x.peel + 240

/-- Read-only tables kept intact by `lhRunHostDoPeelN`. -/
def LhRunHostDoPeelNIn.roTabs (x : LhRunHostDoPeelNIn) : Assn :=
  Assn.list x.pSpD x.spD *
  Assn.list x.peel.pT0 (mapT0Table x.peel.A_sph.toMap) *
  Assn.list x.peel.pT1 (mapT1Table x.peel.A_sph.toMap) *
  Assn.list x.peel.pT2 (mapT2Table x.peel.A_sph.toMap) *
  Assn.list x.peel.pLab (nodeMapLabEnc x.peel.A_sph) *
  Assn.list x.peel.pGamTop x.peel.Γ_top

/-- Output peeled near tables on Slice 5 plus `[bdryN]` at `hp + 6` and `[nearF]` at `hp + 13`. -/
def LhRunHostDoPeelNIn.outTabs (x : LhRunHostDoPeelNIn) : Assn :=
  let pSlice := x.hp + 16 + 740 * x.S
  let F := x.peel.A_sph.F
  let pl := x.peel.peel
  Assn.list (x.hp + 6) [pl.2.2.2] *
  Assn.list (x.hp + 13) [pl.1.F] *
  Assn.list pSlice pl.2.1 * Assn.block (pSlice + F) (2 * x.S - F) *
  Assn.list (pSlice + 2 * x.S) pl.2.2.1 * Assn.block (pSlice + 2 * x.S + F) (x.S - F) *
  Assn.list (pSlice + 3 * x.S) (tab pl.1.F pl.1.t0N) *
  Assn.block (pSlice + 3 * x.S + pl.1.F) (x.S - pl.1.F) *
  Assn.list (pSlice + 4 * x.S) (tab pl.1.F pl.1.t1N) *
  Assn.block (pSlice + 4 * x.S + pl.1.F) (x.S - pl.1.F) *
  Assn.list (pSlice + 5 * x.S) (tab pl.1.F pl.1.labN) *
  Assn.block (pSlice + 5 * x.S + pl.1.F) (x.S - pl.1.F) *
  Assn.list (pSlice + 6 * x.S) pl.1.encode *
  Assn.block (pSlice + 6 * x.S + pl.1.encode.length) (5 * x.S - pl.1.encode.length) *
  Assn.block (pSlice + 11 * x.S) (19 * x.S)

/-- Preconditions for `lhRunHostDoPeelN`. -/
structure LhRunHostDoPeelNIn.Ok (x : LhRunHostDoPeelNIn) (w : ℕ) : Prop where
  hS4 : 4 ≤ x.S
  hFS : x.peel.A_sph.F ≤ x.S
  hGamS : x.peel.Γ_top.length ≤ x.S
  hPeelOk : x.peel.Ok w
  hSpDL : 65 ≤ x.spD.length
  hSp12 : x.spD.getD 12 0 = x.peel.A_sph.F
  hSp14 : x.spD.getD 14 0 = x.peel.fOut
  hSp19 : x.spD.getD 19 0 = x.peel.Γ_top.length
  hSp35 : x.spD.getD 35 0 = x.peel.pT0
  hSp36 : x.spD.getD 36 0 = x.peel.pT1
  hSp37 : x.spD.getD 37 0 = x.peel.pT2
  hSp38 : x.spD.getD 38 0 = x.peel.pLab
  hSp64 : x.spD.getD 64 0 = x.peel.pGamTop
  hpSide : x.peel.pSide = x.hp + 16 + 740 * x.S
  hpOTN : x.peel.pOTN = x.hp + 16 + 740 * x.S + 2 * x.S
  hpNT0 : x.peel.pNT0 = x.hp + 16 + 740 * x.S + 3 * x.S
  hpNT1 : x.peel.pNT1 = x.hp + 16 + 740 * x.S + 4 * x.S
  hpNLab : x.peel.pNLab = x.hp + 16 + 740 * x.S + 5 * x.S
  hpBdry : x.peel.pBdry = x.hp + 6
  hpEnc : x.peel.pEnc = x.hp + 16 + 740 * x.S + 6 * x.S
  hpScr : x.peel.pScr = x.hp + 16 + 740 * x.S + 11 * x.S
  hpSpDW : x.pSpD + x.spD.length < 2 ^ w
  hSliceW : x.hp + 16 + 770 * x.S < 2 ^ w

/-- Specification of `lhRunHostDoPeelN`. -/
def lhRunHostDoPeelNSpec (w : ℕ) : Spec LhRunHostDoPeelNIn where
  pre := fun x args =>
    ⌜args = [x.pSpD, x.hp, x.S] ∧ x.Ok w⌝ *
    x.roTabs *
    Assn.free (x.hp + 6) 1 *
    Assn.free (x.hp + 13) 1 *
    Assn.free (x.hp + 16 + 740 * x.S) (30 * x.S)
  post := fun x args ret =>
    let pl := x.peel.peel
    ⌜args = [x.pSpD, x.hp, x.S] ∧
      ret = pl.1.F ∧ pl.1.F ≤ x.peel.A_sph.F ∧ pl.1.encode.length = 1 + 4 * pl.1.F⌝ *
    x.roTabs *
    x.outTabs

end

/-! ## 3. Proofs -/

private lemma getElem_of_getD {l : List ℕ} {i v : ℕ} (hi : i < l.length) (h : l.getD i 0 = v) :
    l[i]'hi = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private lemma free_split_le (a m n : ℕ) (h : m ≤ n) :
    Assn.free a n = Assn.free a m * Assn.free (a + m) (n - m) := by
  conv_lhs => rw [show n = m + (n - m) by wr_omega]
  exact lhRunSph_free_peel a m (n - m)

private lemma doPeelR_slice_top (pSlice S : ℕ) :
    Assn.free pSlice (60 * S) =
      Assn.free pSlice (10 * S) * Assn.free (pSlice + 10 * S) (10 * S) *
      Assn.free (pSlice + 20 * S) (40 * S) := by
  have h60 : 60 * S = 10 * S + (10 * S + 40 * S) := by wr_omega
  rw [h60, lhRunSph_free_peel pSlice (10 * S), lhRunSph_free_peel (pSlice + 10 * S) (10 * S),
      show pSlice + 10 * S + 10 * S = pSlice + 20 * S by wr_omega]
  ac_rfl

private lemma free_split_10S_ch2 (a S : ℕ) (hS4 : 4 ≤ S) :
    Assn.free a (10 * S) =
      Assn.free a 2 * Assn.free (a + 2) 2 * Assn.free (a + 4) 3 *
      Assn.free (a + 7) (2 * S) * Assn.free (a + 7 + 2 * S) (10 * S - 7 - 2 * S) := by
  have h10 : 10 * S = 2 + (2 + (3 + (2 * S + (10 * S - 7 - 2 * S)))) := by wr_omega
  conv_lhs => rw [h10]
  rw [lhRunSph_free_peel a 2, lhRunSph_free_peel (a + 2) 2,
      lhRunSph_free_peel (a + 2 + 2) 3, lhRunSph_free_peel (a + 2 + 2 + 3) (2 * S),
      show a + 2 + 2 = a + 4 by wr_omega, show a + 4 + 3 = a + 7 by wr_omega]
  ac_rfl

private lemma doPeelR_merge_50S (pSlice S : ℕ) (l1 l2 lO lF : List ℕ)
    (h1 : l1.length = 2) (h2 : l2.length = 2) (hO : lO.length = 3) (hF : lF.length ≤ 2 * S)
    (hS4 : 4 ≤ S) :
    Assn.list (pSlice + 10 * S) l1 * Assn.list (pSlice + 10 * S + 2) l2 *
    Assn.list (pSlice + 10 * S + 4) lO * Assn.list (pSlice + 10 * S + 7) lF *
    Assn.free (pSlice + 10 * S + 7 + lF.length) (2 * S - lF.length) *
    Assn.free (pSlice + 10 * S + 7 + 2 * S) (10 * S - 7 - 2 * S) *
    Assn.block (pSlice + 20 * S) (40 * S) ≤
    Assn.block (pSlice + 10 * S) (50 * S) := by
  calc _
      ≤ Assn.block (pSlice + 10 * S) 2 * Assn.block (pSlice + 10 * S + 2) 2 *
        Assn.block (pSlice + 10 * S + 4) 3 * Assn.block (pSlice + 10 * S + 7) lF.length *
        Assn.block (pSlice + 10 * S + 7 + lF.length) (2 * S - lF.length) *
        Assn.block (pSlice + 10 * S + 7 + 2 * S) (10 * S - 7 - 2 * S) *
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

private lemma doPeelR_phi_le (x : LhRunHostDoPeelRIn) (w : ℕ) (hOk : x.Ok w) :
    (x.sl.peel.chs.map (·.2.2)).flatten.length ≤ 2 * x.sl.S := by
  have h1 := hOk.hPackOk; rw [LhRunHostPackCh2In.Ok] at h1
  rw [hOk.hChsEq]
  have h2 : (x.pack.chs.map (·.2.2)).flatten.length =
      x.pack.Φ0.length + x.pack.Φ1.length := by
    simp [LhRunHostPackCh2In.chs]
  have h3 := hOk.hPackCap
  wr_omega

private lemma doPeelR_arith {w pSlice S : ℕ} (hS4 : 4 ≤ S) (hSliceW : pSlice + 60 * S < 2 ^ w) :
    23 < 2 ^ w ∧ 10 < 2 ^ w ∧ 7 < 2 ^ w ∧ 4 < 2 ^ w ∧ 3 < 2 ^ w ∧ 2 < 2 ^ w ∧
    10 * S < 2 ^ w ∧
    pSlice + 10 * S < 2 ^ w ∧ pSlice + 10 * S + 2 < 2 ^ w ∧
    pSlice + 10 * S + 4 < 2 ^ w ∧ pSlice + 10 * S + 7 < 2 ^ w := by
  wr_omega

attribute [local irreducible] LhRunHostPackCh2In.Ok LhRunHostPeelFarIn.Ok
  LhRunHostPeelFarIn.peel LhRunHostPeelFarSliceIn.mapRo LhRunHostPeelFarSliceIn.outTabs
  lhRunHostPackCh2Cost lhRunHostPeelFarSliceCost LhRunHostPeelNearIn.Ok
  LhRunHostPeelNearIn.peel lhRunHostPeelNearCost

set_option maxHeartbeats 400000 in
/-- Correctness and linear cost of `lhRunHostDoPeelR`. -/
public theorem lhRunHostDoPeelR_meets {w : ℕ} {p : Program} {fn packCh2P peelSliceP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostDoPeelR packCh2P peelSliceP))
    (hPk : Meets w p packCh2P ((lhRunHostPackCh2Spec w).withCost fun y _ =>
      lhRunHostPackCh2Cost y))
    (hPS : Meets w p peelSliceP ((lhRunHostPeelFarSliceSpec w).withCost fun y _ =>
      lhRunHostPeelFarSliceCost y)) :
    Meets w p fn ((lhRunHostDoPeelRSpec w).withCost fun x _ => lhRunHostDoPeelRCost x) := by
  sep_enter x with hOk
  have hPackOk := hOk.hPackOk; have hSlOk := hOk.hSlOk
  have hS4 := hSlOk.hS4
  have hChsEq := hOk.hChsEq
  have hRcDL := hOk.hRcDL; have hSpDL := hOk.hSpDL; have hoLam := hOk.hoLam
  have hpRcDW := hOk.hpRcDW; have hpSpDW := hOk.hpSpDW
  have hPackCap := hOk.hPackCap
  have hpI1 := hOk.hpI1; have hpI2 := hOk.hpI2
  have hpPhiO := hOk.hpPhiO; have hpPhiF := hOk.hpPhiF
  have hpPeelI1 := hOk.hpPeelI1; have hpPeelI2 := hOk.hpPeelI2
  have hpPeelPhiF := hOk.hpPeelPhiF; have hpPeelPhiO := hOk.hpPeelPhiO
  have hChsLen : x.sl.peel.chs.length = 2 := by rw [hChsEq]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := doPeelR_arith hS4 hSlOk.hSliceW
  dsimp only [LhRunHostDoPeelRIn.roTabs, lhRunHostDoPeelRCost] at *
  sep_apply (show Assn.free x.sl.pSlice (60 * x.sl.S) =
      Assn.free x.sl.pSlice (10 * x.sl.S) *
      Assn.free x.pack.pI1 2 * Assn.free x.pack.pI2 2 * Assn.free x.pack.pPhiO 3 *
      Assn.free x.pack.pPhiF x.pack.cap *
      Assn.free (x.sl.pSlice + 10 * x.sl.S + 7 + 2 * x.sl.S)
        (10 * x.sl.S - 7 - 2 * x.sl.S) *
      Assn.free (x.sl.pSlice + 20 * x.sl.S) (40 * x.sl.S) by
    rw [doPeelR_slice_top, free_split_10S_ch2 (x.sl.pSlice + 10 * x.sl.S) x.sl.S hS4,
      hpI1, hpI2, hpPhiO, hpPhiF, hPackCap]; ac_rfl)
  -- Load 3 descriptor fields, compute `pPack`
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hRc3] at hfr; subst hfr
  sep_step; rw [getElem_of_getD hoLam hOk.hSpLam] at hlen; subst hlen
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp23] at hpChD; subst hpChD
  sep_step; subst hpPack
  -- Call 1: `packCh2P`
  sep_step from x.pack
  -- Prepare packed lists for Call 2
  sep_apply (show Assn.list x.pack.pI1 (x.pack.chs.map (·.1)) *
      Assn.list x.pack.pI2 (x.pack.chs.map (·.2.1)) *
      Assn.list x.pack.pPhiO (csrListOffs (x.pack.chs.map (·.2.2))) *
      Assn.list x.pack.pPhiF (x.pack.chs.map (·.2.2)).flatten =
      Assn.list x.sl.peel.pI1 (x.sl.peel.chs.map (·.1)) *
      Assn.list x.sl.peel.pI2 (x.sl.peel.chs.map (·.2.1)) *
      Assn.list x.sl.peel.pPhiO (csrListOffs (x.sl.peel.chs.map (·.2.2))) *
      Assn.list x.sl.peel.pPhiF (x.sl.peel.chs.map (·.2.2)).flatten by
    rw [hpPeelI1, hpPeelI2, hpPeelPhiO, hpPeelPhiF, hChsEq])
  -- Call 2: `peelSliceP`
  sep_step from x.sl
  -- Merge pack + scratch into `block (pSlice + 10 * S) (50 * S)`
  have hPhiLen : (x.sl.peel.chs.map (·.2.2)).flatten.length ≤ 2 * x.sl.S :=
    doPeelR_phi_le x w hOk
  have hI1L : (x.sl.peel.chs.map (·.1)).length = 2 := by simp [hChsLen]
  have hI2L : (x.sl.peel.chs.map (·.2.1)).length = 2 := by simp [hChsLen]
  have hPhiOL : (csrListOffs (x.sl.peel.chs.map (·.2.2))).length = 3 := by
    rw [hChsEq]; simp [LhRunHostPackCh2In.chs, csrListOffs]
  rw [hpPeelI1, hpPeelI2, hpPeelPhiO, hpPeelPhiF, hpI1, hpI2, hpPhiO, hpPhiF, hPackCap, ← hChsEq]
  sep_apply (doPeelR_merge_50S x.sl.pSlice x.sl.S
    (x.sl.peel.chs.map (·.1)) (x.sl.peel.chs.map (·.2.1))
    (csrListOffs (x.sl.peel.chs.map (·.2.2))) (x.sl.peel.chs.map (·.2.2)).flatten
    hI1L hI2L hPhiOL hPhiLen hS4)
  dsimp only [lhRunHostDoPeelRSpec, LhRunHostDoPeelRIn.roTabs]
  sep_run

/-! ### Proof of `lhRunHostDoPeelN_meets` -/

private lemma doPeelN_slice_split (pSlice F gamLen S : ℕ) (hS4 : 4 ≤ S) (hFS : F ≤ S)
    (hGamS : gamLen ≤ S) :
    Assn.free pSlice (30 * S) =
      Assn.free pSlice (F + F) * Assn.free (pSlice + (F + F)) (2 * S - (F + F)) *
      Assn.free (pSlice + 2 * S) F * Assn.free (pSlice + 2 * S + F) (S - F) *
      Assn.free (pSlice + 3 * S) F * Assn.free (pSlice + 3 * S + F) (S - F) *
      Assn.free (pSlice + 4 * S) F * Assn.free (pSlice + 4 * S + F) (S - F) *
      Assn.free (pSlice + 5 * S) F * Assn.free (pSlice + 5 * S + F) (S - F) *
      Assn.free (pSlice + 6 * S) (1 + 4 * F) *
      Assn.free (pSlice + 6 * S + (1 + 4 * F)) (5 * S - (1 + 4 * F)) *
      Assn.free (pSlice + 11 * S) (lhRunHostPeelNearScrSize F gamLen) *
      Assn.free (pSlice + 11 * S + lhRunHostPeelNearScrSize F gamLen)
        (19 * S - lhRunHostPeelNearScrSize F gamLen) := by
  have hScr : lhRunHostPeelNearScrSize F gamLen ≤ 19 * S := by
    unfold lhRunHostPeelNearScrSize; wr_omega
  have h30 : 30 * S = 2 * S + (S + (S + (S + (S + (5 * S + 19 * S))))) := by wr_omega
  rw [h30,
    lhRunSph_free_peel pSlice (2 * S),
    lhRunSph_free_peel (pSlice + 2 * S) S,
    lhRunSph_free_peel (pSlice + 2 * S + S) S,
    lhRunSph_free_peel (pSlice + 2 * S + S + S) S,
    lhRunSph_free_peel (pSlice + 2 * S + S + S + S) S,
    lhRunSph_free_peel (pSlice + 2 * S + S + S + S + S) (5 * S),
    show pSlice + 2 * S + S = pSlice + 3 * S by wr_omega,
    show pSlice + 3 * S + S = pSlice + 4 * S by wr_omega,
    show pSlice + 4 * S + S = pSlice + 5 * S by wr_omega,
    show pSlice + 5 * S + S = pSlice + 6 * S by wr_omega,
    show pSlice + 6 * S + 5 * S = pSlice + 11 * S by wr_omega,
    free_split_le pSlice (F + F) (2 * S) (by wr_omega),
    free_split_le (pSlice + 2 * S) F S hFS,
    free_split_le (pSlice + 3 * S) F S hFS,
    free_split_le (pSlice + 4 * S) F S hFS,
    free_split_le (pSlice + 5 * S) F S hFS,
    free_split_le (pSlice + 6 * S) (1 + 4 * F) (5 * S) (by wr_omega),
    free_split_le (pSlice + 11 * S) (lhRunHostPeelNearScrSize F gamLen) (19 * S) hScr]
  ac_rfl

private lemma doPeelN_merge_side (p F S : ℕ) (hFS : F ≤ S) :
    Assn.block (p + F) F * Assn.free (p + (F + F)) (2 * S - (F + F)) ≤
    Assn.block (p + F) (2 * S - F) := by
  calc _
      ≤ Assn.block (p + F) F * Assn.block (p + (F + F)) (2 * S - (F + F)) := by
        gcongr; exact Assn.free_le_block _ _
    _ = Assn.block (p + F) (2 * S - F) := by
        rw [lhRunSph_block_add_eq (by wr_omega)]; congr 1; wr_omega

private lemma doPeelN_merge_sub (p a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    Assn.block (p + a) (b - a) * Assn.free (p + b) (c - b) ≤ Assn.block (p + a) (c - a) := by
  calc _
      ≤ Assn.block (p + a) (b - a) * Assn.block (p + b) (c - b) := by
        gcongr; exact Assn.free_le_block _ _
    _ = Assn.block (p + a) (c - a) := by
        rw [lhRunSph_block_add_eq (by wr_omega)]; congr 1; wr_omega

private lemma doPeelN_merge_scr (pSlice F gamLen S : ℕ) (hFS : F ≤ S) (hGamS : gamLen ≤ S) :
    Assn.block (pSlice + 11 * S) (lhRunHostPeelNearScrSize F gamLen) *
    Assn.free (pSlice + 11 * S + lhRunHostPeelNearScrSize F gamLen)
      (19 * S - lhRunHostPeelNearScrSize F gamLen) ≤
    Assn.block (pSlice + 11 * S) (19 * S) := by
  have hScr : lhRunHostPeelNearScrSize F gamLen ≤ 19 * S := by
    unfold lhRunHostPeelNearScrSize; wr_omega
  calc _
      ≤ Assn.block (pSlice + 11 * S) (lhRunHostPeelNearScrSize F gamLen) *
        Assn.block (pSlice + 11 * S + lhRunHostPeelNearScrSize F gamLen)
          (19 * S - lhRunHostPeelNearScrSize F gamLen) := by
        gcongr; exact Assn.free_le_block _ _
    _ = Assn.block (pSlice + 11 * S) (19 * S) := by
        rw [lhRunSph_block_add_eq (by wr_omega)]; congr 1; wr_omega

private lemma doPeelN_arith {w hp S : ℕ} (hS4 : 4 ≤ S) (hSliceW : hp + 16 + 770 * S < 2 ^ w) :
    740 < 2 ^ w ∧ 64 < 2 ^ w ∧ 38 < 2 ^ w ∧ 37 < 2 ^ w ∧ 36 < 2 ^ w ∧ 35 < 2 ^ w ∧
    19 < 2 ^ w ∧ 16 < 2 ^ w ∧ 14 < 2 ^ w ∧ 13 < 2 ^ w ∧ 12 < 2 ^ w ∧ 11 < 2 ^ w ∧
    6 < 2 ^ w ∧ 5 < 2 ^ w ∧ 4 < 2 ^ w ∧ 3 < 2 ^ w ∧ 2 < 2 ^ w ∧
    2 * S < 2 ^ w ∧ 3 * S < 2 ^ w ∧ 4 * S < 2 ^ w ∧ 5 * S < 2 ^ w ∧
    6 * S < 2 ^ w ∧ 11 * S < 2 ^ w ∧ 740 * S < 2 ^ w ∧
    hp + 16 < 2 ^ w ∧ hp + 6 < 2 ^ w ∧ hp + 13 < 2 ^ w ∧
    hp + 16 + 740 * S < 2 ^ w ∧
    hp + 16 + 740 * S + 2 * S < 2 ^ w ∧ hp + 16 + 740 * S + 3 * S < 2 ^ w ∧
    hp + 16 + 740 * S + 4 * S < 2 ^ w ∧ hp + 16 + 740 * S + 5 * S < 2 ^ w ∧
    hp + 16 + 740 * S + 6 * S < 2 ^ w ∧ hp + 16 + 740 * S + 11 * S < 2 ^ w := by
  wr_omega

private lemma doPeelN_lt_w {a b S hp w : ℕ} (h1 : a ≤ b) (h2 : b ≤ S)
    (h3 : hp + 16 + 770 * S < 2 ^ w) : a < 2 ^ w := by wr_omega

private lemma doPeelN_enc_le {e f F S : ℕ} (he : e = 1 + 4 * f) (hf : f ≤ F) (hF : F ≤ S)
    (hS4 : 4 ≤ S) : e ≤ 1 + 4 * F ∧ 1 + 4 * F ≤ 5 * S := by wr_omega

set_option maxHeartbeats 600000 in
/-- Correctness and linear cost of `lhRunHostDoPeelN`. -/
public theorem lhRunHostDoPeelN_meets {w : ℕ} {p : Program} {fn peelNearP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostDoPeelN peelNearP))
    (hPN : Meets w p peelNearP ((lhRunHostPeelNearSpec w).withCost fun y _ =>
      lhRunHostPeelNearCost y)) :
    Meets w p fn ((lhRunHostDoPeelNSpec w).withCost fun x _ => lhRunHostDoPeelNCost x) := by
  sep_enter x with hOk
  have hS4 := hOk.hS4; have hFS := hOk.hFS; have hGamS := hOk.hGamS
  have hPeelOk := hOk.hPeelOk; have hSpDL := hOk.hSpDL; have hpSpDW := hOk.hpSpDW
  have hpSide := hOk.hpSide; have hpOTN := hOk.hpOTN
  have hpNT0 := hOk.hpNT0; have hpNT1 := hOk.hpNT1; have hpNLab := hOk.hpNLab
  have hpBdry := hOk.hpBdry; have hpEnc := hOk.hpEnc; have hpScr := hOk.hpScr
  have hBnds := doPeelN_arith hS4 hOk.hSliceW
  rcases hBnds with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [LhRunHostDoPeelNIn.roTabs, lhRunHostDoPeelNCost] at *
  sep_apply (show Assn.free (x.hp + 13) 1 = Assn.list (x.hp + 13) [0] from rfl)
  -- Compute `pSlice` and load 8 fields from `pSpD` (before splitting `30 * S`!)
  sep_step; subst hpSlice
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp12] at hF; subst hF
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp14] at hfOut; subst hfOut
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp19] at hgamLen; subst hgamLen
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp35] at hpT0; subst hpT0
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp36] at hpT1; subst hpT1
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp37] at hpT2; subst hpT2
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp38] at hpLab; subst hpLab
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp64] at hpGamTop; subst hpGamTop
  -- Split `30 * S` into exact `lhRunHostPeelNear` free buffers
  sep_apply (show Assn.free (x.hp + 16 + 740 * x.S) (30 * x.S) * Assn.free (x.hp + 6) 1 =
      Assn.free x.peel.pSide (x.peel.A_sph.F + x.peel.A_sph.F) *
      Assn.free (x.hp + 16 + 740 * x.S + (x.peel.A_sph.F + x.peel.A_sph.F))
        (2 * x.S - (x.peel.A_sph.F + x.peel.A_sph.F)) *
      Assn.free x.peel.pOTN x.peel.A_sph.F *
      Assn.free (x.hp + 16 + 740 * x.S + 2 * x.S + x.peel.A_sph.F) (x.S - x.peel.A_sph.F) *
      Assn.free x.peel.pNT0 x.peel.A_sph.F *
      Assn.free (x.hp + 16 + 740 * x.S + 3 * x.S + x.peel.A_sph.F) (x.S - x.peel.A_sph.F) *
      Assn.free x.peel.pNT1 x.peel.A_sph.F *
      Assn.free (x.hp + 16 + 740 * x.S + 4 * x.S + x.peel.A_sph.F) (x.S - x.peel.A_sph.F) *
      Assn.free x.peel.pNLab x.peel.A_sph.F *
      Assn.free (x.hp + 16 + 740 * x.S + 5 * x.S + x.peel.A_sph.F) (x.S - x.peel.A_sph.F) *
      Assn.free x.peel.pBdry 1 *
      Assn.free x.peel.pEnc (1 + 4 * x.peel.A_sph.F) *
      Assn.free (x.hp + 16 + 740 * x.S + 6 * x.S + (1 + 4 * x.peel.A_sph.F))
        (5 * x.S - (1 + 4 * x.peel.A_sph.F)) *
      Assn.free x.peel.pScr (lhRunHostPeelNearScrSize x.peel.A_sph.F x.peel.Γ_top.length) *
      Assn.free (x.hp + 16 + 740 * x.S + 11 * x.S +
          lhRunHostPeelNearScrSize x.peel.A_sph.F x.peel.Γ_top.length)
        (19 * x.S - lhRunHostPeelNearScrSize x.peel.A_sph.F x.peel.Γ_top.length) by
    rw [doPeelN_slice_split _ _ _ _ hS4 hFS hGamS,
      hpSide, hpOTN, hpNT0, hpNT1, hpNLab, hpBdry, hpEnc, hpScr]; ac_rfl)
  -- Call `peelNearP`
  sep_step from x.peel
  subst hF'
  have hF'Le : x.peel.peel.1.F ≤ x.peel.A_sph.F := by assumption
  have hEncLen : x.peel.peel.1.encode.length = 1 + 4 * x.peel.peel.1.F := by assumption
  have hF'W : x.peel.peel.1.F < 2 ^ w := doPeelN_lt_w hF'Le hFS hOk.hSliceW
  obtain ⟨hEncLe1, hEncLe2⟩ := doPeelN_enc_le hEncLen hF'Le hFS hS4
  -- Store `F'` at `hp + 13`
  sep_step
  -- Merge trailing free halves into blocks
  rw [hpSide, hpOTN, hpNT0, hpNT1, hpNLab, hpBdry, hpEnc, hpScr]
  sep_apply (doPeelN_merge_side (x.hp + 16 + 740 * x.S) x.peel.A_sph.F x.S hFS)
  sep_apply (Assn.free_le_block (x.hp + 16 + 740 * x.S + 2 * x.S + x.peel.A_sph.F)
    (x.S - x.peel.A_sph.F))
  sep_apply (doPeelN_merge_sub (x.hp + 16 + 740 * x.S + 3 * x.S)
    x.peel.peel.1.F x.peel.A_sph.F x.S hF'Le hFS)
  sep_apply (doPeelN_merge_sub (x.hp + 16 + 740 * x.S + 4 * x.S)
    x.peel.peel.1.F x.peel.A_sph.F x.S hF'Le hFS)
  sep_apply (doPeelN_merge_sub (x.hp + 16 + 740 * x.S + 5 * x.S)
    x.peel.peel.1.F x.peel.A_sph.F x.S hF'Le hFS)
  sep_apply (doPeelN_merge_sub (x.hp + 16 + 740 * x.S + 6 * x.S)
    x.peel.peel.1.encode.length (1 + 4 * x.peel.A_sph.F) (5 * x.S) hEncLe1 hEncLe2)
  sep_apply (doPeelN_merge_scr (x.hp + 16 + 740 * x.S) x.peel.A_sph.F
    x.peel.Γ_top.length x.S hFS hGamS)
  dsimp only [lhRunHostDoPeelNSpec, LhRunHostDoPeelNIn.roTabs, LhRunHostDoPeelNIn.outTabs]
  sep_run

end MinorDecomp
