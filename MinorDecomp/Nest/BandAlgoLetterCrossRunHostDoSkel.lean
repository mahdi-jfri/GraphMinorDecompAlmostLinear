/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDefs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostSkel
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Step 1: Crosscap Host Skeleton Wrapper (`lcRunHostDoSkel`)

Compact descriptor-reading wrapper around `lcRunHostSkel` (1 callee call). Reads the Stage (b) and
Stage (d) descriptor slots, runs `lcRunHostSkel` into the fixed `1577 * S` slice at `hp + 38` plus
`[hp + 13, hp + 17)` (`corners`) and `[hp + 17, hp + 24)` (`offs`), and merges all trailing scratch
into `Assn.block (hp + 38 + 40 * S + B.encode.length) (1537 * S - B.encode.length)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Linear cost of `lcRunHostDoSkel`. -/
noncomputable def lcRunHostDoSkelCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  70000 * lcRunHostSize idx st

/-- Descriptor-reading wrapper around `lcRunHostSkel` (1 callee call). -/
wram_def lcRunHostDoSkel (hostSkelP : ℕ) (pRcDesc, pSpDesc, S, hp) {
  pBuf := hp + 38
  a0 := mem[pRcDesc + 18]
  a1 := mem[pRcDesc + 34]
  a2 := mem[pRcDesc + 20]
  a3 := mem[pRcDesc + 36]
  a4 := mem[pRcDesc + 32]
  a5 := mem[pRcDesc + 33]
  a6 := mem[pSpDesc + 0]
  a7 := mem[pSpDesc + 45]
  a8 := mem[pSpDesc + 7]
  a9 := mem[pSpDesc + 54]
  b0 := mem[pSpDesc + 11]
  b1 := mem[pSpDesc + 62]
  b2 := mem[pSpDesc + 9]
  b3 := mem[pSpDesc + 58]
  b4 := mem[pSpDesc + 13]
  b5 := mem[pSpDesc + 66]
  r := hostSkelP(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4, b5,
    hp + 13, hp + 17, pBuf, pBuf + 40 * S, pBuf + 777 * S, 184 * S)
  return r
}

/-- Specification of `lcRunHostDoSkel`. -/
noncomputable def lcRunHostDoSkelSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunRectPtrs × LcRunSpherePtrs) where
  pre := fun (idx, st, ptRc, ptSp) args =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    ⨆ (hp : ℕ),
      ⌜args = [ptRc.pDesc, ptSp.pDesc, S, hp] ∧
        LcRunHostFacts idx st ∧
        rc2.yR < idx.S.graph.n ∧ rc2.y1 < idx.S.graph.n ∧
        ptRc.Fits idx st w ∧ ptSp.Fits idx st w ∧
        hp + 38 + 1577 * S < 2 ^ w ∧
        idx.S.graph.n + 1 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
      Assn.list ptRc.pInX rc2.inX * Assn.list ptRc.pInY rc2.inY *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pXb sp.Xb *
      Assn.list ptSp.pW1Nds sp.W1.nds * Assn.list ptSp.pW2Nds sp.W2.nds *
      Assn.list ptSp.pS1Nds sp.S1.nds * Assn.list ptSp.pS2Nds sp.S2.nds *
      Assn.free (hp + 13) 4 * Assn.free (hp + 17) 7 *
      Assn.free (hp + 38) (1577 * S)
  post := fun (idx, st, ptRc, ptSp) args ret =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let lx := lcRunHostListsIn idx st (40 * S)
    let cs := lcCrossHostCorners lx
    let es := lcCrossHostEdgeLists lx
    let B := lcRunHostB idx st
    ⨆ (hp : ℕ),
      ⌜args = [ptRc.pDesc, ptSp.pDesc, S, hp] ∧
        ret = B.encode.length ∧ B.encode.length ≤ 737 * S⌝ *
      Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
      Assn.list ptRc.pInX rc2.inX * Assn.list ptRc.pInY rc2.inY *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pXb sp.Xb *
      Assn.list ptSp.pW1Nds sp.W1.nds * Assn.list ptSp.pW2Nds sp.W2.nds *
      Assn.list ptSp.pS1Nds sp.S1.nds * Assn.list ptSp.pS2Nds sp.S2.nds *
      Assn.list (hp + 13) cs *
      Assn.list (hp + 17) (csrListOffs es) *
      Assn.list (hp + 38) (es.flatten ++ List.replicate (40 * S - es.flatten.length) 0) *
      Assn.list (hp + 38 + 40 * S) B.encode *
      Assn.block (hp + 38 + 40 * S + B.encode.length) (1537 * S - B.encode.length)

end

/-! ## Private Kernel-Opaque Abstract Proof -/

private structure DoSkelAuxIn where
  skIn : LcRunHostSkelIn
  S : ℕ
  Gn : ℕ
  DRc : List ℕ
  DSp : List ℕ
  pRcDesc : ℕ
  pInX : ℕ
  pInY : ℕ
  pSpDesc : ℕ
  pXb : ℕ
  pW1Nds : ℕ
  pW2Nds : ℕ
  pS1Nds : ℕ
  pS2Nds : ℕ
  hp : ℕ

private def DoSkelAuxIn.Ok (x : DoSkelAuxIn) (w : ℕ) : Prop :=
  let lx := x.skIn.toListsIn
  let w1S := lx.w1Nds.getD 0 0; let w1E := lx.w1Nds.getLastD 0
  let w2S := lx.w2Nds.getD 0 0; let w2E := lx.w2Nds.getLastD 0
  let s1S := lx.s1Nds.getD 0 0; let s1E := lx.s1Nds.getLastD 0
  let s2S := lx.s2Nds.getD 0 0; let s2E := lx.s2Nds.getLastD 0
  let iX0 := max (lx.inX.idxOf w2S) (lx.inX.idxOf s1S)
  let iX1 := min (lx.inX.idxOf w1E) (lx.inX.idxOf s2E)
  let iY0 := max (lx.inY.idxOf w2E) (lx.inY.idxOf s2S)
  let iY1 := min (lx.inY.idxOf w1S) (lx.inY.idxOf s1E)
  let c0 := lx.inX.getD iX0 0; let c1 := lx.inX.getD iX1 0
  let c2 := lx.inY.getD iY1 0; let c3 := lx.inY.getD iY0 0
  let cs := lcCrossHostCorners lx
  let es := lcCrossHostEdgeLists lx
  1 ≤ x.S ∧ x.skIn.capFlat = 40 * x.S ∧ x.skIn.capF = 184 * x.S ∧
  x.skIn.inX.length ≤ x.S ∧ x.skIn.inY.length ≤ x.S ∧
  x.skIn.Xb.length ≤ 3 * x.S ∧
  x.skIn.w1Nds.length ≤ 2 * x.S ∧ x.skIn.w2Nds.length ≤ 2 * x.S ∧
  x.skIn.s1Nds.length ≤ 2 * x.S ∧ x.skIn.s2Nds.length ≤ 2 * x.S ∧
  x.skIn.yR < x.Gn ∧ x.skIn.y1 < x.Gn ∧
  x.skIn.B.F ≤ 184 * x.S ∧
  x.DRc.length = 38 ∧ x.DSp.length = 75 ∧
  x.DRc.getD 18 0 = x.pInX ∧ x.DRc.getD 20 0 = x.pInY ∧
  x.DRc.getD 32 0 = x.skIn.yR ∧ x.DRc.getD 33 0 = x.skIn.y1 ∧
  x.DRc.getD 34 0 = x.skIn.inX.length ∧ x.DRc.getD 36 0 = x.skIn.inY.length ∧
  x.DSp.getD 0 0 = x.pXb ∧ x.DSp.getD 7 0 = x.pW1Nds ∧
  x.DSp.getD 9 0 = x.pS1Nds ∧ x.DSp.getD 11 0 = x.pW2Nds ∧ x.DSp.getD 13 0 = x.pS2Nds ∧
  x.DSp.getD 45 0 = x.skIn.Xb.length ∧ x.DSp.getD 54 0 = x.skIn.w1Nds.length ∧
  x.DSp.getD 58 0 = x.skIn.s1Nds.length ∧ x.DSp.getD 62 0 = x.skIn.w2Nds.length ∧
  x.DSp.getD 66 0 = x.skIn.s2Nds.length ∧
  x.pRcDesc + 38 < 2 ^ w ∧ x.pSpDesc + 75 < 2 ^ w ∧
  x.pInX + x.skIn.inX.length < 2 ^ w ∧ x.pInY + x.skIn.inY.length < 2 ^ w ∧
  x.pXb + x.skIn.Xb.length < 2 ^ w ∧
  x.pW1Nds + x.skIn.w1Nds.length < 2 ^ w ∧ x.pS1Nds + x.skIn.s1Nds.length < 2 ^ w ∧
  x.pW2Nds + x.skIn.w2Nds.length < 2 ^ w ∧ x.pS2Nds + x.skIn.s2Nds.length < 2 ^ w ∧
  x.hp + 38 + 1577 * x.S < 2 ^ w ∧ x.Gn + 1 < 2 ^ w ∧ 24 < 2 ^ w ∧
  0 < lx.w1Nds.length ∧ 0 < lx.w2Nds.length ∧ 0 < lx.s1Nds.length ∧ 0 < lx.s2Nds.length ∧
  iX0 < lx.inX.length ∧ iX1 < lx.inX.length ∧ iY0 < lx.inY.length ∧ iY1 < lx.inY.length ∧
  lx.Xb.idxOf c0 < lx.Xb.length ∧ lx.Xb.idxOf c1 < lx.Xb.length ∧
  lx.Xb.idxOf w1E < lx.Xb.length ∧ lx.Xb.idxOf w2S < lx.Xb.length ∧
  lx.Xb.idxOf s1S < lx.Xb.length ∧ lx.Xb.idxOf s2E < lx.Xb.length ∧
  lx.Yb_cap.idxOf c2 < lx.Yb_cap.length ∧ lx.Yb_cap.idxOf c3 < lx.Yb_cap.length ∧
  lx.Yb_cap.idxOf w1S < lx.Yb_cap.length ∧ lx.Yb_cap.idxOf w2E < lx.Yb_cap.length ∧
  lx.Yb_cap.idxOf s1E < lx.Yb_cap.length ∧ lx.Yb_cap.idxOf s2S < lx.Yb_cap.length ∧
  es.flatten.length + 1 ≤ 40 * x.S ∧
  (∀ c ∈ cs, c < x.Gn) ∧ (∀ u ∈ es.flatten, u < x.Gn)

private def doSkelAuxSpec (w : ℕ) : Spec DoSkelAuxIn where
  pre := fun x args =>
    ⌜args = [x.pRcDesc, x.pSpDesc, x.S, x.hp] ∧ x.Ok w⌝ *
    Assn.list x.pRcDesc x.DRc *
    Assn.list x.pInX x.skIn.inX * Assn.list x.pInY x.skIn.inY *
    Assn.list x.pSpDesc x.DSp *
    Assn.list x.pXb x.skIn.Xb *
    Assn.list x.pW1Nds x.skIn.w1Nds * Assn.list x.pW2Nds x.skIn.w2Nds *
    Assn.list x.pS1Nds x.skIn.s1Nds * Assn.list x.pS2Nds x.skIn.s2Nds *
    Assn.free (x.hp + 13) 4 * Assn.free (x.hp + 17) 7 *
    Assn.free (x.hp + 38) (1577 * x.S)
  post := fun x args ret =>
    let lx := x.skIn.toListsIn
    let cs := lcCrossHostCorners lx
    let es := lcCrossHostEdgeLists lx
    ⌜args = [x.pRcDesc, x.pSpDesc, x.S, x.hp] ∧
      ret = x.skIn.B.encode.length ∧ x.skIn.B.encode.length ≤ 737 * x.S⌝ *
    Assn.list x.pRcDesc x.DRc *
    Assn.list x.pInX x.skIn.inX * Assn.list x.pInY x.skIn.inY *
    Assn.list x.pSpDesc x.DSp *
    Assn.list x.pXb x.skIn.Xb *
    Assn.list x.pW1Nds x.skIn.w1Nds * Assn.list x.pW2Nds x.skIn.w2Nds *
    Assn.list x.pS1Nds x.skIn.s1Nds * Assn.list x.pS2Nds x.skIn.s2Nds *
    Assn.list (x.hp + 13) cs *
    Assn.list (x.hp + 17) (csrListOffs es) *
    Assn.list (x.hp + 38) (es.flatten ++ List.replicate (40 * x.S - es.flatten.length) 0) *
    Assn.list (x.hp + 38 + 40 * x.S) x.skIn.B.encode *
    Assn.block (x.hp + 38 + 40 * x.S + x.skIn.B.encode.length) (1537 * x.S - x.skIn.B.encode.length)

private theorem free_split_le_sk (p a b : ℕ) (h : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by wr_omega]
  exact Assn.free_add p a (b - a)

private theorem free_le_block_sk (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block (a := p) (l := List.replicate n 0) List.length_replicate

private theorem block_merge_sk (p a b : ℕ) {q : ℕ} (hq : q = p + a) :
    Assn.block p a * Assn.block q b = Assn.block p (a + b) := by
  subst hq; exact (Assn.block_add p a b).symm

private theorem skel_tail_merge (hp S bLen scrLen : ℕ)
    (hb : bLen ≤ 1 + 4 * (184 * S)) (hS : 1 ≤ S) (hs : scrLen ≤ 800 * S) :
    Assn.block (hp + 38 + 40 * S + bLen) (1 + 4 * (184 * S) - bLen) *
    Assn.block (hp + 38 + 40 * S + (1 + 4 * (184 * S))) (737 * S - (1 + 4 * (184 * S))) *
    Assn.block (hp + 38 + 777 * S) scrLen *
    Assn.block (hp + 38 + 777 * S + scrLen) (800 * S - scrLen) =
    Assn.block (hp + 38 + 40 * S + bLen) (1537 * S - bLen) := by
  rw [block_merge_sk (hp + 38 + 40 * S + bLen) (1 + 4 * (184 * S) - bLen)
        (737 * S - (1 + 4 * (184 * S))) (by wr_omega),
    mul_assoc,
    block_merge_sk (hp + 38 + 777 * S) scrLen (800 * S - scrLen) rfl,
    show scrLen + (800 * S - scrLen) = 800 * S by wr_omega,
    block_merge_sk (hp + 38 + 40 * S + bLen) _ (800 * S) (by wr_omega)]
  congr 1; wr_omega

private theorem free_split_skel_sk (pBuf S : ℕ) :
    Assn.free pBuf (1577 * S) =
      Assn.free pBuf (40 * S) *
      Assn.free (pBuf + 40 * S) (737 * S) *
      Assn.free (pBuf + 777 * S) (800 * S) := by
  have h1 : 1577 * S = 40 * S + (737 * S + 800 * S) := by wr_omega
  conv_lhs => rw [h1]
  rw [Assn.free_add, Assn.free_add, show pBuf + 40 * S + 737 * S = pBuf + 777 * S by wr_omega]
  simp only [Assn.free]; ac_rfl

private theorem skIn_scr_le (x : LcRunHostSkelIn) (S : ℕ)
    (hS : 1 ≤ S) (hY : x.inY.length ≤ S) (hF : x.capF = 184 * S) :
    lcRunHostSkelScrSize x ≤ 800 * S := by
  dsimp only [lcRunHostSkelScrSize]; wr_omega

private theorem skIn_cost_le (x : LcRunHostSkelIn) (S : ℕ)
    (hS : 1 ≤ S) (hX : x.inX.length ≤ S) (hY : x.inY.length ≤ S) (hXb : x.Xb.length ≤ 3 * S)
    (hW1 : x.w1Nds.length ≤ 2 * S) (hW2 : x.w2Nds.length ≤ 2 * S)
    (hS1 : x.s1Nds.length ≤ 2 * S) (hS2 : x.s2Nds.length ≤ 2 * S)
    (hFlat : x.capFlat = 40 * S) :
    lcRunHostSkelCost x + 300 ≤ 70000 * S := by
  dsimp only [lcRunHostSkelCost]; wr_omega

private theorem getElem_eq_getD {l : List ℕ} {i v : ℕ} (hi : i < l.length)
    (h : l.getD i 0 = v) : l[i]'hi = v := by
  rwa [List.getD_eq_getElem _ _ hi] at h

private theorem doSkelAux_meets {w : ℕ} {p : Program} {fn hostSkelP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoSkel hostSkelP))
    (hSkel : Meets w p hostSkelP ((lcRunHostSkelSpec w).withCost fun x _ => lcRunHostSkelCost x)) :
    Meets w p fn ((doSkelAuxSpec w).withCost fun x _ => 70000 * x.S) := by
  sep_enter x with hOk
  obtain ⟨hS_pos, hCapFlat, hCapF, hInX_le, hInY_le, hXb_le, hW1N_le, hW2N_le, hS1N_le, hS2N_le,
    hyR, hy1, hBFle, hDRcL, hDSpL,
    hRc18, hRc20, hRc32, hRc33, hRc34, hRc36,
    hSp0, hSp7, hSp9, hSp11, hSp13, hSp45, hSp54, hSp58, hSp62, hSp66,
    hRcD, hSpD, hInXW, hInYW, hXbW, hW1NW, hS1NW, hW2NW, hS2NW, hhpW, hGnW, hw24,
    hW1pos, hW2pos, hS1pos, hS2pos, hiX0, hiX1, hiY0, hiY1,
    hXbC0, hXbC1, hXbW1E, hXbW2S, hXbS1S, hXbS2E,
    hYbC2, hYbC3, hYbW1S, hYbW2E, hYbS1E, hYbS2S,
    hSkelEdges, hCsLt, hEsLt⟩ := hOk
  have hRc18' : x.DRc[18]'(by wr_omega) = x.pInX := getElem_eq_getD (by wr_omega) hRc18
  have hRc20' : x.DRc[20]'(by wr_omega) = x.pInY := getElem_eq_getD (by wr_omega) hRc20
  have hRc32' : x.DRc[32]'(by wr_omega) = x.skIn.yR := getElem_eq_getD (by wr_omega) hRc32
  have hRc33' : x.DRc[33]'(by wr_omega) = x.skIn.y1 := getElem_eq_getD (by wr_omega) hRc33
  have hRc34' : x.DRc[34]'(by wr_omega) = x.skIn.inX.length := getElem_eq_getD (by wr_omega) hRc34
  have hRc36' : x.DRc[36]'(by wr_omega) = x.skIn.inY.length := getElem_eq_getD (by wr_omega) hRc36
  have hSp0' : x.DSp[0]'(by wr_omega) = x.pXb := getElem_eq_getD (by wr_omega) hSp0
  have hSp7' : x.DSp[7]'(by wr_omega) = x.pW1Nds := getElem_eq_getD (by wr_omega) hSp7
  have hSp9' : x.DSp[9]'(by wr_omega) = x.pS1Nds := getElem_eq_getD (by wr_omega) hSp9
  have hSp11' : x.DSp[11]'(by wr_omega) = x.pW2Nds := getElem_eq_getD (by wr_omega) hSp11
  have hSp13' : x.DSp[13]'(by wr_omega) = x.pS2Nds := getElem_eq_getD (by wr_omega) hSp13
  have hSp45' : x.DSp[45]'(by wr_omega) = x.skIn.Xb.length := getElem_eq_getD (by wr_omega) hSp45
  have hSp54' : x.DSp[54]'(by wr_omega) = x.skIn.w1Nds.length := getElem_eq_getD (by wr_omega) hSp54
  have hSp58' : x.DSp[58]'(by wr_omega) = x.skIn.s1Nds.length := getElem_eq_getD (by wr_omega) hSp58
  have hSp62' : x.DSp[62]'(by wr_omega) = x.skIn.w2Nds.length := getElem_eq_getD (by wr_omega) hSp62
  have hSp66' : x.DSp[66]'(by wr_omega) = x.skIn.s2Nds.length := getElem_eq_getD (by wr_omega) hSp66
  clear hRc18 hRc20 hRc32 hRc33 hRc34 hRc36 hSp0 hSp7 hSp9 hSp11 hSp13 hSp45 hSp54 hSp58 hSp62 hSp66
  sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst hpBuf ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 hb0 hb1 hb2 hb3 hb4 hb5
  simp only [hRc18', hRc34', hRc20', hRc36', hRc32', hRc33', hSp0', hSp45', hSp7', hSp54',
    hSp11', hSp62', hSp9', hSp58', hSp13', hSp66']
  clear hRcD hSpD hDRcL hDSpL hRc18' hRc20' hRc32' hRc33' hRc34' hRc36'
    hSp0' hSp7' hSp9' hSp11' hSp13' hSp45' hSp54' hSp58' hSp62' hSp66'
  have hSkelEdges' : (lcCrossHostEdgeLists x.skIn.toListsIn).flatten.length + 1 ≤ x.skIn.capFlat := by
    wr_omega
  have hSkelF : 24 + 4 * (lcCrossHostEdgeLists x.skIn.toListsIn).flatten.length ≤ x.skIn.capF := by
    wr_omega
  have hCapFW : x.skIn.capF + 4 < 2 ^ w := by wr_omega
  have hSkelScrLe : lcRunHostSkelScrSize x.skIn ≤ 800 * x.S :=
    skIn_scr_le x.skIn x.S hS_pos hInY_le hCapF
  have hBOutLe : 1 + 4 * (184 * x.S) ≤ 737 * x.S := by wr_omega
  have hcsW : ∀ c ∈ lcCrossHostCorners x.skIn.toListsIn, c + 1 < 2 ^ w := fun c hc => by
    have := hCsLt c hc; wr_omega
  have hesW : ∀ u ∈ (lcCrossHostEdgeLists x.skIn.toListsIn).flatten, u + 1 < 2 ^ w := fun u hu => by
    have := hEsLt u hu; wr_omega
  have hyRW : x.skIn.yR < 2 ^ w := by wr_omega
  have hy1W : x.skIn.y1 < 2 ^ w := by wr_omega
  have hpCornW : x.hp + 13 + 4 < 2 ^ w := by wr_omega
  have hpOffW : x.hp + 17 + 7 < 2 ^ w := by wr_omega
  have hpFlatW : x.hp + 38 + x.skIn.capFlat < 2 ^ w := by wr_omega
  have hpBOutW : x.hp + 38 + 40 * x.S + (1 + 4 * x.skIn.capF) < 2 ^ w := by wr_omega
  have hpScrW : x.hp + 38 + 777 * x.S + lcRunHostSkelScrSize x.skIn < 2 ^ w := by wr_omega
  sep_apply (free_split_skel_sk (x.hp + 38) x.S)
  sep_apply (free_split_le_sk (x.hp + 38 + 40 * x.S) (1 + 4 * (184 * x.S)) (737 * x.S) hBOutLe)
  sep_apply (free_split_le_sk (x.hp + 38 + 777 * x.S) (lcRunHostSkelScrSize x.skIn)
    (800 * x.S) hSkelScrLe)
  sep_apply (show Assn.free (x.hp + 38) (40 * x.S) = Assn.free (x.hp + 38) x.skIn.capFlat by
    rw [hCapFlat])
  sep_apply (show Assn.free (x.hp + 38 + 40 * x.S) (1 + 4 * (184 * x.S)) =
      Assn.free (x.hp + 38 + 40 * x.S) (1 + 4 * x.skIn.capF) by rw [hCapF])
  have h184 : 184 * x.S = x.skIn.capF := hCapF.symm
  rw [h184]
  sep_step from x.skIn
  clear hW1pos hW2pos hS1pos hS2pos hiX0 hiX1 hiY0 hiY1
    hXbC0 hXbC1 hXbW1E hXbW2S hXbS1S hXbS2E
    hYbC2 hYbC3 hYbW1S hYbW2E hYbS1E hYbS2S
    hSkelEdges hSkelEdges' hCsLt hEsLt hSkelF hCapFW hcsW hesW
    hyR hy1 hyRW hy1W hGnW hw24 hhpW
    hInXW hInYW hXbW hW1NW hS1NW hW2NW hS2NW
    hpCornW hpOffW hpFlatW hpBOutW hpScrW h184
  rw [hCapFlat, hCapF]
  sep_apply (free_le_block_sk (x.hp + 38 + 40 * x.S + (1 + 4 * (184 * x.S)))
    (737 * x.S - (1 + 4 * (184 * x.S))))
  sep_apply (free_le_block_sk (x.hp + 38 + 777 * x.S + lcRunHostSkelScrSize x.skIn)
    (800 * x.S - lcRunHostSkelScrSize x.skIn))
  have hBL : x.skIn.B.encode.length ≤ 1 + 4 * (184 * x.S) := by
    rw [glueNodeMap_encode_length]; wr_omega
  sep_apply (skel_tail_merge x.hp x.S x.skIn.B.encode.length (lcRunHostSkelScrSize x.skIn)
    hBL hS_pos hSkelScrLe)
  have hCost : lcRunHostSkelCost x.skIn + 300 ≤ 70000 * x.S :=
    skIn_cost_le x.skIn x.S hS_pos hInX_le hInY_le hXb_le hW1N_le hW2N_le hS1N_le hS2N_le hCapFlat
  have hBL' : x.skIn.B.encode.length ≤ 737 * x.S := by wr_omega
  dsimp only [doSkelAuxSpec]
  sep_run

/-! ## Bridge to `lcRunHostDoSkelSpec` -/

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet

private theorem meets_adapt_sk {α β : Type} {w : ℕ} {p : Program} {fn : ℕ} {S : Spec α} {S' : Spec β}
    (hS : Meets w p fn S)
    (H : ∀ y args h c, S'.pre y args h c →
      ∃ x, S.pre x args h c ∧ ∀ v, S.post x args v ≤ S'.post y args v) :
    Meets w p fn S' := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine ⟨body, hproc, fun y args st ω h hf c hp hd hin hok hw => ?_⟩
  obtain ⟨hρ, hp⟩ := Assn.pure_mul_apply.mp hp
  obtain ⟨x, hx, hpost⟩ := H y args h c hp
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ :=
    ht x args st ω h hf c (Assn.pure_mul_apply.mpr ⟨hρ, hx⟩) hd hin hok hw
  exact ⟨o, st', k, h', c', hrun, Assn.mul_le_mul_of_le (hpost _) le_rfl _ _ hq, rest⟩

private theorem list38_sk_getD
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
     a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37]
    L.length = 38 ∧ L.getD 18 0 = a18 ∧ L.getD 20 0 = a20 ∧
      L.getD 32 0 = a32 ∧ L.getD 33 0 = a33 ∧ L.getD 34 0 = a34 ∧ L.getD 36 0 = a36 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem list75_sk_getD
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
     a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47
     a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69 a70
     a71 a72 a73 a74 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37,
      a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56,
      a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71, a72, a73, a74]
    L.length = 75 ∧ L.getD 0 0 = a0 ∧ L.getD 7 0 = a7 ∧ L.getD 9 0 = a9 ∧
      L.getD 11 0 = a11 ∧ L.getD 13 0 = a13 ∧ L.getD 45 0 = a45 ∧ L.getD 54 0 = a54 ∧
      L.getD 58 0 = a58 ∧ L.getD 62 0 = a62 ∧ L.getD 66 0 = a66 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem skIn_toListsIn_eq (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    ({ inX := rc2.inX, inY := rc2.inY, yR := rc2.yR, y1 := rc2.y1, Xb := sp.Xb,
       w1Nds := sp.W1.nds, w2Nds := sp.W2.nds, s1Nds := sp.S1.nds, s2Nds := sp.S2.nds,
       capFlat := 40 * S, capF := 184 * S } : LcRunHostSkelIn).toListsIn =
      lcRunHostListsIn idx st (40 * S) := rfl

private theorem lcRunHostSize_pos_sk (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    1 ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lcRunHostSize_inX_le_sk (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    (letterCrossRectDet idx (letterCrossCropDet idx) st).inX.length ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lcRunHostSize_inY_le_sk (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    (letterCrossRectDet idx (letterCrossCropDet idx) st).inY.length ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem skIn_B_eq_sk (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    ({ inX := rc2.inX, inY := rc2.inY, yR := rc2.yR, y1 := rc2.y1, Xb := sp.Xb,
       w1Nds := sp.W1.nds, w2Nds := sp.W2.nds, s1Nds := sp.S1.nds, s2Nds := sp.S2.nds,
       capFlat := 40 * S, capF := 184 * S } : LcRunHostSkelIn).B = lcRunHostB idx st := by
  unfold LcRunHostSkelIn.B lcRunHostB lcCrossHostCorners lcCrossHostEdgeLists
    LcRunHostSkelIn.toListsIn lcRunHostListsIn
  rfl

/-- Correctness and linear cost of `lcRunHostDoSkel`. -/
public theorem lcRunHostDoSkel_meets {w : ℕ} {p : Program} {fn hostSkelP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoSkel hostSkelP))
    (hSkel : Meets w p hostSkelP ((lcRunHostSkelSpec w).withCost fun x _ => lcRunHostSkelCost x)) :
    Meets w p fn ((lcRunHostDoSkelSpec w).withCost fun x _ => lcRunHostDoSkelCost x.1 x.2.1) := by
  refine meets_adapt_sk (doSkelAux_meets hproc hSkel) fun ⟨idx, st, ptRc, ptSp⟩ args h c hpre => ?_
  dsimp only [Spec.withCost, lcRunHostDoSkelSpec, lcRunHostDoSkelCost] at hpre ⊢
  obtain ⟨h1, h2, c1, c2, hdisj, hunion, hc, hsp, hcost⟩ := hpre
  simp only [Assn.iSup_apply] at hsp
  obtain ⟨hp, hpre'⟩ := hsp
  simp only [mul_assoc] at hpre'
  obtain ⟨⟨hargs, hFacts, hyR, hy1, hRcF, hSpF, hhpW, hGnW, hw24⟩, hmem⟩ :=
    Assn.pure_mul_apply.mp hpre'
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set S := lcRunHostSize idx st
  let skIn : LcRunHostSkelIn :=
    { inX := rc2.inX, inY := rc2.inY, yR := rc2.yR, y1 := rc2.y1, Xb := sp.Xb,
      w1Nds := sp.W1.nds, w2Nds := sp.W2.nds, s1Nds := sp.S1.nds, s2Nds := sp.S2.nds,
      capFlat := 40 * S, capF := 184 * S }
  let x : DoSkelAuxIn :=
    { skIn := skIn, S := S, Gn := idx.S.graph.n,
      DRc := lcRunRectDesc idx st ptRc, DSp := lcRunSphereDesc idx st ptSp,
      pRcDesc := ptRc.pDesc, pInX := ptRc.pInX, pInY := ptRc.pInY,
      pSpDesc := ptSp.pDesc, pXb := ptSp.pXb, pW1Nds := ptSp.pW1Nds,
      pW2Nds := ptSp.pW2Nds, pS1Nds := ptSp.pS1Nds, pS2Nds := ptSp.pS2Nds, hp := hp }
  have hLx : skIn.toListsIn = lcRunHostListsIn idx st (40 * S) := skIn_toListsIn_eq idx st
  have hSkelB : skIn.B = lcRunHostB idx st := skIn_B_eq_sk idx st
  refine ⟨x, ?_, fun v => ?_⟩
  · refine ⟨h1, h2, c1, c2, hdisj, hunion, hc, ?_, hcost⟩
    dsimp only [doSkelAuxSpec]
    simp only [mul_assoc]
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, ?_⟩, hmem⟩
    have hDRc := list38_sk_getD (ptRc.pZl) (ptRc.pZMask) (ptRc.pSelAll) (ptRc.pRailsS)
      (ptRc.pRectT0) (ptRc.pRectT1) (ptRc.pRectT2) (ptRc.pRectLb)
      (ptRc.pRectFace) (ptRc.pRectNp) (ptRc.pRectPF) (ptRc.pRectPO)
      (ptRc.pRectVF) (ptRc.pRectVO) (ptRc.pRectEF) (ptRc.pRectEO)
      (ptRc.pRectVMask) (ptRc.pRectEMask) (ptRc.pInX) (ptRc.pInR) (ptRc.pInY) (ptRc.pInL)
      (rc2.Zl.length) ((Transaction.mk rc2.rails_S).encode.length)
      (rc2.M_rect.F) (rc2.f_rect) (rc2.rectCells.length)
      ((rc2.rectCells.map Cell.ports).flatten.length)
      ((rc2.rectCells.map Cell.verts).flatten.length)
      ((rc2.rectCells.map Cell.edges).flatten.length)
      (rc2.x1) (rc2.xR) (rc2.yR) (rc2.y1)
      (rc2.inX.length) (rc2.inR.length) (rc2.inY.length) (rc2.inL.length)
    have hDSp := list75_sk_getD (ptSp.pXb) (ptSp.pYb) (ptSp.pInG1) (ptSp.pInG2)
      (ptSp.pOmC) (ptSp.pLam) (ptSp.pW1Phi) (ptSp.pW1Nds) (ptSp.pS1Phi) (ptSp.pS1Nds)
      (ptSp.pW2Phi) (ptSp.pW2Nds) (ptSp.pS2Phi) (ptSp.pS2Nds)
      (ptSp.pSphT0) (ptSp.pSphT1) (ptSp.pSphT2) (ptSp.pSphLb)
      (ptSp.pSphNodeMask) (ptSp.pSphEdgeCell) (ptSp.pSphFace) (ptSp.pSphNp)
      (ptSp.pSphPF) (ptSp.pSphPO) (ptSp.pSphVF) (ptSp.pSphVO) (ptSp.pSphEF) (ptSp.pSphEO)
      (ptSp.pSphFA) (ptSp.pSphFB) (ptSp.pSphChord)
      (ptSp.pDVFlat) (ptSp.pDVOffs) (ptSp.pDEFlat) (ptSp.pDEOffs)
      (ptSp.pGamFlat) (ptSp.pGamOffs) (ptSp.pInVAll) (ptSp.pInEAll) (ptSp.pCoreEAll)
      (ptSp.pCoreVTop) (ptSp.pCoreETop) (sp.fa) (sp.fOpen) (sp.fOut)
      (sp.Xb.length) (sp.Yb.length) (sp.inG1.length) (sp.inG2.length) (sp.Ωc.length) (sp.Λ.length)
      (sp.W1.i1) (sp.W1.i2) (sp.W1.Φ.length) (sp.W1.nds.length)
      (sp.S1.i1) (sp.S1.i2) (sp.S1.Φ.length) (sp.S1.nds.length)
      (sp.W2.i1) (sp.W2.i2) (sp.W2.Φ.length) (sp.W2.nds.length)
      (sp.S2.i1) (sp.S2.i2) (sp.S2.Φ.length) (sp.S2.nds.length)
      (sp.A_sph.F) (sp.sphCells.length) ((sp.sphCells.map Cell.ports).flatten.length)
      ((sp.sphCells.map Cell.verts).flatten.length) ((sp.sphCells.map Cell.edges).flatten.length)
      ((sp.D.map Cycle.verts).flatten.length) ((sp.D.map Cycle.edges).flatten.length)
      (sp.Γ.flatten.length)
    have hLists := hFacts.hLists
    dsimp only at hLists
    rw [← hLx] at hLists
    refine ⟨lcRunHostSize_pos_sk idx st, rfl, rfl,
      lcRunHostSize_inX_le_sk idx st,
      lcRunHostSize_inY_le_sk idx st,
      hFacts.hSizes.1,
      hFacts.hSizes.2.2.2.2.2.2.2.2.1, hFacts.hSizes.2.2.2.2.2.2.2.2.2.1,
      hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.1, hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.1,
      hyR, hy1, hSkelB.symm ▸ hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hDRc.1, hDSp.1,
      hDRc.2.1, hDRc.2.2.1, hDRc.2.2.2.1, hDRc.2.2.2.2.1, hDRc.2.2.2.2.2.1, hDRc.2.2.2.2.2.2,
      hDSp.2.1, hDSp.2.2.1, hDSp.2.2.2.1, hDSp.2.2.2.2.1, hDSp.2.2.2.2.2.1,
      hDSp.2.2.2.2.2.2.1, hDSp.2.2.2.2.2.2.2.1, hDSp.2.2.2.2.2.2.2.2.1,
      hDSp.2.2.2.2.2.2.2.2.2.1, hDSp.2.2.2.2.2.2.2.2.2.2,
      hRcF.1, hSpF.1,
      hRcF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRcF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSpF.2.1, hSpF.2.2.2.2.2.2.2.2.1, hSpF.2.2.2.2.2.2.2.2.2.2.1,
      hSpF.2.2.2.2.2.2.2.2.2.2.2.2.1, hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hhpW, hGnW, hw24,
      hLists.1, hLists.2.1, hLists.2.2.1, hLists.2.2.2.1,
      hLists.2.2.2.2.1, hLists.2.2.2.2.2.1, hLists.2.2.2.2.2.2.1, hLists.2.2.2.2.2.2.2.1,
      hLists.2.2.2.2.2.2.2.2.1, hLists.2.2.2.2.2.2.2.2.2.1, hLists.2.2.2.2.2.2.2.2.2.2.1,
      hLists.2.2.2.2.2.2.2.2.2.2.2.1, hLists.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro h' c' hq
    simp only [Assn.iSup_apply]
    refine ⟨hp, ?_⟩
    dsimp only [doSkelAuxSpec, x] at hq
    rw [hLx, hSkelB] at hq
    exact hq
