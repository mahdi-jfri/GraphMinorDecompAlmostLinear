/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHostRend
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Stage (e) Single-Batch Far-Cell Emitter Wrapper (`BandAlgoLetterHandleRunHostEmit1`)

One-call descriptor-reading wrapper `lhRunHostEmitOne` around `lcEmitFarCells`: reads a cell
batch's count `nc` at `pCellD + oNc`, its 6 consecutive CSR pointers `(pPF, pPO, pVF, pVO, pEF,
pEO)` starting at `pCellD + oPF`, and its face arrays `(pFA, pFB)` at `pRefD + 6..7`, then calls
`lcEmitFarCells` to append the kept far cells onto `(pCells, pCur)`. Reused for `farA`
(`oNc = 9, oPF = 29`) and `farR 0`/`farR 1` (`oNc = 4, oPF = 26`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input record for `lhRunHostEmitOne`. -/
structure LhRunHostEmitOneIn where
  cellD : List ℕ
  refD : List ℕ
  oNc : ℕ
  oPF : ℕ
  cells : List Cell
  fAs : List ℕ
  fBs : List ℕ
  side : List ℕ
  otn : List ℕ
  mpTab : List ℕ
  pref : List ℕ
  cnt0 : ℕ
  mOut : ℕ
  pCellD : ℕ
  pRefD : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pFA : ℕ
  pFB : ℕ
  pSide : ℕ
  pOtn : ℕ
  pMp : ℕ
  pCells : ℕ
  pCur : ℕ

/-- Emitted cells of `lhRunHostEmitOne`. -/
def LhRunHostEmitOneIn.emitted (x : LhRunHostEmitOneIn) : List Cell :=
  lhFarCells x.cells x.fAs x.fBs x.side x.otn (fun z => x.mpTab.getD z 0)

/-- Read cell CSR and face pointers from `pCellD`, `pRefD` and call `lcEmitFarCells` (1 call). -/
wram_def lhRunHostEmitOne (emitFarCellsP : ℕ)
    (pCellD, oNc, oPF, pRefD, pSide, pOtn, pMp, pCells, pCur) {
  nc := mem[pCellD + oNc]
  pPF := mem[pCellD + oPF]
  pPO := mem[pCellD + (oPF + 1)]
  pVF := mem[pCellD + (oPF + 2)]
  pVO := mem[pCellD + (oPF + 3)]
  pEF := mem[pCellD + (oPF + 4)]
  pEO := mem[pCellD + (oPF + 5)]
  pFA := mem[pRefD + 6]
  pFB := mem[pRefD + 7]
  cnt := emitFarCellsP(nc, pPF, pPO, pVF, pVO, pEF, pEO, pFA, pFB,
    pSide, pOtn, pMp, pCells, pCur)
  return cnt
}

/-- Linear cost of `lhRunHostEmitOne`. -/
def lhRunHostEmitOneCost (cells : List Cell) : ℕ :=
  lcEmitFarCellsCost cells + 160

/-- Read-only tables of `lhRunHostEmitOne`. -/
def LhRunHostEmitOneIn.roTabs (x : LhRunHostEmitOneIn) : Assn :=
  let ps := x.cells.map Cell.ports
  let vs := x.cells.map Cell.verts
  let es := x.cells.map Cell.edges
  Assn.list x.pCellD x.cellD * Assn.list x.pRefD x.refD *
  Assn.list x.pPF ps.flatten * Assn.list x.pPO (csrListOffs ps) *
  Assn.list x.pVF vs.flatten * Assn.list x.pVO (csrListOffs vs) *
  Assn.list x.pEF es.flatten * Assn.list x.pEO (csrListOffs es) *
  Assn.list x.pFA x.fAs * Assn.list x.pFB x.fBs *
  Assn.list x.pSide x.side * Assn.list x.pOtn x.otn * Assn.list x.pMp x.mpTab

/-- Preconditions for `lhRunHostEmitOne`. -/
def LhRunHostEmitOneIn.Ok (x : LhRunHostEmitOneIn) (w : ℕ) : Prop :=
  let nc := x.cells.length
  let ps := x.cells.map Cell.ports
  let vs := x.cells.map Cell.verts
  let es := x.cells.map Cell.edges
  x.oNc < x.cellD.length ∧ x.oPF + 6 ≤ x.cellD.length ∧ 8 ≤ x.refD.length ∧
  x.cellD.getD x.oNc 0 = nc ∧
  x.cellD.getD x.oPF 0 = x.pPF ∧ x.cellD.getD (x.oPF + 1) 0 = x.pPO ∧
  x.cellD.getD (x.oPF + 2) 0 = x.pVF ∧ x.cellD.getD (x.oPF + 3) 0 = x.pVO ∧
  x.cellD.getD (x.oPF + 4) 0 = x.pEF ∧ x.cellD.getD (x.oPF + 5) 0 = x.pEO ∧
  x.refD.getD 6 0 = x.pFA ∧ x.refD.getD 7 0 = x.pFB ∧
  x.fAs.length = nc ∧ x.fBs.length = nc ∧
  (∀ u ∈ x.fAs, u < x.side.length ∧ u < x.otn.length) ∧
  (∀ u ∈ x.fBs, u < x.side.length ∧ u < x.otn.length) ∧
  (∀ u ∈ x.otn, u < x.mpTab.length) ∧
  (x.emitted.flatMap Cell.encode).length ≤ x.mOut ∧
  x.cnt0 + nc < 2 ^ w ∧
  x.pCellD + x.cellD.length < 2 ^ w ∧ x.pRefD + x.refD.length < 2 ^ w ∧
  x.pPF + ps.flatten.length < 2 ^ w ∧ x.pPO + nc + 1 < 2 ^ w ∧
  x.pVF + vs.flatten.length < 2 ^ w ∧ x.pVO + nc + 1 < 2 ^ w ∧
  x.pEF + es.flatten.length < 2 ^ w ∧ x.pEO + nc + 1 < 2 ^ w ∧
  x.pFA + nc < 2 ^ w ∧ x.pFB + nc < 2 ^ w ∧
  x.pSide + x.side.length < 2 ^ w ∧ x.pOtn + x.otn.length < 2 ^ w ∧
  x.pMp + x.mpTab.length < 2 ^ w ∧
  x.pCells + x.pref.length + x.mOut < 2 ^ w ∧ x.pCur + 2 < 2 ^ w ∧ 8 < 2 ^ w

/-- Specification of `lhRunHostEmitOne`. -/
def lhRunHostEmitOneSpec (w : ℕ) : Spec LhRunHostEmitOneIn where
  pre := fun x args =>
    ⌜args = [x.pCellD, x.oNc, x.oPF, x.pRefD, x.pSide, x.pOtn, x.pMp, x.pCells, x.pCur] ∧
      x.Ok w⌝ *
    x.roTabs *
    Assn.list x.pCells (x.pref ++ List.replicate x.mOut 0) *
    Assn.list x.pCur [x.cnt0, x.pref.length]
  post := fun x args ret =>
    let emEnc := x.emitted.flatMap Cell.encode
    ⌜args = [x.pCellD, x.oNc, x.oPF, x.pRefD, x.pSide, x.pOtn, x.pMp, x.pCells, x.pCur] ∧
      ret = x.cnt0 + x.emitted.length⌝ *
    x.roTabs *
    Assn.list x.pCells (x.pref ++ emEnc ++ List.replicate (x.mOut - emEnc.length) 0) *
    Assn.list x.pCur [x.cnt0 + x.emitted.length, x.pref.length + emEnc.length]

end

private lemma getElem_of_getD {l : List ℕ} {i v : ℕ} (hi : i < l.length) (h : l.getD i 0 = v) :
    l[i]'hi = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private def emitFarDirectSpec (w : ℕ) : Spec LhRunHostEmitOneIn where
  pre := fun x args =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    ⌜args = [nc, x.pPF, x.pPO, x.pVF, x.pVO, x.pEF, x.pEO, x.pFA, x.pFB,
        x.pSide, x.pOtn, x.pMp, x.pCells, x.pCur] ∧
      x.fAs.length = nc ∧ x.fBs.length = nc ∧
      (∀ u ∈ x.fAs, u < x.side.length ∧ u < x.otn.length) ∧
      (∀ u ∈ x.fBs, u < x.side.length ∧ u < x.otn.length) ∧
      (∀ u ∈ x.otn, u < x.mpTab.length) ∧
      (x.emitted.flatMap Cell.encode).length ≤ x.mOut ∧
      x.cnt0 + nc < 2 ^ w ∧
      x.pPF + ps.flatten.length < 2 ^ w ∧ x.pPO + nc + 1 < 2 ^ w ∧
      x.pVF + vs.flatten.length < 2 ^ w ∧ x.pVO + nc + 1 < 2 ^ w ∧
      x.pEF + es.flatten.length < 2 ^ w ∧ x.pEO + nc + 1 < 2 ^ w ∧
      x.pFA + nc < 2 ^ w ∧ x.pFB + nc < 2 ^ w ∧
      x.pSide + x.side.length < 2 ^ w ∧ x.pOtn + x.otn.length < 2 ^ w ∧
      x.pMp + x.mpTab.length < 2 ^ w ∧
      x.pCells + x.pref.length + x.mOut < 2 ^ w ∧ x.pCur + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list x.pPF ps.flatten * Assn.list x.pPO (csrListOffs ps) *
    Assn.list x.pVF vs.flatten * Assn.list x.pVO (csrListOffs vs) *
    Assn.list x.pEF es.flatten * Assn.list x.pEO (csrListOffs es) *
    Assn.list x.pFA x.fAs * Assn.list x.pFB x.fBs *
    Assn.list x.pSide x.side * Assn.list x.pOtn x.otn * Assn.list x.pMp x.mpTab *
    Assn.list x.pCells (x.pref ++ List.replicate x.mOut 0) *
    Assn.list x.pCur [x.cnt0, x.pref.length]
  post := fun x args ret =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    let emEnc := x.emitted.flatMap Cell.encode
    ⌜args = [nc, x.pPF, x.pPO, x.pVF, x.pVO, x.pEF, x.pEO, x.pFA, x.pFB,
        x.pSide, x.pOtn, x.pMp, x.pCells, x.pCur] ∧
      ret = x.cnt0 + x.emitted.length⌝ *
    Assn.list x.pPF ps.flatten * Assn.list x.pPO (csrListOffs ps) *
    Assn.list x.pVF vs.flatten * Assn.list x.pVO (csrListOffs vs) *
    Assn.list x.pEF es.flatten * Assn.list x.pEO (csrListOffs es) *
    Assn.list x.pFA x.fAs * Assn.list x.pFB x.fBs *
    Assn.list x.pSide x.side * Assn.list x.pOtn x.otn * Assn.list x.pMp x.mpTab *
    Assn.list x.pCells (x.pref ++ emEnc ++ List.replicate (x.mOut - emEnc.length) 0) *
    Assn.list x.pCur [x.cnt0 + x.emitted.length, x.pref.length + emEnc.length]

private lemma emitFar_direct {w : ℕ} {p : Program} {emitFarCellsP : ℕ}
    (hEF : Meets w p emitFarCellsP ((lcEmitFarCellsSpec w).withCost fun x _ =>
      lcEmitFarCellsCost x.cells)) :
    Meets w p emitFarCellsP ((emitFarDirectSpec w).withCost fun x _ =>
      lcEmitFarCellsCost x.cells) := by
  refine Meets.weaken hEF ?_
  intro y args _ h c _ hpre
  refine ⟨{ cells := y.cells, padP := [], padV := [], padE := [],
            fAs := y.fAs, fBs := y.fBs, side := y.side, otn := y.otn, mpTab := y.mpTab,
            pref := y.pref, cnt0 := y.cnt0, mOut := y.mOut }, ?_, ?_⟩
  · dsimp only [Spec.withCost, emitFarDirectSpec, lcEmitFarCellsSpec,
      LhRunHostEmitOneIn.emitted] at hpre ⊢
    rw [mul_comm _ ($ _), Assn.credits_mul_apply] at hpre ⊢
    simp only [mul_assoc, List.append_nil] at hpre ⊢
    obtain ⟨hP, hh⟩ := Assn.pure_mul_apply.mp hpre
    refine (Assn.iSup_apply _ _ _).mpr ⟨y.pPF,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pPO,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pVF,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pVO,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pEF,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pEO,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pFA,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pFB,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pSide,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pOtn,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pMp,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pCells,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pCur, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    exact Assn.pure_mul_apply.mpr ⟨hP, hh⟩
  · intro v h' c' hpost
    dsimp only [Spec.withCost, lcEmitFarCellsSpec, emitFarDirectSpec,
      LhRunHostEmitOneIn.emitted] at hpre hpost ⊢
    rw [mul_comm _ ($ _), Assn.credits_mul_apply] at hpre
    simp only [mul_assoc] at hpre
    obtain ⟨⟨hargsY, _⟩, _⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨p1, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p2, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p3, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p4, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p5, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p6, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p7, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p8, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p9, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p10, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p11, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p12, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p13, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    simp only [mul_assoc, List.append_nil] at hpost
    obtain ⟨⟨hargs, hret⟩, hh⟩ := Assn.pure_mul_apply.mp hpost
    have hEq := hargs
    rw [hargsY] at hEq
    simp only [List.cons.injEq] at hEq
    rcases hEq with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
    refine Assn.le_mul_gc _ _ _ ?_
    simp only [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨⟨hargsY, hret⟩, hh⟩

private lemma emitOne_load_bounds {pC pR oNc oPF cL rL w : ℕ}
    (hoNc : oNc < cL) (hoPF : oPF + 6 ≤ cL) (hr8 : 8 ≤ rL)
    (hpC : pC + cL < 2 ^ w) (hpR : pR + rL < 2 ^ w) (hw8 : 8 < 2 ^ w) :
    2 < 2 ^ w ∧
    pC + oNc < 2 ^ w ∧
    pC + oPF < 2 ^ w ∧ pC + (oPF + 1) < 2 ^ w ∧ pC + (oPF + 2) < 2 ^ w ∧
    pC + (oPF + 3) < 2 ^ w ∧ pC + (oPF + 4) < 2 ^ w ∧ pC + (oPF + 5) < 2 ^ w ∧
    oPF + 1 < 2 ^ w ∧ oPF + 2 < 2 ^ w ∧ oPF + 3 < 2 ^ w ∧
    oPF + 4 < 2 ^ w ∧ oPF + 5 < 2 ^ w ∧
    pR + 6 < 2 ^ w ∧ pR + 7 < 2 ^ w := by
  wr_omega

attribute [local irreducible] lhFarCells

public section

/-- Verification of `lhRunHostEmitOne`. -/
theorem lhRunHostEmitOne_meets {w : ℕ} {p : Program} {fn emitFarCellsP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostEmitOne emitFarCellsP))
    (hEF : Meets w p emitFarCellsP ((lcEmitFarCellsSpec w).withCost fun x _ =>
      lcEmitFarCellsCost x.cells)) :
    Meets w p fn ((lhRunHostEmitOneSpec w).withCost fun x _ => lhRunHostEmitOneCost x.cells) := by
  have hEF' := emitFar_direct hEF
  clear hEF
  sep_enter x with hOk
  rcases hOk with ⟨hoNc, hoPF, hr8, hNc, hPF, hPO, hVF, hVO, hEFd, hEO, hFA, hFB,
    hfAL, hfBL, hfAB, hfBB, hotB, hmOut, hcntW, hpC, hpR,
    hpPF, hpPO, hpVF, hpVO, hpEF, hpEO, hpFA, hpFB, hpSi, hpOt, hpMp, hpCe, hpCu, hw8⟩
  obtain ⟨hw2, hpCNc, hpCPF, hpCPF1, hpCPF2, hpCPF3, hpCPF4, hpCPF5,
    ho1, ho2, ho3, ho4, ho5, hpR6, hpR7⟩ :=
    emitOne_load_bounds hoNc hoPF hr8 hpC hpR hw8
  have hNc' := getElem_of_getD hoNc hNc
  have hPF' := getElem_of_getD (by wr_omega) hPF
  have hPO' := getElem_of_getD (by wr_omega) hPO
  have hVF' := getElem_of_getD (by wr_omega) hVF
  have hVO' := getElem_of_getD (by wr_omega) hVO
  have hEFd' := getElem_of_getD (by wr_omega) hEFd
  have hEO' := getElem_of_getD (by wr_omega) hEO
  have hFA' := getElem_of_getD (by wr_omega) hFA
  have hFB' := getElem_of_getD (by wr_omega) hFB
  dsimp only [lhRunHostEmitOneCost, LhRunHostEmitOneIn.roTabs]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [hNc'] at hnc; rw [hPF'] at hpPF_1; rw [hPO'] at hpPO_1
  rw [hVF'] at hpVF_1; rw [hVO'] at hpVO_1; rw [hEFd'] at hpEF_1; rw [hEO'] at hpEO_1
  rw [hFA'] at hpFA_1; rw [hFB'] at hpFB_1
  subst nc pPF pPO pVF pVO pEF pEO pFA pFB
  sep_step from x
  dsimp only [lhRunHostEmitOneSpec, LhRunHostEmitOneIn.roTabs, Spec.withCost]
  sep_run

end

end MinorDecomp
