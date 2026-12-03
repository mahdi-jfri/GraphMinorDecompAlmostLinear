/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostEmit
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostEmit1
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Stage (e) Handle Host Cell Emitters (`BandAlgoLetterHandleRunHostEmit`)

Two compact procedures for Stage (e) cell emission:

1. `lhRunHostEmitFar3` (3 calls to `lhRunHostEmitOne`): appends `farACells`, `farRCells 0`, and
   `farRCells 1` onto `(pCells, pCur)`.
2. `lhRunHostEmitNearD` (1 call to `lcRunHostEmitNear`): reads the 11 sphere cell/trace fields
   from `pSpD` (`LhRunSpherePtrs.desc`) and calls `lcRunHostEmitNear` to compute `topNodes` and
   emit `nearCells`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunHostEmitFar3`: Three-Batch Far-Cell Emitter -/

/-- Input record for `lhRunHostEmitFar3`. -/
structure LhRunHostEmitFar3In where
  bA : LhRunHostEmitOneIn
  bRA : LhRunHostEmitOneIn
  bRB : LhRunHostEmitOneIn

/-- Emit `farA`, `farRA`, and `farRB` cells sequentially into `(pCells, pCur)` (3 calls). -/
wram_def lhRunHostEmitFar3 (emitOneP : ℕ)
    (pCropD, pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD,
     pSideA, pOtnA, pMpA, pSideRA, pOtnRA, pMpRA, pSideRB, pOtnRB, pMpRB,
     pCells, pCur) {
  d1 := emitOneP(pCropD, 9, 29, pRfAD, pSideA, pOtnA, pMpA, pCells, pCur)
  d2 := emitOneP(pRcAD, 4, 26, pRfRAD, pSideRA, pOtnRA, pMpRA, pCells, pCur)
  d3 := emitOneP(pRcBD, 4, 26, pRfRBD, pSideRB, pOtnRB, pMpRB, pCells, pCur)
  return d3
}

/-- Linear cost of `lhRunHostEmitFar3`. -/
def lhRunHostEmitFar3Cost (x : LhRunHostEmitFar3In) : ℕ :=
  lhRunHostEmitOneCost x.bA.cells + lhRunHostEmitOneCost x.bRA.cells +
    lhRunHostEmitOneCost x.bRB.cells + 80

/-- Read-only tables of `lhRunHostEmitFar3`. -/
def LhRunHostEmitFar3In.roTabs (x : LhRunHostEmitFar3In) : Assn :=
  x.bA.roTabs * x.bRA.roTabs * x.bRB.roTabs

/-- Combined emitted cells `farACells ++ farRCells 0 ++ farRCells 1`. -/
def LhRunHostEmitFar3In.emitted (x : LhRunHostEmitFar3In) : List Cell :=
  x.bA.emitted ++ x.bRA.emitted ++ x.bRB.emitted

/-- Preconditions for `lhRunHostEmitFar3`. -/
def LhRunHostEmitFar3In.Ok (x : LhRunHostEmitFar3In) (w : ℕ) : Prop :=
  let encA := x.bA.emitted.flatMap Cell.encode
  let encRA := x.bRA.emitted.flatMap Cell.encode
  x.bA.Ok w ∧ x.bRA.Ok w ∧ x.bRB.Ok w ∧
  x.bA.oNc = 9 ∧ x.bA.oPF = 29 ∧
  x.bRA.oNc = 4 ∧ x.bRA.oPF = 26 ∧
  x.bRB.oNc = 4 ∧ x.bRB.oPF = 26 ∧
  x.bRA.pCells = x.bA.pCells ∧ x.bRA.pCur = x.bA.pCur ∧
  x.bRB.pCells = x.bA.pCells ∧ x.bRB.pCur = x.bA.pCur ∧
  x.bRA.pref = x.bA.pref ++ encA ∧
  x.bRA.cnt0 = x.bA.cnt0 + x.bA.emitted.length ∧
  x.bRA.mOut = x.bA.mOut - encA.length ∧
  x.bRB.pref = x.bRA.pref ++ encRA ∧
  x.bRB.cnt0 = x.bRA.cnt0 + x.bRA.emitted.length ∧
  x.bRB.mOut = x.bRA.mOut - encRA.length

/-- Specification of `lhRunHostEmitFar3`. -/
def lhRunHostEmitFar3Spec (w : ℕ) : Spec LhRunHostEmitFar3In where
  pre := fun x args =>
    ⌜args = [x.bA.pCellD, x.bRA.pCellD, x.bRB.pCellD,
        x.bA.pRefD, x.bRA.pRefD, x.bRB.pRefD,
        x.bA.pSide, x.bA.pOtn, x.bA.pMp,
        x.bRA.pSide, x.bRA.pOtn, x.bRA.pMp,
        x.bRB.pSide, x.bRB.pOtn, x.bRB.pMp,
        x.bA.pCells, x.bA.pCur] ∧ x.Ok w⌝ *
    x.roTabs *
    Assn.list x.bA.pCells (x.bA.pref ++ List.replicate x.bA.mOut 0) *
    Assn.list x.bA.pCur [x.bA.cnt0, x.bA.pref.length]
  post := fun x args ret =>
    let emEnc := x.emitted.flatMap Cell.encode
    ⌜args = [x.bA.pCellD, x.bRA.pCellD, x.bRB.pCellD,
        x.bA.pRefD, x.bRA.pRefD, x.bRB.pRefD,
        x.bA.pSide, x.bA.pOtn, x.bA.pMp,
        x.bRA.pSide, x.bRA.pOtn, x.bRA.pMp,
        x.bRB.pSide, x.bRB.pOtn, x.bRB.pMp,
        x.bA.pCells, x.bA.pCur] ∧
      ret = x.bA.cnt0 + x.emitted.length⌝ *
    x.roTabs *
    Assn.list x.bA.pCells (x.bA.pref ++ emEnc ++ List.replicate (x.bA.mOut - emEnc.length) 0) *
    Assn.list x.bA.pCur [x.bA.cnt0 + x.emitted.length, x.bA.pref.length + emEnc.length]

/-! ## 2. `lhRunHostEmitNearD`: Descriptor-Reading Wrapper around `lcRunHostEmitNear` -/

/-- Input record for `lhRunHostEmitNearD`. -/
structure LhRunHostEmitNearDIn where
  near : LcRunHostEmitNearIn
  spD : List ℕ
  pSpD : ℕ
  pSphLb : ℕ
  pGamTop : ℕ
  pSphPF : ℕ
  pSphPO : ℕ
  pSphVF : ℕ
  pSphVO : ℕ
  pSphEF : ℕ
  pSphEO : ℕ
  pSphFA : ℕ
  pSideN : ℕ
  pOtnN : ℕ
  pMpN : ℕ
  pTop : ℕ
  pSphFB : ℕ
  pCur : ℕ
  pCells : ℕ

/-- Read the 11 sphere cell/trace fields from `pSpD` and call `lcRunHostEmitNear` (1 call). -/
wram_def lhRunHostEmitNearD (emitNearP : ℕ)
    (pSpD, pSideN, pOtnN, pMpN, pTop, pSphFB, pCur, pCells) {
  nSphC := mem[pSpD + 15]
  gamLen := mem[pSpD + 19]
  pSphLb := mem[pSpD + 38]
  pSphPF := mem[pSpD + 43]
  pSphPO := mem[pSpD + 44]
  pSphVF := mem[pSpD + 45]
  pSphVO := mem[pSpD + 46]
  pSphEF := mem[pSpD + 47]
  pSphEO := mem[pSpD + 48]
  pSphFA := mem[pSpD + 49]
  pGamTop := mem[pSpD + 64]
  d := emitNearP(pSphLb, pGamTop, gamLen, nSphC,
    pSphPF, pSphPO, pSphVF, pSphVO, pSphEF, pSphEO,
    pSphFA, pSideN, pOtnN, pMpN, pTop, pSphFB, pCur, pCells)
  return 0
}

/-- Linear cost of `lhRunHostEmitNearD`. -/
def lhRunHostEmitNearDCost (x : LhRunHostEmitNearDIn) : ℕ :=
  lcRunHostEmitNearCost x.near + 200

/-- Read-only sphere/near tables excluding `pMpN` (for clean splitting in `lhRunHostDoEmit`). -/
def LhRunHostEmitNearDIn.roBase (x : LhRunHostEmitNearDIn) : Assn :=
  let sps := x.near.sphCells.map Cell.ports
  let svs := x.near.sphCells.map Cell.verts
  let ses := x.near.sphCells.map Cell.edges
  Assn.list x.pSphLb (tab x.near.A_sph.F x.near.A_sph.labN) *
  Assn.list x.pGamTop (x.near.Γ_top.map Fin.val) *
  Assn.list x.pSphPF sps.flatten * Assn.list x.pSphPO (csrListOffs sps) *
  Assn.list x.pSphVF svs.flatten * Assn.list x.pSphVO (csrListOffs svs) *
  Assn.list x.pSphEF ses.flatten * Assn.list x.pSphEO (csrListOffs ses) *
  Assn.list x.pSphFA x.near.sphFA * Assn.list x.pSideN x.near.sideN *
  Assn.list x.pOtnN x.near.otnN

/-- All read-only tables of `lhRunHostEmitNearD` (excluding `pSpD`). -/
def LhRunHostEmitNearDIn.roTabs (x : LhRunHostEmitNearDIn) : Assn :=
  x.roBase * Assn.list x.pMpN x.near.mpN

/-- Preconditions for `lhRunHostEmitNearD`. -/
structure LhRunHostEmitNearDIn.Ok (x : LhRunHostEmitNearDIn) (w : ℕ) : Prop where
  hSpDL : 65 ≤ x.spD.length
  hSp15 : x.spD.getD 15 0 = x.near.sphCells.length
  hSp19 : x.spD.getD 19 0 = x.near.Γ_top.length
  hSp38 : x.spD.getD 38 0 = x.pSphLb
  hSp43 : x.spD.getD 43 0 = x.pSphPF
  hSp44 : x.spD.getD 44 0 = x.pSphPO
  hSp45 : x.spD.getD 45 0 = x.pSphVF
  hSp46 : x.spD.getD 46 0 = x.pSphVO
  hSp47 : x.spD.getD 47 0 = x.pSphEF
  hSp48 : x.spD.getD 48 0 = x.pSphEO
  hSp49 : x.spD.getD 49 0 = x.pSphFA
  hSp64 : x.spD.getD 64 0 = x.pGamTop
  hsfaL : x.near.sphFA.length = x.near.sphCells.length
  hsfaB : ∀ u ∈ x.near.sphFA, u < x.near.sideN.length ∧ u < x.near.otnN.length
  hotnB : ∀ u ∈ x.near.otnN, u < x.near.mpN.length
  hemC : (x.near.emN.flatMap Cell.encode).length ≤ x.near.capCells
  hncW : x.near.sphCells.length < 2 ^ w
  hpSpD : x.pSpD + x.spD.length < 2 ^ w
  hpSLb : x.pSphLb + x.near.A_sph.F < 2 ^ w
  hpGT : x.pGamTop + x.near.Γ_top.length < 2 ^ w
  hpSPF : x.pSphPF + (x.near.sphCells.map Cell.ports).flatten.length < 2 ^ w
  hpSPO : x.pSphPO + x.near.sphCells.length + 1 < 2 ^ w
  hpSVF : x.pSphVF + (x.near.sphCells.map Cell.verts).flatten.length < 2 ^ w
  hpSVO : x.pSphVO + x.near.sphCells.length + 1 < 2 ^ w
  hpSEF : x.pSphEF + (x.near.sphCells.map Cell.edges).flatten.length < 2 ^ w
  hpSEO : x.pSphEO + x.near.sphCells.length + 1 < 2 ^ w
  hpSFA : x.pSphFA + x.near.sphCells.length < 2 ^ w
  hpSN : x.pSideN + x.near.sideN.length < 2 ^ w
  hpON : x.pOtnN + x.near.otnN.length < 2 ^ w
  hpMN : x.pMpN + x.near.mpN.length < 2 ^ w
  hpTop : x.pTop + x.near.Γ_top.length < 2 ^ w
  hpSFB : x.pSphFB + x.near.sphCells.length < 2 ^ w
  hpCur : x.pCur + 2 < 2 ^ w
  hpCells : x.pCells + x.near.capCells < 2 ^ w
  hw65 : 65 < 2 ^ w

/-- Specification of `lhRunHostEmitNearD`. -/
def lhRunHostEmitNearDSpec (w : ℕ) : Spec LhRunHostEmitNearDIn where
  pre := fun x args =>
    ⌜args = [x.pSpD, x.pSideN, x.pOtnN, x.pMpN, x.pTop, x.pSphFB, x.pCur, x.pCells] ∧
      x.Ok w⌝ *
    Assn.list x.pSpD x.spD * x.roTabs *
    Assn.free x.pTop x.near.Γ_top.length *
    Assn.free x.pSphFB x.near.sphCells.length *
    Assn.free x.pCur 2 *
    Assn.free x.pCells x.near.capCells
  post := fun x args ret =>
    let emEnc := x.near.emN.flatMap Cell.encode
    ⌜args = [x.pSpD, x.pSideN, x.pOtnN, x.pMpN, x.pTop, x.pSphFB, x.pCur, x.pCells] ∧
      ret = 0⌝ *
    Assn.list x.pSpD x.spD * x.roTabs *
    Assn.list x.pTop x.near.topNodes *
    Assn.block x.pSphFB x.near.sphCells.length *
    Assn.list x.pCur [x.near.emN.length, emEnc.length] *
    Assn.list x.pCells (emEnc ++ List.replicate (x.near.capCells - emEnc.length) 0)

end

/-! ## 3. Proofs -/

attribute [local irreducible] LhRunHostEmitOneIn.Ok LhRunHostEmitOneIn.roTabs
  LhRunHostEmitFar3In.Ok LhRunHostEmitNearDIn.roBase LhRunHostEmitNearDIn.roTabs

set_option maxHeartbeats 400000 in
/-- Correctness and linear cost of `lhRunHostEmitFar3`. -/
public theorem lhRunHostEmitFar3_meets {w : ℕ} {p : Program} {fn emitOneP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostEmitFar3 emitOneP))
    (hE1 : Meets w p emitOneP ((lhRunHostEmitOneSpec w).withCost fun x _ =>
      lhRunHostEmitOneCost x.cells)) :
    Meets w p fn ((lhRunHostEmitFar3Spec w).withCost fun x _ => lhRunHostEmitFar3Cost x) := by
  sep_enter x with hOk
  have hOk' := hOk
  rw [LhRunHostEmitFar3In.Ok] at hOk'
  rcases hOk' with ⟨hOkA, hOkRA, hOkRB, hAoNc, hAoPF, hRAoNc, hRAoPF, hRBoNc, hRBoPF,
    hRApC, hRApCur, hRBpC, hRBpCur, hRApref, hRAcnt, hRAm, hRBpref, hRBcnt, hRBm⟩
  dsimp only [LhRunHostEmitFar3In.roTabs, LhRunHostEmitFar3In.emitted, lhRunHostEmitFar3Cost] at *
  have hw29 : 29 < 2 ^ w := by
    have hA := hOkA; rw [LhRunHostEmitOneIn.Ok] at hA
    have : x.bA.oPF + 6 ≤ x.bA.cellD.length := hA.2.1
    have : x.bA.pCellD + x.bA.cellD.length < 2 ^ w := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    wr_omega
  have hL1 : x.bA.pref.length + (x.bA.emitted.flatMap Cell.encode).length = x.bRA.pref.length := by
    rw [hRApref, List.length_append]
  have hL2 : x.bRA.pref.length + (x.bRA.emitted.flatMap Cell.encode).length = x.bRB.pref.length := by
    rw [hRBpref, List.length_append]
  have hApp : x.bRB.pref ++ x.bRB.emitted.flatMap Cell.encode =
      x.bA.pref ++ (x.bA.emitted ++ x.bRA.emitted ++ x.bRB.emitted).flatMap Cell.encode := by
    rw [hRBpref, hRApref]; simp [List.flatMap_append, List.append_assoc]
  have hMSub : x.bRB.mOut - (x.bRB.emitted.flatMap Cell.encode).length =
      x.bA.mOut - ((x.bA.emitted ++ x.bRA.emitted ++ x.bRB.emitted).flatMap Cell.encode).length := by
    rw [hRBm, hRAm]; simp [List.flatMap_append]; wr_omega
  have hCnt : x.bRB.cnt0 + x.bRB.emitted.length =
      x.bA.cnt0 + (x.bA.emitted ++ x.bRA.emitted ++ x.bRB.emitted).length := by
    rw [hRBcnt, hRAcnt]; simp; wr_omega
  have hLen : x.bRB.pref.length + (x.bRB.emitted.flatMap Cell.encode).length =
      x.bA.pref.length +
      ((x.bA.emitted ++ x.bRA.emitted ++ x.bRB.emitted).flatMap Cell.encode).length := by
    rw [hRBpref, hRApref]; simp [List.flatMap_append]; wr_omega
  sep_step from x.bA
  rw [← hRApref, ← hRAcnt, ← hRAm, hL1, ← hRApC, ← hRApCur]
  sep_step from x.bRA
  rw [← hRBpref, ← hRBcnt, ← hRBm, hL2, hRApC, hRApCur, ← hRBpC, ← hRBpCur]
  sep_step from x.bRB
  rw [hRBpC, hRBpCur, hApp, hMSub, hCnt, hLen]
  dsimp only [lhRunHostEmitFar3Spec, LhRunHostEmitFar3In.roTabs, LhRunHostEmitFar3In.emitted]
  sep_run

private lemma getElem_of_getD {l : List ℕ} {i v : ℕ} (hi : i < l.length) (h : l.getD i 0 = v) :
    l[i]'hi = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private def emitNearDirectSpec (w : ℕ) : Spec LhRunHostEmitNearDIn where
  pre := fun x args =>
    ⌜args = [x.pSphLb, x.pGamTop, x.near.Γ_top.length, x.near.sphCells.length,
        x.pSphPF, x.pSphPO, x.pSphVF, x.pSphVO, x.pSphEF, x.pSphEO,
        x.pSphFA, x.pSideN, x.pOtnN, x.pMpN, x.pTop, x.pSphFB, x.pCur, x.pCells] ∧ x.Ok w⌝ *
    x.roTabs *
    Assn.free x.pTop x.near.Γ_top.length *
    Assn.free x.pSphFB x.near.sphCells.length *
    Assn.free x.pCur 2 *
    Assn.free x.pCells x.near.capCells
  post := fun x args ret =>
    let emEnc := x.near.emN.flatMap Cell.encode
    ⌜args = [x.pSphLb, x.pGamTop, x.near.Γ_top.length, x.near.sphCells.length,
        x.pSphPF, x.pSphPO, x.pSphVF, x.pSphVO, x.pSphEF, x.pSphEO,
        x.pSphFA, x.pSideN, x.pOtnN, x.pMpN, x.pTop, x.pSphFB, x.pCur, x.pCells] ∧ ret = 0⌝ *
    x.roTabs *
    Assn.list x.pTop x.near.topNodes *
    Assn.block x.pSphFB x.near.sphCells.length *
    Assn.list x.pCur [x.near.emN.length, emEnc.length] *
    Assn.list x.pCells (emEnc ++ List.replicate (x.near.capCells - emEnc.length) 0)

private lemma emitNear_direct {w : ℕ} {p : Program} {emitNearP : ℕ}
    (hN : Meets w p emitNearP ((lcRunHostEmitNearSpec w).withCost fun y _ =>
      lcRunHostEmitNearCost y)) :
    Meets w p emitNearP ((emitNearDirectSpec w).withCost fun x _ =>
      lcRunHostEmitNearCost x.near) := by
  refine Meets.weaken hN ?_
  intro x args _ h c _ hpre
  refine ⟨x.near, ?_, ?_⟩
  · dsimp only [Spec.withCost, emitNearDirectSpec, lcRunHostEmitNearSpec] at hpre ⊢
    rw [mul_comm _ ($ _), Assn.credits_mul_apply] at hpre ⊢
    simp only [mul_assoc] at hpre ⊢
    obtain ⟨⟨hargs, hOk⟩, hmem⟩ := Assn.pure_mul_apply.mp hpre
    refine (Assn.iSup_apply _ _ _).mpr ⟨x.pSphLb,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pGamTop,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pSphPF,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pSphPO,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pSphVF,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pSphVO,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pSphEF,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pSphEO,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pSphFA,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pSideN,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pOtnN,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pMpN,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pTop,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pSphFB,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pCur,
      (Assn.iSup_apply _ _ _).mpr ⟨x.pCells, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    apply Assn.pure_mul_apply.mpr
    refine ⟨⟨hargs, hOk.hsfaL, hOk.hsfaB, hOk.hotnB, hOk.hemC, hOk.hncW,
      hOk.hpSLb, hOk.hpGT, hOk.hpSPF, hOk.hpSPO, hOk.hpSVF, hOk.hpSVO,
      hOk.hpSEF, hOk.hpSEO, hOk.hpSFA, hOk.hpSN, hOk.hpON, hOk.hpMN,
      hOk.hpTop, hOk.hpSFB, hOk.hpCur, hOk.hpCells, by have := hOk.hw65; wr_omega⟩, ?_⟩
    rw [LhRunHostEmitNearDIn.roTabs, LhRunHostEmitNearDIn.roBase] at hmem
    simp only [mul_assoc] at hmem
    exact hmem
  · intro v h' c' hpost
    dsimp only [Spec.withCost, lcRunHostEmitNearSpec, emitNearDirectSpec] at hpre hpost ⊢
    rw [mul_comm _ ($ _), Assn.credits_mul_apply] at hpre
    simp only [mul_assoc] at hpre
    obtain ⟨⟨hargsX, _⟩, _⟩ := Assn.pure_mul_apply.mp hpre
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
    obtain ⟨p14, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p15, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p16, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    simp only [mul_assoc] at hpost
    obtain ⟨⟨hargsP, hv⟩, hmem⟩ := Assn.pure_mul_apply.mp hpost
    have heq : [p1, p2, x.near.Γ_top.length, x.near.sphCells.length,
        p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16] =
        [x.pSphLb, x.pGamTop, x.near.Γ_top.length, x.near.sphCells.length,
        x.pSphPF, x.pSphPO, x.pSphVF, x.pSphVO, x.pSphEF, x.pSphEO,
        x.pSphFA, x.pSideN, x.pOtnN, x.pMpN, x.pTop, x.pSphFB, x.pCur, x.pCells] :=
      hargsP.symm.trans hargsX
    simp only [List.cons.injEq, and_true, true_and] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [LhRunHostEmitNearDIn.roTabs, LhRunHostEmitNearDIn.roBase]
    apply Assn.le_mul_gc
    simp only [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨⟨hargsX, hv⟩, hmem⟩

set_option maxHeartbeats 400000 in
/-- Correctness and linear cost of `lhRunHostEmitNearD`. -/
public theorem lhRunHostEmitNearD_meets {w : ℕ} {p : Program} {fn emitNearP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostEmitNearD emitNearP))
    (hN : Meets w p emitNearP ((lcRunHostEmitNearSpec w).withCost fun y _ =>
      lcRunHostEmitNearCost y)) :
    Meets w p fn ((lhRunHostEmitNearDSpec w).withCost fun x _ => lhRunHostEmitNearDCost x) := by
  have hND := emitNear_direct hN
  sep_enter x with hOk
  have hSpDL := hOk.hSpDL; have hpSpD := hOk.hpSpD; have hw65 := hOk.hw65
  dsimp only [lhRunHostEmitNearDCost] at *
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [getElem_of_getD (by wr_omega) hOk.hSp15] at hnSphC; subst hnSphC
  rw [getElem_of_getD (by wr_omega) hOk.hSp19] at hgamLen; subst hgamLen
  rw [getElem_of_getD (by wr_omega) hOk.hSp38] at hpSphLb; subst hpSphLb
  rw [getElem_of_getD (by wr_omega) hOk.hSp43] at hpSphPF; subst hpSphPF
  rw [getElem_of_getD (by wr_omega) hOk.hSp44] at hpSphPO; subst hpSphPO
  rw [getElem_of_getD (by wr_omega) hOk.hSp45] at hpSphVF; subst hpSphVF
  rw [getElem_of_getD (by wr_omega) hOk.hSp46] at hpSphVO; subst hpSphVO
  rw [getElem_of_getD (by wr_omega) hOk.hSp47] at hpSphEF; subst hpSphEF
  rw [getElem_of_getD (by wr_omega) hOk.hSp48] at hpSphEO; subst hpSphEO
  rw [getElem_of_getD (by wr_omega) hOk.hSp49] at hpSphFA; subst hpSphFA
  rw [getElem_of_getD (by wr_omega) hOk.hSp64] at hpGamTop; subst hpGamTop
  sep_step from x
  sep_run

end MinorDecomp
