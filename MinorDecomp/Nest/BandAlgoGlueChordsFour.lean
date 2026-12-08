/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsSteps
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Glue Procedures for Chord Pieces: Running the Four Chord Pieces

Two small descriptor-unpacked 2-call helpers for `lcBuildChordPieces`:

1. `lcRunTwoPiecesA` / `lcRunTwoPiecesA_meets`: unpacks `Ωc`, `pathW1`, `pathW2` pointers from
   `pBanks` and `pPaths` and runs `lcRunOnePiece` on `W1` and `W2` (on `M_A`).
2. `lcRunTwoPiecesR` / `lcRunTwoPiecesR_meets`: unpacks `Λ`, `railA`, `railB.reverse` pointers
   from `pBanks` and `pRails` and runs `lcRunOnePiece` on `S1` and `S2` (on `M_R`).
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest

/-! ## 1. `lcRunTwoPiecesA` -/

@[expose] public section

/-- Input of `lcRunTwoPiecesA`: the two chord pieces `W1` and `W2` on `M_A` with boundary `Ωc`. -/
structure TwoPiecesAInput where
  banks : CrossBanksInput
  paths : CrossChordPathsInput
  isNodeA : List ℕ
  edgeCellA : List ℕ
  chordTabA : List ℕ
  rTankW1 : ℕ
  rTankW2 : ℕ

/-- Derived `(Ωc, fa, pathW1, pathW2, inW1, inW2)` for `lcRunTwoPiecesA`. -/
def twoPiecesADerived (x : TwoPiecesAInput) :=
  let L_Ω := x.banks.Ω_g.rotate (x.banks.Ω_g.idxOf x.banks.x0)
  let a0 := L_Ω.idxOf x.banks.x1
  let b0 := L_Ω.idxOf x.banks.y1
  let Xb := [x.banks.x1] ++ x.banks.inX ++ [x.banks.xR]
  let Yb := [x.banks.y1] ++ x.banks.inY.reverse ++ [x.banks.yR]
  let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
  let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
  let Ωc := Xb ++ inG1 ++ Yb ++ inG2
  let faF := x.banks.M_A.faceStep^[x.banks.Ω_g.idxOf x.banks.x1]
    ⟨x.banks.hole_out, x.banks.hHole⟩
  let rMask := markListMask x.paths.nG x.paths.Ci.verts
  let axA := lastIdxInMask rMask x.paths.radXa.verts
  let ayA := lastIdxInMask rMask x.paths.radYa.verts
  let axB := lastIdxInMask rMask x.paths.radXb.verts
  let ayB := lastIdxInMask rMask x.paths.radYb.verts
  let fXA := bandCutDet x.paths.radXa x.paths.omMask
  let fYA := bandCutDet x.paths.radYa x.paths.omMask
  let fXB := bandCutDet x.paths.radXb x.paths.omMask
  let fYB := bandCutDet x.paths.radYb x.paths.omMask
  let uA := x.paths.radXa.verts.getD axA 0
  let vA := x.paths.radYa.verts.getD ayA 0
  let uB := x.paths.radXb.verts.getD axB 0
  let vB := x.paths.radYb.verts.getD ayB 0
  let arcG := lcCycleArcAvoiding x.paths.Ci uB vA [uA, vB]
  let arcW := lcCycleArcAvoiding x.paths.Ci vB uA [uB, vA]
  let pathW1 := lcChordPathDet x.paths.radYa ayA fYA arcG x.paths.radXb axB fXB
  let pathW2 := lcChordPathDet x.paths.radXa axA fXA arcW x.paths.radYb ayB fYB
  let inW1 : TracePeelChordInput :=
    ⟨pathW1, x.isNodeA, x.edgeCellA, x.chordTabA, x.banks.M_A, faF.1, faF.2, Ωc,
      x.banks.xR, 0, x.rTankW1⟩
  let inW2 : TracePeelChordInput :=
    ⟨pathW2, x.isNodeA, x.edgeCellA, x.chordTabA, x.banks.M_A, faF.1, faF.2, Ωc,
      x.banks.x1, 1, x.rTankW2⟩
  (Ωc, faF.1, pathW1, pathW2, inW1, inW2)

/-- Run `lcRunOnePiece` on `W1` and `W2` using `pBanks`, `pPaths`, and `pMapA`. -/
wram_def lcRunTwoPiecesA (runOnePiece : ℕ) (pBanks, pPaths, pMapA, pW1, pW2, fa, eW1) {
  lenOmG := mem[pBanks + 1]
  x1 := mem[pBanks + 3]
  xR := mem[pBanks + 4]
  pOmC := mem[pBanks + 21]
  pW1V := mem[pPaths + 22]
  pW1E := mem[pPaths + 23]
  pW2V := mem[pPaths + 24]
  pW2E := mem[pPaths + 25]
  pPLen := mem[pPaths + 26]
  eW2 := mem[pPLen + 1]
  g0 := runOnePiece(pW1V, eW1 + 1, pW1E, pMapA, fa, pOmC, lenOmG, xR, 0, pW1)
  g2 := runOnePiece(pW2V, eW2 + 1, pW2E, pMapA, fa, pOmC, lenOmG, x1, 1, pW2)
  return 0
}

/-- Specification of `lcRunTwoPiecesA`: pointer bundles live in the spec index. -/
def lcRunTwoPiecesASpec (w : ℕ) :
    Spec (TwoPiecesAInput × BanksBufPtrs × PathsBufPtrs × MapDescPtrs × PieceBufPtrs × PieceBufPtrs) where
  pre := fun ⟨x, bp, pp, mA, bW1, bW2⟩ args =>
    ⨆ (pBanks : ℕ) (pPaths : ℕ) (pMapA : ℕ) (pW1 : ℕ) (pW2 : ℕ),
      let d := twoPiecesADerived x
      let Ωc := d.1
      let fa := d.2.1
      let pathW1 := d.2.2.1
      let pathW2 := d.2.2.2.1
      let inW1 := d.2.2.2.2.1
      let inW2 := d.2.2.2.2.2
      let L_Ω := x.banks.Ω_g.rotate (x.banks.Ω_g.idxOf x.banks.x0)
      let a0 := L_Ω.idxOf x.banks.x1
      let b0 := L_Ω.idxOf x.banks.y1
      ⌜args = [pBanks, pPaths, pMapA, pW1, pW2, fa, pathW1.edges.length] ∧
        a0 + (x.banks.inX.length + 2) ≤ b0 ∧ b0 + (x.banks.inY.length + 2) ≤ x.banks.Ω_g.length ∧
        lcPieceBufValid w inW1 pW1 bW1 ∧ lcPieceBufValid w inW2 pW2 bW2 ∧
        pBanks + 24 < 2 ^ w ∧ pPaths + 27 < 2 ^ w ∧ pMapA + 8 < 2 ^ w ∧
        bp.pOmC + x.banks.Ω_g.length < 2 ^ w ∧
        pp.pW1V + pathW1.verts.length < 2 ^ w ∧ pp.pW1E + pathW1.edges.length < 2 ^ w ∧
        pp.pW2V + pathW2.verts.length < 2 ^ w ∧ pp.pW2E + pathW2.edges.length < 2 ^ w ∧
        pp.pPLen + 2 < 2 ^ w ∧
        mA.pIN + x.isNodeA.length < 2 ^ w ∧ mA.pEC + x.edgeCellA.length < 2 ^ w ∧
        mA.pCh + x.chordTabA.length < 2 ^ w ∧ mA.pT0 + x.banks.M_A.F < 2 ^ w ∧
        mA.pT1 + x.banks.M_A.F < 2 ^ w ∧ mA.pT2 + x.banks.M_A.F < 2 ^ w ∧
        mA.pLb + x.banks.M_A.F < 2 ^ w ∧ 27 < 2 ^ w⌝ *
      Assn.list pBanks (banksDescList x.banks bp) *
      Assn.list pPaths (pathsDescList x.paths pp) *
      Assn.list pMapA [mA.pIN, mA.pEC, mA.pCh, mA.pT0, mA.pT1, mA.pT2, mA.pLb, x.banks.M_A.F] *
      Assn.list bp.pOmC Ωc *
      Assn.list pp.pW1V pathW1.verts * Assn.list pp.pW1E pathW1.edges *
      Assn.list pp.pW2V pathW2.verts * Assn.list pp.pW2E pathW2.edges *
      Assn.list pp.pPLen [pathW1.edges.length, pathW2.edges.length] *
      Assn.list mA.pIN x.isNodeA * Assn.list mA.pEC x.edgeCellA * Assn.list mA.pCh x.chordTabA *
      Assn.list mA.pT0 (mapT0Table x.banks.M_A.toMap) * Assn.list mA.pT1 (mapT1Table x.banks.M_A.toMap) *
      Assn.list mA.pT2 (mapT2Table x.banks.M_A.toMap) * Assn.list mA.pLb (nodeMapLabEnc x.banks.M_A) *
      lcPieceBufOwnPre inW1 pW1 bW1 * lcPieceBufOwnPre inW2 pW2 bW2
  post := fun ⟨x, bp, pp, mA, bW1, bW2⟩ args ret =>
    ⨆ (pBanks : ℕ) (pPaths : ℕ) (pMapA : ℕ) (pW1 : ℕ) (pW2 : ℕ),
      let d := twoPiecesADerived x
      let Ωc := d.1
      let fa := d.2.1
      let pathW1 := d.2.2.1
      let pathW2 := d.2.2.2.1
      let inW1 := d.2.2.2.2.1
      let inW2 := d.2.2.2.2.2
      ⌜args = [pBanks, pPaths, pMapA, pW1, pW2, fa, pathW1.edges.length] ∧ ret = 0⌝ *
      Assn.list pBanks (banksDescList x.banks bp) *
      Assn.list pPaths (pathsDescList x.paths pp) *
      Assn.list pMapA [mA.pIN, mA.pEC, mA.pCh, mA.pT0, mA.pT1, mA.pT2, mA.pLb, x.banks.M_A.F] *
      Assn.list bp.pOmC Ωc *
      Assn.list pp.pW1V pathW1.verts * Assn.list pp.pW1E pathW1.edges *
      Assn.list pp.pW2V pathW2.verts * Assn.list pp.pW2E pathW2.edges *
      Assn.list pp.pPLen [pathW1.edges.length, pathW2.edges.length] *
      Assn.list mA.pIN x.isNodeA * Assn.list mA.pEC x.edgeCellA * Assn.list mA.pCh x.chordTabA *
      Assn.list mA.pT0 (mapT0Table x.banks.M_A.toMap) * Assn.list mA.pT1 (mapT1Table x.banks.M_A.toMap) *
      Assn.list mA.pT2 (mapT2Table x.banks.M_A.toMap) * Assn.list mA.pLb (nodeMapLabEnc x.banks.M_A) *
      lcPieceBufOwnPost inW1 pW1 bW1 * lcPieceBufOwnPost inW2 pW2 bW2

/-- Cost of `lcRunTwoPiecesA`. -/
def lcRunTwoPiecesACost (x : TwoPiecesAInput) : ℕ :=
  let d := twoPiecesADerived x
  lcRunOnePieceCost d.2.2.2.2.1 + lcRunOnePieceCost d.2.2.2.2.2 + 160

/-! ## 2. `lcRunTwoPiecesR` -/

/-- Input of `lcRunTwoPiecesR`: the two chord pieces `S1` and `S2` on `M_R` with boundary `Λ`. -/
structure TwoPiecesRInput where
  banks : CrossBanksInput
  railA : Path
  railB : Path
  M_R : NodeMap
  f_rect : ℕ
  hfRect : f_rect < M_R.F
  isNodeR : List ℕ
  edgeCellR : List ℕ
  chordTabR : List ℕ
  rTankS1 : ℕ
  rTankS2 : ℕ

/-- Derived `(Λ, inS1, inS2)` for `lcRunTwoPiecesR`. -/
def twoPiecesRDerived (x : TwoPiecesRInput) :=
  let Xb := [x.banks.x1] ++ x.banks.inX ++ [x.banks.xR]
  let Yb := [x.banks.y1] ++ x.banks.inY.reverse ++ [x.banks.yR]
  let Λ := Xb ++ x.banks.inR ++ Yb.reverse ++ x.banks.inL
  let inS1 : TracePeelChordInput :=
    ⟨x.railA, x.isNodeR, x.edgeCellR, x.chordTabR, x.M_R, x.f_rect, x.hfRect, Λ,
      x.banks.y1, 0, x.rTankS1⟩
  let inS2 : TracePeelChordInput :=
    ⟨x.railB.reverse, x.isNodeR, x.edgeCellR, x.chordTabR, x.M_R, x.f_rect, x.hfRect, Λ,
      x.banks.yR, 1, x.rTankS2⟩
  (Λ, inS1, inS2)

/-- Run `lcRunOnePiece` on `S1` and `S2` using `pBanks`, `pRails`, and `pMapR`. -/
wram_def lcRunTwoPiecesR (runOnePiece : ℕ) (pBanks, pRails, pMapR, pS1, pS2) {
  y1 := mem[pBanks + 5]
  yR := mem[pBanks + 6]
  lenInX := mem[pBanks + 8]
  lenInY := mem[pBanks + 10]
  lenInR := mem[pBanks + 12]
  lenInL := mem[pBanks + 14]
  pLam := mem[pBanks + 22]
  pRaV := mem[pRails + 0]
  lenRaV := mem[pRails + 1]
  pRaE := mem[pRails + 2]
  lenRbV := mem[pRails + 4]
  pRbRV := mem[pRails + 6]
  pRbRE := mem[pRails + 7]
  fRect := mem[pRails + 8]
  lenLam := lenInX + 2 + lenInR + (lenInY + 2) + lenInL
  g1 := runOnePiece(pRaV, lenRaV, pRaE, pMapR, fRect, pLam, lenLam, y1, 0, pS1)
  g3 := runOnePiece(pRbRV, lenRbV, pRbRE, pMapR, fRect, pLam, lenLam, yR, 1, pS2)
  return 0
}

/-- Specification of `lcRunTwoPiecesR`: pointer bundles live in the spec index. -/
def lcRunTwoPiecesRSpec (w : ℕ) :
    Spec (TwoPiecesRInput × BanksBufPtrs × RailsBufPtrs × MapDescPtrs × PieceBufPtrs × PieceBufPtrs) where
  pre := fun ⟨x, bp, rp, mR, bS1, bS2⟩ args =>
    ⨆ (pBanks : ℕ) (pRails : ℕ) (pMapR : ℕ) (pS1 : ℕ) (pS2 : ℕ),
      let d := twoPiecesRDerived x
      let Λ := d.1
      let inS1 := d.2.1
      let inS2 := d.2.2
      ⌜args = [pBanks, pRails, pMapR, pS1, pS2] ∧
        x.railA.edges.length + 1 = x.railA.verts.length ∧
        x.railB.edges.length + 1 = x.railB.verts.length ∧
        lcPieceBufValid w inS1 pS1 bS1 ∧ lcPieceBufValid w inS2 pS2 bS2 ∧
        pBanks + 24 < 2 ^ w ∧ pRails + 9 < 2 ^ w ∧ pMapR + 8 < 2 ^ w ∧
        bp.pLam + Λ.length < 2 ^ w ∧
        rp.pRaV + x.railA.verts.length < 2 ^ w ∧ rp.pRaE + x.railA.edges.length < 2 ^ w ∧
        rp.pRbRV + x.railB.verts.length < 2 ^ w ∧ rp.pRbRE + x.railB.edges.length < 2 ^ w ∧
        mR.pIN + x.isNodeR.length < 2 ^ w ∧ mR.pEC + x.edgeCellR.length < 2 ^ w ∧
        mR.pCh + x.chordTabR.length < 2 ^ w ∧ mR.pT0 + x.M_R.F < 2 ^ w ∧
        mR.pT1 + x.M_R.F < 2 ^ w ∧ mR.pT2 + x.M_R.F < 2 ^ w ∧
        mR.pLb + x.M_R.F < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list pBanks (banksDescList x.banks bp) *
      Assn.list pRails (railsDescList x.railA x.railB x.f_rect rp) *
      Assn.list pMapR [mR.pIN, mR.pEC, mR.pCh, mR.pT0, mR.pT1, mR.pT2, mR.pLb, x.M_R.F] *
      Assn.list bp.pLam Λ *
      Assn.list rp.pRaV x.railA.verts * Assn.list rp.pRaE x.railA.edges *
      Assn.list rp.pRbRV x.railB.reverse.verts * Assn.list rp.pRbRE x.railB.reverse.edges *
      Assn.list mR.pIN x.isNodeR * Assn.list mR.pEC x.edgeCellR * Assn.list mR.pCh x.chordTabR *
      Assn.list mR.pT0 (mapT0Table x.M_R.toMap) * Assn.list mR.pT1 (mapT1Table x.M_R.toMap) *
      Assn.list mR.pT2 (mapT2Table x.M_R.toMap) * Assn.list mR.pLb (nodeMapLabEnc x.M_R) *
      lcPieceBufOwnPre inS1 pS1 bS1 * lcPieceBufOwnPre inS2 pS2 bS2
  post := fun ⟨x, bp, rp, mR, bS1, bS2⟩ args ret =>
    ⨆ (pBanks : ℕ) (pRails : ℕ) (pMapR : ℕ) (pS1 : ℕ) (pS2 : ℕ),
      let d := twoPiecesRDerived x
      let Λ := d.1
      let inS1 := d.2.1
      let inS2 := d.2.2
      ⌜args = [pBanks, pRails, pMapR, pS1, pS2] ∧ ret = 0⌝ *
      Assn.list pBanks (banksDescList x.banks bp) *
      Assn.list pRails (railsDescList x.railA x.railB x.f_rect rp) *
      Assn.list pMapR [mR.pIN, mR.pEC, mR.pCh, mR.pT0, mR.pT1, mR.pT2, mR.pLb, x.M_R.F] *
      Assn.list bp.pLam Λ *
      Assn.list rp.pRaV x.railA.verts * Assn.list rp.pRaE x.railA.edges *
      Assn.list rp.pRbRV x.railB.reverse.verts * Assn.list rp.pRbRE x.railB.reverse.edges *
      Assn.list mR.pIN x.isNodeR * Assn.list mR.pEC x.edgeCellR * Assn.list mR.pCh x.chordTabR *
      Assn.list mR.pT0 (mapT0Table x.M_R.toMap) * Assn.list mR.pT1 (mapT1Table x.M_R.toMap) *
      Assn.list mR.pT2 (mapT2Table x.M_R.toMap) * Assn.list mR.pLb (nodeMapLabEnc x.M_R) *
      lcPieceBufOwnPost inS1 pS1 bS1 * lcPieceBufOwnPost inS2 pS2 bS2

/-- Cost of `lcRunTwoPiecesR`. -/
def lcRunTwoPiecesRCost (x : TwoPiecesRInput) : ℕ :=
  let d := twoPiecesRDerived x
  lcRunOnePieceCost d.2.1 + lcRunOnePieceCost d.2.2 + 200

end

private lemma lcChordPathDet_edges_add_one (r1 : Path) (a1 f1 : ℕ) (C : Cycle) (u v : ℕ)
    (av : List ℕ) (r2 : Path) (a2 f2 : ℕ) :
    (lcChordPathDet r1 a1 f1 (lcCycleArcAvoiding C u v av) r2 a2 f2).edges.length + 1 =
    (lcChordPathDet r1 a1 f1 (lcCycleArcAvoiding C u v av) r2 a2 f2).verts.length := by
  rw [lcChordPathDet_verts_length lcCycleArcAvoiding_edges_add_one, lcChordPathDet_edges_length]

set_option maxHeartbeats 2500000 in
public theorem lcRunTwoPiecesA_meets {w : ℕ} {p : Program} {fn runOnePiece : ℕ}
    (hp : p.procs[fn]? = some (lcRunTwoPiecesA runOnePiece))
    (hrp : Meets w p runOnePiece ((lcRunOnePieceSpec w).withCost fun x _ => lcRunOnePieceCost x.1)) :
    Meets w p fn ((lcRunTwoPiecesASpec w).withCost fun x _ => lcRunTwoPiecesACost x.1) := by
  sep_enter ⟨x, bp, pp, mA, bW1, bW2⟩ with hab hbl hValW1 hValW2 hpBk hpPa hpMA hpOC hpW1V hpW1E hpW2V hpW2E hpPL
    hpIN hpEC hpCh hpT0 hpT1 hpT2 hpLb hw27
  dsimp only [lcRunTwoPiecesACost, banksDescList, pathsDescList] at *
  wr_set d := twoPiecesADerived x
  wr_set Ωc := d.1
  wr_set pathW1 := d.2.2.1
  wr_set pathW2 := d.2.2.2.1
  wr_set inW1 := d.2.2.2.2.1
  wr_set inW2 := d.2.2.2.2.2
  have hOmCL : Ωc.length = x.banks.Ω_g.length := by
    simp only [Ωc, d, twoPiecesADerived, List.length_append, List.length_take, List.length_drop,
      List.length_rotate, List.length_reverse, List.length_singleton] at *
    wr_omega
  have hW1OmL : inW1.Ω.length = Ωc.length := rfl
  have hW2OmL : inW2.Ω.length = Ωc.length := rfl
  have hW1VL : inW1.P.verts.length = pathW1.verts.length := rfl
  have hW1EL : inW1.P.edges.length = pathW1.edges.length := rfl
  have hW2VL : inW2.P.verts.length = pathW2.verts.length := rfl
  have hW2EL : inW2.P.edges.length = pathW2.edges.length := rfl
  have hpW1_1 : pathW1.edges.length + 1 = pathW1.verts.length :=
    lcChordPathDet_edges_add_one ..
  have hpW2_1 : pathW2.edges.length + 1 = pathW2.verts.length :=
    lcChordPathDet_edges_add_one ..
  -- 10 loads
  sep_step; sep_step; sep_step; sep_step
  have h1 : lenOmG = x.banks.Ω_g.length := hlenOmG; subst h1
  have h2 : x1 = x.banks.x1 := hx1; subst h2
  have h3 : xR = x.banks.xR := hxR; subst h3
  have h4 : pOmC = bp.pOmC := hpOmC; subst h4
  sep_step; sep_step; sep_step; sep_step; sep_step
  have h5 : pW1V = pp.pW1V := hpW1V_1; subst h5
  have h6 : pW1E = pp.pW1E := hpW1E_1; subst h6
  have h7 : pW2V = pp.pW2V := hpW2V_1; subst h7
  have h8 : pW2E = pp.pW2E := hpW2E_1; subst h8
  have h9 : pPLen = pp.pPLen := hpPLen; subst h9
  sep_step
  have h10 : eW2 = pathW2.edges.length := heW2; subst h10
  -- 2 runOnePiece calls (align bp.pOmC / pMapA / path atoms with inW1 / inW2)
  sep_apply (show Assn.list pMapA [mA.pIN, mA.pEC, mA.pCh, mA.pT0, mA.pT1, mA.pT2, mA.pLb, x.banks.M_A.F] =
    Assn.list pMapA [mA.pIN, mA.pEC, mA.pCh, mA.pT0, mA.pT1, mA.pT2, mA.pLb, inW1.M.F] by rfl)
  sep_apply (show Assn.list pp.pW1V pathW1.verts = Assn.list pp.pW1V inW1.P.verts by rfl)
  sep_apply (show Assn.list pp.pW1E pathW1.edges = Assn.list pp.pW1E inW1.P.edges by rfl)
  sep_apply (show Assn.list bp.pOmC Ωc = Assn.list bp.pOmC inW1.Ω by rfl)
  have : mA.pIN + inW1.isNodeTab.length < 2 ^ w := hpIN
  have : mA.pEC + inW1.edgeCellTab.length < 2 ^ w := hpEC
  have : mA.pCh + inW1.chordTab.length < 2 ^ w := hpCh
  have : mA.pT0 + inW1.M.F < 2 ^ w := hpT0
  have : mA.pT1 + inW1.M.F < 2 ^ w := hpT1
  have : mA.pT2 + inW1.M.F < 2 ^ w := hpT2
  have : mA.pLb + inW1.M.F < 2 ^ w := hpLb
  sep_step from (inW1, mA, bW1)
  sep_apply (show Assn.list pMapA [mA.pIN, mA.pEC, mA.pCh, mA.pT0, mA.pT1, mA.pT2, mA.pLb, inW1.M.F] =
    Assn.list pMapA [mA.pIN, mA.pEC, mA.pCh, mA.pT0, mA.pT1, mA.pT2, mA.pLb, inW2.M.F] by rfl)
  sep_apply (show Assn.list pp.pW2V pathW2.verts = Assn.list pp.pW2V inW2.P.verts by rfl)
  sep_apply (show Assn.list pp.pW2E pathW2.edges = Assn.list pp.pW2E inW2.P.edges by rfl)
  sep_apply (show Assn.list bp.pOmC inW1.Ω = Assn.list bp.pOmC inW2.Ω by rfl)
  have : mA.pIN + inW2.isNodeTab.length < 2 ^ w := hpIN
  have : mA.pEC + inW2.edgeCellTab.length < 2 ^ w := hpEC
  have : mA.pCh + inW2.chordTab.length < 2 ^ w := hpCh
  have : mA.pT0 + inW2.M.F < 2 ^ w := hpT0
  have : mA.pT1 + inW2.M.F < 2 ^ w := hpT1
  have : mA.pT2 + inW2.M.F < 2 ^ w := hpT2
  have : mA.pLb + inW2.M.F < 2 ^ w := hpLb
  sep_step from (inW2, mA, bW2)
  sep_run

set_option maxHeartbeats 2500000 in
public theorem lcRunTwoPiecesR_meets {w : ℕ} {p : Program} {fn runOnePiece : ℕ}
    (hp : p.procs[fn]? = some (lcRunTwoPiecesR runOnePiece))
    (hrp : Meets w p runOnePiece ((lcRunOnePieceSpec w).withCost fun x _ => lcRunOnePieceCost x.1)) :
    Meets w p fn ((lcRunTwoPiecesRSpec w).withCost fun x _ => lcRunTwoPiecesRCost x.1) := by
  sep_enter ⟨x, bp, rp, mR, bS1, bS2⟩ with hRaE hRbE hValS1 hValS2 hpBk hpRl hpMR hpLm hpRaV hpRaE hpRbRV hpRbRE
    hpIN hpEC hpCh hpT0 hpT1 hpT2 hpLb hw24
  dsimp only [lcRunTwoPiecesRCost, banksDescList, railsDescList] at *
  wr_set d := twoPiecesRDerived x
  wr_set Λ := d.1
  wr_set inS1 := d.2.1
  wr_set inS2 := d.2.2
  have hLamL : Λ.length = (x.banks.inX.length + 2) + x.banks.inR.length +
      (x.banks.inY.length + 2) + x.banks.inL.length := by
    simp [Λ, d, twoPiecesRDerived, List.length_append]; wr_omega
  have hRbRevE : inS2.P.edges.length + 1 = inS2.P.verts.length := by
    simp [inS2, d, twoPiecesRDerived, Path.reverse]; wr_omega
  have hRbRevVL : inS2.P.verts.length = x.railB.verts.length := by
    simp [inS2, d, twoPiecesRDerived, Path.reverse]
  have hRbRevEL : inS2.P.edges.length = x.railB.edges.length := by
    simp [inS2, d, twoPiecesRDerived, Path.reverse]
  have hS2OmL : inS2.Ω.length = Λ.length := rfl
  -- 14 loads + lenLam
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have h01 : y1 = x.banks.y1 := hy1; subst h01
  have h02 : yR = x.banks.yR := hyR; subst h02
  have h03 : lenInX = x.banks.inX.length := hlenInX; subst h03
  have h04 : lenInY = x.banks.inY.length := hlenInY; subst h04
  have h05 : lenInR = x.banks.inR.length := hlenInR; subst h05
  have h06 : lenInL = x.banks.inL.length := hlenInL; subst h06
  have h07 : pLam = bp.pLam := hpLam; subst h07
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have h08 : pRaV = rp.pRaV := hpRaV_1; subst h08
  have h09 : lenRaV = x.railA.verts.length := hlenRaV; subst h09
  have h10 : pRaE = rp.pRaE := hpRaE_1; subst h10
  have h11 : lenRbV = x.railB.verts.length := hlenRbV; subst h11
  have h12 : pRbRV = rp.pRbRV := hpRbRV_1; subst h12
  have h13 : pRbRE = rp.pRbRE := hpRbRE_1; subst h13
  have h14 : fRect = x.f_rect := hfRect; subst h14
  sep_step
  have hlenLam' : lenLam = Λ.length := by rw [hlenLam, hLamL]
  subst hlenLam'
  -- 2 runOnePiece calls (align bp.pLam / pMapR / path atoms with inS1 / inS2)
  sep_apply (show Assn.list pMapR [mR.pIN, mR.pEC, mR.pCh, mR.pT0, mR.pT1, mR.pT2, mR.pLb, x.M_R.F] =
    Assn.list pMapR [mR.pIN, mR.pEC, mR.pCh, mR.pT0, mR.pT1, mR.pT2, mR.pLb, inS1.M.F] by rfl)
  sep_apply (show Assn.list rp.pRaV x.railA.verts = Assn.list rp.pRaV inS1.P.verts by rfl)
  sep_apply (show Assn.list rp.pRaE x.railA.edges = Assn.list rp.pRaE inS1.P.edges by rfl)
  sep_apply (show Assn.list bp.pLam Λ = Assn.list bp.pLam inS1.Ω by rfl)
  have : inS1.P.edges.length + 1 = inS1.P.verts.length := hRaE
  have : rp.pRaV + inS1.P.verts.length < 2 ^ w := hpRaV
  have : rp.pRaE + inS1.P.edges.length < 2 ^ w := hpRaE
  have : bp.pLam + inS1.Ω.length < 2 ^ w := hpLm
  have : mR.pIN + inS1.isNodeTab.length < 2 ^ w := hpIN
  have : mR.pEC + inS1.edgeCellTab.length < 2 ^ w := hpEC
  have : mR.pCh + inS1.chordTab.length < 2 ^ w := hpCh
  have : mR.pT0 + inS1.M.F < 2 ^ w := hpT0
  have : mR.pT1 + inS1.M.F < 2 ^ w := hpT1
  have : mR.pT2 + inS1.M.F < 2 ^ w := hpT2
  have : mR.pLb + inS1.M.F < 2 ^ w := hpLb
  sep_step from (inS1, mR, bS1)
  sep_apply (show Assn.list pMapR [mR.pIN, mR.pEC, mR.pCh, mR.pT0, mR.pT1, mR.pT2, mR.pLb, inS1.M.F] =
    Assn.list pMapR [mR.pIN, mR.pEC, mR.pCh, mR.pT0, mR.pT1, mR.pT2, mR.pLb, inS2.M.F] by rfl)
  sep_apply (show Assn.list rp.pRbRV x.railB.reverse.verts = Assn.list rp.pRbRV inS2.P.verts by rfl)
  sep_apply (show Assn.list rp.pRbRE x.railB.reverse.edges = Assn.list rp.pRbRE inS2.P.edges by rfl)
  sep_apply (show Assn.list bp.pLam inS1.Ω = Assn.list bp.pLam inS2.Ω by rfl)
  have : mR.pIN + inS2.isNodeTab.length < 2 ^ w := hpIN
  have : mR.pEC + inS2.edgeCellTab.length < 2 ^ w := hpEC
  have : mR.pCh + inS2.chordTab.length < 2 ^ w := hpCh
  have : mR.pT0 + inS2.M.F < 2 ^ w := hpT0
  have : mR.pT1 + inS2.M.F < 2 ^ w := hpT1
  have : mR.pT2 + inS2.M.F < 2 ^ w := hpT2
  have : mR.pLb + inS2.M.F < 2 ^ w := hpLb
  sep_step from (inS2, mR, bS2)
  sep_run

end MinorDecomp
