/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsPieceRun
import MinorDecomp.Nest.BandAlgoSepPack
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Glue Procedures for Chord Pieces: Descriptor-Unpacked Stage-4 Steps

Bundled pointer descriptors (`BanksBufPtrs`, `PathsBufPtrs`, `RailsBufPtrs`, `RingOutBufPtrs`)
and four small descriptor-unpacked wrapper procedures used by `lcBuildChordPieces`:

1. `lcRunCrossBanks` / `lcRunCrossBanks_meets`: unpacks `pBanks` and `(pT0A, pT1A)` from
   `pMapA` and invokes `lcCrossBanks` (1 call).
2. `lcRunCrossPaths` / `lcRunCrossPaths_meets`: unpacks `pPaths` and invokes
   `lcCrossChordPaths` (1 call).
3. `lcRevRailB` / `lcRevRailB_meets`: unpacks `pRails` and reverses `railB.verts` and
   `railB.edges` into `(pRbRV, pRbRE)` via 2 `lcCopyRevSlice` calls.
4. `lcRunRing4Out` / `lcRunRing4Out_meets`: writes `[g0, g1, g2, g3]` to `pGlue`, unpacks
   bank/piece/ring-output pointers, and invokes `lcCrossRing4Lists` (1 call).
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest

/-! ## 1. Pointer Bundles -/

@[expose] public section

/-- The 13 buffer pointers stored inside the 24-word boundaries descriptor `pBanks`. -/
structure BanksBufPtrs where
  pOmG : ℕ
  pInX : ℕ
  pInY : ℕ
  pInR : ℕ
  pInL : ℕ
  pLOm : ℕ
  pXb : ℕ
  pYb : ℕ
  pInG1 : ℕ
  pInG2 : ℕ
  pOmC : ℕ
  pLam : ℕ
  pBMeta : ℕ

/-- The 24-word descriptor stored at `pBanks`. -/
def banksDescList (x : CrossBanksInput) (bp : BanksBufPtrs) : List ℕ :=
  [bp.pOmG, x.Ω_g.length, x.x0, x.x1, x.xR, x.y1, x.yR,
   bp.pInX, x.inX.length, bp.pInY, x.inY.length, bp.pInR, x.inR.length, bp.pInL, x.inL.length,
   x.hole_out, bp.pLOm, bp.pXb, bp.pYb, bp.pInG1, bp.pInG2, bp.pOmC, bp.pLam, bp.pBMeta]

/-- The 21 buffer pointers stored inside the 27-word paths descriptor `pPaths`. -/
structure PathsBufPtrs where
  pCiV : ℕ
  pCiE : ℕ
  pOmM : ℕ
  pRXaV : ℕ
  pRXaE : ℕ
  pRYaV : ℕ
  pRYaE : ℕ
  pRXbV : ℕ
  pRXbE : ℕ
  pRYbV : ℕ
  pRYbE : ℕ
  pRingM : ℕ
  pArcGV : ℕ
  pArcGE : ℕ
  pArcWV : ℕ
  pArcWE : ℕ
  pW1V : ℕ
  pW1E : ℕ
  pW2V : ℕ
  pW2E : ℕ
  pPLen : ℕ

/-- The 27-word descriptor stored at `pPaths`. -/
def pathsDescList (x : CrossChordPathsInput) (pp : PathsBufPtrs) : List ℕ :=
  [x.nG, pp.pCiV, pp.pCiE, x.Ci.verts.length, pp.pOmM,
   pp.pRXaV, x.radXa.verts.length, pp.pRXaE, pp.pRYaV, x.radYa.verts.length, pp.pRYaE,
   pp.pRXbV, x.radXb.verts.length, pp.pRXbE, pp.pRYbV, x.radYb.verts.length, pp.pRYbE,
   pp.pRingM, pp.pArcGV, pp.pArcGE, pp.pArcWV, pp.pArcWE,
   pp.pW1V, pp.pW1E, pp.pW2V, pp.pW2E, pp.pPLen]

/-- The 6 buffer pointers stored inside the 9-word paths descriptor `pRails`. -/
structure RailsBufPtrs where
  pRaV : ℕ
  pRaE : ℕ
  pRbV : ℕ
  pRbE : ℕ
  pRbRV : ℕ
  pRbRE : ℕ

/-- The 9-word descriptor stored at `pRails`. -/
def railsDescList (railA railB : Path) (fRect : ℕ) (rp : RailsBufPtrs) : List ℕ :=
  [rp.pRaV, railA.verts.length, rp.pRaE, rp.pRbV, railB.verts.length, rp.pRbE,
   rp.pRbRV, rp.pRbRE, fRect]

/-- The 5 output/scratch pointers stored inside `pRingOut`. -/
structure RingOutBufPtrs where
  pIdx12 : ℕ
  pCorners : ℕ
  pOffs : ℕ
  pFlat : ℕ
  pGlue : ℕ

/-! ## 2. `lcRunCrossBanks` -/

/-- Unpack `pBanks` (24 words) and `(pT0A, pT1A)` from `pMapA` (8 words) and call `lcCrossBanks`. -/
wram_def lcRunCrossBanks (crossBanks : ℕ) (pBanks, pMapA) {
  pOmG := mem[pBanks + 0]
  lenOmG := mem[pBanks + 1]
  x0 := mem[pBanks + 2]
  x1 := mem[pBanks + 3]
  xR := mem[pBanks + 4]
  y1 := mem[pBanks + 5]
  yR := mem[pBanks + 6]
  pInX := mem[pBanks + 7]
  lenInX := mem[pBanks + 8]
  pInY := mem[pBanks + 9]
  lenInY := mem[pBanks + 10]
  pInR := mem[pBanks + 11]
  lenInR := mem[pBanks + 12]
  pInL := mem[pBanks + 13]
  lenInL := mem[pBanks + 14]
  holeOut := mem[pBanks + 15]
  pLOm := mem[pBanks + 16]
  pXb := mem[pBanks + 17]
  pYb := mem[pBanks + 18]
  pInG1 := mem[pBanks + 19]
  pInG2 := mem[pBanks + 20]
  pOmC := mem[pBanks + 21]
  pLam := mem[pBanks + 22]
  pBMeta := mem[pBanks + 23]
  pT0A := mem[pMapA + 3]
  pT1A := mem[pMapA + 4]
  fa := crossBanks(pOmG, lenOmG, x0, x1, xR, y1, yR, pInX, lenInX, pInY, lenInY,
    pInR, lenInR, pInL, lenInL, pT0A, pT1A, holeOut, pLOm, pXb, pYb, pInG1, pInG2,
    pOmC, pLam, pBMeta)
  return fa
}

/-- Specification of `lcRunCrossBanks`: `bp` and `mA` live in the spec index. -/
def lcRunCrossBanksSpec (w : ℕ) : Spec (CrossBanksInput × BanksBufPtrs × MapDescPtrs) where
  pre := fun ⟨x, bp, mA⟩ args =>
    ⨆ (pBanks : ℕ) (pMapA : ℕ),
      let L_Ω := x.Ω_g.rotate (x.Ω_g.idxOf x.x0)
      let a0 := L_Ω.idxOf x.x1
      let b0 := L_Ω.idxOf x.y1
      let lenXb := x.inX.length + 2
      let lenYb := x.inY.length + 2
      let lenLam := lenXb + x.inR.length + lenYb + x.inL.length
      ⌜args = [pBanks, pMapA] ∧
        a0 + lenXb ≤ b0 ∧ b0 + lenYb ≤ x.Ω_g.length ∧
        pBanks + 24 < 2 ^ w ∧ pMapA + 8 < 2 ^ w ∧
        bp.pOmG + x.Ω_g.length < 2 ^ w ∧ bp.pInX + x.inX.length < 2 ^ w ∧
        bp.pInY + x.inY.length < 2 ^ w ∧ bp.pInR + x.inR.length < 2 ^ w ∧
        bp.pInL + x.inL.length < 2 ^ w ∧
        mA.pT0 + x.M_A.F < 2 ^ w ∧ mA.pT1 + x.M_A.F < 2 ^ w ∧
        bp.pLOm + x.Ω_g.length < 2 ^ w ∧ bp.pXb + lenXb < 2 ^ w ∧ bp.pYb + lenYb < 2 ^ w ∧
        bp.pInG1 + x.Ω_g.length < 2 ^ w ∧ bp.pInG2 + x.Ω_g.length < 2 ^ w ∧
        bp.pOmC + x.Ω_g.length < 2 ^ w ∧ bp.pLam + lenLam < 2 ^ w ∧ bp.pBMeta + 3 < 2 ^ w ∧
        2 * x.Ω_g.length + 2 < 2 ^ w ∧ x.x0 < 2 ^ w ∧ x.x1 < 2 ^ w ∧ x.xR < 2 ^ w ∧
        x.y1 < 2 ^ w ∧ x.yR < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list pBanks (banksDescList x bp) *
      Assn.list pMapA [mA.pIN, mA.pEC, mA.pCh, mA.pT0, mA.pT1, mA.pT2, mA.pLb, x.M_A.F] *
      Assn.list bp.pOmG x.Ω_g * Assn.list bp.pInX x.inX * Assn.list bp.pInY x.inY *
      Assn.list bp.pInR x.inR * Assn.list bp.pInL x.inL *
      Assn.list mA.pT0 (mapT0Table x.M_A.toMap) * Assn.list mA.pT1 (mapT1Table x.M_A.toMap) *
      Assn.free bp.pLOm x.Ω_g.length * Assn.free bp.pXb lenXb * Assn.free bp.pYb lenYb *
      Assn.free bp.pInG1 x.Ω_g.length * Assn.free bp.pInG2 x.Ω_g.length *
      Assn.free bp.pOmC x.Ω_g.length * Assn.free bp.pLam lenLam * Assn.free bp.pBMeta 3
  post := fun ⟨x, bp, mA⟩ args ret =>
    ⨆ (pBanks : ℕ) (pMapA : ℕ),
      let L_Ω := x.Ω_g.rotate (x.Ω_g.idxOf x.x0)
      let a0 := L_Ω.idxOf x.x1
      let b0 := L_Ω.idxOf x.y1
      let Xb := [x.x1] ++ x.inX ++ [x.xR]
      let Yb := [x.y1] ++ x.inY.reverse ++ [x.yR]
      let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
      let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
      let Ωc := Xb ++ inG1 ++ Yb ++ inG2
      let Λ := Xb ++ x.inR ++ Yb.reverse ++ x.inL
      let fa := (x.M_A.faceStep^[x.Ω_g.idxOf x.x1] ⟨x.hole_out, x.hHole⟩).1
      ⌜args = [pBanks, pMapA] ∧ ret = fa⌝ *
      Assn.list pBanks (banksDescList x bp) *
      Assn.list pMapA [mA.pIN, mA.pEC, mA.pCh, mA.pT0, mA.pT1, mA.pT2, mA.pLb, x.M_A.F] *
      Assn.list bp.pOmG x.Ω_g * Assn.list bp.pInX x.inX * Assn.list bp.pInY x.inY *
      Assn.list bp.pInR x.inR * Assn.list bp.pInL x.inL *
      Assn.list mA.pT0 (mapT0Table x.M_A.toMap) * Assn.list mA.pT1 (mapT1Table x.M_A.toMap) *
      Assn.list bp.pLOm L_Ω * Assn.list bp.pXb Xb * Assn.list bp.pYb Yb *
      Assn.list bp.pInG1 inG1 * Assn.free (bp.pInG1 + inG1.length) (x.Ω_g.length - inG1.length) *
      Assn.list bp.pInG2 inG2 * Assn.free (bp.pInG2 + inG2.length) (x.Ω_g.length - inG2.length) *
      Assn.list bp.pOmC Ωc * Assn.list bp.pLam Λ * Assn.list bp.pBMeta [fa, inG1.length, inG2.length]

/-- Cost of `lcRunCrossBanks`. -/
def lcRunCrossBanksCost (x : CrossBanksInput) : ℕ :=
  lcCrossBanksCost x + 220

/-! ## 3. `lcRunCrossPaths` -/

/-- Unpack `pPaths` (27 words) and call `lcCrossChordPaths`. -/
wram_def lcRunCrossPaths (crossPaths : ℕ) (pPaths) {
  nG := mem[pPaths + 0]
  pCiV := mem[pPaths + 1]
  pCiE := mem[pPaths + 2]
  lenCi := mem[pPaths + 3]
  pOmM := mem[pPaths + 4]
  pRXaV := mem[pPaths + 5]
  lenRXa := mem[pPaths + 6]
  pRXaE := mem[pPaths + 7]
  pRYaV := mem[pPaths + 8]
  lenRYa := mem[pPaths + 9]
  pRYaE := mem[pPaths + 10]
  pRXbV := mem[pPaths + 11]
  lenRXb := mem[pPaths + 12]
  pRXbE := mem[pPaths + 13]
  pRYbV := mem[pPaths + 14]
  lenRYb := mem[pPaths + 15]
  pRYbE := mem[pPaths + 16]
  pRingM := mem[pPaths + 17]
  pArcGV := mem[pPaths + 18]
  pArcGE := mem[pPaths + 19]
  pArcWV := mem[pPaths + 20]
  pArcWE := mem[pPaths + 21]
  pW1V := mem[pPaths + 22]
  pW1E := mem[pPaths + 23]
  pW2V := mem[pPaths + 24]
  pW2E := mem[pPaths + 25]
  pPLen := mem[pPaths + 26]
  eW1 := crossPaths(nG, pCiV, pCiE, lenCi, pOmM,
    pRXaV, lenRXa, pRXaE, pRYaV, lenRYa, pRYaE, pRXbV, lenRXb, pRXbE, pRYbV, lenRYb, pRYbE,
    pRingM, pArcGV, pArcGE, pArcWV, pArcWE, pW1V, pW1E, pW2V, pW2E, pPLen)
  return eW1
}

/-- Specification of `lcRunCrossPaths`: `pp` lives in the spec index. -/
def lcRunCrossPathsSpec (w : ℕ) : Spec (CrossChordPathsInput × PathsBufPtrs) where
  pre := fun ⟨x, pp⟩ args =>
    ⨆ (pPaths : ℕ),
      let rMask := markListMask x.nG x.Ci.verts
      let axA := lastIdxInMask rMask x.radXa.verts
      let ayA := lastIdxInMask rMask x.radYa.verts
      let axB := lastIdxInMask rMask x.radXb.verts
      let ayB := lastIdxInMask rMask x.radYb.verts
      let fXA := bandCutDet x.radXa x.omMask
      let fYA := bandCutDet x.radYa x.omMask
      let fXB := bandCutDet x.radXb x.omMask
      let fYB := bandCutDet x.radYb x.omMask
      let uA := x.radXa.verts.getD axA 0
      let vA := x.radYa.verts.getD ayA 0
      let uB := x.radXb.verts.getD axB 0
      let vB := x.radYb.verts.getD ayB 0
      let arcG := lcCycleArcAvoiding x.Ci uB vA [uA, vB]
      let arcW := lcCycleArcAvoiding x.Ci vB uA [uB, vA]
      let pW1 := lcChordPathDet x.radYa ayA fYA arcG x.radXb axB fXB
      let pW2 := lcChordPathDet x.radXa axA fXA arcW x.radYb ayB fYB
      ⌜args = [pPaths] ∧
        x.Ci.edges.length = x.Ci.verts.length ∧ 0 < x.Ci.verts.length ∧
        (∀ v ∈ x.radXa.verts, v < x.nG ∧ v < x.omMask.length) ∧
        (∀ v ∈ x.radYa.verts, v < x.nG ∧ v < x.omMask.length) ∧
        (∀ v ∈ x.radXb.verts, v < x.nG ∧ v < x.omMask.length) ∧
        (∀ v ∈ x.radYb.verts, v < x.nG ∧ v < x.omMask.length) ∧
        axA ≤ fXA ∧ fXA < x.radXa.verts.length ∧ fXA ≤ x.radXa.edges.length ∧
        ayA ≤ fYA ∧ fYA < x.radYa.verts.length ∧ fYA ≤ x.radYa.edges.length ∧
        axB ≤ fXB ∧ fXB < x.radXb.verts.length ∧ fXB ≤ x.radXb.edges.length ∧
        ayB ≤ fYB ∧ fYB < x.radYb.verts.length ∧ fYB ≤ x.radYb.edges.length ∧
        uA ∈ x.Ci.verts ∧ vA ∈ x.Ci.verts ∧ uB ∈ x.Ci.verts ∧ vB ∈ x.Ci.verts ∧
        pW1.verts.length ≤ x.capW1V ∧ pW1.edges.length ≤ x.capW1E ∧
        pW2.verts.length ≤ x.capW2V ∧ pW2.edges.length ≤ x.capW2E ∧
        pPaths + 27 < 2 ^ w ∧
        pp.pCiV + x.Ci.verts.length < 2 ^ w ∧ pp.pCiE + x.Ci.verts.length < 2 ^ w ∧
        pp.pOmM + x.omMask.length < 2 ^ w ∧ pp.pRingM + x.nG < 2 ^ w ∧
        pp.pRXaV + x.radXa.verts.length < 2 ^ w ∧ pp.pRXaE + x.radXa.edges.length < 2 ^ w ∧
        pp.pRYaV + x.radYa.verts.length < 2 ^ w ∧ pp.pRYaE + x.radYa.edges.length < 2 ^ w ∧
        pp.pRXbV + x.radXb.verts.length < 2 ^ w ∧ pp.pRXbE + x.radXb.edges.length < 2 ^ w ∧
        pp.pRYbV + x.radYb.verts.length < 2 ^ w ∧ pp.pRYbE + x.radYb.edges.length < 2 ^ w ∧
        pp.pArcGV + x.Ci.verts.length + 1 < 2 ^ w ∧ pp.pArcGE + x.Ci.verts.length < 2 ^ w ∧
        pp.pArcWV + x.Ci.verts.length + 1 < 2 ^ w ∧ pp.pArcWE + x.Ci.verts.length < 2 ^ w ∧
        pp.pW1V + x.capW1V < 2 ^ w ∧ pp.pW1E + x.capW1E < 2 ^ w ∧
        pp.pW2V + x.capW2V < 2 ^ w ∧ pp.pW2E + x.capW2E < 2 ^ w ∧ pp.pPLen + 2 < 2 ^ w ∧
        2 * x.Ci.verts.length + 2 < 2 ^ w ∧ 27 < 2 ^ w⌝ *
      Assn.list pPaths (pathsDescList x pp) *
      Assn.list pp.pCiV x.Ci.verts * Assn.list pp.pCiE x.Ci.edges * Assn.list pp.pOmM x.omMask *
      Assn.list pp.pRXaV x.radXa.verts * Assn.list pp.pRXaE x.radXa.edges *
      Assn.list pp.pRYaV x.radYa.verts * Assn.list pp.pRYaE x.radYa.edges *
      Assn.list pp.pRXbV x.radXb.verts * Assn.list pp.pRXbE x.radXb.edges *
      Assn.list pp.pRYbV x.radYb.verts * Assn.list pp.pRYbE x.radYb.edges *
      Assn.free pp.pRingM x.nG *
      Assn.free pp.pArcGV (x.Ci.verts.length + 1) * Assn.free pp.pArcGE x.Ci.verts.length *
      Assn.free pp.pArcWV (x.Ci.verts.length + 1) * Assn.free pp.pArcWE x.Ci.verts.length *
      Assn.free pp.pW1V x.capW1V * Assn.free pp.pW1E x.capW1E *
      Assn.free pp.pW2V x.capW2V * Assn.free pp.pW2E x.capW2E * Assn.free pp.pPLen 2
  post := fun ⟨x, pp⟩ args ret =>
    ⨆ (pPaths : ℕ),
      let rMask := markListMask x.nG x.Ci.verts
      let axA := lastIdxInMask rMask x.radXa.verts
      let ayA := lastIdxInMask rMask x.radYa.verts
      let axB := lastIdxInMask rMask x.radXb.verts
      let ayB := lastIdxInMask rMask x.radYb.verts
      let fXA := bandCutDet x.radXa x.omMask
      let fYA := bandCutDet x.radYa x.omMask
      let fXB := bandCutDet x.radXb x.omMask
      let fYB := bandCutDet x.radYb x.omMask
      let uA := x.radXa.verts.getD axA 0
      let vA := x.radYa.verts.getD ayA 0
      let uB := x.radXb.verts.getD axB 0
      let vB := x.radYb.verts.getD ayB 0
      let arcG := lcCycleArcAvoiding x.Ci uB vA [uA, vB]
      let arcW := lcCycleArcAvoiding x.Ci vB uA [uB, vA]
      let pW1 := lcChordPathDet x.radYa ayA fYA arcG x.radXb axB fXB
      let pW2 := lcChordPathDet x.radXa axA fXA arcW x.radYb ayB fYB
      ⌜args = [pPaths] ∧ ret = pW1.edges.length⌝ *
      Assn.list pPaths (pathsDescList x pp) *
      Assn.list pp.pCiV x.Ci.verts * Assn.list pp.pCiE x.Ci.edges * Assn.list pp.pOmM x.omMask *
      Assn.list pp.pRXaV x.radXa.verts * Assn.list pp.pRXaE x.radXa.edges *
      Assn.list pp.pRYaV x.radYa.verts * Assn.list pp.pRYaE x.radYa.edges *
      Assn.list pp.pRXbV x.radXb.verts * Assn.list pp.pRXbE x.radXb.edges *
      Assn.list pp.pRYbV x.radYb.verts * Assn.list pp.pRYbE x.radYb.edges *
      Assn.list pp.pRingM rMask *
      Assn.list pp.pArcGV arcG.verts * Assn.block (pp.pArcGV + arcG.verts.length) (x.Ci.verts.length + 1 - arcG.verts.length) *
      Assn.list pp.pArcGE arcG.edges * Assn.block (pp.pArcGE + arcG.edges.length) (x.Ci.verts.length - arcG.edges.length) *
      Assn.list pp.pArcWV arcW.verts * Assn.block (pp.pArcWV + arcW.verts.length) (x.Ci.verts.length + 1 - arcW.verts.length) *
      Assn.list pp.pArcWE arcW.edges * Assn.block (pp.pArcWE + arcW.edges.length) (x.Ci.verts.length - arcW.edges.length) *
      Assn.list pp.pW1V pW1.verts * Assn.free (pp.pW1V + pW1.verts.length) (x.capW1V - pW1.verts.length) *
      Assn.list pp.pW1E pW1.edges * Assn.free (pp.pW1E + pW1.edges.length) (x.capW1E - pW1.edges.length) *
      Assn.list pp.pW2V pW2.verts * Assn.free (pp.pW2V + pW2.verts.length) (x.capW2V - pW2.verts.length) *
      Assn.list pp.pW2E pW2.edges * Assn.free (pp.pW2E + pW2.edges.length) (x.capW2E - pW2.edges.length) *
      Assn.list pp.pPLen [pW1.edges.length, pW2.edges.length]

/-- Cost of `lcRunCrossPaths`. -/
def lcRunCrossPathsCost (x : CrossChordPathsInput) : ℕ :=
  lcCrossChordPathsCost x + 220

/-! ## 4. `lcRevRailB` -/

/-- Reverse `railB.verts` and `railB.edges` into `(pRbRV, pRbRE)` from `pRails`. -/
wram_def lcRevRailB (copyRev : ℕ) (pRails) {
  pRbV := mem[pRails + 3]
  lenRbV := mem[pRails + 4]
  pRbE := mem[pRails + 5]
  pRbRV := mem[pRails + 6]
  pRbRE := mem[pRails + 7]
  r0 := copyRev(pRbV, 0, lenRbV, pRbRV, 0, 1)
  r1 := copyRev(pRbE, 0, lenRbV - 1, pRbRE, 0, 1)
  return 0
}

/-- Specification of `lcRevRailB`: `rp` lives in the spec index. -/
def lcRevRailBSpec (w : ℕ) : Spec (Path × Path × ℕ × RailsBufPtrs) where
  pre := fun ⟨railA, railB, fRect, rp⟩ args =>
    ⨆ (pRails : ℕ),
      ⌜args = [pRails] ∧
        railB.edges.length + 1 = railB.verts.length ∧
        pRails + 9 < 2 ^ w ∧
        rp.pRbV + railB.verts.length < 2 ^ w ∧ rp.pRbE + railB.edges.length < 2 ^ w ∧
        rp.pRbRV + railB.verts.length < 2 ^ w ∧ rp.pRbRE + railB.edges.length < 2 ^ w ∧
        9 < 2 ^ w⌝ *
      Assn.list pRails (railsDescList railA railB fRect rp) *
      Assn.list rp.pRbV railB.verts * Assn.list rp.pRbE railB.edges *
      Assn.free rp.pRbRV railB.verts.length * Assn.free rp.pRbRE railB.edges.length
  post := fun ⟨railA, railB, fRect, rp⟩ args ret =>
    ⨆ (pRails : ℕ),
      ⌜args = [pRails] ∧ ret = 0⌝ *
      Assn.list pRails (railsDescList railA railB fRect rp) *
      Assn.list rp.pRbV railB.verts * Assn.list rp.pRbE railB.edges *
      Assn.list rp.pRbRV railB.reverse.verts * Assn.list rp.pRbRE railB.reverse.edges

/-- Cost of `lcRevRailB`: `O(|railB.verts| + 1)`. -/
def lcRevRailBCost (nRbV : ℕ) : ℕ :=
  120 * nRbV + 140

/-! ## 5. `lcRunRing4Out` -/

/-- Input of `lcRunRing4Out`: boundary descriptor, 4 chord pieces' metadata & node lists, and glue
flags. -/
structure RunRing4OutInput where
  banks : CrossBanksInput
  ndsW1 : List ℕ
  ndsS1 : List ℕ
  ndsW2 : List ℕ
  ndsS2 : List ℕ
  metaW1 : List ℕ
  metaS1 : List ℕ
  metaW2 : List ℕ
  metaS2 : List ℕ
  g0 : ℕ
  g1 : ℕ
  g2 : ℕ
  g3 : ℕ
  capFlat : ℕ

/-- Write `[g0, g1, g2, g3]` to `pGlue`, read bank/piece/ring-out pointers, and invoke
`lcCrossRing4Lists` (1 call). Returns `edges12.flatten.length`. -/
wram_def lcRunRing4Out (ringLists : ℕ) (pBanks, pW1, pS1, pW2, pS2, pRingOut, g0, g1, g2, g3) {
  xR := mem[pBanks + 4]
  y1 := mem[pBanks + 5]
  x1 := mem[pBanks + 3]
  yR := mem[pBanks + 6]
  lenInX := mem[pBanks + 8]
  lenInY := mem[pBanks + 10]
  pInR := mem[pBanks + 11]
  lenInR := mem[pBanks + 12]
  pInL := mem[pBanks + 13]
  lenInL := mem[pBanks + 14]
  pXb := mem[pBanks + 17]
  pYb := mem[pBanks + 18]
  pInG1 := mem[pBanks + 19]
  pInG2 := mem[pBanks + 20]
  pBMeta := mem[pBanks + 23]
  lenG1 := mem[pBMeta + 1]
  lenG2 := mem[pBMeta + 2]
  pIdx12 := mem[pRingOut + 0]
  pCorn := mem[pRingOut + 1]
  pOffs := mem[pRingOut + 2]
  pFlat := mem[pRingOut + 3]
  pGlue := mem[pRingOut + 4]
  mem[pGlue + 0] := g0
  mem[pGlue + 1] := g1
  mem[pGlue + 2] := g2
  mem[pGlue + 3] := g3
  pW1Nds := mem[pW1 + 1]
  pW1Meta := mem[pW1 + 13]
  lenW1N := mem[pW1Meta + 5]
  pS1Nds := mem[pS1 + 1]
  pS1Meta := mem[pS1 + 13]
  lenS1N := mem[pS1Meta + 5]
  pW2Nds := mem[pW2 + 1]
  pW2Meta := mem[pW2 + 13]
  lenW2N := mem[pW2Meta + 5]
  pS2Nds := mem[pS2 + 1]
  pS2Meta := mem[pS2 + 13]
  lenS2N := mem[pS2Meta + 5]
  tot := ringLists(xR, y1, x1, yR, pXb, lenInX + 2, pYb, lenInY + 2,
    pInG1, lenG1, pInG2, lenG2, pInR, lenInR, pInL, lenInL,
    pW1Nds, lenW1N, pS1Nds, lenS1N, pW2Nds, lenW2N, pS2Nds, lenS2N,
    pIdx12, pCorn, pOffs, pFlat)
  return tot
}

/-- Derived `CrossRing4ListsInput` from `RunRing4OutInput`. -/
def runRing4Input (x : RunRing4OutInput) : CrossRing4ListsInput :=
  let L_Ω := x.banks.Ω_g.rotate (x.banks.Ω_g.idxOf x.banks.x0)
  let a0 := L_Ω.idxOf x.banks.x1
  let b0 := L_Ω.idxOf x.banks.y1
  let Xb := [x.banks.x1] ++ x.banks.inX ++ [x.banks.xR]
  let Yb := [x.banks.y1] ++ x.banks.inY.reverse ++ [x.banks.yR]
  let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
  let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
  ⟨x.banks.xR, x.banks.y1, x.banks.x1, x.banks.yR, Xb, Yb, inG1, inG2,
    x.banks.inR, x.banks.inL, x.ndsW1, x.ndsS1, x.ndsW2, x.ndsS2, x.capFlat⟩

/-- Specification of `lcRunRing4Out`: all pointer bundles live in the spec index. -/
def lcRunRing4OutSpec (w : ℕ) :
    Spec (RunRing4OutInput × BanksBufPtrs × PieceBufPtrs × PieceBufPtrs × PieceBufPtrs ×
      PieceBufPtrs × RingOutBufPtrs) where
  pre := fun ⟨x, bp, bW1, bS1, bW2, bS2, ro⟩ args =>
    ⨆ (pBanks : ℕ) (pW1 : ℕ) (pS1 : ℕ) (pW2 : ℕ) (pS2 : ℕ) (pRingOut : ℕ),
      let rIn := runRing4Input x
      let edges := lcCrossRing4Edges rIn
      let fa := (x.banks.M_A.faceStep^[x.banks.Ω_g.idxOf x.banks.x1]
        ⟨x.banks.hole_out, x.banks.hHole⟩).1
      ⌜args = [pBanks, pW1, pS1, pW2, pS2, pRingOut, x.g0, x.g1, x.g2, x.g3] ∧
        2 ≤ x.ndsW1.length ∧ 2 ≤ x.ndsS1.length ∧ 2 ≤ x.ndsW2.length ∧ 2 ≤ x.ndsS2.length ∧
        x.metaW1.length = 6 ∧ x.metaW1[5]? = some x.ndsW1.length ∧
        x.metaS1.length = 6 ∧ x.metaS1[5]? = some x.ndsS1.length ∧
        x.metaW2.length = 6 ∧ x.metaW2[5]? = some x.ndsW2.length ∧
        x.metaS2.length = 6 ∧ x.metaS2[5]? = some x.ndsS2.length ∧
        x.ndsW2.getD 0 0 ∈ rIn.Xb ∧ x.ndsS1.getD 0 0 ∈ rIn.Xb ∧
        x.ndsW1.getLastD 0 ∈ rIn.Xb ∧ x.ndsS2.getLastD 0 ∈ rIn.Xb ∧
        x.ndsW1.getD 0 0 ∈ rIn.Yb ∧ x.ndsS1.getLastD 0 ∈ rIn.Yb ∧
        x.ndsW2.getLastD 0 ∈ rIn.Yb ∧ x.ndsS2.getD 0 0 ∈ rIn.Yb ∧
        edges.flatten.length ≤ x.capFlat ∧
        pBanks + 24 < 2 ^ w ∧ pW1 + 14 < 2 ^ w ∧ pS1 + 14 < 2 ^ w ∧
        pW2 + 14 < 2 ^ w ∧ pS2 + 14 < 2 ^ w ∧ pRingOut + 5 < 2 ^ w ∧
        bp.pXb + rIn.Xb.length < 2 ^ w ∧ bp.pYb + rIn.Yb.length < 2 ^ w ∧
        bp.pInG1 + rIn.inG1.length < 2 ^ w ∧ bp.pInG2 + rIn.inG2.length < 2 ^ w ∧
        bp.pInR + x.banks.inR.length < 2 ^ w ∧ bp.pInL + x.banks.inL.length < 2 ^ w ∧
        bp.pBMeta + 3 < 2 ^ w ∧
        bW1.pNds + x.ndsW1.length < 2 ^ w ∧ bS1.pNds + x.ndsS1.length < 2 ^ w ∧
        bW2.pNds + x.ndsW2.length < 2 ^ w ∧ bS2.pNds + x.ndsS2.length < 2 ^ w ∧
        bW1.pMeta + 6 < 2 ^ w ∧ bS1.pMeta + 6 < 2 ^ w ∧
        bW2.pMeta + 6 < 2 ^ w ∧ bS2.pMeta + 6 < 2 ^ w ∧
        ro.pIdx12 + 12 < 2 ^ w ∧ ro.pCorners + 8 < 2 ^ w ∧ ro.pOffs + 13 < 2 ^ w ∧
        ro.pFlat + x.capFlat < 2 ^ w ∧ ro.pGlue + 4 < 2 ^ w ∧
        x.banks.xR < 2 ^ w ∧ x.banks.y1 < 2 ^ w ∧ x.banks.x1 < 2 ^ w ∧ x.banks.yR < 2 ^ w ∧
        x.g0 < 2 ^ w ∧ x.g1 < 2 ^ w ∧ x.g2 < 2 ^ w ∧ x.g3 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list pBanks (banksDescList x.banks bp) *
      Assn.list bp.pXb rIn.Xb * Assn.list bp.pYb rIn.Yb *
      Assn.list bp.pInG1 rIn.inG1 * Assn.list bp.pInG2 rIn.inG2 *
      Assn.list bp.pInR x.banks.inR * Assn.list bp.pInL x.banks.inL *
      Assn.list bp.pBMeta [fa, rIn.inG1.length, rIn.inG2.length] *
      Assn.list pW1 [bW1.pPhi, bW1.pNds, bW1.pRing, bW1.pCyc, bW1.pOnC, bW1.pTank, bW1.pCycA,
        bW1.pKept, bW1.pOTN, bW1.pNT0, bW1.pNT1, bW1.pNT2, bW1.pNLab, bW1.pMeta] *
      Assn.list bW1.pNds x.ndsW1 * Assn.list bW1.pMeta x.metaW1 *
      Assn.list pS1 [bS1.pPhi, bS1.pNds, bS1.pRing, bS1.pCyc, bS1.pOnC, bS1.pTank, bS1.pCycA,
        bS1.pKept, bS1.pOTN, bS1.pNT0, bS1.pNT1, bS1.pNT2, bS1.pNLab, bS1.pMeta] *
      Assn.list bS1.pNds x.ndsS1 * Assn.list bS1.pMeta x.metaS1 *
      Assn.list pW2 [bW2.pPhi, bW2.pNds, bW2.pRing, bW2.pCyc, bW2.pOnC, bW2.pTank, bW2.pCycA,
        bW2.pKept, bW2.pOTN, bW2.pNT0, bW2.pNT1, bW2.pNT2, bW2.pNLab, bW2.pMeta] *
      Assn.list bW2.pNds x.ndsW2 * Assn.list bW2.pMeta x.metaW2 *
      Assn.list pS2 [bS2.pPhi, bS2.pNds, bS2.pRing, bS2.pCyc, bS2.pOnC, bS2.pTank, bS2.pCycA,
        bS2.pKept, bS2.pOTN, bS2.pNT0, bS2.pNT1, bS2.pNT2, bS2.pNLab, bS2.pMeta] *
      Assn.list bS2.pNds x.ndsS2 * Assn.list bS2.pMeta x.metaS2 *
      Assn.list pRingOut [ro.pIdx12, ro.pCorners, ro.pOffs, ro.pFlat, ro.pGlue] *
      Assn.free ro.pIdx12 12 * Assn.free ro.pCorners 8 * Assn.free ro.pOffs 13 *
      Assn.free ro.pFlat x.capFlat * Assn.free ro.pGlue 4
  post := fun ⟨x, bp, bW1, bS1, bW2, bS2, ro⟩ args ret =>
    ⨆ (pBanks : ℕ) (pW1 : ℕ) (pS1 : ℕ) (pW2 : ℕ) (pS2 : ℕ) (pRingOut : ℕ),
      let rIn := runRing4Input x
      let edges := lcCrossRing4Edges rIn
      let fa := (x.banks.M_A.faceStep^[x.banks.Ω_g.idxOf x.banks.x1]
        ⟨x.banks.hole_out, x.banks.hHole⟩).1
      ⌜args = [pBanks, pW1, pS1, pW2, pS2, pRingOut, x.g0, x.g1, x.g2, x.g3] ∧
        ret = edges.flatten.length⌝ *
      Assn.list pBanks (banksDescList x.banks bp) *
      Assn.list bp.pXb rIn.Xb * Assn.list bp.pYb rIn.Yb *
      Assn.list bp.pInG1 rIn.inG1 * Assn.list bp.pInG2 rIn.inG2 *
      Assn.list bp.pInR x.banks.inR * Assn.list bp.pInL x.banks.inL *
      Assn.list bp.pBMeta [fa, rIn.inG1.length, rIn.inG2.length] *
      Assn.list pW1 [bW1.pPhi, bW1.pNds, bW1.pRing, bW1.pCyc, bW1.pOnC, bW1.pTank, bW1.pCycA,
        bW1.pKept, bW1.pOTN, bW1.pNT0, bW1.pNT1, bW1.pNT2, bW1.pNLab, bW1.pMeta] *
      Assn.list bW1.pNds x.ndsW1 * Assn.list bW1.pMeta x.metaW1 *
      Assn.list pS1 [bS1.pPhi, bS1.pNds, bS1.pRing, bS1.pCyc, bS1.pOnC, bS1.pTank, bS1.pCycA,
        bS1.pKept, bS1.pOTN, bS1.pNT0, bS1.pNT1, bS1.pNT2, bS1.pNLab, bS1.pMeta] *
      Assn.list bS1.pNds x.ndsS1 * Assn.list bS1.pMeta x.metaS1 *
      Assn.list pW2 [bW2.pPhi, bW2.pNds, bW2.pRing, bW2.pCyc, bW2.pOnC, bW2.pTank, bW2.pCycA,
        bW2.pKept, bW2.pOTN, bW2.pNT0, bW2.pNT1, bW2.pNT2, bW2.pNLab, bW2.pMeta] *
      Assn.list bW2.pNds x.ndsW2 * Assn.list bW2.pMeta x.metaW2 *
      Assn.list pS2 [bS2.pPhi, bS2.pNds, bS2.pRing, bS2.pCyc, bS2.pOnC, bS2.pTank, bS2.pCycA,
        bS2.pKept, bS2.pOTN, bS2.pNT0, bS2.pNT1, bS2.pNT2, bS2.pNLab, bS2.pMeta] *
      Assn.list bS2.pNds x.ndsS2 * Assn.list bS2.pMeta x.metaS2 *
      Assn.list pRingOut [ro.pIdx12, ro.pCorners, ro.pOffs, ro.pFlat, ro.pGlue] *
      Assn.list ro.pIdx12 (lcRing4Idx8 rIn ++ lcRing4B4 rIn) *
      Assn.list ro.pCorners (lcCrossRing4Corners rIn) *
      Assn.list ro.pOffs (csrListOffs edges) *
      Assn.list ro.pFlat edges.flatten *
      Assn.free (ro.pFlat + edges.flatten.length) (x.capFlat - edges.flatten.length) *
      Assn.list ro.pGlue [x.g0, x.g1, x.g2, x.g3]

/-- Cost of `lcRunRing4Out`. -/
def lcRunRing4OutCost (x : RunRing4OutInput) : ℕ :=
  lcCrossRing4ListsCost (runRing4Input x) + 320

end

private lemma list_set4_rep' (a b c d : ℕ) :
    ((((List.replicate 4 0).set 0 a).set 1 b).set 2 c).set 3 d = [a, b, c, d] := rfl

set_option maxHeartbeats 1500000 in
public theorem lcRunCrossBanks_meets {w : ℕ} {p : Program} {fn crossBanks : ℕ}
    (hp : p.procs[fn]? = some (lcRunCrossBanks crossBanks))
    (hcb : Meets w p crossBanks ((lcCrossBanksSpec w).withCost fun x _ => lcCrossBanksCost x)) :
    Meets w p fn ((lcRunCrossBanksSpec w).withCost fun x _ => lcRunCrossBanksCost x.1) := by
  sep_enter ⟨x, bp, mA⟩ with hab hbl hpBk hpMA hpOm hpX hpY hpR hpL hpT0 hpT1 hpLO hpXb hpYb hpG1 hpG2
    hpOC hpLm hpBM h2Om hx0 hx1 hxR hy1 hyR hw24
  dsimp only [lcRunCrossBanksCost] at *
  refine se_hide_mask [true, true] fun Hrest hHrest => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hHrest ⊢
  sep_apply (show Assn.list pBanks (banksDescList x bp) =
      Assn.list pBanks [bp.pOmG, x.Ω_g.length, x.x0, x.x1, x.xR, x.y1, x.yR, bp.pInX,
        x.inX.length, bp.pInY, x.inY.length, bp.pInR, x.inR.length, bp.pInL, x.inL.length,
        x.hole_out, bp.pLOm, bp.pXb, bp.pYb, bp.pInG1, bp.pInG2, bp.pOmC, bp.pLam, bp.pBMeta]
      from rfl)
  iterate 26 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpOmG hlenOmG hx0_1 hx1_1 hxR_1 hy1_1 hyR_1 hpInX hlenInX hpInY hlenInY hpInR hlenInR hpInL hlenInL hholeOut hpLOm hpXb_1 hpYb_1 hpInG1 hpInG2 hpOmC hpLam hpBMeta hpT0A hpT1A
  subst pOmG lenOmG x0 x1 xR y1 yR pInX lenInX pInY lenInY pInR lenInR pInL lenInL holeOut pLOm pXb pYb pInG1 pInG2 pOmC pLam pBMeta pT0A pT1A
  sep_apply (show Assn.list pBanks [bp.pOmG, x.Ω_g.length, x.x0, x.x1, x.xR, x.y1, x.yR, bp.pInX,
        x.inX.length, bp.pInY, x.inY.length, bp.pInR, x.inR.length, bp.pInL, x.inL.length,
        x.hole_out, bp.pLOm, bp.pXb, bp.pYb, bp.pInG1, bp.pInG2, bp.pOmC, bp.pLam, bp.pBMeta] =
      Assn.list pBanks (banksDescList x bp) from rfl)
  refine se_unpack_idx 2 rfl hHrest ?_; clear hHrest
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  sep_step from x
  sep_run

set_option maxHeartbeats 1500000 in
public theorem lcRunCrossPaths_meets {w : ℕ} {p : Program} {fn crossPaths : ℕ}
    (hp : p.procs[fn]? = some (lcRunCrossPaths crossPaths))
    (hcp : Meets w p crossPaths ((lcCrossChordPathsSpec w).withCost fun x _ => lcCrossChordPathsCost x)) :
    Meets w p fn ((lcRunCrossPathsSpec w).withCost fun x _ => lcRunCrossPathsCost x.1) := by
  sep_enter ⟨x, pp⟩ with hCiE hCiPos hRXaV hRYaV hRXbV hRYbV haxA hfXAV hfXAE hayA hfYAV hfYAE
    haxB hfXBV hfXBE hayB hfYBV hfYBE huA hvA huB hvB hW1V hW1E hW2V hW2E hpPa
    hpCiV hpCiE hpOmM hpRM hpRXaV hpRXaE hpRYaV hpRYaE hpRXbV hpRXbE hpRYbV hpRYbE
    hpAGV hpAGE hpAWV hpAWE hpW1V hpW1E hpW2V hpW2E hpPL h2Ci hw27
  dsimp only [lcRunCrossPathsCost] at *
  refine se_hide_mask [true] fun Hrest hHrest => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hHrest ⊢
  sep_apply (show Assn.list pPaths (pathsDescList x pp) =
      Assn.list pPaths [x.nG, pp.pCiV, pp.pCiE, x.Ci.verts.length, pp.pOmM,
        pp.pRXaV, x.radXa.verts.length, pp.pRXaE, pp.pRYaV, x.radYa.verts.length, pp.pRYaE,
        pp.pRXbV, x.radXb.verts.length, pp.pRXbE, pp.pRYbV, x.radYb.verts.length, pp.pRYbE,
        pp.pRingM, pp.pArcGV, pp.pArcGE, pp.pArcWV, pp.pArcWE,
        pp.pW1V, pp.pW1E, pp.pW2V, pp.pW2E, pp.pPLen] from rfl)
  iterate 27 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnG hpCiV_1 hpCiE_1 hlenCi hpOmM_1 hpRXaV_1 hlenRXa hpRXaE_1 hpRYaV_1 hlenRYa hpRYaE_1 hpRXbV_1 hlenRXb hpRXbE_1 hpRYbV_1 hlenRYb hpRYbE_1 hpRingM hpArcGV hpArcGE hpArcWV hpArcWE hpW1V_1 hpW1E_1 hpW2V_1 hpW2E_1 hpPLen
  subst nG pCiV pCiE lenCi pOmM pRXaV lenRXa pRXaE pRYaV lenRYa pRYaE pRXbV lenRXb pRXbE pRYbV lenRYb pRYbE pRingM pArcGV pArcGE pArcWV pArcWE pW1V pW1E pW2V pW2E pPLen
  sep_apply (show Assn.list pPaths [x.nG, pp.pCiV, pp.pCiE, x.Ci.verts.length, pp.pOmM,
        pp.pRXaV, x.radXa.verts.length, pp.pRXaE, pp.pRYaV, x.radYa.verts.length, pp.pRYaE,
        pp.pRXbV, x.radXb.verts.length, pp.pRXbE, pp.pRYbV, x.radYb.verts.length, pp.pRYbE,
        pp.pRingM, pp.pArcGV, pp.pArcGE, pp.pArcWV, pp.pArcWE,
        pp.pW1V, pp.pW1E, pp.pW2V, pp.pW2E, pp.pPLen] =
      Assn.list pPaths (pathsDescList x pp) from rfl)
  refine se_unpack_idx 1 rfl hHrest ?_; clear hHrest
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  sep_step from x
  sep_run

set_option maxHeartbeats 1500000 in
public theorem lcRevRailB_meets {w : ℕ} {p : Program} {fn copyRev : ℕ}
    (hp : p.procs[fn]? = some (lcRevRailB copyRev))
    (hcr : Meets w p copyRev ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lcRevRailBSpec w).withCost fun x _ => lcRevRailBCost x.2.1.verts.length) := by
  sep_enter ⟨railA, railB, fRect, rp⟩ with hRbE hpRl hpRbV hpRbE hpRbRV hpRbRE hw9
  dsimp only [lcRevRailBCost, railsDescList] at *
  sep_step; sep_step; sep_step; sep_step; sep_step
  have h1 : pRbV = rp.pRbV := hpRbV_1; subst h1
  have h2 : lenRbV = railB.verts.length := hlenRbV; subst h2
  have h3 : pRbE = rp.pRbE := hpRbE_1; subst h3
  have h4 : pRbRV = rp.pRbRV := hpRbRV_1; subst h4
  have h5 : pRbRE = rp.pRbRE := hpRbRE_1; subst h5
  have hrepV : (List.replicate railB.verts.length 0).length = railB.verts.length := List.length_replicate
  have hrepE : (List.replicate railB.edges.length 0).length = railB.edges.length := List.length_replicate
  sep_apply (show Assn.free rp.pRbRV railB.verts.length =
    Assn.list rp.pRbRV (List.replicate railB.verts.length 0) by simp [Assn.free])
  sep_apply (show Assn.free rp.pRbRE railB.edges.length =
    Assn.list rp.pRbRE (List.replicate railB.edges.length 0) by simp [Assn.free])
  sep_step from (⟨railB.verts, 0, railB.verts.length, List.replicate railB.verts.length 0, 0, 1⟩ :
    CopyRevSliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, List.drop_zero, List.take_length,
    List.take_zero, List.nil_append, List.drop_replicate, Nat.zero_add, Nat.sub_self,
    List.replicate_zero, List.append_nil]
  sep_step from (⟨railB.edges, 0, railB.edges.length, List.replicate railB.edges.length 0, 0, 1⟩ :
    CopyRevSliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, List.drop_zero, List.take_length,
    List.take_zero, List.nil_append, List.drop_replicate, Nat.zero_add, Nat.sub_self,
    List.replicate_zero, List.append_nil]
  dsimp only [lcCopyRevSliceCost]
  sep_run

set_option maxHeartbeats 1500000 in
public theorem lcRunRing4Out_meets {w : ℕ} {p : Program} {fn ringLists : ℕ}
    (hp : p.procs[fn]? = some (lcRunRing4Out ringLists))
    (hrl : Meets w p ringLists ((lcCrossRing4ListsSpec w).withCost fun x _ => lcCrossRing4ListsCost x)) :
    Meets w p fn ((lcRunRing4OutSpec w).withCost fun x _ => lcRunRing4OutCost x.1) := by
  sep_enter ⟨x, bp, bW1, bS1, bW2, bS2, ro⟩ with hW1_2 hS1_2 hW2_2 hS2_2 hMW1L hMW1_5 hMS1L hMS1_5 hMW2L hMW2_5 hMS2L hMS2_5
    hW20 hS10 hW1L hS2L hW10 hS1L hW2L hS20 hcapF
    hpBk hpW1 hpS1 hpW2 hpS2 hpRO hpXb hpYb hpG1 hpG2 hpR hpL hpBM
    hpW1N hpS1N hpW2N hpS2N hpW1M hpS1M hpW2M hpS2M hpI12 hpCo hpOf hpFl hpGl
    hxR hy1 hx1 hyR hg0 hg1 hg2 hg3 hw24
  dsimp only [lcRunRing4OutCost] at *
  wr_set rIn := runRing4Input x with hrIn
  have hXbL : rIn.Xb.length = x.banks.inX.length + 2 := by simp [rIn, runRing4Input]
  have hYbL : rIn.Yb.length = x.banks.inY.length + 2 := by simp [rIn, runRing4Input]
  have hXb2 : 2 ≤ rIn.Xb.length := by wr_omega
  have hYb2 : 2 ≤ rIn.Yb.length := by wr_omega
  have hW1_5 : x.metaW1[5]'(by wr_omega) = x.ndsW1.length := by
    have := List.getElem?_eq_getElem (l := x.metaW1) (i := 5) (by wr_omega)
    rw [hMW1_5] at this; exact Option.some.inj this.symm
  have hS1_5 : x.metaS1[5]'(by wr_omega) = x.ndsS1.length := by
    have := List.getElem?_eq_getElem (l := x.metaS1) (i := 5) (by wr_omega)
    rw [hMS1_5] at this; exact Option.some.inj this.symm
  have hW2_5 : x.metaW2[5]'(by wr_omega) = x.ndsW2.length := by
    have := List.getElem?_eq_getElem (l := x.metaW2) (i := 5) (by wr_omega)
    rw [hMW2_5] at this; exact Option.some.inj this.symm
  have hS2_5 : x.metaS2[5]'(by wr_omega) = x.ndsS2.length := by
    have := List.getElem?_eq_getElem (l := x.metaS2) (i := 5) (by wr_omega)
    rw [hMS2_5] at this; exact Option.some.inj this.symm
  -- Phase 1: 15 loads from `pBanks` (index 0) over 2 atoms
  refine se_hide_mask [true] fun H1 hH1 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH1 ⊢
  sep_apply (show Assn.list pBanks (banksDescList x.banks bp) =
      Assn.list pBanks [bp.pOmG, x.banks.Ω_g.length, x.banks.x0, x.banks.x1, x.banks.xR, x.banks.y1,
        x.banks.yR, bp.pInX, x.banks.inX.length, bp.pInY, x.banks.inY.length, bp.pInR,
        x.banks.inR.length, bp.pInL, x.banks.inL.length, x.banks.hole_out, bp.pLOm, bp.pXb, bp.pYb,
        bp.pInG1, bp.pInG2, bp.pOmC, bp.pLam, bp.pBMeta] from rfl)
  iterate 15 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hxR_1 hy1_1 hx1_1 hyR_1 hlenInX hlenInY hpInR hlenInR hpInL hlenInL hpXb_1 hpYb_1 hpInG1 hpInG2 hpBMeta
  subst xR y1 x1 yR lenInX lenInY pInR lenInR pInL lenInL pXb pYb pInG1 pInG2 pBMeta
  sep_apply (show Assn.list pBanks [bp.pOmG, x.banks.Ω_g.length, x.banks.x0, x.banks.x1, x.banks.xR, x.banks.y1,
        x.banks.yR, bp.pInX, x.banks.inX.length, bp.pInY, x.banks.inY.length, bp.pInR,
        x.banks.inR.length, bp.pInL, x.banks.inL.length, x.banks.hole_out, bp.pLOm, bp.pXb, bp.pYb,
        bp.pInG1, bp.pInG2, bp.pOmC, bp.pLam, bp.pBMeta] =
      Assn.list pBanks (banksDescList x.banks bp) from rfl)
  refine se_unpack_idx 1 rfl hH1 ?_; clear hH1
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Phase 2: 2 loads from `pBMeta` + 5 from `pRingOut` + 4 stores to `pGlue` over 4 atoms
  refine se_hide_mask
    [false, false, false, false, false, false, false, true,
     false, false, false, false, false, false, false, false, false, false, false, false,
     true, false, false, false, false, true] fun H2 hH2 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH2 ⊢
  iterate 7 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlenG1 hlenG2 hpIdx12 hpCorn hpOffs hpFlat hpGlue
  subst lenG1 lenG2 pIdx12 pCorn pOffs pFlat pGlue
  sep_apply (show Assn.free ro.pGlue 4 = Assn.list ro.pGlue (List.replicate 4 0) by simp [Assn.free])
  iterate 4 sep_step
  rw [list_set4_rep']
  refine se_unpack_idx 3 rfl hH2 ?_; clear hH2
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Phase 3: 12 loads from W1/S1/W2/S2 descriptors & metas over 9 atoms
  refine se_hide_mask
    [false, false, false, false, false, false, false, false, false, false,
     true, false, true, true, false, true, true, false, true, true, false, true,
     false, false, false, false] fun H3 hH3 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH3 ⊢
  sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpW1Nds hpW1Meta
  subst pW1Nds pW1Meta
  sep_step; rw [hW1_5] at hlenW1N; subst lenW1N
  sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpS1Nds hpS1Meta
  subst pS1Nds pS1Meta
  sep_step; rw [hS1_5] at hlenS1N; subst lenS1N
  sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpW2Nds hpW2Meta
  subst pW2Nds pW2Meta
  sep_step; rw [hW2_5] at hlenW2N; subst lenW2N
  sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpS2Nds hpS2Meta
  subst pS2Nds pS2Meta
  sep_step; rw [hS2_5] at hlenS2N; subst lenS2N
  refine se_unpack_idx 8 rfl hH3 ?_; clear hH3
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  refine se_hide_mask (List.replicate 12 false ++ List.replicate 14 true) fun Hdead hHdead => ?_
  dsimp only [listFilterBy, List.replicate, List.cons_append, List.nil_append] at hHdead ⊢
  sep_apply (show Assn.free ro.pFlat x.capFlat = Assn.free ro.pFlat rIn.capFlat by rfl)
  have : 2 ≤ rIn.ndsW1.length := hW1_2
  have : 2 ≤ rIn.ndsS1.length := hS1_2
  have : 2 ≤ rIn.ndsW2.length := hW2_2
  have : 2 ≤ rIn.ndsS2.length := hS2_2
  have : (lcCrossRing4Edges rIn).flatten.length ≤ rIn.capFlat := hcapF
  have : bp.pInR + rIn.inR.length < 2 ^ w := hpR
  have : bp.pInL + rIn.inL.length < 2 ^ w := hpL
  have : bW1.pNds + rIn.ndsW1.length < 2 ^ w := hpW1N
  have : bS1.pNds + rIn.ndsS1.length < 2 ^ w := hpS1N
  have : bW2.pNds + rIn.ndsW2.length < 2 ^ w := hpW2N
  have : bS2.pNds + rIn.ndsS2.length < 2 ^ w := hpS2N
  have : ro.pFlat + rIn.capFlat < 2 ^ w := hpFl
  have : rIn.xR < 2 ^ w := hxR
  have : rIn.y1 < 2 ^ w := hy1
  have : rIn.x1 < 2 ^ w := hx1
  have : rIn.yR < 2 ^ w := hyR
  sep_step from rIn
  sep_apply (show Assn.free (ro.pFlat + (lcCrossRing4Edges rIn).flatten.length)
      (rIn.capFlat - (lcCrossRing4Edges rIn).flatten.length) =
    Assn.free (ro.pFlat + (lcCrossRing4Edges rIn).flatten.length)
      (x.capFlat - (lcCrossRing4Edges rIn).flatten.length) by rfl)
  refine se_unpack_idx 0 rfl hHdead ?_; clear hHdead
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  sep_run

end MinorDecomp
