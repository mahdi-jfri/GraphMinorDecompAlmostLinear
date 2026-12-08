/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsDefs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Glue Procedures for Chord Pieces: Part A (`lcBuildChordPiecesA`)

First half of `lcBuildChordPieces` (calls C1–C3):
1. `lcRunCrossBanks`: builds `Xb`, `Yb`, `inG1`, `inG2`, `Ωc`, `Λ`, and walks `fa`.
2. `lcRunCrossPaths`: traces the two cross chord paths `pathW1` and `pathW2` and stores their
   edge counts in `pp.pPLen`.
3. `lcRevRailB`: reverses `railB.verts` and `railB.edges` for piece `S2`.

Returns `fa`, leaving the populated boundaries, paths, reversed-path, and `M_A` bundles ready for
`lcBuildChordPiecesB`.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest

@[expose] public section

/-- First half of `lcBuildChordPieces`: runs `lcRunCrossBanks`, `lcRunCrossPaths`, and
`lcRevRailB`, returning the boundary flag `fa`. -/
wram_def lcBuildChordPiecesA (runCrossBanks runCrossPaths revRailB : ℕ)
    (pBanks, pPaths, pRails, pMapA) {
  fa := runCrossBanks(pBanks, pMapA)
  eW1 := runCrossPaths(pPaths)
  r0 := revRailB(pRails)
  return fa
}

/-- Specification of `lcBuildChordPiecesA`: transitions boundaries, paths, and paths from pre-owned
to post-owned bundles while preserving `M_A`, and returns `fa`. -/
def lcBuildChordPiecesASpec (w : ℕ) : Spec (BuildChordPiecesInput × BuildChordPiecesPtrs) where
  pre := fun ⟨x, ptrs⟩ args =>
    ⨆ (pBanks : ℕ) (pPaths : ℕ) (pRails : ℕ) (pMapA : ℕ),
      ⌜args = [pBanks, pPaths, pRails, pMapA] ∧
        lcBanksValid w x.banks pBanks ptrs.bp ∧
        lcPathsValid w x.paths pPaths ptrs.pp ∧
        x.railB.edges.length + 1 = x.railB.verts.length ∧
        pRails + 9 < 2 ^ w ∧ pMapA + 8 < 2 ^ w ∧
        ptrs.rp.pRbV + x.railB.verts.length < 2 ^ w ∧
        ptrs.rp.pRbE + x.railB.edges.length < 2 ^ w ∧
        ptrs.rp.pRbRV + x.railB.verts.length < 2 ^ w ∧
        ptrs.rp.pRbRE + x.railB.edges.length < 2 ^ w ∧
        ptrs.mA.pT0 + x.banks.M_A.F < 2 ^ w ∧
        ptrs.mA.pT1 + x.banks.M_A.F < 2 ^ w ∧
        27 < 2 ^ w⌝ *
      lcBanksOwnPre x.banks pBanks ptrs.bp *
      lcPathsOwnPre x.paths pPaths ptrs.pp *
      lcRailsOwnPre x.railA x.railB x.f_rect pRails ptrs.rp *
      lcMapAOwn x pMapA ptrs.mA
  post := fun ⟨x, ptrs⟩ args ret =>
    ⨆ (pBanks : ℕ) (pPaths : ℕ) (pRails : ℕ) (pMapA : ℕ),
      let fa := (x.banks.M_A.faceStep^[x.banks.Ω_g.idxOf x.banks.x1]
        ⟨x.banks.hole_out, x.banks.hHole⟩).1
      ⌜args = [pBanks, pPaths, pRails, pMapA] ∧ ret = fa⌝ *
      lcBanksOwnPost x.banks pBanks ptrs.bp *
      lcPathsOwnPost x.paths pPaths ptrs.pp *
      lcRailsOwnPost x.railA x.railB x.f_rect pRails ptrs.rp *
      lcMapAOwn x pMapA ptrs.mA

/-- Cost of `lcBuildChordPiecesA`: linear in total boundaries, paths, and `railB` sizes. -/
def lcBuildChordPiecesACost (x : BuildChordPiecesInput) : ℕ :=
  lcRunCrossBanksCost x.banks +
    lcRunCrossPathsCost x.paths +
    lcRevRailBCost x.railB.verts.length + 120

end

set_option maxHeartbeats 800000 in
public theorem lcBuildChordPiecesA_meets {w : ℕ} {p : Program}
    {fn runCrossBanks runCrossPaths revRailB : ℕ}
    (hp : p.procs[fn]? = some (lcBuildChordPiecesA runCrossBanks runCrossPaths revRailB))
    (hcb : Meets w p runCrossBanks ((lcRunCrossBanksSpec w).withCost fun x _ =>
      lcRunCrossBanksCost x.1))
    (hcp : Meets w p runCrossPaths ((lcRunCrossPathsSpec w).withCost fun x _ =>
      lcRunCrossPathsCost x.1))
    (hrb : Meets w p revRailB ((lcRevRailBSpec w).withCost fun x _ =>
      lcRevRailBCost x.2.1.verts.length)) :
    Meets w p fn ((lcBuildChordPiecesASpec w).withCost fun x _ =>
      lcBuildChordPiecesACost x.1) := by
  sep_enter ⟨x, ptrs⟩ with hBk hPa hRbE hpRl hpMA hpRbV hpRbE hpRbRV hpRbRE hpT0A hpT1A hw27
  dsimp only [lcBuildChordPiecesACost] at *
  -- Box idle bundles before Call 1
  sep_apply (lcSepBox_eq (lcPathsOwnPre x.paths pPaths ptrs.pp)).symm
  sep_apply (lcSepBox_eq (lcRailsOwnPre x.railA x.railB x.f_rect pRails ptrs.rp)).symm
  -- Call 1: runCrossBanks
  rcases hBk with ⟨hab, hbl, hpBk, hpOmG, hpInX, hpInY, hpInR, hpInL, hpLOm, hpXb, hpYb,
    hpInG1, hpInG2, hpOmC, hpLam, hpBM, h2Om, hx0, hx1, hxR, hy1, hyR⟩
  sep_apply lcBanksOwnPre.eq_def x.banks pBanks ptrs.bp
  sep_apply lcMapAOwn.eq_def x pMapA ptrs.mA
  sep_apply (lcSepBox_eq (lcMapARestOwn x ptrs.mA)).symm
  sep_apply lcMapAT01Own.eq_def x.banks.M_A pMapA ptrs.mA
  sep_step from (x.banks, ptrs.bp, ptrs.mA)
  clear hab hbl hpBk hpOmG hpInX hpInY hpInR hpInL hpLOm hpXb hpYb
    hpInG1 hpInG2 hpOmC hpLam hpBM h2Om hx0 hx1 hxR hy1 hyR hpMA hpT0A hpT1A
  let L_Ω := x.banks.Ω_g.rotate (x.banks.Ω_g.idxOf x.banks.x0)
  let a0 := L_Ω.idxOf x.banks.x1
  let b0 := L_Ω.idxOf x.banks.y1
  let Xb := [x.banks.x1] ++ x.banks.inX ++ [x.banks.xR]
  let Yb := [x.banks.y1] ++ x.banks.inY.reverse ++ [x.banks.yR]
  let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
  let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
  let faV := (x.banks.M_A.faceStep^[x.banks.Ω_g.idxOf x.banks.x1] ⟨x.banks.hole_out, x.banks.hHole⟩).1
  sep_apply (lcBanksRestPost.eq_def x.banks ptrs.bp L_Ω inG1 inG2).symm
  sep_apply (lcBanksRing4Post.eq_def x.banks ptrs.bp Xb Yb inG1 inG2 faV).symm
  sep_apply (show
    Assn.list pBanks (banksDescList x.banks ptrs.bp) *
    Assn.list ptrs.bp.pOmC (Xb ++ inG1 ++ Yb ++ inG2) *
    Assn.list ptrs.bp.pLam (Xb ++ x.banks.inR ++ Yb.reverse ++ x.banks.inL) *
    lcBanksRing4Post x.banks ptrs.bp Xb Yb inG1 inG2 faV *
    lcBanksRestPost x.banks ptrs.bp L_Ω inG1 inG2 =
    lcBanksOwnPost x.banks pBanks ptrs.bp by rfl)
  sep_apply (lcSepBox_eq (lcBanksOwnPost x.banks pBanks ptrs.bp)).symm
  sep_apply (lcMapAT01Own.eq_def x.banks.M_A pMapA ptrs.mA).symm
  sep_apply lcSepBox_eq (lcMapARestOwn x ptrs.mA)
  sep_apply (lcMapAOwn.eq_def x pMapA ptrs.mA).symm
  sep_apply (lcSepBox_eq (lcMapAOwn x pMapA ptrs.mA)).symm
  -- Call 2: runCrossPaths
  rcases hPa with ⟨hCiE, hCiPos, hRXaV, hRYaV, hRXbV, hRYbV, haxA, hfXAV, hfXAE, hayA, hfYAV, hfYAE,
    haxB, hfXBV, hfXBE, hayB, hfYBV, hfYBE, huA, hvA, huB, hvB, hW1VL, hW1EL, hW2VL, hW2EL,
    hpPa, hpCiV, hpCiE, hpOmM, hpRM, hpRXaV, hpRXaE, hpRYaV, hpRYaE, hpRXbV, hpRXbE, hpRYbV, hpRYbE,
    hpAGV, hpAGE, hpAWV, hpAWE, hpW1V, hpW1E, hpW2V, hpW2E, hpPL, h2Ci⟩
  sep_apply lcSepBox_eq (lcPathsOwnPre x.paths pPaths ptrs.pp)
  sep_apply lcPathsOwnPre.eq_def x.paths pPaths ptrs.pp
  sep_step from (x.paths, ptrs.pp)
  clear hCiE hCiPos hRXaV hRYaV hRXbV hRYbV haxA hfXAV hfXAE hayA hfYAV hfYAE
    haxB hfXBV hfXBE hayB hfYBV hfYBE huA hvA huB hvB hW1VL hW1EL hW2VL hW2EL
    hpPa hpCiV hpCiE hpOmM hpRM hpRXaV hpRXaE hpRYaV hpRYaE hpRXbV hpRXbE hpRYbV hpRYbE
    hpAGV hpAGE hpAWV hpAWE hpW1V hpW1E hpW2V hpW2E hpPL h2Ci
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
  sep_apply (lcPathsW1W2Post.eq_def x.paths pPaths ptrs.pp pathW1 pathW2).symm
  sep_apply (lcPathsRestPost.eq_def x.paths ptrs.pp rMask arcG arcW pathW1 pathW2).symm
  sep_apply (show lcPathsW1W2Post x.paths pPaths ptrs.pp pathW1 pathW2 *
    lcPathsRestPost x.paths ptrs.pp rMask arcG arcW pathW1 pathW2 =
    lcPathsOwnPost x.paths pPaths ptrs.pp by rfl)
  sep_apply (lcSepBox_eq (lcPathsOwnPost x.paths pPaths ptrs.pp)).symm
  -- Call 3: revRailB
  sep_apply lcSepBox_eq (lcRailsOwnPre x.railA x.railB x.f_rect pRails ptrs.rp)
  sep_apply lcRailsOwnPre.eq_def x.railA x.railB x.f_rect pRails ptrs.rp
  sep_step from (x.railA, x.railB, x.f_rect, ptrs.rp)
  sep_apply (lcRailsOwnPost.eq_def x.railA x.railB x.f_rect pRails ptrs.rp).symm
  -- Unbox and return fa
  sep_apply lcSepBox_eq (lcBanksOwnPost x.banks pBanks ptrs.bp)
  sep_apply lcSepBox_eq (lcPathsOwnPost x.paths pPaths ptrs.pp)
  sep_apply lcSepBox_eq (lcMapAOwn x pMapA ptrs.mA)
  sep_step

end MinorDecomp
