/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsPartA
public import MinorDecomp.Nest.BandAlgoGlueChordsPartB
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Glue Procedures for Chord Pieces: Main Driver (`lcBuildChordPieces`)

Top-level Word-RAM driver `lcBuildChordPieces` combining:
1. `lcBuildChordPiecesA` (boundaries, cross chord paths, reversed `railB`), returning `fa`.
2. `lcBuildChordPiecesB` (the four chord pieces `W1, S1, W2, S2`, the four glue flags,
   the cycle-4 corners, and the 12 cycle-4 edge lists), returning `edges12.flatten.length`.

All six intermediate stages run deterministically in linear time in the total input size.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest

@[expose] public section

/-- Top-level driver: builds the boundaries, cross chord paths, reversed `railB`,
all four chord pieces (`W1, S1, W2, S2`), and the cycle-4 output (corners, 12 edge lists,
and 4 glue flags) via `lcBuildChordPiecesA` followed by `lcBuildChordPiecesB`. -/
wram_def lcBuildChordPieces (runA runB : ℕ)
    (pBanks, pPaths, pRails, pMapA, pMapR, pW1, pS1, pW2, pS2, pRingOut) {
  fa := runA(pBanks, pPaths, pRails, pMapA)
  tot := runB(pBanks, pPaths, pRails, pMapA, pMapR, pW1, pS1, pW2, pS2, pRingOut, fa)
  return tot
}

/-- Specification of `lcBuildChordPieces`: populates boundaries, chord paths, reversed
`railB`, all four chord pieces (`W1, S1, W2, S2`), and the cycle-4 output (8 corners,
12 flattened edge lists with prefix offsets, and `[g0, g1, g2, g3]`), returning
`edges12.flatten.length`. -/
def lcBuildChordPiecesSpec (w : ℕ) : Spec (BuildChordPiecesInput × BuildChordPiecesPtrs) where
  pre := fun ⟨x, ptrs⟩ args =>
    ⨆ (pBanks : ℕ) (pPaths : ℕ) (pRails : ℕ) (pMapA : ℕ) (pMapR : ℕ)
      (pW1 : ℕ) (pS1 : ℕ) (pW2 : ℕ) (pS2 : ℕ) (pRingOut : ℕ),
      let dA := twoPiecesADerived (buildChordPiecesTwoA x)
      let dR := twoPiecesRDerived (buildChordPiecesTwoR x)
      let inW1 := dA.2.2.2.2.1
      let inW2 := dA.2.2.2.2.2
      let inS1 := dR.2.1
      let inS2 := dR.2.2
      ⌜args = [pBanks, pPaths, pRails, pMapA, pMapR, pW1, pS1, pW2, pS2, pRingOut] ∧
        lcBuildChordPiecesValid w x ptrs pBanks pPaths pRails pMapA pMapR
          pW1 pS1 pW2 pS2 pRingOut⌝ *
      lcBanksOwnPre x.banks pBanks ptrs.bp *
      lcPathsOwnPre x.paths pPaths ptrs.pp *
      lcRailsOwnPre x.railA x.railB x.f_rect pRails ptrs.rp *
      lcMapAOwn x pMapA ptrs.mA *
      lcMapROwn x pMapR ptrs.mR *
      lcPieceBufOwnPre inW1 pW1 ptrs.bW1 *
      lcPieceBufOwnPre inS1 pS1 ptrs.bS1 *
      lcPieceBufOwnPre inW2 pW2 ptrs.bW2 *
      lcPieceBufOwnPre inS2 pS2 ptrs.bS2 *
      lcRingOutOwnPre x.capFlat pRingOut ptrs.ro
  post := fun ⟨x, ptrs⟩ args ret =>
    ⨆ (pBanks : ℕ) (pPaths : ℕ) (pRails : ℕ) (pMapA : ℕ) (pMapR : ℕ)
      (pW1 : ℕ) (pS1 : ℕ) (pW2 : ℕ) (pS2 : ℕ) (pRingOut : ℕ),
      let dA := twoPiecesADerived (buildChordPiecesTwoA x)
      let dR := twoPiecesRDerived (buildChordPiecesTwoR x)
      let inW1 := dA.2.2.2.2.1
      let inW2 := dA.2.2.2.2.2
      let inS1 := dR.2.1
      let inS2 := dR.2.2
      let rIn := runRing4Input (buildChordPiecesRingOut x)
      ⌜args = [pBanks, pPaths, pRails, pMapA, pMapR, pW1, pS1, pW2, pS2, pRingOut] ∧
        ret = (lcCrossRing4Edges rIn).flatten.length⌝ *
      lcBanksOwnPost x.banks pBanks ptrs.bp *
      lcPathsOwnPost x.paths pPaths ptrs.pp *
      lcRailsOwnPost x.railA x.railB x.f_rect pRails ptrs.rp *
      lcMapAOwn x pMapA ptrs.mA *
      lcMapROwn x pMapR ptrs.mR *
      lcPieceBufOwnPost inW1 pW1 ptrs.bW1 *
      lcPieceBufOwnPost inS1 pS1 ptrs.bS1 *
      lcPieceBufOwnPost inW2 pW2 ptrs.bW2 *
      lcPieceBufOwnPost inS2 pS2 ptrs.bS2 *
      lcRingOutOwnPost x pRingOut ptrs.ro

/-- Cost of `lcBuildChordPieces`: linear in total input size. -/
noncomputable def lcBuildChordPiecesCost (x : BuildChordPiecesInput) : ℕ :=
  lcBuildChordPiecesACost x + lcBuildChordPiecesBCost x + 80

end

private lemma lcBuildChordPiecesValid_forA {w : ℕ} {x : BuildChordPiecesInput}
    {ptrs : BuildChordPiecesPtrs}
    {pBanks pPaths pRails pMapA pMapR pW1 pS1 pW2 pS2 pRingOut : ℕ}
    (h : lcBuildChordPiecesValid w x ptrs pBanks pPaths pRails pMapA pMapR
      pW1 pS1 pW2 pS2 pRingOut) :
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
    27 < 2 ^ w := by
  rcases h with ⟨hBk, hPa, hRM, _, _, _, _, _, hw27⟩
  rcases hRM with ⟨_, hRbE, hpRl, hpMA, _, _, _, hpRbV, hpRbE, hpRbRV, hpRbRE,
    _, _, _, hpT0A, hpT1A, _, _, _, _, _, _, _, _, _⟩
  exact ⟨hBk, hPa, hRbE, hpRl, hpMA, hpRbV, hpRbE, hpRbRV, hpRbRE, hpT0A, hpT1A, hw27⟩

set_option maxHeartbeats 600000 in
public theorem lcBuildChordPieces_meets {w : ℕ} {p : Program}
    {fn runA runB : ℕ}
    (hp : p.procs[fn]? = some (lcBuildChordPieces runA runB))
    (hA : Meets w p runA ((lcBuildChordPiecesASpec w).withCost fun x _ =>
      lcBuildChordPiecesACost x.1))
    (hB : Meets w p runB ((lcBuildChordPiecesBSpec w).withCost fun x _ =>
      lcBuildChordPiecesBCost x.1)) :
    Meets w p fn ((lcBuildChordPiecesSpec w).withCost fun x _ =>
      lcBuildChordPiecesCost x.1) := by
  sep_enter ⟨x, ptrs⟩ with hVal
  dsimp only [lcBuildChordPiecesCost] at *
  obtain ⟨hBk, hPa, hRbE, hpRl, hpMA, hpRbV, hpRbE, hpRbRV, hpRbRE, hpT0A, hpT1A, hw27⟩ :=
    lcBuildChordPiecesValid_forA hVal
  -- Box the 6 bundles idle during Call 1 (`runA`)
  sep_apply (lcSepBox_eq (lcMapROwn x pMapR ptrs.mR)).symm
  sep_apply (lcSepBox_eq (lcPieceBufOwnPre
    (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.1 pW1 ptrs.bW1)).symm
  sep_apply (lcSepBox_eq (lcPieceBufOwnPre
    (twoPiecesRDerived (buildChordPiecesTwoR x)).2.1 pS1 ptrs.bS1)).symm
  sep_apply (lcSepBox_eq (lcPieceBufOwnPre
    (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.2 pW2 ptrs.bW2)).symm
  sep_apply (lcSepBox_eq (lcPieceBufOwnPre
    (twoPiecesRDerived (buildChordPiecesTwoR x)).2.2 pS2 ptrs.bS2)).symm
  sep_apply (lcSepBox_eq (lcRingOutOwnPre x.capFlat pRingOut ptrs.ro)).symm
  -- Call 1: lcBuildChordPiecesA
  sep_step from (x, ptrs)
  clear hBk hPa hRbE hpRl hpMA hpRbV hpRbE hpRbRV hpRbRE hpT0A hpT1A hw27
  -- Unbox the 6 bundles for Call 2 (`runB`)
  sep_apply lcSepBox_eq (lcMapROwn x pMapR ptrs.mR)
  sep_apply lcSepBox_eq (lcPieceBufOwnPre
    (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.1 pW1 ptrs.bW1)
  sep_apply lcSepBox_eq (lcPieceBufOwnPre
    (twoPiecesRDerived (buildChordPiecesTwoR x)).2.1 pS1 ptrs.bS1)
  sep_apply lcSepBox_eq (lcPieceBufOwnPre
    (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.2 pW2 ptrs.bW2)
  sep_apply lcSepBox_eq (lcPieceBufOwnPre
    (twoPiecesRDerived (buildChordPiecesTwoR x)).2.2 pS2 ptrs.bS2)
  sep_apply lcSepBox_eq (lcRingOutOwnPre x.capFlat pRingOut ptrs.ro)
  -- Call 2: lcBuildChordPiecesB
  have hfa' : fa = (twoPiecesADerived (buildChordPiecesTwoA x)).2.1 := by assumption
  sep_step from (x, ptrs)
  -- Return tot
  sep_step

end MinorDecomp
