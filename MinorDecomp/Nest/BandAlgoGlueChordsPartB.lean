/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsDefs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Glue Procedures for Chord Pieces: Part B (`lcBuildChordPiecesB`)

Second half of `lcBuildChordPieces` (calls C4–C6):
1. Reads `eW1` from `pPaths[26][0]` and invokes `lcRunTwoPiecesA` on `W1`, `W2` (on `M_A`).
2. Invokes `lcRunTwoPiecesR` on `S1`, `S2` (on `M_R`).
3. Reads the four glue flags `g0..g3` from the pieces' metadata arrays and invokes `lcRunRing4Out`
   to produce the corners, 12 edge lists, and `[g0, g1, g2, g3]`.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest

@[expose] public section

/-- Second half of `lcBuildChordPieces`: runs `lcRunTwoPiecesA`, `lcRunTwoPiecesR`, reads
`g0..g3`, and runs `lcRunRing4Out`, returning `edges12.flatten.length`. -/
wram_def lcBuildChordPiecesB (runTwoA runTwoR runRing4Out : ℕ)
    (pBanks, pPaths, pRails, pMapA, pMapR, pW1, pS1, pW2, pS2, pRingOut, fa) {
  pPLen := mem[pPaths + 26]
  eW1 := mem[pPLen + 0]
  r1 := runTwoA(pBanks, pPaths, pMapA, pW1, pW2, fa, eW1)
  r2 := runTwoR(pBanks, pRails, pMapR, pS1, pS2)
  pW1M := mem[pW1 + 13]
  g0 := mem[pW1M + 4]
  pS1M := mem[pS1 + 13]
  g1 := mem[pS1M + 4]
  pW2M := mem[pW2 + 13]
  g2 := mem[pW2M + 4]
  pS2M := mem[pS2 + 13]
  g3 := mem[pS2M + 4]
  tot := runRing4Out(pBanks, pW1, pS1, pW2, pS2, pRingOut, g0, g1, g2, g3)
  return tot
}

/-- Specification of `lcBuildChordPiecesB`: starts from the postcondition of `lcBuildChordPiecesA`
plus `M_R`, the four pre-owned piece buffers, and `pRingOut`, and produces the full postcondition
of `lcBuildChordPieces`. -/
def lcBuildChordPiecesBSpec (w : ℕ) : Spec (BuildChordPiecesInput × BuildChordPiecesPtrs) where
  pre := fun ⟨x, ptrs⟩ args =>
    ⨆ (pBanks : ℕ) (pPaths : ℕ) (pRails : ℕ) (pMapA : ℕ) (pMapR : ℕ)
      (pW1 : ℕ) (pS1 : ℕ) (pW2 : ℕ) (pS2 : ℕ) (pRingOut : ℕ),
      let dA := twoPiecesADerived (buildChordPiecesTwoA x)
      let dR := twoPiecesRDerived (buildChordPiecesTwoR x)
      let inW1 := dA.2.2.2.2.1
      let inW2 := dA.2.2.2.2.2
      let inS1 := dR.2.1
      let inS2 := dR.2.2
      ⌜args = [pBanks, pPaths, pRails, pMapA, pMapR, pW1, pS1, pW2, pS2, pRingOut, dA.2.1] ∧
        lcBuildChordPiecesValid w x ptrs pBanks pPaths pRails pMapA pMapR
          pW1 pS1 pW2 pS2 pRingOut⌝ *
      lcBanksOwnPost x.banks pBanks ptrs.bp *
      lcPathsOwnPost x.paths pPaths ptrs.pp *
      lcRailsOwnPost x.railA x.railB x.f_rect pRails ptrs.rp *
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
      ⌜args = [pBanks, pPaths, pRails, pMapA, pMapR, pW1, pS1, pW2, pS2, pRingOut, dA.2.1] ∧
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

/-- Cost of `lcBuildChordPiecesB`: linear in total piece and cycle-4 output sizes. -/
noncomputable def lcBuildChordPiecesBCost (x : BuildChordPiecesInput) : ℕ :=
  lcRunTwoPiecesACost (buildChordPiecesTwoA x) +
    lcRunTwoPiecesRCost (buildChordPiecesTwoR x) +
    lcRunRing4OutCost (buildChordPiecesRingOut x) + 180

end

private lemma pathsDescList_len (x : CrossChordPathsInput) (pp : PathsBufPtrs) :
    (pathsDescList x pp).length = 27 := rfl

private lemma pathsDescList_get26 (x : CrossChordPathsInput) (pp : PathsBufPtrs)
    (h : 26 < (pathsDescList x pp).length) :
    (pathsDescList x pp)[26]'h = pp.pPLen := rfl

private lemma lcPathsValid_W1W2 {w : ℕ} {x : BuildChordPiecesInput} {pPaths : ℕ}
    {pp : PathsBufPtrs} (h : lcPathsValid w x.paths pPaths pp) :
    let dA := twoPiecesADerived (buildChordPiecesTwoA x)
    pPaths + 27 < 2 ^ w ∧
    pp.pW1V + dA.2.2.1.verts.length < 2 ^ w ∧ pp.pW1E + dA.2.2.1.edges.length < 2 ^ w ∧
    pp.pW2V + dA.2.2.2.1.verts.length < 2 ^ w ∧ pp.pW2E + dA.2.2.2.1.edges.length < 2 ^ w ∧
    pp.pPLen + 2 < 2 ^ w := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hW1VL, hW1EL, hW2VL, hW2EL, hpPa, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hpW1V, hpW1E, hpW2V, hpW2E, hpPL, _⟩
  exact ⟨hpPa,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hW1VL _) hpW1V,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hW1EL _) hpW1E,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hW2VL _) hpW2V,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hW2EL _) hpW2E,
    hpPL⟩

set_option maxHeartbeats 2500000 in
public theorem lcBuildChordPiecesB_meets {w : ℕ} {p : Program}
    {fn runTwoA runTwoR runRing4Out : ℕ}
    (hp : p.procs[fn]? = some (lcBuildChordPiecesB runTwoA runTwoR runRing4Out))
    (htA : Meets w p runTwoA ((lcRunTwoPiecesASpec w).withCost fun x _ =>
      lcRunTwoPiecesACost x.1))
    (htR : Meets w p runTwoR ((lcRunTwoPiecesRSpec w).withCost fun x _ =>
      lcRunTwoPiecesRCost x.1))
    (hro : Meets w p runRing4Out ((lcRunRing4OutSpec w).withCost fun x _ =>
      lcRunRing4OutCost x.1)) :
    Meets w p fn ((lcBuildChordPiecesBSpec w).withCost fun x _ =>
      lcBuildChordPiecesBCost x.1) := by
  sep_enter ⟨x, ptrs⟩ with hVal
  dsimp only [lcBuildChordPiecesBCost] at *
  rcases hVal with ⟨hBk, hPa, hRM, hValW1, hValS1, hValW2, hValS2, hR4, hw27⟩
  have hw24 : 24 < 2 ^ w := by wr_omega
  let twoA : TwoPiecesAInput :=
    ⟨x.banks, x.paths, x.isNodeA, x.edgeCellA, x.chordTabA, x.rTankW1, x.rTankW2⟩
  let twoR : TwoPiecesRInput :=
    ⟨x.banks, x.railA, x.railB, x.M_R, x.f_rect, x.hfRect,
      x.isNodeR, x.edgeCellR, x.chordTabR, x.rTankS1, x.rTankS2⟩
  let dA := twoPiecesADerived twoA
  let dR := twoPiecesRDerived twoR
  let inW1 := dA.2.2.2.2.1
  let inW2 := dA.2.2.2.2.2
  let inS1 := dR.2.1
  let inS2 := dR.2.2
  let L_Ω := x.banks.Ω_g.rotate (x.banks.Ω_g.idxOf x.banks.x0)
  let a0 := L_Ω.idxOf x.banks.x1
  let b0 := L_Ω.idxOf x.banks.y1
  let Xb := [x.banks.x1] ++ x.banks.inX ++ [x.banks.xR]
  let Yb := [x.banks.y1] ++ x.banks.inY.reverse ++ [x.banks.yR]
  let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
  let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
  let faV := (x.banks.M_A.faceStep^[x.banks.Ω_g.idxOf x.banks.x1] ⟨x.banks.hole_out, x.banks.hHole⟩).1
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
  -- Box idle bundles before loading eW1 and running Call 4
  sep_apply (lcSepBox_eq (lcRailsOwnPost x.railA x.railB x.f_rect pRails ptrs.rp)).symm
  sep_apply (lcSepBox_eq (lcMapROwn x pMapR ptrs.mR)).symm
  sep_apply (lcSepBox_eq (lcPieceBufOwnPre inS1 pS1 ptrs.bS1)).symm
  sep_apply (lcSepBox_eq (lcPieceBufOwnPre inS2 pS2 ptrs.bS2)).symm
  sep_apply (lcSepBox_eq (lcRingOutOwnPre x.capFlat pRingOut ptrs.ro)).symm
  -- Split banksPost into (pBanks, pOmC, pLam) + boxed (Ring4Post, RestPost)
  sep_apply (show lcBanksOwnPost x.banks pBanks ptrs.bp =
    Assn.list pBanks (banksDescList x.banks ptrs.bp) *
    Assn.list ptrs.bp.pOmC dA.1 * Assn.list ptrs.bp.pLam dR.1 *
    lcBanksRing4Post x.banks ptrs.bp Xb Yb inG1 inG2 faV *
    lcBanksRestPost x.banks ptrs.bp L_Ω inG1 inG2 by rfl)
  sep_apply (lcSepBox_eq (lcBanksRing4Post x.banks ptrs.bp Xb Yb inG1 inG2 faV)).symm
  sep_apply (lcSepBox_eq (lcBanksRestPost x.banks ptrs.bp L_Ω inG1 inG2)).symm
  -- Split pathsPost into W1W2Post + boxed RestPost
  sep_apply (show lcPathsOwnPost x.paths pPaths ptrs.pp =
    lcPathsW1W2Post x.paths pPaths ptrs.pp dA.2.2.1 dA.2.2.2.1 *
    lcPathsRestPost x.paths ptrs.pp rMask arcG arcW pathW1 pathW2 by rfl)
  sep_apply (lcSepBox_eq (lcPathsRestPost x.paths ptrs.pp rMask arcG arcW pathW1 pathW2)).symm
  sep_apply lcPathsW1W2Post.eq_def x.paths pPaths ptrs.pp dA.2.2.1 dA.2.2.2.1
  -- Unpack bounds for eW1 loads and Call 4
  rcases hBk with ⟨hab, hbl, hpBk, _, _, _, hpInR, hpInL, _, hpXb, hpYb,
    hpInG1, hpInG2, hpOmC, hpLam, hpBM, _, _, hx1, hxR, hy1, hyR⟩
  obtain ⟨hpPa, hpW1V', hpW1E', hpW2V', hpW2E', hpPL⟩ := lcPathsValid_W1W2 (x := x) hPa
  clear hPa
  rcases hRM with ⟨hRaE, hRbE, hpRl, hpMA, hpMR, hpRaV, hpRaE, _, _, hpRbRV, hpRbRE,
    hpINA, hpECA, hpChA, hpT0A, hpT1A, hpT2A, hpLbA, hpINR, hpECR, hpChR, hpT0R, hpT1R, hpT2R, hpLbR⟩
  -- Load pPLen and eW1
  have hPaL : (pathsDescList x.paths ptrs.pp).length = 27 := pathsDescList_len x.paths ptrs.pp
  sep_step
  rw [pathsDescList_get26] at hpPLen; subst hpPLen
  sep_step
  have heW1' : eW1 = dA.2.2.1.edges.length := heW1; subst heW1'
  -- Call 4: runTwoPiecesA
  sep_apply lcMapAOwn.eq_def x pMapA ptrs.mA
  sep_apply lcMapAT01Own.eq_def x.banks.M_A pMapA ptrs.mA
  sep_apply lcMapARestOwn.eq_def x ptrs.mA
  sep_step from (twoA, ptrs.bp, ptrs.pp, ptrs.mA, ptrs.bW1, ptrs.bW2)
  obtain ⟨hpW1_14, hpW1N, hpW1M⟩ := lcPieceBufValid_ptrs hValW1
  obtain ⟨hpW2_14, hpW2N, hpW2M⟩ := lcPieceBufValid_ptrs hValW2
  clear hpPa hpW1V' hpW1E' hpW2V' hpW2E' hpPL hpMA hpOmC hpINA hpECA hpChA hpT0A hpT1A hpT2A hpLbA hValW1 hValW2 hPaL
  sep_apply (lcPathsW1W2Post.eq_def x.paths pPaths ptrs.pp dA.2.2.1 dA.2.2.2.1).symm
  sep_apply lcSepBox_eq (lcPathsRestPost x.paths ptrs.pp rMask arcG arcW pathW1 pathW2)
  sep_apply (show lcPathsW1W2Post x.paths pPaths ptrs.pp dA.2.2.1 dA.2.2.2.1 *
    lcPathsRestPost x.paths ptrs.pp rMask arcG arcW pathW1 pathW2 =
    lcPathsOwnPost x.paths pPaths ptrs.pp by rfl)
  sep_apply (lcSepBox_eq (lcPathsOwnPost x.paths pPaths ptrs.pp)).symm
  sep_apply (lcMapAT01Own.eq_def x.banks.M_A pMapA ptrs.mA).symm
  sep_apply (lcMapARestOwn.eq_def x ptrs.mA).symm
  sep_apply (lcMapAOwn.eq_def x pMapA ptrs.mA).symm
  sep_apply (lcSepBox_eq (lcMapAOwn x pMapA ptrs.mA)).symm
  sep_apply (lcSepBox_eq (lcPieceBufOwnPost inW1 pW1 ptrs.bW1)).symm
  sep_apply (lcSepBox_eq (lcPieceBufOwnPost inW2 pW2 ptrs.bW2)).symm
  -- Call 5: runTwoPiecesR
  sep_apply lcSepBox_eq (lcRailsOwnPost x.railA x.railB x.f_rect pRails ptrs.rp)
  sep_apply lcRailsOwnPost.eq_def x.railA x.railB x.f_rect pRails ptrs.rp
  sep_apply lcSepBox_eq (lcMapROwn x pMapR ptrs.mR)
  sep_apply lcMapROwn.eq_def x pMapR ptrs.mR
  sep_apply lcSepBox_eq (lcPieceBufOwnPre inS1 pS1 ptrs.bS1)
  sep_apply lcSepBox_eq (lcPieceBufOwnPre inS2 pS2 ptrs.bS2)
  have hLamLen : (twoPiecesRDerived twoR).1.length =
      (x.banks.inX.length + 2) + x.banks.inR.length + (x.banks.inY.length + 2) + x.banks.inL.length :=
    lcBanks_lam_len x.banks
  have hpLam' : ptrs.bp.pLam + (twoPiecesRDerived twoR).1.length < 2 ^ w := by
    rw [hLamLen]; exact hpLam
  sep_step from (twoR, ptrs.bp, ptrs.rp, ptrs.mR, ptrs.bS1, ptrs.bS2)
  obtain ⟨hpS1_14, hpS1N, hpS1M⟩ := lcPieceBufValid_ptrs hValS1
  obtain ⟨hpS2_14, hpS2N, hpS2M⟩ := lcPieceBufValid_ptrs hValS2
  clear hRaE hRbE hpRl hpMR hpRaV hpRaE hpRbRV hpRbRE hpLam hpLam' hLamLen
    hpINR hpECR hpChR hpT0R hpT1R hpT2R hpLbR hValS1 hValS2
  sep_apply (lcRailsOwnPost.eq_def x.railA x.railB x.f_rect pRails ptrs.rp).symm
  sep_apply (lcSepBox_eq (lcRailsOwnPost x.railA x.railB x.f_rect pRails ptrs.rp)).symm
  sep_apply (lcMapROwn.eq_def x pMapR ptrs.mR).symm
  sep_apply (lcSepBox_eq (lcMapROwn x pMapR ptrs.mR)).symm
  -- Unpack the 4 pieces' (pPiece, pNds, pMeta) and box each lcPieceBufRestPost
  let rOut : RunRing4OutInput :=
    ⟨x.banks, lcPieceNds inW1, lcPieceNds inS1, lcPieceNds inW2, lcPieceNds inS2,
      lcPieceMeta inW1, lcPieceMeta inS1, lcPieceMeta inW2, lcPieceMeta inS2,
      lcPieceGlue inW1, lcPieceGlue inS1, lcPieceGlue inW2, lcPieceGlue inS2, x.capFlat⟩
  let rIn := runRing4Input rOut
  sep_apply lcSepBox_eq (lcPieceBufOwnPost inW1 pW1 ptrs.bW1)
  sep_apply lcSepBox_eq (lcPieceBufOwnPost inW2 pW2 ptrs.bW2)
  sep_apply lcPieceBufOwnPost_eq inW1 pW1 ptrs.bW1
  sep_apply lcPieceBufOwnPost_eq inS1 pS1 ptrs.bS1
  sep_apply lcPieceBufOwnPost_eq inW2 pW2 ptrs.bW2
  sep_apply lcPieceBufOwnPost_eq inS2 pS2 ptrs.bS2
  sep_apply (lcSepBox_eq (lcPieceBufRestPost inW1 ptrs.bW1)).symm
  sep_apply (lcSepBox_eq (lcPieceBufRestPost inS1 ptrs.bS1)).symm
  sep_apply (lcSepBox_eq (lcPieceBufRestPost inW2 ptrs.bW2)).symm
  sep_apply (lcSepBox_eq (lcPieceBufRestPost inS2 ptrs.bS2)).symm
  rcases hR4 with ⟨hW1_2, hS1_2, hW2_2, hS2_2, hW20, hS10, hW1L, hS2L, hW10, hS1L, hW2L, hS20,
    hcapF, hpRO, hpI12, hpCo, hpOf, hpFl, hpGl⟩
  have hMW1L : (lcPieceMeta inW1).length = 6 := lcPieceMeta_len inW1
  have hMS1L : (lcPieceMeta inS1).length = 6 := lcPieceMeta_len inS1
  have hMW2L : (lcPieceMeta inW2).length = 6 := lcPieceMeta_len inW2
  have hMS2L : (lcPieceMeta inS2).length = 6 := lcPieceMeta_len inS2
  have hMW1_4 : (lcPieceMeta inW1)[4]'(by wr_omega) = lcPieceGlue inW1 := lcPieceMeta_get4 inW1
  have hMS1_4 : (lcPieceMeta inS1)[4]'(by wr_omega) = lcPieceGlue inS1 := lcPieceMeta_get4 inS1
  have hMW2_4 : (lcPieceMeta inW2)[4]'(by wr_omega) = lcPieceGlue inW2 := lcPieceMeta_get4 inW2
  have hMS2_4 : (lcPieceMeta inS2)[4]'(by wr_omega) = lcPieceGlue inS2 := lcPieceMeta_get4 inS2
  have hMW1_5 : (lcPieceMeta inW1)[5]? = some (lcPieceNds inW1).length := lcPieceMeta_get5 inW1
  have hMS1_5 : (lcPieceMeta inS1)[5]? = some (lcPieceNds inS1).length := lcPieceMeta_get5 inS1
  have hMW2_5 : (lcPieceMeta inW2)[5]? = some (lcPieceNds inW2).length := lcPieceMeta_get5 inW2
  have hMS2_5 : (lcPieceMeta inS2)[5]? = some (lcPieceNds inS2).length := lcPieceMeta_get5 inS2
  -- Read g0, g1, g2, g3 from the 4 metadata arrays
  sep_step; have hW1M_eq : pW1M = ptrs.bW1.pMeta := hpW1M_1; subst hW1M_eq
  sep_step; rw [hMW1_4] at hg0; subst hg0
  sep_step; have hS1M_eq : pS1M = ptrs.bS1.pMeta := hpS1M_1; subst hS1M_eq
  sep_step; rw [hMS1_4] at hg1; subst hg1
  sep_step; have hW2M_eq : pW2M = ptrs.bW2.pMeta := hpW2M_1; subst hW2M_eq
  sep_step; rw [hMW2_4] at hg2; subst hg2
  sep_step; have hS2M_eq : pS2M = ptrs.bS2.pMeta := hpS2M_1; subst hS2M_eq
  sep_step; rw [hMS2_4] at hg3; subst hg3
  -- Unpack banksRing4 and ringOutPre for Call 6: runRing4Out
  sep_apply lcSepBox_eq (lcBanksRing4Post x.banks ptrs.bp Xb Yb inG1 inG2 faV)
  sep_apply (show lcBanksRing4Post x.banks ptrs.bp Xb Yb inG1 inG2 faV =
    lcBanksRing4Post x.banks ptrs.bp rIn.Xb rIn.Yb rIn.inG1 rIn.inG2 faV by rfl)
  sep_apply lcBanksRing4Post.eq_def x.banks ptrs.bp rIn.Xb rIn.Yb rIn.inG1 rIn.inG2 faV
  sep_apply lcSepBox_eq (lcRingOutOwnPre x.capFlat pRingOut ptrs.ro)
  sep_apply lcRingOutOwnPre.eq_def x.capFlat pRingOut ptrs.ro
  have hpXb' : ptrs.bp.pXb + (runRing4Input rOut).Xb.length < 2 ^ w := by
    rw [lcRunRing4Input_Xb_len rOut]; exact hpXb
  have hpYb' : ptrs.bp.pYb + (runRing4Input rOut).Yb.length < 2 ^ w := by
    rw [lcRunRing4Input_Yb_len rOut]; exact hpYb
  have hpG1' : ptrs.bp.pInG1 + (runRing4Input rOut).inG1.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (lcBanks_inG1_len_le x.banks) _) hpInG1
  have hpG2' : ptrs.bp.pInG2 + (runRing4Input rOut).inG2.length < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (lcBanks_inG2_len_le x.banks hab hbl) _) hpInG2
  sep_step from (rOut, ptrs.bp, ptrs.bW1, ptrs.bS1, ptrs.bW2, ptrs.bS2, ptrs.ro)
  -- Unbox and repack final postcondition bundles
  sep_apply (lcBanksRing4Post.eq_def x.banks ptrs.bp rIn.Xb rIn.Yb rIn.inG1 rIn.inG2 faV).symm
  sep_apply lcSepBox_eq (lcBanksRestPost x.banks ptrs.bp L_Ω inG1 inG2)
  sep_apply (show
    Assn.list pBanks (banksDescList x.banks ptrs.bp) *
    Assn.list ptrs.bp.pOmC dA.1 *
    Assn.list ptrs.bp.pLam dR.1 *
    lcBanksRing4Post x.banks ptrs.bp rIn.Xb rIn.Yb rIn.inG1 rIn.inG2 faV *
    lcBanksRestPost x.banks ptrs.bp L_Ω inG1 inG2 =
    lcBanksOwnPost x.banks pBanks ptrs.bp by rfl)
  sep_apply lcSepBox_eq (lcPieceBufRestPost inW1 ptrs.bW1)
  sep_apply lcSepBox_eq (lcPieceBufRestPost inS1 ptrs.bS1)
  sep_apply lcSepBox_eq (lcPieceBufRestPost inW2 ptrs.bW2)
  sep_apply lcSepBox_eq (lcPieceBufRestPost inS2 ptrs.bS2)
  sep_apply (lcPieceBufOwnPost_eq inW1 pW1 ptrs.bW1).symm
  sep_apply (lcPieceBufOwnPost_eq inS1 pS1 ptrs.bS1).symm
  sep_apply (lcPieceBufOwnPost_eq inW2 pW2 ptrs.bW2).symm
  sep_apply (lcPieceBufOwnPost_eq inS2 pS2 ptrs.bS2).symm
  sep_apply (show
    Assn.list pRingOut [ptrs.ro.pIdx12, ptrs.ro.pCorners, ptrs.ro.pOffs, ptrs.ro.pFlat, ptrs.ro.pGlue] *
    Assn.list ptrs.ro.pIdx12 (lcRing4Idx8 rIn ++ lcRing4B4 rIn) *
    Assn.list ptrs.ro.pCorners (lcCrossRing4Corners rIn) *
    Assn.list ptrs.ro.pOffs (csrListOffs (lcCrossRing4Edges rIn)) *
    Assn.list ptrs.ro.pFlat (lcCrossRing4Edges rIn).flatten *
    Assn.free (ptrs.ro.pFlat + (lcCrossRing4Edges rIn).flatten.length)
      (x.capFlat - (lcCrossRing4Edges rIn).flatten.length) *
    Assn.list ptrs.ro.pGlue [rOut.g0, rOut.g1, rOut.g2, rOut.g3] =
    lcRingOutOwnPost x pRingOut ptrs.ro by rfl)
  sep_apply lcSepBox_eq (lcPathsOwnPost x.paths pPaths ptrs.pp)
  sep_apply lcSepBox_eq (lcMapAOwn x pMapA ptrs.mA)
  sep_apply lcSepBox_eq (lcRailsOwnPost x.railA x.railB x.f_rect pRails ptrs.rp)
  sep_apply lcSepBox_eq (lcMapROwn x pMapR ptrs.mR)
  sep_step
  clear * -
  push_cast
  wr_linarith

end MinorDecomp
