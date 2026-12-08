/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesPair
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# One Level of Stage (d) (`lpRunCyclesLevel`)

Level `i` gives the two level cycles `cycD 0 i`, `cycD 1 i` and their traces `cycΓ 0 i`,
`cycΓ 1 i`, and adds them to the six CSR tables. `lpRunCyclesLevel` works in a block of
`27 * cap` free words: `lpRunCyclesGather` copies the cycle and the two paths of the level into the
first `17 * cap` words, and `lpRunCyclesPair` builds the two cycles with the other `10 * cap`
words as scratch.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Build the two level cycles of level `i` and their traces. -/
wram_def lpRunCyclesLevel (gatherP pairP : ℕ)
    (pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, isNodeP, edgeCellP, chordP,
      pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O,
      n, r, s, K, g, gn, i, b, cap) {
  L := gatherP(pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, n, r, s, K, g, gn, i, b, cap)
  z := pairP(pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O,
    isNodeP, edgeCellP, chordP, L, i, b, cap)
  return 0
}

/-- The facts that the two calls of `lpRunCyclesLevel` need. -/
structure LpRunCycLevelIn.Ok (y : LpRunCycLevelIn) : Prop where
  hg : (⟨y.x, y.i, y.cap⟩ : LpRunCycGatherIn).Ok
  hlen : y.V1.length = y.i ∧ y.V2.length = y.i
  hs0 : y.q0.Ok
  hs1 : y.q1.Ok
  hring : ∀ v ∈ (y.x.ring y.i).verts, v < y.x.gn

/-- The pointers of `lpRunCyclesLevel` fit in a word. -/
def LpRunCycLevelFits (y : LpRunCycLevelIn) (w : ℕ) (pCyl pSel pBlk pBX0 pBY0 pTx pOffs isNodeP
    edgeCellP chordP pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO pD2E pD2EO pG2 pG2O b : ℕ) : Prop :=
  (pCyl + (encParts y.x.cylPs).length < 2 ^ w ∧ pSel + y.x.selAll.length < 2 ^ w ∧
    pBlk + y.x.blk.length < 2 ^ w ∧ pBX0 + y.x.r < 2 ^ w ∧ pBY0 + y.x.r < 2 ^ w ∧
    pTx + y.x.railLen < 2 ^ w ∧ pOffs + y.x.rails.length < 2 ^ w ∧ 8 * y.x.n < 2 ^ w) ∧
  LpRunCycPairFits y w pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO pD2E pD2EO pG2 pG2O
    isNodeP edgeCellP chordP b

/-- Spec of `lpRunCyclesLevel`. -/
def lpRunCyclesLevelSpec (w : ℕ) : Spec LpRunCycLevelIn where
  pre := fun y args =>
    ⨆ (pCyl : ℕ) (pSel : ℕ) (pBlk : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pTx : ℕ) (pOffs : ℕ)
      (isNodeP : ℕ) (edgeCellP : ℕ) (chordP : ℕ) (pD1V : ℕ) (pD1VO : ℕ) (pD1E : ℕ) (pD1EO : ℕ)
      (pG1 : ℕ) (pG1O : ℕ) (pD2V : ℕ) (pD2VO : ℕ) (pD2E : ℕ) (pD2EO : ℕ) (pG2 : ℕ) (pG2O : ℕ)
      (b : ℕ),
      ⌜args = [pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, isNodeP, edgeCellP, chordP,
          pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O,
          y.x.n, y.x.r, y.x.s, y.x.K, y.x.g, y.x.gn, y.i, b, y.cap] ∧ y.Ok ∧
        LpRunCycLevelFits y w pCyl pSel pBlk pBX0 pBY0 pTx pOffs isNodeP edgeCellP chordP
          pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO pD2E pD2EO pG2 pG2O b⌝ *
      Assn.list pCyl (encParts y.x.cylPs) * lpRunCycRRIns y.x pSel pBlk pBX0 pBY0 pTx pOffs *
      lpRunCycTabs3 y.x isNodeP edgeCellP chordP *
      lpRunCycCsr6 y.x.nLev y.capV y.capE y.capG pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO
        pD2E pD2EO pG2 pG2O
        y.V1 y.E1 y.G1 y.V2 y.E2 y.G2 *
      Assn.free b (27 * y.cap)
  post := fun y args ret =>
    ⨆ (pCyl : ℕ) (pSel : ℕ) (pBlk : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pTx : ℕ) (pOffs : ℕ)
      (isNodeP : ℕ) (edgeCellP : ℕ) (chordP : ℕ) (pD1V : ℕ) (pD1VO : ℕ) (pD1E : ℕ) (pD1EO : ℕ)
      (pG1 : ℕ) (pG1O : ℕ) (pD2V : ℕ) (pD2VO : ℕ) (pD2E : ℕ) (pD2EO : ℕ) (pG2 : ℕ) (pG2O : ℕ)
      (b : ℕ),
      ⌜args = [pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, isNodeP, edgeCellP, chordP,
          pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O,
          y.x.n, y.x.r, y.x.s, y.x.K, y.x.g, y.x.gn, y.i, b, y.cap] ∧ ret = 0⌝ *
      Assn.list pCyl (encParts y.x.cylPs) * lpRunCycRRIns y.x pSel pBlk pBX0 pBY0 pTx pOffs *
      lpRunCycTabs3 y.x isNodeP edgeCellP chordP *
      lpRunCycCsr6 y.x.nLev y.capV y.capE y.capG pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO
        pD2E pD2EO pG2 pG2O
        (y.V1 ++ [(y.x.cycD 0 y.i).verts]) (y.E1 ++ [(y.x.cycD 0 y.i).edges])
        (y.G1 ++ [y.x.cycΓ 0 y.i]) (y.V2 ++ [(y.x.cycD 1 y.i).verts])
        (y.E2 ++ [(y.x.cycD 1 y.i).edges]) (y.G2 ++ [y.x.cycΓ 1 y.i])

/-- Time of `lpRunCyclesLevel`. -/
def lpRunCyclesLevelCost (cap : ℕ) : ℕ := 6200 * cap + 4800

end

set_option maxHeartbeats 2000000 in
public theorem lpRunCyclesLevel_meets {w : ℕ} {p : Program} {fn gatherP pairP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesLevel gatherP pairP))
    (hg : Meets w p gatherP ((lpRunCyclesGatherSpec w).withCost fun y _ =>
      lpRunCyclesGatherCost y.cap))
    (hpr : Meets w p pairP ((lpRunCyclesPairSpec w).withCost fun y _ =>
      lpRunCyclesPairCost y.cap)) :
    Meets w p fn ((lpRunCyclesLevelSpec w).withCost fun y _ => lpRunCyclesLevelCost y.cap) := by
  sep_enter y with hok hfit
  obtain ⟨hgo, ⟨hl1, hl2⟩, hs0, hs1, hring⟩ := hok
  obtain ⟨⟨hpC, hpS, hpB, hpX, hpY, hpT, hpO, hn⟩, hpf⟩ := hfit
  have hrrR := hgo.hrrR
  have hrrL := hgo.hrrL
  have hb17 : b + 17 * y.cap < 2 ^ w := by have := hpf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  dsimp only [lpRunCyclesLevelCost, lpRunCyclesGatherCost, lpRunCyclesPairCost] at *
  sep_apply (show Assn.free b (27 * y.cap) =
      Assn.free b (17 * y.cap) * Assn.free (b + 17 * y.cap) (10 * y.cap) by
    rw [show 27 * y.cap = 17 * y.cap + 10 * y.cap by ring, Assn.free_add'])
  sep_step from (⟨y.x, y.i, y.cap⟩ : LpRunCycGatherIn)
  subst hL
  sep_step from y
  sep_run

end MinorDecomp
