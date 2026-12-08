/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesLevel
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Loop over the Levels of Stage (d) (`lpRunCyclesLoop`)

`lpRunCyclesLoop` calls `lpRunCyclesLevel` for the levels `i = 0, …, 3n + 1`, each in its own
block of `27 * cap` free words. After level `i` the six CSR tables hold the cycles and traces of
the levels below `i + 1` (`LpRunCycIn.lvV`, `LpRunCycIn.lvE`, `LpRunCycIn.lvG`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Call `lpRunCyclesLevel` for every level. -/
wram_def lpRunCyclesLoop (levelP : ℕ)
    (pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, isNodeP, edgeCellP, chordP,
      pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O,
      n, r, s, K, g, gn, nLev, b, cap) {
  for i in 0 .. nLev {
    z := levelP(pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, isNodeP, edgeCellP, chordP,
      pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O,
      n, r, s, K, g, gn, i, b + i * (27 * cap), cap)
  }
  return 0
}

namespace LpRunCycIn

variable (x : LpRunCycIn)

/-- The vertex lists of the cycles of opening `o` below level `i`. -/
def lvV (o i : ℕ) : List (List ℕ) := (List.range i).map fun t => (x.cycD o t).verts

/-- The edge lists of the cycles of opening `o` below level `i`. -/
def lvE (o i : ℕ) : List (List ℕ) := (List.range i).map fun t => (x.cycD o t).edges

/-- The traces of the cycles of opening `o` below level `i`. -/
def lvG (o i : ℕ) : List (List ℕ) := (List.range i).map (x.cycΓ o)

/-- The input of `lpRunCyclesLevel` at level `i`. -/
def levelIn (i capV capE capG cap : ℕ) : LpRunCycLevelIn :=
  ⟨x, i, x.lvV 0 i, x.lvE 0 i, x.lvG 0 i, x.lvV 1 i, x.lvE 1 i, x.lvG 1 i, capV, capE, capG,
    cap⟩

theorem lvV_succ (o i : ℕ) : x.lvV o (i + 1) = x.lvV o i ++ [(x.cycD o i).verts] := by
  simp [lvV, List.range_succ]

theorem lvE_succ (o i : ℕ) : x.lvE o (i + 1) = x.lvE o i ++ [(x.cycD o i).edges] := by
  simp [lvE, List.range_succ]

theorem lvG_succ (o i : ℕ) : x.lvG o (i + 1) = x.lvG o i ++ [x.cycΓ o i] := by
  simp [lvG, List.range_succ]

end LpRunCycIn

/-- Input of `lpRunCyclesLoop`: the data and the sizes of the tables and of the slots. -/
structure LpRunCycLoopIn where
  x : LpRunCycIn
  capV : ℕ
  capE : ℕ
  capG : ℕ
  cap : ℕ

/-- The input of `lpRunCyclesLevel` at level `i` of the loop. -/
def LpRunCycLoopIn.lv (y : LpRunCycLoopIn) (i : ℕ) : LpRunCycLevelIn :=
  y.x.levelIn i y.capV y.capE y.capG y.cap

/-- Spec of `lpRunCyclesLoop`. -/
def lpRunCyclesLoopSpec (w : ℕ) : Spec LpRunCycLoopIn where
  pre := fun y args =>
    ⨆ (pCyl : ℕ) (pSel : ℕ) (pBlk : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pTx : ℕ) (pOffs : ℕ)
      (isNodeP : ℕ) (edgeCellP : ℕ) (chordP : ℕ) (pD1V : ℕ) (pD1VO : ℕ) (pD1E : ℕ) (pD1EO : ℕ)
      (pG1 : ℕ) (pG1O : ℕ) (pD2V : ℕ) (pD2VO : ℕ) (pD2E : ℕ) (pD2EO : ℕ) (pG2 : ℕ) (pG2O : ℕ)
      (b : ℕ),
      ⌜args = [pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, isNodeP, edgeCellP, chordP,
          pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O,
          y.x.n, y.x.r, y.x.s, y.x.K, y.x.g, y.x.gn, y.x.nLev, b, y.cap] ∧
        (∀ i < y.x.nLev, (y.lv i).Ok ∧
          LpRunCycLevelFits (y.lv i) w pCyl pSel pBlk pBX0 pBY0 pTx pOffs isNodeP edgeCellP
            chordP pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO pD2E pD2EO pG2 pG2O
            (b + i * (27 * y.cap))) ∧
        b + y.x.nLev * (27 * y.cap) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pCyl (encParts y.x.cylPs) * lpRunCycRRIns y.x pSel pBlk pBX0 pBY0 pTx pOffs *
      lpRunCycTabs3 y.x isNodeP edgeCellP chordP *
      lpRunCycCsr6 y.x.nLev y.capV y.capE y.capG pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO
        pD2E pD2EO pG2 pG2O
        [] [] [] [] [] [] *
      Assn.free b (y.x.nLev * (27 * y.cap))
  post := fun y args ret =>
    ⨆ (pCyl : ℕ) (pSel : ℕ) (pBlk : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pTx : ℕ) (pOffs : ℕ)
      (isNodeP : ℕ) (edgeCellP : ℕ) (chordP : ℕ) (pD1V : ℕ) (pD1VO : ℕ) (pD1E : ℕ) (pD1EO : ℕ)
      (pG1 : ℕ) (pG1O : ℕ) (pD2V : ℕ) (pD2VO : ℕ) (pD2E : ℕ) (pD2EO : ℕ) (pG2 : ℕ) (pG2O : ℕ)
      (b : ℕ),
      ⌜args = [pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, isNodeP, edgeCellP, chordP,
          pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O,
          y.x.n, y.x.r, y.x.s, y.x.K, y.x.g, y.x.gn, y.x.nLev, b, y.cap] ∧ ret = 0⌝ *
      Assn.list pCyl (encParts y.x.cylPs) * lpRunCycRRIns y.x pSel pBlk pBX0 pBY0 pTx pOffs *
      lpRunCycTabs3 y.x isNodeP edgeCellP chordP *
      lpRunCycCsr6 y.x.nLev y.capV y.capE y.capG pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO
        pD2E pD2EO pG2 pG2O
        (y.x.lvV 0 y.x.nLev) (y.x.lvE 0 y.x.nLev) (y.x.lvG 0 y.x.nLev)
        (y.x.lvV 1 y.x.nLev) (y.x.lvE 1 y.x.nLev) (y.x.lvG 1 y.x.nLev)

/-- Time of `lpRunCyclesLoop`. -/
def lpRunCyclesLoopCost (nLev cap : ℕ) : ℕ := nLev * (6200 * cap + 5000) + 50

end

/-- The free words of the levels from `k` on: the block of level `k`, then the rest. -/
private theorem lpRunCycLoop_free_split (b c k N : ℕ) (hk : k < N) :
    Assn.free (b + k * (27 * c)) ((N - k) * (27 * c)) =
      Assn.free (b + k * (27 * c)) (27 * c) *
        Assn.free (b + (k + 1) * (27 * c)) ((N - (k + 1)) * (27 * c)) := by
  rw [show (N - k) * (27 * c) = 27 * c + (N - (k + 1)) * (27 * c) by
    rw [show N - k = (N - (k + 1)) + 1 by wr_omega]; ring, Assn.free_add',
    show b + k * (27 * c) + 27 * c = b + (k + 1) * (27 * c) by ring]

set_option maxHeartbeats 2000000 in
public theorem lpRunCyclesLoop_meets {w : ℕ} {p : Program} {fn levelP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesLoop levelP))
    (hl : Meets w p levelP ((lpRunCyclesLevelSpec w).withCost fun y _ =>
      lpRunCyclesLevelCost y.cap)) :
    Meets w p fn ((lpRunCyclesLoopSpec w).withCost fun y _ =>
      lpRunCyclesLoopCost y.x.nLev y.cap) := by
  sep_enter y with hlev hb h1w
  dsimp only [lpRunCyclesLoopCost, lpRunCyclesLevelCost] at *
  sep_apply (show Assn.free b (y.x.nLev * (27 * y.cap)) =
      Assn.free (b + 0 * (27 * y.cap)) ((y.x.nLev - 0) * (27 * y.cap)) by simp)
  sep_for (fun k (st : ℕ) =>
    ⟨[pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, isNodeP, edgeCellP, chordP,
      pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O,
      y.x.n, y.x.r, y.x.s, y.x.K, y.x.g, y.x.gn, y.x.nLev, b, y.cap, k, st],
     k ≤ y.x.nLev, (y.x.nLev - k) * (6200 * y.cap + 4900) + 20,
     [Assn.list pCyl (encParts y.x.cylPs), lpRunCycRRIns y.x pSel pBlk pBX0 pBY0 pTx pOffs,
      lpRunCycTabs3 y.x isNodeP edgeCellP chordP,
      lpRunCycCsr6 y.x.nLev y.capV y.capE y.capG pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO
        pD2E pD2EO pG2 pG2O (y.x.lvV 0 k) (y.x.lvE 0 k) (y.x.lvG 0 k) (y.x.lvV 1 k)
        (y.x.lvE 1 k) (y.x.lvG 1 k),
      Assn.free (b + k * (27 * y.cap)) ((y.x.nLev - k) * (27 * y.cap))]⟩) with z0
  · have hk : i < y.x.nLev := by wr_omega
    obtain ⟨hok, hfit⟩ := hlev i hk
    have hc7 : 7 ≤ y.cap := hok.hg.hrrR.hcap
    have h27 : i * (27 * y.cap) + 27 * y.cap ≤ y.x.nLev * (27 * y.cap) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
    have hstep : ((y.x.nLev : ℤ) - (i : ℕ)) * (6200 * (y.cap : ℤ) + 4900) =
        ((y.x.nLev : ℤ) - ((i + 1 : ℕ) : ℤ)) * (6200 * (y.cap : ℤ) + 4900) +
          (6200 * y.cap + 4900) := by
      push_cast; ring
    sep_apply (lpRunCycLoop_free_split b y.cap i y.x.nLev hk)
    sep_apply (show Assn.free (b + i * (27 * y.cap)) (27 * y.cap) =
      Assn.free (b + i * (27 * y.cap)) (27 * (y.lv i).cap) from rfl)
    sep_apply (show lpRunCycCsr6 y.x.nLev y.capV y.capE y.capG pD1V pD1VO pD1E pD1EO pG1 pG1O
        pD2V pD2VO pD2E pD2EO pG2 pG2O (y.x.lvV 0 i) (y.x.lvE 0 i) (y.x.lvG 0 i) (y.x.lvV 1 i)
        (y.x.lvE 1 i) (y.x.lvG 1 i) =
      lpRunCycCsr6 (y.lv i).x.nLev (y.lv i).capV (y.lv i).capE (y.lv i).capG pD1V pD1VO pD1E
        pD1EO pG1 pG1O pD2V pD2VO pD2E pD2EO pG2 pG2O (y.lv i).V1 (y.lv i).E1 (y.lv i).G1
        (y.lv i).V2 (y.lv i).E2 (y.lv i).G2 from rfl)
    sep_step from (y.lv i)
    simp only [LpRunCycLoopIn.lv, LpRunCycIn.levelIn, ← LpRunCycIn.lvV_succ,
      ← LpRunCycIn.lvE_succ, ← LpRunCycIn.lvG_succ]
    sep_entail
  · sep_run

end MinorDecomp
