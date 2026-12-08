/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesDefs
public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesRay
public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesRail
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Two Radial Paths and the Path of One Path Number (`lpRunCyclesRailRays`)

A level cycle uses path `k` and the two radial paths at its ends. `lpRunCyclesRailRays` reads the
block of path `k` from `selAll`, the two radial paths of that block from `blk`, and their last
contacts with cycle `g` from `bX0` and `bY0`. It copies the two radial paths (`lpRunCyclesRay`,
which also finds their last contacts with the cycle of the level) and the path (`lpRunCyclesRail`)
into six slots of `cap` words, and writes a record of seven words in slot `6`: the two contacts with
the cycle of the level, their vertices, the two contacts with cycle `g`, and the number of edges of
the path (`LpRunCycIn.railRec`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Copy the two radial paths and the path of path number `k`, and write the record of the path. -/
wram_def lpRunCyclesRailRays (rayP railP : ℕ)
    (pCyl, pSel, pBlk, pBX0, pBY0, r, s2, K, k, pTx, pOffs, pMask, b, cap) {
  sel := mem[pSel + k]
  jX := mem[pBlk + sel]
  jY := mem[pBlk + (2 * r - 1 - sel)]
  bX := mem[pBX0 + sel]
  bY := mem[pBY0 + sel]
  cX := rayP(pCyl, s2 + jX, s2 + K + jX, b, b + cap, pMask)
  cY := rayP(pCyl, s2 + jY, s2 + K + jY, b + 2 * cap, b + 3 * cap, pMask)
  lm := railP(pTx, pOffs, k, b + 4 * cap, b + 5 * cap)
  uX := mem[b + cX]
  uY := mem[b + 2 * cap + cY]
  mem[b + 6 * cap] := cX
  mem[b + 6 * cap + 1] := cY
  mem[b + 6 * cap + 2] := uX
  mem[b + 6 * cap + 3] := uY
  mem[b + 6 * cap + 4] := bX
  mem[b + 6 * cap + 5] := bY
  mem[b + 6 * cap + 6] := lm
  return 0
}

namespace LpRunCycIn

variable (x : LpRunCycIn)

/-- The record of path `k` at level `i`. -/
def railRec (i k : ℕ) : List ℕ :=
  [x.cX i k, x.cY i k, x.uX i k, x.uY i k, x.bX k, x.bY k,
    (x.rails.getD k ⟨[], []⟩).edges.length]

/-- The facts that `lpRunCyclesRailRays` needs for path `k` at level `i`. -/
structure RailRaysOk (i k cap : ℕ) : Prop where
  hk : k < x.selAll.length ∧ x.selAll.getD k 0 < x.r
  hblk : x.blk.length = 2 * x.r ∧ x.bX0.length = x.r ∧ x.bY0.length = x.r
  hX : x.RayOk i (x.jX k) (x.bX k) ∧ (x.ray (x.jX k)).verts.length ≤ cap
  hY : x.RayOk i (x.jY k) (x.bY k) ∧ (x.ray (x.jY k)).verts.length ≤ cap
  hrail : k < x.rails.length ∧ (x.rails.getD k ⟨[], []⟩).verts.length ≤ cap ∧
    (x.rails.getD k ⟨[], []⟩).edges.length ≤ cap
  hcap : 7 ≤ cap

end LpRunCycIn

/-- Input of `lpRunCyclesRailRays`: the data, the level, the path number and the slot size. -/
structure LpRunCycRRIn where
  x : LpRunCycIn
  i : ℕ
  k : ℕ
  cap : ℕ

/-- The six tables that `lpRunCyclesRailRays` reads besides the cylinder words. -/
def lpRunCycRRIns (x : LpRunCycIn) (pSel pBlk pBX0 pBY0 pTx pOffs : ℕ) : Assn :=
  Assn.list pSel x.selAll * Assn.list pBlk x.blk * Assn.list pBX0 x.bX0 * Assn.list pBY0 x.bY0 *
  Assn.list pTx (Transaction.mk x.rails).encode * Assn.list pOffs (lhRunTxOffsList x.rails)

/-- The six paths that `lpRunCyclesRailRays` writes for path `k`, in slots `0` to `5` at `b`. -/
def lpRunCycRRPaths (x : LpRunCycIn) (k b cap : ℕ) : Assn :=
  Assn.list b (x.ray (x.jX k)).verts * Assn.list (b + cap) (x.ray (x.jX k)).edges *
  Assn.list (b + 4 * cap) (x.rails.getD k ⟨[], []⟩).verts *
  Assn.list (b + 5 * cap) (x.rails.getD k ⟨[], []⟩).edges *
  Assn.list (b + 2 * cap) (x.ray (x.jY k)).verts * Assn.list (b + 3 * cap) (x.ray (x.jY k)).edges

/-- Spec of `lpRunCyclesRailRays`. -/
def lpRunCyclesRailRaysSpec (w : ℕ) : Spec LpRunCycRRIn where
  pre := fun y args =>
    ⨆ (pCyl : ℕ) (pSel : ℕ) (pBlk : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pTx : ℕ) (pOffs : ℕ)
      (pMask : ℕ) (b : ℕ),
      ⌜args = [pCyl, pSel, pBlk, pBX0, pBY0, y.x.r, 9 + 2 * y.x.s, y.x.K, y.k, pTx, pOffs, pMask,
          b, y.cap] ∧ y.x.RailRaysOk y.i y.k y.cap ∧
        pCyl + (encParts y.x.cylPs).length < 2 ^ w ∧ pSel + y.x.selAll.length < 2 ^ w ∧
        pBlk + y.x.blk.length < 2 ^ w ∧ pBX0 + y.x.r < 2 ^ w ∧ pBY0 + y.x.r < 2 ^ w ∧
        pTx + y.x.railLen < 2 ^ w ∧ pOffs + y.x.rails.length < 2 ^ w ∧
        pMask + y.x.gn < 2 ^ w ∧ b + 7 * y.cap < 2 ^ w⌝ *
      Assn.list pCyl (encParts y.x.cylPs) * lpRunCycRRIns y.x pSel pBlk pBX0 pBY0 pTx pOffs *
      Assn.list pMask (y.x.mask y.i) * Assn.free b (7 * y.cap)
  post := fun y args ret =>
    ⨆ (pCyl : ℕ) (pSel : ℕ) (pBlk : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pTx : ℕ) (pOffs : ℕ)
      (pMask : ℕ) (b : ℕ),
      ⌜args = [pCyl, pSel, pBlk, pBX0, pBY0, y.x.r, 9 + 2 * y.x.s, y.x.K, y.k, pTx, pOffs, pMask,
          b, y.cap] ∧ ret = 0⌝ *
      Assn.list pCyl (encParts y.x.cylPs) * lpRunCycRRIns y.x pSel pBlk pBX0 pBY0 pTx pOffs *
      Assn.list pMask (y.x.mask y.i) * lpRunCycRRPaths y.x y.k b y.cap *
      Assn.list (b + 6 * y.cap) (y.x.railRec y.i y.k)

/-- Time of `lpRunCyclesRailRays`. -/
def lpRunCyclesRailRaysCost (cap : ℕ) : ℕ := 600 * cap + 700

end

/-- A block of `7 * c` free words is seven blocks of `c` words. -/
public theorem lpRunCyc_free7 (a c : ℕ) :
    Assn.free a (7 * c) = Assn.free a c * Assn.free (a + c) c * Assn.free (a + 2 * c) c *
      Assn.free (a + 3 * c) c * Assn.free (a + 4 * c) c * Assn.free (a + 5 * c) c *
      Assn.free (a + 6 * c) c := by
  rw [show 7 * c = c + (c + (c + (c + (c + (c + c))))) by ring]
  simp only [Assn.free_add', mul_assoc]
  rw [show a + c + c = a + 2 * c by ring, show a + 2 * c + c = a + 3 * c by ring,
    show a + 3 * c + c = a + 4 * c by ring, show a + 4 * c + c = a + 5 * c by ring,
    show a + 5 * c + c = a + 6 * c by ring]

set_option maxHeartbeats 2000000 in
public theorem lpRunCyclesRailRays_meets {w : ℕ} {p : Program} {fn rayP railP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesRailRays rayP railP))
    (hy : Meets w p rayP ((lpRunCyclesRaySpec w).withCost fun x _ => lpRunCyclesRayCost x.cap))
    (hr : Meets w p railP ((lpRunCyclesRailSpec w).withCost fun x _ =>
      lpRunCyclesRailCost (x.1.getD x.2 ⟨[], []⟩))) :
    Meets w p fn ((lpRunCyclesRailRaysSpec w).withCost fun y _ =>
      lpRunCyclesRailRaysCost y.cap) := by
  sep_enter y with hok hpC hpS hpB hpX hpY hpT hpO hpM hb
  obtain ⟨⟨hkS, hselR⟩, ⟨hblkL, hbxL, hbyL⟩, ⟨hX, hXc⟩, ⟨hY, hYc⟩, ⟨hkr, hrv, hre⟩, hcap⟩ := hok
  obtain ⟨hXe, hXl, hXg, hXc1, hXc2, -⟩ := hX
  obtain ⟨hYe, hYl, hYg, hYc1, hYc2, -⟩ := hY
  dsimp only [lpRunCyclesRailRaysCost, lpRunCyclesRayCost, lpRunCyclesRailCost,
    LpRunCycIn.railLen] at *
  simp only [lpRunCycRRIns]
  sep_apply (lpRunCyc_free7 b y.cap)
  simp only [LpRunCycIn.bX, LpRunCycIn.bY, LpRunCycIn.ray, LpRunCycIn.rayV, LpRunCycIn.rayE,
    LpRunCycIn.jX, LpRunCycIn.jY] at *
  have hmaskL : (y.x.mask y.i).length = y.x.gn := by simp [LpRunCycIn.mask, markListMask]
  have hcylL : y.x.cylPs.length < 2 ^ w := by have := encParts_length y.x.cylPs; wr_omega
  sep_apply (lp_free_split (h := b + 4 * y.cap)
    (k := (y.x.rails.getD y.k ⟨[], []⟩).verts.length) (n := y.cap) hrv)
  sep_apply (lp_free_split (h := b + 5 * y.cap)
    (k := (y.x.rails.getD y.k ⟨[], []⟩).edges.length) (n := y.cap) hre)
  sep_apply (lp_free_split (h := b + 6 * y.cap) (k := 7) (n := y.cap) hcap)
  sep_apply (show Assn.free (b + 6 * y.cap) 7 =
    Assn.list (b + 6 * y.cap) (List.replicate 7 0) by simp [Assn.free])
  sep_step
  rw [← List.getD_eq_getElem _ 0] at hsel; subst hsel
  sep_step
  rw [← List.getD_eq_getElem _ 0] at hjX; subst hjX
  sep_step
  rw [← List.getD_eq_getElem _ 0] at hjY; subst hjY
  sep_step
  rw [← List.getD_eq_getElem _ 0] at hbX; subst hbX
  sep_step
  rw [← List.getD_eq_getElem _ 0] at hbY; subst hbY
  sep_step from (⟨y.x.cylPs, 9 + 2 * y.x.s + y.x.blk.getD (y.x.selAll.getD y.k 0) 0,
    9 + 2 * y.x.s + y.x.K + y.x.blk.getD (y.x.selAll.getD y.k 0) 0, y.x.mask y.i, y.cap⟩ :
    LpRunCycRayIn)
  sep_step from (⟨y.x.cylPs, 9 + 2 * y.x.s + y.x.blk.getD (2 * y.x.r - 1 - y.x.selAll.getD y.k 0) 0,
    9 + 2 * y.x.s + y.x.K + y.x.blk.getD (2 * y.x.r - 1 - y.x.selAll.getD y.k 0) 0,
    y.x.mask y.i, y.cap⟩ : LpRunCycRayIn)
  sep_step from (y.x.rails, y.k)
  subst hcX hcY hlm
  sep_step
  rw [← List.getD_eq_getElem _ 0] at huX; subst huX
  sep_step
  rw [← List.getD_eq_getElem _ 0] at huY; subst huY
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.replicate_succ, List.replicate_zero, List.set_cons_zero,
    List.set_cons_succ]
  sep_run
  all_goals simp only [lpRunCycRRIns, lpRunCycRRPaths, LpRunCycIn.ray, LpRunCycIn.rayV,
    LpRunCycIn.rayE, LpRunCycIn.jX, LpRunCycIn.jY]
  all_goals sep_entail

end MinorDecomp
