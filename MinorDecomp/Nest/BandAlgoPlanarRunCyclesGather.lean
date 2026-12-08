/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesRing
public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesRailRays
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Cycle and the Two Paths of a Level (`lpRunCyclesGather`)

Level `i` uses the cycle of the level, the right path `kR = 8n - 3 - i` and the left path
`kL = 2 + i`. `lpRunCyclesGather` copies them into a block of `17 * cap` free words:

1. `lpRunCyclesRing` copies the cycle and writes its mask (slots `0`, `1`, `2`);
2. `lpRunCyclesRailRays` copies the radial paths and the path of `kR` and writes their record
   (slots `3` to `9`), and then the same for `kL` (slots `10` to `16`).

It returns the number of vertices of the cycle. The result is `lpRunCycGathered`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Copy the cycle and the two paths of level `i`. -/
wram_def lpRunCyclesGather (ringP rrP : ℕ)
    (pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, n, r, s, K, g, gn, i, b, cap) {
  kR := 8 * n - 3 - i
  kL := 2 + i
  L := ringP(pCyl, 9 + (g + 1 + i), 9 + s + (g + 1 + i), b, b + cap, b + 2 * cap, gn)
  r1 := rrP(pCyl, pSel, pBlk, pBX0, pBY0, r, 9 + 2 * s, K, kR, pTx, pOffs, b + 2 * cap,
    b + 3 * cap, cap)
  r2 := rrP(pCyl, pSel, pBlk, pBX0, pBY0, r, 9 + 2 * s, K, kL, pTx, pOffs, b + 2 * cap,
    b + 10 * cap, cap)
  return L
}

/-- The block of `lpRunCyclesGather` after the call: the cycle, its mask, and the paths and the
records of the two paths. -/
def lpRunCycGathered (x : LpRunCycIn) (i b cap : ℕ) : Assn :=
  Assn.list b (x.ring i).verts * Assn.list (b + cap) (x.ring i).edges *
  Assn.list (b + 2 * cap) (x.mask i) *
  lpRunCycRRPaths x (8 * x.n - 3 - i) (b + 3 * cap) cap *
  Assn.list (b + 3 * cap + 6 * cap) (x.railRec i (8 * x.n - 3 - i)) *
  lpRunCycRRPaths x (2 + i) (b + 10 * cap) cap *
  Assn.list (b + 10 * cap + 6 * cap) (x.railRec i (2 + i))

/-- Input of `lpRunCyclesGather`. -/
structure LpRunCycGatherIn where
  x : LpRunCycIn
  i : ℕ
  cap : ℕ

/-- The facts that the three calls need. -/
structure LpRunCycGatherIn.Ok (y : LpRunCycGatherIn) : Prop where
  hring : 9 + y.x.s + (y.x.g + 1 + y.i) < y.x.cylPs.length ∧
    (y.x.ring y.i).verts.length ≤ y.cap ∧ (y.x.ring y.i).edges.length ≤ y.cap ∧ y.x.gn ≤ y.cap
  hrrR : y.x.RailRaysOk y.i (8 * y.x.n - 3 - y.i) y.cap
  hrrL : y.x.RailRaysOk y.i (2 + y.i) y.cap

/-- Spec of `lpRunCyclesGather`. -/
def lpRunCyclesGatherSpec (w : ℕ) : Spec LpRunCycGatherIn where
  pre := fun y args =>
    ⨆ (pCyl : ℕ) (pSel : ℕ) (pBlk : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pTx : ℕ) (pOffs : ℕ) (b : ℕ),
      ⌜args = [pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, y.x.n, y.x.r, y.x.s, y.x.K, y.x.g,
          y.x.gn, y.i, b, y.cap] ∧ y.Ok ∧
        pCyl + (encParts y.x.cylPs).length < 2 ^ w ∧ pSel + y.x.selAll.length < 2 ^ w ∧
        pBlk + y.x.blk.length < 2 ^ w ∧ pBX0 + y.x.r < 2 ^ w ∧ pBY0 + y.x.r < 2 ^ w ∧
        pTx + y.x.railLen < 2 ^ w ∧ pOffs + y.x.rails.length < 2 ^ w ∧
        b + 17 * y.cap < 2 ^ w ∧ 8 * y.x.n < 2 ^ w⌝ *
      Assn.list pCyl (encParts y.x.cylPs) * lpRunCycRRIns y.x pSel pBlk pBX0 pBY0 pTx pOffs *
      Assn.free b (17 * y.cap)
  post := fun y args ret =>
    ⨆ (pCyl : ℕ) (pSel : ℕ) (pBlk : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pTx : ℕ) (pOffs : ℕ) (b : ℕ),
      ⌜args = [pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, y.x.n, y.x.r, y.x.s, y.x.K, y.x.g,
          y.x.gn, y.i, b, y.cap] ∧ ret = (y.x.ring y.i).verts.length⌝ *
      Assn.list pCyl (encParts y.x.cylPs) * lpRunCycRRIns y.x pSel pBlk pBX0 pBY0 pTx pOffs *
      lpRunCycGathered y.x y.i b y.cap

/-- Time of `lpRunCyclesGather`. -/
def lpRunCyclesGatherCost (cap : ℕ) : ℕ := 1400 * cap + 1700

end

/-- The block of `17 * c` words of `lpRunCyclesGather`. -/
public theorem lpRunCyc_free17 (b c : ℕ) :
    Assn.free b (17 * c) = Assn.free b c * Assn.free (b + c) c * Assn.free (b + 2 * c) c *
      Assn.free (b + 3 * c) (7 * c) * Assn.free (b + 10 * c) (7 * c) := by
  rw [show 17 * c = c + (c + (c + (7 * c + 7 * c))) by ring]
  simp only [Assn.free_add', mul_assoc]
  rw [show b + c + c = b + 2 * c by ring, show b + 2 * c + c = b + 3 * c by ring,
    show b + 3 * c + 7 * c = b + 10 * c by ring]

private theorem lpRunCycGathered_fold (x : LpRunCycIn) (i b cap : ℕ) :
    Assn.list b (x.cylPs.getD (9 + (x.g + 1 + i)) []) *
      Assn.list (b + cap) (x.cylPs.getD (9 + x.s + (x.g + 1 + i)) []) *
      Assn.list (b + 2 * cap) (x.mask i) *
      lpRunCycRRPaths x (8 * x.n - 3 - i) (b + 3 * cap) cap *
      Assn.list (b + 3 * cap + 6 * cap) (x.railRec i (8 * x.n - 3 - i)) *
      lpRunCycRRPaths x (2 + i) (b + 10 * cap) cap *
      Assn.list (b + 10 * cap + 6 * cap) (x.railRec i (2 + i)) =
    lpRunCycGathered x i b cap := rfl

set_option maxHeartbeats 2000000 in
public theorem lpRunCyclesGather_meets {w : ℕ} {p : Program} {fn ringP rrP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesGather ringP rrP))
    (hr : Meets w p ringP ((lpRunCyclesRingSpec w).withCost fun x _ => lpRunCyclesRingCost x.cap))
    (hrr : Meets w p rrP ((lpRunCyclesRailRaysSpec w).withCost fun y _ =>
      lpRunCyclesRailRaysCost y.cap)) :
    Meets w p fn ((lpRunCyclesGatherSpec w).withCost fun y _ =>
      lpRunCyclesGatherCost y.cap) := by
  sep_enter y with hok hpC hpS hpB hpX hpY hpT hpO hb hn
  obtain ⟨⟨hjE, hrv, hre, hgn⟩, hrrR, hrrL⟩ := hok
  dsimp only [lpRunCyclesGatherCost, lpRunCyclesRingCost, lpRunCyclesRailRaysCost] at *
  have hrcap := hrrR.hcap
  have hcylL : y.x.cylPs.length < 2 ^ w := by have := encParts_length y.x.cylPs; wr_omega
  have hK : 9 + 2 * y.x.s + y.x.K < 2 ^ w := by
    have := hrrR.hX.1.1; simp only [LpRunCycIn.rayE] at this; wr_omega
  have hkL2 : 2 + y.i < y.x.selAll.length := hrrL.hk.1
  sep_apply (lpRunCyc_free17 b y.cap)
  sep_apply (lp_free_split (h := b + 2 * y.cap) (k := y.x.gn) (n := y.cap) hgn)
  sep_step; subst hkR
  sep_step; subst hkL
  have hrv' : (y.x.cylPs.getD (9 + (y.x.g + 1 + y.i)) []).length ≤ y.cap := hrv
  have hre' : (y.x.cylPs.getD (9 + y.x.s + (y.x.g + 1 + y.i)) []).length ≤ y.cap := hre
  sep_step from (⟨y.x.cylPs, 9 + (y.x.g + 1 + y.i), 9 + y.x.s + (y.x.g + 1 + y.i), y.x.gn,
    y.cap⟩ : LpRunCycRingIn)
  subst hL
  rw [show markListMask y.x.gn (y.x.cylPs.getD (9 + (y.x.g + 1 + y.i)) []) = y.x.mask y.i
    from rfl]
  sep_step from (⟨y.x, y.i, 8 * y.x.n - 3 - y.i, y.cap⟩ : LpRunCycRRIn)
  sep_step from (⟨y.x, y.i, 2 + y.i, y.cap⟩ : LpRunCycRRIn)
  sep_apply (lpRunCycGathered_fold y.x y.i b y.cap)
  sep_run

end MinorDecomp
