/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresLevel
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Masks of All Levels (`lpRunSpheresMasks`)

`lpRunSpheresMasks` calls `lpRunSpheresLevel` for each level `i < nLev` of an opening sphere.
The masks of level `i` go to the `i`-th block of `n` (or `m`) words of four output tables, so that
each table ends up as the masks of all levels, one after the other (`LpRunSphLvIn.flat`). Each
level gets a fresh scratch block of `5 S` words.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Call `lpRunSpheresLevel` for every level. -/
wram_def lpRunSpheresMasks (levelP : ℕ)
    (pM, F, fOpen, kc, qV, qFA, qGF, pGO, pDVF, pDVO, pDEF, pDEO, n, m, pInV, pInE, pCV, pCE,
      pScr, S, nLev) {
  for i in 0 .. nLev {
    z := levelP(pM, F, fOpen, kc, qV, qFA, qGF, pGO, pDVF, pDVO, pDEF, pDEO, n, m,
      pInV, pInE, pCV, pCE, pScr + i * (5 * S), S, i)
  }
  return 0
}

/-- Spec of `lpRunSpheresMasks`: the input is the data and the number of levels. -/
def lpRunSpheresMasksSpec (w : ℕ) : Spec (LpRunSphLvIn × ℕ) where
  pre := fun (y, nLev) args =>
    ⨆ (pM : ℕ) (qV : ℕ) (qFA : ℕ) (qGF : ℕ) (pGO : ℕ) (pDVF : ℕ) (pDVO : ℕ) (pDEF : ℕ)
      (pDEO : ℕ) (pInV : ℕ) (pInE : ℕ) (pCV : ℕ) (pCE : ℕ) (pScr : ℕ),
      ⌜args = [pM, y.M.F, y.fOpen, y.cells.length, qV, qFA, qGF, pGO, pDVF, pDVO, pDEF, pDEO,
          y.n, y.m, pInV, pInE, pCV, pCE, pScr, y.S, nLev] ∧ (∀ j < nLev, y.Ok j) ∧
        LpRunSphLvFits y w pM qV qFA qGF pGO pDVF pDVO pDEF pDEO ∧
        pInV + nLev * y.n < 2 ^ w ∧ pInE + nLev * y.m < 2 ^ w ∧ pCV + nLev * y.n < 2 ^ w ∧
        pCE + nLev * y.m < 2 ^ w ∧ pScr + nLev * (5 * y.S) < 2 ^ w ∧ 5 < 2 ^ w⌝ *
      lpRunSphLvTabs y pM qV qFA qGF pGO pDVF pDVO pDEF pDEO *
      Assn.free pInV (nLev * y.n) * Assn.free pInE (nLev * y.m) *
      Assn.free pCV (nLev * y.n) * Assn.free pCE (nLev * y.m) *
      Assn.free pScr (nLev * (5 * y.S))
  post := fun (y, nLev) args ret =>
    ⨆ (pM : ℕ) (qV : ℕ) (qFA : ℕ) (qGF : ℕ) (pGO : ℕ) (pDVF : ℕ) (pDVO : ℕ) (pDEF : ℕ)
      (pDEO : ℕ) (pInV : ℕ) (pInE : ℕ) (pCV : ℕ) (pCE : ℕ) (pScr : ℕ),
      ⌜args = [pM, y.M.F, y.fOpen, y.cells.length, qV, qFA, qGF, pGO, pDVF, pDVO, pDEF, pDEO,
          y.n, y.m, pInV, pInE, pCV, pCE, pScr, y.S, nLev] ∧ ret = 0⌝ *
      lpRunSphLvTabs y pM qV qFA qGF pGO pDVF pDVO pDEF pDEO *
      Assn.list pInV (LpRunSphLvIn.flat y.inV nLev) *
      Assn.list pInE (LpRunSphLvIn.flat y.inE nLev) *
      Assn.list pCV (LpRunSphLvIn.flat y.cV nLev) *
      Assn.list pCE (LpRunSphLvIn.flat y.cE nLev)

/-- Time of `lpRunSpheresMasks`. -/
def lpRunSpheresMasksCost (S nLev : ℕ) : ℕ := nLev * (1500 * S + 1600) + 50

end

/-- The free words from block `k` on: block `k`, then the rest. -/
private theorem lpRunSphMk_free_split (b c k N : ℕ) (hk : k < N) :
    Assn.free (b + k * c) ((N - k) * c) =
      Assn.free (b + k * c) c * Assn.free (b + (k + 1) * c) ((N - (k + 1)) * c) := by
  rw [show (N - k) * c = c + (N - (k + 1)) * c by
    rw [show N - k = (N - (k + 1)) + 1 by wr_omega]; ring, Assn.free_add',
    show b + k * c + c = b + (k + 1) * c by ring]

private theorem lpRunSphMk_le (k N c : ℕ) (hk : k < N) : k * c + c ≤ N * c := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk

set_option maxHeartbeats 2000000 in
public theorem lpRunSpheresMasks_meets {w : ℕ} {p : Program} {fn levelP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresMasks levelP))
    (hl : Meets w p levelP ((lpRunSpheresLevelSpec w).withCost fun x _ =>
      lpRunSpheresLevelCost x.1.S)) :
    Meets w p fn ((lpRunSpheresMasksSpec w).withCost fun x _ =>
      lpRunSpheresMasksCost x.1.S x.2) := by
  sep_enter ⟨y, nLev⟩ with hok hfit hpV hpE hpCV hpCE hpS hw2
  dsimp only [lpRunSpheresMasksCost, lpRunSpheresLevelCost] at *
  sep_apply (show Assn.free pInV (nLev * y.n) =
      Assn.list pInV (LpRunSphLvIn.flat y.inV 0) *
        Assn.free (pInV + 0 * y.n) ((nLev - 0) * y.n) by simp [LpRunSphLvIn.flat])
  sep_apply (show Assn.free pInE (nLev * y.m) =
      Assn.list pInE (LpRunSphLvIn.flat y.inE 0) *
        Assn.free (pInE + 0 * y.m) ((nLev - 0) * y.m) by simp [LpRunSphLvIn.flat])
  sep_apply (show Assn.free pCV (nLev * y.n) =
      Assn.list pCV (LpRunSphLvIn.flat y.cV 0) *
        Assn.free (pCV + 0 * y.n) ((nLev - 0) * y.n) by simp [LpRunSphLvIn.flat])
  sep_apply (show Assn.free pCE (nLev * y.m) =
      Assn.list pCE (LpRunSphLvIn.flat y.cE 0) *
        Assn.free (pCE + 0 * y.m) ((nLev - 0) * y.m) by simp [LpRunSphLvIn.flat])
  sep_apply (show Assn.free pScr (nLev * (5 * y.S)) =
      Assn.free (pScr + 0 * (5 * y.S)) ((nLev - 0) * (5 * y.S)) by simp)
  sep_for (fun k (st : ℕ) =>
    ⟨[pM, y.M.F, y.fOpen, y.cells.length, qV, qFA, qGF, pGO, pDVF, pDVO, pDEF, pDEO,
      y.n, y.m, pInV, pInE, pCV, pCE, pScr, y.S, nLev, k, st],
     k ≤ nLev, (nLev - k) * (1500 * y.S + 1590) + 20,
     [lpRunSphLvTabs y pM qV qFA qGF pGO pDVF pDVO pDEF pDEO,
      Assn.list pInV (LpRunSphLvIn.flat y.inV k), Assn.free (pInV + k * y.n) ((nLev - k) * y.n),
      Assn.list pInE (LpRunSphLvIn.flat y.inE k), Assn.free (pInE + k * y.m) ((nLev - k) * y.m),
      Assn.list pCV (LpRunSphLvIn.flat y.cV k), Assn.free (pCV + k * y.n) ((nLev - k) * y.n),
      Assn.list pCE (LpRunSphLvIn.flat y.cE k), Assn.free (pCE + k * y.m) ((nLev - k) * y.m),
      Assn.free (pScr + k * (5 * y.S)) ((nLev - k) * (5 * y.S))]⟩) with z0
  · have hk : i < nLev := by wr_omega
    have hn := lpRunSphMk_le i nLev y.n hk
    have hm := lpRunSphMk_le i nLev y.m hk
    have hs := lpRunSphMk_le i nLev (5 * y.S) hk
    have hn' := Nat.add_mul i 1 y.n
    have hm' := Nat.add_mul i 1 y.m
    have hstep : ((nLev : ℤ) - (i : ℕ)) * (1500 * (y.S : ℤ) + 1590) =
        ((nLev : ℤ) - ((i + 1 : ℕ) : ℤ)) * (1500 * (y.S : ℤ) + 1590) +
          (1500 * y.S + 1590) := by
      push_cast; ring
    sep_apply (lpRunSphMk_free_split pInV y.n i nLev hk)
    sep_apply (lpRunSphMk_free_split pInE y.m i nLev hk)
    sep_apply (lpRunSphMk_free_split pCV y.n i nLev hk)
    sep_apply (lpRunSphMk_free_split pCE y.m i nLev hk)
    sep_apply (lpRunSphMk_free_split pScr (5 * y.S) i nLev hk)
    have hoki := hok i hk
    sep_step from (y, i)
  · sep_run

end MinorDecomp
