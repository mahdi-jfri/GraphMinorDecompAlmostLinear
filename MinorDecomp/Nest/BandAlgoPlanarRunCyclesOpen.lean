/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesSide
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# One Opening of a Level (`lpRunCyclesOpen`)

`lpRunCyclesOpen` builds the level cycle of one opening and its trace (`lpRunCyclesSide`). It reads
the contacts of the two radial paths and the number of edges of the path from the record of the path
(`LpRunCycIn.railRec`, written by `lpRunCyclesRailRays`), and gives `lpRunCyclesSide` five scratch
slots of `cap` words cut from one block of `5 * cap` words.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Read the record of the path at `rc`, then build one level cycle and its trace. -/
wram_def lpRunCyclesOpen (sideP : ℕ)
    (pCV, pCE, L, u, v, a0, a1, rc, pRXV, pRXE, pMV, pME, pRYV, pRYE, rev,
      pDV, pDVO, pDE, pDEO, pG, pGO, i, isNodeP, edgeCellP, chordP, s, cap) {
  ax := mem[rc]
  ay := mem[rc + 1]
  bx := mem[rc + 4]
  by_ := mem[rc + 5]
  lm := mem[rc + 6]
  z := sideP(pCV, pCE, L, u, v, a0, a1, pRXV, pRXE, ax, bx, pMV, pME, lm, pRYV, pRYE, ay, by_,
    rev, pDV, pDVO, pDE, pDEO, pG, pGO, i, isNodeP, edgeCellP, chordP,
    s, s + cap, s + 2 * cap, s + 3 * cap, s + 4 * cap)
  return z
}

/-- Input of `lpRunCyclesOpen`: the input of `lpRunCyclesSide` and the two words of the record
that it does not read. -/
structure LpRunCycOpenIn where
  q : LpRunCycSideIn
  e2 : ℕ
  e3 : ℕ

/-- The record that `lpRunCyclesOpen` reads. -/
def LpRunCycOpenIn.recW (y : LpRunCycOpenIn) : List ℕ :=
  [y.q.ax, y.q.ay, y.e2, y.e3, y.q.bx, y.q.by_, y.q.mid.edges.length]

/-- The six paths that `lpRunCyclesSide` reads: the two radial paths and the path. -/
def lpRunCycQPaths (q : LpRunCycSideIn) (pRXV pRXE pMV pME pRYV pRYE : ℕ) : Assn :=
  Assn.list pRXV q.radX.verts * Assn.list pRXE q.radX.edges *
  Assn.list pMV q.mid.verts * Assn.list pME q.mid.edges *
  Assn.list pRYV q.radY.verts * Assn.list pRYE q.radY.edges

/-- The three CSR tables of one opening, holding the lists `Vs`, `Es`, `Gs`. -/
def lpRunCycQCsr (q : LpRunCycSideIn) (pDV pDVO pDE pDEO pG pGO : ℕ)
    (Vs Es Gs : List (List ℕ)) : Assn :=
  lpCsrTab pDV pDVO q.capV q.nLev Vs * lpCsrTab pDE pDEO q.capE q.nLev Es *
  lpCsrTab pG pGO q.capG q.nLev Gs

/-- The three tables that the trace reads. -/
def lpRunCycQTabs (q : LpRunCycSideIn) (isNodeP edgeCellP chordP : ℕ) : Assn :=
  Assn.list isNodeP q.isNodeTab * Assn.list edgeCellP q.edgeCellTab * Assn.list chordP q.chordTab

/-- Spec of `lpRunCyclesOpen`. -/
def lpRunCyclesOpenSpec (w : ℕ) : Spec LpRunCycOpenIn where
  pre := fun y args =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (rc : ℕ) (pRXV : ℕ) (pRXE : ℕ) (pMV : ℕ) (pME : ℕ) (pRYV : ℕ)
      (pRYE : ℕ) (pDV : ℕ) (pDVO : ℕ) (pDE : ℕ) (pDEO : ℕ) (pG : ℕ) (pGO : ℕ) (isNodeP : ℕ)
      (edgeCellP : ℕ) (chordP : ℕ) (s : ℕ),
      ⌜args = [pCV, pCE, y.q.C.verts.length, y.q.u, y.q.v, y.q.a0, y.q.a1, rc, pRXV, pRXE,
          pMV, pME, pRYV, pRYE, y.q.rev, pDV, pDVO, pDE, pDEO, pG, pGO, y.q.Vs.length,
          isNodeP, edgeCellP, chordP, s, y.q.cap] ∧ y.q.Ok ∧
        LpRunCycSideFits y.q w pCV pCE pRXV pRXE pMV pME pRYV pRYE pDV pDVO pDE pDEO pG pGO
          isNodeP edgeCellP chordP s (s + y.q.cap) (s + 2 * y.q.cap) (s + 3 * y.q.cap)
          (s + 4 * y.q.cap) ∧ rc + 7 < 2 ^ w⌝ *
      Assn.list pCV y.q.C.verts * Assn.list pCE y.q.C.edges * Assn.list rc y.recW *
      lpRunCycQPaths y.q pRXV pRXE pMV pME pRYV pRYE *
      lpRunCycQCsr y.q pDV pDVO pDE pDEO pG pGO y.q.Vs y.q.Es y.q.Gs *
      lpRunCycQTabs y.q isNodeP edgeCellP chordP * Assn.free s (5 * y.q.cap)
  post := fun y args ret =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (rc : ℕ) (pRXV : ℕ) (pRXE : ℕ) (pMV : ℕ) (pME : ℕ) (pRYV : ℕ)
      (pRYE : ℕ) (pDV : ℕ) (pDVO : ℕ) (pDE : ℕ) (pDEO : ℕ) (pG : ℕ) (pGO : ℕ) (isNodeP : ℕ)
      (edgeCellP : ℕ) (chordP : ℕ) (s : ℕ),
      ⌜args = [pCV, pCE, y.q.C.verts.length, y.q.u, y.q.v, y.q.a0, y.q.a1, rc, pRXV, pRXE,
          pMV, pME, pRYV, pRYE, y.q.rev, pDV, pDVO, pDE, pDEO, pG, pGO, y.q.Vs.length,
          isNodeP, edgeCellP, chordP, s, y.q.cap] ∧ ret = 0⌝ *
      Assn.list pCV y.q.C.verts * Assn.list pCE y.q.C.edges * Assn.list rc y.recW *
      lpRunCycQPaths y.q pRXV pRXE pMV pME pRYV pRYE *
      lpRunCycQCsr y.q pDV pDVO pDE pDEO pG pGO (y.q.Vs ++ [y.q.D.verts])
        (y.q.Es ++ [y.q.D.edges]) (y.q.Gs ++ [y.q.gam]) *
      lpRunCycQTabs y.q isNodeP edgeCellP chordP

/-- Time of `lpRunCyclesOpen`. -/
def lpRunCyclesOpenCost (L lmd : ℕ) : ℕ := 1200 * (L + lmd) + 1400

end

/-- A block of `5 * c` free words is five blocks of `c` words. -/
public theorem lpRunCyc_free5 (a c : ℕ) :
    Assn.free a (5 * c) = Assn.free a c * Assn.free (a + c) c * Assn.free (a + 2 * c) c *
      Assn.free (a + 3 * c) c * Assn.free (a + 4 * c) c := by
  rw [show 5 * c = c + (c + (c + (c + c))) by ring]
  simp only [Assn.free_add', mul_assoc]
  rw [show a + c + c = a + 2 * c by ring, show a + 2 * c + c = a + 3 * c by ring,
    show a + 3 * c + c = a + 4 * c by ring]

set_option maxHeartbeats 2000000 in
public theorem lpRunCyclesOpen_meets {w : ℕ} {p : Program} {fn sideP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesOpen sideP))
    (hs : Meets w p sideP ((lpRunCyclesSideSpec w).withCost fun x _ =>
      lpRunCyclesSideCost x.C.verts.length x.lmd)) :
    Meets w p fn ((lpRunCyclesOpenSpec w).withCost fun y _ =>
      lpRunCyclesOpenCost y.q.C.verts.length y.q.lmd) := by
  sep_enter y with hok hfit hrc
  dsimp only [lpRunCyclesOpenCost, lpRunCyclesSideCost, LpRunCycOpenIn.recW] at *
  have hlmd : y.q.lmd = y.q.bx - y.q.ax + y.q.mid.edges.length + (y.q.by_ - y.q.ay) := rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, h1, h2, h3, h4, -⟩ := id hfit
  simp only [lpRunCycQPaths, lpRunCycQCsr, lpRunCycQTabs]
  sep_apply (lpRunCyc_free5 s y.q.cap)
  sep_step; subst hax
  sep_step; subst hay
  sep_step; subst hbx
  sep_step; subst hby_
  sep_step; subst hlm
  sep_step from y.q
  sep_run
  all_goals simp only [lpRunCycQPaths, lpRunCycQCsr, lpRunCycQTabs]
  all_goals sep_entail

end MinorDecomp
