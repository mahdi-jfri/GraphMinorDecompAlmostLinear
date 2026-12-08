/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesSplice
public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesCsr
public import MinorDecomp.Nest.BandAlgoGlueChordsArc
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# One Level Cycle and its Trace (`lpRunCyclesSide`)

At each level stage (d) builds two cycles, one for each opening. Each cycle is an arc of the cycle
of the level, avoiding two vertices, followed by a middle path: two radial path tails and a path.
The procedure `lpRunCyclesSide` builds one such cycle and its trace and adds them to the three CSR
tables of the opening (vertices, edges, trace). It makes four calls:

1. `lcCycleArcAvoidingProc` writes the arc into scratch memory;
2. `lcRunMidPath` writes the middle path into scratch memory;
3. `lpRunCyclesSplice` writes the cycle after the lists already in the two CSR tables;
4. `layerTraceCycle` reads the cycle there and writes its trace after the traces already there.

Then it writes the three new offsets. The level `i` is the number of lists already in each table.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Build one level cycle and its trace, and add them to the CSR tables of the opening. -/
wram_def lpRunCyclesSide (arcP midP spliceP traceP : ℕ)
    (pCV, pCE, L, u, v, a0, a1, pRXV, pRXE, ax, bx, pMV, pME, lm, pRYV, pRYE, ay, by_, rev,
      pDV, pDVO, pDE, pDEO, pG, pGO, i, isNodeP, edgeCellP, chordP, s0, s1, s2, s3, s4) {
  offV := mem[pDVO + i]
  offE := mem[pDEO + i]
  offG := mem[pGO + i]
  la := arcP(pCV, pCE, L, u, v, a0, a1, s0, s1)
  lmd := midP(pRXV, pRXE, ax, bx, pMV, pME, lm, pRYV, pRYE, ay, by_, s2, s3)
  ld := spliceP(s0, s1, la, s2, s3, lmd, rev, pDV, offV, pDE, offE)
  g := traceP(pDV + offV, pDE + offE, ld, isNodeP, edgeCellP, chordP, s4, pG + offG)
  mem[pDVO + i + 1] := offV + ld
  mem[pDEO + i + 1] := offE + ld
  mem[pGO + i + 1] := offG + g
  return 0
}

/-- Input of `lpRunCyclesSide`. -/
structure LpRunCycSideIn where
  C : Cycle
  u : ℕ
  v : ℕ
  a0 : ℕ
  a1 : ℕ
  radX : Path
  ax : ℕ
  bx : ℕ
  mid : Path
  radY : Path
  ay : ℕ
  by_ : ℕ
  rev : ℕ
  Vs : List (List ℕ)
  Es : List (List ℕ)
  Gs : List (List ℕ)
  capV : ℕ
  capE : ℕ
  capG : ℕ
  nLev : ℕ
  isNodeTab : List ℕ
  edgeCellTab : List ℕ
  chordTab : List ℕ
  cap : ℕ

namespace LpRunCycSideIn

variable (x : LpRunCycSideIn)

/-- The arc of the cycle. -/
def arc : Path := lcCycleArcAvoiding x.C x.u x.v [x.a0, x.a1]

/-- The middle path. -/
def P : Path := lcMidPath x.radX x.ax x.bx x.mid x.radY x.ay x.by_

/-- The input of the splice. -/
def spl : LpRunCycSpliceIn :=
  ⟨x.arc, x.P, x.rev, x.Vs.flatten, x.Es.flatten, x.capV - x.Vs.flatten.length,
    x.capE - x.Es.flatten.length⟩

/-- The level cycle. -/
def D : Cycle := x.spl.D

/-- The trace of the level cycle. -/
def gam : List ℕ :=
  traceCycleDet x.D (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
    (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)

/-- The length of the middle path. -/
def lmd : ℕ := (x.bx - x.ax) + x.mid.edges.length + (x.by_ - x.ay)

/-- The facts that the four calls need. -/
structure Ok : Prop where
  hlev : x.Es.length = x.Vs.length ∧ x.Gs.length = x.Vs.length ∧ x.Vs.length < x.nLev
  hC : x.C.edges.length = x.C.verts.length ∧ 0 < x.C.verts.length ∧ x.u ∈ x.C.verts ∧
    x.v ∈ x.C.verts
  hX : x.ax ≤ x.bx ∧ x.bx < x.radX.verts.length ∧ x.bx ≤ x.radX.edges.length
  hY : x.ay ≤ x.by_ ∧ x.by_ < x.radY.verts.length ∧ x.by_ ≤ x.radY.edges.length
  hmid : x.mid.edges.length + 1 = x.mid.verts.length
  hrev : x.rev ≤ 1
  hcap : x.C.verts.length + 1 ≤ x.cap ∧ x.lmd + 1 ≤ x.cap ∧ x.C.verts.length + x.lmd ≤ x.cap
  hroom : x.Vs.flatten.length + x.C.verts.length + x.lmd ≤ x.capV ∧
    x.Es.flatten.length + x.C.verts.length + x.lmd ≤ x.capE ∧
    x.Gs.flatten.length + x.C.verts.length + x.lmd ≤ x.capG
  htr : (∀ v ∈ x.D.verts, v < x.isNodeTab.length) ∧
    (∀ e ∈ x.D.edges, e < x.edgeCellTab.length ∧
      10 * x.edgeCellTab.getD e 0 + 10 ≤ x.chordTab.length)

end LpRunCycSideIn

/-- The pointers of `lpRunCyclesSide` fit in a word. -/
def LpRunCycSideFits (x : LpRunCycSideIn) (w : ℕ) (pCV pCE pRXV pRXE pMV pME pRYV pRYE pDV pDVO
    pDE pDEO pG pGO isNodeP edgeCellP chordP s0 s1 s2 s3 s4 : ℕ) : Prop :=
  pCV + x.C.verts.length < 2 ^ w ∧ pCE + x.C.verts.length < 2 ^ w ∧
  pRXV + x.radX.verts.length < 2 ^ w ∧ pRXE + x.radX.edges.length < 2 ^ w ∧
  pMV + x.mid.verts.length < 2 ^ w ∧ pME + x.mid.edges.length < 2 ^ w ∧
  pRYV + x.radY.verts.length < 2 ^ w ∧ pRYE + x.radY.edges.length < 2 ^ w ∧
  pDV + x.capV < 2 ^ w ∧ pDE + x.capE < 2 ^ w ∧ pG + x.capG < 2 ^ w ∧
  pDVO + x.nLev + 1 < 2 ^ w ∧ pDEO + x.nLev + 1 < 2 ^ w ∧ pGO + x.nLev + 1 < 2 ^ w ∧
  isNodeP + x.isNodeTab.length < 2 ^ w ∧ edgeCellP + x.edgeCellTab.length < 2 ^ w ∧
  chordP + x.chordTab.length < 2 ^ w ∧
  s0 + x.cap < 2 ^ w ∧ s1 + x.cap < 2 ^ w ∧ s2 + x.cap < 2 ^ w ∧ s3 + x.cap < 2 ^ w ∧
  s4 + x.cap < 2 ^ w ∧
  2 * x.C.verts.length + 2 < 2 ^ w ∧ x.u < 2 ^ w ∧ x.v < 2 ^ w ∧ x.a0 < 2 ^ w ∧
  x.a1 < 2 ^ w ∧ 10 < 2 ^ w

/-- Spec of `lpRunCyclesSide`. -/
def lpRunCyclesSideSpec (w : ℕ) : Spec LpRunCycSideIn where
  pre := fun x args =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pRXV : ℕ) (pRXE : ℕ) (pMV : ℕ) (pME : ℕ) (pRYV : ℕ) (pRYE : ℕ)
      (pDV : ℕ) (pDVO : ℕ) (pDE : ℕ) (pDEO : ℕ) (pG : ℕ) (pGO : ℕ) (isNodeP : ℕ)
      (edgeCellP : ℕ) (chordP : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (s4 : ℕ),
      ⌜args = [pCV, pCE, x.C.verts.length, x.u, x.v, x.a0, x.a1, pRXV, pRXE, x.ax, x.bx,
          pMV, pME, x.mid.edges.length, pRYV, pRYE, x.ay, x.by_, x.rev,
          pDV, pDVO, pDE, pDEO, pG, pGO, x.Vs.length, isNodeP, edgeCellP, chordP,
          s0, s1, s2, s3, s4] ∧ x.Ok ∧
        LpRunCycSideFits x w pCV pCE pRXV pRXE pMV pME pRYV pRYE pDV pDVO pDE pDEO pG pGO
          isNodeP edgeCellP chordP s0 s1 s2 s3 s4⌝ *
      Assn.list pCV x.C.verts * Assn.list pCE x.C.edges *
      Assn.list pRXV x.radX.verts * Assn.list pRXE x.radX.edges *
      Assn.list pMV x.mid.verts * Assn.list pME x.mid.edges *
      Assn.list pRYV x.radY.verts * Assn.list pRYE x.radY.edges *
      lpCsrTab pDV pDVO x.capV x.nLev x.Vs * lpCsrTab pDE pDEO x.capE x.nLev x.Es *
      lpCsrTab pG pGO x.capG x.nLev x.Gs *
      Assn.list isNodeP x.isNodeTab * Assn.list edgeCellP x.edgeCellTab *
      Assn.list chordP x.chordTab *
      Assn.free s0 x.cap * Assn.free s1 x.cap * Assn.free s2 x.cap * Assn.free s3 x.cap *
      Assn.free s4 x.cap
  post := fun x args ret =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pRXV : ℕ) (pRXE : ℕ) (pMV : ℕ) (pME : ℕ) (pRYV : ℕ) (pRYE : ℕ)
      (pDV : ℕ) (pDVO : ℕ) (pDE : ℕ) (pDEO : ℕ) (pG : ℕ) (pGO : ℕ) (isNodeP : ℕ)
      (edgeCellP : ℕ) (chordP : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (s4 : ℕ),
      ⌜args = [pCV, pCE, x.C.verts.length, x.u, x.v, x.a0, x.a1, pRXV, pRXE, x.ax, x.bx,
          pMV, pME, x.mid.edges.length, pRYV, pRYE, x.ay, x.by_, x.rev,
          pDV, pDVO, pDE, pDEO, pG, pGO, x.Vs.length, isNodeP, edgeCellP, chordP,
          s0, s1, s2, s3, s4] ∧ ret = 0⌝ *
      Assn.list pCV x.C.verts * Assn.list pCE x.C.edges *
      Assn.list pRXV x.radX.verts * Assn.list pRXE x.radX.edges *
      Assn.list pMV x.mid.verts * Assn.list pME x.mid.edges *
      Assn.list pRYV x.radY.verts * Assn.list pRYE x.radY.edges *
      lpCsrTab pDV pDVO x.capV x.nLev (x.Vs ++ [x.D.verts]) *
      lpCsrTab pDE pDEO x.capE x.nLev (x.Es ++ [x.D.edges]) *
      lpCsrTab pG pGO x.capG x.nLev (x.Gs ++ [x.gam]) *
      Assn.list isNodeP x.isNodeTab * Assn.list edgeCellP x.edgeCellTab *
      Assn.list chordP x.chordTab

/-- Time of `lpRunCyclesSide`. -/
def lpRunCyclesSideCost (L lmd : ℕ) : ℕ := 1200 * (L + lmd) + 1300

end

/-! ## Facts about the arc, the middle path and the cycle -/

namespace LpRunCycSideIn

variable {x : LpRunCycSideIn}

theorem P_lens (h : x.Ok) :
    x.P.edges.length = x.lmd ∧ x.P.edges.length + 1 = x.P.verts.length := by
  have hX := h.hX; have hY := h.hY; have hm := h.hmid
  have hPV : x.P.verts =
      (x.radX.subpath x.ax x.bx).verts ++ x.mid.verts.tail ++
        (x.radY.subpath x.ay x.by_).verts.reverse.tail := by
    simp [P, lcMidPath, Path.append, Path.reverse]
  have hPE : x.P.edges =
      (x.radX.subpath x.ax x.bx).edges ++ x.mid.edges ++
        (x.radY.subpath x.ay x.by_).edges.reverse := by
    simp [P, lcMidPath, Path.append, Path.reverse]
  constructor
  · rw [hPE]; simp [Path.subpath, lmd]; wr_omega
  · rw [hPE, hPV]; simp [Path.subpath]; wr_omega

end LpRunCycSideIn

private theorem lpCsr_offs_getElem' (Ls : List (List ℕ)) (k j : ℕ) (hj : j = Ls.length)
    (h : j < (csrListOffs Ls ++ List.replicate k 0).length) :
    (csrListOffs Ls ++ List.replicate k 0)[j]'h = Ls.flatten.length := by
  subst hj; exact lpCsr_offs_getElem Ls k h

private theorem lpCsr_offs_set' (Ls : List (List ℕ)) (X : List ℕ) (nLev j v : ℕ)
    (hj : j = Ls.length) (hv : v = Ls.flatten.length + X.length) (hlt : Ls.length < nLev) :
    (csrListOffs Ls ++ List.replicate (nLev - Ls.length) 0).set (j + 1) v =
      csrListOffs (Ls ++ [X]) ++ List.replicate (nLev - (Ls ++ [X]).length) 0 := by
  subst hj hv
  rw [lpCsr_offs_set Ls X _ (by wr_omega)]
  simp [Nat.sub_sub]

private theorem lp_gam_merge (Gs : List (List ℕ)) (gam : List ℕ) (d c : ℕ)
    (hd : gam.length ≤ d) (hc : Gs.flatten.length + d ≤ c) :
    Gs.flatten ++ (gam ++ List.replicate (d - gam.length) 0) ++
        List.replicate (c - Gs.flatten.length - d) 0 =
      (Gs ++ [gam]).flatten ++ List.replicate (c - (Gs ++ [gam]).flatten.length) 0 := by
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.length_append, List.replicate_append_replicate]
  congr 3
  wr_omega

private theorem lp_list_split3 (p : ℕ) (A X Z : List ℕ) :
    Assn.list p (A ++ X ++ Z) =
      Assn.list p A * Assn.list (p + A.length) X * Assn.list (p + A.length + X.length) Z := by
  rw [Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc]

private theorem lp_free_eq_list (p n : ℕ) : Assn.free p n = Assn.list p (List.replicate n 0) := by
  simp [Assn.free]

private theorem lp_list_free_split (p : ℕ) (A : List ℕ) (n k : ℕ) (hk : k ≤ n) :
    Assn.list p (A ++ List.replicate n 0) =
      Assn.list p A * Assn.free (p + A.length) k * Assn.free (p + A.length + k) (n - k) := by
  rw [Assn.list_append, ← lp_free_eq_list, lp_free_split (h := p + A.length) hk, mul_assoc]

private instance lpRunCycSide_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

set_option maxHeartbeats 2000000 in
public theorem lpRunCyclesSide_meets {w : ℕ} {p : Program} {fn arcP midP spliceP traceP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesSide arcP midP spliceP traceP))
    (harc : Meets w p arcP ((lcCycleArcAvoidingSpec w).withCost fun x _ =>
      lcCycleArcAvoidingCost x.C.verts.length))
    (hmid : Meets w p midP ((lcRunMidPathSpec w).withCost fun x _ => lcRunMidPathCost x))
    (hspl : Meets w p spliceP ((lpRunCyclesSpliceSpec w).withCost fun x _ =>
      lpRunCyclesSpliceCost x.arc.edges.length x.mid.edges.length))
    (htr : Meets w p traceP ((layerTraceCycleSpec w).withCost fun x _ =>
      320 * x.D.verts.length + 80)) :
    Meets w p fn ((lpRunCyclesSideSpec w).withCost fun x _ =>
      lpRunCyclesSideCost x.C.verts.length x.lmd) := by
  sep_enter x with hok hfit
  obtain ⟨hPE, hPV⟩ := LpRunCycSideIn.P_lens hok
  obtain ⟨hpCV, hpCE, hpRXV, hpRXE, hpMV, hpME, hpRYV, hpRYE, hpDV, hpDE, hpG, hpDVO, hpDEO,
    hpGO, hpIN, hpEC, hpCh, hs0, hs1, hs2, hs3, hs4, hL2, hu, hv, ha0, ha1, hw10⟩ := hfit
  obtain ⟨⟨hEl, hGl, hlt⟩, ⟨hCE, hL0, huC, hvC⟩, hX, hY, hm, hrev, ⟨hc1, hc2, hc3⟩,
    ⟨hrV, hrE, hrG⟩, ⟨htrV, htrE⟩⟩ := hok
  dsimp only [lpRunCyclesSideCost, lcCycleArcAvoidingCost, lcRunMidPathCost,
    lpRunCyclesSpliceCost] at *
  simp only [lpCsrTab]
  have hlmdE : x.lmd = x.bx - x.ax + x.mid.edges.length + (x.by_ - x.ay) := rfl
  have hPE' : (lcMidPath x.radX x.ax x.bx x.mid x.radY x.ay x.by_).edges.length = x.lmd := hPE
  have hPV' : (lcMidPath x.radX x.ax x.bx x.mid x.radY x.ay x.by_).edges.length + 1 =
      (lcMidPath x.radX x.ax x.bx x.mid x.radY x.ay x.by_).verts.length := hPV
  have hVOL : (csrListOffs x.Vs ++ List.replicate (x.nLev - x.Vs.length) 0).length =
      x.nLev + 1 := by simp [lpCsr_offs_length]; wr_omega
  have hEOL : (csrListOffs x.Es ++ List.replicate (x.nLev - x.Es.length) 0).length =
      x.nLev + 1 := by simp [lpCsr_offs_length]; wr_omega
  have hGOL : (csrListOffs x.Gs ++ List.replicate (x.nLev - x.Gs.length) 0).length =
      x.nLev + 1 := by simp [lpCsr_offs_length]; wr_omega
  sep_step
  rw [lpCsr_offs_getElem] at hoffV; subst hoffV
  sep_step
  rw [lpCsr_offs_getElem' x.Es _ _ hEl.symm] at hoffE; subst hoffE
  sep_step
  rw [lpCsr_offs_getElem' x.Gs _ _ hGl.symm] at hoffG; subst hoffG
  sep_apply (lp_free_split (h := s0) (k := x.C.verts.length + 1) (n := x.cap) hc1)
  sep_apply (lp_free_split (h := s1) (k := x.C.verts.length) (n := x.cap) (by wr_omega))
  sep_step from (⟨x.C, x.u, x.v, x.a0, x.a1⟩ : CycleArcInput)
  subst hla
  sep_step from (⟨x.radX, x.ax, x.bx, x.mid, x.radY, x.ay, x.by_, x.cap, x.cap⟩ :
    LcRunMidPathInput)
  subst hlmd
  sep_step from (⟨lcCycleArcAvoiding x.C x.u x.v [x.a0, x.a1],
    lcMidPath x.radX x.ax x.bx x.mid x.radY x.ay x.by_, x.rev, x.Vs.flatten, x.Es.flatten,
    x.capV - x.Vs.flatten.length, x.capE - x.Es.flatten.length⟩ : LpRunCycSpliceIn)
  have hDdef : LpRunCycSpliceIn.D ⟨lcCycleArcAvoiding x.C x.u x.v [x.a0, x.a1],
      lcMidPath x.radX x.ax x.bx x.mid x.radY x.ay x.by_, x.rev, x.Vs.flatten, x.Es.flatten,
      x.capV - x.Vs.flatten.length, x.capE - x.Es.flatten.length⟩ = x.D := rfl
  have hDVL : x.D.verts.length = (lcCycleArcAvoiding x.C x.u x.v [x.a0, x.a1]).edges.length +
      (lcMidPath x.radX x.ax x.bx x.mid x.radY x.ay x.by_).edges.length := by assumption
  have hDEL : x.D.edges.length = (lcCycleArcAvoiding x.C x.u x.v [x.a0, x.a1]).edges.length +
      (lcMidPath x.radX x.ax x.bx x.mid x.radY x.ay x.by_).edges.length := by assumption
  rw [hDdef]
  subst hld
  sep_apply (lp_list_split3 pDV x.Vs.flatten x.D.verts
    (List.replicate (x.capV - x.Vs.flatten.length - x.D.verts.length) 0))
  sep_apply (lp_list_split3 pDE x.Es.flatten x.D.edges
    (List.replicate (x.capE - x.Es.flatten.length - x.D.edges.length) 0))
  sep_apply (lp_list_free_split pG x.Gs.flatten (x.capG - x.Gs.flatten.length)
    x.D.verts.length (by wr_omega))
  sep_apply (lp_free_split (h := s4) (k := x.D.verts.length) (n := x.cap) (by wr_omega))
  sep_step from (⟨x.D, x.isNodeTab, x.edgeCellTab, x.chordTab⟩ : TraceCycleInput)
  subst hg
  have hgam : traceCycleDet x.D (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab) = x.gam := rfl
  rw [hgam]
  have hgamL : x.gam.length =
      (traceCycleNodeIdxs x.D fun v => decide (x.isNodeTab.getD v 0 ≠ 0)).length := by
    simp [LpRunCycSideIn.gam, traceCycleDet]
  sep_step; sep_step; sep_step
  rw [lpCsr_offs_set' x.Vs x.D.verts x.nLev _ _ rfl (by wr_omega) hlt,
    lpCsr_offs_set' x.Es x.D.edges x.nLev _ _ hEl.symm (by wr_omega) (by wr_omega),
    lpCsr_offs_set' x.Gs x.gam x.nLev _ _ hGl.symm (by wr_omega) (by wr_omega)]
  sep_apply (lp_list_split3 pDV x.Vs.flatten x.D.verts
    (List.replicate (x.capV - x.Vs.flatten.length - x.D.verts.length) 0)).symm
  sep_apply (lp_list_split3 pDE x.Es.flatten x.D.edges
    (List.replicate (x.capE - x.Es.flatten.length - x.D.edges.length) 0)).symm
  sep_apply (lp_free_eq_list (pG + x.Gs.flatten.length + x.D.verts.length)
    (x.capG - x.Gs.flatten.length - x.D.verts.length))
  rw [show pG + x.Gs.flatten.length + x.D.verts.length =
    pG + x.Gs.flatten.length + (x.gam ++ List.replicate (x.D.verts.length - x.gam.length) 0).length
    by simp; wr_omega]
  sep_apply (lp_list_split3 pG x.Gs.flatten
    (x.gam ++ List.replicate (x.D.verts.length - x.gam.length) 0)
    (List.replicate (x.capG - x.Gs.flatten.length - x.D.verts.length) 0)).symm
  rw [lpCsr_flat_snoc, lpCsr_flat_snoc, lp_gam_merge x.Gs x.gam _ _ (by wr_omega) (by wr_omega)]
  sep_run
  simp only [lpCsrTab]
  sep_entail

end MinorDecomp
