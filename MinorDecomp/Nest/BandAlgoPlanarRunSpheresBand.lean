/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresOut
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresMarks
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresCuts
public import MinorDecomp.Nest.BandAlgoLayersOutProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Band Outputs of Stage (e) (`lpRunSpheresBand`)

After the two opening spheres are built, stage (e) writes the outputs of the band (calls 25 to
27): the out masks, the cuts and joins of the gap radial paths of both openings, and the selector.
`lpRunSpheresBand` makes six calls:

1. the out masks `Vout`, `Eout` (`lpRunSpheresOut`);
2. the three masks of opening `0`, then of opening `1` (`lpRunSpheresMarks`), in a work block of
   `6 n` words at `pM`;
3. the cuts and joins of opening `0`, then of opening `1` (`lpRunSpheresCuts`);
4. the selector (`layerSliceSel`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The data of the band outputs: the input, the terminals, the vertex lists of the level cycles and
the maps of both spheres, the masks of the earlier stages, and the selector table. -/
structure LpRunBandIn where
  I : Lemma107PlanarInput
  ports0 : List ℕ
  ports1 : List ℕ
  Dv0 : List (List ℕ)
  Dv1 : List (List ℕ)
  M0 : NodeMap
  M1 : NodeMap
  vMask : List ℕ
  zMask : List ℕ
  rectVMask : List ℕ
  eMask : List ℕ
  rectEMask : List ℕ
  selAll : List ℕ

namespace LpRunBandIn

variable (x : LpRunBandIn)

/-- The number of vertices. -/
abbrev n : ℕ := x.I.S.graph.n

/-- The top level. -/
abbrev top : ℕ := 3 * x.I.n + 1

/-- The data of the out masks. -/
abbrev outIn : LpRunOutIn :=
  ⟨x.I, x.ports0, x.ports1, x.vMask, x.zMask, x.rectVMask, x.eMask, x.rectEMask⟩

/-- The data of the masks of opening `0`. -/
abbrev marks0 : LpRunMarksIn := ⟨x.ports0, x.Dv0, x.top, x.M0, x.n⟩

/-- The data of the masks of opening `1`. -/
abbrev marks1 : LpRunMarksIn := ⟨x.ports1, x.Dv1, x.top, x.M1, x.n⟩

/-- The data of the cuts of opening `0`. -/
abbrev cuts0 : LpRunCutsIn :=
  ⟨x.I, 0, markListMask x.n x.ports0, markListMask x.n (x.Dv0.getD x.top []),
    markListMask x.n (lcNodeList x.M0)⟩

/-- The data of the cuts of opening `1`. -/
abbrev cuts1 : LpRunCutsIn :=
  ⟨x.I, 1, markListMask x.n x.ports1, markListMask x.n (x.Dv1.getD x.top []),
    markListMask x.n (lcNodeList x.M1)⟩

/-- The facts that the band outputs need. -/
structure Ok : Prop where
  hout : x.outIn.Ok
  hD0 : x.top < x.Dv0.length
  hD1 : x.top < x.Dv1.length
  hc0 : x.cuts0.Ok
  hc1 : x.cuts1.Ok
  hsel : 4 * x.I.n + 4 ≤ x.selAll.length

end LpRunBandIn

/-- Write the out masks, the cuts and joins, and the selector. -/
wram_def lpRunSpheresBand (outP marksP cutsP selP : ℕ)
    (pIn, s, nI, n, m, pP0, n0, pP1, n1, pDV0F, pDV0O, pDV1F, pDV1O, pLb0, F0, pLb1, F1,
      pVM, pZM, pRVM, pEM, pREM, pSelAll, nG0, nG1, pScr, outV, outE, pM, pCut0, pJoin0,
      pCut1, pJoin1, pSel) {
  top := 3 * nI + 1
  r := outP(pIn, pP0, n0, pP1, n1, n, m, pVM, pZM, pRVM, pEM, pREM, pScr, outV, outE)
  r := marksP(pP0, n0, pDV0F, pDV0O, top, pLb0, F0, n, pM, pM + n, pM + 2 * n)
  r := marksP(pP1, n1, pDV1F, pDV1O, top, pLb1, F1, n, pM + 3 * n, pM + 4 * n, pM + 5 * n)
  r := cutsP(pIn, s, 0, nG0, pM, pM + n, pM + 2 * n, pCut0, pJoin0)
  r := cutsP(pIn, s, 1, nG1, pM + 3 * n, pM + 4 * n, pM + 5 * n, pCut1, pJoin1)
  r := selP(pSelAll, nI, pSel)
  return 0
}

/-- The input tables of the band outputs. -/
def lpRunBandInTabs (x : LpRunBandIn)
    (pIn pP0 pP1 pDV0F pDV0O pDV1F pDV1O pLb0 pLb1 pVM pZM pRVM pEM pREM pSelAll : ℕ) : Assn :=
  Assn.list pIn x.I.enc * Assn.list pP0 x.ports0 * Assn.list pP1 x.ports1 *
  Assn.list pDV0F x.Dv0.flatten * Assn.list pDV0O (csrListOffs x.Dv0) *
  Assn.list pDV1F x.Dv1.flatten * Assn.list pDV1O (csrListOffs x.Dv1) *
  Assn.list pLb0 (nodeMapLabEnc x.M0) * Assn.list pLb1 (nodeMapLabEnc x.M1) *
  Assn.list pVM x.vMask * Assn.list pZM x.zMask * Assn.list pRVM x.rectVMask *
  Assn.list pEM x.eMask * Assn.list pREM x.rectEMask * Assn.list pSelAll x.selAll

/-- The pointers of the band outputs fit in a word. -/
def LpRunBandFits (x : LpRunBandIn) (w : ℕ)
    (pIn pP0 pP1 pDV0F pDV0O pDV1F pDV1O pLb0 pLb1 pVM pZM pRVM pEM pREM pSelAll pScr outV outE
      pM pCut0 pJoin0 pCut1 pJoin1 pSel : ℕ) : Prop :=
  let n := x.n
  let m := x.I.S.graph.m
  pIn + x.I.enc.length < 2 ^ w ∧ pP0 + x.ports0.length < 2 ^ w ∧
  pP1 + x.ports1.length < 2 ^ w ∧
  pDV0F + x.Dv0.flatten.length < 2 ^ w ∧ pDV0O + x.Dv0.length + 1 < 2 ^ w ∧
  pDV1F + x.Dv1.flatten.length < 2 ^ w ∧ pDV1O + x.Dv1.length + 1 < 2 ^ w ∧
  pLb0 + x.M0.F < 2 ^ w ∧ pLb1 + x.M1.F < 2 ^ w ∧
  pVM + n < 2 ^ w ∧ pZM + n < 2 ^ w ∧ pRVM + n < 2 ^ w ∧ pEM + m < 2 ^ w ∧
  pREM + m < 2 ^ w ∧ pSelAll + x.selAll.length < 2 ^ w ∧
  pScr + 2 + 4 * m + n < 2 ^ w ∧ outV + n < 2 ^ w ∧ outE + m < 2 ^ w ∧
  pM + 6 * n < 2 ^ w ∧ pCut0 + x.cuts0.nG < 2 ^ w ∧ pJoin0 + x.cuts0.nG < 2 ^ w ∧
  pCut1 + x.cuts1.nG < 2 ^ w ∧ pJoin1 + x.cuts1.nG < 2 ^ w ∧ pSel + x.I.n < 2 ^ w ∧
  5 < 2 ^ w

/-- Spec of `lpRunSpheresBand`. -/
noncomputable def lpRunSpheresBandSpec (w : ℕ) : Spec LpRunBandIn where
  pre := fun x args =>
    ⨆ (pIn : ℕ) (pP0 : ℕ) (pP1 : ℕ) (pDV0F : ℕ) (pDV0O : ℕ) (pDV1F : ℕ) (pDV1O : ℕ) (pLb0 : ℕ)
      (pLb1 : ℕ) (pVM : ℕ) (pZM : ℕ) (pRVM : ℕ) (pEM : ℕ) (pREM : ℕ) (pSelAll : ℕ) (pScr : ℕ)
      (outV : ℕ) (outE : ℕ) (pM : ℕ) (pCut0 : ℕ) (pJoin0 : ℕ) (pCut1 : ℕ) (pJoin1 : ℕ)
      (pSel : ℕ),
      ⌜args = [pIn, x.I.s, x.I.n, x.n, x.I.S.graph.m, pP0, x.ports0.length, pP1,
          x.ports1.length, pDV0F, pDV0O, pDV1F, pDV1O, pLb0, x.M0.F, pLb1, x.M1.F, pVM, pZM,
          pRVM, pEM, pREM, pSelAll, x.cuts0.nG, x.cuts1.nG, pScr, outV, outE, pM, pCut0, pJoin0,
          pCut1, pJoin1, pSel] ∧ x.Ok ∧
        LpRunBandFits x w pIn pP0 pP1 pDV0F pDV0O pDV1F pDV1O pLb0 pLb1 pVM pZM pRVM pEM pREM
          pSelAll pScr outV outE pM pCut0 pJoin0 pCut1 pJoin1 pSel⌝ *
      lpRunBandInTabs x pIn pP0 pP1 pDV0F pDV0O pDV1F pDV1O pLb0 pLb1 pVM pZM pRVM pEM pREM
        pSelAll *
      Assn.free pScr (2 + 4 * x.I.S.graph.m + x.n) * Assn.free outV x.n *
      Assn.free outE x.I.S.graph.m * Assn.free pM (6 * x.n) *
      Assn.free pCut0 x.cuts0.nG * Assn.free pJoin0 x.cuts0.nG *
      Assn.free pCut1 x.cuts1.nG * Assn.free pJoin1 x.cuts1.nG * Assn.free pSel x.I.n
  post := fun x args ret =>
    ⨆ (pIn : ℕ) (pP0 : ℕ) (pP1 : ℕ) (pDV0F : ℕ) (pDV0O : ℕ) (pDV1F : ℕ) (pDV1O : ℕ) (pLb0 : ℕ)
      (pLb1 : ℕ) (pVM : ℕ) (pZM : ℕ) (pRVM : ℕ) (pEM : ℕ) (pREM : ℕ) (pSelAll : ℕ) (pScr : ℕ)
      (outV : ℕ) (outE : ℕ) (pM : ℕ) (pCut0 : ℕ) (pJoin0 : ℕ) (pCut1 : ℕ) (pJoin1 : ℕ)
      (pSel : ℕ),
      ⌜args = [pIn, x.I.s, x.I.n, x.n, x.I.S.graph.m, pP0, x.ports0.length, pP1,
          x.ports1.length, pDV0F, pDV0O, pDV1F, pDV1O, pLb0, x.M0.F, pLb1, x.M1.F, pVM, pZM,
          pRVM, pEM, pREM, pSelAll, x.cuts0.nG, x.cuts1.nG, pScr, outV, outE, pM, pCut0, pJoin0,
          pCut1, pJoin1, pSel] ∧ ret = 0⌝ *
      lpRunBandInTabs x pIn pP0 pP1 pDV0F pDV0O pDV1F pDV1O pLb0 pLb1 pVM pZM pRVM pEM pREM
        pSelAll *
      Assn.list outV (bandVoutMaskDet x.n x.vMask x.zMask x.rectVMask
        (markListMask x.n (x.ports0 ++ x.ports1))) *
      Assn.list outE (bandEoutMaskDet x.I.S.graph x.eMask x.zMask x.rectEMask) *
      Assn.list pCut0 ((List.range x.cuts0.nG).map x.cuts0.cutAt) *
      Assn.list pJoin0 ((List.range x.cuts0.nG).map x.cuts0.joinAt) *
      Assn.list pCut1 ((List.range x.cuts1.nG).map x.cuts1.cutAt) *
      Assn.list pJoin1 ((List.range x.cuts1.nG).map x.cuts1.joinAt) *
      Assn.list pSel (bandSelDet x.selAll x.I.n)

/-- Time of `lpRunSpheresBand`. -/
noncomputable def lpRunSpheresBandCost (x : LpRunBandIn) : ℕ :=
  lpRunSpheresOutCost x.n x.I.S.graph.m x.ports0.length x.ports1.length +
    lpRunSpheresMarksCost x.marks0 + lpRunSpheresMarksCost x.marks1 +
    lpRunSpheresCutsCost x.cuts0 + lpRunSpheresCutsCost x.cuts1 + 50 * x.I.n + 200

end

/-- Six blocks of `n` words. -/
private theorem lpRunBand_six (p n : ℕ) :
    Assn.free p (6 * n) = Assn.free p n * Assn.free (p + n) n * Assn.free (p + 2 * n) n *
      Assn.free (p + 3 * n) n * Assn.free (p + 4 * n) n * Assn.free (p + 5 * n) n := by
  rw [show 6 * n = n + n + n + n + n + n by ring, Assn.free_add', Assn.free_add',
    Assn.free_add', Assn.free_add', Assn.free_add']
  simp only [show p + (n + n) = p + 2 * n by ring, show p + (n + n + n) = p + 3 * n by ring,
    show p + (n + n + n + n) = p + 4 * n by ring, show p + (n + n + n + n + n) = p + 5 * n by ring]

set_option maxHeartbeats 2000000 in
public theorem lpRunSpheresBand_meets {w : ℕ} {p : Program} {fn outP marksP cutsP selP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresBand outP marksP cutsP selP))
    (hou : Meets w p outP ((lpRunSpheresOutSpec w).withCost fun x _ =>
      lpRunSpheresOutCost x.G.n x.G.m x.ports0.length x.ports1.length))
    (hmk : Meets w p marksP ((lpRunSpheresMarksSpec w).withCost fun x _ =>
      lpRunSpheresMarksCost x))
    (hcu : Meets w p cutsP ((lpRunSpheresCutsSpec w).withCost fun y _ => lpRunSpheresCutsCost y))
    (hse : Meets w p selP ((layerSliceSelSpec w).withCost fun x _ => 50 * x.2 + 40)) :
    Meets w p fn ((lpRunSpheresBandSpec w).withCost fun x _ => lpRunSpheresBandCost x) := by
  sep_enter x with hok hfit
  obtain ⟨hout, hD0, hD1, hc0, hc1, hsel⟩ := hok
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
    f19, f20, f21, f22, f23, hw⟩ := hfit
  dsimp only [lpRunSpheresBandCost] at *
  simp only [lpRunBandInTabs]
  have hm0 := markListMask_length x.n x.ports0
  have hm1 := markListMask_length x.n x.ports1
  have hm2 := markListMask_length x.n (x.Dv0.getD x.top [])
  have hm3 := markListMask_length x.n (x.Dv1.getD x.top [])
  have hm4 := markListMask_length x.n (lcNodeList x.M0)
  have hm5 := markListMask_length x.n (lcNodeList x.M1)
  sep_apply (lpRunBand_six pM x.n)
  sep_step
  sep_step from x.outIn
  sep_step from x.marks0
  sep_step from x.marks1
  sep_step from x.cuts0
  sep_step from x.cuts1
  sep_step from (x.selAll, x.I.n)
  sep_run
  simp only [lpRunBandInTabs]
  sep_entail

end MinorDecomp
