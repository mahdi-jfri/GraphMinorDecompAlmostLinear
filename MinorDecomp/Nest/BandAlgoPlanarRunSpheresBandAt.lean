/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresDescAt
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresBand
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Band Outputs from the Tables of Stages (a) to (e) (`lpRunSpheresBandAt`)

`lpRunSpheresBandAt` reads the pointers and numbers that `lpRunSpheresBand` needs from the
descriptors of stages (a) to (d), from the slots of the two spheres and from the input words, and
calls it. The outputs of the band go into the block at `q`: the scratch words of the out masks,
`Vout`, `Eout`, six work masks, the cuts and joins of both openings, and the selector. The two
entry arrays after the selector stay zero.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The data of the band outputs from the spheres `x0`, `x1` and the stages of `z`. -/
noncomputable abbrev lpRunBandOf (z : LpRunSphStIn) (x0 x1 : LpRunSphIn) : LpRunBandIn :=
  ⟨z.I, x0.pl.sp.ports, x1.pl.sp.ports, z.cyc.D1.map Cycle.verts, z.cyc.D2.map Cycle.verts,
    x0.pl.sp.M, x1.pl.sp.M, (planarCropDet z.I).vMask_g, z.rc2.zMask, z.rc2.rectVMask,
    (planarCropDet z.I).eMask_g, z.rc2.rectEMask, z.rc2.selAll⟩

/-- The data of the band outputs of stage (e). -/
noncomputable abbrev LpRunSphStIn.band (z : LpRunSphStIn) : LpRunBandIn :=
  lpRunBandOf z (z.sph 0) (z.sph 1)

/-- Write the outputs of the band from the tables of stages (a) to (e). -/
wram_def lpRunSpheresBandAt (bandP : ℕ)
    (pIn, s, nI, gn, gm, S, pCD, pRD, pFD, pYD, b0, b1, q) {
  pVM := mem[pCD + 1]
  pEM := mem[pCD + 2]
  pZM := mem[pRD + 1]
  pSelAll := mem[pRD + 2]
  pRVM := mem[pRD + 16]
  pREM := mem[pRD + 17]
  nR := mem[pRD + 35]
  nL := mem[pRD + 37]
  i1 := mem[pFD + 25]
  i2 := mem[pFD + 26]
  pDV0F := mem[pYD + 0]
  pDV0O := mem[pYD + 1]
  pDV1F := mem[pYD + 4]
  pDV1O := mem[pYD + 5]
  F0 := mem[b0 + 14 * S]
  F1 := mem[b1 + 14 * S]
  e6 := mem[pIn + 6]
  e7 := mem[pIn + 7]
  e8 := mem[pIn + 8]
  g0 := e7 - e6
  g1 := e8 - e7
  c0 := q + 2 + 5 * gm + 8 * gn
  r := bandP(pIn, s, nI, gn, gm, b0 + 27 * S, 2 + nR + i1, b1 + 27 * S, 2 + nL + i2, pDV0F,
    pDV0O, pDV1F, pDV1O, b0 + 12 * S, F0, b1 + 12 * S, F1, pVM, pZM, pRVM, pEM, pREM, pSelAll,
    g0, g1, q, q + 2 + 4 * gm + gn, q + 2 + 4 * gm + 2 * gn, q + 2 + 5 * gm + 2 * gn, c0, c0 + g0,
    c0 + 2 * g0, c0 + 2 * g0 + g1, c0 + 2 * g0 + 2 * g1)
  return 0
}

/-- The tables of one opening sphere that the band outputs read: the sphere tables, the map
tables and the numbers of slot `14`. -/
noncomputable def lpRunSphBandTabs (x : LpRunSphIn) (S b : ℕ) : Assn :=
  lpRunSphTabs x.pl.sp (x.ptrsAt b) x.pl.ch *
    lpRunSphMapTabs x.pl.sp.M (b + 9 * S) (b + 10 * S) (b + 11 * S) (b + 12 * S) *
    Assn.list (b + 14 * S) (lpRunSphNums x)

/-- The facts that `lpRunSpheresBandAt` needs. -/
def LpRunSpheresBandAtFits (z : LpRunSphStIn) (w pIn b0 b1 q : ℕ) (ptCrop : LpRunCropPtrs)
    (ptRect : LpRunRectPtrs) (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs) : Prop :=
  b0 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m < 2 ^ w ∧
    b1 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m < 2 ^ w ∧
    1 + 4 * (z.sph 0).pl.sp.M.F ≤ z.S ∧ 1 + 4 * (z.sph 1).pl.sp.M.F ≤ z.S ∧
    2 + z.rc2.inR.length + z.rb.inG1.length ≤ z.S ∧
    2 + z.rc2.inL.length + z.rb.inG2.length ≤ z.S ∧
    q + lpRunBandSpace z.I.S.graph.n z.I.S.graph.m z.I.n (z.I.nG ⟨0, by decide⟩)
      (z.I.nG ⟨1, by decide⟩) < 2 ^ w ∧
    ptCrop.Fits z.I w ∧ ptRect.Fits z.I z.st w ∧ ptRef.Fits z.I z.st w ∧
    ptCyc.Fits z.I z.st w ∧ pIn + z.I.enc.length < 2 ^ w ∧ 40 < 2 ^ w

/-- The addresses of the outputs of the band in the block at `q`. -/
noncomputable def lpRunBandOuts (z : LpRunSphStIn) (q : ℕ) : Assn :=
  let n := z.I.S.graph.n
  let m := z.I.S.graph.m
  let g0 := z.I.nG ⟨0, by decide⟩
  let g1 := z.I.nG ⟨1, by decide⟩
  let c0 := q + 2 + 5 * m + 8 * n
  let x := z.band
  Assn.list (q + 2 + 4 * m + n) (bandVoutMaskDet x.n x.vMask x.zMask x.rectVMask
      (markListMask x.n (x.ports0 ++ x.ports1))) *
    Assn.list (q + 2 + 4 * m + 2 * n) (bandEoutMaskDet x.I.S.graph x.eMask x.zMask x.rectEMask) *
    Assn.list c0 ((List.range x.cuts0.nG).map x.cuts0.cutAt) *
    Assn.list (c0 + 2 * g0) ((List.range x.cuts1.nG).map x.cuts1.cutAt) *
    Assn.list (c0 + g0) ((List.range x.cuts0.nG).map x.cuts0.joinAt) *
    Assn.list (c0 + 2 * g0 + g1) ((List.range x.cuts1.nG).map x.cuts1.joinAt) *
    Assn.free (c0 + 2 * g0 + 2 * g1 + z.I.n) g0 * Assn.free (c0 + 3 * g0 + 2 * g1 + z.I.n) g1 *
    Assn.list (c0 + 2 * g0 + 2 * g1) (bandSelDet x.selAll x.I.n)

/-- Spec of `lpRunSpheresBandAt`. -/
noncomputable def lpRunSpheresBandAtSpec (w : ℕ) :
    Spec (LpRunSphStIn × LpRunCropPtrs × LpRunRectPtrs × LpRunRefBandPtrs × LpRunCyclesPtrs) where
  pre := fun (z, ptCrop, ptRect, ptRef, ptCyc) args =>
    ⨆ (pIn : ℕ) (b0 : ℕ) (b1 : ℕ) (q : ℕ),
      ⌜args = [pIn, z.I.s, z.I.n, z.I.S.graph.n, z.I.S.graph.m, z.S, ptCrop.pDesc,
          ptRect.pDesc, ptRef.pDesc, ptCyc.pDesc, b0, b1, q] ∧ z.band.Ok ∧
        LpRunSpheresBandAtFits z w pIn b0 b1 q ptCrop ptRect ptRef ptCyc⌝ *
      Assn.list pIn z.I.enc * lpRunCropTabs z.I ptCrop * lpRunSphStTabs z ptRect ptRef ptCyc *
      lpRunSphBandTabs (z.sph 0) z.S b0 * lpRunSphBandTabs (z.sph 1) z.S b1 *
      Assn.free q (lpRunBandSpace z.I.S.graph.n z.I.S.graph.m z.I.n (z.I.nG ⟨0, by decide⟩)
        (z.I.nG ⟨1, by decide⟩))
  post := fun (z, ptCrop, ptRect, ptRef, ptCyc) args ret =>
    ⨆ (pIn : ℕ) (b0 : ℕ) (b1 : ℕ) (q : ℕ),
      ⌜args = [pIn, z.I.s, z.I.n, z.I.S.graph.n, z.I.S.graph.m, z.S, ptCrop.pDesc,
          ptRect.pDesc, ptRef.pDesc, ptCyc.pDesc, b0, b1, q] ∧ ret = 0⌝ *
      Assn.list pIn z.I.enc * lpRunCropTabs z.I ptCrop * lpRunSphStTabs z ptRect ptRef ptCyc *
      lpRunSphBandTabs (z.sph 0) z.S b0 * lpRunSphBandTabs (z.sph 1) z.S b1 *
      lpRunBandOuts z q

/-- Time of `lpRunSpheresBandAt`. -/
noncomputable def lpRunSpheresBandAtCost (z : LpRunSphStIn) : ℕ :=
  lpRunSpheresBandCost z.band + 300

end

/-- The tables of stage (d) other than the descriptor and the vertex lists of the cycles. -/
noncomputable def lpRunCycRestB (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunCyclesPtrs) : Assn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  let cyc := planarCyclesDet I cr rc2 rb
  let d1e := cyc.D1.map Cycle.edges
  let d2e := cyc.D2.map Cycle.edges
  Assn.list pt.pD1EF d1e.flatten * Assn.list pt.pD1EO (csrListOffs d1e) *
  Assn.list pt.pD2EF d2e.flatten * Assn.list pt.pD2EO (csrListOffs d2e) *
  Assn.list pt.pG1F cyc.Γ1.flatten * Assn.list pt.pG1O (csrListOffs cyc.Γ1) *
  Assn.list pt.pG2F cyc.Γ2.flatten * Assn.list pt.pG2O (csrListOffs cyc.Γ2)

/-- The tables of stages (b), (c), (d) as the tables that the band outputs read, and the rest. -/
theorem lpRunSphSt_split_B (z : LpRunSphStIn) (ptRect : LpRunRectPtrs)
    (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs) :
    lpRunSphStTabs z ptRect ptRef ptCyc =
      Assn.list ptRect.pDesc (lpRunRectDesc z.I z.st ptRect) *
      Assn.list ptRect.pZMask z.rc2.zMask * Assn.list ptRect.pSelAll z.rc2.selAll *
      Assn.list ptRect.pRectVMask z.rc2.rectVMask *
      Assn.list ptRect.pRectEMask z.rc2.rectEMask * lpRunRectRestB z.I z.st ptRect *
      lpRunRefBandTabs z.I z.st ptRef z.surfCh *
      (Assn.list ptCyc.pDesc (lpRunCyclesDesc z.I z.st ptCyc) *
        Assn.list ptCyc.pD1VF (z.cyc.D1.map Cycle.verts).flatten *
        Assn.list ptCyc.pD1VO (csrListOffs (z.cyc.D1.map Cycle.verts)) *
        Assn.list ptCyc.pD2VF (z.cyc.D2.map Cycle.verts).flatten *
        Assn.list ptCyc.pD2VO (csrListOffs (z.cyc.D2.map Cycle.verts)) *
        lpRunCycRestB z.I z.st ptCyc) := by
  unfold lpRunSphStTabs
  rw [lpRunRect_split_B]
  congr 1
  unfold lpRunCyclesTabs lpRunCycRestB
  generalize planarCyclesDet z.I (planarCropDet z.I) z.rc2 z.rb = cyc
  dsimp only
  ac_rfl

/-- The tables of a sphere that the band outputs do not read. -/
noncomputable def lpRunSphBandRest (x : LpRunSphIn) (S b : ℕ) : Assn :=
  Assn.list (x.ptrsAt b).pMEnc x.pl.sp.M.encode *
    Assn.list (x.ptrsAt b).pFace (x.pl.sp.cells.map Cell.face) *
    Assn.list (x.ptrsAt b).pNp (x.pl.sp.cells.map fun c => c.ports.length) *
    Assn.list (x.ptrsAt b).pPF (x.pl.sp.cells.map Cell.ports).flatten *
    Assn.list (x.ptrsAt b).pPO (csrListOffs (x.pl.sp.cells.map Cell.ports)) *
    Assn.list (x.ptrsAt b).pVF (x.pl.sp.cells.map Cell.verts).flatten *
    Assn.list (x.ptrsAt b).pVO (csrListOffs (x.pl.sp.cells.map Cell.verts)) *
    Assn.list (x.ptrsAt b).pEF (x.pl.sp.cells.map Cell.edges).flatten *
    Assn.list (x.ptrsAt b).pEO (csrListOffs (x.pl.sp.cells.map Cell.edges)) *
    Assn.list (x.ptrsAt b).pFA x.pl.sp.faceAs * Assn.list (x.ptrsAt b).pFB x.pl.sp.faceBs *
    Assn.list (x.ptrsAt b).pCh x.pl.ch *
    Assn.list (x.ptrsAt b).pGamF x.pl.sp.Γ.flatten *
    Assn.list (x.ptrsAt b).pGamO (csrListOffs x.pl.sp.Γ) *
    Assn.list (x.ptrsAt b).pInVF x.pl.sp.insideV.flatten *
    Assn.list (x.ptrsAt b).pInEF x.pl.sp.insideE.flatten *
    Assn.list (x.ptrsAt b).pCoreV x.pl.sp.coreV * Assn.list (x.ptrsAt b).pCoreE x.pl.sp.coreE *
    (Assn.list (b + 9 * S) (mapT0Table x.pl.sp.M.toMap) *
      Assn.list (b + 10 * S) (mapT1Table x.pl.sp.M.toMap) *
      Assn.list (b + 11 * S) (mapT2Table x.pl.sp.M.toMap))

/-- The tables of a sphere that the band outputs read, and the rest. -/
theorem lpRunSphBand_split (x : LpRunSphIn) (S b : ℕ) (hS : x.pl.S = S) :
    lpRunSphBandTabs x S b = Assn.list (b + 27 * S) x.pl.sp.ports *
      Assn.list (b + 12 * S) (nodeMapLabEnc x.pl.sp.M) * Assn.list (b + 14 * S) (lpRunSphNums x) *
      lpRunSphBandRest x S b := by
  have hP : (x.ptrsAt b).pPorts = b + 27 * S := by
    simp [LpRunSphIn.ptrsAt, LpRunSphIn.ptrs, hS]
  unfold lpRunSphBandTabs lpRunSphTabs lpRunSphMapTabs lpRunSphBandRest
  rw [hP]
  generalize x.ptrsAt b = pt
  generalize x.pl.sp = sp
  dsimp only
  ac_rfl

/-- The free block of the band outputs, cut into the blocks of `lpRunSpheresBand` and the two
entry arrays. -/
theorem lpRunBand_free (q n m nI g0 g1 : ℕ) :
    Assn.free q (lpRunBandSpace n m nI g0 g1) =
      Assn.free q (2 + 4 * m + n) * Assn.free (q + 2 + 4 * m + n) n *
      Assn.free (q + 2 + 4 * m + 2 * n) m * Assn.free (q + 2 + 5 * m + 2 * n) (6 * n) *
      Assn.free (q + 2 + 5 * m + 8 * n) g0 * Assn.free (q + 2 + 5 * m + 8 * n + g0) g0 *
      Assn.free (q + 2 + 5 * m + 8 * n + 2 * g0) g1 *
      Assn.free (q + 2 + 5 * m + 8 * n + 2 * g0 + g1) g1 *
      Assn.free (q + 2 + 5 * m + 8 * n + 2 * g0 + 2 * g1) nI *
      Assn.free (q + 2 + 5 * m + 8 * n + 2 * g0 + 2 * g1 + nI) g0 *
      Assn.free (q + 2 + 5 * m + 8 * n + 3 * g0 + 2 * g1 + nI) g1 := by
  unfold lpRunBandSpace
  rw [show 2 + 5 * m + 8 * n + 3 * g0 + 3 * g1 + nI = (2 + 4 * m + n) + (n + (m + (6 * n +
    (g0 + (g0 + (g1 + (g1 + (nI + (g0 + g1))))))))) by ring]
  simp only [Assn.free_add']
  simp only [show q + (2 + 4 * m + n) = q + 2 + 4 * m + n by ring,
    show q + 2 + 4 * m + n + n = q + 2 + 4 * m + 2 * n by ring,
    show q + 2 + 4 * m + 2 * n + m = q + 2 + 5 * m + 2 * n by ring,
    show q + 2 + 5 * m + 2 * n + 6 * n = q + 2 + 5 * m + 8 * n by ring,
    show q + 2 + 5 * m + 8 * n + g0 + g0 = q + 2 + 5 * m + 8 * n + 2 * g0 by ring,
    show q + 2 + 5 * m + 8 * n + 2 * g0 + g1 + g1 = q + 2 + 5 * m + 8 * n + 2 * g0 + 2 * g1 by
      ring,
    show q + 2 + 5 * m + 8 * n + 2 * g0 + 2 * g1 + nI + g0 =
      q + 2 + 5 * m + 8 * n + 3 * g0 + 2 * g1 + nI by ring]
  ac_rfl

/-- The pointers and numbers that `lpRunSpheresBandAt` reads from the descriptors. -/
theorem lpRunBandAt_vals (z : LpRunSphStIn) (ptCrop : LpRunCropPtrs) (ptRect : LpRunRectPtrs)
    (ptCyc : LpRunCyclesPtrs) :
    (lpRunCropDesc z.I ptCrop).getD 1 0 = ptCrop.pVMask ∧
      (lpRunCropDesc z.I ptCrop).getD 2 0 = ptCrop.pEMask ∧
      (lpRunRectDesc z.I z.st ptRect).getD 1 0 = ptRect.pZMask ∧
      (lpRunRectDesc z.I z.st ptRect).getD 2 0 = ptRect.pSelAll ∧
      (lpRunRectDesc z.I z.st ptRect).getD 16 0 = ptRect.pRectVMask ∧
      (lpRunRectDesc z.I z.st ptRect).getD 17 0 = ptRect.pRectEMask ∧
      (lpRunCyclesDesc z.I z.st ptCyc).getD 0 0 = ptCyc.pD1VF ∧
      (lpRunCyclesDesc z.I z.st ptCyc).getD 1 0 = ptCyc.pD1VO ∧
      (lpRunCyclesDesc z.I z.st ptCyc).getD 4 0 = ptCyc.pD2VF ∧
      (lpRunCyclesDesc z.I z.st ptCyc).getD 5 0 = ptCyc.pD2VO := by
  simp only [lpRunCropDesc, lpRunRectDesc, lpRunCyclesDesc, List.getD_cons_succ,
    List.getD_cons_zero, and_self]

/-- The input tables of the band outputs, one by one. -/
theorem lpRunBandOf_inTabs (z : LpRunSphStIn) (x0 x1 : LpRunSphIn) (E : List ℕ)
    (hE : z.I.enc = E)
    (pIn pP0 pP1 pDV0F pDV0O pDV1F pDV1O pLb0 pLb1 pVM pZM pRVM pEM pREM pSelAll : ℕ) :
    Assn.list pIn E * Assn.list pP0 x0.pl.sp.ports * Assn.list pP1 x1.pl.sp.ports *
      Assn.list pDV0F (z.cyc.D1.map Cycle.verts).flatten *
      Assn.list pDV0O (csrListOffs (z.cyc.D1.map Cycle.verts)) *
      Assn.list pDV1F (z.cyc.D2.map Cycle.verts).flatten *
      Assn.list pDV1O (csrListOffs (z.cyc.D2.map Cycle.verts)) *
      Assn.list pLb0 (nodeMapLabEnc x0.pl.sp.M) * Assn.list pLb1 (nodeMapLabEnc x1.pl.sp.M) *
      Assn.list pVM (planarCropDet z.I).vMask_g * Assn.list pZM z.rc2.zMask *
      Assn.list pRVM z.rc2.rectVMask * Assn.list pEM (planarCropDet z.I).eMask_g *
      Assn.list pREM z.rc2.rectEMask * Assn.list pSelAll z.rc2.selAll =
    lpRunBandInTabs (lpRunBandOf z x0 x1) pIn pP0 pP1 pDV0F pDV0O pDV1F pDV1O pLb0 pLb1 pVM pZM
      pRVM pEM pREM pSelAll := by
  subst hE; rfl

/-- The parts of the gap radial paths of the two openings have the numbers of gap radial paths as
lengths. -/
public theorem lpRunIn_parts_nG (I : Lemma107PlanarInput) :
    (I.parts.getD (5 + 0) []).length = I.nG ⟨0, by decide⟩ ∧
      (I.parts.getD (5 + 1) []).length = I.nG ⟨1, by decide⟩ := by
  constructor <;> simp [Lemma107PlanarInput.parts, BandKind.openings]

set_option maxHeartbeats 2000000 in
public theorem lpRunSpheresBandAt_meets {w : ℕ} {p : Program} {fn bandF : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresBandAt bandF))
    (hband : Meets w p bandF ((lpRunSpheresBandSpec w).withCost fun x _ =>
      lpRunSpheresBandCost x)) :
    Meets w p fn ((lpRunSpheresBandAtSpec w).withCost fun x _ =>
      lpRunSpheresBandAtCost x.1) := by
  sep_enter ⟨z, ptCrop, ptRect, ptRef, ptCyc⟩ with hok hf
  obtain ⟨hb0, hb1, hF0, hF1, hP0, hP1, hq, hfC, hfR, hfF, hfY, hpI, hw⟩ := hf
  obtain ⟨hC0, -, hC2, hC3, -⟩ := hfC
  obtain ⟨hR0, -, hR2, hR3, -, -, -, -, -, -, -, -, -, -, -, -, -, hR17, hR18, -⟩ := hfR
  have hF0' : ptRef.pDesc + 28 < 2 ^ w := hfF.1
  clear hfF
  obtain ⟨hY0, hY1, hY2, -, -, hY5, hY6, -⟩ := hfY
  obtain ⟨v1, v2, r1, r2, r16, r17, y0, y1, y4, y5⟩ := lpRunBandAt_vals z ptCrop ptRect ptCyc
  obtain ⟨v35, v37, -, -, -, -, -, v25, v26, -, -⟩ := lpRunSpheresCap_vals z ptRect ptRef ptCyc
  obtain ⟨hnP0, hnP1, -, -⟩ := lpRunSphSt_desc_nums z
  obtain ⟨e0, e1⟩ := lpRunIn_nG z.I
  obtain ⟨g0, g1⟩ := lpRunIn_parts_nG z.I
  have hEL := lpRunIn_enc_length z.I
  obtain ⟨hl1, hl2, -, -⟩ := lpRunCyc_lengths z.I (planarCropDet z.I) z.rc2 z.rb
  have hCL : (lpRunCropDesc z.I ptCrop).length = 49 := by simp [lpRunCropDesc]
  have hRL : (lpRunRectDesc z.I z.st ptRect).length = 38 := by simp [lpRunRectDesc]
  have hFL : (lpRunRefBandDesc z.I z.st ptRef).length = 28 := by simp [lpRunRefBandDesc]
  have hYL : (lpRunCyclesDesc z.I z.st ptCyc).length = 18 := by simp [lpRunCyclesDesc]
  obtain ⟨RR, hRR⟩ := lpRunRefBand_desc z.I z.st ptRef z.surfCh
  obtain ⟨hn0, hgn0, hgm0, hS0⟩ := z.sph_dims 0
  obtain ⟨hn1, hgn1, hgm1, hS1⟩ := z.sph_dims 1
  dsimp only [lpRunSpheresBandAtCost]
  unfold LpRunSphStIn.band at hok ⊢
  sep_apply (lpRunCrop_split_B z.I ptCrop)
  sep_apply (lpRunSphSt_split_B z ptRect ptRef ptCyc)
  sep_apply hRR
  sep_apply (lpRunSphBand_split (z.sph 0) z.S b0 hS0)
  sep_apply (lpRunSphBand_split (z.sph 1) z.S b1 hS1)
  sep_apply (lpRunBand_free q z.I.S.graph.n z.I.S.graph.m z.I.n (z.I.nG ⟨0, by decide⟩)
    (z.I.nG ⟨1, by decide⟩))
  generalize hCD : lpRunCropDesc z.I ptCrop = CD at *
  generalize hRD : lpRunRectDesc z.I z.st ptRect = RD at *
  generalize hFD : lpRunRefBandDesc z.I z.st ptRef = FD at *
  generalize hYD : lpRunCyclesDesc z.I z.st ptCyc = YD at *
  generalize hE : z.I.enc = E at *
  with_reducible generalize hx0 : z.sph 0 = x0 at *
  with_reducible generalize hx1 : z.sph 1 = x1 at *
  with_reducible generalize z.rc2.inR.length = nR at *
  with_reducible generalize z.rc2.inL.length = nL at *
  with_reducible generalize z.rb.inG1.length = i1 at *
  with_reducible generalize z.rb.inG2.length = i2 at *
  sep_step; rw [← List.getD_eq_getElem _ 0, v1]
  sep_step; rw [← List.getD_eq_getElem _ 0, v2]
  sep_step; rw [← List.getD_eq_getElem _ 0, r1]
  sep_step; rw [← List.getD_eq_getElem _ 0, r2]
  sep_step; rw [← List.getD_eq_getElem _ 0, r16]
  sep_step; rw [← List.getD_eq_getElem _ 0, r17]
  sep_step; rw [← List.getD_eq_getElem _ 0, v35]
  sep_step; rw [← List.getD_eq_getElem _ 0, v37]
  sep_step; rw [← List.getD_eq_getElem _ 0, v25]
  sep_step; rw [← List.getD_eq_getElem _ 0, v26]
  sep_step; rw [← List.getD_eq_getElem _ 0, y0]
  sep_step; rw [← List.getD_eq_getElem _ 0, y1]
  sep_step; rw [← List.getD_eq_getElem _ 0, y4]
  sep_step; rw [← List.getD_eq_getElem _ 0, y5]
  sep_step
  sep_step
  simp only [lpRunSphNums, List.getElem_cons_zero] at hF0_1 hF1_1
  subst hF0_1 hF1_1
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  have hc0 : (lpRunBandOf z x0 x1).cuts0.nG = z.I.nG ⟨0, by decide⟩ := g0
  have hc1 : (lpRunBandOf z x0 x1).cuts1.nG = z.I.nG ⟨1, by decide⟩ := g1
  have he0 : E.getD 7 0 - E.getD 6 0 = (lpRunBandOf z x0 x1).cuts0.nG := by rw [e0, hc0]
  have he1 : E.getD 8 0 - E.getD 7 0 = (lpRunBandOf z x0 x1).cuts1.nG := by rw [e1, hc1]
  have hp0 : (lpRunBandOf z x0 x1).ports0.length = 2 + nR + i1 := hnP0
  have hp1 : (lpRunBandOf z x0 x1).ports1.length = 2 + nL + i2 := hnP1
  have hm0 : (lpRunBandOf z x0 x1).M0.F = x0.pl.sp.M.F := rfl
  have hm1 : (lpRunBandOf z x0 x1).M1.F = x1.pl.sp.M.F := rfl
  rw [← hc0, ← hc1] at hq ⊢
  unfold lpRunSphSpace at hb0 hb1
  unfold lpRunBandSpace at hq
  iterate 3 sep_step
  rw [he0] at hg0_1
  rw [he1] at hg1_1
  subst hg0_1 hg1_1 hc0_1
  have f4 : ptCyc.pD1VF + (lpRunBandOf z x0 x1).Dv0.flatten.length < 2 ^ w := hY1
  have f6 : ptCyc.pD2VF + (lpRunBandOf z x0 x1).Dv1.flatten.length < 2 ^ w := hY5
  have f5 : (lpRunBandOf z x0 x1).Dv0.length = 3 * z.I.n + 2 := by
    show (List.map Cycle.verts z.cyc.D1).length = _
    rw [List.length_map]; exact hl1
  have f7 : (lpRunBandOf z x0 x1).Dv1.length = 3 * z.I.n + 2 := by
    show (List.map Cycle.verts z.cyc.D2).length = _
    rw [List.length_map]; exact hl2
  have f15 : ptRect.pSelAll + (lpRunBandOf z x0 x1).selAll.length < 2 ^ w := hR3
  have hfits : LpRunBandFits (lpRunBandOf z x0 x1) w pIn (b0 + 27 * z.S) (b1 + 27 * z.S)
      ptCyc.pD1VF ptCyc.pD1VO ptCyc.pD2VF ptCyc.pD2VO (b0 + 12 * z.S) (b1 + 12 * z.S)
      ptCrop.pVMask ptRect.pZMask ptRect.pRectVMask ptCrop.pEMask ptRect.pRectEMask
      ptRect.pSelAll q (q + 2 + 4 * z.I.S.graph.m + z.I.S.graph.n)
      (q + 2 + 4 * z.I.S.graph.m + 2 * z.I.S.graph.n)
      (q + 2 + 5 * z.I.S.graph.m + 2 * z.I.S.graph.n)
      (q + 2 + 5 * z.I.S.graph.m + 8 * z.I.S.graph.n)
      (q + 2 + 5 * z.I.S.graph.m + 8 * z.I.S.graph.n + (lpRunBandOf z x0 x1).cuts0.nG)
      (q + 2 + 5 * z.I.S.graph.m + 8 * z.I.S.graph.n + 2 * (lpRunBandOf z x0 x1).cuts0.nG)
      (q + 2 + 5 * z.I.S.graph.m + 8 * z.I.S.graph.n + 2 * (lpRunBandOf z x0 x1).cuts0.nG +
        (lpRunBandOf z x0 x1).cuts1.nG)
      (q + 2 + 5 * z.I.S.graph.m + 8 * z.I.S.graph.n + 2 * (lpRunBandOf z x0 x1).cuts0.nG +
        2 * (lpRunBandOf z x0 x1).cuts1.nG) := by
    unfold LpRunBandFits
    simp only [LpRunBandIn.n, hp0, hp1, f5, f7]
    rw [hE]
    refine ⟨hpI, ?_, ?_, f4, ?_, f6, ?_, ?_, ?_, hC2, hR2, hR17, hC3, hR18, f15, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, by wr_omega⟩ <;> wr_omega
  clear hF0 hF1 hC0 hC2 hC3 hR0 hR2 hR3 hR17 hR18 hF0' hY0 hY1 hY2 hY5 hY6 f4 f5
    f6 f7 f15 hl1 hl2 v1 v2 r1 r2 r16 r17 y0 y1 y4 y5 v35 v37 v25 v26 hCL hRL hFL hYL hEL hpI
    g0 g1 e0 e1 he0 he1
  sep_apply (lpRunBandOf_inTabs z x0 x1 E hE pIn (b0 + 27 * z.S) (b1 + 27 * z.S) ptCyc.pD1VF
    ptCyc.pD1VO ptCyc.pD2VF ptCyc.pD2VO (b0 + 12 * z.S) (b1 + 12 * z.S) ptCrop.pVMask
    ptRect.pZMask ptRect.pRectVMask ptCrop.pEMask ptRect.pRectEMask ptRect.pSelAll)
  sep_step from (lpRunBandOf z x0 x1)
  sep_apply (lpRunBandOf_inTabs z x0 x1 E hE pIn (b0 + 27 * z.S) (b1 + 27 * z.S) ptCyc.pD1VF
    ptCyc.pD1VO ptCyc.pD2VF ptCyc.pD2VO (b0 + 12 * z.S) (b1 + 12 * z.S) ptCrop.pVMask
    ptRect.pZMask ptRect.pRectVMask ptCrop.pEMask ptRect.pRectEMask ptRect.pSelAll).symm
  sep_step
  subst hCD hRD hFD hYD hE hx0 hx1
  rw [lpRunCrop_split_B z.I ptCrop, lpRunSphSt_split_B z ptRect ptRef ptCyc, hRR,
    lpRunSphBand_split (z.sph 0) z.S b0 hS0, lpRunSphBand_split (z.sph 1) z.S b1 hS1]
  simp only [lpRunBandOuts]
  sep_entail

end MinorDecomp
