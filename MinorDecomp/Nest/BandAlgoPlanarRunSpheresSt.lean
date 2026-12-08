/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSph
public import MinorDecomp.Nest.BandAlgoPlanarRunHost
public import MinorDecomp.Nest.BandAlgoPlanarRunTabs
import MinorDecomp.Wram.FastArithHook

/-!
# The Data of Stage (e) and the Splits of the Earlier Tables

Stage (e) reads the tables of stages (b), (c), (d) (`lpRunSphStTabs`). Each of its parts reads the
descriptors and a few of the tables. The split lemmas of this file write the tables of one stage
as its descriptor, the tables that one part reads, and the other tables, so that each part works
with few atoms. `lpRunSphSt_split` writes `lpRunSphStTabs` as the three descriptors, the input
tables of the sphere of opening `o` at the pointers read from the descriptors
(`lpRunSphAtTabs`), and the rest (`lpRunSphStRest`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The refined band of stage (c). -/
noncomputable abbrev lpRunRB (I : Lemma107PlanarInput) (st : PlanarStripOut) : PlanarRefBandDet :=
  planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)

/-- The common data of stage (e): the input, the strip, the chord table of stage (c), the slot
size, and the fact that the outer face of the refined band is a face. -/
structure LpRunSphStIn where
  I : Lemma107PlanarInput
  st : PlanarStripOut
  surfCh : List ℕ
  S : ℕ
  hout : (lpRunRB I st).outer_ref < (lpRunRB I st).M_ref.F

namespace LpRunSphStIn

variable (z : LpRunSphStIn)

/-- The rectangle cut of stage (b). -/
noncomputable abbrev rc2 : PlanarRectDet := planarRectDet z.I (planarCropDet z.I) z.st

/-- The refined band of stage (c). -/
noncomputable abbrev rb : PlanarRefBandDet := lpRunRB z.I z.st

/-- The level cycles and traces of stage (d). -/
noncomputable abbrev cyc : PlanarCyclesDet :=
  planarCyclesDet z.I (planarCropDet z.I) z.rc2 z.rb

/-- The data of the sphere of opening `o`. -/
noncomputable def sph (o : ℕ) : LpRunSphIn :=
  if o = 0 then
    ⟨⟨z.I.S.graph, z.I.n, z.rb, z.hout, z.rb.f_open1,
      bandOpeningDet z.rc2.xR z.rc2.yR z.rc2.inR z.rb.inG1, z.cyc.D1, z.cyc.Γ1,
      z.cyc.Γ2.getD (3 * z.I.n + 1) [], z.surfCh, z.S⟩,
      z.rc2.xR, z.rc2.yR, z.rc2.inR, z.rb.inG1, z.cyc.Γ2⟩
  else
    ⟨⟨z.I.S.graph, z.I.n, z.rb, z.hout, z.rb.f_open2,
      bandOpeningDet z.rc2.y1 z.rc2.x1 z.rc2.inL z.rb.inG2, z.cyc.D2, z.cyc.Γ2,
      z.cyc.Γ1.getD (3 * z.I.n + 1) [], z.surfCh, z.S⟩,
      z.rc2.y1, z.rc2.x1, z.rc2.inL, z.rb.inG2, z.cyc.Γ1⟩

end LpRunSphStIn

/-- The tables of stages (b), (c), (d). -/
noncomputable def lpRunSphStTabs (z : LpRunSphStIn) (ptRect : LpRunRectPtrs)
    (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs) : Assn :=
  lpRunRectTabs z.I z.st ptRect * lpRunRefBandTabs z.I z.st ptRef z.surfCh *
    lpRunCyclesTabs z.I z.st ptCyc

/-- The pointers of the tables of stages (b), (c), (d) fit in a word. -/
def LpRunSphStFits (z : LpRunSphStIn) (w : ℕ) (ptRect : LpRunRectPtrs)
    (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs) : Prop :=
  ptRect.Fits z.I z.st w ∧ ptRef.Fits z.I z.st w ∧ ptCyc.Fits z.I z.st w ∧
    z.surfCh.length = 10 * z.rb.surfCells.length

/-- The words of one sphere: its `31` slots, the masks of all levels, and the scratch words. -/
def lpRunSphSpace (S nI gn gm : ℕ) : ℕ :=
  31 * S + (3 * nI + 2) * gn + (3 * nI + 2) * gm + (3 * nI + 2) * gn + (3 * nI + 2) * gm +
    (3 * nI + 2) * (5 * S)

/-- The pointers of the tables of the sphere of opening `o` with slots from `b`. -/
def LpRunSphIn.ptrsAt (x : LpRunSphIn) (b : ℕ) : LpRunSphPtrs :=
  let nLev := 3 * x.pl.n + 2
  let pInV := b + 31 * x.pl.S
  let pInE := pInV + nLev * x.pl.G.n
  let pCV := pInE + nLev * x.pl.G.m
  let pCE := pCV + nLev * x.pl.G.n
  x.ptrs b pInV pInE pCV pCE

/-- The tables of stage (b) other than the descriptor and the lists `inR`, `inL`. -/
noncomputable def lpRunRectRestS (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) : Assn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  Assn.list pt.pZl rc2.Zl *
  Assn.list pt.pZMask rc2.zMask *
  Assn.list pt.pSelAll rc2.selAll *
  Assn.list pt.pRailsS (Transaction.mk rc2.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
  Assn.list pt.pRectFace (rc2.rectCells.map Cell.face) *
  Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRectPF rps.flatten *
  Assn.list pt.pRectPO (csrListOffs rps) *
  Assn.list pt.pRectVF rvs.flatten *
  Assn.list pt.pRectVO (csrListOffs rvs) *
  Assn.list pt.pRectEF res.flatten *
  Assn.list pt.pRectEO (csrListOffs res) *
  Assn.list pt.pRectVMask rc2.rectVMask *
  Assn.list pt.pRectEMask rc2.rectEMask *
  Assn.list pt.pInX rc2.inX *
  Assn.list pt.pInY rc2.inY

/-- The tables of stage (b) other than the descriptor and the four masks and the selector that
the band outputs read. -/
noncomputable def lpRunRectRestB (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) : Assn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  Assn.list pt.pZl rc2.Zl *
  Assn.list pt.pRailsS (Transaction.mk rc2.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
  Assn.list pt.pRectFace (rc2.rectCells.map Cell.face) *
  Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRectPF rps.flatten *
  Assn.list pt.pRectPO (csrListOffs rps) *
  Assn.list pt.pRectVF rvs.flatten *
  Assn.list pt.pRectVO (csrListOffs rvs) *
  Assn.list pt.pRectEF res.flatten *
  Assn.list pt.pRectEO (csrListOffs res) *
  Assn.list pt.pInX rc2.inX *
  Assn.list pt.pInR rc2.inR *
  Assn.list pt.pInY rc2.inY *
  Assn.list pt.pInL rc2.inL

/-- The tables of stage (a) other than the descriptor and the two masks of the band. -/
noncomputable def lpRunCropRestB (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) : Assn :=
  let cr := planarCropDet I
  let r0 := I.c + 1
  let r0Verts := (if h : r0 < I.s then (I.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  Assn.list pt.pOmG cr.Ω_g *
  Assn.list pt.pOutT0 (mapT0Table cr.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table cr.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table cr.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc cr.M_out) *
  Assn.list pt.pOutFace (cr.outerCells.map Cell.face) *
  Assn.list pt.pOutNp (cr.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOutPF ops.flatten *
  Assn.list pt.pOutPO (csrListOffs ops) *
  Assn.list pt.pOutVF ovs.flatten *
  Assn.list pt.pOutVO (csrListOffs ovs) *
  Assn.list pt.pOutEF oes.flatten *
  Assn.list pt.pOutEO (csrListOffs oes) *
  Assn.list pt.pSgG cr.S_g.graph.encode *
  Assn.list pt.pSgSites cr.S_g.sites *
  Assn.list pt.pR0Verts r0Verts *
  Assn.list pt.pKeptV cr.keptV *
  Assn.list pt.pKeptE cr.keptE *
  Assn.list pt.pBRay cr.bRay *
  Assn.list pt.pBX0 cr.bX0 *
  Assn.list pt.pBY0 cr.bY0 *
  Assn.list pt.pXsub cr.X_sub *
  Assn.list pt.pYsub cr.Y_sub *
  Assn.list pt.pPcrop cr.P_crop.encode *
  Assn.list pt.pGdcrop cr.Gd_crop.encode *
  Assn.list pt.pMCI0 cr.mCI0

end

/-- The tables of stage (b) as the descriptor, the lists `inR`, `inL`, and the rest. -/
public theorem lpRunRect_split_S (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) :
    lpRunRectTabs I st pt = Assn.list pt.pDesc (lpRunRectDesc I st pt) *
      Assn.list pt.pInR (planarRectDet I (planarCropDet I) st).inR *
      Assn.list pt.pInL (planarRectDet I (planarCropDet I) st).inL * lpRunRectRestS I st pt := by
  unfold lpRunRectTabs lpRunRectRestS
  generalize planarCropDet I = cr
  dsimp only
  ac_rfl

/-- The tables of stage (b) as the descriptor, the tables of the band outputs, and the rest. -/
public theorem lpRunRect_split_B (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) :
    lpRunRectTabs I st pt = Assn.list pt.pDesc (lpRunRectDesc I st pt) *
      Assn.list pt.pZMask (planarRectDet I (planarCropDet I) st).zMask *
      Assn.list pt.pSelAll (planarRectDet I (planarCropDet I) st).selAll *
      Assn.list pt.pRectVMask (planarRectDet I (planarCropDet I) st).rectVMask *
      Assn.list pt.pRectEMask (planarRectDet I (planarCropDet I) st).rectEMask *
      lpRunRectRestB I st pt := by
  unfold lpRunRectTabs lpRunRectRestB
  generalize planarCropDet I = cr
  dsimp only
  ac_rfl

/-- The tables of stage (a) as the descriptor, the two masks of the band, and the rest. -/
public theorem lpRunCrop_split_B (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    lpRunCropTabs I pt = Assn.list pt.pDesc (lpRunCropDesc I pt) *
      Assn.list pt.pVMask (planarCropDet I).vMask_g *
      Assn.list pt.pEMask (planarCropDet I).eMask_g * lpRunCropRestB I pt := by
  unfold lpRunCropTabs lpRunCropRestB
  generalize planarCropDet I = cr
  dsimp only
  ac_rfl

/-- The tables of stage (c) are the descriptor and other tables. -/
public theorem lpRunRefBand_desc (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRefBandPtrs) (surfCh : List ℕ) :
    ∃ R : Assn, lpRunRefBandTabs I st pt surfCh =
      Assn.list pt.pDesc (lpRunRefBandDesc I st pt) * R :=
  ⟨_, by unfold lpRunRefBandTabs; simp only [mul_assoc]; exact rfl⟩

/-- The four lists of stage (d) have one entry for each level. -/
public theorem lpRunCyc_lengths (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (rc2 : PlanarRectDet) (rb : PlanarRefBandDet) :
    (planarCyclesDet I cr rc2 rb).D1.length = 3 * I.n + 2 ∧
      (planarCyclesDet I cr rc2 rb).D2.length = 3 * I.n + 2 ∧
      (planarCyclesDet I cr rc2 rb).Γ1.length = 3 * I.n + 2 ∧
      (planarCyclesDet I cr rc2 rb).Γ2.length = 3 * I.n + 2 := by
  simp [planarCyclesDet]

/-- The fields of the sphere data that do not depend on the opening. -/
public theorem LpRunSphStIn.sph_dims (z : LpRunSphStIn) (o : ℕ) :
    (z.sph o).pl.n = z.I.n ∧ (z.sph o).pl.G.n = z.I.S.graph.n ∧
      (z.sph o).pl.G.m = z.I.S.graph.m ∧ (z.sph o).pl.S = z.S := by
  unfold LpRunSphStIn.sph
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

@[expose] public section

/-- The input tables of the sphere of opening `o`, at the pointers in the descriptors `RD`, `FD`,
`YD` of stages (b), (c), (d). -/
noncomputable def lpRunSphAtTabs (z : LpRunSphStIn) (o : ℕ) (RD FD YD : List ℕ) : Assn :=
  lpRunSphInTabs (z.sph o) (FD.getD 0 0) (FD.getD 1 0) (FD.getD 2 0) (FD.getD 3 0)
    (FD.getD 12 0) (FD.getD 13 0) (FD.getD 6 0) (FD.getD 7 0) (FD.getD 8 0) (FD.getD 9 0)
    (FD.getD 10 0) (FD.getD 11 0) (FD.getD 14 0) (YD.getD (8 + 2 * o) 0)
    (YD.getD (9 + 2 * o) 0) (YD.getD (10 - 2 * o) 0) (YD.getD (11 - 2 * o) 0)
    (YD.getD (4 * o) 0) (YD.getD (4 * o + 1) 0) (YD.getD (4 * o + 2) 0) (YD.getD (4 * o + 3) 0)
    (RD.getD (19 + 2 * o) 0) (FD.getD (15 + o) 0)

/-- The tables of stages (b), (c), (d) other than the descriptors and the input tables of the
sphere of opening `o`: the rest of stage (b) and the side of the other opening, the faces and
terminal counts of the cells and the gap of the other opening, and the cycles of the other opening.
-/
noncomputable def lpRunSphStRest (z : LpRunSphStIn) (o : ℕ) (ptRect : LpRunRectPtrs)
    (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs) : Assn :=
  lpRunRectRestS z.I z.st ptRect *
  Assn.list (if o = 0 then ptRect.pInL else ptRect.pInR)
    (if o = 0 then z.rc2.inL else z.rc2.inR) *
  Assn.list ptRef.pSurfFace (z.rb.surfCells.map Cell.face) *
  Assn.list ptRef.pSurfNp (z.rb.surfCells.map fun c => c.ports.length) *
  Assn.list (if o = 0 then ptRef.pInG2 else ptRef.pInG1) (if o = 0 then z.rb.inG2 else z.rb.inG1) *
  lpRunSphDTabs (if o = 0 then z.cyc.D2 else z.cyc.D1)
    (if o = 0 then ptCyc.pD2VF else ptCyc.pD1VF) (if o = 0 then ptCyc.pD2VO else ptCyc.pD1VO)
    (if o = 0 then ptCyc.pD2EF else ptCyc.pD1EF) (if o = 0 then ptCyc.pD2EO else ptCyc.pD1EO)

/-- The pointers of the input tables of the sphere of opening `o` in the descriptors `RD`, `FD`,
`YD` fit in a word. -/
def LpRunSphAtFits (z : LpRunSphStIn) (o w : ℕ) (RD FD YD : List ℕ) : Prop :=
  LpRunSphInFits (z.sph o) w (FD.getD 0 0) (FD.getD 1 0) (FD.getD 2 0) (FD.getD 3 0)
    (FD.getD 12 0) (FD.getD 13 0) (FD.getD 6 0) (FD.getD 7 0) (FD.getD 8 0) (FD.getD 9 0)
    (FD.getD 10 0) (FD.getD 11 0) (FD.getD 14 0) (YD.getD (8 + 2 * o) 0)
    (YD.getD (9 + 2 * o) 0) (YD.getD (10 - 2 * o) 0) (YD.getD (11 - 2 * o) 0)
    (YD.getD (4 * o) 0) (YD.getD (4 * o + 1) 0) (YD.getD (4 * o + 2) 0) (YD.getD (4 * o + 3) 0)
    (RD.getD (19 + 2 * o) 0) (FD.getD (15 + o) 0)

end

private theorem lpRunSt_one_ne : ((1 : ℕ) = 0) = False := propext ⟨by wr_omega, False.elim⟩

set_option maxHeartbeats 1000000 in
/-- The tables of stages (b), (c), (d) as the three descriptors, the input tables of the sphere of
opening `o`, and the rest. -/
public theorem lpRunSphSt_split (z : LpRunSphStIn) (o : ℕ) (ho : o < 2) (ptRect : LpRunRectPtrs)
    (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs) :
    lpRunSphStTabs z ptRect ptRef ptCyc =
      Assn.list ptRect.pDesc (lpRunRectDesc z.I z.st ptRect) *
      Assn.list ptRef.pDesc (lpRunRefBandDesc z.I z.st ptRef) *
      Assn.list ptCyc.pDesc (lpRunCyclesDesc z.I z.st ptCyc) *
      lpRunSphAtTabs z o (lpRunRectDesc z.I z.st ptRect) (lpRunRefBandDesc z.I z.st ptRef)
        (lpRunCyclesDesc z.I z.st ptCyc) *
      lpRunSphStRest z o ptRect ptRef ptCyc := by
  unfold lpRunSphStTabs
  rw [lpRunRect_split_S]
  obtain rfl | rfl : o = 0 ∨ o = 1 := by wr_omega
  all_goals
    unfold lpRunSphStRest lpRunSphAtTabs lpRunSphInTabs lpRunSphRefTabs lpRunSphDTabs
      lpRunRefBandTabs lpRunCyclesTabs LpRunSphStIn.sph
    simp only [lpRunRectDesc, lpRunRefBandDesc, lpRunCyclesDesc, List.getD_cons_succ,
      List.getD_cons_zero, ↓reduceIte, LpRunSphStIn.rc2, LpRunSphStIn.rb, LpRunSphStIn.cyc,
      lpRunRB, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, lpRunSt_one_ne]
    generalize planarCropDet z.I = cr
    generalize planarRectDet z.I cr z.st = rc2
    generalize planarRefBandDet cr rc2 = rb
    generalize planarCyclesDet z.I cr rc2 rb = cyc
    apply le_antisymm <;> sep_entail

/-- The numbers that the sphere of opening `o` reads from the descriptors. -/
public theorem lpRunSphAt_vals (z : LpRunSphStIn) (o : ℕ) (ho : o < 2) (ptRect : LpRunRectPtrs)
    (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs) :
    (lpRunRectDesc z.I z.st ptRect).getD (31 + 2 * o) 0 = (z.sph o).cStart ∧
      (lpRunRectDesc z.I z.st ptRect).getD (32 - 2 * o) 0 = (z.sph o).cEnd ∧
      (lpRunRectDesc z.I z.st ptRect).getD (35 + 2 * o) 0 = (z.sph o).inSide.length ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD 17 0 = (z.sph o).pl.rb.M_ref.F ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD 18 0 = (z.sph o).pl.rb.outer_ref ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD (19 + o) 0 = (z.sph o).pl.fOpenRef ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD 21 0 = (z.sph o).pl.rb.surfCells.length ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD (25 + o) 0 = (z.sph o).inGap.length ∧
      (lpRunCyclesDesc z.I z.st ptCyc).getD (16 + o) 0 = (z.sph o).pl.Γs.flatten.length := by
  obtain rfl | rfl : o = 0 ∨ o = 1 := by wr_omega
  all_goals
    unfold LpRunSphStIn.sph
    simp only [lpRunRectDesc, lpRunRefBandDesc, lpRunCyclesDesc, List.getD_cons_succ,
      List.getD_cons_zero, ↓reduceIte, LpRunSphStIn.rc2, LpRunSphStIn.rb, LpRunSphStIn.cyc,
      lpRunRB, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, lpRunSt_one_ne, and_self]

/-- The input tables of the sphere of opening `o` fit in a word. -/
public theorem lpRunSphAt_fits (z : LpRunSphStIn) (o : ℕ) (ho : o < 2) (w : ℕ)
    (ptRect : LpRunRectPtrs) (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs)
    (hf : LpRunSphStFits z w ptRect ptRef ptCyc) (hcs : (z.sph o).cStart < 2 ^ w)
    (hce : (z.sph o).cEnd < 2 ^ w) :
    LpRunSphAtFits z o w (lpRunRectDesc z.I z.st ptRect) (lpRunRefBandDesc z.I z.st ptRef)
      (lpRunCyclesDesc z.I z.st ptCyc) := by
  obtain ⟨hfr, hff, hfy, hch⟩ := hf
  unfold LpRunRectPtrs.Fits at hfr
  unfold LpRunRefBandPtrs.Fits at hff
  unfold LpRunCyclesPtrs.Fits at hfy
  obtain ⟨hl1, hl2, hl3, hl4⟩ := lpRunCyc_lengths z.I (planarCropDet z.I)
    (planarRectDet z.I (planarCropDet z.I) z.st)
    (planarRefBandDet (planarCropDet z.I) (planarRectDet z.I (planarCropDet z.I) z.st))
  revert hcs hce
  obtain rfl | rfl : o = 0 ∨ o = 1 := by wr_omega
  all_goals
    unfold LpRunSphAtFits LpRunSphInFits LpRunSphRefFits LpRunSphStIn.sph
    simp only [lpRunRectDesc, lpRunRefBandDesc, lpRunCyclesDesc, List.getD_cons_succ,
      List.getD_cons_zero, ↓reduceIte, LpRunSphStIn.rc2, LpRunSphStIn.rb, LpRunSphStIn.cyc,
      lpRunRB, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, lpRunSt_one_ne] at hfr hff hfy hch ⊢
    intro hcs hce
    wr_omega

end MinorDecomp
