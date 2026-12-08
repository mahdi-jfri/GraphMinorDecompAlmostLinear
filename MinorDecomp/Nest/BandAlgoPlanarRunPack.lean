/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunPackCore
import all MinorDecomp.Nest.BandAlgoGluePlanarParts
import MinorDecomp.Wram.FastArithHook

/-!
# Verification of Stage (f) (`lpRunPack`)

Proves `lpRunPack_block_meets`: `lpRunPack prepSP packSP prepBP packBP` meets
`lpRunPackBlockSpec w` with cost `lpRunPackCost`, given its four callees (`lpRunPackSphPrep`,
`lpPackSphereWords`, `lpRunPackBandPrep`, `lpPackBandWords`) by their specifications.

Lifts `lpRunPack_core_meets` (`BandAlgoPlanarRunPackCore.lean`) to `lpRunPackBlockSpec w` by
partitioning the stage (a), (b), (d), and (e) tables into `lpPackSphAtoms`, `lpPackBandAtoms`,
descriptors, and untouched remainder, and checking the descriptor slots and fit bounds.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pure dimension and table-splitting lemmas -/

private lemma length_flatten_of_all_length (ls : List (List ℕ)) (k : ℕ)
    (h : ∀ x ∈ ls, x.length = k) : ls.flatten.length = ls.length * k := by
  induction ls with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rw [Nat.succ_mul, Nat.add_comm]

private lemma lpPeelSphereDet_D (G : Graph) (n : ℕ) (rb : PlanarRefBandDet)
    (fOpenRef : ℕ) (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γ_other : List ℕ) :
    (lpPeelSphereDet G n rb fOpenRef ports Ds Γs Γ_other).D = Ds := by
  by_cases hout : rb.outer_ref < rb.M_ref.F
  · simp only [lpPeelSphereDet, hout, ↓reduceDIte]
    by_cases hfo : (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γ_other)
        ⟨rb.outer_ref, hout⟩).2.2.1.getD fOpenRef 0 <
        (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γ_other) ⟨rb.outer_ref, hout⟩).1.F <;>
      simp only [hfo, ↓reduceDIte]
  · simp only [lpPeelSphereDet, hout, ↓reduceDIte]

private lemma lpPeelSphereDet_Γ_length (G : Graph) (n : ℕ) (rb : PlanarRefBandDet)
    (fOpenRef : ℕ) (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γ_other : List ℕ) :
    (lpPeelSphereDet G n rb fOpenRef ports Ds Γs Γ_other).Γ.length = Γs.length := by
  by_cases hout : rb.outer_ref < rb.M_ref.F
  · simp only [lpPeelSphereDet, hout, ↓reduceDIte]
    by_cases hfo : (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γ_other)
        ⟨rb.outer_ref, hout⟩).2.2.1.getD fOpenRef 0 <
        (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γ_other) ⟨rb.outer_ref, hout⟩).1.F <;>
      simp only [hfo, ↓reduceDIte, List.length_map]
  · simp only [lpPeelSphereDet, hout, ↓reduceDIte]

private lemma planarSpheresHostDet_sph0_D (I : Lemma107PlanarInput) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (cyc : PlanarCyclesDet) :
    (planarSpheresHostDet I rc2 rb cyc).sph0.D = cyc.D1 := by
  by_cases hout : rb.outer_ref < rb.M_ref.F
  · simp only [planarSpheresHostDet, hout, ↓reduceDIte]
    by_cases hout1 :
        (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
          ⟨rb.outer_ref, hout⟩).2.2.1.getD rb.outer_ref 0 <
        (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
          ⟨rb.outer_ref, hout⟩).1.F <;>
      simp only [hout1, ↓reduceDIte, lpPeelSphereDet_D]
  · simp only [planarSpheresHostDet, hout, ↓reduceDIte, lpPeelSphereDet_D]

private lemma planarSpheresHostDet_sph1_D (I : Lemma107PlanarInput) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (cyc : PlanarCyclesDet) :
    (planarSpheresHostDet I rc2 rb cyc).sph1.D = cyc.D2 := by
  by_cases hout : rb.outer_ref < rb.M_ref.F
  · simp only [planarSpheresHostDet, hout, ↓reduceDIte]
    by_cases hout1 :
        (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
          ⟨rb.outer_ref, hout⟩).2.2.1.getD rb.outer_ref 0 <
        (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
          ⟨rb.outer_ref, hout⟩).1.F <;>
      simp only [hout1, ↓reduceDIte, lpPeelSphereDet_D]
  · simp only [planarSpheresHostDet, hout, ↓reduceDIte, lpPeelSphereDet_D]

private lemma planarSpheresHostDet_sph0_Γ_length (I : Lemma107PlanarInput) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (cyc : PlanarCyclesDet) :
    (planarSpheresHostDet I rc2 rb cyc).sph0.Γ.length = cyc.Γ1.length := by
  by_cases hout : rb.outer_ref < rb.M_ref.F
  · simp only [planarSpheresHostDet, hout, ↓reduceDIte]
    by_cases hout1 :
        (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
          ⟨rb.outer_ref, hout⟩).2.2.1.getD rb.outer_ref 0 <
        (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
          ⟨rb.outer_ref, hout⟩).1.F <;>
      simp only [hout1, ↓reduceDIte, lpPeelSphereDet_Γ_length]
  · simp only [planarSpheresHostDet, hout, ↓reduceDIte, lpPeelSphereDet_Γ_length]

private lemma planarSpheresHostDet_sph1_Γ_length (I : Lemma107PlanarInput) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (cyc : PlanarCyclesDet) :
    (planarSpheresHostDet I rc2 rb cyc).sph1.Γ.length = cyc.Γ2.length := by
  by_cases hout : rb.outer_ref < rb.M_ref.F
  · simp only [planarSpheresHostDet, hout, ↓reduceDIte]
    by_cases hout1 :
        (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
          ⟨rb.outer_ref, hout⟩).2.2.1.getD rb.outer_ref 0 <
        (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
          ⟨rb.outer_ref, hout⟩).1.F <;>
      simp only [hout1, ↓reduceDIte, lpPeelSphereDet_Γ_length]
  · simp only [planarSpheresHostDet, hout, ↓reduceDIte, lpPeelSphereDet_Γ_length]

private lemma planarPictureDet_rc2 (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    (planarPictureDet I st).rc2 = planarRectDet I (planarCropDet I) st := rfl

private lemma planarPictureDet_cr (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    (planarPictureDet I st).cr = planarCropDet I := rfl

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet planarCyclesDet
  planarSpheresHostDet in
private lemma planarPictureDet_sh (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    (planarPictureDet I st).sh =
      planarSpheresHostDet I (planarRectDet I (planarCropDet I) st)
        (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
        (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
          (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))) := rfl

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet planarCyclesDet
  planarSpheresHostDet in
private lemma planarPictureDet_cut0_length (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    (planarPictureDet I st).cut0.length = I.nG ⟨0, by decide⟩ := List.length_ofFn

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet planarCyclesDet
  planarSpheresHostDet in
private lemma planarPictureDet_cut1_length (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    (planarPictureDet I st).cut1.length = I.nG ⟨1, by decide⟩ := List.length_ofFn

private lemma planarCyclesDet_lens (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (rc2 : PlanarRectDet) (rb : PlanarRefBandDet) :
    (planarCyclesDet I cr rc2 rb).D1.length = 3 * I.n + 2 ∧
    (planarCyclesDet I cr rc2 rb).D2.length = 3 * I.n + 2 ∧
    (planarCyclesDet I cr rc2 rb).Γ1.length = 3 * I.n + 2 ∧
    (planarCyclesDet I cr rc2 rb).Γ2.length = 3 * I.n + 2 := by
  have h1 : (planarCyclesDet I cr rc2 rb).D1.length = 3 * I.n + 2 := by
    change ((List.range (3 * I.n + 2)).map _).length = 3 * I.n + 2
    rw [List.length_map, List.length_range]
  have h2 : (planarCyclesDet I cr rc2 rb).D2.length = 3 * I.n + 2 := by
    change ((List.range (3 * I.n + 2)).map _).length = 3 * I.n + 2
    rw [List.length_map, List.length_range]
  have h3 : (planarCyclesDet I cr rc2 rb).Γ1.length = 3 * I.n + 2 := by
    change ((planarCyclesDet I cr rc2 rb).D1.map _).length = 3 * I.n + 2
    rw [List.length_map, h1]
  have h4 : (planarCyclesDet I cr rc2 rb).Γ2.length = 3 * I.n + 2 := by
    change ((planarCyclesDet I cr rc2 rb).D2.map _).length = 3 * I.n + 2
    rw [List.length_map, h2]
  exact ⟨h1, h2, h3, h4⟩

private lemma planarRectDet_selAll_length (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut) :
    (planarRectDet I cr st).selAll.length = 8 * I.n := by
  change (((List.range (8 * I.n)).map _).map _).length = 8 * I.n
  rw [List.length_map, List.length_map, List.length_range]

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet planarCyclesDet
  planarSpheresHostDet in
private lemma planarPictureDet_sel_length (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    (planarPictureDet I st).sel.length = I.n := by
  change (((planarRectDet I (planarCropDet I) st).selAll.drop (3 * I.n + 4)).take I.n).length = I.n
  rw [List.length_take, List.length_drop, planarRectDet_selAll_length]
  wr_omega

attribute [local irreducible] planarPictureDet planarCropDet planarRectDet planarRefBandDet
  planarCyclesDet planarSpheresHostDet in
private lemma planarPictureDet_sph_dims (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    let cr := planarCropDet I
    let rc2 := planarRectDet I cr st
    let rb := planarRefBandDet cr rc2
    let cyc := planarCyclesDet I cr rc2 rb
    let pic := planarPictureDet I st
    pic.sh.sph0.D = cyc.D1 ∧ pic.sh.sph1.D = cyc.D2 ∧
    pic.sh.sph0.D.length = 3 * I.n + 2 ∧ pic.sh.sph1.D.length = 3 * I.n + 2 ∧
    pic.sh.sph0.Γ.length = 3 * I.n + 2 ∧ pic.sh.sph1.Γ.length = 3 * I.n + 2 ∧
    pic.cut0.length = I.nG ⟨0, by decide⟩ ∧ pic.cut1.length = I.nG ⟨1, by decide⟩ ∧
    pic.sel.length = I.n := by
  intro cr rc2 rb cyc pic
  have hsh : pic.sh = planarSpheresHostDet I rc2 rb cyc := planarPictureDet_sh I st
  have hD0 : pic.sh.sph0.D = cyc.D1 := by rw [hsh]; exact planarSpheresHostDet_sph0_D I rc2 rb cyc
  have hD1 : pic.sh.sph1.D = cyc.D2 := by rw [hsh]; exact planarSpheresHostDet_sph1_D I rc2 rb cyc
  have hG0 : pic.sh.sph0.Γ.length = cyc.Γ1.length := by
    rw [hsh]; exact planarSpheresHostDet_sph0_Γ_length I rc2 rb cyc
  have hG1 : pic.sh.sph1.Γ.length = cyc.Γ2.length := by
    rw [hsh]; exact planarSpheresHostDet_sph1_Γ_length I rc2 rb cyc
  obtain ⟨hD1L, hD2L, hG1L, hG2L⟩ := planarCyclesDet_lens I cr rc2 rb
  refine ⟨hD0, hD1, by rw [hD0, hD1L], by rw [hD1, hD2L], by rw [hG0, hG1L], by rw [hG1, hG2L],
    planarPictureDet_cut0_length I st, planarPictureDet_cut1_length I st,
    planarPictureDet_sel_length I st⟩

private noncomputable def packSph0In (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (ptCyc : LpRunCyclesPtrs) (pt : LpRunSpheresPtrs) (ch0 : List ℕ) : PackSphereWordsInput where
  sp := (planarPictureDet I st).sh.sph0
  chTab := ch0
  pMEnc := pt.sph0.pMEnc; pPorts := pt.sph0.pPorts; pFace := pt.sph0.pFace
  pPF := pt.sph0.pPF; pPO := pt.sph0.pPO; pVF := pt.sph0.pVF; pVO := pt.sph0.pVO
  pEF := pt.sph0.pEF; pEO := pt.sph0.pEO; pFA := pt.sph0.pFA; pFB := pt.sph0.pFB
  pChTab := pt.sph0.pCh
  pDvF := ptCyc.pD1VF; pDvO := ptCyc.pD1VO; pDeF := ptCyc.pD1EF; pDeO := ptCyc.pD1EO
  pGfF := pt.sph0.pGamF; pGfO := pt.sph0.pGamO

private noncomputable def packSph1In (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (ptCyc : LpRunCyclesPtrs) (pt : LpRunSpheresPtrs) (ch1 : List ℕ) : PackSphereWordsInput where
  sp := (planarPictureDet I st).sh.sph1
  chTab := ch1
  pMEnc := pt.sph1.pMEnc; pPorts := pt.sph1.pPorts; pFace := pt.sph1.pFace
  pPF := pt.sph1.pPF; pPO := pt.sph1.pPO; pVF := pt.sph1.pVF; pVO := pt.sph1.pVO
  pEF := pt.sph1.pEF; pEO := pt.sph1.pEO; pFA := pt.sph1.pFA; pFB := pt.sph1.pFB
  pChTab := pt.sph1.pCh
  pDvF := ptCyc.pD2VF; pDvO := ptCyc.pD2VO; pDeF := ptCyc.pD2EF; pDeO := ptCyc.pD2EO
  pGfF := pt.sph1.pGamF; pGfO := pt.sph1.pGamO

private noncomputable def packBandIn (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (ptRect : LpRunRectPtrs) (pt : LpRunSpheresPtrs) (q : ℕ) : PlanarBandPackInput :=
  { PlanarBandPackInput.ofDet I st with
    pZ := ptRect.pZMask
    pVout := pt.pVoutMask
    pEout := pt.pEoutMask
    pCut0 := pt.pCut0
    pCut1 := pt.pCut1
    pJoin0 := pt.pJoin0
    pJoin1 := pt.pJoin1
    pEnt0 := pt.pEnter0
    pEnt1 := pt.pEnter1
    pSel := pt.pSel
    pSph0 := q + 86
    pSph1 := q + 86 + (lpSphereWords (planarPictureDet I st).sh.sph0).length
    pInV0 := pt.sph0.pInVF
    pInV1 := pt.sph1.pInVF
    pInE0 := pt.sph0.pInEF
    pInE1 := pt.sph1.pInEF
    pCV0 := pt.sph0.pCoreV
    pCV1 := pt.sph1.pCoreV
    pCE0 := pt.sph0.pCoreE
    pCE1 := pt.sph1.pCoreE
    pHost := pt.pHostEnc }

private noncomputable def packCropRest (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) : Assn :=
  let cr := planarCropDet I
  let r0 := I.c + 1
  let r0Verts := (if h : r0 < I.s then (I.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  Assn.list pt.pOmG cr.Ω_g * Assn.list pt.pVMask cr.vMask_g * Assn.list pt.pEMask cr.eMask_g *
  Assn.list pt.pOutT0 (mapT0Table cr.M_out.toMap) * Assn.list pt.pOutT1 (mapT1Table cr.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table cr.M_out.toMap) * Assn.list pt.pOutLb (nodeMapLabEnc cr.M_out) *
  Assn.list pt.pOutFace (cr.outerCells.map Cell.face) *
  Assn.list pt.pOutNp (cr.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOutPF ops.flatten * Assn.list pt.pOutPO (csrListOffs ops) *
  Assn.list pt.pOutVF ovs.flatten * Assn.list pt.pOutVO (csrListOffs ovs) *
  Assn.list pt.pOutEF oes.flatten * Assn.list pt.pOutEO (csrListOffs oes) *
  Assn.list pt.pSgG cr.S_g.graph.encode * Assn.list pt.pSgSites cr.S_g.sites *
  Assn.list pt.pR0Verts r0Verts * Assn.list pt.pKeptV cr.keptV * Assn.list pt.pKeptE cr.keptE *
  Assn.list pt.pBRay cr.bRay * Assn.list pt.pBX0 cr.bX0 * Assn.list pt.pBY0 cr.bY0 *
  Assn.list pt.pXsub cr.X_sub * Assn.list pt.pYsub cr.Y_sub *
  Assn.list pt.pPcrop cr.P_crop.encode * Assn.list pt.pGdcrop cr.Gd_crop.encode *
  Assn.list pt.pMCI0 cr.mCI0

private noncomputable def packRectRest (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) : Assn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  Assn.list pt.pZl rc2.Zl * Assn.list pt.pSelAll rc2.selAll *
  Assn.list pt.pRailsS (Transaction.mk rc2.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
  Assn.list pt.pRectFace (rc2.rectCells.map Cell.face) *
  Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRectPF rps.flatten * Assn.list pt.pRectPO (csrListOffs rps) *
  Assn.list pt.pRectVF rvs.flatten * Assn.list pt.pRectVO (csrListOffs rvs) *
  Assn.list pt.pRectEF res.flatten * Assn.list pt.pRectEO (csrListOffs res) *
  Assn.list pt.pRectVMask rc2.rectVMask * Assn.list pt.pRectEMask rc2.rectEMask *
  Assn.list pt.pInX rc2.inX * Assn.list pt.pInR rc2.inR *
  Assn.list pt.pInY rc2.inY * Assn.list pt.pInL rc2.inL

private noncomputable def packCycRest (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunCyclesPtrs) : Assn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  let cyc := planarCyclesDet I cr rc2 rb
  Assn.list pt.pG1F cyc.Γ1.flatten * Assn.list pt.pG1O (csrListOffs cyc.Γ1) *
  Assn.list pt.pG2F cyc.Γ2.flatten * Assn.list pt.pG2O (csrListOffs cyc.Γ2)

private noncomputable def packAllRest (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (ptCrop : LpRunCropPtrs) (ptRect : LpRunRectPtrs) (ptCyc : LpRunCyclesPtrs)
    (pt : LpRunSpheresPtrs) : Assn :=
  let pic := planarPictureDet I st
  packCropRest I ptCrop * packRectRest I st ptRect * packCycRest I st ptCyc *
  Assn.list pt.sph0.pNp (pic.sh.sph0.cells.map fun c => c.ports.length) *
  Assn.list pt.sph1.pNp (pic.sh.sph1.cells.map fun c => c.ports.length)

private def sphPack12 (sp : PlanarSphereDet) (pt : LpRunSphPtrs) (chTab : List ℕ) : Assn :=
  let ps := sp.cells.map Cell.ports
  let vs := sp.cells.map Cell.verts
  let es := sp.cells.map Cell.edges
  Assn.list pt.pMEnc sp.M.encode * Assn.list pt.pPorts sp.ports *
  Assn.list pt.pFace (sp.cells.map Cell.face) *
  Assn.list pt.pPF ps.flatten * Assn.list pt.pPO (csrListOffs ps) *
  Assn.list pt.pVF vs.flatten * Assn.list pt.pVO (csrListOffs vs) *
  Assn.list pt.pEF es.flatten * Assn.list pt.pEO (csrListOffs es) *
  Assn.list pt.pFA sp.faceAs * Assn.list pt.pFB sp.faceBs * Assn.list pt.pCh chTab

private def sphBand4 (sp : PlanarSphereDet) (pt : LpRunSphPtrs) : Assn :=
  Assn.list pt.pInVF sp.insideV.flatten * Assn.list pt.pInEF sp.insideE.flatten *
  Assn.list pt.pCoreV sp.coreV * Assn.list pt.pCoreE sp.coreE

private theorem packCropTabs_split (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    lpRunCropTabs I pt = Assn.list pt.pDesc (lpRunCropDesc I pt) * packCropRest I pt := by
  simp only [lpRunCropTabs, packCropRest, mul_assoc]

private theorem packRectTabs_split (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) :
    lpRunRectTabs I st pt =
      Assn.list pt.pDesc (lpRunRectDesc I st pt) *
      Assn.list pt.pZMask (planarRectDet I (planarCropDet I) st).zMask *
      packRectRest I st pt := by
  simp only [lpRunRectTabs, packRectRest, mul_assoc]
  ac_rfl

private theorem packCyclesTabs_split (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunCyclesPtrs) :
    let cyc := planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
    let d1v := cyc.D1.map Cycle.verts; let d1e := cyc.D1.map Cycle.edges
    let d2v := cyc.D2.map Cycle.verts; let d2e := cyc.D2.map Cycle.edges
    lpRunCyclesTabs I st pt =
      Assn.list pt.pDesc (lpRunCyclesDesc I st pt) *
      (Assn.list pt.pD1VF d1v.flatten * Assn.list pt.pD1VO (csrListOffs d1v) *
       Assn.list pt.pD1EF d1e.flatten * Assn.list pt.pD1EO (csrListOffs d1e)) *
      (Assn.list pt.pD2VF d2v.flatten * Assn.list pt.pD2VO (csrListOffs d2v) *
       Assn.list pt.pD2EF d2e.flatten * Assn.list pt.pD2EO (csrListOffs d2e)) *
      packCycRest I st pt := by
  simp only [lpRunCyclesTabs, packCycRest, mul_assoc]

private theorem lpRunSphTabs_split (sp : PlanarSphereDet) (pt : LpRunSphPtrs) (chTab : List ℕ) :
    lpRunSphTabs sp pt chTab =
      sphPack12 sp pt chTab *
      (Assn.list pt.pGamF sp.Γ.flatten * Assn.list pt.pGamO (csrListOffs sp.Γ)) *
      sphBand4 sp pt *
      Assn.list pt.pNp (sp.cells.map fun c => c.ports.length) := by
  simp only [lpRunSphTabs, sphPack12, sphBand4, mul_assoc]
  ac_rfl

private theorem packSph0Atoms_eq (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (ptCyc : LpRunCyclesPtrs) (pt : LpRunSpheresPtrs) (ch0 : List ℕ) :
    let cyc := planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
    let d1v := cyc.D1.map Cycle.verts; let d1e := cyc.D1.map Cycle.edges
    let sp := (planarPictureDet I st).sh.sph0
    lpPackSphAtoms (packSph0In I st ptCyc pt ch0) =
      sphPack12 sp pt.sph0 ch0 *
      (Assn.list ptCyc.pD1VF d1v.flatten * Assn.list ptCyc.pD1VO (csrListOffs d1v) *
       Assn.list ptCyc.pD1EF d1e.flatten * Assn.list ptCyc.pD1EO (csrListOffs d1e)) *
      (Assn.list pt.sph0.pGamF sp.Γ.flatten * Assn.list pt.sph0.pGamO (csrListOffs sp.Γ)) := by
  have ⟨hD0, _⟩ := planarPictureDet_sph_dims I st
  simp only [lpPackSphAtoms, packSph0In, sphPack12, hD0, mul_assoc]

private theorem packSph1Atoms_eq (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (ptCyc : LpRunCyclesPtrs) (pt : LpRunSpheresPtrs) (ch1 : List ℕ) :
    let cyc := planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
    let d2v := cyc.D2.map Cycle.verts; let d2e := cyc.D2.map Cycle.edges
    let sp := (planarPictureDet I st).sh.sph1
    lpPackSphAtoms (packSph1In I st ptCyc pt ch1) =
      sphPack12 sp pt.sph1 ch1 *
      (Assn.list ptCyc.pD2VF d2v.flatten * Assn.list ptCyc.pD2VO (csrListOffs d2v) *
       Assn.list ptCyc.pD2EF d2e.flatten * Assn.list ptCyc.pD2EO (csrListOffs d2e)) *
      (Assn.list pt.sph1.pGamF sp.Γ.flatten * Assn.list pt.sph1.pGamO (csrListOffs sp.Γ)) := by
  have ⟨_, hD1, _⟩ := planarPictureDet_sph_dims I st
  simp only [lpPackSphAtoms, packSph1In, sphPack12, hD1, mul_assoc]

private theorem packBand4_interleave (a0 b0 c0 d0 a1 b1 c1 d1 e : Assn) :
    a0 * (a1 * (b0 * (b1 * (c0 * (c1 * (d0 * (d1 * e))))))) =
      a0 * (b0 * (c0 * (d0 * (a1 * (b1 * (c1 * (d1 * e))))))) := by
  ac_rfl

private theorem packBandAtoms_eq (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (ptRect : LpRunRectPtrs) (pt : LpRunSpheresPtrs) (q : ℕ) :
    let pic := planarPictureDet I st
    lpPackBandAtoms (packBandIn I st ptRect pt q) =
      Assn.list ptRect.pZMask pic.rc2.zMask *
      (Assn.list pt.pVoutMask pic.voutMask * Assn.list pt.pEoutMask pic.eoutMask *
       Assn.list pt.pCut0 pic.cut0 * Assn.list pt.pCut1 pic.cut1 *
       Assn.list pt.pJoin0 pic.join0 * Assn.list pt.pJoin1 pic.join1 *
       Assn.list pt.pEnter0 pic.enter0 * Assn.list pt.pEnter1 pic.enter1 *
       Assn.list pt.pSel pic.sel) *
      (sphBand4 pic.sh.sph0 pt.sph0 * sphBand4 pic.sh.sph1 pt.sph1) *
      Assn.list pt.pHostEnc pic.sh.host.encode := by
  simp only [lpPackBandAtoms, packBandIn, PlanarBandPackInput.ofDet, sphBand4, mul_assoc]
  rw [packBand4_interleave (Assn.list pt.sph0.pInVF _)]

attribute [local irreducible] planarPictureDet planarCropDet planarRectDet planarRefBandDet
  planarCyclesDet planarSpheresHostDet lpSphereWords planarPictureWordsDet in
private theorem packTabs_reassemble (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (ptCrop : LpRunCropPtrs) (ptRect : LpRunRectPtrs) (ptCyc : LpRunCyclesPtrs)
    (pt : LpRunSpheresPtrs) (ch0 ch1 : List ℕ) (q : ℕ) :
    lpRunCropTabs I ptCrop * lpRunRectTabs I st ptRect * lpRunCyclesTabs I st ptCyc *
      lpRunSpheresTabs I st pt ch0 ch1 =
      Assn.list ptCrop.pDesc (lpRunCropDesc I ptCrop) *
      Assn.list ptRect.pDesc (lpRunRectDesc I st ptRect) *
      Assn.list ptCyc.pDesc (lpRunCyclesDesc I st ptCyc) *
      Assn.list pt.pDesc (lpRunSpheresDesc I st pt) *
      lpPackSphAtoms (packSph0In I st ptCyc pt ch0) *
      lpPackSphAtoms (packSph1In I st ptCyc pt ch1) *
      lpPackBandAtoms (packBandIn I st ptRect pt q) *
      packAllRest I st ptCrop ptRect ptCyc pt := by
  rw [packCropTabs_split, packRectTabs_split, packCyclesTabs_split,
    packSph0Atoms_eq, packSph1Atoms_eq, packBandAtoms_eq, planarPictureDet_rc2]
  dsimp only [lpRunSpheresTabs, packAllRest]
  rw [lpRunSphTabs_split, lpRunSphTabs_split]
  generalize Assn.list ptCrop.pDesc (lpRunCropDesc I ptCrop) = aCD
  generalize packCropRest I ptCrop = aCR
  generalize Assn.list ptRect.pDesc (lpRunRectDesc I st ptRect) = aRD
  generalize Assn.list ptRect.pZMask (planarRectDet I (planarCropDet I) st).zMask = aZM
  generalize packRectRest I st ptRect = aRR
  generalize Assn.list ptCyc.pDesc (lpRunCyclesDesc I st ptCyc) = aYD
  generalize packCycRest I st ptCyc = aYR
  generalize Assn.list pt.pDesc (lpRunSpheresDesc I st pt) = aSD
  generalize Assn.list pt.pHostEnc (planarPictureDet I st).sh.host.encode = aH
  generalize sphPack12 (planarPictureDet I st).sh.sph0 pt.sph0 ch0 = s0P
  generalize sphBand4 (planarPictureDet I st).sh.sph0 pt.sph0 = s0B
  generalize sphPack12 (planarPictureDet I st).sh.sph1 pt.sph1 ch1 = s1P
  generalize sphBand4 (planarPictureDet I st).sh.sph1 pt.sph1 = s1B
  ac_rfl

/-! ## 2. Descriptor slot matching and core precondition bridge -/

private theorem packDesc_sph0_slots (sp0 sp1 : PlanarSphereDet) (pt0 pt1 : LpRunSphPtrs)
    (tail : List ℕ) (ptCyc : LpRunCyclesPtrs) (e0 e1 e2 e3 e4 e5 nI : ℕ) :
    let sd := lpRunSphDesc sp0 pt0 ++ lpRunSphDesc sp1 pt1 ++ tail
    let yd := [ptCyc.pD1VF, ptCyc.pD1VO, ptCyc.pD1EF, ptCyc.pD1EO,
      ptCyc.pD2VF, ptCyc.pD2VO, ptCyc.pD2EF, ptCyc.pD2EO,
      ptCyc.pG1F, ptCyc.pG1O, ptCyc.pG2F, ptCyc.pG2O, e0, e1, e2, e3, e4, e5]
    lpRunPackSphPtrsList yd sd 0 =
      [pt0.pMEnc, pt0.pPorts, pt0.pFace, pt0.pPF, pt0.pPO, pt0.pVF, pt0.pVO,
       pt0.pEF, pt0.pEO, pt0.pFA, pt0.pFB, pt0.pCh,
       ptCyc.pD1VF, ptCyc.pD1VO, ptCyc.pD1EF, ptCyc.pD1EO, pt0.pGamF, pt0.pGamO] ∧
    lpRunPackSphMetaList sd 0 nI =
      [sp0.M.encode.length, sp0.fOpen, sp0.fOut, sp0.ports.length,
       sp0.cells.length, 3 * nI + 2, 3 * nI + 2] := by
  constructor <;>
    simp only [lpRunPackSphPtrsList, lpRunPackSphMetaList, lpRunSphDesc, Nat.mul_zero,
      List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]

private theorem packDesc_sph1_slots (sp0 sp1 : PlanarSphereDet) (pt0 pt1 : LpRunSphPtrs)
    (tail : List ℕ) (ptCyc : LpRunCyclesPtrs) (e0 e1 e2 e3 e4 e5 nI : ℕ) :
    let sd := lpRunSphDesc sp0 pt0 ++ lpRunSphDesc sp1 pt1 ++ tail
    let yd := [ptCyc.pD1VF, ptCyc.pD1VO, ptCyc.pD1EF, ptCyc.pD1EO,
      ptCyc.pD2VF, ptCyc.pD2VO, ptCyc.pD2EF, ptCyc.pD2EO,
      ptCyc.pG1F, ptCyc.pG1O, ptCyc.pG2F, ptCyc.pG2O, e0, e1, e2, e3, e4, e5]
    lpRunPackSphPtrsList yd sd 1 =
      [pt1.pMEnc, pt1.pPorts, pt1.pFace, pt1.pPF, pt1.pPO, pt1.pVF, pt1.pVO,
       pt1.pEF, pt1.pEO, pt1.pFA, pt1.pFB, pt1.pCh,
       ptCyc.pD2VF, ptCyc.pD2VO, ptCyc.pD2EF, ptCyc.pD2EO, pt1.pGamF, pt1.pGamO] ∧
    lpRunPackSphMetaList sd 1 nI =
      [sp1.M.encode.length, sp1.fOpen, sp1.fOut, sp1.ports.length,
       sp1.cells.length, 3 * nI + 2, 3 * nI + 2] := by
  constructor <;>
    simp only [lpRunPackSphPtrsList, lpRunPackSphMetaList, Nat.mul_one, lpRunSphDesc,
      List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]

private theorem packDesc_band_slots (sp0 sp1 : PlanarSphereDet) (pt : LpRunSpheresPtrs)
    (cd : List ℕ) (ptRect : LpRunRectPtrs) (rTail : List ℕ)
    (hLen h0 h1 rev0 rev1 g0 g1 g nI gn gm pS0 l0 l1 : ℕ)
    (hC : cd.getD 28 0 = g) :
    let tail := [pt.pHostEnc, pt.pVoutMask, pt.pEoutMask,
      pt.pCut0, pt.pCut1, pt.pJoin0, pt.pJoin1, pt.pEnter0, pt.pEnter1, pt.pSel,
      hLen, h0, h1, rev0, rev1, g0, g1]
    let sd := lpRunSphDesc sp0 pt.sph0 ++ lpRunSphDesc sp1 pt.sph1 ++ tail
    let rd := ptRect.pZl :: ptRect.pZMask :: rTail
    lpRunPackBandPtrsAList rd sd pS0 l0 =
      [ptRect.pZMask, pt.pVoutMask, pt.pEoutMask, pt.pCut0, pt.pCut1, pt.pJoin0, pt.pJoin1,
       pt.pEnter0, pt.pEnter1, pt.pSel, pS0, pS0 + l0] ∧
    lpRunPackBandPtrsBList sd =
      [pt.sph0.pInVF, pt.sph1.pInVF, pt.sph0.pInEF, pt.sph1.pInEF,
       pt.sph0.pCoreV, pt.sph1.pCoreV, pt.sph0.pCoreE, pt.sph1.pCoreE, pt.pHostEnc] ∧
    lpRunPackBandLensList cd sd nI gn gm l0 l1 =
      [gn, gm, g, g0, g1, nI, l0, l1, 3 * nI + 2, 3 * nI + 2, hLen, h0, h1, rev0, rev1] := by
  intro tail sd rd
  have hs0 : (lpRunSphDesc sp0 pt.sph0).length = 25 := by simp [lpRunSphDesc]
  have hs1 : (lpRunSphDesc sp1 pt.sph1).length = 25 := by simp [lpRunSphDesc]
  have hf0 : ∀ k < 25, sd.getD k 0 = (lpRunSphDesc sp0 pt.sph0).getD k 0 := fun k hk => by
    dsimp only [sd]; rw [List.append_assoc, List.getD_append _ _ _ _ (by wr_omega)]
  have hf1 : ∀ k < 25, sd.getD (25 + k) 0 = (lpRunSphDesc sp1 pt.sph1).getD k 0 := fun k hk => by
    dsimp only [sd]
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by wr_omega), hs0, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by wr_omega)]
  have hf2 : ∀ k, sd.getD (50 + k) 0 = tail.getD k 0 := fun k => by
    dsimp only [sd]
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, hs0, hs1]; wr_omega),
      List.length_append, hs0, hs1, Nat.add_sub_cancel_left]
  have g15 : sd.getD 15 0 = pt.sph0.pInVF := by rw [hf0 15 (by wr_omega)]; simp [lpRunSphDesc]
  have g16 : sd.getD 16 0 = pt.sph0.pInEF := by rw [hf0 16 (by wr_omega)]; simp [lpRunSphDesc]
  have g17 : sd.getD 17 0 = pt.sph0.pCoreV := by rw [hf0 17 (by wr_omega)]; simp [lpRunSphDesc]
  have g18 : sd.getD 18 0 = pt.sph0.pCoreE := by rw [hf0 18 (by wr_omega)]; simp [lpRunSphDesc]
  have g40 : sd.getD 40 0 = pt.sph1.pInVF := by rw [hf1 15 (by wr_omega)]; simp [lpRunSphDesc]
  have g41 : sd.getD 41 0 = pt.sph1.pInEF := by rw [hf1 16 (by wr_omega)]; simp [lpRunSphDesc]
  have g42 : sd.getD 42 0 = pt.sph1.pCoreV := by rw [hf1 17 (by wr_omega)]; simp [lpRunSphDesc]
  have g43 : sd.getD 43 0 = pt.sph1.pCoreE := by rw [hf1 18 (by wr_omega)]; simp [lpRunSphDesc]
  have g50 : sd.getD 50 0 = pt.pHostEnc := hf2 0
  have g51 : sd.getD 51 0 = pt.pVoutMask := hf2 1
  have g52 : sd.getD 52 0 = pt.pEoutMask := hf2 2
  have g53 : sd.getD 53 0 = pt.pCut0 := hf2 3
  have g54 : sd.getD 54 0 = pt.pCut1 := hf2 4
  have g55 : sd.getD 55 0 = pt.pJoin0 := hf2 5
  have g56 : sd.getD 56 0 = pt.pJoin1 := hf2 6
  have g57 : sd.getD 57 0 = pt.pEnter0 := hf2 7
  have g58 : sd.getD 58 0 = pt.pEnter1 := hf2 8
  have g59 : sd.getD 59 0 = pt.pSel := hf2 9
  have g60 : sd.getD 60 0 = hLen := hf2 10
  have g61 : sd.getD 61 0 = h0 := hf2 11
  have g62 : sd.getD 62 0 = h1 := hf2 12
  have g63 : sd.getD 63 0 = rev0 := hf2 13
  have g64 : sd.getD 64 0 = rev1 := hf2 14
  have g65 : sd.getD 65 0 = g0 := hf2 15
  have g66 : sd.getD 66 0 = g1 := hf2 16
  refine ⟨?_, ?_, ?_⟩
  · unfold lpRunPackBandPtrsAList
    rw [g51, g52, g53, g54, g55, g56, g57, g58, g59]; rfl
  · unfold lpRunPackBandPtrsBList
    rw [g15, g40, g16, g41, g17, g42, g18, g43, g50]
  · unfold lpRunPackBandLensList
    rw [hC, g65, g66, g60, g61, g62, g63, g64]

private lemma lpBandParts_with_ptrs (b : PlanarBandPackInput)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : ℕ) :
    lpBandParts { b with
      pZ := p0, pVout := p1, pEout := p2, pCut0 := p3, pCut1 := p4,
      pJoin0 := p5, pJoin1 := p6, pEnt0 := p7, pEnt1 := p8, pSel := p9,
      pSph0 := p10, pSph1 := p11, pInV0 := p12, pInV1 := p13, pInE0 := p14, pInE1 := p15,
      pCV0 := p16, pCV1 := p17, pCE0 := p18, pCE1 := p19, pHost := p20 } = lpBandParts b := rfl

private lemma packBandIn_parts (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (ptRect : LpRunRectPtrs) (pt : LpRunSpheresPtrs) (q : ℕ) :
    lpBandParts (packBandIn I st ptRect pt q) = lpBandParts (PlanarBandPackInput.ofDet I st) :=
  lpBandParts_with_ptrs ..

private lemma pack_core_enc_eq (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (ptRect : LpRunRectPtrs) (pt : LpRunSpheresPtrs) (q : ℕ) :
    encParts (lpBandParts (packBandIn I st ptRect pt q)) = planarPictureWordsDet I st := by
  rw [packBandIn_parts]
  exact encParts_lpBandParts_ofDet I st

private lemma pack_core_cost_eq (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (ptCrop : LpRunCropPtrs) (ptRect : LpRunRectPtrs) (ptCyc : LpRunCyclesPtrs)
    (pt : LpRunSpheresPtrs) (ch0 ch1 : List ℕ) (q : ℕ) :
    lpRunPackCoreCost
      ⟨I.n, I.S.graph.n, I.S.graph.m, lpRunCropDesc I ptCrop, lpRunRectDesc I st ptRect,
       lpRunCyclesDesc I st ptCyc, lpRunSpheresDesc I st pt,
       packSph0In I st ptCyc pt ch0, packSph1In I st ptCyc pt ch1,
       packBandIn I st ptRect pt q, packAllRest I st ptCrop ptRect ptCyc pt⟩ =
      lpRunPackCost I st := by
  dsimp only [lpRunPackCoreCost, lpRunPackCost, lpPackBandWordsCost, packSph0In, packSph1In]
  rw [packBandIn_parts]

attribute [local irreducible] planarPictureDet planarCropDet planarRectDet planarRefBandDet
  planarCyclesDet planarSpheresHostDet lpSphereWords planarPictureWordsDet in
private theorem pack_core_pre_of_spec {w : ℕ} (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (ptCrop : LpRunCropPtrs) (ptRect : LpRunRectPtrs) (ptCyc : LpRunCyclesPtrs)
    (pt : LpRunSpheresPtrs) (ch0 ch1 : List ℕ) (hp q : ℕ)
    (hf : LpRunPackFacts I st) (hb : LpRunPackBounds I st w)
    (hch0 : LpSphChordOk (planarPictureDet I st).sh.sph0 ch0)
    (hch1 : LpSphChordOk (planarPictureDet I st).sh.sph1 ch1)
    (hfc : ptCrop.Fits I w) (hfr : ptRect.Fits I st w)
    (hfy : ptCyc.Fits I st w) (hfs : pt.Fits I st w)
    (hhp : hp + 2 < 2 ^ w) (hq : q + lpRunPackSpace I st < 2 ^ w) :
    LpRunPackCorePre w
      ⟨I.n, I.S.graph.n, I.S.graph.m, lpRunCropDesc I ptCrop, lpRunRectDesc I st ptRect,
       lpRunCyclesDesc I st ptCyc, lpRunSpheresDesc I st pt,
       packSph0In I st ptCyc pt ch0, packSph1In I st ptCyc pt ch1,
       packBandIn I st ptRect pt q, packAllRest I st ptCrop ptRect ptCyc pt⟩
      ptCrop.pDesc ptRect.pDesc ptCyc.pDesc pt.pDesc hp q := by
  obtain ⟨hD0, hD1, hD0L, hD1L, hG0L, hG1L, hc0L, hc1L, hselL⟩ := planarPictureDet_sph_dims I st
  have henc : encParts (lpBandParts (packBandIn I st ptRect pt q)) = planarPictureWordsDet I st :=
    pack_core_enc_eq I st ptRect pt q
  have hcr_eq : (planarPictureDet I st).cr = planarCropDet I := planarPictureDet_cr I st
  have hcdL : (lpRunCropDesc I ptCrop).length = 49 := by simp [lpRunCropDesc]
  have hrdL : (lpRunRectDesc I st ptRect).length = 38 := by simp [lpRunRectDesc]
  have hydL : (lpRunCyclesDesc I st ptCyc).length = 18 := by simp [lpRunCyclesDesc]
  have hsdL : (lpRunSpheresDesc I st pt).length = 67 := by simp [lpRunSpheresDesc, lpRunSphDesc]
  have hpCD : ptCrop.pDesc + 49 < 2 ^ w := hfc.1
  have hpRD : ptRect.pDesc + 38 < 2 ^ w := hfr.1
  have hpYD : ptCyc.pDesc + 18 < 2 ^ w := hfy.1
  have hpSD : pt.pDesc + 67 < 2 ^ w := hfs.1
  have hVL := hf.hlens
  have hVL' := hVL
  dsimp only [PlanarBandPackInput.ValidLens, PlanarBandPackInput.ofDet] at hVL'
  have hinV0F : (planarPictureDet I st).sh.sph0.insideV.flatten.length =
      (3 * I.n + 2) * I.S.graph.n := by
    rw [length_flatten_of_all_length _ I.S.graph.n hVL'.2.2.2.2.2.2.2.2.2.1, hf.hinV0]
  have hinV1F : (planarPictureDet I st).sh.sph1.insideV.flatten.length =
      (3 * I.n + 2) * I.S.graph.n := by
    rw [length_flatten_of_all_length _ I.S.graph.n hVL'.2.2.2.2.2.2.2.2.2.2.1, hf.hinV1]
  have hinE0F : (planarPictureDet I st).sh.sph0.insideE.flatten.length =
      (3 * I.n + 2) * I.S.graph.m := by
    rw [length_flatten_of_all_length _ I.S.graph.m hVL'.2.2.2.2.2.2.2.2.2.2.2.1,
      hVL'.2.2.2.2.2.2.2.1, hf.hinV0]
  have hinE1F : (planarPictureDet I st).sh.sph1.insideE.flatten.length =
      (3 * I.n + 2) * I.S.graph.m := by
    rw [length_flatten_of_all_length _ I.S.graph.m hVL'.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hVL'.2.2.2.2.2.2.2.2.1, hf.hinV1]
  have hcd28 : (lpRunCropDesc I ptCrop).getD 28 0 = (planarCropDet I).g := by
    simp only [lpRunCropDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hspP0 : lpRunPackSphPtrsList (lpRunCyclesDesc I st ptCyc) (lpRunSpheresDesc I st pt) 0 =
      [pt.sph0.pMEnc, pt.sph0.pPorts, pt.sph0.pFace, pt.sph0.pPF, pt.sph0.pPO, pt.sph0.pVF,
       pt.sph0.pVO, pt.sph0.pEF, pt.sph0.pEO, pt.sph0.pFA, pt.sph0.pFB, pt.sph0.pCh,
       ptCyc.pD1VF, ptCyc.pD1VO, ptCyc.pD1EF, ptCyc.pD1EO, pt.sph0.pGamF, pt.sph0.pGamO] :=
    (packDesc_sph0_slots (planarPictureDet I st).sh.sph0 (planarPictureDet I st).sh.sph1
      pt.sph0 pt.sph1 _ ptCyc _ _ _ _ _ _ I.n).1
  have hspM0 : lpRunPackSphMetaList (lpRunSpheresDesc I st pt) 0 I.n =
      [(planarPictureDet I st).sh.sph0.M.encode.length, (planarPictureDet I st).sh.sph0.fOpen,
       (planarPictureDet I st).sh.sph0.fOut, (planarPictureDet I st).sh.sph0.ports.length,
       (planarPictureDet I st).sh.sph0.cells.length, (planarPictureDet I st).sh.sph0.D.length,
       (planarPictureDet I st).sh.sph0.Γ.length] := by
    rw [hD0L, hG0L]
    exact (packDesc_sph0_slots (planarPictureDet I st).sh.sph0 (planarPictureDet I st).sh.sph1
      pt.sph0 pt.sph1 _ ptCyc 0 0 0 0 0 0 I.n).2
  have hspP1 : lpRunPackSphPtrsList (lpRunCyclesDesc I st ptCyc) (lpRunSpheresDesc I st pt) 1 =
      [pt.sph1.pMEnc, pt.sph1.pPorts, pt.sph1.pFace, pt.sph1.pPF, pt.sph1.pPO, pt.sph1.pVF,
       pt.sph1.pVO, pt.sph1.pEF, pt.sph1.pEO, pt.sph1.pFA, pt.sph1.pFB, pt.sph1.pCh,
       ptCyc.pD2VF, ptCyc.pD2VO, ptCyc.pD2EF, ptCyc.pD2EO, pt.sph1.pGamF, pt.sph1.pGamO] :=
    (packDesc_sph1_slots (planarPictureDet I st).sh.sph0 (planarPictureDet I st).sh.sph1
      pt.sph0 pt.sph1 _ ptCyc _ _ _ _ _ _ I.n).1
  have hspM1 : lpRunPackSphMetaList (lpRunSpheresDesc I st pt) 1 I.n =
      [(planarPictureDet I st).sh.sph1.M.encode.length, (planarPictureDet I st).sh.sph1.fOpen,
       (planarPictureDet I st).sh.sph1.fOut, (planarPictureDet I st).sh.sph1.ports.length,
       (planarPictureDet I st).sh.sph1.cells.length, (planarPictureDet I st).sh.sph1.D.length,
       (planarPictureDet I st).sh.sph1.Γ.length] := by
    rw [hD1L, hG1L]
    exact (packDesc_sph1_slots (planarPictureDet I st).sh.sph0 (planarPictureDet I st).sh.sph1
      pt.sph0 pt.sph1 _ ptCyc 0 0 0 0 0 0 I.n).2
  have hbPA : lpRunPackBandPtrsAList (lpRunRectDesc I st ptRect) (lpRunSpheresDesc I st pt)
      (q + 86) (lpSphereWords (planarPictureDet I st).sh.sph0).length =
      [ptRect.pZMask, pt.pVoutMask, pt.pEoutMask, pt.pCut0, pt.pCut1, pt.pJoin0, pt.pJoin1,
       pt.pEnter0, pt.pEnter1, pt.pSel, q + 86,
       q + 86 + (lpSphereWords (planarPictureDet I st).sh.sph0).length] :=
    (packDesc_band_slots (planarPictureDet I st).sh.sph0 (planarPictureDet I st).sh.sph1 pt
      (lpRunCropDesc I ptCrop) ptRect _
      (planarPictureDet I st).sh.host.encode.length
      (planarPictureDet I st).sh.hole0 (planarPictureDet I st).sh.hole1
      (planarPictureDet I st).sh.rev0.toNat (planarPictureDet I st).sh.rev1.toNat
      (I.nG ⟨0, by decide⟩) (I.nG ⟨1, by decide⟩) (planarCropDet I).g
      I.n I.S.graph.n I.S.graph.m (q + 86)
      (lpSphereWords (planarPictureDet I st).sh.sph0).length
      (lpSphereWords (planarPictureDet I st).sh.sph1).length hcd28).1
  have hbPB : lpRunPackBandPtrsBList (lpRunSpheresDesc I st pt) =
      [pt.sph0.pInVF, pt.sph1.pInVF, pt.sph0.pInEF, pt.sph1.pInEF,
       pt.sph0.pCoreV, pt.sph1.pCoreV, pt.sph0.pCoreE, pt.sph1.pCoreE, pt.pHostEnc] :=
    (packDesc_band_slots (planarPictureDet I st).sh.sph0 (planarPictureDet I st).sh.sph1 pt
      (lpRunCropDesc I ptCrop) ptRect []
      (planarPictureDet I st).sh.host.encode.length
      (planarPictureDet I st).sh.hole0 (planarPictureDet I st).sh.hole1
      (planarPictureDet I st).sh.rev0.toNat (planarPictureDet I st).sh.rev1.toNat
      (I.nG ⟨0, by decide⟩) (I.nG ⟨1, by decide⟩) (planarCropDet I).g
      I.n I.S.graph.n I.S.graph.m (q + 86)
      (lpSphereWords (planarPictureDet I st).sh.sph0).length
      (lpSphereWords (planarPictureDet I st).sh.sph1).length hcd28).2.1
  have hbL : lpRunPackBandLensList (lpRunCropDesc I ptCrop) (lpRunSpheresDesc I st pt)
      I.n I.S.graph.n I.S.graph.m (lpSphereWords (planarPictureDet I st).sh.sph0).length
      (lpSphereWords (planarPictureDet I st).sh.sph1).length =
      lpBandLens (packBandIn I st ptRect pt q) := by
    dsimp only [lpBandLens, packBandIn, PlanarBandPackInput.ofDet]
    rw [hcr_eq, hc0L, hc1L, hselL, hf.hinV0, hf.hinV1]
    exact (packDesc_band_slots (planarPictureDet I st).sh.sph0 (planarPictureDet I st).sh.sph1 pt
      (lpRunCropDesc I ptCrop) ptRect []
      (planarPictureDet I st).sh.host.encode.length
      (planarPictureDet I st).sh.hole0 (planarPictureDet I st).sh.hole1
      (planarPictureDet I st).sh.rev0.toNat (planarPictureDet I st).sh.rev1.toNat
      (I.nG ⟨0, by decide⟩) (I.nG ⟨1, by decide⟩) (planarCropDet I).g
      I.n I.S.graph.n I.S.graph.m (q + 86)
      (lpSphereWords (planarPictureDet I st).sh.sph0).length
      (lpSphereWords (planarPictureDet I st).sh.sph1).length hcd28).2.2
  obtain ⟨_, hfy_1vf, hfy_1vo, hfy_1ef, hfy_1eo, hfy_2vf, hfy_2vo, hfy_2ef, hfy_2eo, _⟩ := hfy
  obtain ⟨_, hfs0, hfs1, hfs_h, hfs_vo, hfs_eo, hfs_c0, hfs_c1, hfs_j0, hfs_j1, hfs_e0, hfs_e1,
    hfs_sel⟩ := hfs
  obtain ⟨h0_me, h0_po, h0_fc, _, h0_pf, h0_pO, h0_vf, h0_vO, h0_ef, h0_eO, h0_fa, h0_fb,
    h0_ch, h0_gf, h0_go, h0_iv, h0_ie, h0_cv, h0_ce⟩ := hfs0
  obtain ⟨h1_me, h1_po, h1_fc, _, h1_pf, h1_pO, h1_vf, h1_vO, h1_ef, h1_eO, h1_fa, h1_fb,
    h1_ch, h1_gf, h1_go, h1_iv, h1_ie, h1_cv, h1_ce⟩ := hfs1
  obtain ⟨hbf0, hbu0, hbf1, hbu1, hbg, hbh0, hbh1, hb20⟩ := hb
  dsimp only [LpRunPackCorePre]
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hhp,
    by simpa [henc, lpRunPackSpace, packSph0In, packSph1In] using hq, by wr_omega, by wr_omega, by wr_omega,
    rfl, rfl, rfl, rfl, hspP0, hspM0, hspP1, hspM1, hbPA, hbPB, hbL, ?_, ?_, ?_⟩
  · dsimp only [LpPackSphBounds, packSph0In]
    refine ⟨hf.hfa0, hf.hfb0, hch0.1.ge, hch0.2, h0_me, h0_po, h0_fc, h0_pf, h0_pO, h0_vf, h0_vO,
      h0_ef, h0_eO, by rw [hf.hfa0]; exact h0_fa, by rw [hf.hfb0]; exact h0_fb,
      by rw [hch0.1]; exact h0_ch, by rw [hD0]; exact hfy_1vf,
      by simp only [csrListOffs, List.length_ofFn, List.length_map, hD0L]; exact hfy_1vo,
      by rw [hD0]; exact hfy_1ef,
      by simp only [csrListOffs, List.length_ofFn, List.length_map, hD0L]; exact hfy_1eo,
      h0_gf, by simp only [csrListOffs, List.length_ofFn, hG0L]; exact h0_go,
      hbf0, hbu0, by wr_omega⟩
  · dsimp only [LpPackSphBounds, packSph1In]
    refine ⟨hf.hfa1, hf.hfb1, hch1.1.ge, hch1.2, h1_me, h1_po, h1_fc, h1_pf, h1_pO, h1_vf, h1_vO,
      h1_ef, h1_eO, by rw [hf.hfa1]; exact h1_fa, by rw [hf.hfb1]; exact h1_fb,
      by rw [hch1.1]; exact h1_ch, by rw [hD1]; exact hfy_2vf,
      by simp only [csrListOffs, List.length_ofFn, List.length_map, hD1L]; exact hfy_2vo,
      by rw [hD1]; exact hfy_2ef,
      by simp only [csrListOffs, List.length_ofFn, List.length_map, hD1L]; exact hfy_2eo,
      h1_gf, by simp only [csrListOffs, List.length_ofFn, hG1L]; exact h1_go,
      hbf1, hbu1, by wr_omega⟩
  · have hfr_z : ptRect.pZMask + I.S.graph.n < 2 ^ w := hfr.2.2.1
    refine ⟨hVL, by change ptRect.pZMask + (planarPictureDet I st).rc2.zMask.length < 2 ^ w; rw [hVL'.1]; exact hfr_z,
      by change pt.pVoutMask + (planarPictureDet I st).voutMask.length < 2 ^ w; rw [hVL'.2.1]; exact hfs_vo,
      by change pt.pEoutMask + (planarPictureDet I st).eoutMask.length < 2 ^ w; rw [hVL'.2.2.1]; exact hfs_eo,
      hfs_c0, hfs_c1, hfs_j0, hfs_j1, hfs_e0, hfs_e1, hfs_sel,
      by change pt.sph0.pInVF + (planarPictureDet I st).sh.sph0.insideV.flatten.length < 2 ^ w; rw [hinV0F]; exact h0_iv,
      by change pt.sph1.pInVF + (planarPictureDet I st).sh.sph1.insideV.flatten.length < 2 ^ w; rw [hinV1F]; exact h1_iv,
      by change pt.sph0.pInEF + (planarPictureDet I st).sh.sph0.insideE.flatten.length < 2 ^ w; rw [hinE0F]; exact h0_ie,
      by change pt.sph1.pInEF + (planarPictureDet I st).sh.sph1.insideE.flatten.length < 2 ^ w; rw [hinE1F]; exact h1_ie,
      by change pt.sph0.pCoreV + (planarPictureDet I st).sh.sph0.coreV.length < 2 ^ w; rw [hVL'.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h0_cv,
      by change pt.sph1.pCoreV + (planarPictureDet I st).sh.sph1.coreV.length < 2 ^ w; rw [hVL'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h1_cv,
      by change pt.sph0.pCoreE + (planarPictureDet I st).sh.sph0.coreE.length < 2 ^ w; rw [hVL'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h0_ce,
      by change pt.sph1.pCoreE + (planarPictureDet I st).sh.sph1.coreE.length < 2 ^ w; rw [hVL'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact h1_ce,
      hfs_h, hbg, hbh0, hbh1,
      by change (planarPictureDet I st).sh.rev0.toNat < 2 ^ w; cases (planarPictureDet I st).sh.rev0 <;> exact lt_trans (by decide : _ < 20) hb20,
      by change (planarPictureDet I st).sh.rev1.toNat < 2 ^ w; cases (planarPictureDet I st).sh.rev1 <;> exact lt_trans (by decide : _ < 20) hb20,
      hb20⟩

/-! ## 3. Main theorem `lpRunPack_block_meets` -/

@[expose] public section

/-- Block-preserving spec of `lpRunPack`, indexed by the fixed stage-table pointers and chord
tables: retains `[q, outPtr)` explicitly as `Assn.block q (outPtr - q)` with
`outPtr + (planarPictureWordsDet I st).length = q + lpRunPackSpace I st`. -/
noncomputable def lpRunPackBlockSpec (w : ℕ) :
    Spec (Lemma107PlanarInput × PlanarStripOut × LpRunCropPtrs × LpRunRectPtrs ×
      LpRunCyclesPtrs × LpRunSpheresPtrs × List ℕ × List ℕ) where
  pre := fun (I, st, ptCrop, ptRect, ptCyc, pt, ch0, ch1) args =>
    ⨆ (hp : ℕ) (q : ℕ),
      ⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop.pDesc, ptRect.pDesc, ptCyc.pDesc, pt.pDesc,
          hp, q] ∧ LpRunPackFacts I st ∧ LpRunPackBounds I st w ∧
        LpSphChordOk (planarPictureDet I st).sh.sph0 ch0 ∧
        LpSphChordOk (planarPictureDet I st).sh.sph1 ch1 ∧
        ptCrop.Fits I w ∧ ptRect.Fits I st w ∧ ptCyc.Fits I st w ∧ pt.Fits I st w ∧
        hp + 2 < 2 ^ w ∧ q + lpRunPackSpace I st < 2 ^ w⌝ *
      lpRunCropTabs I ptCrop * lpRunRectTabs I st ptRect * lpRunCyclesTabs I st ptCyc *
      lpRunSpheresTabs I st pt ch0 ch1 * Assn.free hp 2 * Assn.free q (lpRunPackSpace I st)
  post := fun (I, st, ptCrop, ptRect, ptCyc, pt, ch0, ch1) args ret =>
    ⨆ (hp : ℕ) (q : ℕ) (outPtr : ℕ),
      ⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop.pDesc, ptRect.pDesc, ptCyc.pDesc, pt.pDesc,
          hp, q] ∧ ret = (planarPictureWordsDet I st).length ∧ q ≤ outPtr ∧
        outPtr + (planarPictureWordsDet I st).length = q + lpRunPackSpace I st⌝ *
      lpRunCropTabs I ptCrop * lpRunRectTabs I st ptRect * lpRunCyclesTabs I st ptCyc *
      lpRunSpheresTabs I st pt ch0 ch1 *
      Assn.block q (outPtr - q) *
      Assn.list hp [outPtr, (planarPictureWordsDet I st).length] *
      Assn.list outPtr (planarPictureWordsDet I st)

end

attribute [local irreducible] planarPictureDet planarCropDet planarRectDet planarRefBandDet
  planarCyclesDet planarSpheresHostDet lpSphereWords planarPictureWordsDet
  lpRunCropTabs lpRunRectTabs lpRunCyclesTabs lpRunSpheresTabs
  lpRunPackSpace lpRunPackCost lpPackSphereWordsCost lpPackBandWordsCost in
/-- **Block-preserving Stage (f) (`lpRunPack`)** meets `lpRunPackBlockSpec w` with cost
`lpRunPackCost`, retaining the fixed input pointers/chords and `[q, outPtr)` as
`Assn.block q (outPtr - q)`. -/
public theorem lpRunPack_block_meets {w : ℕ} {p : Program} {fn prepSP packSP prepBP packBP : ℕ}
    (hp : p.procs[fn]? = some (lpRunPack prepSP packSP prepBP packBP))
    (hprepS : Meets w p prepSP ((lpRunPackSphPrepSpec w).withCost fun _ _ => lpRunPackSphPrepCost))
    (hpackS : Meets w p packSP ((lpPackSphereWordsSpec w).withCost fun x _ =>
      lpPackSphereWordsCost x.sp))
    (hprepB : Meets w p prepBP ((lpRunPackBandPrepSpec w).withCost fun _ _ => lpRunPackBandPrepCost))
    (hpackB : Meets w p packBP ((lpPackBandWordsSpec w).withCost fun b _ =>
      lpPackBandWordsCost b)) :
    Meets w p fn ((lpRunPackBlockSpec w).withCost fun x _ => lpRunPackCost x.1 x.2.1) := by
  have hcore := lpRunPack_core_meets hp hprepS hpackS hprepB hpackB
  obtain ⟨body, hproc, htri⟩ := hcore
  refine ⟨body, hproc, fun ⟨I, st, ptCrop, ptRect, ptCyc, pt, ch0, ch1⟩ args => ?_⟩
  simp only [Spec.withCost, lpRunPackBlockSpec, Assn.mul_iSup, Assn.iSup_mul]
  refine Tri.exists_pre fun hp_ => Tri.exists_pre fun q => ?_
  have hreord : ∀ ρ : Regs,
      ⌜ρ = argRegs args⌝ *
        ((⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop.pDesc, ptRect.pDesc, ptCyc.pDesc,
            pt.pDesc, hp_, q] ∧ LpRunPackFacts I st ∧ LpRunPackBounds I st w ∧
          LpSphChordOk (planarPictureDet I st).sh.sph0 ch0 ∧
          LpSphChordOk (planarPictureDet I st).sh.sph1 ch1 ∧
          ptCrop.Fits I w ∧ ptRect.Fits I st w ∧ ptCyc.Fits I st w ∧ pt.Fits I st w ∧
          hp_ + 2 < 2 ^ w ∧ q + lpRunPackSpace I st < 2 ^ w⌝ *
        lpRunCropTabs I ptCrop * lpRunRectTabs I st ptRect * lpRunCyclesTabs I st ptCyc *
        lpRunSpheresTabs I st pt ch0 ch1 * Assn.free hp_ 2 * Assn.free q (lpRunPackSpace I st)) *
        $ (lpRunPackCost I st : ℤ)) =
      ⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop.pDesc, ptRect.pDesc, ptCyc.pDesc,
          pt.pDesc, hp_, q] ∧ LpRunPackFacts I st ∧ LpRunPackBounds I st w ∧
        LpSphChordOk (planarPictureDet I st).sh.sph0 ch0 ∧
        LpSphChordOk (planarPictureDet I st).sh.sph1 ch1 ∧
        ptCrop.Fits I w ∧ ptRect.Fits I st w ∧ ptCyc.Fits I st w ∧ pt.Fits I st w ∧
        hp_ + 2 < 2 ^ w ∧ q + lpRunPackSpace I st < 2 ^ w⌝ *
      (⌜ρ = argRegs args⌝ *
        (lpRunCropTabs I ptCrop * lpRunRectTabs I st ptRect * lpRunCyclesTabs I st ptCyc *
        lpRunSpheresTabs I st pt ch0 ch1 * Assn.free hp_ 2 * Assn.free q (lpRunPackSpace I st) *
        $ (lpRunPackCost I st : ℤ))) := fun ρ => by
    simp only [mul_assoc]
    rw [mul_left_comm ⌜ρ = argRegs args⌝]
  refine Tri.mono_pre (P := fun ρ =>
    ⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop.pDesc, ptRect.pDesc, ptCyc.pDesc,
        pt.pDesc, hp_, q] ∧ LpRunPackFacts I st ∧ LpRunPackBounds I st w ∧
      LpSphChordOk (planarPictureDet I st).sh.sph0 ch0 ∧
      LpSphChordOk (planarPictureDet I st).sh.sph1 ch1 ∧
      ptCrop.Fits I w ∧ ptRect.Fits I st w ∧ ptCyc.Fits I st w ∧ pt.Fits I st w ∧
      hp_ + 2 < 2 ^ w ∧ q + lpRunPackSpace I st < 2 ^ w⌝ *
    (⌜ρ = argRegs args⌝ *
      (lpRunCropTabs I ptCrop * lpRunRectTabs I st ptRect * lpRunCyclesTabs I st ptCyc *
      lpRunSpheresTabs I st pt ch0 ch1 * Assn.free hp_ 2 * Assn.free q (lpRunPackSpace I st) *
      $ (lpRunPackCost I st : ℤ)))) ?_ (fun ρ => (hreord ρ).le)
  refine Tri.pure_pre fun ⟨hargs, hf, hb, hch0, hch1, hfc, hfr, hfy, hfs, hhp, hq⟩ => ?_
  let x : LpRunPackCoreIn :=
    ⟨I.n, I.S.graph.n, I.S.graph.m, lpRunCropDesc I ptCrop, lpRunRectDesc I st ptRect,
     lpRunCyclesDesc I st ptCyc, lpRunSpheresDesc I st pt,
     packSph0In I st ptCyc pt ch0, packSph1In I st ptCyc pt ch1,
     packBandIn I st ptRect pt q, packAllRest I st ptCrop ptRect ptCyc pt⟩
  have hcorePre := pack_core_pre_of_spec I st ptCrop ptRect ptCyc pt ch0 ch1 hp_ q
    hf hb hch0 hch1 hfc hfr hfy hfs hhp hq
  have henc : encParts (lpBandParts x.b) = planarPictureWordsDet I st :=
    pack_core_enc_eq I st ptRect pt q
  have hsp : 86 + (lpSphereWords x.s0.sp).length + (lpSphereWords x.s1.sp).length +
      (encParts (lpBandParts x.b)).length = lpRunPackSpace I st := by
    rw [henc]; unfold lpRunPackSpace; rfl
  have hcost : lpRunPackCoreCost x = lpRunPackCost I st :=
    pack_core_cost_eq I st ptCrop ptRect ptCyc pt ch0 ch1 q
  refine (htri x args).conseq (fun ρ' => ?_) (fun o _ => ?_)
  · simp only [Spec.withCost, lpRunPackCoreSpec, hcost]
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.mul_le_mul_of_le le_rfl ?_
    simp only [Assn.iSup_mul]
    refine le_iSup_of_le ptCrop.pDesc (le_iSup_of_le ptRect.pDesc (le_iSup_of_le ptCyc.pDesc
      (le_iSup_of_le pt.pDesc (le_iSup_of_le hp_ (le_iSup_of_le q ?_)))))
    rw [packTabs_reassemble I st ptCrop ptRect ptCyc pt ch0 ch1 q, hsp]
    dsimp only [x]
    simp only [mul_assoc]
    exact Assn.le_pure_mul ⟨hargs, hcorePre⟩ le_rfl
  · simp only [Spec.withCost, lpRunPackCoreSpec, Outcome.value]
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine iSup_le fun pCD => iSup_le fun pRD => iSup_le fun pYD => iSup_le fun pSD =>
      iSup_le fun hp2 => iSup_le fun q2 => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs2, hret⟩ => ?_
    have hargsEq := hargs.symm.trans hargs2
    simp only [List.cons.injEq, and_true] at hargsEq
    obtain ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hargsEq
    let outPtr := q + 86 + (lpSphereWords x.s0.sp).length + (lpSphereWords x.s1.sp).length
    have hsub : outPtr - q = 86 + (lpSphereWords x.s0.sp).length + (lpSphereWords x.s1.sp).length := by
      dsimp only [outPtr]; wr_omega
    refine le_iSup_of_le hp_ (le_iSup_of_le q (le_iSup_of_le outPtr ?_))
    refine Assn.le_pure_mul ⟨hargs, by rw [hret, henc], by wr_omega, by
      dsimp only [outPtr, x, packSph0In, packSph1In]; unfold lpRunPackSpace; wr_omega⟩ ?_
    rw [← mul_assoc (lpRunCropTabs I ptCrop), ← mul_assoc _ (lpRunCyclesTabs I st ptCyc),
      ← mul_assoc _ (lpRunSpheresTabs I st pt ch0 ch1),
      packTabs_reassemble I st ptCrop ptRect ptCyc pt ch0 ch1 q, henc, hsub]
    dsimp only [x, outPtr]
    simp only [mul_assoc]
    exact le_rfl

end MinorDecomp
