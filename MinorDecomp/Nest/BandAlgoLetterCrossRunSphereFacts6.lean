/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts5
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropA
import MinorDecomp.Nest.BandAlgoLetterCrossRunRefineFacts
import MinorDecomp.Nest.BandAlgoLetterCrossCertSphere
import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereUnpack
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Complete Pure Facts Entry Point (`BandAlgoLetterCrossRunSphereFacts6`)

Assembles `LcRunSphereFacts idx st` directly from `Lemma107Pre wallBandStepD idx`,
`idx.ℓ = .crosscap`, and `LcRunValidStrip idx st` by running the Stage 1–5 certificates
and invoking the FVar-parameterized builders in `BandAlgoLetterCrossRunSphereFacts3..5`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
open MinorDecomp.LetterHostCert

private lemma lcRun_x0_inG2_fvar {idx : Lemma107Idx} {hn10 : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    {cc : LetterCrossCropCert idx hn10 hs hc_room hK} {st : LetterCrossStripOut}
    {sc : LetterCrossStripCert idx hn10 hs hc_room hK cc st}
    {rc : LetterCrossRectCert idx hn10 hs hc_room hK cc st sc}
    {rfc : LetterCrossRefineCert idx hn10 hs hc_room hK cc st sc rc}
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (sp : LetterCrossSphereDet)
    (hr_pos : 0 < idx.r)
    (hΩ_g_eq : cr.Ω_g = rfc.toSetup.ext.rc.Ω_g)
    (hx0_eq : cr.x0 = (idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) ⟨0, hr_pos⟩)).verts[
      sc.ext.bX0 ⟨0, hr_pos⟩]'(Nat.lt_of_succ_lt (sc.ext.hbX0 ⟨0, hr_pos⟩)))
    (hx1_eq : rc2.x1 = sc.ext.rc.emb.vEmb rc.prep.rect.x1)
    (hΩc_su : sp.Ωc = rfc.toSetup.Ωc)
    (hinG2_su : sp.inG2 = rfc.toSetup.prep.inG2)
    (hXb : sp.Xb = [rc2.x1] ++ rc2.inX ++ [rc2.xR])
    (hΩc : sp.Ωc = sp.Xb ++ sp.inG1 ++ sp.Yb ++ sp.inG2)
    (hinG2 : sp.inG2 = ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).drop
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.y1 + sp.Yb.length)) ++
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).take
        ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1))) :
    cr.x0 ∈ rfc.toSetup.prep.inG2 := by
  let su := rfc.toSetup
  have hx0_mem_Ω : cr.x0 ∈ cr.Ω_g := by
    rw [hΩ_g_eq, hx0_eq]; exact sc.ext.hbX0_Ω ⟨0, hr_pos⟩
  have hx0_ne_x1 : cr.x0 ≠ rc2.x1 := by
    intro heq
    have hx0_r : cr.x0 ∈ (idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) ⟨0, hr_pos⟩)).verts := by
      rw [hx0_eq]; exact List.getElem_mem _
    have hx1_r : rc2.x1 ∈ (idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩)
        (sc.ext.sel ⟨1, by wr_omega⟩))).verts := by
      have h1 : rc2.x1 = su.cX ⟨1, by wr_omega⟩ := hx1_eq.trans su.x1_eq
      rw [h1]; exact List.getElem_mem _
    have hsel1 : 0 < (sc.ext.sel ⟨1, by wr_omega⟩).1 := by
      have h01 : sc.ext.sel ⟨0, by wr_omega⟩ < sc.ext.sel ⟨1, by wr_omega⟩ :=
        sc.ext.hsel_mono (Fin.mk_lt_mk.mpr (by wr_omega))
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) h01
    exact Set.disjoint_left.mp (su.disj_XX (i := ⟨0, hr_pos⟩) (j := sc.ext.sel ⟨1, by wr_omega⟩)
      (fun h => by have h1 := congrArg Fin.val h; dsimp at h1; wr_omega)) hx0_r (heq ▸ hx1_r)
  let L := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)
  have hL_pos : 0 < L.length := by rw [List.length_rotate]; exact List.length_pos_of_mem hx0_mem_Ω
  have hL0 : L[0]'hL_pos = cr.x0 := by
    dsimp only [L]
    rw [List.getElem_rotate, Nat.zero_add]
    simp only [Nat.mod_eq_of_lt (List.idxOf_lt_length_of_mem hx0_mem_Ω), List.getElem_idxOf]
  have ha0_pos : 0 < L.idxOf rc2.x1 := by
    by_contra h0
    have h0' : L.idxOf rc2.x1 = 0 := by wr_omega
    have hx1_mem : rc2.x1 ∈ L := by
      rw [List.mem_rotate, hΩ_g_eq]
      have : rc2.x1 ∈ su.Ωc := by rw [← hΩc_su, hΩc, hXb]; simp
      exact su.mem_Ωc.mp this
    have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx1_mem)
    exact hx0_ne_x1 (hL0.symm.trans (by rw [← hget]; congr 1; exact h0'.symm))
  rw [← hinG2_su, hinG2]
  apply List.mem_append_right
  have hlt : 0 < (L.take (L.idxOf rc2.x1)).length := by
    rw [List.length_take]; exact lt_min ha0_pos hL_pos
  have h0_eq : (L.take (L.idxOf rc2.x1))[0]'hlt = cr.x0 := by rw [List.getElem_take]; exact hL0
  exact List.mem_iff_getElem.mpr ⟨0, hlt, h0_eq⟩

private lemma lcRun_ring4_of_fvar {idx : Lemma107Idx} {hn10 : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    {cc : LetterCrossCropCert idx hn10 hs hc_room hK} {st : LetterCrossStripOut}
    {sc : LetterCrossStripCert idx hn10 hs hc_room hK cc st}
    {rc : LetterCrossRectCert idx hn10 hs hc_room hK cc st sc}
    {rfc : LetterCrossRefineCert idx hn10 hs hc_room hK cc st sc rc}
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet)
    (sp : LetterCrossSphereDet) (S_sz : ℕ)
    (ch : rfc.toSetup.Chords)
    (hMA_S : rf.M_A.F ≤ S_sz) (hMR_S : rf.M_R.F ≤ S_sz)
    (hM_A : rf.M_A = rfc.msA.M'.toNodeMap) (hM_R : rf.M_R = rfc.msR.M'.toNodeMap)
    (hOmG_lt : ∀ v ∈ cr.Ω_g, v < idx.S.graph.n)
    (hΩ_g_eq : cr.Ω_g = rfc.toSetup.ext.rc.Ω_g)
    (hc : rc2.xR < idx.S.graph.n ∧ rc2.y1 < idx.S.graph.n ∧ rc2.x1 < idx.S.graph.n ∧ rc2.yR < idx.S.graph.n)
    (hinR : rc2.inR = rc.prep.rect.inR.map sc.ext.rc.emb.vEmb)
    (hinL : rc2.inL = rc.prep.rect.inL.map sc.ext.rc.emb.vEmb)
    (hXb : sp.Xb = [rc2.x1] ++ rc2.inX ++ [rc2.xR])
    (hYb : sp.Yb = [rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR])
    (hΩc : sp.Ωc = sp.Xb ++ sp.inG1 ++ sp.Yb ++ sp.inG2)
    (hΛ : sp.Λ = sp.Xb ++ rc2.inR ++ sp.Yb.reverse ++ rc2.inL)
    (hΩc_su : sp.Ωc = rfc.toSetup.Ωc) (hΛ_su : sp.Λ = rfc.toSetup.Λ)
    (hW1_m : sp.W1.Matches ch.W1) (hS1_m : sp.S1.Matches ch.S1)
    (hW2_m : sp.W2.Matches ch.W2) (hS2_m : sp.S2.Matches ch.S2) :
    let rIn : CrossRing4ListsInput :=
      ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
        sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * S_sz⟩
    (lcCrossRing4Edges rIn).flatten.length ≤ 20 * S_sz ∧
    (∀ c ∈ lcCrossRing4Corners rIn, c < idx.S.graph.n) ∧
    (∀ u ∈ (lcCrossRing4Edges rIn).flatten, u < idx.S.graph.n) := by
  let su := rfc.toSetup
  have hW1p := su.pathW1_props; have hW2p := su.pathW2_props
  have hS1p := su.rail_props su.aS su.aS_inner.1 su.aS_inner.2
  have hS2p := su.rail_props su.bS su.bS_inner.1 su.bS_inner.2
  have hΩc_len_le : sp.Xb.length + sp.inG1.length + sp.Yb.length + sp.inG2.length ≤ rf.M_A.F := by
    have hlen : sp.Ωc.length = sp.Xb.length + sp.inG1.length + sp.Yb.length + sp.inG2.length := by
      rw [hΩc]; simp [List.length_append]; wr_omega
    rw [← hlen, hΩc_su, hM_A]
    exact lcRun_nodup_faceLabs_length_le_F ch.W1.hΩ ch.W1.hΩnd
  have hΛ_len_le : sp.Xb.length + rc2.inR.length + sp.Yb.length + rc2.inL.length ≤ rf.M_R.F := by
    have hlen : sp.Λ.length = sp.Xb.length + rc2.inR.length + sp.Yb.length + rc2.inL.length := by
      rw [hΛ]; simp [List.length_append]; wr_omega
    rw [← hlen, hΛ_su, hM_R]
    exact lcRun_nodup_faceLabs_length_le_F ch.S1.hΩ ch.S1.hΩnd
  have htd_le : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (c : LetterChord M f Ω),
      c.nds.tail.dropLast.length ≤ M.F := by
    intro M f Ω c
    have h1 : c.Φ.length ≤ c.C.length := by change c.Φ.length ≤ (c.Φ ++ _).length; simp
    have h2 : c.C.length ≤ M.F := lcRun_map_isCycle_length_le_F c.isCycle
    have h3 : c.nds.length = c.Φ.length + 1 := c.hlen
    simp only [List.length_dropLast, List.length_tail]; wr_omega
  exact lcRun_ring4_bounds hMA_S hMR_S hΩc_len_le hΛ_len_le
    (by rw [hW1_m.2.1, hM_A]; exact htd_le ch.W1)
    (by rw [hS1_m.2.1, hM_R]; exact htd_le ch.S1)
    (by rw [hW2_m.2.1, hM_A]; exact htd_le ch.W2)
    (by rw [hS2_m.2.1, hM_R]; exact htd_le ch.S2)
    hc
    (fun v hv => hOmG_lt v (by rw [hΩ_g_eq]; exact su.mem_Ωc.mp (by rw [← hΩc_su, hΩc]; simp [hv])))
    (fun v hv => hOmG_lt v (by rw [hΩ_g_eq]; exact su.mem_Ωc.mp (by rw [← hΩc_su, hΩc]; simp [hv])))
    (fun v hv => hOmG_lt v (by rw [hΩ_g_eq]; exact su.mem_Ωc.mp (by rw [← hΩc_su, hΩc]; simp [hv])))
    (fun v hv => hOmG_lt v (by rw [hΩ_g_eq]; exact su.mem_Ωc.mp (by rw [← hΩc_su, hΩc]; simp [hv])))
    (fun v hv => by rw [hinR] at hv; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
                    exact sc.ext.rc.emb.hv_lt u ((sc.ext.hst_paths ⟨8 * idx.n - 2, by wr_omega⟩).2.2.2.1 u (lcRun_tail_dropLast_mem (rc.prep.rect.hR_sub u hu))))
    (fun v hv => by rw [hinL] at hv; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
                    exact sc.ext.rc.emb.hv_lt u ((sc.ext.hst_paths ⟨1, by wr_omega⟩).2.2.2.1 u (lcRun_tail_dropLast_mem (rc.prep.rect.hL_sub u hu))))
    (fun v hv => by rw [hW1_m.2.1] at hv; exact hW1p.1.2.2.2.1 v (ch.W1_sub.subset hv))
    (fun v hv => by rw [hS1_m.2.1] at hv; exact hS1p.1.2.2.2.1 v (ch.S1_sub.subset hv))
    (fun v hv => by rw [hW2_m.2.1] at hv; exact hW2p.1.2.2.2.1 v (ch.W2_sub.subset hv))
    (fun v hv => by rw [hS2_m.2.1] at hv; exact (Path.reverse_isPathIn hS2p.1).2.2.2.1 v (ch.S2_sub.subset hv))
    (by rw [hXb]; simp) (by rw [hYb]; simp)

private lemma lcRun_sphMap_fvar {idx : Lemma107Idx} {hn10 : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    {cc : LetterCrossCropCert idx hn10 hs hc_room hK} {st : LetterCrossStripOut}
    {sc : LetterCrossStripCert idx hn10 hs hc_room hK cc st}
    {rc : LetterCrossRectCert idx hn10 hs hc_room hK cc st sc}
    {rfc : LetterCrossRefineCert idx hn10 hs hc_room hK cc st sc rc}
    {ch : rfc.toSetup.Chords}
    (sp : LetterCrossSphereDet) (hsHost : LetterCrossHostDet)
    (shC : LetterCrossSphereHostData rfc.toSetup ch sp hsHost)
    (hlayers : LetterCrossLayersSpec idx.S.graph idx.n sp) :
    sp.A_sph.IsValid ∧ sp.A_sph.eulerChar = 2 ∧
    sp.fOpen < sp.A_sph.F ∧ sp.fOut < sp.A_sph.F ∧
    sp.sphFaceAs.length = sp.sphCells.length ∧ sp.sphFaceBs.length = sp.sphCells.length ∧
    (∀ u ∈ sp.sphFaceAs, u < sp.A_sph.F) ∧ (∀ u ∈ sp.sphFaceBs, u < sp.A_sph.F) ∧
    (∀ c ∈ sp.sphCells, ∀ e ∈ c.edges, e < idx.S.graph.m) ∧
    sp.D.length = 3 * idx.n + 2 ∧ sp.Γ.length = 3 * idx.n + 2 ∧
    sp.insideV.length = 3 * idx.n + 2 ∧ sp.insideE.length = 3 * idx.n + 2 ∧
    sp.coreE.length = 3 * idx.n + 2 ∧
    sp.coreVTop.length = idx.S.graph.n ∧ sp.coreETop.length = idx.S.graph.m :=
  ⟨shC.hM ▸ shC.sph.valid, shC.hM ▸ shC.sph.sphere,
    shC.hM ▸ (shC.hfOpen ▸ shC.sph.fOpen.2), shC.hM ▸ (shC.hfOut ▸ shC.sph.fOut.2),
    shC.hfaceAs_len.trans (congrArg List.length shC.hsphCells.symm),
    shC.hfaceBs_len.trans (congrArg List.length shC.hsphCells.symm),
    fun u hu => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      have hk' : k < shC.sph.cells.length := by rw [← shC.hfaceAs_len]; exact hk
      have hg := shC.hfaceAs ⟨k, hk'⟩; rw [List.getD_eq_getElem _ _ hk] at hg
      rw [hg, shC.hM]; exact (shC.sph.refs ⟨k, hk'⟩).faceA.2,
    fun u hu => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      have hk' : k < shC.sph.cells.length := by rw [← shC.hfaceBs_len]; exact hk
      have hg := shC.hfaceBs ⟨k, hk'⟩; rw [List.getD_eq_getElem _ _ hk] at hg
      rw [hg, shC.hM]; exact (shC.sph.refs ⟨k, hk'⟩).faceB.2,
    fun c hc e he => by rw [shC.hsphCells] at hc; exact (shC.sph.cell_edges c hc e he).1,
    shC.hD_len, shC.hΓ_len, shC.hinsideV_len, shC.hinsideE_len,
    by rw [hlayers.2.2.2.2.2.1]; simp, shC.hcoreVTop.1, shC.hcoreETop.1⟩

private lemma lcRun_front_sp_eqs (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (sp : LetterCrossSphereDet)
    (h1 : sp.Xb = [rc2.x1] ++ rc2.inX ++ [rc2.xR])
    (h2 : sp.Yb = [rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR])
    (h3 : sp.inG1 = ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).drop
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1 + ([rc2.x1] ++ rc2.inX ++ [rc2.xR]).length)).take
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.y1 -
        ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1 + ([rc2.x1] ++ rc2.inX ++ [rc2.xR]).length)))
    (h4 : sp.inG2 = ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).drop
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.y1 + ([rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR]).length)) ++
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).take ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1)))
    (h5 : sp.Ωc = ([rc2.x1] ++ rc2.inX ++ [rc2.xR]) ++
      (((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).drop
        ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1 + ([rc2.x1] ++ rc2.inX ++ [rc2.xR]).length)).take
        ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.y1 -
          ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1 + ([rc2.x1] ++ rc2.inX ++ [rc2.xR]).length))) ++
      ([rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR]) ++
      (((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).drop
        ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.y1 + ([rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR]).length)) ++
        ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).take ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1))))
    (h6 : sp.Λ = ([rc2.x1] ++ rc2.inX ++ [rc2.xR]) ++ rc2.inR ++
      ([rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR]).reverse ++ rc2.inL) :
    sp.inG1 = ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).drop
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1 + sp.Xb.length)).take
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.y1 -
        ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1 + sp.Xb.length)) ∧
    sp.inG2 = ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).drop
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.y1 + sp.Yb.length)) ++
      ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).take ((cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)).idxOf rc2.x1)) ∧
    sp.Ωc = sp.Xb ++ sp.inG1 ++ sp.Yb ++ sp.inG2 ∧
    sp.Λ = sp.Xb ++ rc2.inR ++ sp.Yb.reverse ++ rc2.inL := by
  refine ⟨by rw [h1]; exact h3, by rw [h2]; exact h4,
    by rw [h1, h2, h3, h4]; exact h5, by rw [h1, h2]; exact h6⟩

private theorem lcRun_stage4_eq (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    letterCrossStage4 idx st =
      letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)) := rfl

private theorem lcRun_stage4_front (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossStage4 idx st
    let G := idx.S.graph; let omMask := markListMask G.n cr.Ω_g
    let radX (k : ℕ) : Path := let j := rc2.selAll.getD k 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩
    let radY (k : ℕ) : Path := let j := rc2.selAll.getD k 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩
    let bx (k : ℕ) : ℕ := cr.bX0.getD (rc2.selAll.getD k 0) 0; let by_ (k : ℕ) : ℕ := cr.bY0.getD (rc2.selAll.getD k 0) 0
    let fX (k : ℕ) : ℕ := bandCutDet (radX k) omMask; let fY (k : ℕ) : ℕ := bandCutDet (radY k) omMask
    let ringAt (i : ℕ) : Cycle := if h : cr.g + 1 + i < idx.s then idx.C ⟨cr.g + 1 + i, h⟩ else ⟨[], []⟩
    let ax (i k : ℕ) : ℕ := lastIdxInMask (markListMask G.n (ringAt i).verts) (radX k).verts
    let ay (i k : ℕ) : ℕ := lastIdxInMask (markListMask G.n (ringAt i).verts) (radY k).verts
    let L_Ω := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0); let a0 := L_Ω.idxOf rc2.x1; let b0 := L_Ω.idxOf rc2.y1
    let Xb := [rc2.x1] ++ rc2.inX ++ [rc2.xR]; let Yb := [rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR]
    let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
    let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
    let Ωc := Xb ++ inG1 ++ Yb ++ inG2; let Λ := Xb ++ rc2.inR ++ Yb.reverse ++ rc2.inL
    let fa := if h : cr.hole_out < rf.M_A.F then (rf.M_A.faceStep^[cr.Ω_g.idxOf rc2.x1] ⟨cr.hole_out, h⟩).1 else 0
    let mkArcs (i : ℕ) : Path × Path :=
      let rA := 2 + i; let rB := 8 * idx.n - 3 - i; let Ci := ringAt i
      let uA := (radX rA).verts.getD (ax i rA) 0; let vA := (radY rA).verts.getD (ay i rA) 0
      let uB := (radX rB).verts.getD (ax i rB) 0; let vB := (radY rB).verts.getD (ay i rB) 0
      (lcCycleArcAvoiding Ci uB vA [uA, vB], lcCycleArcAvoiding Ci vB uA [uB, vA])
    let ex := 3 * idx.n + 2; let aS := 2 + ex; let bS := 8 * idx.n - 3 - ex
    let pathW1 := lcChordPathDet (radY aS) (ay ex aS) (fY aS) (mkArcs ex).1 (radX bS) (ax ex bS) (fX bS)
    let pathW2 := lcChordPathDet (radX aS) (ax ex aS) (fX aS) (mkArcs ex).2 (radY bS) (ay ex bS) (fY bS)
    let trW1 := tracePathDet pathW1 (lcIsNodeFn rf.M_A G.n) (lcEdgeCellFn cr.outerCells G.m) rf.chordA
    let trW2 := tracePathDet pathW2 (lcIsNodeFn rf.M_A G.n) (lcEdgeCellFn cr.outerCells G.m) rf.chordA
    let trS1 := tracePathDet (rc2.rails_S.getD aS ⟨[], []⟩) (lcIsNodeFn rf.M_R G.n) (lcEdgeCellFn rc2.rectCells G.m) rf.chordR
    let trS2 := tracePathDet (rc2.rails_S.getD bS ⟨[], []⟩).reverse (lcIsNodeFn rf.M_R G.n) (lcEdgeCellFn rc2.rectCells G.m) rf.chordR
    let Ds := (List.range (3 * idx.n + 2)).map fun i =>
      let rA := 2 + i; let rB := 8 * idx.n - 3 - i
      let midA := lcMidPath (radX rA) (ax i rA) (bx rA) (rc2.rails_S.getD rA ⟨[], []⟩) (radY rA) (ay i rA) (by_ rA)
      let midB := lcMidPath (radX rB) (ax i rB) (bx rB) (rc2.rails_S.getD rB ⟨[], []⟩) (radY rB) (ay i rB) (by_ rB)
      gluePathsToCycle [midA, (mkArcs i).1.reverse, midB, (mkArcs i).2]
    sp.Xb = Xb ∧ sp.Yb = Yb ∧ sp.inG1 = inG1 ∧ sp.inG2 = inG2 ∧ sp.Ωc = Ωc ∧ sp.Λ = Λ ∧ sp.fa = fa ∧
    sp.W1 = lcBuildChordPiece rf.M_A fa Ωc trW1.1 trW1.2 ∧
    sp.W2 = lcBuildChordPiece rf.M_A fa Ωc trW2.1 trW2.2 ∧
    sp.S1 = lcBuildChordPiece rf.M_R rc2.f_rect Λ trS1.1 trS1.2 ∧
    sp.S2 = lcBuildChordPiece rf.M_R rc2.f_rect Λ trS2.1 trS2.2 ∧
    sp.D = Ds :=
  (lcRun_stage4_eq idx st).symm ▸ lcRunSphereDet_front_unpack idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))

private theorem lcRun_stage4_layers (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    LetterCrossLayersSpec idx.S.graph idx.n (letterCrossStage4 idx st) :=
  (lcRun_stage4_eq idx st).symm ▸ letterCrossSphereDet_layers_unpack idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))

private theorem lcRun_levelOf_fvar {idx : Lemma107Idx} {hn10 : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    {cc : LetterCrossCropCert idx hn10 hs hc_room hK} {st : LetterCrossStripOut}
    {sc : LetterCrossStripCert idx hn10 hs hc_room hK cc st}
    {rc : LetterCrossRectCert idx hn10 hs hc_room hK cc st sc}
    {rfc : LetterCrossRefineCert idx hn10 hs hc_room hK cc st sc rc}
    {ch : rfc.toSetup.Chords}
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet)
    (sp : LetterCrossSphereDet) (hsHost : LetterCrossHostDet) (chTab : List ℕ) (S_sz : ℕ)
    (shC : LetterCrossSphereHostData rfc.toSetup ch sp hsHost)
    (hg_room : cr.g + 3 * idx.n + 3 < idx.s)
    (hS_cyl : idx.cylEnc.length ≤ S_sz)
    (hS_rails : (Transaction.mk rc2.rails_S).encode.length ≤ S_sz)
    (hRailsS : ∀ k < 8 * idx.n,
      let R := rc2.rails_S.getD k ⟨[], []⟩
      R.edges.length + 1 = R.verts.length ∧ R.verts.length ≤ (Transaction.mk rc2.rails_S).encode.length)
    (hradX_eq : ∀ k : Fin (8 * idx.n),
      (let j := rc2.selAll.getD k.1 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩) = rfc.toSetup.radX k)
    (hradY_eq : ∀ k : Fin (8 * idx.n),
      (let j := rc2.selAll.getD k.1 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩) = rfc.toSetup.radY k)
    (hbx_eq : ∀ k : Fin (8 * idx.n), cr.bX0.getD (rc2.selAll.getD k.1 0) 0 = sc.ext.bX0 (sc.ext.sel k))
    (hby_eq : ∀ k : Fin (8 * idx.n), cr.bY0.getD (rc2.selAll.getD k.1 0) 0 = sc.ext.bY0 (sc.ext.sel k))
    (hring_eq : ∀ (i : Fin (3 * idx.n + 3)) (hlt : cr.g + 1 + i.1 < idx.s),
      idx.C ⟨cr.g + 1 + i.1, hlt⟩ = idx.C (rfc.toSetup.ring i))
    (hax_eq : ∀ (i : Fin (3 * idx.n + 3)) (k : Fin (8 * idx.n)),
      lastIdxInMask (markListMask idx.S.graph.n (idx.C (rfc.toSetup.ring i)).verts) (rfc.toSetup.radX k).verts =
        rfc.toSetup.cyc.ax i k)
    (hay_eq : ∀ (i : Fin (3 * idx.n + 3)) (k : Fin (8 * idx.n)),
      lastIdxInMask (markListMask idx.S.graph.n (idx.C (rfc.toSetup.ring i)).verts) (rfc.toSetup.radY k).verts =
        rfc.toSetup.cyc.ay i k)
    (hD_eq :
      let G := idx.S.graph
      let radX (k : ℕ) : Path := let j := rc2.selAll.getD k 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩
      let radY (k : ℕ) : Path := let j := rc2.selAll.getD k 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩
      let bx (k : ℕ) : ℕ := cr.bX0.getD (rc2.selAll.getD k 0) 0; let by_ (k : ℕ) : ℕ := cr.bY0.getD (rc2.selAll.getD k 0) 0
      let ringAt (i : ℕ) : Cycle := if h : cr.g + 1 + i < idx.s then idx.C ⟨cr.g + 1 + i, h⟩ else ⟨[], []⟩
      let ax (i k : ℕ) : ℕ := lastIdxInMask (markListMask G.n (ringAt i).verts) (radX k).verts
      let ay (i k : ℕ) : ℕ := lastIdxInMask (markListMask G.n (ringAt i).verts) (radY k).verts
      let mkArcs (i : ℕ) : Path × Path :=
        let rA := 2 + i; let rB := 8 * idx.n - 3 - i; let Ci := ringAt i
        let uA := (radX rA).verts.getD (ax i rA) 0; let vA := (radY rA).verts.getD (ay i rA) 0
        let uB := (radX rB).verts.getD (ax i rB) 0; let vB := (radY rB).verts.getD (ay i rB) 0
        (lcCycleArcAvoiding Ci uB vA [uA, vB], lcCycleArcAvoiding Ci vB uA [uB, vA])
      sp.D = (List.range (3 * idx.n + 2)).map fun i =>
        let rA := 2 + i; let rB := 8 * idx.n - 3 - i
        let midA := lcMidPath (radX rA) (ax i rA) (bx rA) (rc2.rails_S.getD rA ⟨[], []⟩) (radY rA) (ay i rA) (by_ rA)
        let midB := lcMidPath (radX rB) (ax i rB) (bx rB) (rc2.rails_S.getD rB ⟨[], []⟩) (radY rB) (ay i rB) (by_ rB)
        gluePathsToCycle [midA, (mkArcs i).1.reverse, midB, (mkArcs i).2])
    (hΓ_eq : sp.Γ = sp.D.map fun D => traceCycleDet D (lcIsNodeFn sp.A_sph idx.S.graph.n)
      (lcEdgeCellFn sp.sphCells idx.S.graph.m) sp.sphChord)
    (hchTab_len : chTab.length = 10 * sp.sphCells.length)
    (hchTab_lookup : ∀ k < sp.sphCells.length, ∀ a ∈ (sp.sphCells.getD k emptyCell).ports,
      ∀ b ∈ (sp.sphCells.getD k emptyCell).ports, a ≠ b →
      chordLookup10 chTab k a b = sp.sphChord k a b) :
    ∀ i < 3 * idx.n + 2, LcRunSphereLevelFactsOf idx cr rc2 rf sp chTab S_sz i := fun i hi => by
  obtain ⟨hC, hL⟩ := lcRun_level_fvar cr rc2 sp hsHost chTab S_sz shC hg_room
    hS_cyl hS_rails hRailsS hradX_eq hradY_eq hbx_eq hby_eq hring_eq hax_eq hay_eq
    hD_eq hΓ_eq hchTab_len hchTab_lookup i hi
  exact ⟨hi, by clear * - hi hg_room; wr_omega, hC, hL⟩

public section

set_option maxHeartbeats 600000 in
/-- Derives all pure Stage (d) facts `LcRunSphereFacts idx st` from `Lemma107Pre wallBandStepD idx`,
`idx.ℓ = .crosscap`, and `LcRunValidStrip idx st`. -/
theorem lcRunSphereFacts_of_valid (idx : Lemma107Idx) (hℓ : idx.ℓ = .crosscap)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterCrossStripOut}
    (hst : LcRunValidStrip idx st) :
    LcRunSphereFacts idx st := by
  obtain ⟨hn10, hs, hc_room, hK, cc, hValid⟩ := hst
  obtain ⟨sc⟩ := letterCrossStrip_cert idx hn10 hs hc_room hK cc st hValid
  obtain ⟨rc⟩ := letterCrossRect_cert idx hℓ hpre hn10 hs hc_room hK cc st hValid sc
  obtain ⟨rfc⟩ := letterCrossRefine_cert idx hℓ hpre hn10 hs hc_room hK cc st sc rc
  have cycC := letterCrossCycles_cert idx hn10 hs hc_room hK cc st sc rc rfc
  obtain ⟨chc⟩ := letterCrossChords_cert idx hn10 hs hc_room hK cc st sc rc rfc cycC
  obtain ⟨smap⟩ := letterCrossSphereMap_cert idx hn10 hs hc_room hK cc st sc rc rfc cycC chc
  obtain ⟨shC⟩ := letterCrossSphereHost_cert idx hn10 hs hc_room hK cc st sc rc rfc cycC chc smap
  have hCA := letterAnnulus_cells sc.ext.rc rfc.msA
  have hCR := letterRect_cells sc.ext.rc rc.prep.rect rfc.msR
  have hAP := letterAnnulus_props sc.ext.rc rfc.msA
  have hRP := letterRect_props sc.ext.rc rc.prep.rect rfc.msR
  have cf := lcRunCropFacts_of idx hℓ hpre
  have hCylB := lcRun_cylParts_size_bounds idx cf
  have hRefA := lcRunRefineFacts_annulus idx hn10 hs hc_room hK cc
  have hRefR := lcRunRefineFacts_rect idx hn10 hs hc_room hK cc st sc rc
  have hr_pos : 0 < idx.r := cf.hr_pos
  have h2r_K : 2 * idx.r ≤ idx.K := cf.h2r_le_K
  have hg_room : (letterCrossCropDet idx).g + 3 * idx.n + 3 < idx.s := by
    rw [cc.hg_eq]; exact bandStep_g_room hn10 hc_room
  have hRings : ∀ i, i ≤ 3 * idx.n + 2 →
      ∃ hlt : (letterCrossCropDet idx).g + 1 + i < idx.s,
      let Ci := idx.C ⟨(letterCrossCropDet idx).g + 1 + i, hlt⟩
      Ci.edges.length = Ci.verts.length ∧ 0 < Ci.verts.length ∧
      (∀ v ∈ Ci.verts, v < idx.S.graph.n) ∧ (∀ e ∈ Ci.edges, e < idx.S.graph.m) ∧
      Ci.verts.length ≤ idx.cylEnc.length := by
    intro i hi
    have hlt : (letterCrossCropDet idx).g + 1 + i < idx.s := by clear * - hi hg_room; wr_omega
    have hgc := (idx.hN.grounded ⟨(letterCrossCropDet idx).g + 1 + i, hlt⟩).1
    exact ⟨hlt, hgc.2.1, hgc.1, hgc.2.2.2.2.1, lcRun_cycle_edges_lt hgc,
      lcRun_ring_verts_le_cylEnc idx ⟨(letterCrossCropDet idx).g + 1 + i, hlt⟩⟩
  have hRays : ∀ k : Fin idx.K,
      (idx.P k).edges.length + 1 = (idx.P k).verts.length ∧
      (∀ v ∈ (idx.P k).verts, v < idx.S.graph.n) ∧ (∀ e ∈ (idx.P k).edges, e < idx.S.graph.m) ∧
      (idx.P k).verts.length ≤ idx.cylEnc.length := fun k => by
    have hPk := (hpre.2.2.2.2.2.2.2.1).1 k
    exact ⟨hPk.1.1.2.2.1, hPk.1.1.2.2.2.1,
      fun e he => by obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he; exact (hPk.1.1.2.2.2.2 ⟨j, hj⟩).1,
      lcRun_ray_verts_le_cylEnc idx k⟩
  have hSelAll :
      (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.length = 8 * idx.n ∧
      ∀ k < 8 * idx.n, (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD k 0 < idx.r := by
    refine ⟨by rw [sc.hselAll]; simp, fun k hk => ?_⟩
    rw [sc.hselAll, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
    exact (sc.ext.sel ⟨k, hk⟩).2
  have hRailsS :
      (letterCrossRectDet idx (letterCrossCropDet idx) st).rails_S.length = 8 * idx.n ∧
      ∀ k < 8 * idx.n,
        let R := (letterCrossRectDet idx (letterCrossCropDet idx) st).rails_S.getD k ⟨[], []⟩
        R.edges.length + 1 = R.verts.length ∧
        (∀ v ∈ R.verts, v < idx.S.graph.n) ∧ (∀ e ∈ R.edges, e < idx.S.graph.m) ∧
        R.verts.length ≤
          (Transaction.mk (letterCrossRectDet idx (letterCrossCropDet idx) st).rails_S).encode.length := by
    refine ⟨rc.hrails_S_len, fun k hk => ?_⟩
    have hRk := rc.hrails_S ⟨k, hk⟩
    have hP := sc.ext.rc.emb.pushPath_isPathIn (sc.ext.hst_paths ⟨k, hk⟩)
    have hmem : (letterCrossRectDet idx (letterCrossCropDet idx) st).rails_S.getD k ⟨[], []⟩ ∈
        (letterCrossRectDet idx (letterCrossCropDet idx) st).rails_S := by
      rw [List.getD_eq_getElem _ _ (by rw [rc.hrails_S_len]; exact hk)]; exact List.getElem_mem _
    exact ⟨by rw [hRk]; exact hP.2.2.1,
      fun v hv => by
        rw [hRk] at hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact sc.ext.rc.emb.hv_lt u ((sc.ext.hst_paths ⟨k, hk⟩).2.2.2.1 u hu),
      fun e he => by
        rw [hRk] at he
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
        exact (hP.2.2.2.2 ⟨j, hj⟩).1,
      lcRun_path_verts_le_txEncode hmem⟩
  have hOmG_lt : ∀ v ∈ (letterCrossCropDet idx).Ω_g, v < idx.S.graph.n := fun v hv =>
    (cf.hRawG_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).1
  have hB0_len : (letterCrossCropDet idx).bX0.length = idx.r ∧
      (letterCrossCropDet idx).bY0.length = idx.r :=
    ⟨by rw [cf.hRawG_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp,
     by rw [cf.hRawG_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp⟩
  have hhole_eq : (letterCrossCropDet idx).hole_out = (letterHole sc.ext.rc rfc.msA).1 := by
    have h1 : sc.ext.rc.hole_out.1 = cc.rc.hole_out.1 := congrArg (fun r => r.hole_out.1) sc.hrc
    exact cc.hhole_out_eq.trans h1.symm
  have hMA_val :
      (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.IsValid ∧
      (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.eulerChar = 2 ∧
      (letterCrossCropDet idx).hole_out <
        (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F := by
    rw [rfc.hM_A, hhole_eq]; exact ⟨hAP.1, hAP.2.1, (letterHole sc.ext.rc rfc.msA).2⟩
  have hMR_val :
      (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.IsValid ∧
      (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.eulerChar = 2 ∧
      (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
        (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F := by
    rw [rfc.hM_R, rc.hf_rect]; exact ⟨hRP.1, hRP.2.1, rfc.toSetup.fr.2⟩
  have houterCells_eq : (letterCrossCropDet idx).outerCells = sc.ext.rc.outerCells := by
    rw [cc.houterCells_eq, sc.hrc]
  have hrectCells_eq : (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells =
      liftRectCells sc.ext.rc rc.prep.rect := rc.hrectCells
  have hrfCh := lcRun_refineDet_chords (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
  have hM_out_F_le : (letterCrossCropDet idx).M_out.F ≤
      (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F := by
    have h1 : (letterCrossCropDet idx).M_out.F = sc.ext.rc.M_out.F := by rw [cc.hM_out_eq, sc.hrc]
    rw [h1, rfc.hM_A]; exact rfc.msA.hF
  have hM_rect_F_le : (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect.F ≤
      (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F := by
    have h1 : (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect.F =
        (rectMapLift sc.ext.rc rc.prep.rect).F := by rw [rc.hM_rect]; rfl
    rw [h1, rfc.hM_R]; exact rfc.msR.hF
  have hchA_props := lcRun_refineChordTab_transport rfc.hM_A houterCells_eq hRefA.hcells
    rfc.msA.refs hM_out_F_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hMA_val.2.2)
    (fun k a ha b hb hab => by rw [← hrfCh.1]; exact rfc.hchordA k a ha b hb hab)
  have hchR_props := lcRun_refineChordTab_transport rfc.hM_R hrectCells_eq hRefR.hcells
    rfc.msR.refs hM_rect_F_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hMR_val.2.2)
    (fun k a ha b hb hab => by rw [← hrfCh.2]; exact rfc.hchordR k a ha b hb hab)
  have hchA_lookup :
      let cr := letterCrossCropDet idx; let rc2 := letterCrossRectDet idx cr st
      let rf := letterCrossRefineDet cr rc2
      let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
      ∀ k < cr.outerCells.length, ∀ a ∈ (cr.outerCells.getD k emptyCell).ports,
        ∀ b ∈ (cr.outerCells.getD k emptyCell).ports, a ≠ b →
        chordLookup10 chA k a b = rf.chordA k a b ∧ rf.chordA k a b < rf.M_A.F := fun k hk a ha b hb hab => by
    rw [hrfCh.1]; exact hchA_props.2 k hk a ha b hb hab
  have hchR_lookup :
      let cr := letterCrossCropDet idx; let rc2 := letterCrossRectDet idx cr st
      let rf := letterCrossRefineDet cr rc2
      let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
      ∀ k < rc2.rectCells.length, ∀ a ∈ (rc2.rectCells.getD k emptyCell).ports,
        ∀ b ∈ (rc2.rectCells.getD k emptyCell).ports, a ≠ b →
        chordLookup10 chR k a b = rf.chordR k a b ∧ rf.chordR k a b < rf.M_R.F := fun k hk a ha b hb hab => by
    rw [hrfCh.2]; exact hchR_props.2 k hk a ha b hb hab
  have hOuterCells :
      let cr := letterCrossCropDet idx; let rc2 := letterCrossRectDet idx cr st
      let rf := letterCrossRefineDet cr rc2
      let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
      rf.faceAs_A.length = cr.outerCells.length ∧ rf.faceBs_A.length = cr.outerCells.length ∧
      (∀ i < cr.outerCells.length, rf.faceAs_A.getD i 0 < rf.M_A.F ∧ rf.faceBs_A.getD i 0 < rf.M_A.F) ∧
      (∀ c ∈ cr.outerCells, ∀ e ∈ c.edges, e < idx.S.graph.m) ∧
      (∀ i < cr.outerCells.length, ∀ s, 4 ≤ s → s < 10 → chA.getD (10 * i + s) 0 < rf.M_A.F) := by
    refine ⟨by rw [rfc.hfaceAs_A, houterCells_eq]; simp, by rw [rfc.hfaceBs_A, houterCells_eq]; simp,
      fun i hi => ?_, fun c hc e he => (hCA.1 c (houterCells_eq ▸ hc) e he).1, hchA_props.1⟩
    have hi' : i < sc.ext.rc.outerCells.length := houterCells_eq ▸ hi
    rw [rfc.hfaceAs_A, rfc.hfaceBs_A, rfc.hM_A,
      List.getD_eq_getElem _ _ (by simp [hi']), List.getD_eq_getElem _ _ (by simp [hi']),
      List.getElem_map, List.getElem_map, List.getElem_finRange]
    exact ⟨(rfc.msA.refs ⟨i, hi'⟩).faceA.2, (rfc.msA.refs ⟨i, hi'⟩).faceB.2⟩
  have hRectCells :
      let cr := letterCrossCropDet idx; let rc2 := letterCrossRectDet idx cr st
      let rf := letterCrossRefineDet cr rc2
      let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
      rf.faceAs_R.length = rc2.rectCells.length ∧ rf.faceBs_R.length = rc2.rectCells.length ∧
      (∀ i < rc2.rectCells.length, rf.faceAs_R.getD i 0 < rf.M_R.F ∧ rf.faceBs_R.getD i 0 < rf.M_R.F) ∧
      (∀ c ∈ rc2.rectCells, ∀ e ∈ c.edges, e < idx.S.graph.m) ∧
      (∀ i < rc2.rectCells.length, ∀ s, 4 ≤ s → s < 10 → chR.getD (10 * i + s) 0 < rf.M_R.F) := by
    refine ⟨by rw [rfc.hfaceAs_R, hrectCells_eq]; simp, by rw [rfc.hfaceBs_R, hrectCells_eq]; simp,
      fun i hi => ?_, fun c hc e he => (hCR.1 c (hrectCells_eq ▸ hc) e he).1, hchR_props.1⟩
    have hi' : i < (liftRectCells sc.ext.rc rc.prep.rect).length := hrectCells_eq ▸ hi
    rw [rfc.hfaceAs_R, rfc.hfaceBs_R, rfc.hM_R,
      List.getD_eq_getElem _ _ (by simp [hi']), List.getD_eq_getElem _ _ (by simp [hi']),
      List.getElem_map, List.getElem_map, List.getElem_finRange]
    exact ⟨(rfc.msR.refs ⟨i, hi'⟩).faceA.2, (rfc.msR.refs ⟨i, hi'⟩).faceB.2⟩
  have hfront := lcRun_stage4_front idx st
  let su := rfc.toSetup
  have hΩ_g_eq : (letterCrossCropDet idx).Ω_g = su.ext.rc.Ω_g :=
    cc.hΩ_eq.trans (congrArg RingCropData.Ω_g sc.hrc.symm)
  have hx0_eq : (letterCrossCropDet idx).x0 =
      (idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) ⟨0, hr_pos⟩)).verts[
        sc.ext.bX0 ⟨0, hr_pos⟩]'(Nat.lt_of_succ_lt (sc.ext.hbX0 ⟨0, hr_pos⟩)) := by
    have h1 := cf.hRawG_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h1, cc.hbX0_eq ⟨0, hr_pos⟩, ← sc.hbX0]
    exact List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (sc.ext.hbX0 ⟨0, hr_pos⟩))
  have hspF := lcRun_front_sp_eqs (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st) (letterCrossStage4 idx st)
    hfront.1 hfront.2.1 hfront.2.2.1 hfront.2.2.2.1 hfront.2.2.2.2.1 hfront.2.2.2.2.2.1
  have hx0_inG2 := lcRun_x0_inG2_fvar (rfc := rfc) (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossStage4 idx st)
    hr_pos hΩ_g_eq hx0_eq rc.hx1 cycC.hΩc cycC.hinG2 hfront.1 hspF.2.2.1 hspF.2.1
  have hBanks := lcRun_banks_fvar (rfc := rfc) (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))
    (letterCrossStage4 idx st)
    hOmG_lt hΩ_g_eq hx0_inG2 rc.hx1 rc.hy1 rc.hinX rc.hinY
    hMA_val.2.2 cycC.hΩc hfront.1 hfront.2.1 hspF.1 hspF.2.1
    hspF.2.2.1 hspF.2.2.2 hfront.2.2.2.2.2.2.1
  have hradX_eq : ∀ k : Fin (8 * idx.n),
      (let j := (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD k.1 0
       if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩) = su.radX k := fun k => by
    have hsel : (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD k.1 0 = (sc.ext.sel k).1 := by
      rw [sc.hselAll, List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_ofFn]
    have hlt : (sc.ext.sel k).1 < idx.K := by have h1 := (sc.ext.sel k).2; clear * - h1 h2r_K; wr_omega
    simp only [hsel, dite_eq_left hlt]; rfl
  have hradY_eq : ∀ k : Fin (8 * idx.n),
      (let j := (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD k.1 0
       if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩) = su.radY k := fun k => by
    have hsel : (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD k.1 0 = (sc.ext.sel k).1 := by
      rw [sc.hselAll, List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_ofFn]
    have hlt : idx.r + (sc.ext.sel k).1 < idx.K := by have h1 := (sc.ext.sel k).2; clear * - h1 h2r_K; wr_omega
    simp only [hsel, dite_eq_left hlt]; rfl
  have hbx_eq : ∀ k : Fin (8 * idx.n),
      (letterCrossCropDet idx).bX0.getD ((letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD k.1 0) 0 =
      sc.ext.bX0 (sc.ext.sel k) := fun k => by
    have hsel : (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD k.1 0 = (sc.ext.sel k).1 := by
      rw [sc.hselAll, List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_ofFn]
    rw [hsel, cc.hbX0_eq (sc.ext.sel k), sc.hbX0]
  have hby_eq : ∀ k : Fin (8 * idx.n),
      (letterCrossCropDet idx).bY0.getD ((letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD k.1 0) 0 =
      sc.ext.bY0 (sc.ext.sel k) := fun k => by
    have hsel : (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD k.1 0 = (sc.ext.sel k).1 := by
      rw [sc.hselAll, List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_ofFn]
    rw [hsel, cc.hbY0_eq (sc.ext.sel k), sc.hbY0]
  have hfX_eq : ∀ k : Fin (8 * idx.n),
      bandCutDet (su.radX k) (markListMask idx.S.graph.n (letterCrossCropDet idx).Ω_g) = su.fX k := fun k => by
    obtain ⟨hf, hfΩ, hpr, -, -⟩ := letterFirst_spec su.ext.rc su.hCyl (su.hX_orth (su.ext.sel k))
    refine bandCutDet_spec (S := {v | v ∈ su.ext.rc.Ω_g}) (fun j hj => ?_) hf hfΩ hpr
    rw [hΩ_g_eq, List.getD_eq_getElem _ _ hj]
    exact lcRun_markListMask_getD_iff idx.S.graph.n su.ext.rc.Ω_g
      ((su.hX_orth (su.ext.sel k)).1.1.2.2.2.1 _ (List.getElem_mem hj))
  have hfY_eq : ∀ k : Fin (8 * idx.n),
      bandCutDet (su.radY k) (markListMask idx.S.graph.n (letterCrossCropDet idx).Ω_g) = su.fY k := fun k => by
    obtain ⟨hf, hfΩ, hpr, -, -⟩ := letterFirst_spec su.ext.rc su.hCyl (su.hY_orth (su.ext.sel k))
    refine bandCutDet_spec (S := {v | v ∈ su.ext.rc.Ω_g}) (fun j hj => ?_) hf hfΩ hpr
    rw [hΩ_g_eq, List.getD_eq_getElem _ _ hj]
    exact lcRun_markListMask_getD_iff idx.S.graph.n su.ext.rc.Ω_g
      ((su.hY_orth (su.ext.sel k)).1.1.2.2.2.1 _ (List.getElem_mem hj))
  have hring_eq : ∀ (i : Fin (3 * idx.n + 3)) (hlt : (letterCrossCropDet idx).g + 1 + i.1 < idx.s),
      idx.C ⟨(letterCrossCropDet idx).g + 1 + i.1, hlt⟩ = idx.C (su.ring i) := fun i hlt =>
    congrArg idx.C (Fin.ext (by dsimp only [LetterCrossSetup.ring]; rw [cc.hg_eq]))
  have hax_eq : ∀ (i : Fin (3 * idx.n + 3)) (k : Fin (8 * idx.n)),
      lastIdxInMask (markListMask idx.S.graph.n (idx.C (su.ring i)).verts) (su.radX k).verts =
        su.cyc.ax i k := fun i k =>
    su.cyc.ax_eq (fun k' r => (su.hX_orth (su.ext.sel k')).2 r)
      (fun k' => (su.hX_orth (su.ext.sel k')).1.1.2.2.1) i k
  have hay_eq : ∀ (i : Fin (3 * idx.n + 3)) (k : Fin (8 * idx.n)),
      lastIdxInMask (markListMask idx.S.graph.n (idx.C (su.ring i)).verts) (su.radY k).verts =
        su.cyc.ay i k := fun i k =>
    su.cyc.ay_eq (fun k' r => (su.hY_orth (su.ext.sel k')).2 r)
      (fun k' => (su.hY_orth (su.ext.sel k')).1.1.2.2.1) i k
  have hW1p := su.pathW1_props; have hW2p := su.pathW2_props
  have hS1p := su.rail_props su.aS su.aS_inner.1 su.aS_inner.2
  have hS2p := su.rail_props su.bS su.bS_inner.1 su.bS_inner.2
  have htr_W1 := lcRun_traceA_congr (rfc := rfc) (letterCrossCropDet idx)
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))
    rfc.hM_A houterCells_eq hchA_lookup hW1p.1 (fun e he => hCA.2.2.2.2 e (hW1p.2.2.2.2.2.1 e he))
  have htr_W2 := lcRun_traceA_congr (rfc := rfc) (letterCrossCropDet idx)
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))
    rfc.hM_A houterCells_eq hchA_lookup hW2p.1 (fun e he => hCA.2.2.2.2 e (hW2p.2.2.2.2.2.1 e he))
  have htr_S1 := lcRun_traceR_congr (rfc := rfc) (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))
    rfc.hM_R hrectCells_eq hchR_lookup hS1p.1 (fun e he => hCR.2.2.2.2 e (hS1p.2.2.2.2.1 e he))
  have htr_S2 := lcRun_traceR_congr (rfc := rfc) (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))
    rfc.hM_R hrectCells_eq hchR_lookup (Path.reverse_isPathIn hS2p.1)
    (fun e he => hCR.2.2.2.2 e (hS2p.2.2.2.2.1 e (List.mem_reverse.mp he)))
  have hpW1 := lcRun_chord_piece_props chc.ch.W1 cycC.hW1 chc.hW1_m chc.ψ0 chc.hψ0_bdry
  have hpS1 := lcRun_chord_piece_props chc.ch.S1 cycC.hS1 chc.hS1_m chc.ψ1 chc.hψ1_bdry
  have hpW2 := lcRun_chord_piece_props chc.ch.W2 cycC.hW2 chc.hW2_m chc.ψ2 chc.hψ2_bdry
  have hpS2 := lcRun_chord_piece_props chc.ch.S2 cycC.hS2 chc.hS2_m chc.ψ3 chc.hψ3_bdry
  have hS_bounds :
      idx.cylEnc.length ≤ lcRunStageSize idx st ∧
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F ≤ lcRunStageSize idx st ∧
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F ≤ lcRunStageSize idx st ∧
      (Transaction.mk (letterCrossRectDet idx (letterCrossCropDet idx) st).rails_S).encode.length ≤
        lcRunStageSize idx st := by clear * - ; unfold lcRunStageSize; dsimp only; wr_omega
  have hRing4 := lcRun_ring4_of_fvar (rfc := rfc) (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))
    (letterCrossStage4 idx st)
    (lcRunStageSize idx st) chc.ch
    hS_bounds.2.1 hS_bounds.2.2.1 rfc.hM_A rfc.hM_R hOmG_lt hΩ_g_eq
    ⟨hBanks.2.2.2.2.1, hBanks.2.2.2.2.2.1, hBanks.2.2.2.1, hBanks.2.2.2.2.2.2.1⟩
    rc.hinR rc.hinL hfront.1 hfront.2.1 hspF.2.2.1 hspF.2.2.2
    cycC.hΩc cycC.hΛ chc.hW1_m chc.hS1_m chc.hW2_m chc.hS2_m
  have hPasteAndTab := lcRunSpherePasteWitness_and_chTab idx hn10 hs hc_room hK cc st sc rc rfc
    cycC chc hRing4.1
    ⟨rfc.hM_A.symm ▸ hpW1.2.2.2.2.2.2.1, rfc.hM_R.symm ▸ hpS1.2.2.2.2.2.2.1,
     rfc.hM_A.symm ▸ hpW2.2.2.2.2.2.2.1, rfc.hM_R.symm ▸ hpS2.2.2.2.2.2.2.1⟩
    hchA_lookup hchR_lookup
  have hlayers := lcRun_stage4_layers idx st
  have hChordsEx := lcRun_chordsEx_fvar (rfc := rfc) (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))
    (letterCrossStage4 idx st)
    (lcRunStageSize idx st) chc.ch hg_room hS_bounds.1
    rfc.hM_A rfc.hM_R hBanks.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hMR_val.2.2
    cycC.hfa rc.hf_rect cycC.hΩc cycC.hΛ cycC.hXb cycC.hYb houterCells_eq hrectCells_eq
    hradX_eq hradY_eq rc.hrails_S hfX_eq hfY_eq hring_eq hax_eq hay_eq
    htr_W1 htr_W2 htr_S1 htr_S2 cycC.hW1 cycC.hW2 cycC.hS1 cycC.hS2
    chc.hW1_m chc.hS1_m chc.hW2_m chc.hS2_m
    chc.ψ0 chc.hψ0_bdry chc.ψ1 chc.hψ1_bdry chc.ψ2 chc.hψ2_bdry chc.ψ3 chc.hψ3_bdry hRing4
  have hSphMap := lcRun_sphMap_fvar
    (letterCrossStage4 idx st) (letterCrossStage5 idx st)
    shC hlayers
  have hLevels := lcRun_levelOf_fvar (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))
    (letterCrossStage4 idx st) (letterCrossStage5 idx st)
    (lcRunSphChordTab idx st) (lcRunStageSize idx st) shC hg_room
    hS_bounds.1 hS_bounds.2.2.2 (fun k hk => ⟨(hRailsS.2 k hk).1, (hRailsS.2 k hk).2.2.2⟩)
    hradX_eq hradY_eq hbx_eq hby_eq hring_eq hax_eq hay_eq
    hfront.2.2.2.2.2.2.2.2.2.2.2 hlayers.1 hPasteAndTab.2.1 hPasteAndTab.2.2
  have hFacts4 : LcRunSphereFactsOf idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))
      (letterCrossStage4 idx st) (lcRunSphChordTab idx st) (lcRunStageSize idx st) :=
    ⟨hn10, hs, hr_pos, h2r_K, hg_room,
      ⟨hCylB.1, hCylB.2.1, hCylB.2.2.1, hCylB.2.2.2.1, hCylB.2.2.2.2.1,
       hCylB.2.2.2.2.2.1, hCylB.2.2.2.2.2.2.1, hCylB.2.2.2.2.2.2.2.1⟩,
      hRings, hRays, hSelAll, hRailsS, hOmG_lt, hB0_len, hMA_val, hMR_val,
      hOuterCells, hRectCells,
      hBanks, hChordsEx, (lcRun_stage4_eq idx st).symm ▸ hPasteAndTab.1, hSphMap, hLevels⟩
  exact hFacts4

end

end MinorDecomp
