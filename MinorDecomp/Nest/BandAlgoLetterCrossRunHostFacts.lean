/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDefs
import MinorDecomp.Nest.BandAlgoLetterCrossRunHostFactsAux
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereUnpack
import MinorDecomp.Nest.BandAlgoLetterCrossCertRect
import MinorDecomp.Nest.BandAlgoLetterCrossCertRefine
import MinorDecomp.Nest.BandAlgoLetterCrossCertCycles
import MinorDecomp.Nest.BandAlgoLetterCrossCertChords
import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereMap
import all MinorDecomp.Nest.BandAlgoLetterCrossCertSphere
import MinorDecomp.Nest.BandAlgoLetterHostCertCrossMap
import MinorDecomp.Nest.BandAlgoLetterCrossCertOut
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Pure Mathematical Facts Derivation (`BandAlgoLetterCrossRunHostFacts`)

Proves `lcRunHostFacts_of_pre`: derives `LcRunHostFacts idx st` (`BandAlgoLetterCrossRunHostDefs`)
from `Lemma107Pre wallBandStepD idx`, `idx.ℓ = .crosscap`, and `LcRunValidStrip idx st`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
  MinorDecomp.LetterHostCert MinorDecomp.CrossHostCert

/-! ## Main Pure Facts Derivation (`lcRunHostFacts_of_pre`) -/

attribute [local irreducible] lcPeelDet lcPasteNDet crosscapBandSkelDet
  letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet

public section

set_option maxHeartbeats 800000 in
/-- **Stage (e) pure facts derivation (`lcRunHostFacts_of_pre`):** from
`Lemma107Pre wallBandStepD idx`, `idx.ℓ = .crosscap`, and `LcRunValidStrip idx st`, proves every
pure precondition and linear size bound required by Stage (e) (`lcRunHost`). -/
theorem lcRunHostFacts_of_pre (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hpre : Lemma107Pre wallBandStepD idx) (hℓ : idx.ℓ = .crosscap)
    (hValid : LcRunValidStrip idx st) : LcRunHostFacts idx st := by
  obtain ⟨hn, hs, hc_room, hK, cc, hVal⟩ := hValid
  obtain ⟨sc⟩ := letterCrossStrip_cert idx hn hs hc_room hK cc st hVal
  obtain ⟨rc⟩ := letterCrossRect_cert idx hℓ hpre hn hs hc_room hK cc st hVal sc
  obtain ⟨rfc⟩ := letterCrossRefine_cert idx hℓ hpre hn hs hc_room hK cc st sc rc
  let cycC := letterCrossCycles_cert idx hn hs hc_room hK cc st sc rc rfc
  obtain ⟨chc⟩ := letterCrossChords_cert idx hn hs hc_room hK cc st sc rc rfc cycC
  obtain ⟨smap⟩ := letterCrossSphereMap_cert idx hn hs hc_room hK cc st sc rc rfc cycC chc
  obtain ⟨shd⟩ := letterCrossSphereHost_cert idx hn hs hc_room hK cc st sc rc rfc cycC chc smap
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  have hPasteUnp := letterCrossSphereDet_paste_unpack idx cr rc2 rf
  wr_set S := lcRunHostSize idx st
  have hS_pos : 1 ≤ S := by dsimp only [S, lcRunHostSize]; wr_omega
  -- Construct `I : LetterCrossHostInput` and `hm : LetterCrossHostMatch I cr rc2 rf sp`
  have hEnc := letterCrossEnclose_of_rail letterCrossRail idx.T idx.hR idx.arcChoice hn hs idx.hN
    hc_room _ _ _ _ _ rfc.toSetup chc.ch shd.X (shd.sph.transportIso shd.e) rfl
    (heq_of_eq shd.hfo) (heq_of_eq shd.hft) shd.hcells shd.hrefs shd.hD shd.hports
  let I := build_crossHostInput rfc.toSetup chc.ch shd.X (shd.sph.transportIso shd.e) rfl
    (heq_of_eq shd.hfo) (heq_of_eq shd.hft) shd.hcells shd.hrefs shd.hD shd.hports hEnc.2.1
  have hMaCells : cr.outerCells = rfc.toSetup.ext.rc.outerCells := by
    change cr.outerCells = sc.ext.rc.outerCells; rw [cc.houterCells_eq, sc.hrc]
  have hfsite : cr.outer_out = rfc.toSetup.ext.rc.outer_out.1 := by
    change cr.outer_out = sc.ext.rc.outer_out.1; rw [cc.houter_out_eq, sc.hrc]
  have hm : LetterCrossHostMatch I cr rc2 rf sp := {
    hMa := rfc.hM_A, hfa := cycC.hfa, hΩc := congrArg List.length cycC.hΩc
    hMaCells := hMaCells, hMaFaceAs := rfc.hfaceAs_A, hMaFaceBs := rfc.hfaceBs_A
    hfsite := hfsite, hMr := rfc.hM_R, hfr := rc.hf_rect, hΛ := congrArg List.length cycC.hΛ
    hMrCells := rc.hrectCells, hMrFaceAs := rfc.hfaceAs_R, hMrFaceBs := rfc.hfaceBs_R
    hW1 := chc.hW1_m, hW2 := chc.hW2_m, hS1 := chc.hS1_m, hS2 := chc.hS2_m
    hXb := cycC.hXb, hinX := rc.hinX, hinY := rc.hinY, hyR := rc.hyR, hy1 := rc.hy1
    hsM := shd.hM, hfOut := shd.hfOut
    hΓ := by rw [shd.hΓ_len]; exact shd.hΓ (BandSphere.top idx.n)
    hsCells := shd.hsphCells
    hsFaceAs := by
      refine List.ext_getElem (by rw [shd.hfaceAs_len]; simp) fun i hi1 hi2 => ?_
      have hi : i < shd.sph.cells.length := by rw [← shd.hfaceAs_len]; exact hi1
      have hg := shd.hfaceAs ⟨i, hi⟩
      rw [List.getD_eq_getElem _ _ hi1] at hg
      rw [List.getElem_map]
      have hfr : (List.finRange shd.sph.cells.length)[i]'(by simp [hi]) = ⟨i, hi⟩ :=
        List.getElem_finRange _
      rw [hfr]
      exact hg
  }
  -- Basic size bounds in terms of `S = lcRunHostSize idx st`
  have hS_pos : 1 ≤ S := by dsimp only [S, lcRunHostSize]; wr_omega
  have hMA_le : rf.M_A.F ≤ S := by dsimp only [S, lcRunHostSize, rf, rc2, cr]; wr_omega
  have hMR_le : rf.M_R.F ≤ S := by dsimp only [S, lcRunHostSize, rf, rc2, cr]; wr_omega
  have hInX_le : rc2.inX.length ≤ S := by dsimp only [S, lcRunHostSize, rc2, cr]; wr_omega
  have hInY_le : rc2.inY.length ≤ S := by dsimp only [S, lcRunHostSize, rc2, cr]; wr_omega
  have hInR_le : rc2.inR.length ≤ S := by dsimp only [S, lcRunHostSize, rc2, cr]; wr_omega
  have hInL_le : rc2.inL.length ≤ S := by dsimp only [S, lcRunHostSize, rc2, cr]; wr_omega
  have hOmG_le : cr.Ω_g.length ≤ S := by dsimp only [S, lcRunHostSize, cr]; wr_omega
  have hOutC_le : cr.outerCells.length ≤ S := by dsimp only [S, lcRunHostSize, cr]; wr_omega
  have hRectC_le : rc2.rectCells.length ≤ S := by dsimp only [S, lcRunHostSize, rc2, cr]; wr_omega
  have hOutFlat_le : (cr.outerCells.map Cell.ports).flatten.length +
      (cr.outerCells.map Cell.verts).flatten.length +
      (cr.outerCells.map Cell.edges).flatten.length ≤ S := by
    dsimp only [S, lcRunHostSize, cr]; wr_omega
  have hRectFlat_le : (rc2.rectCells.map Cell.ports).flatten.length +
      (rc2.rectCells.map Cell.verts).flatten.length +
      (rc2.rectCells.map Cell.edges).flatten.length ≤ S := by
    dsimp only [S, lcRunHostSize, rc2, cr]; wr_omega
  have hMaF : I.Ma.M.F = rf.M_A.F := congrArg (fun M : NodeMap => M.F) hm.hMa.symm
  have hMrF : I.Mr.M.F = rf.M_R.F := congrArg (fun M : NodeMap => M.F) hm.hMr.symm
  have hsMF : shd.sph.M.F = sp.A_sph.F := congrArg (fun M : NodeMap => M.F) hm.hsM.symm
  have hXb_eq : sp.Xb = [I.x1] ++ I.inX ++ [I.xR] := hm.hXb
  have hYb_cap_eq : [rc2.yR] ++ rc2.inY ++ [rc2.y1] = I.Yb := by
    rw [hm.hyR, hm.hinY, hm.hy1]; rfl
  have hXb_le : sp.Xb.length ≤ 3 * S := by rw [hXb_eq, ← hm.hinX]; simp; wr_omega
  have hYb_cap_le : ([rc2.yR] ++ rc2.inY ++ [rc2.y1]).length ≤ 3 * S := by simp; wr_omega
  have hOmC_le : sp.Ωc.length ≤ S := by
    have hfl : I.Ωa.length = I.Ma.M.faceLength I.fa := by
      have := congrArg List.length I.fa_labs
      simpa [NodeMap.faceLabs, Map.faceFlags] using this.symm
    have hle := surf_faceLength_le I.Ma.M.toMap I.fa
    have hOm : sp.Ωc.length = I.Ωa.length := hm.hΩc
    wr_omega
  have hLam_le : sp.Λ.length ≤ 8 * S := by
    rw [hm.hΛ, I.Ωr_eq]
    have hR : I.inR = rc2.inR := rc.hinR.symm
    have hL : I.inL = rc2.inL := rc.hinL.symm
    simp only [List.length_append, List.length_singleton, ← hm.hinX, ← hm.hinY, hR, hL]
    wr_omega
  have hW1_phi_le : sp.W1.Φ.length ≤ S := by
    have h1 := lcRunHost_letterChord_phi_len_le I.W1
    have h2 : sp.W1.Φ.length = I.W1.Φ.length := by rw [hm.hW1.1, List.length_map]
    wr_omega
  have hW2_phi_le : sp.W2.Φ.length ≤ S := by
    have h1 := lcRunHost_letterChord_phi_len_le I.W2
    have h2 : sp.W2.Φ.length = I.W2.Φ.length := by rw [hm.hW2.1, List.length_map]
    wr_omega
  have hS1_phi_le : sp.S1.Φ.length ≤ S := by
    have h1 := lcRunHost_letterChord_phi_len_le I.S1
    have h2 : sp.S1.Φ.length = I.S1.Φ.length := by rw [hm.hS1.1, List.length_map]
    wr_omega
  have hS2_phi_le : sp.S2.Φ.length ≤ S := by
    have h1 := lcRunHost_letterChord_phi_len_le I.S2
    have h2 : sp.S2.Φ.length = I.S2.Φ.length := by rw [hm.hS2.1, List.length_map]
    wr_omega
  have hW1_nds_le : sp.W1.nds.length ≤ 2 * S := by
    have h1 := lcRunHost_letterChord_phi_len_le I.W1
    rw [hm.hW1.2.1, I.W1.hlen]; wr_omega
  have hW2_nds_le : sp.W2.nds.length ≤ 2 * S := by
    have h1 := lcRunHost_letterChord_phi_len_le I.W2
    rw [hm.hW2.2.1, I.W2.hlen]; wr_omega
  have hS1_nds_le : sp.S1.nds.length ≤ 2 * S := by
    have h1 := lcRunHost_letterChord_phi_len_le I.S1
    rw [hm.hS1.2.1, I.S1.hlen]; wr_omega
  have hS2_nds_le : sp.S2.nds.length ≤ 2 * S := by
    have h1 := lcRunHost_letterChord_phi_len_le I.S2
    rw [hm.hS2.2.1, I.S2.hlen]; wr_omega
  have hYb_le : sp.Yb.length ≤ 3 * S := by
    have hinYL : rfc.toSetup.prep.rect.inY.length = rc2.inY.length := by
      have h1 : rc2.inY = rfc.toSetup.inY' := rc.hinY
      rw [h1]; simp [LetterCrossSetup.inY']
    rw [cycC.hYb]; simp [LetterCrossSetup.Yb, hinYL]; wr_omega
  have hinG1_le : sp.inG1.length ≤ S := by
    have h1 : sp.inG1 = I.G1 := cycC.hinG1
    have h2 := congrArg List.length I.Ωa_eq
    simp only [List.length_rotate, List.length_append, List.length_singleton, List.length_reverse] at h2
    rw [h1, ← hm.hΩc] at *; wr_omega
  have hinG2_le : sp.inG2.length ≤ S := by
    have h1 : sp.inG2 = I.G2 := cycC.hinG2
    have h2 := congrArg List.length I.Ωa_eq
    simp only [List.length_rotate, List.length_append, List.length_singleton, List.length_reverse] at h2
    rw [h1, ← hm.hΩc] at *; wr_omega
  have hW1_pF : sp.W1.piece.F ≤ S := by
    have hc : sp.W1.piece.F = chc.ch.W1.piece.F := by
      simpa using Fintype.card_congr chc.ψ0.toMapIso.equiv.symm
    have hle : chc.ch.W1.piece.F ≤ I.Ma.M.F :=
      lcRunHost_splitSide_F_le chc.ch.W1.hM chc.ch.W1.hχ chc.ch.W1.isCycle chc.ch.W1.side
    wr_omega
  have hS1_pF : sp.S1.piece.F ≤ S := by
    have hc : sp.S1.piece.F = chc.ch.S1.piece.F := by
      simpa using Fintype.card_congr chc.ψ1.toMapIso.equiv.symm
    have hle : chc.ch.S1.piece.F ≤ I.Mr.M.F :=
      lcRunHost_splitSide_F_le chc.ch.S1.hM chc.ch.S1.hχ chc.ch.S1.isCycle chc.ch.S1.side
    wr_omega
  have hW2_pF : sp.W2.piece.F ≤ S := by
    have hc : sp.W2.piece.F = chc.ch.W2.piece.F := by
      simpa using Fintype.card_congr chc.ψ2.toMapIso.equiv.symm
    have hle : chc.ch.W2.piece.F ≤ I.Ma.M.F :=
      lcRunHost_splitSide_F_le chc.ch.W2.hM chc.ch.W2.hχ chc.ch.W2.isCycle chc.ch.W2.side
    wr_omega
  have hS2_pF : sp.S2.piece.F ≤ S := by
    have hc : sp.S2.piece.F = chc.ch.S2.piece.F := by
      simpa using Fintype.card_congr chc.ψ3.toMapIso.equiv.symm
    have hle : chc.ch.S2.piece.F ≤ I.Mr.M.F :=
      lcRunHost_splitSide_F_le chc.ch.S2.hM chc.ch.S2.hχ chc.ch.S2.isCycle chc.ch.S2.side
    wr_omega
  rcases hPasteUnp with ⟨P1, l1, r1, P2, l2, r2, P3, l3, r3, A_sph, l4, r4,
    hP1, hP2, hP3, hP4, hAs, _, _, hSphC, _, _, _⟩
  have hSphF_le : sp.A_sph.F ≤ 250 * S := by
    rw [hAs]
    have h4 : A_sph.F ≤ P3.F + sp.S2.piece.F := by
      have h := congrArg (fun r => r.1.F) hP4
      rw [← h]; exact lcRunHost_pasteNDet_F_le _ _ _ _
    have h3 : P3.F ≤ P2.F + sp.W2.piece.F := by
      have h := congrArg (fun r => r.1.F) hP3
      rw [← h]; exact lcRunHost_pasteNDet_F_le _ _ _ _
    have h2 : P2.F ≤ P1.F + sp.S1.piece.F := by
      have h := congrArg (fun r => r.1.F) hP2
      rw [← h]; exact lcRunHost_pasteNDet_F_le _ _ _ _
    have h1 : P1.F ≤ 240 * S + sp.W1.piece.F := by
      have h := congrArg (fun r => r.1.F) hP1
      rw [← h]
      refine le_trans (lcRunHost_pasteNDet_F_le _ _ _ _) (Nat.add_le_add_right ?_ _)
      unfold letterRing4SkelDet
      rw [lcRun_mkBandSkelDet_F]
      have hs1 := lcRun_slice_length_le sp.Yb (min (sp.Yb.idxOf (sp.W1.nds.getD 0 0)) (sp.Yb.idxOf (sp.S1.nds.getLastD 0)) + 1) (sp.Yb.idxOf (sp.W1.nds.getD 0 0) + 1)
      have hs2 := lcRun_slice_length_le sp.Xb (sp.Xb.idxOf (sp.W1.nds.getLastD 0)) (max (sp.Xb.idxOf (sp.W1.nds.getLastD 0)) (sp.Xb.idxOf (sp.S2.nds.getLastD 0)))
      have hs3 := lcRun_slice_length_le sp.Xb (min (sp.Xb.idxOf (sp.W2.nds.getD 0 0)) (sp.Xb.idxOf (sp.S1.nds.getD 0 0)) + 1) (sp.Xb.idxOf (sp.S1.nds.getD 0 0) + 1)
      have hs4 := lcRun_slice_length_le sp.Yb (min (sp.Yb.idxOf (sp.W1.nds.getD 0 0)) (sp.Yb.idxOf (sp.S1.nds.getLastD 0)) + 1) (sp.Yb.idxOf (sp.S1.nds.getLastD 0) + 1)
      have hs5 := lcRun_slice_length_le sp.Xb (min (sp.Xb.idxOf (sp.W2.nds.getD 0 0)) (sp.Xb.idxOf (sp.S1.nds.getD 0 0)) + 1) (sp.Xb.idxOf (sp.W2.nds.getD 0 0) + 1)
      have hs6 := lcRun_slice_length_le sp.Yb (sp.Yb.idxOf (sp.W2.nds.getLastD 0)) (max (sp.Yb.idxOf (sp.W2.nds.getLastD 0)) (sp.Yb.idxOf (sp.S2.nds.getD 0 0)))
      have hs7 := lcRun_slice_length_le sp.Xb (sp.Xb.idxOf (sp.S2.nds.getLastD 0)) (max (sp.Xb.idxOf (sp.W1.nds.getLastD 0)) (sp.Xb.idxOf (sp.S2.nds.getLastD 0)))
      have hs8 := lcRun_slice_length_le sp.Yb (sp.Yb.idxOf (sp.S2.nds.getD 0 0)) (max (sp.Yb.idxOf (sp.W2.nds.getLastD 0)) (sp.Yb.idxOf (sp.S2.nds.getD 0 0)))
      have hs9 := lcRun_slice_length_le sp.Xb (max (sp.Xb.idxOf (sp.W1.nds.getLastD 0)) (sp.Xb.idxOf (sp.S2.nds.getLastD 0)) + 1) (sp.Xb.length - 1)
      have hs10 := lcRun_slice_length_le sp.Yb 1 (min (sp.Yb.idxOf (sp.W1.nds.getD 0 0)) (sp.Yb.idxOf (sp.S1.nds.getLastD 0)))
      have hs11 := lcRun_slice_length_le sp.Xb 1 (min (sp.Xb.idxOf (sp.W2.nds.getD 0 0)) (sp.Xb.idxOf (sp.S1.nds.getD 0 0)))
      have hs12 := lcRun_slice_length_le sp.Yb (max (sp.Yb.idxOf (sp.W2.nds.getLastD 0)) (sp.Yb.idxOf (sp.S2.nds.getD 0 0)) + 1) (sp.Yb.length - 1)
      have ht1 := lcRun_tail_dropLast_length_le sp.W1.nds
      have ht2 := lcRun_tail_dropLast_length_le sp.S1.nds
      have ht3 := lcRun_tail_dropLast_length_le sp.W2.nds
      have ht4 := lcRun_tail_dropLast_length_le sp.S2.nds
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, List.length_reverse]
      dsimp only [sp] at hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12
      dsimp only [sp] at ht1 ht2 ht3 ht4 hXb_le hYb_le hinG1_le hinG2_le
      dsimp only [sp] at hW1_nds_le hW2_nds_le hS1_nds_le hS2_nds_le
      change 48 + 4 * _ ≤ 240 * S
      wr_omega
    wr_omega
  have hSphCells_le : sp.sphCells.length ≤ 2 * S ∧
      (sp.sphCells.map Cell.ports).flatten.length +
      (sp.sphCells.map Cell.verts).flatten.length +
      (sp.sphCells.map Cell.edges).flatten.length ≤ 2 * S := by
    have hSphC' : sp.sphCells =
        (lhKeepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side
          (fun z => l4 (l3 (l2 (r1 (sp.W1.otn.getD z 0))))) rf.chordA ++
        lhKeepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side
          (fun z => l4 (l3 (r2 (sp.S1.otn.getD z 0)))) rf.chordR ++
        lhKeepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side
          (fun z => l4 (r3 (sp.W2.otn.getD z 0))) rf.chordA ++
        lhKeepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side
          (fun z => r4 (sp.S2.otn.getD z 0)) rf.chordR).map (·.1) := hSphC
    rw [hSphC']
    have h0 := lcRunHost_lhKeepFrom_size_le cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side
      (fun z => l4 (l3 (l2 (r1 (sp.W1.otn.getD z 0))))) rf.chordA
    have h1 := lcRunHost_lhKeepFrom_size_le rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side
      (fun z => l4 (l3 (r2 (sp.S1.otn.getD z 0)))) rf.chordR
    have h2 := lcRunHost_lhKeepFrom_size_le cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side
      (fun z => l4 (r3 (sp.W2.otn.getD z 0))) rf.chordA
    have h3 := lcRunHost_lhKeepFrom_size_le rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side
      (fun z => r4 (sp.S2.otn.getD z 0)) rf.chordR
    have hBothC : cr.outerCells.length + rc2.rectCells.length ≤ S := by
      dsimp only [S, lcRunHostSize, rc2, cr]; wr_omega
    have hBothFlat :
        (cr.outerCells.map Cell.ports).flatten.length +
        (cr.outerCells.map Cell.verts).flatten.length +
        (cr.outerCells.map Cell.edges).flatten.length +
        (rc2.rectCells.map Cell.ports).flatten.length +
        (rc2.rectCells.map Cell.verts).flatten.length +
        (rc2.rectCells.map Cell.edges).flatten.length ≤ S := by
      dsimp only [S, lcRunHostSize, rc2, cr]; wr_omega
    simp only [List.map_append, List.flatten_append, List.length_append, List.length_map]
    constructor <;> wr_omega
  -- Helper lemmas for `nds` endpoints
  have hW1S : sp.W1.nds.getD 0 0 = I.W1.startLab := by
    rw [hm.hW1.2.1]; unfold LetterChord.startLab
    rw [List.getD_eq_getElem _ _ (by have := I.W1.hlen; wr_omega), I.W1.hfirst]
  have hW1E : sp.W1.nds.getLastD 0 = I.W1.endLab := by
    rw [hm.hW1.2.1]; unfold LetterChord.endLab
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, I.W1.hlen,
      show I.W1.Φ.length + 1 - 1 = I.W1.Φ.length by wr_omega,
      List.getElem?_eq_getElem (by rw [I.W1.hlen]; wr_omega), Option.getD_some, I.W1.hlast]
  have hW2S : sp.W2.nds.getD 0 0 = I.W2.startLab := by
    rw [hm.hW2.2.1]; unfold LetterChord.startLab
    rw [List.getD_eq_getElem _ _ (by have := I.W2.hlen; wr_omega), I.W2.hfirst]
  have hW2E : sp.W2.nds.getLastD 0 = I.W2.endLab := by
    rw [hm.hW2.2.1]; unfold LetterChord.endLab
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, I.W2.hlen,
      show I.W2.Φ.length + 1 - 1 = I.W2.Φ.length by wr_omega,
      List.getElem?_eq_getElem (by rw [I.W2.hlen]; wr_omega), Option.getD_some, I.W2.hlast]
  have hS1S : sp.S1.nds.getD 0 0 = I.S1.startLab := by
    rw [hm.hS1.2.1]; unfold LetterChord.startLab
    rw [List.getD_eq_getElem _ _ (by have := I.S1.hlen; wr_omega), I.S1.hfirst]
  have hS1E : sp.S1.nds.getLastD 0 = I.S1.endLab := by
    rw [hm.hS1.2.1]; unfold LetterChord.endLab
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, I.S1.hlen,
      show I.S1.Φ.length + 1 - 1 = I.S1.Φ.length by wr_omega,
      List.getElem?_eq_getElem (by rw [I.S1.hlen]; wr_omega), Option.getD_some, I.S1.hlast]
  have hS2S : sp.S2.nds.getD 0 0 = I.S2.startLab := by
    rw [hm.hS2.2.1]; unfold LetterChord.startLab
    rw [List.getD_eq_getElem _ _ (by have := I.S2.hlen; wr_omega), I.S2.hfirst]
  have hS2E : sp.S2.nds.getLastD 0 = I.S2.endLab := by
    rw [hm.hS2.2.1]; unfold LetterChord.endLab
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, I.S2.hlen,
      show I.S2.Φ.length + 1 - 1 = I.S2.Φ.length by wr_omega,
      List.getElem?_eq_getElem (by rw [I.S2.hlen]; wr_omega), Option.getD_some, I.S2.hlast]
  -- Host lists match `I`'s corners and sides
  have hcs_eq : ∀ cap, lcCrossHostCorners (lcRunHostListsIn idx st cap) = [I.c0, I.c1, I.c2, I.c3] := by
    intro cap
    unfold lcCrossHostCorners lcRunHostListsIn
    dsimp only
    rw [hW1S, hW1E, hW2S, hW2E, hS1S, hS1E, hS2S, hS2E, hm.hinX, hm.hinY]
    rw [List.getD_eq_getElem _ _ I.iX0_lt, List.getD_eq_getElem _ _ I.iX1_lt,
      List.getD_eq_getElem _ _ I.iY1_lt, List.getD_eq_getElem _ _ I.iY0_lt]
    rfl
  have hes_eq : ∀ cap, lcCrossHostEdgeLists (lcRunHostListsIn idx st cap) =
      [I.sX, I.sG1, I.sY, I.sG2, I.sR, I.sL] := by
    intro cap
    unfold lcCrossHostEdgeLists lcRunHostListsIn
    dsimp only
    rw [hW1S, hW1E, hW2S, hW2E, hS1S, hS1E, hS2S, hS2E, hYb_cap_eq, hm.hinX, hm.hinY, hm.hXb,
      hm.hW1.2.1, hm.hW2.2.1, hm.hS1.2.1, hm.hS2.2.1]
    rw [List.getD_eq_getElem _ _ I.iX0_lt, List.getD_eq_getElem _ _ I.iX1_lt,
      List.getD_eq_getElem _ _ I.iY1_lt, List.getD_eq_getElem _ _ I.iY0_lt]
    rfl
  have hB_eq : lcRunHostB idx st = skel I := by
    unfold lcRunHostB skel crosscapBandSkelDet
    simp only [hcs_eq, hes_eq]
  -- Edges flatten length and `B_host.F`
  have hes_flat_le : (lcCrossHostEdgeLists (lcRunHostListsIn idx st (40 * S))).flatten.length + 1 ≤ 40 * S := by
    rw [hes_eq]
    have hXbL : I.Xb.length ≤ 3 * S := by rw [← hm.hXb]; exact hXb_le
    have hYbL : I.Yb.length ≤ 3 * S := by rw [← hYb_cap_eq]; exact hYb_cap_le
    have hW1L : I.W1.nds.length ≤ 2 * S := by rw [← hm.hW1.2.1]; exact hW1_nds_le
    have hW2L : I.W2.nds.length ≤ 2 * S := by rw [← hm.hW2.2.1]; exact hW2_nds_le
    have hS1L : I.S1.nds.length ≤ 2 * S := by rw [← hm.hS1.2.1]; exact hS1_nds_le
    have hS2L : I.S2.nds.length ≤ 2 * S := by rw [← hm.hS2.2.1]; exact hS2_nds_le
    have hXlen : I.sX.length ≤ I.Xb.length := by
      unfold LetterCrossHostInput.sX LetterCrossHostInput.Xb; simp; wr_omega
    have hYlen : I.sY.length ≤ I.Yb.length := by
      unfold LetterCrossHostInput.sY LetterCrossHostInput.Yb; simp; wr_omega
    have hseg : ∀ b u v, (letterSeg b u v).length ≤ b.length := lcRunHost_bankSeg_length_le
    have hG1 : I.sG1.length ≤ I.Xb.length + I.W1.nds.length + I.Yb.length := by
      unfold LetterCrossHostInput.sG1
      have a := hseg I.Xb I.c1 I.W1.endLab
      have b := hseg I.Yb I.W1.startLab I.c2
      simp only [List.length_tail, List.length_append, List.length_dropLast, List.length_reverse]
      wr_omega
    have hG2 : I.sG2.length ≤ I.Yb.length + I.W2.nds.length + I.Xb.length := by
      unfold LetterCrossHostInput.sG2
      have a := hseg I.Yb I.c3 I.W2.endLab
      have b := hseg I.Xb I.W2.startLab I.c0
      simp only [List.length_tail, List.length_append, List.length_dropLast, List.length_reverse]
      wr_omega
    have hR : I.sR.length ≤ I.Xb.length + I.S2.nds.length + I.Yb.length := by
      unfold LetterCrossHostInput.sR
      have a := hseg I.Xb I.c1 I.S2.endLab
      have b := hseg I.Yb I.S2.startLab I.c3
      simp only [List.length_tail, List.length_append, List.length_dropLast, List.length_reverse]
      wr_omega
    have hL : I.sL.length ≤ I.Yb.length + I.S1.nds.length + I.Xb.length := by
      unfold LetterCrossHostInput.sL
      have a := hseg I.Yb I.c2 I.S1.endLab
      have b := hseg I.Xb I.S1.startLab I.c0
      simp only [List.length_tail, List.length_append, List.length_dropLast, List.length_reverse]
      wr_omega
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
    wr_omega
  have hB_F_le : (lcRunHostB idx st).F ≤ 184 * S := by
    unfold lcRunHostB
    rw [lcRun_mkBandSkelDet_F]
    have hflat_eq : (lcCrossHostEdgeLists (lcRunHostListsIn idx st 0)).flatten.length =
        (lcCrossHostEdgeLists (lcRunHostListsIn idx st (40 * S))).flatten.length := by
      rw [hes_eq 0, hes_eq (40 * S)]
    rw [hflat_eq]
    change 24 + 4 * _ ≤ 184 * S
    wr_omega
  -- Vertex `< G.n` for host corners & edges
  have hNode_lt : ∀ v, (I.Ma.M.IsNode v ∨ I.Mr.M.IsNode v) → v < idx.S.graph.n := by
    rintro v (h | h)
    · exact I.Ma.nodes_lt v h
    · exact I.Mr.nodes_lt v h
  have hXb_lt : ∀ v ∈ I.Xb, v < idx.S.graph.n := fun v hv => by
    apply hNode_lt v (Or.inr _)
    have hv' : v ∈ I.Ωr := by
      rw [I.Ωr_eq]; simp [LetterCrossHostInput.Xb] at hv ⊢; tauto
    have hmem : some v ∈ I.Mr.M.faceLabs I.fr := by rw [I.fr_labs]; exact List.mem_map.mpr ⟨v, hv', rfl⟩
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem
    exact ⟨z, hz⟩
  have hYb_lt : ∀ v ∈ I.Yb, v < idx.S.graph.n := fun v hv => by
    apply hNode_lt v (Or.inr _)
    have hv' : v ∈ I.Ωr := by
      rw [I.Ωr_eq]; simp [LetterCrossHostInput.Yb] at hv ⊢; tauto
    have hmem : some v ∈ I.Mr.M.faceLabs I.fr := by rw [I.fr_labs]; exact List.mem_map.mpr ⟨v, hv', rfl⟩
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem
    exact ⟨z, hz⟩
  have hW_lt : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (W : LetterChord M f Ω),
      (∀ v, M.IsNode v → v < idx.S.graph.n) → ∀ v ∈ W.nds, v < idx.S.graph.n := fun W hM v hv =>
    hM v (lcRunHost_letterChord_nds_isNode W v hv)
  -- Three peels equal `peelA I`, `peelR I`, `peelN shd.sph`
  have hfa_lt : sp.fa < rf.M_A.F := by rw [hm.hMa, hm.hfa]; exact I.fa.2
  have hfr_lt : rc2.f_rect < rf.M_R.F := by rw [hm.hMr, hm.hfr]; exact I.fr.2
  have hft_lt : sp.fOut < sp.A_sph.F := by rw [hm.hsM, hm.hfOut]; exact shd.sph.fOut.2
  have htcA_eq : lcRunHostTcA idx st hfa_lt =
      (I.farA.C.map fun z => ⟨z.1, hm.hMa.symm ▸ z.2⟩, ⟨I.farA.side.1, hm.hMa.symm ▸ I.farA.side.2⟩) := by
    have h1 := lcTwoChordCycleDet_eq I.farA
    unfold lcRunHostTcA
    dsimp only
    have htr : ∀ (M1 M2 : NodeMap) (hM : M1 = M2) (f1 : Fin M1.F) (f2 : Fin M2.F) (hf : f1.1 = f2.1)
        (l1 l2 : ℕ) (hl : l1 = l2) (a b c d : ℕ) (p1 p2 : List ℕ),
        lcTwoChordCycleDet M1 f1 l1 a b c d p1 p2 =
          ((lcTwoChordCycleDet M2 f2 l2 a b c d p1 p2).1.map fun z => ⟨z.1, hM.symm ▸ z.2⟩,
           ⟨(lcTwoChordCycleDet M2 f2 l2 a b c d p1 p2).2.1, hM.symm ▸ (lcTwoChordCycleDet M2 f2 l2 a b c d p1 p2).2.2⟩) := by
      rintro M1 _ rfl ⟨f1, h1⟩ ⟨f2, h2⟩ rfl l1 _ rfl a b c d p1 p2; simp
    rw [htr rf.M_A I.Ma.M hm.hMa ⟨sp.fa, hfa_lt⟩ I.fa hm.hfa sp.Ωc.length I.Ωa.length hm.hΩc,
      hm.hW1.1, hm.hW1.2.2.1, hm.hW1.2.2.2, hm.hW2.1, hm.hW2.2.2.1, hm.hW2.2.2.2, h1]
  have hfarA_eq : lcRunHostFarA idx st = peelA I := by
    unfold lcRunHostFarA
    dsimp only
    rw [hm.hMa, hm.hfa, dite_eq_left I.fa.2, Fin.eta, hm.hΩc,
      hm.hW1.1, hm.hW1.2.2.1, hm.hW1.2.2.2, hm.hW2.1, hm.hW2.2.2.1, hm.hW2.2.2.2,
      lcTwoChordCycleDet_eq I.farA]
  have hfarR_eq : lcRunHostFarR idx st = peelR I := by
    unfold lcRunHostFarR
    dsimp only
    rw [hm.hMr, hm.hfr, dite_eq_left I.fr.2, Fin.eta, hm.hΛ,
      hm.hS1.1, hm.hS1.2.2.1, hm.hS1.2.2.2, hm.hS2.1, hm.hS2.2.2.1, hm.hS2.2.2.2,
      lcTwoChordCycleDet_eq I.farR]
  have hnear_eq : lcRunHostNear idx st = peelN shd.sph := by
    unfold lcRunHostNear
    dsimp only
    rw [hm.hsM, hm.hfOut, dite_eq_left shd.sph.fOut.2, Fin.eta, hm.hΓ, lcFlagsFin_map_val]
  obtain ⟨hRingV, hOutLt, hHoleLt, hBdryA_lt, hBdryR_lt, hfOutN_lt, hBdryN_lt⟩ :=
    lcRunHost_pasteRing_valid I
  have hXFlags_eq : lcRunHostXFlags idx st =
      (lhcRot (peelA I) (letterSeg I.Xb I.W2.startLab I.c0).length,
       lhcRot (peelR I) (letterSeg I.Xb I.S1.startLab I.c0).length,
       flagN I) := by
    unfold lcRunHostXFlags
    dsimp only
    rw [hcs_eq, hes_eq, hfarA_eq, hfarR_eq, hnear_eq, hm.hXb, hW2S, hS1S, hm.hfOut]
    rfl
  have hPcs_eq : lcRunHostPcs idx st =
      [(0, (peelA I).1, lhcRot (peelA I) (letterSeg I.Xb I.W2.startLab I.c0).length),
       (2, (peelR I).1, lhcRot (peelR I) (letterSeg I.Xb I.S1.startLab I.c0).length),
       (16, (peelN shd.sph).1, flagN I)] := by
    unfold lcRunHostPcs
    rw [hXFlags_eq, hfarA_eq, hfarR_eq, hnear_eq]
  have hRes_eq : letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st) =
      ((st3 I).1, (st3 I).2.1 ∘ (st2 I).2.1 ∘ (st1 I).2.1,
       [(st3 I).2.1 ∘ (st2 I).2.1 ∘ (st1 I).2.2, (st3 I).2.1 ∘ (st2 I).2.2, (st3 I).2.2]) := by
    rw [hB_eq, hPcs_eq]
    exact lcRunHost_letterPasteRingDet_three (skel I) (peelA I).1 (peelR I).1 (peelN shd.sph).1 _ _ _ _ _ _
  -- `Γ_top` length bound
  have hΓtop_eq : sp.Γ.getD (3 * idx.n + 1) [] = (shd.sph.Γ (BandSphere.top idx.n)).map Fin.val :=
    shd.hΓ (BandSphere.top idx.n)
  have hΓtop_le : (sp.Γ.getD (3 * idx.n + 1) []).length ≤ 250 * S := by
    rw [hΓtop_eq, List.length_map]
    have h1 := lcRunHost_isCycle_length_le (shd.sph.Γ_cyc (BandSphere.top idx.n))
    wr_omega
  -- `restCells` encode length and `H.encode` length
  have hRestEnc_le : ((lcRunHostRestCells idx st).flatMap Cell.encode).length ≤ 20 * S := by
    unfold lcRunHostRestCells
    dsimp only
    simp only [List.flatMap_append, List.length_append]
    have h1 := lcRunHost_lhFarCells_encode_len_le sp.sphCells sp.sphFaceAs sp.sphFaceAs
      (lcRunHostNear idx st).2.1 (lcRunHostNear idx st).2.2.1
      ((letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).2.2.getD 2 id)
    have h2 := lcRunHost_lhFarCells_encode_len_le cr.outerCells rf.faceAs_A rf.faceBs_A
      (lcRunHostFarA idx st).2.1 (lcRunHostFarA idx st).2.2.1
      ((letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).2.2.getD 0 id)
    have h3 := lcRunHost_lhFarCells_encode_len_le rc2.rectCells rf.faceAs_R rf.faceBs_R
      (lcRunHostFarR idx st).2.1 (lcRunHostFarR idx st).2.2.1
      ((letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).2.2.getD 1 id)
    dsimp only [sp, rf, rc2, cr] at h1 h2 h3 hSphCells_le hOutC_le hRectC_le hOutFlat_le hRectFlat_le ⊢
    wr_omega
  have hH_eq_lh : (letterCrossHostDet cr rc2 rf sp).H =
      (lhHostRend (letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).1
        (((letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).2.2.getD 0 id)
          ((lcRunHostFarA idx st).2.2.1.getD cr.outer_out 0))
        ⟨lcRunHostTopNodes idx st, lcRunHostTopNodes idx st, [],
          ((letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).2.2.getD 2 id)
            (lcRunHostNear idx st).2.2.2⟩
        (lcRunHostRestCells idx st)).H := by
    rw [letterCrossHostDet_H I hm]
    unfold hostC lhHostRend lcRunHostRestCells lcRunHostTopNodes lcRunHostTopNodesOf
    dsimp only
    rw [hRes_eq, hfarA_eq, hfarR_eq, hnear_eq]
    dsimp only [List.getD_cons_zero, List.getD_cons_succ, Function.comp_apply]
    have hspM : (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).A_sph = shd.sph.M := hm.hsM
    have hspC : (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).sphCells = shd.sph.cells := hm.hsCells
    have hspFA : (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).sphFaceAs =
        (List.finRange shd.sph.cells.length).map fun k => (shd.sph.refs k).faceA.1 := hm.hsFaceAs
    have hcrF : (letterCrossCropDet idx).outer_out = I.fsite.1 := hm.hfsite
    have hcrC : (letterCrossCropDet idx).outerCells = I.Ma.cells := hm.hMaCells
    have hrfFA : (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceAs_A =
        (List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceA.1 := hm.hMaFaceAs
    have hrfFB : (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceBs_A =
        (List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceB.1 := hm.hMaFaceBs
    have hrcC : (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells = I.Mr.cells := hm.hMrCells
    have hrfFR : (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceAs_R =
        (List.finRange I.Mr.cells.length).map fun k => (I.Mr.refs k).faceA.1 := hm.hMrFaceAs
    have hrfFBR : (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceBs_R =
        (List.finRange I.Mr.cells.length).map fun k => (I.Mr.refs k).faceB.1 := hm.hMrFaceBs
    have hΓt : (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Γ.getD (3 * idx.n + 1) [] =
        (shd.sph.Γ (BandSphere.top idx.n)).map Fin.val := hΓtop_eq
    rw [hcrF, hspM, hΓt, topNodes_eq, hspC, hspFA, hcrC, hrfFA, hrfFB,
      hrcC, hrfFR, hrfFBR]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Function.comp_apply]
    congr 2
    simp only [lhFarCells, or_self, ite_self, List.append_assoc]
    rfl
  have hH_enc_le : (letterCrossHostDet cr rc2 rf sp).H.encode.length ≤ 2300 * S := by
    rw [hH_eq_lh]
    simp only [lhHostRend, Rendition.encode, List.length_append, List.length_cons, List.length_nil,
      List.flatMap_cons, lcRunHost_cell_encode_len_eq]
    have hF3 : (letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).1.F ≤
        (lcRunHostB idx st).F + (lcRunHostFarA idx st).1.F + (lcRunHostFarR idx st).1.F +
        (lcRunHostNear idx st).1.F := by
      have h3eq := lcRunHost_letterPasteRingDet_three (lcRunHostB idx st)
        (lcRunHostFarA idx st).1 (lcRunHostFarR idx st).1 (lcRunHostNear idx st).1
        0 (lcRunHostXFlags idx st).1 2 (lcRunHostXFlags idx st).2.1 16 (lcRunHostXFlags idx st).2.2
      change letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st) = _ at h3eq
      rw [h3eq]
      dsimp only
      have h1 := lcRunHost_pasteNDet_F_le (lcRunHostB idx st) (lcRunHostFarA idx st).1 0 (lcRunHostXFlags idx st).1
      have h2 := lcRunHost_pasteNDet_F_le
        (lcPasteNDet (lcRunHostB idx st) (lcRunHostFarA idx st).1 0 (lcRunHostXFlags idx st).1).1
        (lcRunHostFarR idx st).1
        ((lcPasteNDet (lcRunHostB idx st) (lcRunHostFarA idx st).1 0 (lcRunHostXFlags idx st).1).2.1 2)
        (lcRunHostXFlags idx st).2.1
      have h3 := lcRunHost_pasteNDet_F_le
        (lcPasteNDet (lcPasteNDet (lcRunHostB idx st) (lcRunHostFarA idx st).1 0 (lcRunHostXFlags idx st).1).1
          (lcRunHostFarR idx st).1
          ((lcPasteNDet (lcRunHostB idx st) (lcRunHostFarA idx st).1 0 (lcRunHostXFlags idx st).1).2.1 2)
          (lcRunHostXFlags idx st).2.1).1
        (lcRunHostNear idx st).1
        ((lcPasteNDet (lcPasteNDet (lcRunHostB idx st) (lcRunHostFarA idx st).1 0 (lcRunHostXFlags idx st).1).1
          (lcRunHostFarR idx st).1
          ((lcPasteNDet (lcRunHostB idx st) (lcRunHostFarA idx st).1 0 (lcRunHostXFlags idx st).1).2.1 2)
          (lcRunHostXFlags idx st).2.1).2.1
          ((lcPasteNDet (lcRunHostB idx st) (lcRunHostFarA idx st).1 0 (lcRunHostXFlags idx st).1).2.1 16))
        (lcRunHostXFlags idx st).2.2
      exact le_trans h3 (Nat.add_le_add_right (le_trans h2 (Nat.add_le_add_right h1 _)) _)
    have hmapL : (letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).1.encode.length =
        1 + 4 * (letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).1.F := by
      simp [NodeMap.encode, Map.encode]; wr_omega
    have htopL : (lcRunHostTopNodes idx st).length = (sp.Γ.getD (3 * idx.n + 1) []).length := by
      unfold lcRunHostTopNodes lcRunHostTopNodesOf
      rw [List.length_map, hm.hsM, hΓtop_eq, lcFlagsFin_map_val, List.length_map]
    have hA_F : (lcRunHostFarA idx st).1.F ≤ rf.M_A.F := by
      unfold lcRunHostFarA; dsimp only; rw [dite_eq_left hfa_lt]; exact lcRunHost_peelDet_F_le
    have hR_F : (lcRunHostFarR idx st).1.F ≤ rf.M_R.F := by
      unfold lcRunHostFarR; dsimp only; rw [dite_eq_left hfr_lt]; exact lcRunHost_peelDet_F_le
    have hN_F : (lcRunHostNear idx st).1.F ≤ sp.A_sph.F := by
      unfold lcRunHostNear; dsimp only; rw [dite_eq_left hft_lt]; exact lcRunHost_peelDet_F_le
    wr_omega
  -- Assemble `LcRunHostFacts`
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [lcRunHostListsIn]
    have hc0_eq : rc2.inX.getD (max (rc2.inX.idxOf (sp.W2.nds.getD 0 0))
        (rc2.inX.idxOf (sp.S1.nds.getD 0 0))) 0 = I.c0 := by
      rw [hW2S, hS1S, hm.hinX, List.getD_eq_getElem _ _ I.iX0_lt]; rfl
    have hc1_eq : rc2.inX.getD (min (rc2.inX.idxOf (sp.W1.nds.getLastD 0))
        (rc2.inX.idxOf (sp.S2.nds.getLastD 0))) 0 = I.c1 := by
      rw [hW1E, hS2E, hm.hinX, List.getD_eq_getElem _ _ I.iX1_lt]; rfl
    have hc2_eq : rc2.inY.getD (min (rc2.inY.idxOf (sp.W1.nds.getD 0 0))
        (rc2.inY.idxOf (sp.S1.nds.getLastD 0))) 0 = I.c2 := by
      rw [hW1S, hS1E, hm.hinY, List.getD_eq_getElem _ _ I.iY1_lt]; rfl
    have hc3_eq : rc2.inY.getD (max (rc2.inY.idxOf (sp.W2.nds.getLastD 0))
        (rc2.inY.idxOf (sp.S2.nds.getD 0 0))) 0 = I.c3 := by
      rw [hW2E, hS2S, hm.hinY, List.getD_eq_getElem _ _ I.iY0_lt]; rfl
    refine ⟨by rw [hm.hW1.2.1, I.W1.hlen]; wr_omega, by rw [hm.hW2.2.1, I.W2.hlen]; wr_omega,
      by rw [hm.hS1.2.1, I.S1.hlen]; wr_omega, by rw [hm.hS2.2.1, I.S2.hlen]; wr_omega,
      by rw [hW2S, hS1S, hm.hinX]; exact I.iX0_lt,
      by rw [hW1E, hS2E, hm.hinX]; exact I.iX1_lt,
      by rw [hW2E, hS2S, hm.hinY]; exact I.iY0_lt,
      by rw [hW1S, hS1E, hm.hinY]; exact I.iY1_lt,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hes_flat_le, ?_, ?_, hB_F_le⟩
    · apply List.idxOf_lt_length_of_mem; rw [hc0_eq, hm.hXb]; simp [LetterCrossHostInput.Xb, I.c0_mem_inX]
    · apply List.idxOf_lt_length_of_mem; rw [hc1_eq, hm.hXb]; simp [LetterCrossHostInput.Xb, I.c1_mem_inX]
    · apply List.idxOf_lt_length_of_mem; rw [hW1E, hm.hXb]; simp [LetterCrossHostInput.Xb, I.W1_ends.2]
    · apply List.idxOf_lt_length_of_mem; rw [hW2S, hm.hXb]; simp [LetterCrossHostInput.Xb, I.W2_ends.1]
    · apply List.idxOf_lt_length_of_mem; rw [hS1S, hm.hXb]; simp [LetterCrossHostInput.Xb, I.S1_ends.1]
    · apply List.idxOf_lt_length_of_mem; rw [hS2E, hm.hXb]; simp [LetterCrossHostInput.Xb, I.S2_ends.2]
    · apply List.idxOf_lt_length_of_mem; rw [hc2_eq, hYb_cap_eq]; simp [LetterCrossHostInput.Yb, I.c2_mem_inY]
    · apply List.idxOf_lt_length_of_mem; rw [hc3_eq, hYb_cap_eq]; simp [LetterCrossHostInput.Yb, I.c3_mem_inY]
    · apply List.idxOf_lt_length_of_mem; rw [hW1S, hYb_cap_eq]; simp [LetterCrossHostInput.Yb, I.W1_ends.1]
    · apply List.idxOf_lt_length_of_mem; rw [hW2E, hYb_cap_eq]; simp [LetterCrossHostInput.Yb, I.W2_ends.2]
    · apply List.idxOf_lt_length_of_mem; rw [hS1E, hYb_cap_eq]; simp [LetterCrossHostInput.Yb, I.S1_ends.2]
    · apply List.idxOf_lt_length_of_mem; rw [hS2S, hYb_cap_eq]; simp [LetterCrossHostInput.Yb, I.S2_ends.1]
    · intro c hc
      change c ∈ lcCrossHostCorners (lcRunHostListsIn idx st (40 * S)) at hc
      rw [hcs_eq] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact hXb_lt _ (by simp [LetterCrossHostInput.Xb, I.c0_mem_inX])
      · exact hXb_lt _ (by simp [LetterCrossHostInput.Xb, I.c1_mem_inX])
      · exact hYb_lt _ (by simp [LetterCrossHostInput.Yb, I.c2_mem_inY])
      · exact hYb_lt _ (by simp [LetterCrossHostInput.Yb, I.c3_mem_inY])
    · intro u hu
      change u ∈ (lcCrossHostEdgeLists (lcRunHostListsIn idx st (40 * S))).flatten at hu
      rw [hes_eq] at hu
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hu
      rcases hu with h | h | h | h | h | h
      · unfold LetterCrossHostInput.sX at h
        exact hXb_lt u (by simp [LetterCrossHostInput.Xb,
          List.mem_of_mem_drop (List.mem_of_mem_take h)])
      · unfold LetterCrossHostInput.sG1 at h
        rcases lcRunHost_hostSide_tail_mem h with h1 | h2 | h3
        · exact hXb_lt _ h1
        · exact hW_lt I.W1 (fun v hv => hNode_lt v (Or.inl hv)) _ h2
        · exact hYb_lt _ h3
      · unfold LetterCrossHostInput.sY at h
        exact hYb_lt u (by simp [LetterCrossHostInput.Yb,
          List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp h))])
      · unfold LetterCrossHostInput.sG2 at h
        rcases lcRunHost_hostSide_tail_mem h with h1 | h2 | h3
        · exact hYb_lt _ h1
        · exact hW_lt I.W2 (fun v hv => hNode_lt v (Or.inl hv)) _ h2
        · exact hXb_lt _ h3
      · unfold LetterCrossHostInput.sR at h
        rcases lcRunHost_hostSide_tail_mem h with h1 | h2 | h3
        · exact hXb_lt _ h1
        · exact hW_lt I.S2 (fun v hv => hNode_lt v (Or.inr hv)) _ h2
        · exact hYb_lt _ h3
      · unfold LetterCrossHostInput.sL at h
        rcases lcRunHost_hostSide_tail_mem h with h1 | h2 | h3
        · exact hYb_lt _ h1
        · exact hW_lt I.S1 (fun v hv => hNode_lt v (Or.inr hv)) _ h2
        · exact hXb_lt _ h3
  · refine ⟨hfa_lt, hm.hMa ▸ I.farA.hM, hm.hMa ▸ I.farA.hχ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm.hΩc]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) I.W1.hi₁
    · rw [hm.hΩc, hm.hW1.2.2.1]; exact I.W1.hi₁
    · rw [hm.hΩc, hm.hW1.2.2.2]; exact I.W1.hi₂
    · rw [hm.hΩc, hm.hW2.2.2.1]; exact I.W2.hi₁
    · rw [hm.hΩc, hm.hW2.2.2.2]; exact I.W2.hi₂
    · intro z hz; rw [hm.hW1.1, List.mem_map] at hz; rcases hz with ⟨x, _, rfl⟩; rw [hm.hMa]; exact x.2
    · intro z hz; rw [hm.hW2.1, List.mem_map] at hz; rcases hz with ⟨x, _, rfl⟩; rw [hm.hMa]; exact x.2
    · rw [htcA_eq]; exact lcRunHost_isCycle_cast hm.hMa I.farA.isCycle
    · unfold lcRunHostTcA lcTwoChordCycleDet
      dsimp only
      simp only [List.length_append, List.length_map, List.length_range, List.length_reverse]
      have h1 : (sp.W1.i2 + sp.Ωc.length - sp.W2.i1) % sp.Ωc.length < sp.Ωc.length :=
        Nat.mod_lt _ (by rw [hm.hΩc]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) I.W1.hi₁)
      have h2 : (sp.W2.i2 + sp.Ωc.length - sp.W1.i1) % sp.Ωc.length < sp.Ωc.length :=
        Nat.mod_lt _ (by rw [hm.hΩc]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) I.W1.hi₁)
      have h3 : (lcFlagsFin rf.M_A sp.W1.Φ).length ≤ sp.W1.Φ.length := List.length_filterMap_le _ _
      have h4 : (lcFlagsFin rf.M_A sp.W2.Φ).length ≤ sp.W2.Φ.length := List.length_filterMap_le _ _
      dsimp only [S, sp, rf, rc2, cr] at h1 h2 h3 h4 hOmC_le hW1_phi_le hW2_phi_le ⊢
      wr_omega
    · unfold lcRunHostFarA; dsimp only; rw [dite_eq_left hfa_lt]; exact lcRunHost_peelDet_F_le
    · rw [hfarA_eq]; exact hBdryA_lt
    · unfold lcRunHostFarA; dsimp only; rw [dite_eq_left hfa_lt]; exact lcRunHost_peelDet_side_len _ _ _
    · unfold lcRunHostFarA; dsimp only; rw [dite_eq_left hfa_lt]; exact lcRunHost_peelDet_otn_len _ _ _
    · intro u hu; rw [hfarA_eq] at hu ⊢
      exact lcRunHost_peelDet_otn_lt I.farA.hM I.farA.hχ I.farA.isCycle u hu
    · rw [hm.hMa, hm.hfsite]; exact I.fsite.2
    · rw [hm.hMaCells, hm.hMaFaceAs]; simp
    · rw [hm.hMaCells, hm.hMaFaceBs]; simp
    · intro u hu; rw [hm.hMaFaceAs, List.mem_map] at hu; rcases hu with ⟨k, _, rfl⟩
      rw [hm.hMa]; exact (I.Ma.refs k).faceA.2
    · intro u hu; rw [hm.hMaFaceBs, List.mem_map] at hu; rcases hu with ⟨k, _, rfl⟩
      rw [hm.hMa]; exact (I.Ma.refs k).faceB.2
  · have htcR_eq : lcRunHostTcR idx st hfr_lt =
        (I.farR.C.map fun z => ⟨z.1, hm.hMr.symm ▸ z.2⟩, ⟨I.farR.side.1, hm.hMr.symm ▸ I.farR.side.2⟩) := by
      have h1 := lcTwoChordCycleDet_eq I.farR
      unfold lcRunHostTcR
      dsimp only
      have htr : ∀ (M1 M2 : NodeMap) (hM : M1 = M2) (f1 : Fin M1.F) (f2 : Fin M2.F) (hf : f1.1 = f2.1)
          (l1 l2 : ℕ) (hl : l1 = l2) (a b c d : ℕ) (p1 p2 : List ℕ),
          lcTwoChordCycleDet M1 f1 l1 a b c d p1 p2 =
            ((lcTwoChordCycleDet M2 f2 l2 a b c d p1 p2).1.map fun z => ⟨z.1, hM.symm ▸ z.2⟩,
             ⟨(lcTwoChordCycleDet M2 f2 l2 a b c d p1 p2).2.1, hM.symm ▸ (lcTwoChordCycleDet M2 f2 l2 a b c d p1 p2).2.2⟩) := by
        rintro M1 _ rfl ⟨f1, h1⟩ ⟨f2, h2⟩ rfl l1 _ rfl a b c d p1 p2; simp
      rw [htr rf.M_R I.Mr.M hm.hMr ⟨rc2.f_rect, hfr_lt⟩ I.fr hm.hfr sp.Λ.length I.Ωr.length hm.hΛ,
        hm.hS2.1, hm.hS2.2.2.1, hm.hS2.2.2.2, hm.hS1.1, hm.hS1.2.2.1, hm.hS1.2.2.2, h1]
    refine ⟨hfr_lt, hm.hMr ▸ I.farR.hM, hm.hMr ▸ I.farR.hχ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm.hΛ]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) I.S2.hi₁
    · rw [hm.hΛ, hm.hS2.2.2.1]; exact I.S2.hi₁
    · rw [hm.hΛ, hm.hS2.2.2.2]; exact I.S2.hi₂
    · rw [hm.hΛ, hm.hS1.2.2.1]; exact I.S1.hi₁
    · rw [hm.hΛ, hm.hS1.2.2.2]; exact I.S1.hi₂
    · intro z hz; rw [hm.hS2.1, List.mem_map] at hz; rcases hz with ⟨x, _, rfl⟩; rw [hm.hMr]; exact x.2
    · intro z hz; rw [hm.hS1.1, List.mem_map] at hz; rcases hz with ⟨x, _, rfl⟩; rw [hm.hMr]; exact x.2
    · rw [htcR_eq]; exact lcRunHost_isCycle_cast hm.hMr I.farR.isCycle
    · unfold lcRunHostTcR lcTwoChordCycleDet
      dsimp only
      simp only [List.length_append, List.length_map, List.length_range, List.length_reverse]
      have h1 : (sp.S2.i2 + sp.Λ.length - sp.S1.i1) % sp.Λ.length < sp.Λ.length :=
        Nat.mod_lt _ (by rw [hm.hΛ]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) I.S2.hi₁)
      have h2 : (sp.S1.i2 + sp.Λ.length - sp.S2.i1) % sp.Λ.length < sp.Λ.length :=
        Nat.mod_lt _ (by rw [hm.hΛ]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) I.S2.hi₁)
      have h3 : (lcFlagsFin rf.M_R sp.S2.Φ).length ≤ sp.S2.Φ.length := List.length_filterMap_le _ _
      have h4 : (lcFlagsFin rf.M_R sp.S1.Φ).length ≤ sp.S1.Φ.length := List.length_filterMap_le _ _
      dsimp only [S, sp, rf, rc2, cr] at h1 h2 h3 h4 hLam_le hS1_phi_le hS2_phi_le ⊢
      wr_omega
    · unfold lcRunHostFarR; dsimp only; rw [dite_eq_left hfr_lt]; exact lcRunHost_peelDet_F_le
    · rw [hfarR_eq]; exact hBdryR_lt
    · unfold lcRunHostFarR; dsimp only; rw [dite_eq_left hfr_lt]; exact lcRunHost_peelDet_side_len _ _ _
    · unfold lcRunHostFarR; dsimp only; rw [dite_eq_left hfr_lt]; exact lcRunHost_peelDet_otn_len _ _ _
    · intro u hu; rw [hfarR_eq] at hu ⊢
      exact lcRunHost_peelDet_otn_lt I.farR.hM I.farR.hχ I.farR.isCycle u hu
    · rw [hm.hMrCells, hm.hMrFaceAs]; simp
    · rw [hm.hMrCells, hm.hMrFaceBs]; simp
    · intro u hu; rw [hm.hMrFaceAs, List.mem_map] at hu; rcases hu with ⟨k, _, rfl⟩
      rw [hm.hMr]; exact (I.Mr.refs k).faceA.2
    · intro u hu; rw [hm.hMrFaceBs, List.mem_map] at hu; rcases hu with ⟨k, _, rfl⟩
      rw [hm.hMr]; exact (I.Mr.refs k).faceB.2
  · refine ⟨hft_lt, hm.hsM ▸ shd.sph.valid, hm.hsM ▸ shd.sph.sphere, hSphF_le, shd.hΓ_len,
      ?_, ?_, hΓtop_le, ?_, ?_, ?_, ?_, ?_, ?_,
      shd.hfaceAs_len.trans (congrArg List.length shd.hsphCells.symm), ?_⟩
    · intro z hz; rw [hΓtop_eq, List.mem_map] at hz; rcases hz with ⟨x, _, rfl⟩; rw [hm.hsM]; exact x.2
    · rw [hΓtop_eq]; exact lcRunHost_isCycle_lcFlagsFin_cast hm.hsM (shd.sph.Γ_cyc (BandSphere.top idx.n))
    · unfold lcRunHostNear; dsimp only; rw [dite_eq_left hft_lt]; exact lcRunHost_peelDet_F_le
    · rw [hnear_eq, hm.hfOut]; exact hfOutN_lt
    · rw [hnear_eq]; exact hBdryN_lt
    · unfold lcRunHostNear; dsimp only; rw [dite_eq_left hft_lt]; exact lcRunHost_peelDet_side_len _ _ _
    · unfold lcRunHostNear; dsimp only; rw [dite_eq_left hft_lt]; exact lcRunHost_peelDet_otn_len _ _ _
    · intro u hu; rw [hnear_eq] at hu ⊢
      exact lcRunHost_peelDet_otn_lt shd.sph.valid shd.sph.sphere (shd.sph.Γ_cyc (BandSphere.top idx.n)) u hu
    · intro u hu; rw [hm.hsFaceAs, List.mem_map] at hu; rcases hu with ⟨k, _, rfl⟩
      rw [hm.hsM]; exact (shd.sph.refs k).faceA.2
  · refine ⟨by rw [hB_eq, hPcs_eq]; exact hRingV, hH_eq_lh, by unfold letterCrossHostDet; rfl, ?_, ?_⟩
    · rw [hRes_eq, hfarA_eq, hm.hfsite]; exact hOutLt
    · rw [hRes_eq, hnear_eq]; exact hHoleLt
  · exact ⟨hXb_le, hYb_cap_le, hOmC_le, hLam_le, hW1_phi_le, hW2_phi_le, hS1_phi_le, hS2_phi_le,
      hW1_nds_le, hW2_nds_le, hS1_nds_le, hS2_nds_le, hSphCells_le.1, hSphCells_le.2,
      hRestEnc_le, hH_enc_le⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm.hyR]; exact hYb_lt I.yR (by simp [LetterCrossHostInput.Yb])
    · rw [hm.hy1]; exact hYb_lt I.y1 (by simp [LetterCrossHostInput.Yb])
    · rw [hW2S]; exact hW_lt I.W2 I.Ma.nodes_lt _
        (by unfold LetterChord.startLab; rw [← I.W2.hfirst]; exact List.getElem_mem _)
    · rw [hS1S]; exact hW_lt I.S1 I.Mr.nodes_lt _
        (by unfold LetterChord.startLab; rw [← I.S1.hfirst]; exact List.getElem_mem _)

end

end MinorDecomp
