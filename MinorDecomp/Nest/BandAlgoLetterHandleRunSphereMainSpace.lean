/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereMainFacts
import all MinorDecomp.Nest.BandAlgoLetterHandleCertFront
import all MinorDecomp.Nest.BandAlgoLetterHandleCertSphere
import all MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) (`lhRunSphere`): Linear Flag-Count and Bump-Space Bounds

Pure mathematical lemmas proving that Stage (d) (`lhRunSphere`) fits within the exact linear
heap-space budget `lhRunSphereSpace idx st`:

- `lhRunSphMain_edges_and_F_le`: bounds the skeleton CSR flat edge length `≤ 14 * S`, the
  cycle-8 skeleton flag count `≤ 152 * S`, the paste total flag count `≤ 156 * S`, and the
  pasted sphere map flag count `sp.A_sph.F ≤ 156 * S` (where `S := lhRunSphereSize idx st`).
- `lhRunSphMain_space_le`: proves `199 + sp1 + sp2 + sp3 + sp5 + sp7 ≤ lhRunSphereSpace idx st`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterPasteRingDet letterRing8SkelDet
  lhRunSphPieceRecs lhRunSphChordTab

private lemma lcPeelDet_F_le (M : NodeMap) (C : List (Fin M.F)) (f_side : Fin M.F) :
    (lcPeelDet M C f_side).1.F ≤ M.F := by
  unfold lcPeelDet concretePeelMap keptFlagsBySide
  dsimp only
  calc ((List.finRange M.F).filter _).length
      ≤ (List.finRange M.F).length := List.length_filter_le _ _
    _ = M.F := List.length_finRange

private lemma lcBuildChordPiece_F_le (M : NodeMap) (f : ℕ) (Ω Φ nds : List ℕ) :
    (lcBuildChordPiece M f Ω Φ nds).piece.F ≤ M.F := by
  unfold lcBuildChordPiece
  dsimp only
  split_ifs
  · exact lcPeelDet_F_le M _ _
  · exact le_rfl

private lemma tracePathDet_nds_len_le (P : Path) (isNode : ℕ → Bool) (edgeCell : ℕ → ℕ)
    (chord : ℕ → ℕ → ℕ → ℕ) :
    (tracePathDet P isNode edgeCell chord).2.length ≤ P.verts.length := by
  unfold tracePathDet
  dsimp only
  simp only [List.length_map]
  calc ((List.range P.verts.length).filter _).length
      ≤ (List.range P.verts.length).length := List.length_filter_le _ _
    _ = P.verts.length := List.length_range

private lemma lhMid_len_le (pc : LetterCrossChordDet) :
    (lhMid pc).length ≤ pc.nds.length := by
  unfold lhMid
  simp only [List.length_take, List.length_drop]
  wr_omega

private lemma lcSlice_len_le (L : List ℕ) (a b : ℕ) : (lcSlice L a b).length ≤ L.length := by
  unfold lcSlice
  simp only [List.length_take, List.length_drop]
  wr_omega

private lemma path_append_verts_le (P Q : Path) :
    (P.append Q).verts.length ≤ P.verts.length + Q.verts.length := by
  unfold Path.append
  simp only [List.length_append, List.length_tail]
  wr_omega

private lemma lhRunSphMain_faceLength_le (M : NodeMap) (hV : M.IsValid) (z : Fin M.F) :
    M.toMap.faceLength z ≤ M.F := by
  classical
  rw [← hV.1.card_faceOrbit_eq_faceLength, Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_injective
    (fun y : {y : Fin M.F // M.toMap.SameFaceOrbit z y} => y.1) Subtype.val_injective

private lemma lhRunSphMain_omega_and_Lambda_le (idx : Lemma107Idx) (_hℓ : idx.ℓ = .handle)
    (_hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) :
    let sp := lhSpD idx st
    sp.Ωc.length ≤ (lhRfA idx).M.F ∧
    (sp.Xb 0).length + sp.inG1.length + (sp.Xb 1).length + sp.inG2.length +
      (sp.Yb 0).length + sp.inG3.length + (sp.Yb 1).length + sp.inG4.length = sp.Ωc.length ∧
    (sp.Λ 0).length ≤ (lhRfR idx st 0).M.F ∧
    (sp.Λ 1).length ≤ (lhRfR idx st 1).M.F := by
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  wr_set su := lhSetup hrun
  have hΩlen : (letterHandleCropDet idx).ring.Ω_g.length ≤ (lhRfA idx).M.F := by
    have hA := letterAnnulus_props su.ext.rc su.msA
    have hfl : su.msA.M'.toMap.faceLength (letterHole su.ext.rc su.msA) = su.ext.rc.Ω_g.length := by
      have h := congrArg List.length hA.2.2.2.2.2.1
      simpa [NodeMap.faceLabs, Map.faceFlags] using h
    have hle := lhRunSphMain_faceLength_le su.msA.M'.toNodeMap hA.1
      (letterHole su.ext.rc su.msA)
    rw [lhCr_Ω_g hrun, ← hfl, (lhRfA_meta hrun).1]; exact hle
  have hΩc_len : (lhSpD idx st).Ωc.length = (letterHandleCropDet idx).ring.Ω_g.length := by
    rw [lhSpD_Ωc hrun, lhCr_Ω_g hrun]; exact List.length_rotate _ _
  have hsum : ((lhSpD idx st).Xb 0).length + (lhSpD idx st).inG1.length +
      ((lhSpD idx st).Xb 1).length + (lhSpD idx st).inG2.length +
      ((lhSpD idx st).Yb 0).length + (lhSpD idx st).inG3.length +
      ((lhSpD idx st).Yb 1).length + (lhSpD idx st).inG4.length = (lhSpD idx st).Ωc.length := by
    have h1 : su.Ωc.length = (su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++
        su.Yb 0 ++ su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4).length := by
      have hrot : su.Ωc = su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++
          su.Yb 0 ++ su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4 := by
        simpa [LetterHandleSetup.Ωc, LetterHandleSetup.Xb, LetterHandleSetup.Yb, List.append_assoc] using
          su.prep.hrot
      exact congrArg List.length hrot
    simp only [List.length_append] at h1
    rw [← lhSpD_Ωc hrun, ← lhSpD_Xb hrun 0, ← lhSpD_Xb hrun 1, ← lhSpD_Yb hrun 0,
        ← lhSpD_Yb hrun 1, ← lhSpD_inG1 hrun, ← lhSpD_inG2 hrun, ← lhSpD_inG3 hrun,
        ← lhSpD_inG4 hrun] at h1
    wr_omega
  have hΛ : ∀ φ : Fin 2, ((lhSpD idx st).Λ φ).length ≤ (lhRfR idx st φ).M.F := by
    intro φ
    have hP := letterRect_props su.ext.rc (su.prep.rect φ) (su.msR φ)
    have hfl : (su.msR φ).M'.toMap.faceLength (su.fr φ) = (su.Λ φ).length := by
      have h := congrArg List.length (su.cap_labs φ)
      simpa [NodeMap.faceLabs, Map.faceFlags] using h
    have hle := lhRunSphMain_faceLength_le (su.msR φ).M'.toNodeMap hP.1 (su.fr φ)
    rw [lhSpD_Λ hrun φ, ← hfl, (lhRfR_meta hrun φ).1]
    exact hle
  exact ⟨by wr_omega, hsum, hΛ 0, hΛ 1⟩

private lemma lhRunSphMain_pasteRing_F_le (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ)) :
    (letterPasteRingDet B pcs).1.F ≤ lhRunPasteTotF B pcs := by
  unfold letterPasteRingDet lhRunPasteTotF
  suffices ∀ (acc : NodeMap × (ℕ → ℕ) × List (ℕ → ℕ))
      (rem : List (ℕ × NodeMap × ℕ)),
      (rem.foldl (fun (st : NodeMap × (ℕ → ℕ) × List (ℕ → ℕ)) (pc : ℕ × NodeMap × ℕ) =>
        let r := lcPasteNDet st.1 pc.2.1 (st.2.1 pc.1) pc.2.2
        (r.1, fun f => r.2.1 (st.2.1 f), st.2.2.map (fun g z => r.2.1 (g z)) ++ [r.2.2]))
        acc).1.F ≤ acc.1.F + (rem.map fun pc => pc.2.1.F).sum by
    exact this (B, id, []) pcs
  intro acc rem
  induction rem generalizing acc with
  | nil => simp
  | cons pc rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hstep : (lcPasteNDet acc.1 pc.2.1 (acc.2.1 pc.1) pc.2.2).1.F ≤ acc.1.F + pc.2.1.F := by
      unfold lcPasteNDet
      split_ifs with h
      · have hF : (NodeMap.pasteN acc.1 pc.2.1 ⟨_, h.choose⟩ ⟨_, h.choose_spec.choose⟩
            h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
            h.choose_spec.choose_spec.2.2.1 h.choose_spec.choose_spec.2.2.2).F =
            surfCount (acc.1.outFace ⟨_, h.choose⟩) acc.1.F +
            surfCount (pc.2.1.outFace ⟨_, h.choose_spec.choose⟩) pc.2.1.F := rfl
        have hc1 := surfCount_le (acc.1.outFace ⟨_, h.choose⟩) acc.1.F
        have hc2 := surfCount_le (pc.2.1.outFace ⟨_, h.choose_spec.choose⟩) pc.2.1.F
        dsimp only; rw [hF]; wr_omega
      · dsimp only; wr_omega
    have hrec := ih (let r := lcPasteNDet acc.1 pc.2.1 (acc.2.1 pc.1) pc.2.2
      (r.1, fun f => r.2.1 (acc.2.1 f), acc.2.2.map (fun g z => r.2.1 (g z)) ++ [r.2.2]))
    dsimp only at hrec
    wr_omega

private lemma lhRunSphMain_skelEdges_len_le (rc : Fin 2 → LetterCrossRectDet)
    (sp : LetterHandleSphereDet) :
    (lhRunSphSkelEdges rc sp).flatten.length ≤
      sp.inG1.length + (rc 1).inL.length + sp.inG4.length + (rc 0).inL.length +
      sp.inG3.length + (rc 1).inR.length + sp.inG2.length + (rc 0).inR.length +
      6 * (sp.Xb 0).length + 6 * (sp.Xb 1).length +
      6 * (sp.Yb 0).length + 6 * (sp.Yb 1).length +
      (lhMid sp.W1).length + (lhMid sp.W2).length + (lhMid sp.W3).length + (lhMid sp.W4).length +
      (lhMid (sp.S1 0)).length + (lhMid (sp.S2 0)).length +
      (lhMid (sp.S1 1)).length + (lhMid (sp.S2 1)).length := by
  unfold lhRunSphSkelEdges
  dsimp only
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
    List.length_reverse]
  have h1 := lcSlice_len_le (sp.Xb 1) (min ((sp.Xb 1).idxOf (lhStart sp.W1)) ((sp.Xb 1).idxOf (lhStart (sp.S1 1))) + 1) ((sp.Xb 1).idxOf (lhStart sp.W1) + 1)
  have h2 := lcSlice_len_le (sp.Xb 0) ((sp.Xb 0).idxOf (lhEnd sp.W1)) (max ((sp.Xb 0).idxOf (lhEnd sp.W1)) ((sp.Xb 0).idxOf (lhEnd (sp.S2 0))))
  have h3 := lcSlice_len_le (sp.Xb 1) (min ((sp.Xb 1).idxOf (lhStart sp.W1)) ((sp.Xb 1).idxOf (lhStart (sp.S1 1))) + 1) ((sp.Xb 1).idxOf (lhStart (sp.S1 1)) + 1)
  have h4 := lcSlice_len_le (sp.Yb 1) ((sp.Yb 1).idxOf (lhEnd (sp.S1 1))) (max ((sp.Yb 1).idxOf (lhEnd sp.W4)) ((sp.Yb 1).idxOf (lhEnd (sp.S1 1))))
  have h5 := lcSlice_len_le (sp.Xb 0) (min ((sp.Xb 0).idxOf (lhStart sp.W4)) ((sp.Xb 0).idxOf (lhStart (sp.S1 0))) + 1) ((sp.Xb 0).idxOf (lhStart sp.W4) + 1)
  have h6 := lcSlice_len_le (sp.Yb 1) ((sp.Yb 1).idxOf (lhEnd sp.W4)) (max ((sp.Yb 1).idxOf (lhEnd sp.W4)) ((sp.Yb 1).idxOf (lhEnd (sp.S1 1))))
  have h7 := lcSlice_len_le (sp.Xb 0) (min ((sp.Xb 0).idxOf (lhStart sp.W4)) ((sp.Xb 0).idxOf (lhStart (sp.S1 0))) + 1) ((sp.Xb 0).idxOf (lhStart (sp.S1 0)) + 1)
  have h8 := lcSlice_len_le (sp.Yb 0) ((sp.Yb 0).idxOf (lhEnd (sp.S1 0))) (max ((sp.Yb 0).idxOf (lhEnd sp.W3)) ((sp.Yb 0).idxOf (lhEnd (sp.S1 0))))
  have h9 := lcSlice_len_le (sp.Yb 1) (min ((sp.Yb 1).idxOf (lhStart sp.W3)) ((sp.Yb 1).idxOf (lhStart (sp.S2 1))) + 1) ((sp.Yb 1).idxOf (lhStart sp.W3) + 1)
  have h10 := lcSlice_len_le (sp.Yb 0) ((sp.Yb 0).idxOf (lhEnd sp.W3)) (max ((sp.Yb 0).idxOf (lhEnd sp.W3)) ((sp.Yb 0).idxOf (lhEnd (sp.S1 0))))
  have h11 := lcSlice_len_le (sp.Yb 1) (min ((sp.Yb 1).idxOf (lhStart sp.W3)) ((sp.Yb 1).idxOf (lhStart (sp.S2 1))) + 1) ((sp.Yb 1).idxOf (lhStart (sp.S2 1)) + 1)
  have h12 := lcSlice_len_le (sp.Xb 1) ((sp.Xb 1).idxOf (lhEnd (sp.S2 1))) (max ((sp.Xb 1).idxOf (lhEnd sp.W2)) ((sp.Xb 1).idxOf (lhEnd (sp.S2 1))))
  have h13 := lcSlice_len_le (sp.Yb 0) (min ((sp.Yb 0).idxOf (lhStart sp.W2)) ((sp.Yb 0).idxOf (lhStart (sp.S2 0))) + 1) ((sp.Yb 0).idxOf (lhStart sp.W2) + 1)
  have h14 := lcSlice_len_le (sp.Xb 1) ((sp.Xb 1).idxOf (lhEnd sp.W2)) (max ((sp.Xb 1).idxOf (lhEnd sp.W2)) ((sp.Xb 1).idxOf (lhEnd (sp.S2 1))))
  have h15 := lcSlice_len_le (sp.Yb 0) (min ((sp.Yb 0).idxOf (lhStart sp.W2)) ((sp.Yb 0).idxOf (lhStart (sp.S2 0))) + 1) ((sp.Yb 0).idxOf (lhStart (sp.S2 0)) + 1)
  have h16 := lcSlice_len_le (sp.Xb 0) ((sp.Xb 0).idxOf (lhEnd (sp.S2 0))) (max ((sp.Xb 0).idxOf (lhEnd sp.W1)) ((sp.Xb 0).idxOf (lhEnd (sp.S2 0))))
  have h17 := lcSlice_len_le (sp.Xb 0) (max ((sp.Xb 0).idxOf (lhEnd sp.W1)) ((sp.Xb 0).idxOf (lhEnd (sp.S2 0))) + 1) ((sp.Xb 0).length - 1)
  have h18 := lcSlice_len_le (sp.Xb 1) 1 (min ((sp.Xb 1).idxOf (lhStart sp.W1)) ((sp.Xb 1).idxOf (lhStart (sp.S1 1))))
  have h19 := lcSlice_len_le (sp.Yb 1) (max ((sp.Yb 1).idxOf (lhEnd sp.W4)) ((sp.Yb 1).idxOf (lhEnd (sp.S1 1))) + 1) ((sp.Yb 1).length - 1)
  have h20 := lcSlice_len_le (sp.Xb 0) 1 (min ((sp.Xb 0).idxOf (lhStart sp.W4)) ((sp.Xb 0).idxOf (lhStart (sp.S1 0))))
  have h21 := lcSlice_len_le (sp.Yb 0) (max ((sp.Yb 0).idxOf (lhEnd sp.W3)) ((sp.Yb 0).idxOf (lhEnd (sp.S1 0))) + 1) ((sp.Yb 0).length - 1)
  have h22 := lcSlice_len_le (sp.Yb 1) 1 (min ((sp.Yb 1).idxOf (lhStart sp.W3)) ((sp.Yb 1).idxOf (lhStart (sp.S2 1))))
  have h23 := lcSlice_len_le (sp.Xb 1) (max ((sp.Xb 1).idxOf (lhEnd sp.W2)) ((sp.Xb 1).idxOf (lhEnd (sp.S2 1))) + 1) ((sp.Xb 1).length - 1)
  have h24 := lcSlice_len_le (sp.Yb 0) 1 (min ((sp.Yb 0).idxOf (lhStart sp.W2)) ((sp.Yb 0).idxOf (lhStart (sp.S2 0))))
  wr_linarith

public section

/-- Pure linear flag-count and CSR-edge-length bounds for Stage (d) in terms of
`S := lhRunSphereSize idx st`. -/
theorem lhRunSphMain_edges_and_F_le (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) :
    let rc := lhRcD idx st
    let sp := lhSpD idx st
    let pastes := letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
    let S := lhRunSphereSize idx st
    (lhRunSphSkelEdges rc sp).flatten.length ≤ 14 * S ∧
    (lhSkelD idx st).F ≤ 152 * S ∧
    lhRunPasteTotF (lhSkelD idx st) pastes ≤ 156 * S ∧
    sp.A_sph.F ≤ 156 * S := by
  have f := lhRunSphereFacts_of idx hℓ hpre hst
  obtain ⟨hΩle, hΩsum, hΛ0, hΛ1⟩ := lhRunSphMain_omega_and_Lambda_le idx hℓ hpre hst
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  let rfA := lhRfA idx
  let rfR := lhRfR idx st
  let sp := lhSpD idx st
  wr_set S := lhRunSphereSize idx st
  have hS_pos : 1 ≤ S := by dsimp only [S, lhRunSphereSize]; wr_omega
  have hsumAll : idx.cylEnc.length + rfA.M.F + (rfR 0).M.F + (rfR 1).M.F +
      (Transaction.mk (rc 0).rails_S).encode.length +
      (Transaction.mk (rc 1).rails_S).encode.length + 1 ≤ S := by
    dsimp only [S, lhRunSphereSize, rfA, lhRfA, rfR, lhRfR, cr, rc]; wr_omega
  have hray_le : ∀ k < idx.K, (lhRay idx k).verts.length ≤ idx.cylEnc.length := fun k hk => by
    have h1 := cylParts_getD_rayVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨k, hk⟩
    unfold lhRay; rw [dite_eq_left hk, ← h1]
    exact lhRunSphMain_encParts_part_le (lhRunSphMain_cylPs idx) _
  have hradX_le : ∀ (φ : Fin 2) (k : ℕ), k < 8 * idx.n →
      (lhRadXDet idx rc φ k).verts.length ≤ idx.cylEnc.length := fun φ k hk => by
    unfold lhRadXDet lhRayX
    have hs := f.hSel_lt φ k hk
    have h4 := f.h4r_le_K
    dsimp only [rc]
    exact hray_le _ (by fin_cases φ <;> simp at hs ⊢ <;> wr_omega)
  have hradY_le : ∀ (φ : Fin 2) (k : ℕ), k < 8 * idx.n →
      (lhRadYDet idx rc φ k).verts.length ≤ idx.cylEnc.length := fun φ k hk => by
    unfold lhRadYDet lhRayY
    have hs := f.hSel_lt φ k hk
    have h4 := f.h4r_le_K
    dsimp only [rc]
    exact hray_le _ (by fin_cases φ <;> simp at hs ⊢ <;> wr_omega)
  have hringEx_le : (lhRingAtDet idx cr (3 * idx.n + 2)).verts.length ≤ idx.cylEnc.length := by
    have hlt : cr.ring.g + 1 + (3 * idx.n + 2) < idx.s := by
      have := f.hg_room; dsimp only [cr]; wr_omega
    unfold lhRingAtDet lhRing; rw [dite_eq_left hlt]
    have h1 := cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨_, hlt⟩
    rw [← h1]; exact lhRunSphMain_encParts_part_le (lhRunSphMain_cylPs idx) _
  have hS_ge10 : 10 ≤ S := by
    have hn10 := f.hn10
    have h0 : idx.n ≤ S := by dsimp only [S, lhRunSphereSize]; wr_omega
    wr_omega
  have hmidW : ∀ (fa : ℕ) (Ω : List ℕ) (P : Path), P.verts.length ≤ 3 * idx.cylEnc.length + 3 →
      (lhMid (lcBuildChordPiece rfA.M fa Ω
        (tracePathDet P (lcIsNodeFn rfA.M idx.S.graph.n)
          (lcEdgeCellFn cr.ring.outerCells idx.S.graph.m) rfA.chord).1
        (tracePathDet P (lcIsNodeFn rfA.M idx.S.graph.n)
          (lcEdgeCellFn cr.ring.outerCells idx.S.graph.m) rfA.chord).2)).length ≤
        3 * idx.cylEnc.length + 3 := fun fa Ω P hP => by
    have hnds : ∀ M f Ω' Φ nds, (lcBuildChordPiece M f Ω' Φ nds).nds = nds := by
      intro M f Ω' Φ nds; unfold lcBuildChordPiece; split_ifs <;> rfl
    have h1 := lhMid_len_le (lcBuildChordPiece rfA.M fa Ω
      (tracePathDet P (lcIsNodeFn rfA.M idx.S.graph.n)
        (lcEdgeCellFn cr.ring.outerCells idx.S.graph.m) rfA.chord).1
      (tracePathDet P (lcIsNodeFn rfA.M idx.S.graph.n)
        (lcEdgeCellFn cr.ring.outerCells idx.S.graph.m) rfA.chord).2)
    rw [hnds] at h1
    exact h1.trans ((tracePathDet_nds_len_le _ _ _ _).trans hP)
  have hn10 := f.hn10
  have haS : 2 + (3 * idx.n + 2) < 8 * idx.n := by wr_omega
  have hbS : 8 * idx.n - 3 - (3 * idx.n + 2) < 8 * idx.n := by wr_omega
  have hW_len : (lhMid sp.W1).length ≤ 3 * idx.cylEnc.length + 3 ∧
      (lhMid sp.W2).length ≤ 3 * idx.cylEnc.length + 3 ∧
      (lhMid sp.W3).length ≤ 3 * idx.cylEnc.length + 3 ∧
      (lhMid sp.W4).length ≤ 3 * idx.cylEnc.length + 3 := by
    have hbc_le : ∀ (P : Path), bandCutDet P cr.ring.omMask ≤ P.verts.length := fun P => by
      unfold bandCutDet
      cases hfind : (List.range P.verts.length).find?
          (fun j => cr.ring.omMask.getD (P.verts.getD j 0) 0 == 1) with
      | none => simp
      | some j =>
        have hmem := List.mem_of_find?_eq_some hfind
        rw [List.mem_range] at hmem; simp; wr_omega
    have hsub_le : ∀ (P : Path) (a : ℕ),
        (P.subpath a (bandCutDet P cr.ring.omMask)).verts.length ≤ P.verts.length + 1 :=
      fun P a => by
        have hle := hbc_le P
        simp only [Path.subpath, List.length_map, List.length_range]; wr_omega
    have hW_app : ∀ P Q R : Path,
        P.verts.length ≤ idx.cylEnc.length + 1 →
        Q.verts.length ≤ idx.cylEnc.length + 1 →
        R.verts.length ≤ idx.cylEnc.length + 1 →
        ((P.reverse.append Q.reverse).append R).verts.length ≤ 3 * idx.cylEnc.length + 3 := by
      intro P Q R hP hQ hR
      have h1 := path_append_verts_le (P.reverse.append Q.reverse) R
      have h2 := path_append_verts_le P.reverse Q.reverse
      simp only [Path.reverse, List.length_reverse] at h1 h2 ⊢
      wr_omega
    have hW1_eq : (lhMid sp.W1).length ≤ 3 * idx.cylEnc.length + 3 := by
      dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; dsimp only; apply hmidW
      apply hW_app
      · exact (hsub_le (lhRadXDet idx rc 1 (2 + (3 * idx.n + 2))) _).trans
          (Nat.add_le_add_right (hradX_le 1 _ haS) 1)
      · exact (lhRunSphMain_arcVerts_le (lhRingAtDet idx cr (3 * idx.n + 2)) _ _ _).trans
          (Nat.add_le_add_right hringEx_le 1)
      · exact (hsub_le (lhRadXDet idx rc 0 (8 * idx.n - 3 - (3 * idx.n + 2))) _).trans
          (Nat.add_le_add_right (hradX_le 0 _ hbS) 1)
    have hW2_eq : (lhMid sp.W2).length ≤ 3 * idx.cylEnc.length + 3 := by
      dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; dsimp only; apply hmidW
      apply hW_app
      · exact (hsub_le (lhRadYDet idx rc 0 (8 * idx.n - 3 - (3 * idx.n + 2))) _).trans
          (Nat.add_le_add_right (hradY_le 0 _ hbS) 1)
      · exact (lhRunSphMain_arcVerts_le (lhRingAtDet idx cr (3 * idx.n + 2)) _ _ _).trans
          (Nat.add_le_add_right hringEx_le 1)
      · exact (hsub_le (lhRadXDet idx rc 1 (8 * idx.n - 3 - (3 * idx.n + 2))) _).trans
          (Nat.add_le_add_right (hradX_le 1 _ hbS) 1)
    have hW3_eq : (lhMid sp.W3).length ≤ 3 * idx.cylEnc.length + 3 := by
      dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; dsimp only; apply hmidW
      apply hW_app
      · exact (hsub_le (lhRadYDet idx rc 1 (8 * idx.n - 3 - (3 * idx.n + 2))) _).trans
          (Nat.add_le_add_right (hradY_le 1 _ hbS) 1)
      · exact (lhRunSphMain_arcVerts_le (lhRingAtDet idx cr (3 * idx.n + 2)) _ _ _).trans
          (Nat.add_le_add_right hringEx_le 1)
      · exact (hsub_le (lhRadYDet idx rc 0 (2 + (3 * idx.n + 2))) _).trans
          (Nat.add_le_add_right (hradY_le 0 _ haS) 1)
    have hW4_eq : (lhMid sp.W4).length ≤ 3 * idx.cylEnc.length + 3 := by
      dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; dsimp only; apply hmidW
      apply hW_app
      · exact (hsub_le (lhRadXDet idx rc 0 (2 + (3 * idx.n + 2))) _).trans
          (Nat.add_le_add_right (hradX_le 0 _ haS) 1)
      · exact (lhRunSphMain_arcVerts_le (lhRingAtDet idx cr (3 * idx.n + 2)) _ _ _).trans
          (Nat.add_le_add_right hringEx_le 1)
      · exact (hsub_le (lhRadYDet idx rc 1 (2 + (3 * idx.n + 2))) _).trans
          (Nat.add_le_add_right (hradY_le 1 _ haS) 1)
    exact ⟨hW1_eq, hW2_eq, hW3_eq, hW4_eq⟩
  have hS_len : ∀ φ : Fin 2,
      (lhMid (sp.S1 φ)).length ≤ (Transaction.mk (rc φ).rails_S).encode.length ∧
      (lhMid (sp.S2 φ)).length ≤ (Transaction.mk (rc φ).rails_S).encode.length := by
    intro φ
    have hnds : ∀ M f Ω Φ nds, (lcBuildChordPiece M f Ω Φ nds).nds = nds := by
      intro M f Ω Φ nds; unfold lcBuildChordPiece; split_ifs <;> rfl
    constructor
    · dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; dsimp only
      refine (lhMid_len_le _).trans ?_
      rw [hnds]
      refine (tracePathDet_nds_len_le _ _ _ _).trans ?_
      have := lhRunSphMain_tx_path_le (Transaction.mk (rc φ).rails_S) (2 + (3 * idx.n + 2))
      unfold lhRailDet; dsimp only [rc] at this ⊢; wr_omega
    · dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; dsimp only
      refine (lhMid_len_le _).trans ?_
      rw [hnds]
      refine (tracePathDet_nds_len_le _ _ _ _).trans ?_
      have := lhRunSphMain_tx_path_le (Transaction.mk (rc φ).rails_S) (8 * idx.n - 3 - (3 * idx.n + 2))
      simp only [Path.reverse, List.length_reverse]; unfold lhRailDet; dsimp only [rc] at this ⊢; wr_omega
  have hLR0 : (rc 0).inR.length + (rc 0).inL.length ≤ (rfR 0).M.F := by
    have hL : (sp.Λ 0).length = (sp.Xb 0).length + (rc 0).inR.length +
        (sp.Yb 0).length + (rc 0).inL.length := by
      have h0 : sp.Λ 0 = sp.Xb 0 ++ (rc 0).inR ++ sp.Yb 0 ++ (rc 0).inL := by
        dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; rfl
      rw [h0]; simp only [List.length_append]
    dsimp only [sp, rfR] at hL ⊢; wr_omega
  have hLR1 : (rc 1).inR.length + (rc 1).inL.length ≤ (rfR 1).M.F := by
    have hL : (sp.Λ 1).length = (sp.Xb 1).length + (rc 1).inR.length +
        (sp.Yb 1).length + (rc 1).inL.length := by
      have h0 : sp.Λ 1 = sp.Xb 1 ++ (rc 1).inR ++ sp.Yb 1 ++ (rc 1).inL := by
        dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; rfl
      rw [h0]; simp only [List.length_append]
    dsimp only [sp, rfR] at hL ⊢; wr_omega
  have hedges : (lhRunSphSkelEdges rc sp).flatten.length ≤ 14 * S := by
    have hbase := lhRunSphMain_skelEdges_len_le rc sp
    have h0 := hS_len 0; have h1 := hS_len 1
    dsimp only [sp, rc, rfA, rfR] at hbase h0 h1 hW_len hLR0 hLR1 hsumAll ⊢
    wr_omega
  have hSkelF : (lhSkelD idx st).F ≤ 152 * S := by
    rw [← lhRunSphMain_skelMap_eq idx st, lhRunSphSkelMap_F _ _ rfl]
    dsimp only [rc, sp] at hedges
    wr_omega
  have hPastes : lhRunPasteTotF (lhSkelD idx st)
      (letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2) ≤ 156 * S := by
    unfold lhRunPasteTotF letterHandlePastesDet
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      letterHandlePieceList, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    have hW1 : sp.W1.piece.F ≤ rfA.M.F := by
      dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; exact lcBuildChordPiece_F_le _ _ _ _ _
    have hW2 : sp.W2.piece.F ≤ rfA.M.F := by
      dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; exact lcBuildChordPiece_F_le _ _ _ _ _
    have hW3 : sp.W3.piece.F ≤ rfA.M.F := by
      dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; exact lcBuildChordPiece_F_le _ _ _ _ _
    have hW4 : sp.W4.piece.F ≤ rfA.M.F := by
      dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; exact lcBuildChordPiece_F_le _ _ _ _ _
    have hS10 : (sp.S1 0).piece.F ≤ (rfR 0).M.F := by
      dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; exact lcBuildChordPiece_F_le _ _ _ _ _
    have hS20 : (sp.S2 0).piece.F ≤ (rfR 0).M.F := by
      dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; exact lcBuildChordPiece_F_le _ _ _ _ _
    have hS11 : (sp.S1 1).piece.F ≤ (rfR 1).M.F := by
      dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; exact lcBuildChordPiece_F_le _ _ _ _ _
    have hS21 : (sp.S2 1).piece.F ≤ (rfR 1).M.F := by
      dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; exact lcBuildChordPiece_F_le _ _ _ _ _
    dsimp only [sp, rfA, rfR, rc] at hW1 hW2 hW3 hW4 hS10 hS20 hS11 hS21 hsumAll ⊢
    wr_omega
  have hAsphF : sp.A_sph.F ≤ 156 * S := by
    rw [← (lhRunSphMain_pasteRing_eq idx st).1]
    exact (lhRunSphMain_pasteRing_F_le _ _).trans hPastes
  exact ⟨hedges, hSkelF, hPastes, hAsphF⟩

/-- Total Stage (d) bump space is at most `lhRunSphereSpace idx st`. -/
theorem lhRunSphMain_space_le (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) (hfOpen : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (po : LhRunChordBuildPtrs) (hp3 hp4 remS remL : ℕ) :
    let xSkel := lhRunSphMain_skelIn idx st po remS
    let xLvls := lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 remL
    199 + lhRunBuildChordPiecesSpace idx st + lhRunSphSkelSpace xSkel +
      lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n +
      lhRunSphCellsSpace (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st)
        (lhRunSphMain_capV idx st) (lhRunSphMain_capE idx st) idx.S.graph.m +
      lhRunSphLevelsSpace xLvls ≤ lhRunSphereSpace idx st := by
  obtain ⟨hedges, _, hPastes, hAsphF⟩ := lhRunSphMain_edges_and_F_le idx hℓ hpre hst
  obtain ⟨-, hN_cyl, hM_cyl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    lhRunMain_crop_bounds (fun _ => 0) idx hℓ hpre
  wr_set S := lhRunSphereSize idx st
  have hS_pos : 1 ≤ S := by dsimp only [S, lhRunSphereSize]; wr_omega
  have hCyl : idx.cylEnc.length ≤ S := by dsimp only [S, lhRunSphereSize]; wr_omega
  have hN : idx.S.graph.n ≤ S := hN_cyl.trans hCyl
  have hM : idx.S.graph.m ≤ S := hM_cyl.trans hCyl
  have hRTot : (Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
      (Transaction.mk (lhRcD idx st 1).rails_S).encode.length ≤ S := by
    dsimp only [S, lhRunSphereSize]; wr_omega
  have hFs : (lhRfA idx).M.F + (lhRfR idx st 0).M.F + (lhRfR idx st 1).M.F ≤ S := by
    dsimp only [S, lhRunSphereSize, lhRfA, lhRfR]; wr_omega
  have hSum1 : idx.S.graph.n + idx.S.graph.m + idx.cylEnc.length +
      (lhRfA idx).M.F + (lhRfR idx st 0).M.F + (lhRfR idx st 1).M.F + 1 ≤ 3 * S := by
    have h0 : idx.cylEnc.length + (lhRfA idx).M.F + (lhRfR idx st 0).M.F +
        (lhRfR idx st 1).M.F + 1 ≤ S := by
      dsimp only [S, lhRunSphereSize, lhRfA, lhRfR]; wr_omega
    wr_omega
  have hCapN : lhRunSphMain_capN idx st ≤ 4 * S := by
    dsimp only [lhRunSphMain_capN, S, lhRunSphereSize]; wr_omega
  have hCapP : lhRunSphMain_capP idx st ≤ 4 * S := by
    dsimp only [lhRunSphMain_capP, S, lhRunSphereSize]; wr_omega
  have hCapV : lhRunSphMain_capV idx st ≤ 4 * S := by
    dsimp only [lhRunSphMain_capV, S, lhRunSphereSize]; wr_omega
  have hCapE : lhRunSphMain_capE idx st ≤ 4 * S := by
    dsimp only [lhRunSphMain_capE, S, lhRunSphereSize]; wr_omega
  have hSp1 : lhRunBuildChordPiecesSpace idx st ≤ 1700 * S := by
    unfold lhRunBuildChordPiecesSpace; dsimp only; wr_omega
  have hSp2 : lhRunSphSkelSpace (lhRunSphMain_skelIn idx st po remS) ≤ 11000 * S := by
    unfold lhRunSphSkelSpace lhRunSphSkelASpace lhRunSphSkelBSpace lhRunPasteRingSpace
    dsimp only [lhRunSphMain_skelIn]
    rw [lhRunSphMain_skelMap_eq idx st]
    have hP8 : (letterHandlePastesDet (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2
        (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2).length = 8 := rfl
    rw [hP8]
    wr_omega
  have hSp3 : lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n ≤ 781 * S := by
    unfold lhRunSphUnpackSpace; wr_omega
  have hSp5 : lhRunSphCellsSpace (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st)
      (lhRunSphMain_capV idx st) (lhRunSphMain_capE idx st) idx.S.graph.m ≤ 110 * S := by
    unfold lhRunSphCellsSpace; wr_omega
  have hSp7 : lhRunSphLevelsSpace
      (lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 remL) ≤
      (2600 * idx.n + 1800) * S := by
    unfold lhRunSphLevelsSpace lhRunSphLevelStepScratch lhRunSphOneCycleScratch
    dsimp only [lhRunSphMain_levelsIn]
    wr_set nLv := 3 * idx.n + 2
    wr_set cD := 12 * idx.cylEnc.length + 4 * ((Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
      (Transaction.mk (lhRcD idx st 1).rails_S).encode.length) + 4
    wr_set per := 79 + 18 * idx.cylEnc.length + 12 +
      4 * ((Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
        (Transaction.mk (lhRcD idx st 1).rails_S).encode.length) +
      idx.S.graph.n +
      (70 + 4 * (2 * idx.cylEnc.length + 1) +
        8 * (2 * idx.cylEnc.length + ((Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
          (Transaction.mk (lhRcD idx st 1).rails_S).encode.length) + 1)) +
      (cD + 3 * (lhSpD idx st).A_sph.F)
    have hcD_le : cD ≤ 20 * S := by wr_omega
    have hper_le : per ≤ 760 * S := by wr_omega
    have heq : 3 * (nLv * cD) + 3 * (nLv + 1) + nLv * idx.S.graph.n +
        2 * (nLv * idx.S.graph.m) + idx.S.graph.n + idx.S.graph.m + 2 * cD +
        16 * idx.n + nLv * idx.S.graph.n + 2 + nLv * per =
        nLv * (3 * cD + 3 + 2 * idx.S.graph.n + 2 * idx.S.graph.m + per) +
        (idx.S.graph.n + idx.S.graph.m + 2 * cD + 16 * idx.n + 5) := by ring
    have hmul : nLv * (3 * cD + 3 + 2 * idx.S.graph.n + 2 * idx.S.graph.m + per) ≤
        nLv * (830 * S) := Nat.mul_le_mul_left nLv (by wr_omega)
    have h16 : 16 * idx.n ≤ 16 * idx.n * S := Nat.le_mul_of_pos_right _ hS_pos
    have hlin : nLv * (830 * S) + (16 * idx.n * S + 50 * S) =
        (2506 * idx.n + 1710) * S := by
      dsimp only [nLv]; ring
    have h2600 : (2506 * idx.n + 1710) * S ≤ (2600 * idx.n + 1800) * S :=
      Nat.mul_le_mul_right S (by wr_omega)
    wr_omega
  have hFinal : 199 + 1700 * S + 11000 * S + 781 * S + 110 * S + (2600 * idx.n + 1800) * S ≤
      lhRunSphereSpace idx st := by
    unfold lhRunSphereSpace
    change 199 + 1700 * S + 11000 * S + 781 * S + 110 * S + (2600 * idx.n + 1800) * S ≤
      (5000 * idx.n + 20000) * S
    have h199 : 199 ≤ 199 * S := Nat.le_mul_of_pos_right _ hS_pos
    have hsum : 199 * S + 1700 * S + 11000 * S + 781 * S + 110 * S + (2600 * idx.n + 1800) * S =
        (2600 * idx.n + 15590) * S := by ring
    have hle : (2600 * idx.n + 15590) * S ≤ (5000 * idx.n + 20000) * S :=
      Nat.mul_le_mul_right S (by wr_omega)
    wr_omega
  wr_omega

end

end MinorDecomp
