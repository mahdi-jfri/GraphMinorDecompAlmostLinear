/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDefs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereFacts
import MinorDecomp.Nest.BandAlgoLetterHandleCertGiven
import all MinorDecomp.Nest.BandAlgoLetterHostCertHandleMap
import MinorDecomp.Nest.BandAlgoLetterHostCertHandleCells
import MinorDecomp.Nest.BandAlgoGluePlanar2
import all MinorDecomp.Nest.CycleSplit
import Mathlib.Data.List.GetD
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Pure Mathematical Facts Derivation (`BandAlgoLetterHandleRunHostFacts`)

Proves `lhRunHostFacts_of_pre`: derives `LhRunHostFacts idx st`
(`BandAlgoLetterHandleRunHostDefs.lean`) from `idx.ℓ = .handle`, `Lemma107Pre wallBandStepD idx`,
and `lhRunStripPost idx st`, using the handle host certificate (`BandAlgoLetterHandleCertGiven`,
`BandAlgoLetterHostCertHandle`, `BandAlgoLetterHostCertHandleMap`,
`BandAlgoLetterHostCertHandleCells`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
  MinorDecomp.HandleHost MinorDecomp.LetterHostCert MinorDecomp.HandleHostCert

private lemma getD_eq_getElem_zero {l : List ℕ} {i : ℕ} (h : i < l.length) :
    l.getD i 0 = l[i] := List.getD_eq_getElem _ _ h

private lemma lhFarCells_same_eq (cells : List Cell) (fAs : List ℕ) (side otn : List ℕ)
    (mp : ℕ → ℕ) :
    lhFarCells cells fAs fAs side otn mp =
      ((List.range cells.length).filter fun k =>
        decide (side.getD (fAs.getD k 0) 0 = 1)).map fun k =>
          let c := cells.getD k emptyCell
          Cell.mk c.ports c.verts c.edges (mp (otn.getD (fAs.getD k 0) 0)) := by
  unfold lhFarCells
  congr 1
  · funext k; dsimp only; split_ifs <;> rfl
  · congr 1; funext k; simp

private lemma chord_nds_pos {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω) :
    0 < ch.nds.length := by have := ch.hlen; wr_omega

private lemma chord_nds_getD0 {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω) :
    ch.nds.getD 0 0 = ch.startLab := by
  rw [List.getD_eq_getElem _ 0 (chord_nds_pos ch)]; exact ch.hfirst

private lemma getLastD_eq_getElem_last {l : List ℕ} (h : 0 < l.length) :
    l.getLastD 0 = l[l.length - 1] := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp [List.getLastD]
    | cons b r =>
      have ht : 0 < (b :: r).length := by simp
      simpa [List.getLastD] using ih ht

private lemma chord_nds_getLastD {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) : ch.nds.getLastD 0 = ch.endLab := by
  rw [getLastD_eq_getElem_last (chord_nds_pos ch)]
  have hidx : ch.nds.length - 1 = ch.Φ.length := by have := ch.hlen; wr_omega
  have h1 : ch.nds[ch.nds.length - 1]'(by have := ch.hlen; wr_omega) =
      ch.nds[ch.Φ.length]'(by have := ch.hlen; wr_omega) := by congr 1
  exact h1.trans ch.hlast

private lemma lhRunPastePref_succ (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ)) (i : ℕ)
    (hi : i < pcs.length) :
    lhRunPastePref B pcs (i + 1) = letterPasteStepDet (lhRunPastePref B pcs i) pcs[i] := by
  unfold lhRunPastePref
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma lcPeelDet_bounds {M : NodeMap} {C : List (Fin M.F)} (f_side : Fin M.F)
    (hM : M.IsValid) (hχ : M.eulerChar = 2) (hC : M.toMap.IsCycle C) :
    let pl := lcPeelDet M C f_side
    pl.1.F ≤ M.F ∧ pl.2.2.2 < pl.1.F ∧
    pl.2.1.length = M.F ∧ pl.2.2.1.length = M.F ∧
    (∀ u ∈ pl.2.2.1, u < pl.1.F) := by
  have hspec := lcPeelDet_spec hM hχ hC f_side
  have hF_le : (lcPeelDet M C f_side).1.F ≤ M.F := by
    show (keptFlagsBySide M.toMap _).length ≤ M.F
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hsideL : (lcPeelDet M C f_side).2.1.length = M.F := by
    simp [lcPeelDet, lcSideMaskDet]
  have hotnL : (lcPeelDet M C f_side).2.2.1.length = M.F :=
    oldToNewPrefix_length M.toMap _ M.F
  have hotnLt : ∀ u ∈ (lcPeelDet M C f_side).2.2.1, u < (lcPeelDet M C f_side).1.F := by
    intro u hu
    rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
    rw [← List.getD_eq_getElem _ 0 hi]
    exact lcPeelDet_otn_getD_lt hM hχ hC i
  have hbdryLt : (lcPeelDet M C f_side).2.2.2 < (lcPeelDet M C f_side).1.F := by
    obtain ⟨_, ψ, _, hψb⟩ := hspec
    rw [← hψb]; exact (ψ.e _).2
  exact ⟨hF_le, hbdryLt, hsideL, hotnL, hotnLt⟩

private lemma lhRunHost_pasteValid {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ}
    {sph : BandSphere S.graph n} {A : NodeMap} {e : NodeMapIso sph.M A}
    (I : LetterHandleHostInput S Z Vout Eout (sph.transportIso e)) :
    let pcs :=
      [(0, (peelA I).1, lhcRot (peelA I) (letterSeg (XbA I) I.W4.startLab (c0 I)).length),
       (2, (peelRA I).1, lhcRot (peelRA I) (letterSeg (XbA I) I.SA1.startLab (c0 I)).length),
       (10, (peelRB I).1, lhcRot (peelRB I) (letterSeg (XbB I) I.SB1.startLab (c2 I)).length),
       (32, (peelN sph).1, flagN I)]
    LhRunPasteRingValid (skel I) pcs := by
  intro pcs
  obtain ⟨-, ψA, hψA, hψAb⟩ :=
    lcPeelDet_spec (farA I).hM (farA I).hχ (farA I).isCycle (farA I).side
  obtain ⟨-, ψRA, hψRA, hψRAb⟩ :=
    lcPeelDet_spec (farRA I).hM (farRA I).hχ (farRA I).isCycle (farRA I).side
  obtain ⟨-, ψRB, hψRB, hψRBb⟩ :=
    lcPeelDet_spec (farRB I).hM (farRB I).hχ (farRB I).isCycle (farRB I).side
  obtain ⟨-, ψN, hψN, hψNb⟩ :=
    lcPeelDet_spec sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) sph.fOut
  have hNval : (nearOrig sph).IsValid :=
    NodeMap.splitSide_isValid sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n))
  obtain ⟨f_outer, f_rect1, f_rect2, f_open, hfo, hfr1, hfr2, hfop, hB_val, hB_chi, hB_ori,
    hB_node, hS_outer, hS_rect1, hS_rect2, hS_open,
    hne_or1, hne_or2, hne_oo, hne_r1r2, hne_r1o, hne_r2o,
    hl_outer, hl_rect1, hl_rect2, hl_open, _⟩ :=
    handleBandSkelDet_spec (c0 I) (c1 I) (c2 I) (c3 I) (c4 I) (c5 I) (c6 I) (c7 I)
      (sX1 I) (sG1 I) (sX2 I) (sG2 I) (sY1 I) (sG3 I) (sY2 I) (sG4 I)
      (sR1 I) (sL1 I) (sR2 I) (sL2 I) (skel_nodup I)
  -- Paste 1
  let rA := (letterSeg (XbA I) I.W4.startLab (c0 I)).length
  let xA : Fin (farA I).farMap.F := (farA I).farMap.faceStep^[rA] (farA I).bdry
  have hxA_val : (ψA.e xA).1 = lhcRot (peelA I) rA := (lhcRot_eq ψA hψAb rA).symm
  have hxA_labs : (skel I).faceLabs f_outer = (peelA I).1.faceLabs (ψA.e xA) := by
    rw [ψA.faceLabs_eq xA, hl_outer, ((farA I).farMap_bdry_rotate rA).2, farA_ν_rotate I]
  have hdisj1 : ∀ v, (skel I).IsNode v → (peelA I).1.IsNode v →
      some v ∈ (skel I).faceLabs f_outer := by
    intro v hBv hAv; rw [hl_outer]
    exact List.mem_map.mpr ⟨v, paste1_disj I ((hB_node v).mp hBv) ((ψA.isNode_iff v).mp hAv), rfl⟩
  have hA_val := ψA.isValid_of (farA I).farMap_valid
  have hA_simp := (ψA.isSimpleFace_iff xA).mpr ((farA I).farMap_bdry_rotate rA).1
  obtain ⟨inL1, inR1, hvL1, hvR1, hP1_val, hP1_chi, hP1_ori, hP1_node, hP1_L, hP1_R,
    hSF1_L, hSF1_R, hSF1_LR⟩ :=
    lcPasteNDet_spec (r := st1 I) (by rw [hfo, hxA_val]; rfl) hB_val hA_val hS_outer hA_simp
      hxA_labs hdisj1
  -- Paste 2
  let f_rect1_1 := inL1 f_rect1 hne_or1
  let rRA := (letterSeg (XbA I) I.SA1.startLab (c0 I)).length
  let xRA : Fin (farRA I).farMap.F := (farRA I).farMap.faceStep^[rRA] (farRA I).bdry
  have hxRA_val : (ψRA.e xRA).1 = lhcRot (peelRA I) rRA := (lhcRot_eq ψRA hψRAb rRA).symm
  have hxRA_labs : (st1 I).1.faceLabs f_rect1_1 = (peelRA I).1.faceLabs (ψRA.e xRA) := by
    rw [ψRA.faceLabs_eq xRA, (hP1_L f_rect1 hne_or1).1, hl_rect1,
      ((farRA I).farMap_bdry_rotate rRA).2, farRA_ν_rotate I]
  have hdisj2 : ∀ v, (st1 I).1.IsNode v → (peelRA I).1.IsNode v →
      some v ∈ (st1 I).1.faceLabs f_rect1_1 := by
    intro v h1v hRAv; rw [(hP1_L f_rect1 hne_or1).1, hl_rect1]
    have h1' : v ∈ skelLabs I ∨ (farA I).farMap.IsNode v :=
      ((hP1_node v).mp h1v).imp (hB_node v).mp (ψA.isNode_iff v).mp
    exact List.mem_map.mpr ⟨v, paste2_disj I h1' ((ψRA.isNode_iff v).mp hRAv), rfl⟩
  have hRA_val := ψRA.isValid_of (farRA I).farMap_valid
  have hRA_simp := (ψRA.isSimpleFace_iff xRA).mpr ((farRA I).farMap_bdry_rotate rRA).1
  have hq1_eq : f_rect1_1.1 = (st1 I).2.1 2 := (hvL1 _ _).trans (congrArg _ hfr1)
  obtain ⟨inL2, inR2, hvL2, hvR2, hP2_val, hP2_chi, hP2_ori, hP2_node, hP2_L, hP2_R,
    hSF2_L, hSF2_R, hSF2_LR⟩ :=
    lcPasteNDet_spec (r := st2 I) (by rw [hq1_eq, hxRA_val]; rfl) hP1_val hRA_val
      ((hP1_L f_rect1 hne_or1).2.1 hS_rect1) hRA_simp hxRA_labs hdisj2
  -- Paste 3
  let f_rect2_1 := inL1 f_rect2 hne_or2
  have hf_rect2_1_ne : ¬ (st1 I).1.SameFace f_rect1_1 f_rect2_1 := fun h =>
    hne_r1r2 ((hSF1_L f_rect1 hne_or1 f_rect2 hne_or2).mp h)
  let f_rect2_2 := inL2 f_rect2_1 hf_rect2_1_ne
  let rRB := (letterSeg (XbB I) I.SB1.startLab (c2 I)).length
  let xRB : Fin (farRB I).farMap.F := (farRB I).farMap.faceStep^[rRB] (farRB I).bdry
  have hxRB_val : (ψRB.e xRB).1 = lhcRot (peelRB I) rRB := (lhcRot_eq ψRB hψRBb rRB).symm
  have hxRB_labs : (st2 I).1.faceLabs f_rect2_2 = (peelRB I).1.faceLabs (ψRB.e xRB) := by
    rw [ψRB.faceLabs_eq xRB, (hP2_L f_rect2_1 hf_rect2_1_ne).1, (hP1_L f_rect2 hne_or2).1,
      hl_rect2, ((farRB I).farMap_bdry_rotate rRB).2, farRB_ν_rotate I]
  have hdisj3 : ∀ v, (st2 I).1.IsNode v → (peelRB I).1.IsNode v →
      some v ∈ (st2 I).1.faceLabs f_rect2_2 := by
    intro v h2v hRBv
    rw [(hP2_L f_rect2_1 hf_rect2_1_ne).1, (hP1_L f_rect2 hne_or2).1, hl_rect2]
    have h2' : v ∈ skelLabs I ∨ (farA I).farMap.IsNode v ∨ (farRA I).farMap.IsNode v := by
      rcases (hP2_node v).mp h2v with h1v | hRAv
      · rcases (hP1_node v).mp h1v with hBv | hAv
        · exact Or.inl ((hB_node v).mp hBv)
        · exact Or.inr (Or.inl ((ψA.isNode_iff v).mp hAv))
      · exact Or.inr (Or.inr ((ψRA.isNode_iff v).mp hRAv))
    exact List.mem_map.mpr ⟨v, paste3_disj I h2' ((ψRB.isNode_iff v).mp hRBv), rfl⟩
  have hRB_val := ψRB.isValid_of (farRB I).farMap_valid
  have hRB_simp := (ψRB.isSimpleFace_iff xRB).mpr ((farRB I).farMap_bdry_rotate rRB).1
  have hq2_eq : f_rect2_2.1 = (st2 I).2.1 ((st1 I).2.1 10) :=
    (hvL2 _ _).trans (congrArg _ ((hvL1 _ _).trans (congrArg _ hfr2)))
  obtain ⟨inL3, inR3, hvL3, hvR3, hP3_val, hP3_chi, hP3_ori, hP3_node, hP3_L, hP3_R,
    hSF3_L, hSF3_R, hSF3_LR⟩ :=
    lcPasteNDet_spec (r := st3 I) (by rw [hq2_eq, hxRB_val]; rfl) hP2_val hRB_val
      ((hP2_L f_rect2_1 hf_rect2_1_ne).2.1 ((hP1_L f_rect2 hne_or2).2.1 hS_rect2))
      hRB_simp hxRB_labs hdisj3
  -- Paste 4
  let f_open1 := inL1 f_open hne_oo
  have hf_open1_ne : ¬ (st1 I).1.SameFace f_rect1_1 f_open1 := fun h =>
    hne_r1o ((hSF1_L f_rect1 hne_or1 f_open hne_oo).mp h)
  let f_open2 := inL2 f_open1 hf_open1_ne
  have hf_open2_ne : ¬ (st2 I).1.SameFace f_rect2_2 f_open2 := fun h =>
    hne_r2o ((hSF1_L f_rect2 hne_or2 f_open hne_oo).mp
      ((hSF2_L f_rect2_1 hf_rect2_1_ne f_open1 hf_open1_ne).mp h))
  let f_open3 := inL3 f_open2 hf_open2_ne
  obtain ⟨xN, hxN_val, hxN_sf, hxN_S, hxN_labs⟩ := exists_nearFlag (fOut_simple_orig I)
    (ft_labs_orig I) (T := fOpenLabs I) (open_face_eq_ft_reverse I) (three_le_fOpen I) ψN
    (hψN _ _)
  rw [← flagN_eq] at hxN_val
  have hfOut_labs_eq : (st3 I).1.faceLabs f_open3 = (peelN sph).1.faceLabs xN := by
    rw [(hP3_L f_open2 hf_open2_ne).1, (hP2_L f_open1 hf_open1_ne).1, (hP1_L f_open hne_oo).1,
      hl_open, hxN_labs]; rfl
  have hN_val := ψN.isValid_of hNval
  have hq3_eq : f_open3.1 = (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.1 32)) :=
    (hvL3 _ _).trans (congrArg _ ((hvL2 _ _).trans (congrArg _ ((hvL1 _ _).trans
      (congrArg _ hfop)))))
  have hfl_eq : ∀ {M1 M2 : NodeMap} {a : Fin M1.F} {b : Fin M2.F},
      M1.faceLabs a = M2.faceLabs b → M1.faceLength a = M2.faceLength b := fun h => by
    have hL := congrArg List.length h
    simpa [NodeMap.faceLabs, Map.faceFlags] using hL
  refine ⟨hB_val.1, fun i hi => ?_⟩
  have hst1 : lcPasteNDet (skel I) (peelA I).1 0
      (lhcRot (peelA I) (letterSeg (XbA I) I.W4.startLab (c0 I)).length) = st1 I := rfl
  have hst2 : lcPasteNDet (st1 I).1 (peelRA I).1 ((st1 I).2.1 2)
      (lhcRot (peelRA I) (letterSeg (XbA I) I.SA1.startLab (c0 I)).length) = st2 I := rfl
  have hst3 : lcPasteNDet (st2 I).1 (peelRB I).1 ((st2 I).2.1 ((st1 I).2.1 10))
      (lhcRot (peelRB I) (letterSeg (XbB I) I.SB1.startLab (c2 I)).length) = st3 I := rfl
  have hpref0 : lhRunPastePref (skel I) pcs 0 = (skel I, id, []) := rfl
  have hpref1 : lhRunPastePref (skel I) pcs 1 = ((st1 I).1, (st1 I).2.1, [(st1 I).2.2]) := by
    rw [lhRunPastePref_succ _ _ 0 (by simp [pcs]), hpref0]
    simp only [pcs, List.getElem_cons_zero, letterPasteStepDet, List.map, List.nil_append,
      Function.comp_id, id_eq, hst1]
  have hpref2 : lhRunPastePref (skel I) pcs 2 =
      ((st2 I).1, (st2 I).2.1 ∘ (st1 I).2.1, [(st2 I).2.1 ∘ (st1 I).2.2, (st2 I).2.2]) := by
    rw [lhRunPastePref_succ _ _ 1 (by simp [pcs]), hpref1]
    simp only [pcs, List.getElem_cons_succ, List.getElem_cons_zero, letterPasteStepDet,
      List.map, List.nil_append, List.cons_append, hst2]
  have hpref3 : lhRunPastePref (skel I) pcs 3 =
      ((st3 I).1, (st3 I).2.1 ∘ (st2 I).2.1 ∘ (st1 I).2.1,
        [(st3 I).2.1 ∘ (st2 I).2.1 ∘ (st1 I).2.2, (st3 I).2.1 ∘ (st2 I).2.2, (st3 I).2.2]) := by
    rw [lhRunPastePref_succ _ _ 2 (by simp [pcs]), hpref2]
    simp only [pcs, List.getElem_cons_succ, List.getElem_cons_zero, letterPasteStepDet,
      List.map, List.nil_append, List.cons_append, Function.comp_apply]
    rw [hst3]
  have hi4 : i < 4 := hi
  interval_cases i
  · -- i = 0
    rw [hpref0]
    dsimp only [pcs, List.getElem_cons_zero, id]
    have hq0_fin : (⟨0, hfo ▸ f_outer.2⟩ : Fin (skel I).F) = f_outer := Fin.ext hfo.symm
    have hxA_fin : (⟨lhcRot (peelA I) rA, hxA_val ▸ (ψA.e xA).2⟩ : Fin (peelA I).1.F) = ψA.e xA :=
      Fin.ext hxA_val.symm
    refine ⟨hfo ▸ f_outer.2, hxA_val ▸ (ψA.e xA).2, hB_val.1, hA_val.1, ?_, ?_, ?_⟩
    · rw [hq0_fin, hxA_fin]; exact hfl_eq hxA_labs
    · rw [hq0_fin]; exact hS_outer
    · rw [hxA_fin]; exact hA_simp
  · -- i = 1
    rw [hpref1]
    dsimp only [pcs, List.getElem_cons_succ, List.getElem_cons_zero]
    have hq1_fin : (⟨(st1 I).2.1 2, hq1_eq ▸ f_rect1_1.2⟩ : Fin (st1 I).1.F) = f_rect1_1 :=
      Fin.ext hq1_eq.symm
    have hxRA_fin : (⟨lhcRot (peelRA I) rRA, hxRA_val ▸ (ψRA.e xRA).2⟩ : Fin (peelRA I).1.F) =
        ψRA.e xRA := Fin.ext hxRA_val.symm
    refine ⟨hq1_eq ▸ f_rect1_1.2, hxRA_val ▸ (ψRA.e xRA).2, hP1_val.1, hRA_val.1, ?_, ?_, ?_⟩
    · rw [hq1_fin, hxRA_fin]; exact hfl_eq hxRA_labs
    · rw [hq1_fin]; exact (hP1_L f_rect1 hne_or1).2.1 hS_rect1
    · rw [hxRA_fin]; exact hRA_simp
  · -- i = 2
    rw [hpref2]
    dsimp only [pcs, List.getElem_cons_succ, List.getElem_cons_zero, Function.comp_apply]
    have hq2_fin : (⟨(st2 I).2.1 ((st1 I).2.1 10), hq2_eq ▸ f_rect2_2.2⟩ : Fin (st2 I).1.F) =
        f_rect2_2 := Fin.ext hq2_eq.symm
    have hxRB_fin : (⟨lhcRot (peelRB I) rRB, hxRB_val ▸ (ψRB.e xRB).2⟩ : Fin (peelRB I).1.F) =
        ψRB.e xRB := Fin.ext hxRB_val.symm
    refine ⟨hq2_eq ▸ f_rect2_2.2, hxRB_val ▸ (ψRB.e xRB).2, hP2_val.1, hRB_val.1, ?_, ?_, ?_⟩
    · rw [hq2_fin, hxRB_fin]; exact hfl_eq hxRB_labs
    · rw [hq2_fin]; exact (hP2_L f_rect2_1 hf_rect2_1_ne).2.1 ((hP1_L f_rect2 hne_or2).2.1 hS_rect2)
    · rw [hxRB_fin]; exact hRB_simp
  · -- i = 3
    rw [hpref3]
    dsimp only [pcs, List.getElem_cons_succ, List.getElem_cons_zero, Function.comp_apply]
    have hq3_fin : (⟨(st3 I).2.1 ((st2 I).2.1 ((st1 I).2.1 32)), hq3_eq ▸ f_open3.2⟩ :
        Fin (st3 I).1.F) = f_open3 := Fin.ext hq3_eq.symm
    have hxN_fin : (⟨flagN I, hxN_val ▸ xN.2⟩ : Fin (peelN sph).1.F) = xN := Fin.ext hxN_val.symm
    refine ⟨hq3_eq ▸ f_open3.2, hxN_val ▸ xN.2, hP3_val.1, hN_val.1, ?_, ?_, ?_⟩
    · rw [hq3_fin, hxN_fin]; exact hfl_eq hfOut_labs_eq
    · rw [hq3_fin]
      exact (hP3_L f_open2 hf_open2_ne).2.1
        ((hP2_L f_open1 hf_open1_ne).2.1 ((hP1_L f_open hne_oo).2.1 hS_open))
    · rw [hxN_fin]; exact hxN_S

private lemma lhFarCycleDet_four_isCycle {M M' : NodeMap} {fa : Fin M.F} {faN : ℕ}
    {Ω : List ℕ} {Ωlen : ℕ} {ch1 ch2 ch3 ch4 : ℕ × ℕ × List ℕ}
    {W1 W2 W3 W4 : LetterChord M fa Ω}
    (F : FourChordFar W1 W2 W3 W4)
    (hM : M' = M) (hfa : faN = fa.1) (hΩ : Ωlen = Ω.length)
    (h1 : ch1 = (W1.i₁, W1.i₂, W1.Φ.map Fin.val))
    (h2 : ch2 = (W2.i₁, W2.i₂, W2.Φ.map Fin.val))
    (h3 : ch3 = (W3.i₁, W3.i₂, W3.Φ.map Fin.val))
    (h4 : ch4 = (W4.i₁, W4.i₂, W4.Φ.map Fin.val))
    (hfa' : faN < M'.F) :
    M'.toMap.IsCycle (lhFarCycleDet M' ⟨faN, hfa'⟩ Ωlen [ch1, ch2, ch3, ch4]).1 := by
  subst hM hΩ h1 h2 h3 h4
  have hfe : (⟨faN, hfa'⟩ : Fin M'.F) = fa := Fin.ext hfa
  rw [hfe, lhFarCycleDet_four F]
  exact F.isCycle

private lemma lhFarCycleDet_two_isCycle {M M' : NodeMap} {fa : Fin M.F} {faN : ℕ}
    {Ω : List ℕ} {Ωlen : ℕ} {ch1 ch2 : ℕ × ℕ × List ℕ}
    {W1 W2 : LetterChord M fa Ω}
    (F : TwoChordFar W1 W2)
    (hM : M' = M) (hfa : faN = fa.1) (hΩ : Ωlen = Ω.length)
    (h1 : ch1 = (W1.i₁, W1.i₂, W1.Φ.map Fin.val))
    (h2 : ch2 = (W2.i₁, W2.i₂, W2.Φ.map Fin.val))
    (hfa' : faN < M'.F) :
    M'.toMap.IsCycle (lhFarCycleDet M' ⟨faN, hfa'⟩ Ωlen [ch1, ch2]).1 := by
  subst hM hΩ h1 h2
  have hfe : (⟨faN, hfa'⟩ : Fin M'.F) = fa := Fin.ext hfa
  rw [hfe, lhFarCycleDet_two F]
  exact F.isCycle

private lemma lhPeelFarFour_eq {M M' : NodeMap} {fa : Fin M.F} {faN : ℕ}
    {Ω : List ℕ} {Ωlen : ℕ} {ch1 ch2 ch3 ch4 : ℕ × ℕ × List ℕ}
    {W1 W2 W3 W4 : LetterChord M fa Ω}
    (F : FourChordFar W1 W2 W3 W4)
    (hM : M' = M) (hfa : faN = fa.1) (hΩ : Ωlen = Ω.length)
    (h1 : ch1 = (W1.i₁, W1.i₂, W1.Φ.map Fin.val))
    (h2 : ch2 = (W2.i₁, W2.i₂, W2.Φ.map Fin.val))
    (h3 : ch3 = (W3.i₁, W3.i₂, W3.Φ.map Fin.val))
    (h4 : ch4 = (W4.i₁, W4.i₂, W4.Φ.map Fin.val)) :
    (if h : faN < M'.F then
      let tc := lhFarCycleDet M' ⟨faN, h⟩ Ωlen [ch1, ch2, ch3, ch4]
      lcPeelDet M' tc.1 tc.2
     else (M', [], [], 0)) = lcPeelDet M F.C F.side := by
  subst hM hΩ h1 h2 h3 h4
  have hfa' : faN < M'.F := hfa ▸ fa.2
  rw [dite_eq_left hfa']
  have hfe : (⟨faN, hfa'⟩ : Fin M'.F) = fa := Fin.ext hfa
  rw [hfe, lhFarCycleDet_four F]

private lemma lhPeelFarTwo_eq {M M' : NodeMap} {fa : Fin M.F} {faN : ℕ}
    {Ω : List ℕ} {Ωlen : ℕ} {ch1 ch2 : ℕ × ℕ × List ℕ}
    {W1 W2 : LetterChord M fa Ω}
    (F : TwoChordFar W1 W2)
    (hM : M' = M) (hfa : faN = fa.1) (hΩ : Ωlen = Ω.length)
    (h1 : ch1 = (W1.i₁, W1.i₂, W1.Φ.map Fin.val))
    (h2 : ch2 = (W2.i₁, W2.i₂, W2.Φ.map Fin.val)) :
    (if h : faN < M'.F then
      let tc := lhFarCycleDet M' ⟨faN, h⟩ Ωlen [ch1, ch2]
      lcPeelDet M' tc.1 tc.2
     else (M', [], [], 0)) = lcPeelDet M F.C F.side := by
  subst hM hΩ h1 h2
  have hfa' : faN < M'.F := hfa ▸ fa.2
  rw [dite_eq_left hfa']
  have hfe : (⟨faN, hfa'⟩ : Fin M'.F) = fa := Fin.ext hfa
  rw [hfe, lhFarCycleDet_two F]

private lemma lhPeelNear_eq {M M' : NodeMap} {fOut : Fin M.F} {fOutN : ℕ}
    {Γ : List (Fin M.F)} {Γraw : List ℕ}
    (hM : M' = M) (hfOut : fOutN = fOut.1) (hΓ : Γraw = Γ.map Fin.val) :
    (if h : fOutN < M'.F then
      lcPeelDet M' (lcFlagsFin M' Γraw) ⟨fOutN, h⟩
     else (M', [], [], 0)) = lcPeelDet M Γ fOut := by
  subst hM hΓ
  have hfo' : fOutN < M'.F := hfOut ▸ fOut.2
  rw [dite_eq_left hfo']
  have hfe : (⟨fOutN, hfo'⟩ : Fin M'.F) = fOut := Fin.ext hfOut
  rw [hfe, lcFlagsFin_map_val]

private lemma lhRot_congr {pl pl' : NodeMap × List ℕ × List ℕ × ℕ} {k k' : ℕ}
    (hpl : pl' = pl) (hk : k' = k) :
    (if h : pl'.2.2.2 < pl'.1.F then (pl'.1.faceStep^[k'] ⟨pl'.2.2.2, h⟩).1 else 0) =
    lhcRot pl k := by
  subst hpl hk; rfl

private lemma lhAlign_congr {pl pl' : NodeMap × List ℕ × List ℕ × ℕ} {f f' a a' b b' : ℕ}
    (hpl : pl' = pl) (hf : f' = f) (ha : a' = a) (hb : b' = b) :
    (if h : pl'.2.2.1.getD f' 0 < pl'.1.F then
      lcAlignFlag pl'.1 ⟨pl'.2.2.1.getD f' 0, h⟩ a' b' else 0) =
    (if h : pl.2.2.1.getD f 0 < pl.1.F then
      lcAlignFlag pl.1 ⟨pl.2.2.1.getD f 0, h⟩ a b else 0) := by
  subst hpl hf ha hb; rfl

private lemma seg_len_congr {l l' : List ℕ} {a a' b b' : ℕ}
    (hl : l' = l) (ha : a' = a) (hb : b' = b) :
    (letterSeg l' a' b').length = (letterSeg l a b).length := by
  subst hl ha hb; rfl

private lemma head_app_congr {l l' : List ℕ} {x x' : ℕ} (hl : l' = l) (hx : x' = x) :
    (l' ++ [x']).headD 0 = (l ++ [x]).headD 0 := by
  subst hl hx; rfl

private lemma pcs_congr {xA xRA xRB xN : ℕ} {xf : ℕ × ℕ × ℕ × ℕ}
    {fA fA' fRA fRA' fRB fRB' fN fN' : NodeMap × List ℕ × List ℕ × ℕ}
    (hxf : xf = (xA, xRA, xRB, xN)) (hA : fA' = fA) (hRA : fRA' = fRA)
    (hRB : fRB' = fRB) (hN : fN' = fN) :
    (let (a, b, c, d) := xf; [(0, fA'.1, a), (2, fRA'.1, b), (10, fRB'.1, c), (32, fN'.1, d)]) =
    [(0, fA.1, xA), (2, fRA.1, xRA), (10, fRB.1, xRB), (32, fN.1, xN)] := by
  subst hxf hA hRA hRB hN; rfl

private lemma lhFarCells_congr {cs cs' : List Cell} {fAs fAs' fBs fBs' s s' o o' : List ℕ}
    {mp mp' : ℕ → ℕ} (hc : cs' = cs) (hA : fAs' = fAs) (hB : fBs' = fBs)
    (hs : s' = s) (ho : o' = o) (hm : mp' = mp) :
    lhFarCells cs' fAs' fBs' s' o' mp' = lhFarCells cs fAs fBs s o mp := by
  subst hc hA hB hs ho hm; rfl

private lemma letterHandleHostDet_holeIdx (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet)
    (sp : LetterHandleSphereDet) :
    (letterHandleHostDet cr rc rfA rfR sp).holeIdx.1 = 0 := rfl

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleHostDet letterPasteRingDet letterRing8SkelDet
  handleBandSkelDet lcPasteNDet lcPeelDet mkBandSkelDet lhFarCycleDet

private lemma lhRunHost_hLists_aux {idx : Lemma107Idx} {st : LetterHandleStripOut}
    {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere idx.S.graph idx.n}
    {A : NodeMap} {e : NodeMapIso sph.M A}
    (I : LetterHandleHostInput idx.S Z Vout Eout (sph.transportIso e))
    (hm : LetterHandleHostMatch I (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx)
      (lhRfR idx st) (lhSpD idx st)) :
    let cr := letterHandleCropDet idx
    let rc := letterHandleRectDet idx cr st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let idxs := lhRunHostIdxs idx st
    let cs := lhRunHostCorners idx st
    let es := lhRunHostEdgeLists idx st
    0 < sp.W1.nds.length ∧ 0 < sp.W2.nds.length ∧ 0 < sp.W3.nds.length ∧ 0 < sp.W4.nds.length ∧
    0 < (sp.S1 0).nds.length ∧ 0 < (sp.S2 0).nds.length ∧
    0 < (sp.S1 1).nds.length ∧ 0 < (sp.S2 1).nds.length ∧
    idxs.getD 0 0 < (rc 0).inX.length ∧ idxs.getD 1 0 < (rc 0).inX.length ∧
    idxs.getD 2 0 < (rc 1).inX.length ∧ idxs.getD 3 0 < (rc 1).inX.length ∧
    idxs.getD 4 0 < (rc 0).inY.length ∧ idxs.getD 5 0 < (rc 0).inY.length ∧
    idxs.getD 6 0 < (rc 1).inY.length ∧ idxs.getD 7 0 < (rc 1).inY.length ∧
    (sp.Xb 0).idxOf (cs.getD 0 0) < (sp.Xb 0).length ∧
    (sp.Xb 0).idxOf (cs.getD 1 0) < (sp.Xb 0).length ∧
    (sp.Xb 1).idxOf (cs.getD 2 0) < (sp.Xb 1).length ∧
    (sp.Xb 1).idxOf (cs.getD 3 0) < (sp.Xb 1).length ∧
    (sp.Yb 0).idxOf (cs.getD 4 0) < (sp.Yb 0).length ∧
    (sp.Yb 0).idxOf (cs.getD 5 0) < (sp.Yb 0).length ∧
    (sp.Yb 1).idxOf (cs.getD 6 0) < (sp.Yb 1).length ∧
    (sp.Yb 1).idxOf (cs.getD 7 0) < (sp.Yb 1).length ∧
    (sp.Xb 0).idxOf (lhEnd sp.W1) < (sp.Xb 0).length ∧
    (sp.Xb 1).idxOf (lhStart sp.W1) < (sp.Xb 1).length ∧
    (sp.Xb 1).idxOf (lhEnd sp.W2) < (sp.Xb 1).length ∧
    (sp.Yb 0).idxOf (lhStart sp.W2) < (sp.Yb 0).length ∧
    (sp.Yb 0).idxOf (lhEnd sp.W3) < (sp.Yb 0).length ∧
    (sp.Yb 1).idxOf (lhStart sp.W3) < (sp.Yb 1).length ∧
    (sp.Yb 1).idxOf (lhEnd sp.W4) < (sp.Yb 1).length ∧
    (sp.Xb 0).idxOf (lhStart sp.W4) < (sp.Xb 0).length ∧
    (sp.Xb 0).idxOf (lhEnd (sp.S2 0)) < (sp.Xb 0).length ∧
    (sp.Yb 0).idxOf (lhStart (sp.S2 0)) < (sp.Yb 0).length ∧
    (sp.Yb 0).idxOf (lhEnd (sp.S1 0)) < (sp.Yb 0).length ∧
    (sp.Xb 0).idxOf (lhStart (sp.S1 0)) < (sp.Xb 0).length ∧
    (sp.Xb 1).idxOf (lhEnd (sp.S2 1)) < (sp.Xb 1).length ∧
    (sp.Yb 1).idxOf (lhStart (sp.S2 1)) < (sp.Yb 1).length ∧
    (sp.Yb 1).idxOf (lhEnd (sp.S1 1)) < (sp.Yb 1).length ∧
    (sp.Xb 1).idxOf (lhStart (sp.S1 1)) < (sp.Xb 1).length ∧
    (∀ c ∈ cs, c < idx.S.graph.n) ∧
    (∀ u ∈ es.flatten, u < idx.S.graph.n) := by
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  let rfA := lhRfA idx
  let rfR := lhRfR idx st
  let sp := lhSpD idx st
  have hW1s := lhStart_of_matches hm.hW1; have hW1e := lhEnd_of_matches hm.hW1
  have hW2s := lhStart_of_matches hm.hW2; have hW2e := lhEnd_of_matches hm.hW2
  have hW3s := lhStart_of_matches hm.hW3; have hW3e := lhEnd_of_matches hm.hW3
  have hW4s := lhStart_of_matches hm.hW4; have hW4e := lhEnd_of_matches hm.hW4
  have hSA1s := lhStart_of_matches hm.hSA1; have hSA1e := lhEnd_of_matches hm.hSA1
  have hSA2s := lhStart_of_matches hm.hSA2; have hSA2e := lhEnd_of_matches hm.hSA2
  have hSB1s := lhStart_of_matches hm.hSB1; have hSB1e := lhEnd_of_matches hm.hSB1
  have hSB2s := lhStart_of_matches hm.hSB2; have hSB2e := lhEnd_of_matches hm.hSB2
  have hIdxsEq : lhRunHostIdxs idx st =
      [iXA0 I, iXA1 I, iXB0 I, iXB1 I, iYA0 I, iYA1 I, iYB0 I, iYB1 I] := by
    simp only [lhRunHostIdxs, lhHostIdxs, lhRunHostListsIn, lhRunHostEnds,
      List.getD_cons_zero, List.getD_cons_succ, hm.hinXA, hm.hinXB, hm.hinYA, hm.hinYB,
      hW1s, hW1e, hW2s, hW2e, hW3s, hW3e, hW4s, hW4e, hSA1s, hSA1e, hSA2s, hSA2e,
      hSB1s, hSB1e, hSB2s, hSB2e, iXA0, iXA1, iXB0, iXB1, iYA0, iYA1, iYB0, iYB1]
  have hCsEq : lhRunHostCorners idx st =
      [c0 I, c1 I, c2 I, c3 I, c4 I, c5 I, c6 I, c7 I] := by
    unfold lhRunHostCorners lhHostCorners
    dsimp only
    change [(lhRunHostListsIn idx st).inXA.getD ((lhRunHostIdxs idx st).getD 0 0) 0,
            (lhRunHostListsIn idx st).inXA.getD ((lhRunHostIdxs idx st).getD 1 0) 0,
            (lhRunHostListsIn idx st).inXB.getD ((lhRunHostIdxs idx st).getD 2 0) 0,
            (lhRunHostListsIn idx st).inXB.getD ((lhRunHostIdxs idx st).getD 3 0) 0,
            (lhRunHostListsIn idx st).inYA.getD ((lhRunHostIdxs idx st).getD 4 0) 0,
            (lhRunHostListsIn idx st).inYA.getD ((lhRunHostIdxs idx st).getD 5 0) 0,
            (lhRunHostListsIn idx st).inYB.getD ((lhRunHostIdxs idx st).getD 6 0) 0,
            (lhRunHostListsIn idx st).inYB.getD ((lhRunHostIdxs idx st).getD 7 0) 0] = _
    rw [hIdxsEq]
    simp only [lhRunHostListsIn, List.getD_cons_zero, List.getD_cons_succ,
      hm.hinXA, hm.hinXB, hm.hinYA, hm.hinYB,
      getD_eq_getElem_zero (iXA0_lt I), getD_eq_getElem_zero (iXA1_lt I),
      getD_eq_getElem_zero (iXB0_lt I), getD_eq_getElem_zero (iXB1_lt I),
      getD_eq_getElem_zero (iYA0_lt I), getD_eq_getElem_zero (iYA1_lt I),
      getD_eq_getElem_zero (iYB0_lt I), getD_eq_getElem_zero (iYB1_lt I)]
    rfl
  have hEsEq : lhRunHostEdgeLists idx st =
      [sX1 I, sG1 I, sX2 I, sG2 I, sY1 I, sG3 I, sY2 I, sG4 I, sR1 I, sL1 I, sR2 I, sL2 I] := by
    simp only [lhRunHostEdgeLists, hIdxsEq, hCsEq, List.getD_cons_zero, List.getD_cons_succ,
      hm.hinXA, hm.hinXB, hm.hinYA, hm.hinYB, hm.hXbA, hm.hXbB, hm.hYbA, hm.hYbB,
      hm.hW1.2.1, hm.hW2.2.1, hm.hW3.2.1, hm.hW4.2.1,
      hm.hSA1.2.1, hm.hSA2.2.1, hm.hSB1.2.1, hm.hSB2.2.1,
      lcHostSide, lcBankSeg, sX1, sG1, sX2, sG2, sY1, sG3, sY2, sG4, sR1, sL1, sR2, sL2,
      letterSeg, chord_nds_getD0, chord_nds_getLastD]
  have hSkelLabs_lt : ∀ v ∈ skelLabs I, v < idx.S.graph.n := by
    intro v hv
    rcases mem_skelLabs_imp_far I hv with hO | hR1 | hR2
    · exact I.Ma.nodes_lt v ((farA I).farMap_isNode_imp
        (farA_isNode_of_mem_ν I ((mem_fOuterLabs_iff I).mp hO)))
    · exact I.MA.nodes_lt v ((farRA I).farMap_isNode_imp
        (farRA_isNode_of_mem_ν I ((mem_fRect1Labs_iff I).mp hR1)))
    · exact I.MB.nodes_lt v ((farRB I).farMap_isNode_imp
        (farRB_isNode_of_mem_ν I ((mem_fRect2Labs_iff I).mp hR2)))
  have hmem_XbA : ∀ u ∈ I.inXA, (XbA I).idxOf u < (XbA I).length := fun u hu =>
    List.idxOf_lt_length_iff.mpr (by simp [XbA, hu])
  have hmem_XbB : ∀ u ∈ I.inXB, (XbB I).idxOf u < (XbB I).length := fun u hu =>
    List.idxOf_lt_length_iff.mpr (by simp [XbB, hu])
  have hmem_YbA : ∀ u ∈ I.inYA, (YbA I).idxOf u < (YbA I).length := fun u hu =>
    List.idxOf_lt_length_iff.mpr (by simp [YbA, hu])
  have hmem_YbB : ∀ u ∈ I.inYB, (YbB I).idxOf u < (YbB I).length := fun u hu =>
    List.idxOf_lt_length_iff.mpr (by simp [YbB, hu])
  have hc0m : c0 I ∈ I.inXA := List.getElem_mem (iXA0_lt I)
  have hc1m : c1 I ∈ I.inXA := List.getElem_mem (iXA1_lt I)
  have hc2m : c2 I ∈ I.inXB := List.getElem_mem (iXB0_lt I)
  have hc3m : c3 I ∈ I.inXB := List.getElem_mem (iXB1_lt I)
  have hc4m : c4 I ∈ I.inYA := List.getElem_mem (iYA0_lt I)
  have hc5m : c5 I ∈ I.inYA := List.getElem_mem (iYA1_lt I)
  have hc6m : c6 I ∈ I.inYB := List.getElem_mem (iYB0_lt I)
  have hc7m : c7 I ∈ I.inYB := List.getElem_mem (iYB1_lt I)
  dsimp only
  rw [hIdxsEq, hCsEq, hEsEq]
  simp only [List.getD_cons_zero, List.getD_cons_succ, hm.hinXA, hm.hinXB, hm.hinYA, hm.hinYB,
    hm.hXbA, hm.hXbB, hm.hYbA, hm.hYbB,
    hm.hW1.2.1, hm.hW2.2.1, hm.hW3.2.1, hm.hW4.2.1,
    hm.hSA1.2.1, hm.hSA2.2.1, hm.hSB1.2.1, hm.hSB2.2.1,
    hW1s, hW1e, hW2s, hW2e, hW3s, hW3e, hW4s, hW4e,
    hSA1s, hSA1e, hSA2s, hSA2e, hSB1s, hSB1e, hSB2s, hSB2e]
  refine ⟨chord_nds_pos I.W1, chord_nds_pos I.W2, chord_nds_pos I.W3, chord_nds_pos I.W4,
    chord_nds_pos I.SA1, chord_nds_pos I.SA2, chord_nds_pos I.SB1, chord_nds_pos I.SB2,
    iXA0_lt I, iXA1_lt I, iXB0_lt I, iXB1_lt I, iYA0_lt I, iYA1_lt I, iYB0_lt I, iYB1_lt I,
    hmem_XbA _ hc0m, hmem_XbA _ hc1m, hmem_XbB _ hc2m, hmem_XbB _ hc3m,
    hmem_YbA _ hc4m, hmem_YbA _ hc5m, hmem_YbB _ hc6m, hmem_YbB _ hc7m,
    hmem_XbA _ I.W1_ends.2, hmem_XbB _ I.W1_ends.1,
    hmem_XbB _ I.W2_ends.2, hmem_YbA _ I.W2_ends.1,
    hmem_YbA _ I.W3_ends.2, hmem_YbB _ I.W3_ends.1,
    hmem_YbB _ I.W4_ends.2, hmem_XbA _ I.W4_ends.1,
    hmem_XbA _ I.SA2_ends.2, hmem_YbA _ I.SA2_ends.1,
    hmem_YbA _ I.SA1_ends.2, hmem_XbA _ I.SA1_ends.1,
    hmem_XbB _ I.SB2_ends.2, hmem_YbB _ I.SB2_ends.1,
    hmem_YbB _ I.SB1_ends.2, hmem_XbB _ I.SB1_ends.1, ?_, ?_⟩
  · intro c hc; exact hSkelLabs_lt c (by simp only [skelLabs, List.mem_append]; simp [hc])
  · intro u hu; exact hSkelLabs_lt u (by
      simp only [skelLabs, List.mem_append, List.flatten_cons, List.flatten_nil,
        List.append_nil] at hu ⊢
      rcases hu with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h])

private theorem lhRunHostFacts_of_match {idx : Lemma107Idx} {st : LetterHandleStripOut}
    {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere idx.S.graph idx.n}
    {A : NodeMap} {e : NodeMapIso sph.M A}
    (I : LetterHandleHostInput idx.S Z Vout Eout (sph.transportIso e))
    (hm : LetterHandleHostMatch I (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx)
      (lhRfR idx st) (lhSpD idx st))
    (hSphF : LhRunSphereFacts idx st) : LhRunHostFacts idx st := by
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  let rfA := lhRfA idx
  let rfR := lhRfR idx st
  let sp := lhSpD idx st
  -- Abbreviations matching `lhHostMatch`
  have hW1s := lhStart_of_matches hm.hW1; have hW1e := lhEnd_of_matches hm.hW1
  have hW2s := lhStart_of_matches hm.hW2; have hW2e := lhEnd_of_matches hm.hW2
  have hW3s := lhStart_of_matches hm.hW3; have hW3e := lhEnd_of_matches hm.hW3
  have hW4s := lhStart_of_matches hm.hW4; have hW4e := lhEnd_of_matches hm.hW4
  have hSA1s := lhStart_of_matches hm.hSA1; have hSA1e := lhEnd_of_matches hm.hSA1
  have hSA2s := lhStart_of_matches hm.hSA2; have hSA2e := lhEnd_of_matches hm.hSA2
  have hSB1s := lhStart_of_matches hm.hSB1; have hSB1e := lhEnd_of_matches hm.hSB1
  have hSB2s := lhStart_of_matches hm.hSB2; have hSB2e := lhEnd_of_matches hm.hSB2
  -- Corner index and value equalities
  have hIdxsEq : lhRunHostIdxs idx st =
      [iXA0 I, iXA1 I, iXB0 I, iXB1 I, iYA0 I, iYA1 I, iYB0 I, iYB1 I] := by
    simp only [lhRunHostIdxs, lhHostIdxs, lhRunHostListsIn, lhRunHostEnds,
      List.getD_cons_zero, List.getD_cons_succ, hm.hinXA, hm.hinXB, hm.hinYA, hm.hinYB,
      hW1s, hW1e, hW2s, hW2e, hW3s, hW3e, hW4s, hW4e, hSA1s, hSA1e, hSA2s, hSA2e,
      hSB1s, hSB1e, hSB2s, hSB2e, iXA0, iXA1, iXB0, iXB1, iYA0, iYA1, iYB0, iYB1]
  have hCsEq : lhRunHostCorners idx st =
      [c0 I, c1 I, c2 I, c3 I, c4 I, c5 I, c6 I, c7 I] := by
    unfold lhRunHostCorners lhHostCorners
    dsimp only
    change [(lhRunHostListsIn idx st).inXA.getD ((lhRunHostIdxs idx st).getD 0 0) 0,
            (lhRunHostListsIn idx st).inXA.getD ((lhRunHostIdxs idx st).getD 1 0) 0,
            (lhRunHostListsIn idx st).inXB.getD ((lhRunHostIdxs idx st).getD 2 0) 0,
            (lhRunHostListsIn idx st).inXB.getD ((lhRunHostIdxs idx st).getD 3 0) 0,
            (lhRunHostListsIn idx st).inYA.getD ((lhRunHostIdxs idx st).getD 4 0) 0,
            (lhRunHostListsIn idx st).inYA.getD ((lhRunHostIdxs idx st).getD 5 0) 0,
            (lhRunHostListsIn idx st).inYB.getD ((lhRunHostIdxs idx st).getD 6 0) 0,
            (lhRunHostListsIn idx st).inYB.getD ((lhRunHostIdxs idx st).getD 7 0) 0] = _
    rw [hIdxsEq]
    simp only [lhRunHostListsIn, List.getD_cons_zero, List.getD_cons_succ,
      hm.hinXA, hm.hinXB, hm.hinYA, hm.hinYB,
      getD_eq_getElem_zero (iXA0_lt I), getD_eq_getElem_zero (iXA1_lt I),
      getD_eq_getElem_zero (iXB0_lt I), getD_eq_getElem_zero (iXB1_lt I),
      getD_eq_getElem_zero (iYA0_lt I), getD_eq_getElem_zero (iYA1_lt I),
      getD_eq_getElem_zero (iYB0_lt I), getD_eq_getElem_zero (iYB1_lt I)]
    rfl
  have hEsEq : lhRunHostEdgeLists idx st =
      [sX1 I, sG1 I, sX2 I, sG2 I, sY1 I, sG3 I, sY2 I, sG4 I, sR1 I, sL1 I, sR2 I, sL2 I] := by
    simp only [lhRunHostEdgeLists, hIdxsEq, hCsEq, List.getD_cons_zero, List.getD_cons_succ,
      hm.hinXA, hm.hinXB, hm.hinYA, hm.hinYB, hm.hXbA, hm.hXbB, hm.hYbA, hm.hYbB,
      hm.hW1.2.1, hm.hW2.2.1, hm.hW3.2.1, hm.hW4.2.1,
      hm.hSA1.2.1, hm.hSA2.2.1, hm.hSB1.2.1, hm.hSB2.2.1,
      lcHostSide, lcBankSeg, sX1, sG1, sX2, sG2, sY1, sG3, sY2, sG4, sR1, sL1, sR2, sL2,
      letterSeg, chord_nds_getD0, chord_nds_getLastD]
  have hBeq : lhRunHostB idx st = skel I := by
    unfold lhRunHostB skel handleBandSkelDet
    simp only [hCsEq, hEsEq]
  -- Four peels equal `peelA I`, `peelRA I`, `peelRB I`, `peelN sph`
  have hFarA_eq : lhRunHostFarA idx st = peelA I :=
    lhPeelFarFour_eq (farA I) hm.hMa hm.hfa hm.hΩc
      (chd_of_matches hm.hW1) (chd_of_matches hm.hW2)
      (chd_of_matches hm.hW3) (chd_of_matches hm.hW4)
  have hFarRA_eq : lhRunHostFarR idx st 0 = peelRA I :=
    lhPeelFarTwo_eq (farRA I) hm.hMA hm.hfA hm.hΛA
      (chd_of_matches hm.hSA2) (chd_of_matches hm.hSA1)
  have hFarRB_eq : lhRunHostFarR idx st 1 = peelRB I :=
    lhPeelFarTwo_eq (farRB I) hm.hMB hm.hfB hm.hΛB
      (chd_of_matches hm.hSB2) (chd_of_matches hm.hSB1)
  have hNear_eq : lhRunHostNear idx st = peelN sph :=
    lhPeelNear_eq hm.hsM hm.hfOut hm.hΓ
  have hXFlags_eq : lhRunHostXFlags idx st =
      (lhcRot (peelA I) (letterSeg (XbA I) I.W4.startLab (c0 I)).length,
       lhcRot (peelRA I) (letterSeg (XbA I) I.SA1.startLab (c0 I)).length,
       lhcRot (peelRB I) (letterSeg (XbB I) I.SB1.startLab (c2 I)).length,
       flagN I) := by
    unfold lhRunHostXFlags
    dsimp only
    have hc0 : (lhRunHostCorners idx st).getD 0 0 = c0 I := by rw [hCsEq]; rfl
    have hc1 : (lhRunHostCorners idx st).getD 1 0 = c1 I := by rw [hCsEq]; rfl
    have hc2 : (lhRunHostCorners idx st).getD 2 0 = c2 I := by rw [hCsEq]; rfl
    have hc4 : (lhRunHostCorners idx st).getD 4 0 = c4 I := by rw [hCsEq]; rfl
    have hsR1 : (lhRunHostEdgeLists idx st).getD 8 [] = sR1 I := by rw [hEsEq]; rfl
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact lhRot_congr hFarA_eq (seg_len_congr hm.hXbA hW4s hc0)
    · exact lhRot_congr hFarRA_eq (seg_len_congr hm.hXbA hSA1s hc0)
    · exact lhRot_congr hFarRB_eq (seg_len_congr hm.hXbB hSB1s hc2)
    · exact lhAlign_congr hNear_eq hm.hfOut hc1 (head_app_congr hsR1 hc4)
  have hPcs_eq : lhRunHostPcs idx st =
      [(0, (peelA I).1, lhcRot (peelA I) (letterSeg (XbA I) I.W4.startLab (c0 I)).length),
       (2, (peelRA I).1, lhcRot (peelRA I) (letterSeg (XbA I) I.SA1.startLab (c0 I)).length),
       (10, (peelRB I).1, lhcRot (peelRB I) (letterSeg (XbB I) I.SB1.startLab (c2 I)).length),
       (32, (peelN sph).1, flagN I)] :=
    pcs_congr hXFlags_eq hFarA_eq hFarRA_eq hFarRB_eq hNear_eq
  have hPastes_eq : letterPasteRingDet (lhRunHostB idx st) (lhRunHostPcs idx st) = pastes I :=
    congrArg₂ letterPasteRingDet hBeq hPcs_eq
  obtain ⟨D, hDM, hDout, hDhole, _, _, _, _⟩ := exists_handleHostMapData I
  -- Build `LhRunHostFacts`
  refine ⟨lhRunHost_hLists_aux I hm, ?_, ?_, ?_, ?_, ?_⟩
  · -- hFarA
    dsimp only
    have hfa : sp.fa < rfA.M.F := by rw [hm.hMa, hm.hfa]; exact I.fa.2
    refine ⟨hfa, ?_⟩
    have hpb := lcPeelDet_bounds (farA I).side (farA I).hM (farA I).hχ (farA I).isCycle
    have hΩpos : 0 < I.Ωa.length := by
      have := I.W1.hi₁; wr_omega
    have hfa_ch : ∀ c ∈ lhRunHostFarAChs sp,
        c.1 < sp.Ωc.length ∧ c.2.1 < sp.Ωc.length ∧ ∀ z ∈ c.2.2, z < rfA.M.F := by
      intro c hc
      simp only [lhRunHostFarAChs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rw [hm.hMa, hm.hΩc]
      rcases hc with rfl | rfl | rfl | rfl
      · rw [chd_of_matches hm.hW1]; exact ⟨I.W1.hi₁, I.W1.hi₂, fun z hz => by
          rcases List.mem_map.mp hz with ⟨w0, _, rfl⟩; exact w0.2⟩
      · rw [chd_of_matches hm.hW2]; exact ⟨I.W2.hi₁, I.W2.hi₂, fun z hz => by
          rcases List.mem_map.mp hz with ⟨w0, _, rfl⟩; exact w0.2⟩
      · rw [chd_of_matches hm.hW3]; exact ⟨I.W3.hi₁, I.W3.hi₂, fun z hz => by
          rcases List.mem_map.mp hz with ⟨w0, _, rfl⟩; exact w0.2⟩
      · rw [chd_of_matches hm.hW4]; exact ⟨I.W4.hi₁, I.W4.hi₂, fun z hz => by
          rcases List.mem_map.mp hz with ⟨w0, _, rfl⟩; exact w0.2⟩
    refine ⟨hm.hMa ▸ (farA I).hM, hm.hMa ▸ (farA I).hχ, hm.hΩc ▸ hΩpos, hfa_ch, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lhFarCycleDet_four_isCycle (farA I) hm.hMa hm.hfa hm.hΩc
        (chd_of_matches hm.hW1) (chd_of_matches hm.hW2)
        (chd_of_matches hm.hW3) (chd_of_matches hm.hW4) hfa
    · rw [hFarA_eq, hm.hMa]; exact hpb.1
    · rw [hFarA_eq]; exact hpb.2.1
    · rw [hFarA_eq, hm.hMa]; exact hpb.2.2.1
    · rw [hFarA_eq, hm.hMa]; exact hpb.2.2.2.1
    · rw [hFarA_eq]; exact hpb.2.2.2.2
    · rw [hm.hfsite, hm.hMa]; exact I.fsite.2
    · rw [hm.hMaFaceAs, hm.hMaCells]; simp
    · rw [hm.hMaFaceBs, hm.hMaCells]; simp
    · intro u hu; rw [hm.hMaFaceAs] at hu; rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
      rw [hm.hMa]; exact (I.Ma.refs k).faceA.2
    · intro u hu; rw [hm.hMaFaceBs] at hu; rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
      rw [hm.hMa]; exact (I.Ma.refs k).faceB.2
  · -- hFarR
    intro φ
    rcases (show φ = 0 ∨ φ = 1 by wr_omega) with rfl | rfl
    · dsimp only
      have hfr : (rc 0).f_rect < (rfR 0).M.F := by rw [hm.hMA, hm.hfA]; exact I.fA.2
      refine ⟨hfr, ?_⟩
      have hpb := lcPeelDet_bounds (farRA I).side (farRA I).hM (farRA I).hχ (farRA I).isCycle
      have hΛpos : 0 < I.ΩA.length := by have := I.SA1.hi₁; wr_omega
      have hfr_ch : ∀ c ∈ lhRunHostFarRChs sp 0,
          c.1 < (sp.Λ 0).length ∧ c.2.1 < (sp.Λ 0).length ∧ ∀ z ∈ c.2.2, z < (rfR 0).M.F := by
        intro c hc
        simp only [lhRunHostFarRChs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rw [hm.hMA, hm.hΛA]
        rcases hc with rfl | rfl
        · rw [chd_of_matches hm.hSA2]; exact ⟨I.SA2.hi₁, I.SA2.hi₂, fun z hz => by
            rcases List.mem_map.mp hz with ⟨w0, _, rfl⟩; exact w0.2⟩
        · rw [chd_of_matches hm.hSA1]; exact ⟨I.SA1.hi₁, I.SA1.hi₂, fun z hz => by
            rcases List.mem_map.mp hz with ⟨w0, _, rfl⟩; exact w0.2⟩
      refine ⟨hm.hMA ▸ (farRA I).hM, hm.hMA ▸ (farRA I).hχ, hm.hΛA ▸ hΛpos, hfr_ch, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact lhFarCycleDet_two_isCycle (farRA I) hm.hMA hm.hfA hm.hΛA
          (chd_of_matches hm.hSA2) (chd_of_matches hm.hSA1) hfr
      · rw [hFarRA_eq, hm.hMA]; exact hpb.1
      · rw [hFarRA_eq]; exact hpb.2.1
      · rw [hFarRA_eq, hm.hMA]; exact hpb.2.2.1
      · rw [hFarRA_eq, hm.hMA]; exact hpb.2.2.2.1
      · rw [hFarRA_eq]; exact hpb.2.2.2.2
      · rw [hm.hMAFaceAs, hm.hMACells]; simp
      · rw [hm.hMAFaceBs, hm.hMACells]; simp
      · intro u hu; rw [hm.hMAFaceAs] at hu; rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
        rw [hm.hMA]; exact (I.MA.refs k).faceA.2
      · intro u hu; rw [hm.hMAFaceBs] at hu; rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
        rw [hm.hMA]; exact (I.MA.refs k).faceB.2
    · dsimp only
      have hfr : (rc 1).f_rect < (rfR 1).M.F := by rw [hm.hMB, hm.hfB]; exact I.fB.2
      refine ⟨hfr, ?_⟩
      have hpb := lcPeelDet_bounds (farRB I).side (farRB I).hM (farRB I).hχ (farRB I).isCycle
      have hΛpos : 0 < I.ΩB.length := by have := I.SB1.hi₁; wr_omega
      have hfr_ch : ∀ c ∈ lhRunHostFarRChs sp 1,
          c.1 < (sp.Λ 1).length ∧ c.2.1 < (sp.Λ 1).length ∧ ∀ z ∈ c.2.2, z < (rfR 1).M.F := by
        intro c hc
        simp only [lhRunHostFarRChs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rw [hm.hMB, hm.hΛB]
        rcases hc with rfl | rfl
        · rw [chd_of_matches hm.hSB2]; exact ⟨I.SB2.hi₁, I.SB2.hi₂, fun z hz => by
            rcases List.mem_map.mp hz with ⟨w0, _, rfl⟩; exact w0.2⟩
        · rw [chd_of_matches hm.hSB1]; exact ⟨I.SB1.hi₁, I.SB1.hi₂, fun z hz => by
            rcases List.mem_map.mp hz with ⟨w0, _, rfl⟩; exact w0.2⟩
      refine ⟨hm.hMB ▸ (farRB I).hM, hm.hMB ▸ (farRB I).hχ, hm.hΛB ▸ hΛpos, hfr_ch, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact lhFarCycleDet_two_isCycle (farRB I) hm.hMB hm.hfB hm.hΛB
          (chd_of_matches hm.hSB2) (chd_of_matches hm.hSB1) hfr
      · rw [hFarRB_eq, hm.hMB]; exact hpb.1
      · rw [hFarRB_eq]; exact hpb.2.1
      · rw [hFarRB_eq, hm.hMB]; exact hpb.2.2.1
      · rw [hFarRB_eq, hm.hMB]; exact hpb.2.2.2.1
      · rw [hFarRB_eq]; exact hpb.2.2.2.2
      · rw [hm.hMBFaceAs, hm.hMBCells]; simp
      · rw [hm.hMBFaceBs, hm.hMBCells]; simp
      · intro u hu; rw [hm.hMBFaceAs] at hu; rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
        rw [hm.hMB]; exact (I.MB.refs k).faceA.2
      · intro u hu; rw [hm.hMBFaceBs] at hu; rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
        rw [hm.hMB]; exact (I.MB.refs k).faceB.2
  · -- hNear
    dsimp only
    have hpb := lcPeelDet_bounds sph.fOut sph.valid sph.sphere
      (sph.Γ_cyc (BandSphere.top idx.n))
    have hfOut_near_lt : (peelN sph).2.2.1.getD sph.fOut.1 0 <
        (peelN sph).1.F :=
      lcPeelDet_otn_getD_lt sph.valid sph.sphere
        (sph.Γ_cyc (BandSphere.top idx.n)) _
    refine ⟨hSphF.hfOut_lt, hSphF.hA_valid, hSphF.hA_chi, hSphF.hΓ_len,
      hSphF.hΓ_lt (3 * idx.n + 1) (by wr_omega), hSphF.hΓ_cyc (3 * idx.n + 1) (by wr_omega),
      ?_, ?_, ?_, ?_, ?_, ?_, hSphF.hsphFaceAs_len, hSphF.hsphFaceAs_lt⟩
    · rw [hNear_eq, hm.hsM]; exact hpb.1
    · rw [hNear_eq, hm.hfOut]; exact hfOut_near_lt
    · rw [hNear_eq]; exact hpb.2.1
    · rw [hNear_eq, hm.hsM]; exact hpb.2.2.1
    · rw [hNear_eq, hm.hsM]; exact hpb.2.2.2.1
    · rw [hNear_eq]; exact hpb.2.2.2.2
  · -- hPaste
    dsimp only
    have hVal := lhRunHost_pasteValid I
    have hH_det := letterHandleHostDet_H I hm
    have hTop_eq : lhRunHostTopNodes idx st = sph.topList := by
      have htop : 3 * idx.n + 1 = sp.lv.Γ.length - 1 := by rw [hSphF.hΓ_len]; wr_omega
      have hΓ' : sp.lv.Γ.getD (3 * idx.n + 1) [] =
          (sph.Γ (BandSphere.top idx.n)).map Fin.val := by
        rw [htop]; exact hm.hΓ
      exact (congrArg₂ lhRunHostTopNodesOf hm.hsM hΓ').trans (topNodes_eq sph)
    have hmp0 : (letterPasteRingDet (lhRunHostB idx st) (lhRunHostPcs idx st)).2.2.getD 0 id =
        liftP I 0 := congrArg (fun r => r.2.2.getD 0 id) hPastes_eq
    have hmp1 : (letterPasteRingDet (lhRunHostB idx st) (lhRunHostPcs idx st)).2.2.getD 1 id =
        liftP I 1 := congrArg (fun r => r.2.2.getD 1 id) hPastes_eq
    have hmp2 : (letterPasteRingDet (lhRunHostB idx st) (lhRunHostPcs idx st)).2.2.getD 2 id =
        liftP I 2 := congrArg (fun r => r.2.2.getD 2 id) hPastes_eq
    have hmp3 : (letterPasteRingDet (lhRunHostB idx st) (lhRunHostPcs idx st)).2.2.getD 3 id =
        liftP I 3 := congrArg (fun r => r.2.2.getD 3 id) hPastes_eq
    have hRest_eq : lhRunHostRestCells idx st =
        (((List.range sph.cells.length).filter fun k =>
            decide ((peelN sph).2.1.getD
              (((List.finRange sph.cells.length).map fun t =>
                (sph.refs t).faceA.1).getD k 0) 0 = 1)).map
            (fun k =>
              let c := sph.cells.getD k emptyCell
              Cell.mk c.ports c.verts c.edges (liftP I 3 ((peelN sph).2.2.1.getD
                (((List.finRange sph.cells.length).map fun t =>
                  (sph.refs t).faceA.1).getD k 0) 0))) ++
          lhFarCells I.Ma.cells
            ((List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceA.1)
            ((List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceB.1)
            (peelA I).2.1 (peelA I).2.2.1 (liftP I 0) ++
          lhFarCells I.MA.cells
            ((List.finRange I.MA.cells.length).map fun k => (I.MA.refs k).faceA.1)
            ((List.finRange I.MA.cells.length).map fun k => (I.MA.refs k).faceB.1)
            (peelRA I).2.1 (peelRA I).2.2.1 (liftP I 1) ++
          lhFarCells I.MB.cells
            ((List.finRange I.MB.cells.length).map fun k => (I.MB.refs k).faceA.1)
            ((List.finRange I.MB.cells.length).map fun k => (I.MB.refs k).faceB.1)
            (peelRB I).2.1 (peelRB I).2.2.1 (liftP I 2)) := by
      have hN := (lhFarCells_congr hm.hsCells hm.hsFaceAs hm.hsFaceAs
        (congrArg (fun p => p.2.1) hNear_eq) (congrArg (fun p => p.2.2.1) hNear_eq) hmp3).trans
        (lhFarCells_same_eq _ _ _ _ _)
      have hA := lhFarCells_congr hm.hMaCells hm.hMaFaceAs hm.hMaFaceBs
        (congrArg (fun p => p.2.1) hFarA_eq) (congrArg (fun p => p.2.2.1) hFarA_eq) hmp0
      have hRA := lhFarCells_congr hm.hMACells hm.hMAFaceAs hm.hMAFaceBs
        (congrArg (fun p => p.2.1) hFarRA_eq) (congrArg (fun p => p.2.2.1) hFarRA_eq) hmp1
      have hRB := lhFarCells_congr hm.hMBCells hm.hMBFaceAs hm.hMBFaceBs
        (congrArg (fun p => p.2.1) hFarRB_eq) (congrArg (fun p => p.2.2.1) hFarRB_eq) hmp2
      exact congrArg₂ List.append
        (congrArg₂ List.append (congrArg₂ List.append hN hA) hRA) hRB
    have hOuter_eq :
        ((letterPasteRingDet (lhRunHostB idx st) (lhRunHostPcs idx st)).2.2.getD 0 id)
          ((lhRunHostFarA idx st).2.2.1.getD cr.ring.outer_out 0) =
        liftP I 0 ((peelA I).2.2.1.getD I.fsite.1 0) :=
      congrFun hmp0 _ |>.trans (congrArg (liftP I 0)
        (congrArg₂ (fun l k => l.getD k 0) (congrArg (fun p => p.2.2.1) hFarA_eq) hm.hfsite))
    have hHoleF_eq :
        ((letterPasteRingDet (lhRunHostB idx st) (lhRunHostPcs idx st)).2.2.getD 3 id)
          (lhRunHostNear idx st).2.2.2 =
        liftP I 3 (peelN sph).2.2.2 :=
      congrFun hmp3 _ |>.trans (congrArg (liftP I 3) (congrArg (fun p => p.2.2.2) hNear_eq))
    have hM_eq : (letterPasteRingDet (lhRunHostB idx st) (lhRunHostPcs idx st)).1 = (pastes I).1 :=
      congrArg Prod.fst hPastes_eq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hBeq, hPcs_eq]; exact hVal
    · refine hH_det.trans ?_
      unfold hostH lhHostRend
      dsimp only
      rw [hM_eq, hOuter_eq, hHoleF_eq, hTop_eq, hRest_eq]
    · exact letterHandleHostDet_holeIdx _ _ _ _ _
    · rw [hOuter_eq, hM_eq, ← hDout, ← hDM]; exact D.outer.2
    · rw [hHoleF_eq, hM_eq, ← hDhole, ← hDM]; exact D.hole.2
  · -- hStarts
    dsimp only
    rw [hW4s, hSA1s, hSB1s]
    refine ⟨?_, ?_, ?_⟩
    · exact I.Ma.nodes_lt _ ⟨I.W4.Φ[0]'I.W4.hΦ,
        (I.W4.hlab ⟨0, I.W4.hΦ⟩).1.trans (congrArg some I.W4.hfirst)⟩
    · exact I.MA.nodes_lt _ ⟨I.SA1.Φ[0]'I.SA1.hΦ,
        (I.SA1.hlab ⟨0, I.SA1.hΦ⟩).1.trans (congrArg some I.SA1.hfirst)⟩
    · exact I.MB.nodes_lt _ ⟨I.SB1.Φ[0]'I.SB1.hΦ,
        (I.SB1.hlab ⟨0, I.SB1.hΦ⟩).1.trans (congrArg some I.SB1.hfirst)⟩

public section

/-- **Stage (e) pure facts derivation (`lhRunHostFacts_of_pre`):** from `idx.ℓ = .handle`,
`Lemma107Pre wallBandStepD idx`, and `lhRunStripPost idx st`, derives every pure mathematical
precondition in `LhRunHostFacts idx st`. -/
theorem lhRunHostFacts_of_pre (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) : LhRunHostFacts idx st := by
  have hSphF := lhRunSphereFacts_of idx hℓ hpre hst
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  obtain ⟨pc⟩ := lhPasteCert_nonempty hrun
  exact lhRunHostFacts_of_match (lhHostInput pc) (lhHostMatch pc) hSphF

end

end MinorDecomp
