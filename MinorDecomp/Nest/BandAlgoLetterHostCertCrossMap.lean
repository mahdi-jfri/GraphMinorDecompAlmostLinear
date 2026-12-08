/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHostCertCross
import all MinorDecomp.Nest.CycleSplit
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# The host of a crosscap band, from the program's map: the pasted map

The proof of the host of a crosscap (`buildCrossHostMap`) pastes three pieces into the faces of
the skeleton: the far side of the annulus, the middle of the rectangle, and the near side of the
sphere. It gives the pasted map with its embeddings of the pieces (`CrossHostMapData`). Here we
take the same steps with the objects of the program: the skeleton `skel I`, the cuts `peelA I`,
`peelR I` and `peelN sph`, and the pastes `st1 I`, `st2 I`, `st3 I`. The result
(`exists_crossHostMapData`) is a `CrossHostMapData I` whose map is the map of the program and
whose embeddings take the values of the flag tables of the program.

1. *The near side.* The steps for both kinds are in `BandAlgoLetterHostCertNear.lean`. Here the
   outside face reads `I.ft` (`ft_labs_orig`), and the flag of the program is the flag `nearFlag`
   at the first two nodes of the opening face (`flagN_eq`).
2. *The pasted map* (`exists_crossHostMapData`).
-/

namespace MinorDecomp.CrossHostCert

open MinorDecomp MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.LetterHostCert

public section

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  {A : NodeMap} {e : NodeMapIso sph.M A}
  (I : LetterCrossHostInput S Z Vout Eout (sph.transportIso e))

/-! ## 1. The near side -/

/-- The outside face of `sph` reads the list `I.ft`, in one of two directions. -/
theorem ft_labs_orig : ∃ r, sph.M.faceLabs sph.fOut = (I.ft.rotate r).map some ∨
    sph.M.faceLabs sph.fOut = (I.ft.rotate r).reverse.map some :=
  faceLabs_fOut_orig e (L := I.ft) I.ft_labs

include I in
theorem fOut_simple_orig : sph.M.IsSimpleFace sph.fOut :=
  (e.isSimpleFace_iff sph.fOut).mp I.sph_fOut_simple

/-- The opening face has at least the four corners. -/
theorem three_le_fOpen : 3 ≤ I.fOpenLabs.length := by
  simp only [LetterCrossHostInput.fOpenLabs, List.length_append, List.length_cons,
    List.length_nil]
  wr_omega

private theorem getD_one_open (a b : ℕ) (l rest : List ℕ) :
    (a :: (l ++ b :: rest)).getD 1 0 = (l ++ [b]).headD 0 := by
  cases l <;> rfl

/-- The flag at which the program pastes the near side starts at the first two nodes of the
opening face. -/
theorem flagN_eq : flagN I = nearFlag sph (I.fOpenLabs.getD 0 0) (I.fOpenLabs.getD 1 0) := by
  unfold flagN LetterCrossHostInput.fOpenLabs
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_zero,
    getD_one_open]

/-! ## 2. The pasted map -/

private lemma abstract_goal {P : Prop} (h : ∀ G : Prop, G = P → G) : P := h P rfl

/-- **The pasted map of the program** (`buildCrossHostMap`, with the objects of the program):
there is a `CrossHostMapData I` whose map is the map of the program, and whose outer face, hole
and embeddings take the values of the flag tables of the program. -/
theorem exists_crossHostMapData :
    ∃ D : LetterCrossHostInput.CrossHostMapData I, D.M = (st3 I).1 ∧
      D.outer.1 = (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.2 ((peelA I).2.2.1.getD I.fsite.1 0))) ∧
      D.hole.1 = (st3 I).2.2 (peelN sph).2.2.2 ∧
      (∀ f h1 h2, (D.embNear f h1 h2).1 = (st3 I).2.2 ((peelN sph).2.2.1.getD (e.e.symm f).1 0)) ∧
      (∀ f hf, (D.embFarA f hf).1 =
        (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.2 ((peelA I).2.2.1.getD f.1 0)))) ∧
      (∀ f hf, (D.embFarR f hf).1 = (st3 I).2.1 ((st2 I).2.2 ((peelR I).2.2.1.getD f.1 0))) := by
  refine abstract_goal fun Goal hGoal => ?_
  -- 0. The three cuts of the program, each isomorphic to the cut of the proof, and the skeleton
  obtain ⟨-, ψA, hψA, hψAb⟩ :=
    lcPeelDet_spec I.farA.hM I.farA.hχ I.farA.isCycle I.farA.side
  obtain ⟨-, ψR, hψR, hψRb⟩ :=
    lcPeelDet_spec I.farR.hM I.farR.hχ I.farR.isCycle I.farR.side
  obtain ⟨-, ψN, hψN, hψNb⟩ :=
    lcPeelDet_spec sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) sph.fOut
  have hNval : (nearOrig sph).IsValid :=
    NodeMap.splitSide_isValid sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n))
  have hNχ : (nearOrig sph).eulerChar = 2 :=
    NodeMap.splitSide_eulerChar_eq_two sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n))
  obtain ⟨f_outer, f_rect, f_open, hsk⟩ :=
    crosscapBandSkelDet_spec I.c0 I.c1 I.c2 I.c3 I.sX I.sG1 I.sY I.sG2 I.sR I.sL I.skel_nodup
  have hsk1 := hsk.2.2.2.2.2.2.2
  have hsk2 := hsk1.2.2.2.2.2.2
  obtain ⟨hfo, hfr, hfop, hB_val, hB_chi, hB_nonori, hB_node, -⟩ := hsk
  obtain ⟨hS_outer, hS_rect, hS_open, hne_or, hne_oo, hne_ro, -⟩ := hsk1
  obtain ⟨hl_outer, hl_rect, hl_open, -⟩ := hsk2
  -- 1. Paste 1: the far side of the annulus into the face `0`
  let rA := (letterSeg I.Xb I.W2.startLab I.c0).length
  let xA : Fin I.farA.farMap.F := I.farA.farMap.faceStep^[rA] I.farA.bdry
  have hxA_val : (ψA.e xA).1 = lhcRot (peelA I) rA := (lhcRot_eq ψA hψAb rA).symm
  have hxA_labs : (skel I).faceLabs f_outer = (peelA I).1.faceLabs (ψA.e xA) := by
    rw [ψA.faceLabs_eq xA, hl_outer, (I.farA.farMap_bdry_rotate rA).2, I.farA_ν_rotate]
  have hdisj1 : ∀ v, (skel I).IsNode v → (peelA I).1.IsNode v →
      some v ∈ (skel I).faceLabs f_outer := by
    intro v hBv hAv
    rw [hl_outer]
    exact List.mem_map.mpr ⟨v, I.paste1_disj ((hB_node v).mp hBv) ((ψA.isNode_iff v).mp hAv), rfl⟩
  obtain ⟨inL1, inR1, hp1⟩ :=
    lcPasteNDet_spec (r := st1 I) (by rw [hfo, hxA_val]; rfl) hB_val
      (ψA.isValid_of I.farA.farMap_valid) hS_outer
      ((ψA.isSimpleFace_iff xA).mpr (I.farA.farMap_bdry_rotate rA).1) hxA_labs hdisj1
  have hp1b := hp1.2.2.2.2.2.2
  obtain ⟨hvL1, hvR1, hP1_val, hP1_chi, hP1_ori, hP1_node, -⟩ := hp1
  obtain ⟨hP1_L, hP1_R, hSF1_L, hSF1_R, hSF1_LR⟩ := hp1b
  -- 2. Paste 2: the middle of the rectangle into the face `2`
  let f_rect1 := inL1 f_rect hne_or
  let rR := (letterSeg I.Xb I.S1.startLab I.c0).length
  let xR : Fin I.farR.farMap.F := I.farR.farMap.faceStep^[rR] I.farR.bdry
  have hxR_val : (ψR.e xR).1 = lhcRot (peelR I) rR := (lhcRot_eq ψR hψRb rR).symm
  have hxR_labs : (st1 I).1.faceLabs f_rect1 = (peelR I).1.faceLabs (ψR.e xR) := by
    rw [ψR.faceLabs_eq xR, (hP1_L f_rect hne_or).1, hl_rect, (I.farR.farMap_bdry_rotate rR).2,
      I.farR_ν_rotate]
  have hdisj2 : ∀ v, (st1 I).1.IsNode v → (peelR I).1.IsNode v →
      some v ∈ (st1 I).1.faceLabs f_rect1 := by
    intro v h1v hRv
    rw [(hP1_L f_rect hne_or).1, hl_rect]
    have h1' : v ∈ I.skelLabs ∨ I.farA.farMap.IsNode v :=
      ((hP1_node v).mp h1v).imp (hB_node v).mp (ψA.isNode_iff v).mp
    exact List.mem_map.mpr ⟨v, I.paste2_disj h1' ((ψR.isNode_iff v).mp hRv), rfl⟩
  obtain ⟨inL2, inR2, hp2⟩ :=
    lcPasteNDet_spec (r := st2 I)
      (by rw [show f_rect1.1 = (st1 I).2.1 2 from (hvL1 _ _).trans (congrArg _ hfr), hxR_val]
          rfl)
      hP1_val (ψR.isValid_of I.farR.farMap_valid) ((hP1_L f_rect hne_or).2.1 hS_rect)
      ((ψR.isSimpleFace_iff xR).mpr (I.farR.farMap_bdry_rotate rR).1) hxR_labs hdisj2
  have hp2b := hp2.2.2.2.2.2.2
  obtain ⟨hvL2, hvR2, hP2_val, hP2_chi, hP2_ori, hP2_node, -⟩ := hp2
  obtain ⟨hP2_L, hP2_R, hSF2_L, hSF2_R, hSF2_LR⟩ := hp2b
  -- 3. Paste 3: the near side of the sphere into the face `16`
  let f_open1 := inL1 f_open hne_oo
  have hf_open1_ne : ¬ (st1 I).1.SameFace f_rect1 f_open1 := fun h =>
    hne_ro ((hSF1_L f_rect hne_or f_open hne_oo).mp h)
  let f_open2 := inL2 f_open1 hf_open1_ne
  obtain ⟨xN, hxN_val, hxN_sf, hxN_S, hxN_labs⟩ := exists_nearFlag (fOut_simple_orig I)
    (ft_labs_orig I) (T := I.fOpenLabs) I.open_face_eq_ft_reverse (three_le_fOpen I) ψN
    (hψN _ _)
  rw [← flagN_eq] at hxN_val
  have hfOut_labs_eq : (st2 I).1.faceLabs f_open2 = (peelN sph).1.faceLabs xN := by
    rw [(hP2_L f_open1 hf_open1_ne).1, (hP1_L f_open hne_oo).1, hl_open, hxN_labs]; rfl
  have hdisj3 : ∀ v, (st2 I).1.IsNode v → (peelN sph).1.IsNode v →
      some v ∈ (st2 I).1.faceLabs f_open2 := by
    intro v h2v hNv
    rw [(hP2_L f_open1 hf_open1_ne).1, (hP1_L f_open hne_oo).1, hl_open]
    have h2' : v ∈ I.skelLabs ∨ I.farA.farMap.IsNode v ∨ I.farR.farMap.IsNode v := by
      rcases (hP2_node v).mp h2v with h1v | hRv
      · rcases (hP1_node v).mp h1v with hBv | hAv
        · exact Or.inl ((hB_node v).mp hBv)
        · exact Or.inr (Or.inl ((ψA.isNode_iff v).mp hAv))
      · exact Or.inr (Or.inr ((ψR.isNode_iff v).mp hRv))
    exact List.mem_map.mpr ⟨v, I.paste3_disj h2'
      (I.nearMap_isNode_imp ((nearOrig_isNode_iff e v).mp ((ψN.isNode_iff v).mp hNv))), rfl⟩
  obtain ⟨inL3, inR3, hp3⟩ :=
    lcPasteNDet_spec (r := st3 I)
      (by rw [show f_open2.1 = (st2 I).2.1 ((st1 I).2.1 16) from
            (hvL2 _ _).trans (congrArg _ ((hvL1 _ _).trans (congrArg _ hfop))), hxN_val]
          rfl)
      hP2_val (ψN.isValid_of hNval)
      ((hP2_L f_open1 hf_open1_ne).2.1 ((hP1_L f_open hne_oo).2.1 hS_open))
      hxN_S hfOut_labs_eq hdisj3
  have hp3b := hp3.2.2.2.2.2.2
  obtain ⟨hvL3, hvR3, hP3_val, hP3_chi, hP3_ori, hP3_node, -⟩ := hp3
  obtain ⟨hP3_L, hP3_R, hSF3_L, hSF3_R, hSF3_LR⟩ := hp3b
  -- 4. The three embeddings
  have hfsite_far : onChosenSide I.Ma.M.toMap I.farA.C I.farA.side I.fsite :=
    I.farA.onChosenSide_of_far I.fa_fsite I.far_W1 I.far_W2
  let embA : ∀ f : Fin I.Ma.M.F, onChosenSide I.Ma.M.toMap I.farA.C I.farA.side f →
      Fin (st3 I).1.F := fun f hf =>
    let fA := ψA.e (I.Ma.M.toMap.splitIn I.farA.hM.1 I.farA.hχ I.farA.C I.farA.isCycle
      I.farA.side f (Or.inl hf))
    have hfA_ne : ¬ (peelA I).1.SameFace (ψA.e xA) fA :=
      lcCut_in_ne_bdry I.farA.hM I.farA.hχ I.farA.isCycle ψA rA hf
    have hfA1_ne : ¬ (st1 I).1.SameFace f_rect1 (inR1 fA hfA_ne) :=
      hSF1_LR f_rect hne_or fA hfA_ne
    have hfA2_ne : ¬ (st2 I).1.SameFace f_open2 (inL2 (inR1 fA hfA_ne) hfA1_ne) := fun h =>
      hSF1_LR f_open hne_oo fA hfA_ne ((hSF2_L f_open1 hf_open1_ne _ hfA1_ne).mp h)
    inL3 (inL2 (inR1 fA hfA_ne) hfA1_ne) hfA2_ne
  let embR : ∀ f : Fin I.Mr.M.F, onChosenSide I.Mr.M.toMap I.farR.C I.farR.side f →
      Fin (st3 I).1.F := fun f hf =>
    let fR := ψR.e (I.Mr.M.toMap.splitIn I.farR.hM.1 I.farR.hχ I.farR.C I.farR.isCycle
      I.farR.side f (Or.inl hf))
    have hfR_ne : ¬ (peelR I).1.SameFace (ψR.e xR) fR :=
      lcCut_in_ne_bdry I.farR.hM I.farR.hχ I.farR.isCycle ψR rR hf
    have hfR2_ne : ¬ (st2 I).1.SameFace f_open2 (inR2 fR hfR_ne) :=
      hSF2_LR f_open1 hf_open1_ne fR hfR_ne
    inL3 (inR2 fR hfR_ne) hfR2_ne
  let embN : ∀ f : Fin (sph.transportIso e).M.F,
      onChosenSide (sph.transportIso e).M.toMap ((sph.transportIso e).Γ (BandSphere.top n))
        (sph.transportIso e).fOut f →
      ¬ (sph.transportIso e).M.SameFace (sph.transportIso e).fOut f → Fin (st3 I).1.F :=
    fun f hf1 hf2 =>
      let fN := ψN.e (sph.M.toMap.splitIn sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
        (sph.Γ_cyc (BandSphere.top n)) sph.fOut (e.e.symm f) (Or.inl (near_side_symm (e := e) hf1)))
      have hfN_ne : ¬ (peelN sph).1.SameFace xN fN := fun h =>
        near_ne_symm (e := e) hf2 ((lcCut_in_sameFace sph.valid sph.sphere
          (sph.Γ_cyc (BandSphere.top n)) ψN (Relation.EqvGen.refl _)
          (near_side_symm (e := e) hf1)).mp (hxN_sf.trans h))
      inR3 fN hfN_ne
  have hhole_ne : ¬ (peelN sph).1.SameFace xN (ψN.e (sph.M.toMap.splitBdryFlag sph.valid.1
      sph.sphere (sph.Γ (BandSphere.top n)) (sph.Γ_cyc (BandSphere.top n)) sph.fOut)) := fun h =>
    (Map.splitSide_bdryFace_iff sph.valid.1 sph.sphere (sph.Γ_cyc (BandSphere.top n)) _).mp
      ((ψN.sameFace_iff _ _).mp (hxN_sf.trans h)).symm
      (by rw [Map.splitOut_splitIn]; exact Relation.EqvGen.refl _)
  -- 5. The facts of the pasted map
  have hP3_chi_eq : (st3 I).1.eulerChar = 1 := by
    rw [hP3_chi, hP2_chi, hP1_chi, hB_chi, ψA.eulerChar_eq, ψR.eulerChar_eq, ψN.eulerChar_eq,
      I.farA.farMap_euler, I.farR.farMap_euler, hNχ]
    rfl
  have hP3_nonori : ¬ (st3 I).1.IsOrientable := fun h =>
    hB_nonori ((hP1_ori.mp ((hP2_ori.mp ((hP3_ori.mp h).1)).1)).1)
  have hP3_nodes : ∀ v, (st3 I).1.IsNode v ↔
      I.farA.farMap.IsNode v ∨ I.farR.farMap.IsNode v ∨ I.nearMap.IsNode v := by
    intro v
    rw [hP3_node, hP2_node, hP1_node, ψA.isNode_iff v, ψR.isNode_iff v, ψN.isNode_iff v,
      nearOrig_isNode_iff e v]
    constructor
    · rintro (((hB | hA) | hR) | hN)
      · rcases I.mem_skelLabs_imp_far ((hB_node v).mp hB) with hO | hRe
        · exact Or.inl (I.farA_isNode_of_mem_ν (I.mem_fOuterLabs_iff.mp hO))
        · exact Or.inr (Or.inl (I.farR_isNode_of_mem_ν (I.mem_fRectLabs_iff.mp hRe)))
      · exact Or.inl hA
      · exact Or.inr (Or.inl hR)
      · exact Or.inr (Or.inr hN)
    · rintro (hA | hR | hN)
      · exact Or.inl (Or.inl (Or.inr hA))
      · exact Or.inl (Or.inr hR)
      · exact Or.inr hN
  -- 6. The values of the embeddings
  have hembA_val : ∀ f hf, (embA f hf).1 =
      (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.2 ((peelA I).2.2.1.getD f.1 0))) := by
    intro f hf
    show (inL3 _ _).1 = _
    rw [hvL3, hvL2, hvR1, hψA]
  have hembR_val : ∀ f hf, (embR f hf).1 = (st3 I).2.1 ((st2 I).2.2 ((peelR I).2.2.1.getD f.1 0)) := by
    intro f hf
    show (inL3 _ _).1 = _
    rw [hvL3, hvR2, hψR]
  have hembN_val : ∀ f h1 h2,
      (embN f h1 h2).1 = (st3 I).2.2 ((peelN sph).2.2.1.getD (e.e.symm f).1 0) := by
    intro f h1 h2
    show (inR3 _ _).1 = _
    rw [hvR3, hψN]
  let D : LetterCrossHostInput.CrossHostMapData I := {
    M := (st3 I).1
    valid := hP3_val
    euler := hP3_chi_eq
    nonorient := hP3_nonori
    outer := embA I.fsite hfsite_far
    outer_app := (hP3_L _ _).2.2 _ ((hP2_L _ _).2.2 _ ((hP1_R _ _).2.2 _
      (lcCut_in_app I.farA.hM I.farA.hχ I.farA.isCycle ψA hfsite_far I.fsite_sites)))
    hole := inR3 _ hhole_ne
    hole_app := (hP3_R _ _).2.2 _ (by
      rw [BandSphere.transportIso_topList]
      exact (ψN.appearsAround_iff _ _).mpr (nearOrig_bdry_app sph))
    hole_ne_outer := fun h => hSF3_LR _ _ _ _ h.symm
    isNode_iff := hP3_nodes
    embNear := embN
    embNear_ne_outer := fun f h1 h2 h => hSF3_LR _ _ _ _ h.symm
    embNear_ne_hole := fun f h1 h2 h =>
      (Map.splitSide_bdryFace_iff sph.valid.1 sph.sphere (sph.Γ_cyc (BandSphere.top n)) _).mp
        ((ψN.sameFace_iff _ _).mp ((hSF3_R _ _ _ _).mp h)).symm
        (by rw [Map.splitOut_splitIn]; exact near_side_symm (e := e) h1)
    embNear_sameFace := fun f1 h1a h1b f2 h2a h2b =>
      (hSF3_R _ _ _ _).trans <| (lcCut_in_sameFace sph.valid sph.sphere
        (sph.Γ_cyc (BandSphere.top n)) ψN (near_side_symm (e := e) h1a)
        (near_side_symm (e := e) h2a)).trans (near_sameFace_symm e f1 f2)
    embNear_cell_app := fun t ht =>
      (hP3_R _ _).2.2 _ (near_cell_app ψN t (near_side_symm (e := e) ht))
    embFarA := embA
    embFarA_ne_outer := fun f hf hne h => hne ((lcCut_in_sameFace I.farA.hM I.farA.hχ
      I.farA.isCycle ψA hf hfsite_far).mp ((hSF1_R _ _ _ _).mp ((hSF2_L _ _ _ _).mp
        ((hSF3_L _ _ _ _).mp h))))
    embFarA_ne_hole := fun f hf => hSF3_LR _ _ _ _
    embFarA_sameFace := fun f1 h1 f2 h2 =>
      (hSF3_L _ _ _ _).trans <| (hSF2_L _ _ _ _).trans <|
        (hSF1_R _ _ _ _).trans (lcCut_in_sameFace I.farA.hM I.farA.hχ I.farA.isCycle ψA h1 h2)
    embFarA_cell_appA := fun k hA =>
      (hP3_L _ _).2.2 _ ((hP2_L _ _).2.2 _ ((hP1_R _ _).2.2 _
        ((ψA.appearsAround_iff _ _).mpr (NodeMap.splitSide_cell_appearsAround I.farA.hM
          I.farA.hχ I.farA.isCycle (I.Ma.refs k) (I.Ma.cell_ord _ (List.getElem_mem k.2))
          (I.Ma.cell_nd _ (List.getElem_mem k.2)).1 hA))))
    embFarA_cell_appB := fun k hB =>
      (hP3_L _ _).2.2 _ ((hP2_L _ _).2.2 _ ((hP1_R _ _).2.2 _
        ((ψA.appearsAround_iff _ _).mpr (I.farA.splitSide_cell_appearsAround_B (I.Ma.refs k)
          (I.Ma.cell_ord _ (List.getElem_mem k.2)) (I.Ma.cell_nd _ (List.getElem_mem k.2)).1
          hB))))
    embFarR := embR
    embFarR_ne_outer := fun f hf h => hSF2_LR _ _ _ _ ((hSF3_L _ _ _ _).mp h).symm
    embFarR_ne_hole := fun f hf => hSF3_LR _ _ _ _
    embFarR_sameFace := fun f1 h1 f2 h2 =>
      (hSF3_L _ _ _ _).trans <| (hSF2_R _ _ _ _).trans
        (lcCut_in_sameFace I.farR.hM I.farR.hχ I.farR.isCycle ψR h1 h2)
    embFarR_cell_appA := fun k hA =>
      (hP3_L _ _).2.2 _ ((hP2_R _ _).2.2 _
        ((ψR.appearsAround_iff _ _).mpr (NodeMap.splitSide_cell_appearsAround I.farR.hM
          I.farR.hχ I.farR.isCycle (I.Mr.refs k) (I.Mr.cell_ord _ (List.getElem_mem k.2))
          (I.Mr.cell_nd _ (List.getElem_mem k.2)).1 hA)))
    embFarR_cell_appB := fun k hB =>
      (hP3_L _ _).2.2 _ ((hP2_R _ _).2.2 _
        ((ψR.appearsAround_iff _ _).mpr (I.farR.splitSide_cell_appearsAround_B (I.Mr.refs k)
          (I.Mr.cell_ord _ (List.getElem_mem k.2)) (I.Mr.cell_nd _ (List.getElem_mem k.2)).1
          hB)))
    embNear_ne_embFarA := fun f1 h1a h1b f2 h2 h => hSF3_LR _ _ _ _ h.symm
    embNear_ne_embFarR := fun f1 h1a h1b f2 h2 h => hSF3_LR _ _ _ _ h.symm
    embFarA_ne_embFarR := fun f1 h1 f2 h2 h => hSF2_LR _ _ _ _ ((hSF3_L _ _ _ _).mp h)
  }
  rw [hGoal]
  refine ⟨D, rfl, by rw [hembA_val I.fsite hfsite_far], by rw [← hψNb]; exact hvR3 _ hhole_ne,
    hembN_val, hembA_val, hembR_val⟩

end

end MinorDecomp.CrossHostCert
