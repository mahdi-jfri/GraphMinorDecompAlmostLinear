/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHostCertHandle
import all MinorDecomp.Nest.CycleSplit
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# The host of a handle band, from the program's map: the pasted map

The proof of the host of a handle (`buildHandleHostMap`) pastes four pieces into the faces of the
skeleton: the far side of the annulus, the middles of the two rectangles, and the near side of
the sphere. It gives the pasted map with its embeddings of the pieces (`HandleHostMapData`). Here
we take the same steps with the objects of the program: the skeleton `skel I`, the cuts
`peelA I`, `peelRA I`, `peelRB I` and `peelN sph`, and the pastes of `lcPasteNDet` in the order of
`pastes I`. The result (`exists_handleHostMapData`) is a `HandleHostMapData I` whose map is the map
of the program and whose embeddings take the values of the flag tables of the program.

1. *The four pastes of the program, one at a time* (`st1`, …, `st4`).
2. *The near side.* The steps for both kinds are in `BandAlgoLetterHostCertNear.lean`. Here the
   outside face reads `ft I` (`ft_labs_orig`), and the flag of the program is the flag
   `nearFlag` at the first two nodes of the opening face (`flagN_eq`).
3. *The pasted map* (`exists_handleHostMapData`).
-/

namespace MinorDecomp.HandleHostCert

open MinorDecomp MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.HandleHost MinorDecomp.LetterHostCert

public section

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  {A : NodeMap} {e : NodeMapIso sph.M A}

/-! ## 1. The four pastes of the program -/

variable (I : LetterHandleHostInput S Z Vout Eout (sph.transportIso e))

/-- The first paste of the program: the far side of the annulus into the face `0`. -/
noncomputable def st1 : NodeMap × (ℕ → ℕ) × (ℕ → ℕ) :=
  lcPasteNDet (skel I) (peelA I).1 0
    (lhcRot (peelA I) (letterSeg (XbA I) I.W4.startLab (c0 I)).length)

/-- The second paste: the middle of the rectangle of `A` into the face `2`. -/
noncomputable def st2 : NodeMap × (ℕ → ℕ) × (ℕ → ℕ) :=
  lcPasteNDet (st1 I).1 (peelRA I).1 ((st1 I).2.1 2)
    (lhcRot (peelRA I) (letterSeg (XbA I) I.SA1.startLab (c0 I)).length)

/-- The third paste: the middle of the rectangle of `B` into the face `10`. -/
noncomputable def st3 : NodeMap × (ℕ → ℕ) × (ℕ → ℕ) :=
  lcPasteNDet (st2 I).1 (peelRB I).1 ((st2 I).2.1 ((st1 I).2.1 10))
    (lhcRot (peelRB I) (letterSeg (XbB I) I.SB1.startLab (c2 I)).length)

/-- The fourth paste: the near side of the sphere into the face `32`. -/
noncomputable def st4 : NodeMap × (ℕ → ℕ) × (ℕ → ℕ) :=
  lcPasteNDet (st3 I).1 (peelN sph).1 ((st3 I).2.1 ((st2 I).2.1 ((st1 I).2.1 32))) (flagN I)

/-- The program's fold of the four pastes, written out. -/
theorem pastes_eq : pastes I = ((st4 I).1,
    (st4 I).2.1 ∘ (st3 I).2.1 ∘ (st2 I).2.1 ∘ (st1 I).2.1,
    [(st4 I).2.1 ∘ (st3 I).2.1 ∘ (st2 I).2.1 ∘ (st1 I).2.2, (st4 I).2.1 ∘ (st3 I).2.1 ∘ (st2 I).2.2,
      (st4 I).2.1 ∘ (st3 I).2.2, (st4 I).2.2]) := by
  simp only [pastes, letterPasteRingDet, List.foldl, letterPasteStepDet, st1, st2, st3, st4,
    List.map_nil, List.map_cons, List.nil_append, List.cons_append, Function.comp_id,
    Function.comp_apply, id]

theorem pastes_fst : (pastes I).1 = (st4 I).1 := by rw [pastes_eq]

theorem liftP_zero (y : ℕ) :
    liftP I 0 y = (st4 I).2.1 ((st3 I).2.1 ((st2 I).2.1 ((st1 I).2.2 y))) := by
  simp only [liftP, pastes_eq, List.getD_cons_zero, Function.comp_apply]

theorem liftP_one (y : ℕ) : liftP I 1 y = (st4 I).2.1 ((st3 I).2.1 ((st2 I).2.2 y)) := by
  simp only [liftP, pastes_eq, List.getD_cons_zero, List.getD_cons_succ, Function.comp_apply]

theorem liftP_two (y : ℕ) : liftP I 2 y = (st4 I).2.1 ((st3 I).2.2 y) := by
  simp only [liftP, pastes_eq, List.getD_cons_zero, List.getD_cons_succ, Function.comp_apply]

theorem liftP_three (y : ℕ) : liftP I 3 y = (st4 I).2.2 y := by
  simp only [liftP, pastes_eq, List.getD_cons_zero, List.getD_cons_succ]

/-! ## 2. The near side -/

/-- The outside face of `sph` reads the list `ft I`, in one of two directions. -/
theorem ft_labs_orig : ∃ r, sph.M.faceLabs sph.fOut = ((ft I).rotate r).map some ∨
    sph.M.faceLabs sph.fOut = ((ft I).rotate r).reverse.map some :=
  faceLabs_fOut_orig e I.ft_labs

include I in
theorem fOut_simple_orig : sph.M.IsSimpleFace sph.fOut :=
  (e.isSimpleFace_iff sph.fOut).mp (sph_fOut_simple I)

/-- The opening face has at least the eight corners. -/
theorem three_le_fOpen : 3 ≤ (fOpenLabs I).length := by
  simp only [fOpenLabs, List.length_append, List.length_cons, List.length_nil]
  wr_omega

private theorem getD_one_open (a b : ℕ) (l rest : List ℕ) :
    (a :: (l ++ b :: rest)).getD 1 0 = (l ++ [b]).headD 0 := by
  cases l <;> rfl

/-- The flag at which the program pastes the near side starts at the first two nodes of the
opening face. -/
theorem flagN_eq : flagN I = nearFlag sph ((fOpenLabs I).getD 0 0) ((fOpenLabs I).getD 1 0) := by
  unfold flagN nearFlag fOpenLabs
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_zero,
    getD_one_open]

/-! ## 3. The pasted map -/

private lemma abstract_goal {P : Prop} (h : ∀ G : Prop, G = P → G) : P := h P rfl

/-- **The pasted map of the program** (`buildHandleHostMap`, with the objects of the program):
there is a `HandleHostMapData I` whose map is the map of the program, and whose outer face, hole
and embeddings take the values of the flag tables of the program. -/
theorem exists_handleHostMapData :
    ∃ D : HandleHostMapData I, D.M = (pastes I).1 ∧
      D.outer.1 = liftP I 0 ((peelA I).2.2.1.getD I.fsite.1 0) ∧
      D.hole.1 = liftP I 3 (peelN sph).2.2.2 ∧
      (∀ f h1 h2, (D.embNear f h1 h2).1 = liftP I 3 ((peelN sph).2.2.1.getD (e.e.symm f).1 0)) ∧
      (∀ f hf, (D.embFarA f hf).1 = liftP I 0 ((peelA I).2.2.1.getD f.1 0)) ∧
      (∀ f hf, (D.embFarRA f hf).1 = liftP I 1 ((peelRA I).2.2.1.getD f.1 0)) ∧
      (∀ f hf, (D.embFarRB f hf).1 = liftP I 2 ((peelRB I).2.2.1.getD f.1 0)) := by
  refine abstract_goal fun Goal hGoal => ?_
  -- 0. The four cuts of the program, each isomorphic to the cut of the proof, and the skeleton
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
  have hNχ : (nearOrig sph).eulerChar = 2 :=
    NodeMap.splitSide_eulerChar_eq_two sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n))
  obtain ⟨f_outer, f_rect1, f_rect2, f_open, hSk⟩ :=
    handleBandSkelDet_spec (c0 I) (c1 I) (c2 I) (c3 I) (c4 I) (c5 I) (c6 I) (c7 I)
      (sX1 I) (sG1 I) (sX2 I) (sG2 I) (sY1 I) (sG3 I) (sY2 I) (sG4 I)
      (sR1 I) (sL1 I) (sR2 I) (sL2 I) (skel_nodup I)
  have hfo := hSk.1; have hfr1 := hSk.2.1; have hfr2 := hSk.2.2.1; have hfop := hSk.2.2.2.1
  have hSk4 := hSk.2.2.2.2
  have hB_val := hSk4.1; have hB_chi := hSk4.2.1; have hB_ori := hSk4.2.2.1; have hB_node := hSk4.2.2.2.1
  have hSk8 := hSk4.2.2.2.2
  have hS_outer := hSk8.1; have hS_rect1 := hSk8.2.1; have hS_rect2 := hSk8.2.2.1; have hS_open := hSk8.2.2.2.1
  have hSk12 := hSk8.2.2.2.2
  have hne_or1 := hSk12.1; have hne_or2 := hSk12.2.1; have hne_oo := hSk12.2.2.1
  have hSk15 := hSk12.2.2.2
  have hne_r1r2 := hSk15.1; have hne_r1o := hSk15.2.1; have hne_r2o := hSk15.2.2.1
  have hSk18 := hSk15.2.2.2
  have hl_outer := hSk18.1; have hl_rect1 := hSk18.2.1; have hl_rect2 := hSk18.2.2.1; have hl_open := hSk18.2.2.2.1
  clear hSk hSk4 hSk8 hSk12 hSk15 hSk18
  -- 1. Paste 1: the far side of the annulus into the face `0`
  let rA := (letterSeg (XbA I) I.W4.startLab (c0 I)).length
  let xA : Fin (farA I).farMap.F := (farA I).farMap.faceStep^[rA] (farA I).bdry
  have hxA_val : (ψA.e xA).1 = lhcRot (peelA I) rA := (lhcRot_eq ψA hψAb rA).symm
  have hxA_labs : (skel I).faceLabs f_outer = (peelA I).1.faceLabs (ψA.e xA) := by
    rw [ψA.faceLabs_eq xA, hl_outer, ((farA I).farMap_bdry_rotate rA).2, farA_ν_rotate I]
  have hdisj1 : ∀ v, (skel I).IsNode v → (peelA I).1.IsNode v →
      some v ∈ (skel I).faceLabs f_outer := by
    intro v hBv hAv
    rw [hl_outer]
    exact List.mem_map.mpr ⟨v, paste1_disj I ((hB_node v).mp hBv) ((ψA.isNode_iff v).mp hAv), rfl⟩
  obtain ⟨inL1, inR1, hP1⟩ :=
    lcPasteNDet_spec (r := st1 I) (by rw [hfo, hxA_val]; rfl) hB_val
      (ψA.isValid_of (farA I).farMap_valid) hS_outer
      ((ψA.isSimpleFace_iff xA).mpr ((farA I).farMap_bdry_rotate rA).1) hxA_labs hdisj1
  have hvL1 := hP1.1; have hvR1 := hP1.2.1; have hP1_val := hP1.2.2.1; have hP1_chi := hP1.2.2.2.1
  have hP1b := hP1.2.2.2.2
  have hP1_ori := hP1b.1; have hP1_node := hP1b.2.1; have hP1_L := hP1b.2.2.1; have hP1_R := hP1b.2.2.2.1
  have hP1c := hP1b.2.2.2.2
  have hSF1_L := hP1c.1; have hSF1_R := hP1c.2.1; have hSF1_LR := hP1c.2.2
  clear hP1 hP1b hP1c
  -- 2. Paste 2: the middle of the rectangle of `A` into the face `2`
  let f_rect1_1 := inL1 f_rect1 hne_or1
  let rRA := (letterSeg (XbA I) I.SA1.startLab (c0 I)).length
  let xRA : Fin (farRA I).farMap.F := (farRA I).farMap.faceStep^[rRA] (farRA I).bdry
  have hxRA_val : (ψRA.e xRA).1 = lhcRot (peelRA I) rRA := (lhcRot_eq ψRA hψRAb rRA).symm
  have hxRA_labs : (st1 I).1.faceLabs f_rect1_1 = (peelRA I).1.faceLabs (ψRA.e xRA) := by
    rw [ψRA.faceLabs_eq xRA, (hP1_L f_rect1 hne_or1).1, hl_rect1,
      ((farRA I).farMap_bdry_rotate rRA).2, farRA_ν_rotate I]
  have hdisj2 : ∀ v, (st1 I).1.IsNode v → (peelRA I).1.IsNode v →
      some v ∈ (st1 I).1.faceLabs f_rect1_1 := by
    intro v h1v hRAv
    rw [(hP1_L f_rect1 hne_or1).1, hl_rect1]
    have h1' : v ∈ skelLabs I ∨ (farA I).farMap.IsNode v :=
      ((hP1_node v).mp h1v).imp (hB_node v).mp (ψA.isNode_iff v).mp
    exact List.mem_map.mpr ⟨v, paste2_disj I h1' ((ψRA.isNode_iff v).mp hRAv), rfl⟩
  obtain ⟨inL2, inR2, hP2⟩ :=
    lcPasteNDet_spec (r := st2 I)
      (by rw [show f_rect1_1.1 = (st1 I).2.1 2 from (hvL1 _ _).trans (congrArg _ hfr1), hxRA_val]
          rfl)
      hP1_val (ψRA.isValid_of (farRA I).farMap_valid) ((hP1_L f_rect1 hne_or1).2.1 hS_rect1)
      ((ψRA.isSimpleFace_iff xRA).mpr ((farRA I).farMap_bdry_rotate rRA).1) hxRA_labs hdisj2
  have hvL2 := hP2.1; have hvR2 := hP2.2.1; have hP2_val := hP2.2.2.1; have hP2_chi := hP2.2.2.2.1
  have hP2b := hP2.2.2.2.2
  have hP2_ori := hP2b.1; have hP2_node := hP2b.2.1; have hP2_L := hP2b.2.2.1; have hP2_R := hP2b.2.2.2.1
  have hP2c := hP2b.2.2.2.2
  have hSF2_L := hP2c.1; have hSF2_R := hP2c.2.1; have hSF2_LR := hP2c.2.2
  clear hP2 hP2b hP2c
  -- 3. Paste 3: the middle of the rectangle of `B` into the face `10`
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
  obtain ⟨inL3, inR3, hP3⟩ :=
    lcPasteNDet_spec (r := st3 I)
      (by rw [show f_rect2_2.1 = (st2 I).2.1 ((st1 I).2.1 10) from
            (hvL2 _ _).trans (congrArg _ ((hvL1 _ _).trans (congrArg _ hfr2))), hxRB_val]
          rfl)
      hP2_val (ψRB.isValid_of (farRB I).farMap_valid)
      ((hP2_L f_rect2_1 hf_rect2_1_ne).2.1 ((hP1_L f_rect2 hne_or2).2.1 hS_rect2))
      ((ψRB.isSimpleFace_iff xRB).mpr ((farRB I).farMap_bdry_rotate rRB).1) hxRB_labs hdisj3
  have hvL3 := hP3.1; have hvR3 := hP3.2.1; have hP3_val := hP3.2.2.1; have hP3_chi := hP3.2.2.2.1
  have hP3b := hP3.2.2.2.2
  have hP3_ori := hP3b.1; have hP3_node := hP3b.2.1; have hP3_L := hP3b.2.2.1; have hP3_R := hP3b.2.2.2.1
  have hP3c := hP3b.2.2.2.2
  have hSF3_L := hP3c.1; have hSF3_R := hP3c.2.1; have hSF3_LR := hP3c.2.2
  clear hP3 hP3b hP3c
  -- 4. Paste 4: the near side of the sphere into the face `32`
  let f_open1 := inL1 f_open hne_oo
  have hf_open1_ne : ¬ (st1 I).1.SameFace f_rect1_1 f_open1 := fun h =>
    hne_r1o ((hSF1_L f_rect1 hne_or1 f_open hne_oo).mp h)
  let f_open2 := inL2 f_open1 hf_open1_ne
  have hf_open2_ne : ¬ (st2 I).1.SameFace f_rect2_2 f_open2 := fun h =>
    hne_r2o ((hSF1_L f_rect2 hne_or2 f_open hne_oo).mp
      ((hSF2_L f_rect2_1 hf_rect2_1_ne f_open1 hf_open1_ne).mp h))
  let f_open3 := inL3 f_open2 hf_open2_ne
  obtain ⟨xN, hxN⟩ := exists_nearFlag (fOut_simple_orig I)
    (ft_labs_orig I) (T := fOpenLabs I) (open_face_eq_ft_reverse I) (three_le_fOpen I) ψN
    (hψN _ _)
  have hxN_val := hxN.1; have hxN_sf := hxN.2.1; have hxN_S := hxN.2.2.1; have hxN_labs := hxN.2.2.2
  clear hxN
  rw [← flagN_eq] at hxN_val
  have hfOut_labs_eq : (st3 I).1.faceLabs f_open3 = (peelN sph).1.faceLabs xN := by
    rw [(hP3_L f_open2 hf_open2_ne).1, (hP2_L f_open1 hf_open1_ne).1, (hP1_L f_open hne_oo).1,
      hl_open, hxN_labs]; rfl
  have hdisj4 : ∀ v, (st3 I).1.IsNode v → (peelN sph).1.IsNode v →
      some v ∈ (st3 I).1.faceLabs f_open3 := by
    intro v h3v hNv
    rw [(hP3_L f_open2 hf_open2_ne).1, (hP2_L f_open1 hf_open1_ne).1, (hP1_L f_open hne_oo).1,
      hl_open]
    have h3' : v ∈ skelLabs I ∨ (farA I).farMap.IsNode v ∨
        (farRA I).farMap.IsNode v ∨ (farRB I).farMap.IsNode v := by
      rcases (hP3_node v).mp h3v with h2v | hRBv
      · rcases (hP2_node v).mp h2v with h1v | hRAv
        · rcases (hP1_node v).mp h1v with hBv | hAv
          · exact Or.inl ((hB_node v).mp hBv)
          · exact Or.inr (Or.inl ((ψA.isNode_iff v).mp hAv))
        · exact Or.inr (Or.inr (Or.inl ((ψRA.isNode_iff v).mp hRAv)))
      · exact Or.inr (Or.inr (Or.inr ((ψRB.isNode_iff v).mp hRBv)))
    exact List.mem_map.mpr ⟨v, paste4_disj I h3'
      (nearMap_isNode_imp I ((nearOrig_isNode_iff e v).mp ((ψN.isNode_iff v).mp hNv))), rfl⟩
  obtain ⟨inL4, inR4, hP4⟩ :=
    lcPasteNDet_spec (r := st4 I)
      (by rw [show f_open3.1 = (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.1 32)) from
            (hvL3 _ _).trans (congrArg _ ((hvL2 _ _).trans (congrArg _ ((hvL1 _ _).trans
              (congrArg _ hfop))))), hxN_val]
          rfl)
      hP3_val (ψN.isValid_of hNval)
      ((hP3_L f_open2 hf_open2_ne).2.1 ((hP2_L f_open1 hf_open1_ne).2.1
        ((hP1_L f_open hne_oo).2.1 hS_open)))
      hxN_S hfOut_labs_eq hdisj4
  have hvL4 := hP4.1; have hvR4 := hP4.2.1; have hP4_val := hP4.2.2.1; have hP4_chi := hP4.2.2.2.1
  have hP4b := hP4.2.2.2.2
  have hP4_ori := hP4b.1; have hP4_node := hP4b.2.1; have hP4_L := hP4b.2.2.1; have hP4_R := hP4b.2.2.2.1
  have hP4c := hP4b.2.2.2.2
  have hSF4_L := hP4c.1; have hSF4_R := hP4c.2.1; have hSF4_LR := hP4c.2.2
  clear hP4 hP4b hP4c
  -- 5. The four embeddings
  have hfsite_far : onChosenSide I.Ma.M.toMap (farA I).C (farA I).side I.fsite :=
    (farA I).onChosenSide_of_far I.fa_fsite I.far_W1 I.far_W2 I.far_W3 I.far_W4
  let embA : ∀ f : Fin I.Ma.M.F, onChosenSide I.Ma.M.toMap (farA I).C (farA I).side f →
      Fin (st4 I).1.F := fun f hf =>
    let fA := ψA.e (I.Ma.M.toMap.splitIn (farA I).hM.1 (farA I).hχ (farA I).C (farA I).isCycle
      (farA I).side f (Or.inl hf))
    have hfA_ne : ¬ (peelA I).1.SameFace (ψA.e xA) fA :=
      lcCut_in_ne_bdry (farA I).hM (farA I).hχ (farA I).isCycle ψA rA hf
    have hfA1_ne : ¬ (st1 I).1.SameFace f_rect1_1 (inR1 fA hfA_ne) :=
      hSF1_LR f_rect1 hne_or1 fA hfA_ne
    have hfA2_ne : ¬ (st2 I).1.SameFace f_rect2_2 (inL2 (inR1 fA hfA_ne) hfA1_ne) := fun h =>
      hSF1_LR f_rect2 hne_or2 fA hfA_ne ((hSF2_L f_rect2_1 hf_rect2_1_ne _ hfA1_ne).mp h)
    have hfA3_ne : ¬ (st3 I).1.SameFace f_open3 (inL3 (inL2 (inR1 fA hfA_ne) hfA1_ne) hfA2_ne) :=
      fun h => hSF1_LR f_open hne_oo fA hfA_ne
        ((hSF2_L f_open1 hf_open1_ne _ hfA1_ne).mp ((hSF3_L f_open2 hf_open2_ne _ hfA2_ne).mp h))
    inL4 (inL3 (inL2 (inR1 fA hfA_ne) hfA1_ne) hfA2_ne) hfA3_ne
  let embRA : ∀ f : Fin I.MA.M.F, onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side f →
      Fin (st4 I).1.F := fun f hf =>
    let fRA := ψRA.e (I.MA.M.toMap.splitIn (farRA I).hM.1 (farRA I).hχ (farRA I).C
      (farRA I).isCycle (farRA I).side f (Or.inl hf))
    have hfRA_ne : ¬ (peelRA I).1.SameFace (ψRA.e xRA) fRA :=
      lcCut_in_ne_bdry (farRA I).hM (farRA I).hχ (farRA I).isCycle ψRA rRA hf
    have hfRA2_ne : ¬ (st2 I).1.SameFace f_rect2_2 (inR2 fRA hfRA_ne) :=
      hSF2_LR f_rect2_1 hf_rect2_1_ne fRA hfRA_ne
    have hfRA3_ne : ¬ (st3 I).1.SameFace f_open3 (inL3 (inR2 fRA hfRA_ne) hfRA2_ne) := fun h =>
      hSF2_LR f_open1 hf_open1_ne fRA hfRA_ne ((hSF3_L f_open2 hf_open2_ne _ hfRA2_ne).mp h)
    inL4 (inL3 (inR2 fRA hfRA_ne) hfRA2_ne) hfRA3_ne
  let embRB : ∀ f : Fin I.MB.M.F, onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side f →
      Fin (st4 I).1.F := fun f hf =>
    let fRB := ψRB.e (I.MB.M.toMap.splitIn (farRB I).hM.1 (farRB I).hχ (farRB I).C
      (farRB I).isCycle (farRB I).side f (Or.inl hf))
    have hfRB_ne : ¬ (peelRB I).1.SameFace (ψRB.e xRB) fRB :=
      lcCut_in_ne_bdry (farRB I).hM (farRB I).hχ (farRB I).isCycle ψRB rRB hf
    have hfRB3_ne : ¬ (st3 I).1.SameFace f_open3 (inR3 fRB hfRB_ne) :=
      hSF3_LR f_open2 hf_open2_ne fRB hfRB_ne
    inL4 (inR3 fRB hfRB_ne) hfRB3_ne
  let embN : ∀ f : Fin (sph.transportIso e).M.F,
      onChosenSide (sph.transportIso e).M.toMap ((sph.transportIso e).Γ (BandSphere.top n))
        (sph.transportIso e).fOut f →
      ¬ (sph.transportIso e).M.SameFace (sph.transportIso e).fOut f → Fin (st4 I).1.F :=
    fun f hf1 hf2 =>
      let fN := ψN.e (sph.M.toMap.splitIn sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
        (sph.Γ_cyc (BandSphere.top n)) sph.fOut (e.e.symm f) (Or.inl (near_side_symm (e := e) hf1)))
      have hfN_ne : ¬ (peelN sph).1.SameFace xN fN := fun h =>
        near_ne_symm (e := e) hf2 ((lcCut_in_sameFace sph.valid sph.sphere
          (sph.Γ_cyc (BandSphere.top n)) ψN (Relation.EqvGen.refl _)
          (near_side_symm (e := e) hf1)).mp (hxN_sf.trans h))
      inR4 fN hfN_ne
  have hhole_ne : ¬ (peelN sph).1.SameFace xN (ψN.e (sph.M.toMap.splitBdryFlag sph.valid.1
      sph.sphere (sph.Γ (BandSphere.top n)) (sph.Γ_cyc (BandSphere.top n)) sph.fOut)) := fun h =>
    (Map.splitSide_bdryFace_iff sph.valid.1 sph.sphere (sph.Γ_cyc (BandSphere.top n)) _).mp
      ((ψN.sameFace_iff _ _).mp (hxN_sf.trans h)).symm
      (by rw [Map.splitOut_splitIn]; exact Relation.EqvGen.refl _)
  -- 6. The facts of the pasted map
  have hori : ∀ {Fm P : NodeMap} (ψ : NodeMapIso Fm P), Fm.IsValid → Fm.eulerChar = 2 →
      P.IsOrientable := fun ψ hv he =>
    ψ.isOrientable_iff.mpr (Map.isOrientable_of_eulerChar_eq_two hv.1 he)
  have hP4_chi_eq : (st4 I).1.eulerChar = 0 := by
    rw [hP4_chi, hP3_chi, hP2_chi, hP1_chi, hB_chi, ψA.eulerChar_eq, ψRA.eulerChar_eq,
      ψRB.eulerChar_eq, ψN.eulerChar_eq, (farA I).farMap_euler, (farRA I).farMap_euler,
      (farRB I).farMap_euler, hNχ]
    rfl
  have hP4_ori_ok : (st4 I).1.IsOrientable :=
    hP4_ori.mpr ⟨hP3_ori.mpr ⟨hP2_ori.mpr ⟨hP1_ori.mpr ⟨hB_ori,
      hori ψA (farA I).farMap_valid (farA I).farMap_euler⟩,
      hori ψRA (farRA I).farMap_valid (farRA I).farMap_euler⟩,
      hori ψRB (farRB I).farMap_valid (farRB I).farMap_euler⟩, hori ψN hNval hNχ⟩
  have hP4_nodes : ∀ v, (st4 I).1.IsNode v ↔
      (farA I).farMap.IsNode v ∨ (farRA I).farMap.IsNode v ∨
      (farRB I).farMap.IsNode v ∨ (nearMap I).IsNode v := by
    intro v
    rw [hP4_node, hP3_node, hP2_node, hP1_node, ψA.isNode_iff v, ψRA.isNode_iff v,
      ψRB.isNode_iff v, ψN.isNode_iff v, nearOrig_isNode_iff e v]
    constructor
    · rintro ((((hB | hA) | hRA) | hRB) | hN)
      · rcases mem_skelLabs_imp_far I ((hB_node v).mp hB) with hO | hR1 | hR2
        · exact Or.inl (farA_isNode_of_mem_ν I ((mem_fOuterLabs_iff I).mp hO))
        · exact Or.inr (Or.inl (farRA_isNode_of_mem_ν I ((mem_fRect1Labs_iff I).mp hR1)))
        · exact Or.inr (Or.inr (Or.inl (farRB_isNode_of_mem_ν I ((mem_fRect2Labs_iff I).mp hR2))))
      · exact Or.inl hA
      · exact Or.inr (Or.inl hRA)
      · exact Or.inr (Or.inr (Or.inl hRB))
      · exact Or.inr (Or.inr (Or.inr hN))
    · rintro (hA | hRA | hRB | hN)
      · exact Or.inl (Or.inl (Or.inl (Or.inr hA)))
      · exact Or.inl (Or.inl (Or.inr hRA))
      · exact Or.inl (Or.inr hRB)
      · exact Or.inr hN
  -- 7. The values of the embeddings
  have hembA_val : ∀ f hf, (embA f hf).1 = liftP I 0 ((peelA I).2.2.1.getD f.1 0) := by
    intro f hf
    show (inL4 _ _).1 = _
    rw [hvL4, hvL3, hvL2, hvR1, hψA, liftP_zero]
  have hembRA_val : ∀ f hf, (embRA f hf).1 = liftP I 1 ((peelRA I).2.2.1.getD f.1 0) := by
    intro f hf
    show (inL4 _ _).1 = _
    rw [hvL4, hvL3, hvR2, hψRA, liftP_one]
  have hembRB_val : ∀ f hf, (embRB f hf).1 = liftP I 2 ((peelRB I).2.2.1.getD f.1 0) := by
    intro f hf
    show (inL4 _ _).1 = _
    rw [hvL4, hvR3, hψRB, liftP_two]
  have hembN_val : ∀ f h1 h2,
      (embN f h1 h2).1 = liftP I 3 ((peelN sph).2.2.1.getD (e.e.symm f).1 0) := by
    intro f h1 h2
    show (inR4 _ _).1 = _
    rw [hvR4, hψN, liftP_three]
  let D : HandleHostMapData I := {
    M := (st4 I).1
    valid := hP4_val
    euler := hP4_chi_eq
    orient := hP4_ori_ok
    outer := embA I.fsite hfsite_far
    outer_app := (hP4_L _ _).2.2 _ ((hP3_L _ _).2.2 _ ((hP2_L _ _).2.2 _ ((hP1_R _ _).2.2 _
      (lcCut_in_app (farA I).hM (farA I).hχ (farA I).isCycle ψA hfsite_far I.fsite_sites))))
    hole := inR4 _ hhole_ne
    hole_app := (hP4_R _ _).2.2 _ (by
      rw [BandSphere.transportIso_topList]
      exact (ψN.appearsAround_iff _ _).mpr (nearOrig_bdry_app sph))
    hole_ne_outer := fun h => hSF4_LR _ _ _ _ h.symm
    isNode_iff := hP4_nodes
    embNear := embN
    embNear_ne_outer := fun f h1 h2 h => hSF4_LR _ _ _ _ h.symm
    embNear_ne_hole := fun f h1 h2 h =>
      (Map.splitSide_bdryFace_iff sph.valid.1 sph.sphere (sph.Γ_cyc (BandSphere.top n)) _).mp
        ((ψN.sameFace_iff _ _).mp ((hSF4_R _ _ _ _).mp h)).symm
        (by rw [Map.splitOut_splitIn]; exact near_side_symm (e := e) h1)
    embNear_sameFace := fun f1 h1a h1b f2 h2a h2b =>
      (hSF4_R _ _ _ _).trans <| (lcCut_in_sameFace sph.valid sph.sphere
        (sph.Γ_cyc (BandSphere.top n)) ψN (near_side_symm (e := e) h1a)
        (near_side_symm (e := e) h2a)).trans (near_sameFace_symm e f1 f2)
    embNear_cell_app := fun t ht =>
      (hP4_R _ _).2.2 _ (near_cell_app ψN t (near_side_symm (e := e) ht))
    embFarA := embA
    embFarA_ne_outer := fun f hf hne h => hne ((lcCut_in_sameFace (farA I).hM (farA I).hχ
      (farA I).isCycle ψA hf hfsite_far).mp ((hSF1_R _ _ _ _).mp ((hSF2_L _ _ _ _).mp
        ((hSF3_L _ _ _ _).mp ((hSF4_L _ _ _ _).mp h)))))
    embFarA_ne_hole := fun f hf => hSF4_LR _ _ _ _
    embFarA_sameFace := fun f1 h1 f2 h2 =>
      (hSF4_L _ _ _ _).trans <| (hSF3_L _ _ _ _).trans <| (hSF2_L _ _ _ _).trans <|
        (hSF1_R _ _ _ _).trans (lcCut_in_sameFace (farA I).hM (farA I).hχ (farA I).isCycle ψA h1 h2)
    embFarA_cell_appA := fun k hA =>
      (hP4_L _ _).2.2 _ ((hP3_L _ _).2.2 _ ((hP2_L _ _).2.2 _ ((hP1_R _ _).2.2 _
        ((ψA.appearsAround_iff _ _).mpr (NodeMap.splitSide_cell_appearsAround (farA I).hM
          (farA I).hχ (farA I).isCycle (I.Ma.refs k) (I.Ma.cell_ord _ (List.getElem_mem k.2))
          (I.Ma.cell_nd _ (List.getElem_mem k.2)).1 hA)))))
    embFarA_cell_appB := fun k hB =>
      (hP4_L _ _).2.2 _ ((hP3_L _ _).2.2 _ ((hP2_L _ _).2.2 _ ((hP1_R _ _).2.2 _
        ((ψA.appearsAround_iff _ _).mpr ((farA I).splitSide_cell_appearsAround_B (I.Ma.refs k)
          (I.Ma.cell_ord _ (List.getElem_mem k.2)) (I.Ma.cell_nd _ (List.getElem_mem k.2)).1
          hB)))))
    embFarRA := embRA
    embFarRA_ne_outer := fun f hf h =>
      hSF2_LR _ _ _ _ ((hSF3_L _ _ _ _).mp ((hSF4_L _ _ _ _).mp h)).symm
    embFarRA_ne_hole := fun f hf => hSF4_LR _ _ _ _
    embFarRA_sameFace := fun f1 h1 f2 h2 =>
      (hSF4_L _ _ _ _).trans <| (hSF3_L _ _ _ _).trans <| (hSF2_R _ _ _ _).trans
        (lcCut_in_sameFace (farRA I).hM (farRA I).hχ (farRA I).isCycle ψRA h1 h2)
    embFarRA_cell_appA := fun k hA =>
      (hP4_L _ _).2.2 _ ((hP3_L _ _).2.2 _ ((hP2_R _ _).2.2 _
        ((ψRA.appearsAround_iff _ _).mpr (NodeMap.splitSide_cell_appearsAround (farRA I).hM
          (farRA I).hχ (farRA I).isCycle (I.MA.refs k) (I.MA.cell_ord _ (List.getElem_mem k.2))
          (I.MA.cell_nd _ (List.getElem_mem k.2)).1 hA))))
    embFarRA_cell_appB := fun k hB =>
      (hP4_L _ _).2.2 _ ((hP3_L _ _).2.2 _ ((hP2_R _ _).2.2 _
        ((ψRA.appearsAround_iff _ _).mpr ((farRA I).splitSide_cell_appearsAround_B (I.MA.refs k)
          (I.MA.cell_ord _ (List.getElem_mem k.2)) (I.MA.cell_nd _ (List.getElem_mem k.2)).1
          hB))))
    embFarRB := embRB
    embFarRB_ne_outer := fun f hf h => hSF3_LR _ _ _ _ ((hSF4_L _ _ _ _).mp h).symm
    embFarRB_ne_hole := fun f hf => hSF4_LR _ _ _ _
    embFarRB_sameFace := fun f1 h1 f2 h2 =>
      (hSF4_L _ _ _ _).trans <| (hSF3_R _ _ _ _).trans
        (lcCut_in_sameFace (farRB I).hM (farRB I).hχ (farRB I).isCycle ψRB h1 h2)
    embFarRB_cell_appA := fun k hA =>
      (hP4_L _ _).2.2 _ ((hP3_R _ _).2.2 _
        ((ψRB.appearsAround_iff _ _).mpr (NodeMap.splitSide_cell_appearsAround (farRB I).hM
          (farRB I).hχ (farRB I).isCycle (I.MB.refs k) (I.MB.cell_ord _ (List.getElem_mem k.2))
          (I.MB.cell_nd _ (List.getElem_mem k.2)).1 hA)))
    embFarRB_cell_appB := fun k hB =>
      (hP4_L _ _).2.2 _ ((hP3_R _ _).2.2 _
        ((ψRB.appearsAround_iff _ _).mpr ((farRB I).splitSide_cell_appearsAround_B (I.MB.refs k)
          (I.MB.cell_ord _ (List.getElem_mem k.2)) (I.MB.cell_nd _ (List.getElem_mem k.2)).1
          hB)))
    embNear_ne_embFarA := fun f1 h1a h1b f2 h2 h => hSF4_LR _ _ _ _ h.symm
    embNear_ne_embFarRA := fun f1 h1a h1b f2 h2 h => hSF4_LR _ _ _ _ h.symm
    embNear_ne_embFarRB := fun f1 h1a h1b f2 h2 h => hSF4_LR _ _ _ _ h.symm
    embFarA_ne_embFarRA := fun f1 h1 f2 h2 h =>
      hSF2_LR _ _ _ _ ((hSF3_L _ _ _ _).mp ((hSF4_L _ _ _ _).mp h))
    embFarA_ne_embFarRB := fun f1 h1 f2 h2 h => hSF3_LR _ _ _ _ ((hSF4_L _ _ _ _).mp h)
    embFarRA_ne_embFarRB := fun f1 h1 f2 h2 h => hSF3_LR _ _ _ _ ((hSF4_L _ _ _ _).mp h)
  }
  rw [hGoal]
  refine ⟨D, by rw [pastes_fst], by rw [hembA_val I.fsite hfsite_far],
    by rw [liftP_three, ← hψNb]; exact hvR4 _ hhole_ne, hembN_val, hembA_val, hembRA_val,
    hembRB_val⟩

end

end MinorDecomp.HandleHostCert
