module

public import MinorDecomp.Nest.LetterHandleHostExcl
public import MinorDecomp.Nest.BandSurface
import MinorDecomp.Nest.LetterCrossHostPaste
import MinorDecomp.Maps.Surfaces
import all MinorDecomp.Nest.CycleSplit
import MinorDecomp.Wram.FastArithHook

/-!
# Near split and four-way paste for the handle host (Lemma 10.7)

Given `I : LetterHandleHostInput S Z Vout Eout sph`, this file performs:
1. The near split `nearMap I := sph.M.splitSide ... (sph.Γ top) ... sph.fOut`, producing a sphere
   with sealing face `nearBdry I` carrying `sph.topList` and an aligned simple face `fOut_aligned`
   matching the opening face `f_open` of `handleBandSkeleton_full`;
2. Four successive `NodeMap.pasteSimpleFace_by_faceLabs` pastes gluing `(farA I).farMap`,
   `(farRA I).farMap`, `(farRB I).farMap`, and `nearMap I` onto the handle skeleton `B`;
3. Packaging the resulting torus host map (`eulerChar = 0`, `IsOrientable`) and its four face
   embeddings into `HandleHostMapData I`.
-/

namespace MinorDecomp.HandleHost

@[expose] public section

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterHandleHostInput S Z Vout Eout sph)

/-! ## Step 1: the near split `nearMap I` of `sph` along `sph.Γ (top n)` -/

/-- The near piece cut from `sph` along the top trace `Γ (top n)` on the `fOut` side. -/
noncomputable abbrev nearMap (_I : LetterHandleHostInput S Z Vout Eout sph) : NodeMap :=
  sph.M.splitSide sph.valid sph.sphere (sph.Γ (BandSphere.top n))
    (sph.Γ_cyc (BandSphere.top n)) sph.fOut

/-- The sealing face of `nearMap I` (bound to `sph.topList`). -/
noncomputable abbrev nearBdry (I : LetterHandleHostInput S Z Vout Eout sph) : Fin (nearMap I).F :=
  sph.M.toMap.splitBdryFlag sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
    (sph.Γ_cyc (BandSphere.top n)) sph.fOut

theorem nearMap_valid : (nearMap I).IsValid := bandSphere_nearMap_valid sph
theorem nearMap_euler : (nearMap I).eulerChar = 2 := bandSphere_nearMap_euler sph
theorem nearMap_isNode_imp {v : ℕ} (hv : (nearMap I).IsNode v) : sph.M.IsNode v :=
  bandSphere_nearMap_isNode_imp sph hv
theorem nearMap_isNode_not_ports {v : ℕ} (hv : (nearMap I).IsNode v) : v ∉ sph.ports :=
  bandSphere_nearMap_isNode_not_ports sph hv
theorem nearMap_isNode_coreV_imp_topList {v : ℕ} (hv : (nearMap I).IsNode v)
    (hcore : v ∈ sph.coreV) : v ∈ sph.topList :=
  bandSphere_nearMap_isNode_coreV_imp_topList sph hv hcore
theorem topList_nodup (_I : LetterHandleHostInput S Z Vout Eout sph) : sph.topList.Nodup :=
  bandSphere_topList_nodup sph
theorem nearBdry_appearsAround : (nearMap I).AppearsAround (nearBdry I) sph.topList :=
  bandSphere_nearBdry_appearsAround sph
theorem mem_topList_isNode_nearMap {v : ℕ} (hv : v ∈ sph.topList) : (nearMap I).IsNode v :=
  bandSphere_mem_topList_isNode_nearMap sph hv

/-- There is a simple flag `fOut_aligned` in `nearMap I` in the same face as `splitIn sph.fOut`
whose `faceLabs` match `(fOpenLabs I).map some`. -/
theorem exists_fOut_aligned :
    ∃ fOut_aligned : Fin (nearMap I).F,
      (nearMap I).SameFace
        (sph.M.toMap.splitIn sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
          (sph.Γ_cyc (BandSphere.top n)) sph.fOut sph.fOut (Or.inl (Relation.EqvGen.refl _)))
        fOut_aligned ∧
      (nearMap I).IsSimpleFace fOut_aligned ∧
      (nearMap I).faceLabs fOut_aligned = (fOpenLabs I).map some :=
  bandSphere_exists_fOut_aligned sph (sph_fOut_simple I) I.ft_labs (open_face_eq_ft_reverse I) <| by
    simp only [letterHandleFt, List.length_append, List.length_dropLast, List.length_reverse, I.W1.hlen]
    have := I.W1.hΦ; wr_omega

/-! ## Step 4: the four-way paste packaging `HandleHostMapData` -/

/-- The assembled torus host map and its four source-face embeddings. -/
structure HandleHostMapData (I : LetterHandleHostInput S Z Vout Eout sph) where
  M : NodeMap
  valid : M.IsValid
  euler : M.eulerChar = 0
  orient : M.IsOrientable
  outer : Fin M.F
  outer_app : M.AppearsAround outer S.sites
  hole : Fin M.F
  hole_app : M.AppearsAround hole sph.topList
  hole_ne_outer : ¬ M.SameFace hole outer
  isNode_iff : ∀ v, M.IsNode v ↔
    (farA I).farMap.IsNode v ∨ (farRA I).farMap.IsNode v ∨
    (farRB I).farMap.IsNode v ∨ (nearMap I).IsNode v
  embNear : ∀ f : Fin sph.M.F,
    onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut f →
    ¬ sph.M.SameFace sph.fOut f → Fin M.F
  embNear_ne_outer : ∀ f h1 h2, ¬ M.SameFace (embNear f h1 h2) outer
  embNear_ne_hole : ∀ f h1 h2, ¬ M.SameFace (embNear f h1 h2) hole
  embNear_sameFace : ∀ f1 h1a h1b f2 h2a h2b,
    M.SameFace (embNear f1 h1a h1b) (embNear f2 h2a h2b) ↔ sph.M.SameFace f1 f2
  embNear_cell_app : ∀ (t : Fin sph.cells.length)
    (ht : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA),
    M.AppearsAround (embNear (sph.refs t).faceA ht (sph_cell_ne_fOut I t).1) sph.cells[t].ports
  embFarA : ∀ f : Fin I.Ma.M.F,
    onChosenSide I.Ma.M.toMap (farA I).C (farA I).side f → Fin M.F
  embFarA_ne_outer : ∀ f hf, ¬ I.Ma.M.SameFace f I.fsite → ¬ M.SameFace (embFarA f hf) outer
  embFarA_ne_hole : ∀ f hf, ¬ M.SameFace (embFarA f hf) hole
  embFarA_sameFace : ∀ f1 h1 f2 h2,
    M.SameFace (embFarA f1 h1) (embFarA f2 h2) ↔ I.Ma.M.SameFace f1 f2
  embFarA_cell_appA : ∀ (k : Fin I.Ma.cells.length)
    (hA : onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceA),
    M.AppearsAround (embFarA (I.Ma.refs k).faceA hA) I.Ma.cells[k].ports
  embFarA_cell_appB : ∀ (k : Fin I.Ma.cells.length)
    (hB : onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceB),
    M.AppearsAround (embFarA (I.Ma.refs k).faceB hB) I.Ma.cells[k].ports
  embFarRA : ∀ f : Fin I.MA.M.F,
    onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side f → Fin M.F
  embFarRA_ne_outer : ∀ f hf, ¬ M.SameFace (embFarRA f hf) outer
  embFarRA_ne_hole : ∀ f hf, ¬ M.SameFace (embFarRA f hf) hole
  embFarRA_sameFace : ∀ f1 h1 f2 h2,
    M.SameFace (embFarRA f1 h1) (embFarRA f2 h2) ↔ I.MA.M.SameFace f1 f2
  embFarRA_cell_appA : ∀ (k : Fin I.MA.cells.length)
    (hA : onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceA),
    M.AppearsAround (embFarRA (I.MA.refs k).faceA hA) I.MA.cells[k].ports
  embFarRA_cell_appB : ∀ (k : Fin I.MA.cells.length)
    (hB : onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceB),
    M.AppearsAround (embFarRA (I.MA.refs k).faceB hB) I.MA.cells[k].ports
  embFarRB : ∀ f : Fin I.MB.M.F,
    onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side f → Fin M.F
  embFarRB_ne_outer : ∀ f hf, ¬ M.SameFace (embFarRB f hf) outer
  embFarRB_ne_hole : ∀ f hf, ¬ M.SameFace (embFarRB f hf) hole
  embFarRB_sameFace : ∀ f1 h1 f2 h2,
    M.SameFace (embFarRB f1 h1) (embFarRB f2 h2) ↔ I.MB.M.SameFace f1 f2
  embFarRB_cell_appA : ∀ (k : Fin I.MB.cells.length)
    (hA : onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceA),
    M.AppearsAround (embFarRB (I.MB.refs k).faceA hA) I.MB.cells[k].ports
  embFarRB_cell_appB : ∀ (k : Fin I.MB.cells.length)
    (hB : onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceB),
    M.AppearsAround (embFarRB (I.MB.refs k).faceB hB) I.MB.cells[k].ports
  embNear_ne_embFarA : ∀ f1 h1a h1b f2 h2, ¬ M.SameFace (embNear f1 h1a h1b) (embFarA f2 h2)
  embNear_ne_embFarRA : ∀ f1 h1a h1b f2 h2, ¬ M.SameFace (embNear f1 h1a h1b) (embFarRA f2 h2)
  embNear_ne_embFarRB : ∀ f1 h1a h1b f2 h2, ¬ M.SameFace (embNear f1 h1a h1b) (embFarRB f2 h2)
  embFarA_ne_embFarRA : ∀ f1 h1 f2 h2, ¬ M.SameFace (embFarA f1 h1) (embFarRA f2 h2)
  embFarA_ne_embFarRB : ∀ f1 h1 f2 h2, ¬ M.SameFace (embFarA f1 h1) (embFarRB f2 h2)
  embFarRA_ne_embFarRB : ∀ f1 h1 f2 h2, ¬ M.SameFace (embFarRA f1 h1) (embFarRB f2 h2)

/-- Build `HandleHostMapData I` by gluing `(farA I).farMap`, `(farRA I).farMap`,
`(farRB I).farMap`, and `nearMap I` onto `handleBandSkeleton_full`. -/
theorem buildHandleHostMap : Nonempty (HandleHostMapData I) := by
  -- 0. Handle skeleton B
  obtain ⟨B, f_outer, f_rect1, f_rect2, f_open, hB_val, hB_chi, hB_ori, hB_node,
    hS_outer, hS_rect1, hS_rect2, hS_open,
    hne_or1, hne_or2, hne_oo, hne_r1r2, hne_r1o, hne_r2o,
    hl_outer, hl_rect1, hl_rect2, hl_open, _⟩ :=
    handleBandSkeleton_full (c0 I) (c1 I) (c2 I) (c3 I) (c4 I) (c5 I) (c6 I) (c7 I)
      (sX1 I) (sG1 I) (sX2 I) (sG2 I) (sY1 I) (sG3 I) (sY2 I) (sG4 I)
      (sR1 I) (sL1 I) (sR2 I) (sL2 I) (skel_nodup I)
  -- 1. Paste 1: B (at f_outer) + (farA I).farMap (at rotated bdry)
  let rA := (letterSeg (XbA I) I.W4.startLab (c0 I)).length
  let xA : Fin (farA I).farMap.F := (farA I).farMap.faceStep^[rA] (farA I).bdry
  have hxA_S : (farA I).farMap.IsSimpleFace xA := ((farA I).farMap_bdry_rotate rA).1
  have hxA_labs : B.faceLabs f_outer = (farA I).farMap.faceLabs xA := by
    rw [hl_outer, ((farA I).farMap_bdry_rotate rA).2, farA_ν_rotate I]
  have hxA_sf : (farA I).farMap.SameFace (farA I).bdry xA :=
    (farA I).farMap.toMap.sameFace_faceStep_iterate (farA I).bdry rA
  have hdisj1 : ∀ v, B.IsNode v → (farA I).farMap.IsNode v → some v ∈ B.faceLabs f_outer := by
    intro v hBv hAv
    rw [hl_outer]
    exact List.mem_map.mpr ⟨v, paste1_disj I ((hB_node v).mp hBv) hAv, rfl⟩
  obtain ⟨P1, inL1, inR1, hP1_val, hP1_chi, hP1_ori, hP1_node, hP1_L, hP1_R,
    hSF1_L, hSF1_R, hSF1_LR⟩ :=
    pasteSimpleFace_ex hB_val (farA I).farMap_valid hS_outer hxA_S hxA_labs hdisj1
  -- 2. Paste 2: P1 (at inL1 f_rect1) + (farRA I).farMap (at rotated bdry)
  let f_rect1_1 : Fin P1.F := inL1 f_rect1 hne_or1
  let rRA := (letterSeg (XbA I) I.SA1.startLab (c0 I)).length
  let xRA : Fin (farRA I).farMap.F := (farRA I).farMap.faceStep^[rRA] (farRA I).bdry
  have hxRA_S : (farRA I).farMap.IsSimpleFace xRA := ((farRA I).farMap_bdry_rotate rRA).1
  have hxRA_labs : P1.faceLabs f_rect1_1 = (farRA I).farMap.faceLabs xRA := by
    rw [(hP1_L f_rect1 hne_or1).1, hl_rect1, ((farRA I).farMap_bdry_rotate rRA).2, farRA_ν_rotate I]
  have hxRA_sf : (farRA I).farMap.SameFace (farRA I).bdry xRA :=
    (farRA I).farMap.toMap.sameFace_faceStep_iterate (farRA I).bdry rRA
  have hdisj2 : ∀ v, P1.IsNode v → (farRA I).farMap.IsNode v → some v ∈ P1.faceLabs f_rect1_1 := by
    intro v h1v hRAv
    rw [(hP1_L f_rect1 hne_or1).1, hl_rect1]
    have h1' : v ∈ skelLabs I ∨ (farA I).farMap.IsNode v :=
      ((hP1_node v).mp h1v).imp (hB_node v).mp id
    exact List.mem_map.mpr ⟨v, paste2_disj I h1' hRAv, rfl⟩
  obtain ⟨P2, inL2, inR2, hP2_val, hP2_chi, hP2_ori, hP2_node, hP2_L, hP2_R,
    hSF2_L, hSF2_R, hSF2_LR⟩ :=
    pasteSimpleFace_ex hP1_val (farRA I).farMap_valid ((hP1_L f_rect1 hne_or1).2.1 hS_rect1)
      hxRA_S hxRA_labs hdisj2
  -- 3. Paste 3: P2 (at inL2 (inL1 f_rect2)) + (farRB I).farMap (at rotated bdry)
  let f_rect2_1 : Fin P1.F := inL1 f_rect2 hne_or2
  have hf_rect2_1_ne : ¬ P1.SameFace f_rect1_1 f_rect2_1 := fun h =>
    hne_r1r2 ((hSF1_L f_rect1 hne_or1 f_rect2 hne_or2).mp h)
  let f_rect2_2 : Fin P2.F := inL2 f_rect2_1 hf_rect2_1_ne
  let rRB := (letterSeg (XbB I) I.SB1.startLab (c2 I)).length
  let xRB : Fin (farRB I).farMap.F := (farRB I).farMap.faceStep^[rRB] (farRB I).bdry
  have hxRB_S : (farRB I).farMap.IsSimpleFace xRB := ((farRB I).farMap_bdry_rotate rRB).1
  have hxRB_labs : P2.faceLabs f_rect2_2 = (farRB I).farMap.faceLabs xRB := by
    rw [(hP2_L f_rect2_1 hf_rect2_1_ne).1, (hP1_L f_rect2 hne_or2).1, hl_rect2,
      ((farRB I).farMap_bdry_rotate rRB).2, farRB_ν_rotate I]
  have hxRB_sf : (farRB I).farMap.SameFace (farRB I).bdry xRB :=
    (farRB I).farMap.toMap.sameFace_faceStep_iterate (farRB I).bdry rRB
  have hdisj3 : ∀ v, P2.IsNode v → (farRB I).farMap.IsNode v → some v ∈ P2.faceLabs f_rect2_2 := by
    intro v h2v hRBv
    rw [(hP2_L f_rect2_1 hf_rect2_1_ne).1, (hP1_L f_rect2 hne_or2).1, hl_rect2]
    have h2' : v ∈ skelLabs I ∨ (farA I).farMap.IsNode v ∨ (farRA I).farMap.IsNode v := by
      rcases (hP2_node v).mp h2v with h1v | hRAv
      · rcases (hP1_node v).mp h1v with hBv | hAv
        · exact Or.inl ((hB_node v).mp hBv)
        · exact Or.inr (Or.inl hAv)
      · exact Or.inr (Or.inr hRAv)
    exact List.mem_map.mpr ⟨v, paste3_disj I h2' hRBv, rfl⟩
  obtain ⟨P3, inL3, inR3, hP3_val, hP3_chi, hP3_ori, hP3_node, hP3_L, hP3_R,
    hSF3_L, hSF3_R, hSF3_LR⟩ :=
    pasteSimpleFace_ex hP2_val (farRB I).farMap_valid
      ((hP2_L f_rect2_1 hf_rect2_1_ne).2.1 ((hP1_L f_rect2 hne_or2).2.1 hS_rect2))
      hxRB_S hxRB_labs hdisj3
  -- 4. Paste 4: P3 (at inL3 (inL2 (inL1 f_open))) + nearMap I (at fOut_aligned)
  let f_open1 : Fin P1.F := inL1 f_open hne_oo
  have hf_open1_ne : ¬ P1.SameFace f_rect1_1 f_open1 := fun h =>
    hne_r1o ((hSF1_L f_rect1 hne_or1 f_open hne_oo).mp h)
  let f_open2 : Fin P2.F := inL2 f_open1 hf_open1_ne
  have hf_open2_ne : ¬ P2.SameFace f_rect2_2 f_open2 := fun h =>
    hne_r2o ((hSF1_L f_rect2 hne_or2 f_open hne_oo).mp ((hSF2_L f_rect2_1 hf_rect2_1_ne f_open1 hf_open1_ne).mp h))
  let f_open3 : Fin P3.F := inL3 f_open2 hf_open2_ne
  obtain ⟨fOut_al, hfOut_al_sf, hfOut_al_S, hfOut_al_labs⟩ := exists_fOut_aligned I
  have hfOut_labs_eq : P3.faceLabs f_open3 = (nearMap I).faceLabs fOut_al := by
    rw [(hP3_L f_open2 hf_open2_ne).1, (hP2_L f_open1 hf_open1_ne).1, (hP1_L f_open hne_oo).1,
      hl_open, hfOut_al_labs]; rfl
  have hdisj4 : ∀ v, P3.IsNode v → (nearMap I).IsNode v → some v ∈ P3.faceLabs f_open3 := by
    intro v h3v hNv
    rw [(hP3_L f_open2 hf_open2_ne).1, (hP2_L f_open1 hf_open1_ne).1, (hP1_L f_open hne_oo).1, hl_open]
    have h3' : v ∈ skelLabs I ∨ (farA I).farMap.IsNode v ∨
        (farRA I).farMap.IsNode v ∨ (farRB I).farMap.IsNode v := by
      rcases (hP3_node v).mp h3v with h2v | hRBv
      · rcases (hP2_node v).mp h2v with h1v | hRAv
        · rcases (hP1_node v).mp h1v with hBv | hAv
          · exact Or.inl ((hB_node v).mp hBv)
          · exact Or.inr (Or.inl hAv)
        · exact Or.inr (Or.inr (Or.inl hRAv))
      · exact Or.inr (Or.inr (Or.inr hRBv))
    exact List.mem_map.mpr ⟨v, paste4_disj I h3' (nearMap_isNode_imp I hNv), rfl⟩
  obtain ⟨P4, inL4, inR4, hP4_val, hP4_chi, hP4_ori, hP4_node, hP4_L, hP4_R,
    hSF4_L, hSF4_R, hSF4_LR⟩ :=
    pasteSimpleFace_ex hP3_val (nearMap_valid I)
      ((hP3_L f_open2 hf_open2_ne).2.1 ((hP2_L f_open1 hf_open1_ne).2.1 ((hP1_L f_open hne_oo).2.1 hS_open)))
      hfOut_al_S hfOut_labs_eq hdisj4
  -- 5. Build the four embeddings and verify all properties.
  have hfsite_far : onChosenSide I.Ma.M.toMap (farA I).C (farA I).side I.fsite :=
    (farA I).onChosenSide_of_far I.fa_fsite I.far_W1 I.far_W2 I.far_W3 I.far_W4
  let embA : ∀ f : Fin I.Ma.M.F, onChosenSide I.Ma.M.toMap (farA I).C (farA I).side f → Fin P4.F :=
    fun f hf =>
      let fA := I.Ma.M.toMap.splitIn (farA I).hM.1 (farA I).hχ (farA I).C (farA I).isCycle (farA I).side f (Or.inl hf)
      have hfA_ne : ¬ (farA I).farMap.SameFace xA fA := fun h =>
        (Map.splitSide_bdryFace_iff (farA I).hM.1 (farA I).hχ (farA I).isCycle fA).mp (hxA_sf.trans h)
          (by rw [Map.splitOut_splitIn]; exact hf)
      let fA1 := inR1 fA hfA_ne
      have hfA1_ne : ¬ P1.SameFace f_rect1_1 fA1 := hSF1_LR f_rect1 hne_or1 fA hfA_ne
      let fA2 := inL2 fA1 hfA1_ne
      have hfA2_ne : ¬ P2.SameFace f_rect2_2 fA2 := fun h =>
        hSF1_LR f_rect2 hne_or2 fA hfA_ne ((hSF2_L f_rect2_1 hf_rect2_1_ne fA1 hfA1_ne).mp h)
      let fA3 := inL3 fA2 hfA2_ne
      have hfA3_ne : ¬ P3.SameFace f_open3 fA3 := fun h =>
        hSF1_LR f_open hne_oo fA hfA_ne
          ((hSF2_L f_open1 hf_open1_ne fA1 hfA1_ne).mp ((hSF3_L f_open2 hf_open2_ne fA2 hfA2_ne).mp h))
      inL4 fA3 hfA3_ne
  let embRA : ∀ f : Fin I.MA.M.F, onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side f → Fin P4.F :=
    fun f hf =>
      let fRA := I.MA.M.toMap.splitIn (farRA I).hM.1 (farRA I).hχ (farRA I).C (farRA I).isCycle (farRA I).side f (Or.inl hf)
      have hfRA_ne : ¬ (farRA I).farMap.SameFace xRA fRA := fun h =>
        (Map.splitSide_bdryFace_iff (farRA I).hM.1 (farRA I).hχ (farRA I).isCycle fRA).mp (hxRA_sf.trans h)
          (by rw [Map.splitOut_splitIn]; exact hf)
      let fRA2 := inR2 fRA hfRA_ne
      have hfRA2_ne : ¬ P2.SameFace f_rect2_2 fRA2 := hSF2_LR f_rect2_1 hf_rect2_1_ne fRA hfRA_ne
      let fRA3 := inL3 fRA2 hfRA2_ne
      have hfRA3_ne : ¬ P3.SameFace f_open3 fRA3 := fun h =>
        hSF2_LR f_open1 hf_open1_ne fRA hfRA_ne ((hSF3_L f_open2 hf_open2_ne fRA2 hfRA2_ne).mp h)
      inL4 fRA3 hfRA3_ne
  let embRB : ∀ f : Fin I.MB.M.F, onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side f → Fin P4.F :=
    fun f hf =>
      let fRB := I.MB.M.toMap.splitIn (farRB I).hM.1 (farRB I).hχ (farRB I).C (farRB I).isCycle (farRB I).side f (Or.inl hf)
      have hfRB_ne : ¬ (farRB I).farMap.SameFace xRB fRB := fun h =>
        (Map.splitSide_bdryFace_iff (farRB I).hM.1 (farRB I).hχ (farRB I).isCycle fRB).mp (hxRB_sf.trans h)
          (by rw [Map.splitOut_splitIn]; exact hf)
      let fRB3 := inR3 fRB hfRB_ne
      have hfRB3_ne : ¬ P3.SameFace f_open3 fRB3 := hSF3_LR f_open2 hf_open2_ne fRB hfRB_ne
      inL4 fRB3 hfRB3_ne
  let embN : ∀ f : Fin sph.M.F,
      onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut f →
      ¬ sph.M.SameFace sph.fOut f → Fin P4.F :=
    fun f hf1 hf2 =>
      let fN := sph.M.toMap.splitIn sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
        (sph.Γ_cyc (BandSphere.top n)) sph.fOut f (Or.inl hf1)
      have hfN_ne : ¬ (nearMap I).SameFace fOut_al fN := fun h => by
        have hsf := hfOut_al_sf.trans h
        have hsf' := (Map.splitSide_sameFace_inSide sph.valid.1 sph.sphere
          (sph.Γ_cyc (BandSphere.top n))
          (by rw [Map.splitOut_splitIn]; exact Relation.EqvGen.refl _)).mp hsf
        rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hsf'
        exact hf2 hsf'
      inR4 fN hfN_ne
  have hhole_ne : ¬ (nearMap I).SameFace fOut_al (nearBdry I) := fun h => by
    have hsf := hfOut_al_sf.trans h
    exact (Map.splitSide_bdryFace_iff sph.valid.1 sph.sphere (sph.Γ_cyc (BandSphere.top n)) _).mp
      hsf.symm (by rw [Map.splitOut_splitIn]; exact Relation.EqvGen.refl _)
  let outer4 : Fin P4.F := embA I.fsite hfsite_far
  let hole4 : Fin P4.F := inR4 (nearBdry I) hhole_ne
  have hP4_chi_eq : P4.eulerChar = 0 := by
    rw [hP4_chi, hP3_chi, hP2_chi, hP1_chi, hB_chi,
      (farA I).farMap_euler, (farRA I).farMap_euler, (farRB I).farMap_euler, nearMap_euler I]
    rfl
  have hP4_ori_ok : P4.IsOrientable := by
    have h1 : P1.IsOrientable :=
      hP1_ori.mpr ⟨hB_ori, Map.isOrientable_of_eulerChar_eq_two (farA I).farMap_valid.1 (farA I).farMap_euler⟩
    have h2 : P2.IsOrientable :=
      hP2_ori.mpr ⟨h1, Map.isOrientable_of_eulerChar_eq_two (farRA I).farMap_valid.1 (farRA I).farMap_euler⟩
    have h3 : P3.IsOrientable :=
      hP3_ori.mpr ⟨h2, Map.isOrientable_of_eulerChar_eq_two (farRB I).farMap_valid.1 (farRB I).farMap_euler⟩
    exact hP4_ori.mpr ⟨h3, Map.isOrientable_of_eulerChar_eq_two (nearMap_valid I).1 (nearMap_euler I)⟩
  have hP4_nodes : ∀ v, P4.IsNode v ↔
      (farA I).farMap.IsNode v ∨ (farRA I).farMap.IsNode v ∨
      (farRB I).farMap.IsNode v ∨ (nearMap I).IsNode v := by
    intro v
    rw [hP4_node, hP3_node, hP2_node, hP1_node]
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
  refine ⟨{
    M := P4
    valid := hP4_val
    euler := hP4_chi_eq
    orient := hP4_ori_ok
    outer := outer4
    outer_app := (hP4_L _ _).2.2 _ ((hP3_L _ _).2.2 _ ((hP2_L _ _).2.2 _ ((hP1_R _ _).2.2 _
      (NodeMap.splitSide_appearsAround_inSide (farA I).hM (farA I).hχ (farA I).isCycle hfsite_far I.fsite_sites))))
    hole := hole4
    hole_app := (hP4_R _ _).2.2 _ (nearBdry_appearsAround I)
    hole_ne_outer := fun h => hSF4_LR _ _ _ _ h.symm
    isNode_iff := hP4_nodes
    embNear := embN
    embNear_ne_outer := fun f h1 h2 h => hSF4_LR _ _ _ _ h.symm
    embNear_ne_hole := fun f h1 h2 h => by
      have hsf := (hSF4_R _ _ _ _).mp h
      exact (Map.splitSide_bdryFace_iff sph.valid.1 sph.sphere (sph.Γ_cyc (BandSphere.top n)) _).mp
        hsf.symm (by rw [Map.splitOut_splitIn]; exact h1)
    embNear_sameFace := fun f1 h1a h1b f2 h2a h2b =>
      (hSF4_R _ _ _ _).trans <|
        (Map.splitSide_sameFace_inSide sph.valid.1 sph.sphere (sph.Γ_cyc (BandSphere.top n))
          (by rw [Map.splitOut_splitIn]; exact h1a)).trans (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn])
    embNear_cell_app := fun t ht =>
      (hP4_R _ _).2.2 _ (NodeMap.splitSide_cell_appearsAround sph.valid sph.sphere
        (sph.Γ_cyc (BandSphere.top n)) (sph.refs t) (sph.cell_ord _ (List.getElem_mem t.2))
        (sph.cell_nd _ (List.getElem_mem t.2)).1 ht)
    embFarA := embA
    embFarA_ne_outer := fun f hf hne h => by
      have h1 := (hSF1_R _ _ _ _).mp ((hSF2_L _ _ _ _).mp ((hSF3_L _ _ _ _).mp ((hSF4_L _ _ _ _).mp h)))
      have h2 := (Map.splitSide_sameFace_inSide (farA I).hM.1 (farA I).hχ (farA I).isCycle
        (by rw [Map.splitOut_splitIn]; exact hf)).mp h1
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at h2
      exact hne h2
    embFarA_ne_hole := fun f hf => hSF4_LR _ _ _ _
    embFarA_sameFace := fun f1 h1 f2 h2 =>
      (hSF4_L _ _ _ _).trans <| (hSF3_L _ _ _ _).trans <| (hSF2_L _ _ _ _).trans <| (hSF1_R _ _ _ _).trans <|
        (Map.splitSide_sameFace_inSide (farA I).hM.1 (farA I).hχ (farA I).isCycle
          (by rw [Map.splitOut_splitIn]; exact h1)).trans (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn])
    embFarA_cell_appA := fun k hA =>
      (hP4_L _ _).2.2 _ ((hP3_L _ _).2.2 _ ((hP2_L _ _).2.2 _ ((hP1_R _ _).2.2 _
        (NodeMap.splitSide_cell_appearsAround (farA I).hM (farA I).hχ (farA I).isCycle (I.Ma.refs k)
          (I.Ma.cell_ord _ (List.getElem_mem k.2)) (I.Ma.cell_nd _ (List.getElem_mem k.2)).1 hA))))
    embFarA_cell_appB := fun k hB =>
      (hP4_L _ _).2.2 _ ((hP3_L _ _).2.2 _ ((hP2_L _ _).2.2 _ ((hP1_R _ _).2.2 _
        ((farA I).splitSide_cell_appearsAround_B (I.Ma.refs k)
          (I.Ma.cell_ord _ (List.getElem_mem k.2)) (I.Ma.cell_nd _ (List.getElem_mem k.2)).1 hB))))
    embFarRA := embRA
    embFarRA_ne_outer := fun f hf h => hSF2_LR _ _ _ _ ((hSF3_L _ _ _ _).mp ((hSF4_L _ _ _ _).mp h)).symm
    embFarRA_ne_hole := fun f hf => hSF4_LR _ _ _ _
    embFarRA_sameFace := fun f1 h1 f2 h2 =>
      (hSF4_L _ _ _ _).trans <| (hSF3_L _ _ _ _).trans <| (hSF2_R _ _ _ _).trans <|
        (Map.splitSide_sameFace_inSide (farRA I).hM.1 (farRA I).hχ (farRA I).isCycle
          (by rw [Map.splitOut_splitIn]; exact h1)).trans (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn])
    embFarRA_cell_appA := fun k hA =>
      (hP4_L _ _).2.2 _ ((hP3_L _ _).2.2 _ ((hP2_R _ _).2.2 _
        (NodeMap.splitSide_cell_appearsAround (farRA I).hM (farRA I).hχ (farRA I).isCycle (I.MA.refs k)
          (I.MA.cell_ord _ (List.getElem_mem k.2)) (I.MA.cell_nd _ (List.getElem_mem k.2)).1 hA)))
    embFarRA_cell_appB := fun k hB =>
      (hP4_L _ _).2.2 _ ((hP3_L _ _).2.2 _ ((hP2_R _ _).2.2 _
        ((farRA I).splitSide_cell_appearsAround_B (I.MA.refs k)
          (I.MA.cell_ord _ (List.getElem_mem k.2)) (I.MA.cell_nd _ (List.getElem_mem k.2)).1 hB)))
    embFarRB := embRB
    embFarRB_ne_outer := fun f hf h => hSF3_LR _ _ _ _ ((hSF4_L _ _ _ _).mp h).symm
    embFarRB_ne_hole := fun f hf => hSF4_LR _ _ _ _
    embFarRB_sameFace := fun f1 h1 f2 h2 =>
      (hSF4_L _ _ _ _).trans <| (hSF3_R _ _ _ _).trans <|
        (Map.splitSide_sameFace_inSide (farRB I).hM.1 (farRB I).hχ (farRB I).isCycle
          (by rw [Map.splitOut_splitIn]; exact h1)).trans (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn])
    embFarRB_cell_appA := fun k hA =>
      (hP4_L _ _).2.2 _ ((hP3_R _ _).2.2 _
        (NodeMap.splitSide_cell_appearsAround (farRB I).hM (farRB I).hχ (farRB I).isCycle (I.MB.refs k)
          (I.MB.cell_ord _ (List.getElem_mem k.2)) (I.MB.cell_nd _ (List.getElem_mem k.2)).1 hA))
    embFarRB_cell_appB := fun k hB =>
      (hP4_L _ _).2.2 _ ((hP3_R _ _).2.2 _
        ((farRB I).splitSide_cell_appearsAround_B (I.MB.refs k)
          (I.MB.cell_ord _ (List.getElem_mem k.2)) (I.MB.cell_nd _ (List.getElem_mem k.2)).1 hB))
    embNear_ne_embFarA := fun f1 h1a h1b f2 h2 h => hSF4_LR _ _ _ _ h.symm
    embNear_ne_embFarRA := fun f1 h1a h1b f2 h2 h => hSF4_LR _ _ _ _ h.symm
    embNear_ne_embFarRB := fun f1 h1a h1b f2 h2 h => hSF4_LR _ _ _ _ h.symm
    embFarA_ne_embFarRA := fun f1 h1 f2 h2 h => hSF2_LR _ _ _ _ ((hSF3_L _ _ _ _).mp ((hSF4_L _ _ _ _).mp h))
    embFarA_ne_embFarRB := fun f1 h1 f2 h2 h => hSF3_LR _ _ _ _ ((hSF4_L _ _ _ _).mp h)
    embFarRA_ne_embFarRB := fun f1 h1 f2 h2 h => hSF3_LR _ _ _ _ ((hSF4_L _ _ _ _).mp h)
  }⟩

end

end MinorDecomp.HandleHost
