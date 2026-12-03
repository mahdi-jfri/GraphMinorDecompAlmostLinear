module

public import MinorDecomp.Nest.LetterCrossHostPaste
import all MinorDecomp.Nest.CycleSplit

/-!
# Cell assembly and face/edge separation for the crosscap host (Lemma 10.7)

Given `I : LetterCrossHostInput S Z Vout Eout sph` and `D : CrossHostMapData I`, this file defines
the assembled cell list `crossAllCells D` and rendition `crossHost D`, and proves:
* `TwoChordFar.node_cover`: every node of a source map lies in `farMap`, `ch1.piece`, or `ch2.piece`;
* `crossIdx_classify`: region classification of every cell index;
* `crossHost_nodes_V`, `crossHost_cell_verts_V`, `crossHost_cell_edisj`, `crossHost_cell_valid`,
  `crossHost_cell_ne_outer`, `crossHost_cell_faces`.
-/

namespace MinorDecomp

@[expose] public section

theorem TwoChordFar.node_cover {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {ch1 ch2 : LetterChord M f Ω} (F : TwoChordFar ch1 ch2) {v : ℕ} (hv : M.IsNode v) :
    F.farMap.IsNode v ∨ ch1.piece.IsNode v ∨ ch2.piece.IsNode v := by
  obtain ⟨z, hlz⟩ := hv
  by_cases hfar : onChosenSide M.toMap F.C F.side z
  · exact Or.inl ((NodeMap.splitSide_isNode_iff F.hM F.hχ F.isCycle v).mpr ⟨z, Or.inl hfar, hlz⟩)
  by_cases h1 : onChosenSide M.toMap ch1.C ch1.side z
  · exact Or.inr (Or.inl ((NodeMap.splitSide_isNode_iff ch1.hM ch1.hχ ch1.isCycle v).mpr ⟨z, Or.inl h1, hlz⟩))
  by_cases h2 : onChosenSide M.toMap ch2.C ch2.side z
  · exact Or.inr (Or.inr ((NodeMap.splitSide_isNode_iff ch2.hM ch2.hχ ch2.isCycle v).mpr ⟨z, Or.inl h2, hlz⟩))
  have hfz : M.SameFace f z := by
    by_contra hnf
    exact hfar (F.onChosenSide_of_far hnf h1 h2)
  have hvΩ : v ∈ Ω := by
    have hmem := mem_faceLabs_of_sameFace F.hM hfz hlz
    rw [F.hΩ] at hmem
    obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
    exact Option.some.inj heq ▸ hw
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hvΩ
  rcases F.mod_cases m hm with ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩
  · left
    have hν : Ω[m]'hm ∈ F.ν := F.mem_ν_iff.mpr (Or.inl ⟨d, hd, by congr 1⟩)
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hν
    exact (NodeMap.splitSide_isNode_iff F.hM F.hχ F.isCycle _).mpr
      ⟨F.C[k]'(F.len_eq.symm ▸ hk), Or.inr ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩,
        hkeq ▸ F.lab_C ⟨k, F.len_eq.symm ▸ hk⟩⟩
  · right; left
    have hν : Ω[m]'hm ∈ ch1.ν :=
      List.mem_append_right _ (F.mem_arcLabs.mpr ⟨d, hd, by congr 1⟩)
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hν
    exact (NodeMap.splitSide_isNode_iff ch1.hM ch1.hχ ch1.isCycle _).mpr
      ⟨ch1.C[k]'(ch1.len_eq.symm ▸ hk), Or.inr ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩,
        hkeq ▸ ch1.lab_C ⟨k, ch1.len_eq.symm ▸ hk⟩⟩
  · left
    have hν : Ω[m]'hm ∈ F.ν := F.mem_ν_iff.mpr (Or.inr (Or.inr (Or.inl ⟨d, hd, by congr 1⟩)))
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hν
    exact (NodeMap.splitSide_isNode_iff F.hM F.hχ F.isCycle _).mpr
      ⟨F.C[k]'(F.len_eq.symm ▸ hk), Or.inr ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩,
        hkeq ▸ F.lab_C ⟨k, F.len_eq.symm ▸ hk⟩⟩
  · right; right
    have hν : Ω[m]'hm ∈ ch2.ν :=
      List.mem_append_right _ (F.mem_arcLabs.mpr ⟨d, hd, by congr 1⟩)
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hν
    exact (NodeMap.splitSide_isNode_iff ch2.hM ch2.hχ ch2.isCycle _).mpr
      ⟨ch2.C[k]'(ch2.len_eq.symm ▸ hk), Or.inr ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩,
        hkeq ▸ ch2.lab_C ⟨k, ch2.len_eq.symm ▸ hk⟩⟩

namespace LetterCrossHostInput.CrossHostMapData

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  {I : LetterCrossHostInput S Z Vout Eout sph} (D : LetterCrossHostInput.CrossHostMapData I)

/-- The vortex cell of the host rendition, bounded by `sph.topList`. -/
def holeCell : Cell := ⟨sph.topList, sph.topList, [], D.hole.1⟩

/-- Indices of cells of `sph.cells` on the `fOut` side of `Γ (top n)`. -/
noncomputable def nearIdx (_D : LetterCrossHostInput.CrossHostMapData I) : List (Fin sph.cells.length) :=
  open Classical in
  (List.finRange sph.cells.length).filter fun t =>
    decide (onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA)

/-- Repackaged near cell with its host face index. -/
noncomputable def nearCellOf (t : Fin sph.cells.length) : Cell :=
  open Classical in
  if ht : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA then
    { sph.cells[t] with face := (D.embNear (sph.refs t).faceA ht (I.sph_cell_ne_fOut t).1).1 }
  else sph.cells[t]

/-- Indices of non-kept cells of `I.Ma.cells`. -/
noncomputable def farAIdx (_D : LetterCrossHostInput.CrossHostMapData I) : List (Fin I.Ma.cells.length) :=
  open Classical in
  (List.finRange I.Ma.cells.length).filter fun k => decide (¬ I.IsKeptA k)

/-- Repackaged far annulus cell with its host face index (`faceA` or `faceB` on the far side). -/
noncomputable def farACellOf (k : Fin I.Ma.cells.length) : Cell :=
  open Classical in
  if hA : onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceA then
    { I.Ma.cells[k] with face := (D.embFarA (I.Ma.refs k).faceA hA).1 }
  else if hB : onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceB then
    { I.Ma.cells[k] with face := (D.embFarA (I.Ma.refs k).faceB hB).1 }
  else I.Ma.cells[k]

/-- Indices of non-kept cells of `I.Mr.cells`. -/
noncomputable def farRIdx (_D : LetterCrossHostInput.CrossHostMapData I) : List (Fin I.Mr.cells.length) :=
  open Classical in
  (List.finRange I.Mr.cells.length).filter fun k => decide (¬ I.IsKeptR k)

/-- Repackaged far rectangle cell with its host face index (`faceA` or `faceB` on the far side). -/
noncomputable def farRCellOf (k : Fin I.Mr.cells.length) : Cell :=
  open Classical in
  if hA : onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceA then
    { I.Mr.cells[k] with face := (D.embFarR (I.Mr.refs k).faceA hA).1 }
  else if hB : onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceB then
    { I.Mr.cells[k] with face := (D.embFarR (I.Mr.refs k).faceB hB).1 }
  else I.Mr.cells[k]

/-- All cells of the host rendition: `holeCell`, then near, far annulus, and far rectangle cells. -/
noncomputable def allCells : List Cell :=
  D.holeCell :: (D.nearIdx.map D.nearCellOf ++ D.farAIdx.map D.farACellOf ++ D.farRIdx.map D.farRCellOf)

/-- The assembled host rendition. -/
noncomputable def toRendition : Rendition :=
  { map := D.M, outer := D.outer.1, cells := D.allCells, center := 0 }

theorem nearCellOf_pve (t : Fin sph.cells.length) :
    (D.nearCellOf t).ports = sph.cells[t].ports ∧
    (D.nearCellOf t).verts = sph.cells[t].verts ∧
    (D.nearCellOf t).edges = sph.cells[t].edges := by
  unfold nearCellOf; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem farACellOf_pve (k : Fin I.Ma.cells.length) :
    (D.farACellOf k).ports = I.Ma.cells[k].ports ∧
    (D.farACellOf k).verts = I.Ma.cells[k].verts ∧
    (D.farACellOf k).edges = I.Ma.cells[k].edges := by
  unfold farACellOf; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem farRCellOf_pve (k : Fin I.Mr.cells.length) :
    (D.farRCellOf k).ports = I.Mr.cells[k].ports ∧
    (D.farRCellOf k).verts = I.Mr.cells[k].verts ∧
    (D.farRCellOf k).edges = I.Mr.cells[k].edges := by
  unfold farRCellOf; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem mem_nearIdx (t : Fin sph.cells.length) :
    t ∈ D.nearIdx ↔
      onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA := by
  classical simp [nearIdx]

theorem mem_farAIdx (k : Fin I.Ma.cells.length) : k ∈ D.farAIdx ↔ ¬ I.IsKeptA k := by
  classical simp [farAIdx]

theorem mem_farRIdx (k : Fin I.Mr.cells.length) : k ∈ D.farRIdx ↔ ¬ I.IsKeptR k := by
  classical simp [farRIdx]

theorem nearIdx_nd : D.nearIdx.Nodup := (List.nodup_finRange _).filter _
theorem farAIdx_nd : D.farAIdx.Nodup := (List.nodup_finRange _).filter _
theorem farRIdx_nd : D.farRIdx.Nodup := (List.nodup_finRange _).filter _

theorem farA_side {k : Fin I.Ma.cells.length} (hk : ¬ I.IsKeptA k) :
    onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceA ∨
    onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceB := by
  rcases I.farA.cell_classify (I.Ma.refs k) (I.Ma.cell_nd _ (List.getElem_mem k.2)).1
      (I.Ma_off.1 k).1 (I.Ma_off.1 k).2.1 with h1 | h2 | h3
  · exact absurd (Or.inl h1) hk
  · exact absurd (Or.inr h2) hk
  · exact h3

theorem farR_side {k : Fin I.Mr.cells.length} (hk : ¬ I.IsKeptR k) :
    onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceA ∨
    onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceB := by
  rcases I.farR.cell_classify (I.Mr.refs k) (I.Mr.cell_nd _ (List.getElem_mem k.2)).1
      (I.Mr_off k).1 (I.Mr_off k).2.1 with h2 | h1 | h3
  · exact absurd (Or.inr h2) hk
  · exact absurd (Or.inl h1) hk
  · exact h3

theorem nearCellOf_face (t : Fin sph.cells.length)
    (ht : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA) :
    ∃ hlt : (D.nearCellOf t).face < D.M.F,
      (⟨(D.nearCellOf t).face, hlt⟩ : Fin D.M.F) =
        D.embNear (sph.refs t).faceA ht (I.sph_cell_ne_fOut t).1 := by
  have hEq : (D.nearCellOf t).face = (D.embNear (sph.refs t).faceA ht (I.sph_cell_ne_fOut t).1).1 := by
    simp [nearCellOf, ht]
  exact ⟨hEq ▸ (D.embNear _ _ _).2, Fin.ext hEq⟩

theorem farACellOf_face (k : Fin I.Ma.cells.length) (hk : ¬ I.IsKeptA k) :
    ∃ hlt : (D.farACellOf k).face < D.M.F,
      (∃ hA : onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceA,
        (⟨(D.farACellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarA (I.Ma.refs k).faceA hA) ∨
      (∃ hB : onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceB,
        (⟨(D.farACellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarA (I.Ma.refs k).faceB hB) := by
  by_cases hA : onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceA
  · have hEq : (D.farACellOf k).face = (D.embFarA (I.Ma.refs k).faceA hA).1 := by simp [farACellOf, hA]
    exact ⟨hEq ▸ (D.embFarA _ _).2, Or.inl ⟨hA, Fin.ext hEq⟩⟩
  · have hB : onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceB :=
      (farA_side hk).resolve_left hA
    have hEq : (D.farACellOf k).face = (D.embFarA (I.Ma.refs k).faceB hB).1 := by simp [farACellOf, hA, hB]
    exact ⟨hEq ▸ (D.embFarA _ _).2, Or.inr ⟨hB, Fin.ext hEq⟩⟩

theorem farRCellOf_face (k : Fin I.Mr.cells.length) (hk : ¬ I.IsKeptR k) :
    ∃ hlt : (D.farRCellOf k).face < D.M.F,
      (∃ hA : onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceA,
        (⟨(D.farRCellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarR (I.Mr.refs k).faceA hA) ∨
      (∃ hB : onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceB,
        (⟨(D.farRCellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarR (I.Mr.refs k).faceB hB) := by
  by_cases hA : onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceA
  · have hEq : (D.farRCellOf k).face = (D.embFarR (I.Mr.refs k).faceA hA).1 := by simp [farRCellOf, hA]
    exact ⟨hEq ▸ (D.embFarR _ _).2, Or.inl ⟨hA, Fin.ext hEq⟩⟩
  · have hB : onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceB :=
      (farR_side hk).resolve_left hA
    have hEq : (D.farRCellOf k).face = (D.embFarR (I.Mr.refs k).faceB hB).1 := by simp [farRCellOf, hA, hB]
    exact ⟨hEq ▸ (D.embFarR _ _).2, Or.inr ⟨hB, Fin.ext hEq⟩⟩

theorem idx_classify (i : Fin D.allCells.length) :
    (i.1 = 0 ∧ D.allCells[i] = D.holeCell) ∨
    (∃ (t : Fin sph.cells.length) (p : Fin D.nearIdx.length),
      D.nearIdx[p] = t ∧ i.1 = 1 + p.1 ∧ D.allCells[i] = D.nearCellOf t ∧
      onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA) ∨
    (∃ (k : Fin I.Ma.cells.length) (p : Fin D.farAIdx.length),
      D.farAIdx[p] = k ∧ i.1 = 1 + D.nearIdx.length + p.1 ∧
      D.allCells[i] = D.farACellOf k ∧ ¬ I.IsKeptA k) ∨
    (∃ (k : Fin I.Mr.cells.length) (p : Fin D.farRIdx.length),
      D.farRIdx[p] = k ∧ i.1 = 1 + D.nearIdx.length + D.farAIdx.length + p.1 ∧
      D.allCells[i] = D.farRCellOf k ∧ ¬ I.IsKeptR k) := by
  by_cases hi0 : i.1 = 0
  · left; refine ⟨hi0, ?_⟩; change D.allCells[i.1]'i.2 = D.holeCell; simp only [hi0, allCells, List.getElem_cons_zero]
  · have hsub : i.1 - 1 < (D.nearIdx.map D.nearCellOf ++ D.farAIdx.map D.farACellOf ++
        D.farRIdx.map D.farRCellOf).length := by
      have := i.2; simp only [allCells, List.length_cons] at this; wr_omega
    have hget : D.allCells[i] = (D.nearIdx.map D.nearCellOf ++ D.farAIdx.map D.farACellOf ++
        D.farRIdx.map D.farRCellOf)[i.1 - 1]'hsub := by
      rcases i with ⟨_ | m, hm⟩
      · exact absurd rfl hi0
      · simp only [Nat.add_sub_cancel, allCells]; rfl
    by_cases h1 : i.1 - 1 < D.nearIdx.length
    · right; left
      refine ⟨D.nearIdx[i.1 - 1]'h1, ⟨i.1 - 1, h1⟩, rfl, by simp; wr_omega, ?_,
        (D.mem_nearIdx _).mp (List.getElem_mem h1)⟩
      rw [hget, List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; exact h1),
        List.getElem_map]
    by_cases h2 : i.1 - 1 - D.nearIdx.length < D.farAIdx.length
    · right; right; left
      refine ⟨D.farAIdx[i.1 - 1 - D.nearIdx.length]'h2, ⟨i.1 - 1 - D.nearIdx.length, h2⟩, rfl, by simp; wr_omega, ?_,
        (D.mem_farAIdx _).mp (List.getElem_mem h2)⟩
      rw [hget, List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_map, List.getElem_map]
    · right; right; right
      have h3 : i.1 - 1 - D.nearIdx.length - D.farAIdx.length < D.farRIdx.length := by
        simp only [List.length_append, List.length_map] at hsub; wr_omega
      refine ⟨D.farRIdx[i.1 - 1 - D.nearIdx.length - D.farAIdx.length]'h3,
        ⟨i.1 - 1 - D.nearIdx.length - D.farAIdx.length, h3⟩, rfl, by simp; wr_omega, ?_,
        (D.mem_farRIdx _).mp (List.getElem_mem h3)⟩
      rw [hget, List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_append, List.length_map, List.getElem_map]
      congr 2; wr_omega

theorem nodes_V : ∀ v, D.M.IsNode v → v ∈ bandHostV S.graph Z Vout (fun _ : Fin 1 => sph) := by
  intro v hv
  rcases (D.isNode_iff v).mp hv with hA | hR | hN
  · have hMa := I.farA.farMap_isNode_imp hA
    exact ⟨I.Ma.nodes_lt v hMa, I.src_Z v (Or.inl (Or.inl hMa)),
      fun hvo => I.not_farA_isNode_of_ports (I.Vout_src v hvo (Or.inl (Or.inl hMa))) hA,
      fun _ hc => absurd hc (I.farA_isNode_not_coreV hA)⟩
  · have hMr := I.farR.farMap_isNode_imp hR
    exact ⟨I.Mr.nodes_lt v hMr, I.src_Z v (Or.inr (Or.inl hMr)),
      fun hvo => I.not_farR_isNode_of_ports (I.Vout_src v hvo (Or.inr (Or.inl hMr))) hR,
      fun _ hc => absurd hc (I.farR_isNode_not_coreV hR)⟩
  · have hsph := I.nearMap_isNode_imp hN
    have hZ : v ∉ Z := by
      rcases I.sph_isNode_imp hsph with h | h | h | h
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W1.hM I.W1.hχ I.W1.isCycle v).mp h
        exact I.src_Z v (Or.inl (Or.inl ⟨z, hl⟩))
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.S1.hM I.S1.hχ I.S1.isCycle v).mp h
        exact I.src_Z v (Or.inr (Or.inl ⟨z, hl⟩))
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W2.hM I.W2.hχ I.W2.isCycle v).mp h
        exact I.src_Z v (Or.inl (Or.inl ⟨z, hl⟩))
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.S2.hM I.S2.hχ I.S2.isCycle v).mp h
        exact I.src_Z v (Or.inr (Or.inl ⟨z, hl⟩))
    exact ⟨sph.nodes_lt v hsph, hZ,
      fun hvo => I.nearMap_isNode_not_ports hN (I.Vout_sph v hvo (Or.inl hsph)),
      fun _ hc => I.nearMap_isNode_coreV_imp_topList hN hc⟩

theorem cell_verts_V : ∀ c ∈ D.allCells, ∀ v ∈ c.verts,
    v ∈ bandHostV S.graph Z Vout (fun _ : Fin 1 => sph) := by
  intro c hc v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, ht⟩ | ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq] at hv
    exact D.nodes_V v ((D.isNode_iff v).mpr (Or.inr (Or.inr (I.mem_topList_isNode_nearMap hv))))
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.nearCellOf_pve t).2.1] at hv
    have hZ : v ∉ Z := by
      rcases I.sph_cell_src t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at hv; exact I.src_Z v (Or.inl (Or.inr ⟨_, List.getElem_mem k'.2, hv⟩))
      · rw [hcs] at hv; exact I.src_Z v (Or.inr (Or.inr ⟨_, List.getElem_mem k'.2, hv⟩))
    exact ⟨(sph.cell_nd _ (List.getElem_mem t.2)).2.2 v hv, hZ,
      fun hvo => LetterCrossHostInput.not_near_cell_of_ports ht hv
        (I.Vout_sph v hvo (Or.inr ⟨_, List.getElem_mem t.2, hv⟩)),
      fun _ hc => LetterCrossHostInput.near_cell_coreV_imp_topList ht hv hc⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.farACellOf_pve k).2.1] at hv
    exact ⟨(I.Ma.cell_nd _ (List.getElem_mem k.2)).2.2 v hv,
      I.src_Z v (Or.inl (Or.inr ⟨_, List.getElem_mem k.2, hv⟩)),
      fun hvo => I.not_farA_cell_of_ports hk hv (I.Vout_src v hvo (Or.inl (Or.inr ⟨_, List.getElem_mem k.2, hv⟩))),
      fun _ hc => absurd hc (I.farA_cell_not_coreV hk hv)⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.farRCellOf_pve k).2.1] at hv
    exact ⟨(I.Mr.cell_nd _ (List.getElem_mem k.2)).2.2 v hv,
      I.src_Z v (Or.inr (Or.inr ⟨_, List.getElem_mem k.2, hv⟩)),
      fun hvo => I.not_farR_cell_of_ports hk hv (I.Vout_src v hvo (Or.inr (Or.inr ⟨_, List.getElem_mem k.2, hv⟩))),
      fun _ hc => absurd hc (I.farR_cell_not_coreV hk hv)⟩

theorem cell_edisj (i j : Fin D.allCells.length) (hij : i ≠ j)
    {e : ℕ} (hei : e ∈ D.allCells[i].edges) : e ∉ D.allCells[j].edges := by
  intro hej
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases D.idx_classify i with ⟨hi0, hiEq⟩ | ⟨ti, pi, hpi, hi1, hiEq, _⟩ |
      ⟨ki, pi, hpi, hi1, hiEq, hki⟩ | ⟨ki, pi, hpi, hi1, hiEq, hki⟩ <;>
  rcases D.idx_classify j with ⟨hj0, hjEq⟩ | ⟨tj, pj, hpj, hj1, hjEq, _⟩ |
      ⟨kj, pj, hpj, hj1, hjEq, hkj⟩ | ⟨kj, pj, hpj, hj1, hjEq, hkj⟩
  · exact hne (by wr_omega)
  · rw [hiEq] at hei; simp [holeCell] at hei
  · rw [hiEq] at hei; simp [holeCell] at hei
  · rw [hiEq] at hei; simp [holeCell] at hei
  · rw [hjEq] at hej; simp [holeCell] at hej
  · rw [hiEq, (D.nearCellOf_pve ti).2.2] at hei; rw [hjEq, (D.nearCellOf_pve tj).2.2] at hej
    have htne : ti ≠ tj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.nearIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    exact sph.cell_edisj ti tj htne e hei hej
  · rw [hiEq, (D.nearCellOf_pve ti).2.2] at hei; rw [hjEq, (D.farACellOf_pve kj).2.2] at hej
    rcases I.sph_cell_src ti with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
    · rw [hcs] at hei; exact I.Ma.cell_edisj k' kj (fun h => hkj (h ▸ hk')) e hei hej
    · rw [hcs] at hei; exact I.shared_edges _ (List.getElem_mem kj.2) _ (List.getElem_mem k'.2) e hej hei
  · rw [hiEq, (D.nearCellOf_pve ti).2.2] at hei; rw [hjEq, (D.farRCellOf_pve kj).2.2] at hej
    rcases I.sph_cell_src ti with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
    · rw [hcs] at hei; exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.getElem_mem kj.2) e hei hej
    · rw [hcs] at hei; exact I.Mr.cell_edisj k' kj (fun h => hkj (h ▸ hk')) e hei hej
  · rw [hjEq] at hej; simp [holeCell] at hej
  · rw [hiEq, (D.farACellOf_pve ki).2.2] at hei; rw [hjEq, (D.nearCellOf_pve tj).2.2] at hej
    rcases I.sph_cell_src tj with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
    · rw [hcs] at hej; exact I.Ma.cell_edisj ki k' (fun h => hki (h.symm ▸ hk')) e hei hej
    · rw [hcs] at hej; exact I.shared_edges _ (List.getElem_mem ki.2) _ (List.getElem_mem k'.2) e hei hej
  · rw [hiEq, (D.farACellOf_pve ki).2.2] at hei; rw [hjEq, (D.farACellOf_pve kj).2.2] at hej
    have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farAIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    exact I.Ma.cell_edisj ki kj hkne e hei hej
  · rw [hiEq, (D.farACellOf_pve ki).2.2] at hei; rw [hjEq, (D.farRCellOf_pve kj).2.2] at hej
    exact I.shared_edges _ (List.getElem_mem ki.2) _ (List.getElem_mem kj.2) e hei hej
  · rw [hjEq] at hej; simp [holeCell] at hej
  · rw [hiEq, (D.farRCellOf_pve ki).2.2] at hei; rw [hjEq, (D.nearCellOf_pve tj).2.2] at hej
    rcases I.sph_cell_src tj with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
    · rw [hcs] at hej; exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.getElem_mem ki.2) e hej hei
    · rw [hcs] at hej; exact I.Mr.cell_edisj ki k' (fun h => hki (h.symm ▸ hk')) e hei hej
  · rw [hiEq, (D.farRCellOf_pve ki).2.2] at hei; rw [hjEq, (D.farACellOf_pve kj).2.2] at hej
    exact I.shared_edges _ (List.getElem_mem kj.2) _ (List.getElem_mem ki.2) e hej hei
  · rw [hiEq, (D.farRCellOf_pve ki).2.2] at hei; rw [hjEq, (D.farRCellOf_pve kj).2.2] at hej
    have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farRIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    exact I.Mr.cell_edisj ki kj hkne e hei hej

theorem cell_valid : ∀ c ∈ D.allCells,
    c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
    (∀ v ∈ c.verts, v ∈ bandHostV S.graph Z Vout (fun _ : Fin 1 => sph)) ∧
    ∃ h : c.face < D.M.F, D.M.AppearsAround ⟨c.face, h⟩ c.ports := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hV_c := D.cell_verts_V _ (List.getElem_mem hi)
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, ht⟩ | ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq]
    exact ⟨I.topList_nodup, fun _ h => h, hEq ▸ hV_c, ⟨D.hole.2, D.hole_app⟩⟩
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨hlt, hfeq⟩ := D.nearCellOf_face t ht
    refine ⟨by rw [hEq, (D.nearCellOf_pve t).1]; exact (sph.cell_nd _ (List.getElem_mem t.2)).1,
      fun v hv => by
        rw [hEq, (D.nearCellOf_pve t).1] at hv; rw [hEq, (D.nearCellOf_pve t).2.1]
        exact (sph.cell_nd _ (List.getElem_mem t.2)).2.1 v hv,
      hV_c, hEq ▸ hlt, ?_⟩
    have hfin : (⟨D.allCells[i].face, hEq ▸ hlt⟩ : Fin D.M.F) =
        D.embNear (sph.refs t).faceA ht (I.sph_cell_ne_fOut t).1 := by
      rw [← hfeq]; exact Fin.ext (congrArg Cell.face hEq)
    rw [hfin, hEq, (D.nearCellOf_pve t).1]
    exact D.embNear_cell_app t ht
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨hlt, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farACellOf_face k hk
    · refine ⟨by rw [hEq, (D.farACellOf_pve k).1]; exact (I.Ma.cell_nd _ (List.getElem_mem k.2)).1,
        fun v hv => by
          rw [hEq, (D.farACellOf_pve k).1] at hv; rw [hEq, (D.farACellOf_pve k).2.1]
          exact (I.Ma.cell_nd _ (List.getElem_mem k.2)).2.1 v hv,
        hV_c, hEq ▸ hlt, ?_⟩
      have hfin : (⟨D.allCells[i].face, hEq ▸ hlt⟩ : Fin D.M.F) = D.embFarA (I.Ma.refs k).faceA hA := by
        rw [← hfeq]; exact Fin.ext (congrArg Cell.face hEq)
      rw [hfin, hEq, (D.farACellOf_pve k).1]; exact D.embFarA_cell_appA k hA
    · refine ⟨by rw [hEq, (D.farACellOf_pve k).1]; exact (I.Ma.cell_nd _ (List.getElem_mem k.2)).1,
        fun v hv => by
          rw [hEq, (D.farACellOf_pve k).1] at hv; rw [hEq, (D.farACellOf_pve k).2.1]
          exact (I.Ma.cell_nd _ (List.getElem_mem k.2)).2.1 v hv,
        hV_c, hEq ▸ hlt, ?_⟩
      have hfin : (⟨D.allCells[i].face, hEq ▸ hlt⟩ : Fin D.M.F) = D.embFarA (I.Ma.refs k).faceB hB := by
        rw [← hfeq]; exact Fin.ext (congrArg Cell.face hEq)
      rw [hfin, hEq, (D.farACellOf_pve k).1]; exact D.embFarA_cell_appB k hB
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨hlt, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farRCellOf_face k hk
    · refine ⟨by rw [hEq, (D.farRCellOf_pve k).1]; exact (I.Mr.cell_nd _ (List.getElem_mem k.2)).1,
        fun v hv => by
          rw [hEq, (D.farRCellOf_pve k).1] at hv; rw [hEq, (D.farRCellOf_pve k).2.1]
          exact (I.Mr.cell_nd _ (List.getElem_mem k.2)).2.1 v hv,
        hV_c, hEq ▸ hlt, ?_⟩
      have hfin : (⟨D.allCells[i].face, hEq ▸ hlt⟩ : Fin D.M.F) = D.embFarR (I.Mr.refs k).faceA hA := by
        rw [← hfeq]; exact Fin.ext (congrArg Cell.face hEq)
      rw [hfin, hEq, (D.farRCellOf_pve k).1]; exact D.embFarR_cell_appA k hA
    · refine ⟨by rw [hEq, (D.farRCellOf_pve k).1]; exact (I.Mr.cell_nd _ (List.getElem_mem k.2)).1,
        fun v hv => by
          rw [hEq, (D.farRCellOf_pve k).1] at hv; rw [hEq, (D.farRCellOf_pve k).2.1]
          exact (I.Mr.cell_nd _ (List.getElem_mem k.2)).2.1 v hv,
        hV_c, hEq ▸ hlt, ?_⟩
      have hfin : (⟨D.allCells[i].face, hEq ▸ hlt⟩ : Fin D.M.F) = D.embFarR (I.Mr.refs k).faceB hB := by
        rw [← hfeq]; exact Fin.ext (congrArg Cell.face hEq)
      rw [hfin, hEq, (D.farRCellOf_pve k).1]; exact D.embFarR_cell_appB k hB

theorem cell_ne_outer : ∀ c ∈ D.allCells, ∀ (hcf : c.face < D.M.F) (ho : D.outer.1 < D.M.F),
    ¬ D.M.SameFace ⟨c.face, hcf⟩ ⟨D.outer.1, ho⟩ := by
  intro c hc hcf ho
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hou : (⟨D.outer.1, ho⟩ : Fin D.M.F) = D.outer := Fin.ext rfl
  rw [hou]
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, ht⟩ | ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩
  · rw [Fin.getElem_fin] at hEq
    have hf : (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.hole := Fin.ext (congrArg Cell.face hEq)
    rw [hf]; exact D.hole_ne_outer
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨_, hfeq⟩ := D.nearCellOf_face t ht
    have hf : (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.embNear (sph.refs t).faceA ht (I.sph_cell_ne_fOut t).1 :=
      (Fin.ext (congrArg Cell.face hEq)).trans hfeq
    rw [hf]; exact D.embNear_ne_outer _ _ _
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨_, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farACellOf_face k hk
    · have hf : (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.embFarA (I.Ma.refs k).faceA hA :=
        (Fin.ext (congrArg Cell.face hEq)).trans hfeq
      rw [hf]; exact D.embFarA_ne_outer _ _ (I.Ma_off.2 k).1
    · have hf : (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.embFarA (I.Ma.refs k).faceB hB :=
        (Fin.ext (congrArg Cell.face hEq)).trans hfeq
      rw [hf]; exact D.embFarA_ne_outer _ _ (I.Ma_off.2 k).2.1
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨_, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farRCellOf_face k hk
    · have hf : (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.embFarR (I.Mr.refs k).faceA hA :=
        (Fin.ext (congrArg Cell.face hEq)).trans hfeq
      rw [hf]; exact D.embFarR_ne_outer _ _
    · have hf : (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.embFarR (I.Mr.refs k).faceB hB :=
        (Fin.ext (congrArg Cell.face hEq)).trans hfeq
      rw [hf]; exact D.embFarR_ne_outer _ _

private theorem face_eq {c c' : Cell} {h : c.face < D.M.F} {h' : c'.face < D.M.F} {f : Fin D.M.F}
    (heq : c = c') (hf : (⟨c'.face, h'⟩ : Fin D.M.F) = f) : (⟨c.face, h⟩ : Fin D.M.F) = f :=
  (Fin.ext (congrArg Cell.face heq)).trans hf

private theorem cell_faces_farR_left (ki : Fin I.Mr.cells.length) (pi : Fin D.farRIdx.length)
    (hpi : D.farRIdx[pi] = ki) (hki : ¬ I.IsKeptR ki)
    {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1)
    (hi1 : i.1 = 1 + D.nearIdx.length + D.farAIdx.length + pi.1) (hiEq : D.allCells[i] = D.farRCellOf ki)
    (hi : D.allCells[i].face < D.M.F) (hj : D.allCells[j].face < D.M.F) :
    ¬ D.M.SameFace ⟨D.allCells[i].face, hi⟩ ⟨D.allCells[j].face, hj⟩ := by
  have hfi_cases := D.farRCellOf_face ki hki
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, _, _, _, hjEq, htj⟩ |
      ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, pj, hpj, hj1, hjEq, hkj⟩
  · obtain ⟨_, ⟨hA, hfi⟩ | ⟨hB, hfi⟩⟩ := hfi_cases <;>
    · rw [D.face_eq hiEq hfi,
        show (⟨D.allCells[j].face, hj⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hjEq)]
      exact D.embFarR_ne_hole _ _
  · obtain ⟨_, hfj⟩ := D.nearCellOf_face tj htj
    obtain ⟨_, ⟨hA, hfi⟩ | ⟨hB, hfi⟩⟩ := hfi_cases <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
      exact fun h => D.embNear_ne_embFarR _ _ _ _ _ h.symm
  · obtain ⟨_, ⟨hAi, hfi⟩ | ⟨hBi, hfi⟩⟩ := hfi_cases <;>
    obtain ⟨_, ⟨hAj, hfj⟩ | ⟨hBj, hfj⟩⟩ := D.farACellOf_face kj hkj <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
      exact fun h => D.embFarA_ne_embFarR _ _ _ _ h.symm
  · have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farRIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    obtain ⟨hf1, hf2, hf3, hf4⟩ := I.Mr.cell_faces ki kj hkne
    obtain ⟨_, ⟨hAi, hfi⟩ | ⟨hBi, hfi⟩⟩ := hfi_cases <;>
    obtain ⟨_, ⟨hAj, hfj⟩ | ⟨hBj, hfj⟩⟩ := D.farRCellOf_face kj hkj <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj, D.embFarR_sameFace]
      first | exact hf1 | exact hf2 | exact hf3 | exact hf4

private theorem cell_faces_farA_left (ki : Fin I.Ma.cells.length) (pi : Fin D.farAIdx.length)
    (hpi : D.farAIdx[pi] = ki) (hki : ¬ I.IsKeptA ki)
    {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1)
    (hi1 : i.1 = 1 + D.nearIdx.length + pi.1) (hiEq : D.allCells[i] = D.farACellOf ki)
    (hi : D.allCells[i].face < D.M.F) (hj : D.allCells[j].face < D.M.F) :
    ¬ D.M.SameFace ⟨D.allCells[i].face, hi⟩ ⟨D.allCells[j].face, hj⟩ := by
  have hfi_cases := D.farACellOf_face ki hki
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, _, _, _, hjEq, htj⟩ |
      ⟨kj, pj, hpj, hj1, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩
  · obtain ⟨_, ⟨hA, hfi⟩ | ⟨hB, hfi⟩⟩ := hfi_cases <;>
    · rw [D.face_eq hiEq hfi,
        show (⟨D.allCells[j].face, hj⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hjEq)]
      exact D.embFarA_ne_hole _ _
  · obtain ⟨_, hfj⟩ := D.nearCellOf_face tj htj
    obtain ⟨_, ⟨hA, hfi⟩ | ⟨hB, hfi⟩⟩ := hfi_cases <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
      exact fun h => D.embNear_ne_embFarA _ _ _ _ _ h.symm
  · have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farAIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    obtain ⟨hf1, hf2, hf3, hf4⟩ := I.Ma.cell_faces ki kj hkne
    obtain ⟨_, ⟨hAi, hfi⟩ | ⟨hBi, hfi⟩⟩ := hfi_cases <;>
    obtain ⟨_, ⟨hAj, hfj⟩ | ⟨hBj, hfj⟩⟩ := D.farACellOf_face kj hkj <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj, D.embFarA_sameFace]
      first | exact hf1 | exact hf2 | exact hf3 | exact hf4
  · obtain ⟨_, ⟨hAi, hfi⟩ | ⟨hBi, hfi⟩⟩ := hfi_cases <;>
    obtain ⟨_, ⟨hAj, hfj⟩ | ⟨hBj, hfj⟩⟩ := D.farRCellOf_face kj hkj <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
      exact D.embFarA_ne_embFarR _ _ _ _

theorem cell_faces (i j : Fin D.allCells.length) (hij : i ≠ j)
    (hi : D.allCells[i].face < D.M.F) (hj : D.allCells[j].face < D.M.F) :
    ¬ D.M.SameFace ⟨D.allCells[i].face, hi⟩ ⟨D.allCells[j].face, hj⟩ := by
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases D.idx_classify i with ⟨hi0, hiEq⟩ | ⟨ti, pi, hpi, hi1, hiEq, hti⟩ |
      ⟨ki, pi, hpi, hi1, hiEq, hki⟩ | ⟨ki, pi, hpi, hi1, hiEq, hki⟩
  · rcases D.idx_classify j with ⟨hj0, _⟩ | ⟨tj, _, _, _, hjEq, htj⟩ |
        ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩
    · exact absurd (by wr_omega) hne
    · obtain ⟨_, hfj⟩ := D.nearCellOf_face tj htj
      rw [show (⟨D.allCells[i].face, hi⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hiEq),
        D.face_eq hjEq hfj]
      exact fun h => D.embNear_ne_hole _ _ _ h.symm
    · obtain ⟨_, ⟨hA, hfj⟩ | ⟨hB, hfj⟩⟩ := D.farACellOf_face kj hkj <;>
      · rw [show (⟨D.allCells[i].face, hi⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hiEq),
          D.face_eq hjEq hfj]
        exact fun h => D.embFarA_ne_hole _ _ h.symm
    · obtain ⟨_, ⟨hA, hfj⟩ | ⟨hB, hfj⟩⟩ := D.farRCellOf_face kj hkj <;>
      · rw [show (⟨D.allCells[i].face, hi⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hiEq),
          D.face_eq hjEq hfj]
        exact fun h => D.embFarR_ne_hole _ _ h.symm
  · obtain ⟨_, hfi⟩ := D.nearCellOf_face ti hti
    rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, pj, hpj, hj1, hjEq, htj⟩ |
        ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩
    · rw [D.face_eq hiEq hfi,
        show (⟨D.allCells[j].face, hj⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hjEq)]
      exact D.embNear_ne_hole _ _ _
    · obtain ⟨_, hfj⟩ := D.nearCellOf_face tj htj
      have htne : ti ≠ tj := fun h => hne (by
        have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.nearIdx_nd).mp (hpi.trans (h.trans hpj.symm))
        wr_omega)
      rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj, D.embNear_sameFace]
      exact (sph.cell_faces ti tj htne).1
    · obtain ⟨_, ⟨hA, hfj⟩ | ⟨hB, hfj⟩⟩ := D.farACellOf_face kj hkj <;>
      · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
        exact D.embNear_ne_embFarA _ _ _ _ _
    · obtain ⟨_, ⟨hA, hfj⟩ | ⟨hB, hfj⟩⟩ := D.farRCellOf_face kj hkj <;>
      · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
        exact D.embNear_ne_embFarR _ _ _ _ _
  · exact D.cell_faces_farA_left ki pi hpi hki hne hi1 hiEq hi hj
  · exact D.cell_faces_farR_left ki pi hpi hki hne hi1 hiEq hi hj

end LetterCrossHostInput.CrossHostMapData

end

end MinorDecomp
