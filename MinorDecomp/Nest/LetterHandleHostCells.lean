module

public import MinorDecomp.Nest.LetterHandleHostPaste
import all MinorDecomp.Nest.CycleSplit

/-!
# Cell assembly and face/edge separation for the handle host (Lemma 10.7)

Given `I : LetterHandleHostInput S Z Vout Eout sph` and `D : HandleHostMapData I`, this file
defines the assembled cell list `D.allCells` and rendition `D.toRendition`, and proves:
* `idx_classify`: five-region classification of every cell index (`hole`, `near`, `farA`, `farRA`,
  `farRB`);
* `nodes_V`, `cell_verts_V`, `cell_edisj`, `cell_valid`, `cell_ne_outer`, `cell_faces`.
-/

namespace MinorDecomp.HandleHost

@[expose] public section

namespace HandleHostMapData

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  {I : LetterHandleHostInput S Z Vout Eout sph} (D : HandleHostMapData I)

/-- The vortex cell of the host rendition, bounded by `sph.topList`. -/
def holeCell : Cell := ⟨sph.topList, sph.topList, [], D.hole.1⟩

/-- Indices of cells of `sph.cells` on the `fOut` side of `Γ (top n)`. -/
noncomputable def nearIdx (_D : HandleHostMapData I) : List (Fin sph.cells.length) :=
  open Classical in
  (List.finRange sph.cells.length).filter fun t =>
    decide (onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA)

/-- Repackaged near cell with its host face index. -/
noncomputable def nearCellOf (t : Fin sph.cells.length) : Cell :=
  open Classical in
  if ht : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA then
    { sph.cells[t] with face := (D.embNear (sph.refs t).faceA ht (sph_cell_ne_fOut I t).1).1 }
  else sph.cells[t]

/-- Indices of non-kept cells of `I.Ma.cells`. -/
noncomputable def farAIdx (_D : HandleHostMapData I) : List (Fin I.Ma.cells.length) :=
  open Classical in
  (List.finRange I.Ma.cells.length).filter fun k => decide (¬ IsKeptA I k)

/-- Repackaged far annulus cell with its host face index (`faceA` or `faceB` on the far side). -/
noncomputable def farACellOf (k : Fin I.Ma.cells.length) : Cell :=
  open Classical in
  if hA : onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceA then
    { I.Ma.cells[k] with face := (D.embFarA (I.Ma.refs k).faceA hA).1 }
  else if hB : onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceB then
    { I.Ma.cells[k] with face := (D.embFarA (I.Ma.refs k).faceB hB).1 }
  else I.Ma.cells[k]

/-- Indices of non-kept cells of `I.MA.cells`. -/
noncomputable def farRAIdx (_D : HandleHostMapData I) : List (Fin I.MA.cells.length) :=
  open Classical in
  (List.finRange I.MA.cells.length).filter fun k => decide (¬ IsKeptRA I k)

/-- Repackaged far cell of rectangle `A` with its host face index. -/
noncomputable def farRACellOf (k : Fin I.MA.cells.length) : Cell :=
  open Classical in
  if hA : onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceA then
    { I.MA.cells[k] with face := (D.embFarRA (I.MA.refs k).faceA hA).1 }
  else if hB : onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceB then
    { I.MA.cells[k] with face := (D.embFarRA (I.MA.refs k).faceB hB).1 }
  else I.MA.cells[k]

/-- Indices of non-kept cells of `I.MB.cells`. -/
noncomputable def farRBIdx (_D : HandleHostMapData I) : List (Fin I.MB.cells.length) :=
  open Classical in
  (List.finRange I.MB.cells.length).filter fun k => decide (¬ IsKeptRB I k)

/-- Repackaged far cell of rectangle `B` with its host face index. -/
noncomputable def farRBCellOf (k : Fin I.MB.cells.length) : Cell :=
  open Classical in
  if hA : onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceA then
    { I.MB.cells[k] with face := (D.embFarRB (I.MB.refs k).faceA hA).1 }
  else if hB : onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceB then
    { I.MB.cells[k] with face := (D.embFarRB (I.MB.refs k).faceB hB).1 }
  else I.MB.cells[k]

/-- All cells of the host rendition: `holeCell`, then near, far annulus, far rectangle `A`, and
far rectangle `B` cells. -/
noncomputable def allCells : List Cell :=
  D.holeCell :: (D.nearIdx.map D.nearCellOf ++ D.farAIdx.map D.farACellOf ++
    D.farRAIdx.map D.farRACellOf ++ D.farRBIdx.map D.farRBCellOf)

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

theorem farRACellOf_pve (k : Fin I.MA.cells.length) :
    (D.farRACellOf k).ports = I.MA.cells[k].ports ∧
    (D.farRACellOf k).verts = I.MA.cells[k].verts ∧
    (D.farRACellOf k).edges = I.MA.cells[k].edges := by
  unfold farRACellOf; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem farRBCellOf_pve (k : Fin I.MB.cells.length) :
    (D.farRBCellOf k).ports = I.MB.cells[k].ports ∧
    (D.farRBCellOf k).verts = I.MB.cells[k].verts ∧
    (D.farRBCellOf k).edges = I.MB.cells[k].edges := by
  unfold farRBCellOf; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem mem_nearIdx (t : Fin sph.cells.length) :
    t ∈ D.nearIdx ↔
      onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA := by
  classical simp [nearIdx]

theorem mem_farAIdx (k : Fin I.Ma.cells.length) : k ∈ D.farAIdx ↔ ¬ IsKeptA I k := by
  classical simp [farAIdx]

theorem mem_farRAIdx (k : Fin I.MA.cells.length) : k ∈ D.farRAIdx ↔ ¬ IsKeptRA I k := by
  classical simp [farRAIdx]

theorem mem_farRBIdx (k : Fin I.MB.cells.length) : k ∈ D.farRBIdx ↔ ¬ IsKeptRB I k := by
  classical simp [farRBIdx]

theorem nearIdx_nd : D.nearIdx.Nodup := (List.nodup_finRange _).filter _
theorem farAIdx_nd : D.farAIdx.Nodup := (List.nodup_finRange _).filter _
theorem farRAIdx_nd : D.farRAIdx.Nodup := (List.nodup_finRange _).filter _
theorem farRBIdx_nd : D.farRBIdx.Nodup := (List.nodup_finRange _).filter _

theorem farA_side {k : Fin I.Ma.cells.length} (hk : ¬ IsKeptA I k) :
    onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceA ∨
    onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceB := by
  rcases (farA I).cell_classify (I.Ma.refs k) (I.Ma.cell_nd _ (List.getElem_mem k.2)).1
      (I.Ma_off.1 k).1 (I.Ma_off.1 k).2.1 with h1 | h2 | h3 | h4 | h5
  · exact absurd (Or.inl h1) hk
  · exact absurd (Or.inr (Or.inl h2)) hk
  · exact absurd (Or.inr (Or.inr (Or.inl h3))) hk
  · exact absurd (Or.inr (Or.inr (Or.inr h4))) hk
  · exact h5

theorem farRA_side {k : Fin I.MA.cells.length} (hk : ¬ IsKeptRA I k) :
    onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceA ∨
    onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceB := by
  rcases (farRA I).cell_classify (I.MA.refs k) (I.MA.cell_nd _ (List.getElem_mem k.2)).1
      (I.MA_off k).1 (I.MA_off k).2.1 with h2 | h1 | h3
  · exact absurd (Or.inr h2) hk
  · exact absurd (Or.inl h1) hk
  · exact h3

theorem farRB_side {k : Fin I.MB.cells.length} (hk : ¬ IsKeptRB I k) :
    onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceA ∨
    onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceB := by
  rcases (farRB I).cell_classify (I.MB.refs k) (I.MB.cell_nd _ (List.getElem_mem k.2)).1
      (I.MB_off k).1 (I.MB_off k).2.1 with h2 | h1 | h3
  · exact absurd (Or.inr h2) hk
  · exact absurd (Or.inl h1) hk
  · exact h3

theorem nearCellOf_face (t : Fin sph.cells.length)
    (ht : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA) :
    ∃ hlt : (D.nearCellOf t).face < D.M.F,
      (⟨(D.nearCellOf t).face, hlt⟩ : Fin D.M.F) =
        D.embNear (sph.refs t).faceA ht (sph_cell_ne_fOut I t).1 := by
  have hEq : (D.nearCellOf t).face = (D.embNear (sph.refs t).faceA ht (sph_cell_ne_fOut I t).1).1 := by
    simp [nearCellOf, ht]
  exact ⟨hEq ▸ (D.embNear _ _ _).2, Fin.ext hEq⟩

theorem farACellOf_face (k : Fin I.Ma.cells.length) (hk : ¬ IsKeptA I k) :
    ∃ hlt : (D.farACellOf k).face < D.M.F,
      (∃ hA : onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceA,
        (⟨(D.farACellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarA (I.Ma.refs k).faceA hA) ∨
      (∃ hB : onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceB,
        (⟨(D.farACellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarA (I.Ma.refs k).faceB hB) := by
  by_cases hA : onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceA
  · have hEq : (D.farACellOf k).face = (D.embFarA (I.Ma.refs k).faceA hA).1 := by simp [farACellOf, hA]
    exact ⟨hEq ▸ (D.embFarA _ _).2, Or.inl ⟨hA, Fin.ext hEq⟩⟩
  · have hB : onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceB :=
      (farA_side hk).resolve_left hA
    have hEq : (D.farACellOf k).face = (D.embFarA (I.Ma.refs k).faceB hB).1 := by simp [farACellOf, hA, hB]
    exact ⟨hEq ▸ (D.embFarA _ _).2, Or.inr ⟨hB, Fin.ext hEq⟩⟩

theorem farRACellOf_face (k : Fin I.MA.cells.length) (hk : ¬ IsKeptRA I k) :
    ∃ hlt : (D.farRACellOf k).face < D.M.F,
      (∃ hA : onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceA,
        (⟨(D.farRACellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarRA (I.MA.refs k).faceA hA) ∨
      (∃ hB : onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceB,
        (⟨(D.farRACellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarRA (I.MA.refs k).faceB hB) := by
  by_cases hA : onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceA
  · have hEq : (D.farRACellOf k).face = (D.embFarRA (I.MA.refs k).faceA hA).1 := by simp [farRACellOf, hA]
    exact ⟨hEq ▸ (D.embFarRA _ _).2, Or.inl ⟨hA, Fin.ext hEq⟩⟩
  · have hB : onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceB :=
      (farRA_side hk).resolve_left hA
    have hEq : (D.farRACellOf k).face = (D.embFarRA (I.MA.refs k).faceB hB).1 := by simp [farRACellOf, hA, hB]
    exact ⟨hEq ▸ (D.embFarRA _ _).2, Or.inr ⟨hB, Fin.ext hEq⟩⟩

theorem farRBCellOf_face (k : Fin I.MB.cells.length) (hk : ¬ IsKeptRB I k) :
    ∃ hlt : (D.farRBCellOf k).face < D.M.F,
      (∃ hA : onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceA,
        (⟨(D.farRBCellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarRB (I.MB.refs k).faceA hA) ∨
      (∃ hB : onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceB,
        (⟨(D.farRBCellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarRB (I.MB.refs k).faceB hB) := by
  by_cases hA : onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceA
  · have hEq : (D.farRBCellOf k).face = (D.embFarRB (I.MB.refs k).faceA hA).1 := by simp [farRBCellOf, hA]
    exact ⟨hEq ▸ (D.embFarRB _ _).2, Or.inl ⟨hA, Fin.ext hEq⟩⟩
  · have hB : onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceB :=
      (farRB_side hk).resolve_left hA
    have hEq : (D.farRBCellOf k).face = (D.embFarRB (I.MB.refs k).faceB hB).1 := by simp [farRBCellOf, hA, hB]
    exact ⟨hEq ▸ (D.embFarRB _ _).2, Or.inr ⟨hB, Fin.ext hEq⟩⟩

theorem idx_classify (i : Fin D.allCells.length) :
    (i.1 = 0 ∧ D.allCells[i] = D.holeCell) ∨
    (∃ (t : Fin sph.cells.length) (p : Fin D.nearIdx.length),
      D.nearIdx[p] = t ∧ i.1 = 1 + p.1 ∧ D.allCells[i] = D.nearCellOf t ∧
      onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA) ∨
    (∃ (k : Fin I.Ma.cells.length) (p : Fin D.farAIdx.length),
      D.farAIdx[p] = k ∧ i.1 = 1 + D.nearIdx.length + p.1 ∧
      D.allCells[i] = D.farACellOf k ∧ ¬ IsKeptA I k) ∨
    (∃ (k : Fin I.MA.cells.length) (p : Fin D.farRAIdx.length),
      D.farRAIdx[p] = k ∧ i.1 = 1 + D.nearIdx.length + D.farAIdx.length + p.1 ∧
      D.allCells[i] = D.farRACellOf k ∧ ¬ IsKeptRA I k) ∨
    (∃ (k : Fin I.MB.cells.length) (p : Fin D.farRBIdx.length),
      D.farRBIdx[p] = k ∧ i.1 = 1 + D.nearIdx.length + D.farAIdx.length + D.farRAIdx.length + p.1 ∧
      D.allCells[i] = D.farRBCellOf k ∧ ¬ IsKeptRB I k) := by
  by_cases hi0 : i.1 = 0
  · left; refine ⟨hi0, ?_⟩
    change D.allCells[i.1]'i.2 = D.holeCell; simp only [hi0, allCells, List.getElem_cons_zero]
  · have hsub : i.1 - 1 < (D.nearIdx.map D.nearCellOf ++ D.farAIdx.map D.farACellOf ++
        D.farRAIdx.map D.farRACellOf ++ D.farRBIdx.map D.farRBCellOf).length := by
      have := i.2; simp only [allCells, List.length_cons] at this; wr_omega
    have hget : D.allCells[i] = (D.nearIdx.map D.nearCellOf ++ D.farAIdx.map D.farACellOf ++
        D.farRAIdx.map D.farRACellOf ++ D.farRBIdx.map D.farRBCellOf)[i.1 - 1]'hsub := by
      rcases i with ⟨_ | m, hm⟩
      · exact absurd rfl hi0
      · simp only [Nat.add_sub_cancel, allCells]; rfl
    by_cases h1 : i.1 - 1 < D.nearIdx.length
    · right; left
      refine ⟨D.nearIdx[i.1 - 1]'h1, ⟨i.1 - 1, h1⟩, rfl, by simp; wr_omega, ?_,
        (D.mem_nearIdx _).mp (List.getElem_mem h1)⟩
      rw [hget, List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
        List.getElem_append_left (by simp; exact h1), List.getElem_map]
    by_cases h2 : i.1 - 1 - D.nearIdx.length < D.farAIdx.length
    · right; right; left
      refine ⟨D.farAIdx[i.1 - 1 - D.nearIdx.length]'h2, ⟨i.1 - 1 - D.nearIdx.length, h2⟩, rfl, by simp; wr_omega, ?_,
        (D.mem_farAIdx _).mp (List.getElem_mem h2)⟩
      rw [hget, List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_map, List.getElem_map]
    by_cases h3 : i.1 - 1 - D.nearIdx.length - D.farAIdx.length < D.farRAIdx.length
    · right; right; right; left
      refine ⟨D.farRAIdx[i.1 - 1 - D.nearIdx.length - D.farAIdx.length]'h3,
        ⟨i.1 - 1 - D.nearIdx.length - D.farAIdx.length, h3⟩, rfl, by simp; wr_omega, ?_,
        (D.mem_farRAIdx _).mp (List.getElem_mem h3)⟩
      rw [hget, List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_append, List.length_map, List.getElem_map]
      congr 2; wr_omega
    · right; right; right; right
      have h4 : i.1 - 1 - D.nearIdx.length - D.farAIdx.length - D.farRAIdx.length < D.farRBIdx.length := by
        simp only [List.length_append, List.length_map] at hsub; wr_omega
      refine ⟨D.farRBIdx[i.1 - 1 - D.nearIdx.length - D.farAIdx.length - D.farRAIdx.length]'h4,
        ⟨i.1 - 1 - D.nearIdx.length - D.farAIdx.length - D.farRAIdx.length, h4⟩, rfl, by simp; wr_omega, ?_,
        (D.mem_farRBIdx _).mp (List.getElem_mem h4)⟩
      rw [hget, List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_append, List.length_map, List.getElem_map]
      congr 2; wr_omega

theorem nodes_V : ∀ v, D.M.IsNode v → v ∈ bandHostV S.graph Z Vout (fun _ : Fin 1 => sph) := by
  intro v hv
  rcases (D.isNode_iff v).mp hv with hA | hRA | hRB | hN
  · have hMa := (farA I).farMap_isNode_imp hA
    exact ⟨I.Ma.nodes_lt v hMa, I.src_Z v (Or.inl (Or.inl hMa)),
      fun hvo => not_farA_isNode_of_ports I (I.Vout_src v hvo (Or.inl (Or.inl hMa))) hA,
      fun _ hc => absurd hc (farA_isNode_not_coreV I hA)⟩
  · have hMA := (farRA I).farMap_isNode_imp hRA
    exact ⟨I.MA.nodes_lt v hMA, I.src_Z v (Or.inr (Or.inl (Or.inl hMA))),
      fun hvo => not_farRA_isNode_of_ports I (I.Vout_src v hvo (Or.inr (Or.inl (Or.inl hMA)))) hRA,
      fun _ hc => absurd hc (farRA_isNode_not_coreV I hRA)⟩
  · have hMB := (farRB I).farMap_isNode_imp hRB
    exact ⟨I.MB.nodes_lt v hMB, I.src_Z v (Or.inr (Or.inr (Or.inl hMB))),
      fun hvo => not_farRB_isNode_of_ports I (I.Vout_src v hvo (Or.inr (Or.inr (Or.inl hMB)))) hRB,
      fun _ hc => absurd hc (farRB_isNode_not_coreV I hRB)⟩
  · have hsph := nearMap_isNode_imp I hN
    have hZ : v ∉ Z := by
      rcases sph_isNode_imp I hsph with h | h | h | h | h | h | h | h
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W1.hM I.W1.hχ I.W1.isCycle v).mp h
        exact I.src_Z v (Or.inl (Or.inl ⟨z, hl⟩))
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.SB1.hM I.SB1.hχ I.SB1.isCycle v).mp h
        exact I.src_Z v (Or.inr (Or.inr (Or.inl ⟨z, hl⟩)))
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W4.hM I.W4.hχ I.W4.isCycle v).mp h
        exact I.src_Z v (Or.inl (Or.inl ⟨z, hl⟩))
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.SA1.hM I.SA1.hχ I.SA1.isCycle v).mp h
        exact I.src_Z v (Or.inr (Or.inl (Or.inl ⟨z, hl⟩)))
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W3.hM I.W3.hχ I.W3.isCycle v).mp h
        exact I.src_Z v (Or.inl (Or.inl ⟨z, hl⟩))
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.SB2.hM I.SB2.hχ I.SB2.isCycle v).mp h
        exact I.src_Z v (Or.inr (Or.inr (Or.inl ⟨z, hl⟩)))
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W2.hM I.W2.hχ I.W2.isCycle v).mp h
        exact I.src_Z v (Or.inl (Or.inl ⟨z, hl⟩))
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.SA2.hM I.SA2.hχ I.SA2.isCycle v).mp h
        exact I.src_Z v (Or.inr (Or.inl (Or.inl ⟨z, hl⟩)))
    exact ⟨sph.nodes_lt v hsph, hZ,
      fun hvo => nearMap_isNode_not_ports I hN (I.Vout_sph v hvo (Or.inl hsph)),
      fun _ hc => nearMap_isNode_coreV_imp_topList I hN hc⟩

theorem cell_verts_V : ∀ c ∈ D.allCells, ∀ v ∈ c.verts,
    v ∈ bandHostV S.graph Z Vout (fun _ : Fin 1 => sph) := by
  intro c hc v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, ht⟩ |
      ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq] at hv
    exact D.nodes_V v ((D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inr (mem_topList_isNode_nearMap I hv)))))
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.nearCellOf_pve t).2.1] at hv
    have hZ : v ∉ Z := by
      rcases sph_cell_src I t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at hv; exact I.src_Z v (Or.inl (Or.inr ⟨_, List.getElem_mem k'.2, hv⟩))
      · rw [hcs] at hv; exact I.src_Z v (Or.inr (Or.inl (Or.inr ⟨_, List.getElem_mem k'.2, hv⟩)))
      · rw [hcs] at hv; exact I.src_Z v (Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem k'.2, hv⟩)))
    exact ⟨(sph.cell_nd _ (List.getElem_mem t.2)).2.2 v hv, hZ,
      fun hvo => not_near_cell_of_ports ht hv
        (I.Vout_sph v hvo (Or.inr ⟨_, List.getElem_mem t.2, hv⟩)),
      fun _ hc => near_cell_coreV_imp_topList ht hv hc⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.farACellOf_pve k).2.1] at hv
    exact ⟨(I.Ma.cell_nd _ (List.getElem_mem k.2)).2.2 v hv,
      I.src_Z v (Or.inl (Or.inr ⟨_, List.getElem_mem k.2, hv⟩)),
      fun hvo => not_farA_cell_of_ports I hk hv (I.Vout_src v hvo (Or.inl (Or.inr ⟨_, List.getElem_mem k.2, hv⟩))),
      fun _ hc => absurd hc (farA_cell_not_coreV I hk hv)⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.farRACellOf_pve k).2.1] at hv
    exact ⟨(I.MA.cell_nd _ (List.getElem_mem k.2)).2.2 v hv,
      I.src_Z v (Or.inr (Or.inl (Or.inr ⟨_, List.getElem_mem k.2, hv⟩))),
      fun hvo => not_farRA_cell_of_ports I hk hv (I.Vout_src v hvo (Or.inr (Or.inl (Or.inr ⟨_, List.getElem_mem k.2, hv⟩)))),
      fun _ hc => absurd hc (farRA_cell_not_coreV I hk hv)⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.farRBCellOf_pve k).2.1] at hv
    exact ⟨(I.MB.cell_nd _ (List.getElem_mem k.2)).2.2 v hv,
      I.src_Z v (Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem k.2, hv⟩))),
      fun hvo => not_farRB_cell_of_ports I hk hv (I.Vout_src v hvo (Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem k.2, hv⟩)))),
      fun _ hc => absurd hc (farRB_cell_not_coreV I hk hv)⟩

/-! ## Edge disjointness between distinct cells -/

private theorem cell_edisj_near_left (ti : Fin sph.cells.length) (pi : Fin D.nearIdx.length)
    (hpi : D.nearIdx[pi] = ti) {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1)
    (hi1 : i.1 = 1 + pi.1) {e : ℕ} (hei : e ∈ sph.cells[ti].edges) (hej : e ∈ D.allCells[j].edges) :
    False := by
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, pj, hpj, hj1, hjEq, _⟩ |
      ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩
  · rw [hjEq] at hej; simp [holeCell] at hej
  · rw [hjEq, (D.nearCellOf_pve tj).2.2] at hej
    have htne : ti ≠ tj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.nearIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    exact sph.cell_edisj ti tj htne e hei hej
  · rw [hjEq, (D.farACellOf_pve kj).2.2] at hej
    rcases sph_cell_src I ti with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
    · rw [hcs] at hei; exact I.Ma.cell_edisj k' kj (fun h => hkj (h ▸ hk')) e hei hej
    · rw [hcs] at hei
      exact I.shared_edges _ (List.getElem_mem kj.2) _ (List.mem_append_left _ (List.getElem_mem k'.2)) e hej hei
    · rw [hcs] at hei
      exact I.shared_edges _ (List.getElem_mem kj.2) _ (List.mem_append_right _ (List.getElem_mem k'.2)) e hej hei
  · rw [hjEq, (D.farRACellOf_pve kj).2.2] at hej
    rcases sph_cell_src I ti with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
    · rw [hcs] at hei
      exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.mem_append_left _ (List.getElem_mem kj.2)) e hei hej
    · rw [hcs] at hei; exact I.MA.cell_edisj k' kj (fun h => hkj (h ▸ hk')) e hei hej
    · rw [hcs] at hei; exact I.shared_edges_AB _ (List.getElem_mem kj.2) _ (List.getElem_mem k'.2) e hej hei
  · rw [hjEq, (D.farRBCellOf_pve kj).2.2] at hej
    rcases sph_cell_src I ti with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
    · rw [hcs] at hei
      exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.mem_append_right _ (List.getElem_mem kj.2)) e hei hej
    · rw [hcs] at hei; exact I.shared_edges_AB _ (List.getElem_mem k'.2) _ (List.getElem_mem kj.2) e hei hej
    · rw [hcs] at hei; exact I.MB.cell_edisj k' kj (fun h => hkj (h ▸ hk')) e hei hej

private theorem cell_edisj_farA_left (ki : Fin I.Ma.cells.length) (pi : Fin D.farAIdx.length)
    (hpi : D.farAIdx[pi] = ki) (hki : ¬ IsKeptA I ki) {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1)
    (hi1 : i.1 = 1 + D.nearIdx.length + pi.1) {e : ℕ} (hei : e ∈ I.Ma.cells[ki].edges)
    (hej : e ∈ D.allCells[j].edges) : False := by
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, _, _, _, hjEq, _⟩ |
      ⟨kj, pj, hpj, hj1, hjEq, _⟩ | ⟨kj, _, _, _, hjEq, _⟩ | ⟨kj, _, _, _, hjEq, _⟩
  · rw [hjEq] at hej; simp [holeCell] at hej
  · rw [hjEq, (D.nearCellOf_pve tj).2.2] at hej
    rcases sph_cell_src I tj with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
    · rw [hcs] at hej; exact I.Ma.cell_edisj ki k' (fun h => hki (h.symm ▸ hk')) e hei hej
    · rw [hcs] at hej
      exact I.shared_edges _ (List.getElem_mem ki.2) _ (List.mem_append_left _ (List.getElem_mem k'.2)) e hei hej
    · rw [hcs] at hej
      exact I.shared_edges _ (List.getElem_mem ki.2) _ (List.mem_append_right _ (List.getElem_mem k'.2)) e hei hej
  · rw [hjEq, (D.farACellOf_pve kj).2.2] at hej
    have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farAIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    exact I.Ma.cell_edisj ki kj hkne e hei hej
  · rw [hjEq, (D.farRACellOf_pve kj).2.2] at hej
    exact I.shared_edges _ (List.getElem_mem ki.2) _ (List.mem_append_left _ (List.getElem_mem kj.2)) e hei hej
  · rw [hjEq, (D.farRBCellOf_pve kj).2.2] at hej
    exact I.shared_edges _ (List.getElem_mem ki.2) _ (List.mem_append_right _ (List.getElem_mem kj.2)) e hei hej

private theorem cell_edisj_farRA_left (ki : Fin I.MA.cells.length) (pi : Fin D.farRAIdx.length)
    (hpi : D.farRAIdx[pi] = ki) (hki : ¬ IsKeptRA I ki) {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1)
    (hi1 : i.1 = 1 + D.nearIdx.length + D.farAIdx.length + pi.1) {e : ℕ} (hei : e ∈ I.MA.cells[ki].edges)
    (hej : e ∈ D.allCells[j].edges) : False := by
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, _, _, _, hjEq, _⟩ |
      ⟨kj, _, _, _, hjEq, _⟩ | ⟨kj, pj, hpj, hj1, hjEq, _⟩ | ⟨kj, _, _, _, hjEq, _⟩
  · rw [hjEq] at hej; simp [holeCell] at hej
  · rw [hjEq, (D.nearCellOf_pve tj).2.2] at hej
    rcases sph_cell_src I tj with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
    · rw [hcs] at hej
      exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.mem_append_left _ (List.getElem_mem ki.2)) e hej hei
    · rw [hcs] at hej; exact I.MA.cell_edisj ki k' (fun h => hki (h.symm ▸ hk')) e hei hej
    · rw [hcs] at hej; exact I.shared_edges_AB _ (List.getElem_mem ki.2) _ (List.getElem_mem k'.2) e hei hej
  · rw [hjEq, (D.farACellOf_pve kj).2.2] at hej
    exact I.shared_edges _ (List.getElem_mem kj.2) _ (List.mem_append_left _ (List.getElem_mem ki.2)) e hej hei
  · rw [hjEq, (D.farRACellOf_pve kj).2.2] at hej
    have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farRAIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    exact I.MA.cell_edisj ki kj hkne e hei hej
  · rw [hjEq, (D.farRBCellOf_pve kj).2.2] at hej
    exact I.shared_edges_AB _ (List.getElem_mem ki.2) _ (List.getElem_mem kj.2) e hei hej

private theorem cell_edisj_farRB_left (ki : Fin I.MB.cells.length) (pi : Fin D.farRBIdx.length)
    (hpi : D.farRBIdx[pi] = ki) (hki : ¬ IsKeptRB I ki) {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1)
    (hi1 : i.1 = 1 + D.nearIdx.length + D.farAIdx.length + D.farRAIdx.length + pi.1) {e : ℕ}
    (hei : e ∈ I.MB.cells[ki].edges) (hej : e ∈ D.allCells[j].edges) : False := by
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, _, _, _, hjEq, _⟩ |
      ⟨kj, _, _, _, hjEq, _⟩ | ⟨kj, _, _, _, hjEq, _⟩ | ⟨kj, pj, hpj, hj1, hjEq, _⟩
  · rw [hjEq] at hej; simp [holeCell] at hej
  · rw [hjEq, (D.nearCellOf_pve tj).2.2] at hej
    rcases sph_cell_src I tj with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
    · rw [hcs] at hej
      exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.mem_append_right _ (List.getElem_mem ki.2)) e hej hei
    · rw [hcs] at hej; exact I.shared_edges_AB _ (List.getElem_mem k'.2) _ (List.getElem_mem ki.2) e hej hei
    · rw [hcs] at hej; exact I.MB.cell_edisj ki k' (fun h => hki (h.symm ▸ hk')) e hei hej
  · rw [hjEq, (D.farACellOf_pve kj).2.2] at hej
    exact I.shared_edges _ (List.getElem_mem kj.2) _ (List.mem_append_right _ (List.getElem_mem ki.2)) e hej hei
  · rw [hjEq, (D.farRACellOf_pve kj).2.2] at hej
    exact I.shared_edges_AB _ (List.getElem_mem kj.2) _ (List.getElem_mem ki.2) e hej hei
  · rw [hjEq, (D.farRBCellOf_pve kj).2.2] at hej
    have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farRBIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    exact I.MB.cell_edisj ki kj hkne e hei hej

theorem cell_edisj (i j : Fin D.allCells.length) (hij : i ≠ j)
    {e : ℕ} (hei : e ∈ D.allCells[i].edges) : e ∉ D.allCells[j].edges := by
  intro hej
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases D.idx_classify i with ⟨_, hiEq⟩ | ⟨ti, pi, hpi, hi1, hiEq, _⟩ |
      ⟨ki, pi, hpi, hi1, hiEq, hki⟩ | ⟨ki, pi, hpi, hi1, hiEq, hki⟩ | ⟨ki, pi, hpi, hi1, hiEq, hki⟩
  · rw [hiEq] at hei; simp [holeCell] at hei
  · rw [hiEq, (D.nearCellOf_pve ti).2.2] at hei
    exact D.cell_edisj_near_left ti pi hpi hne hi1 hei hej
  · rw [hiEq, (D.farACellOf_pve ki).2.2] at hei
    exact D.cell_edisj_farA_left ki pi hpi hki hne hi1 hei hej
  · rw [hiEq, (D.farRACellOf_pve ki).2.2] at hei
    exact D.cell_edisj_farRA_left ki pi hpi hki hne hi1 hei hej
  · rw [hiEq, (D.farRBCellOf_pve ki).2.2] at hei
    exact D.cell_edisj_farRB_left ki pi hpi hki hne hi1 hei hej

/-! ## Cell validity, non-outer, and face separation -/

theorem cell_valid : ∀ c ∈ D.allCells,
    c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
    (∀ v ∈ c.verts, v ∈ bandHostV S.graph Z Vout (fun _ : Fin 1 => sph)) ∧
    ∃ h : c.face < D.M.F, D.M.AppearsAround ⟨c.face, h⟩ c.ports := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hV_c := D.cell_verts_V _ (List.getElem_mem hi)
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, ht⟩ |
      ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq]
    exact ⟨topList_nodup I, fun _ h => h, hEq ▸ hV_c, ⟨D.hole.2, D.hole_app⟩⟩
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨hlt, hfeq⟩ := D.nearCellOf_face t ht
    refine ⟨by rw [hEq, (D.nearCellOf_pve t).1]; exact (sph.cell_nd _ (List.getElem_mem t.2)).1,
      fun v hv => by
        rw [hEq, (D.nearCellOf_pve t).1] at hv; rw [hEq, (D.nearCellOf_pve t).2.1]
        exact (sph.cell_nd _ (List.getElem_mem t.2)).2.1 v hv,
      hV_c, hEq ▸ hlt, ?_⟩
    have hfin : (⟨D.allCells[i].face, hEq ▸ hlt⟩ : Fin D.M.F) =
        D.embNear (sph.refs t).faceA ht (sph_cell_ne_fOut I t).1 := by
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
    obtain ⟨hlt, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farRACellOf_face k hk
    · refine ⟨by rw [hEq, (D.farRACellOf_pve k).1]; exact (I.MA.cell_nd _ (List.getElem_mem k.2)).1,
        fun v hv => by
          rw [hEq, (D.farRACellOf_pve k).1] at hv; rw [hEq, (D.farRACellOf_pve k).2.1]
          exact (I.MA.cell_nd _ (List.getElem_mem k.2)).2.1 v hv,
        hV_c, hEq ▸ hlt, ?_⟩
      have hfin : (⟨D.allCells[i].face, hEq ▸ hlt⟩ : Fin D.M.F) = D.embFarRA (I.MA.refs k).faceA hA := by
        rw [← hfeq]; exact Fin.ext (congrArg Cell.face hEq)
      rw [hfin, hEq, (D.farRACellOf_pve k).1]; exact D.embFarRA_cell_appA k hA
    · refine ⟨by rw [hEq, (D.farRACellOf_pve k).1]; exact (I.MA.cell_nd _ (List.getElem_mem k.2)).1,
        fun v hv => by
          rw [hEq, (D.farRACellOf_pve k).1] at hv; rw [hEq, (D.farRACellOf_pve k).2.1]
          exact (I.MA.cell_nd _ (List.getElem_mem k.2)).2.1 v hv,
        hV_c, hEq ▸ hlt, ?_⟩
      have hfin : (⟨D.allCells[i].face, hEq ▸ hlt⟩ : Fin D.M.F) = D.embFarRA (I.MA.refs k).faceB hB := by
        rw [← hfeq]; exact Fin.ext (congrArg Cell.face hEq)
      rw [hfin, hEq, (D.farRACellOf_pve k).1]; exact D.embFarRA_cell_appB k hB
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨hlt, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farRBCellOf_face k hk
    · refine ⟨by rw [hEq, (D.farRBCellOf_pve k).1]; exact (I.MB.cell_nd _ (List.getElem_mem k.2)).1,
        fun v hv => by
          rw [hEq, (D.farRBCellOf_pve k).1] at hv; rw [hEq, (D.farRBCellOf_pve k).2.1]
          exact (I.MB.cell_nd _ (List.getElem_mem k.2)).2.1 v hv,
        hV_c, hEq ▸ hlt, ?_⟩
      have hfin : (⟨D.allCells[i].face, hEq ▸ hlt⟩ : Fin D.M.F) = D.embFarRB (I.MB.refs k).faceA hA := by
        rw [← hfeq]; exact Fin.ext (congrArg Cell.face hEq)
      rw [hfin, hEq, (D.farRBCellOf_pve k).1]; exact D.embFarRB_cell_appA k hA
    · refine ⟨by rw [hEq, (D.farRBCellOf_pve k).1]; exact (I.MB.cell_nd _ (List.getElem_mem k.2)).1,
        fun v hv => by
          rw [hEq, (D.farRBCellOf_pve k).1] at hv; rw [hEq, (D.farRBCellOf_pve k).2.1]
          exact (I.MB.cell_nd _ (List.getElem_mem k.2)).2.1 v hv,
        hV_c, hEq ▸ hlt, ?_⟩
      have hfin : (⟨D.allCells[i].face, hEq ▸ hlt⟩ : Fin D.M.F) = D.embFarRB (I.MB.refs k).faceB hB := by
        rw [← hfeq]; exact Fin.ext (congrArg Cell.face hEq)
      rw [hfin, hEq, (D.farRBCellOf_pve k).1]; exact D.embFarRB_cell_appB k hB

theorem cell_ne_outer : ∀ c ∈ D.allCells, ∀ (hcf : c.face < D.M.F) (ho : D.outer.1 < D.M.F),
    ¬ D.M.SameFace ⟨c.face, hcf⟩ ⟨D.outer.1, ho⟩ := by
  intro c hc hcf ho
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hou : (⟨D.outer.1, ho⟩ : Fin D.M.F) = D.outer := Fin.ext rfl
  rw [hou]
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, ht⟩ |
      ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩
  · rw [Fin.getElem_fin] at hEq
    have hf : (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.hole := Fin.ext (congrArg Cell.face hEq)
    rw [hf]; exact D.hole_ne_outer
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨_, hfeq⟩ := D.nearCellOf_face t ht
    have hf : (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.embNear (sph.refs t).faceA ht (sph_cell_ne_fOut I t).1 :=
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
    obtain ⟨_, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farRACellOf_face k hk
    · have hf : (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.embFarRA (I.MA.refs k).faceA hA :=
        (Fin.ext (congrArg Cell.face hEq)).trans hfeq
      rw [hf]; exact D.embFarRA_ne_outer _ _
    · have hf : (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.embFarRA (I.MA.refs k).faceB hB :=
        (Fin.ext (congrArg Cell.face hEq)).trans hfeq
      rw [hf]; exact D.embFarRA_ne_outer _ _
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨_, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farRBCellOf_face k hk
    · have hf : (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.embFarRB (I.MB.refs k).faceA hA :=
        (Fin.ext (congrArg Cell.face hEq)).trans hfeq
      rw [hf]; exact D.embFarRB_ne_outer _ _
    · have hf : (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.embFarRB (I.MB.refs k).faceB hB :=
        (Fin.ext (congrArg Cell.face hEq)).trans hfeq
      rw [hf]; exact D.embFarRB_ne_outer _ _

private theorem face_eq {c c' : Cell} {h : c.face < D.M.F} {h' : c'.face < D.M.F} {f : Fin D.M.F}
    (heq : c = c') (hf : (⟨c'.face, h'⟩ : Fin D.M.F) = f) : (⟨c.face, h⟩ : Fin D.M.F) = f :=
  (Fin.ext (congrArg Cell.face heq)).trans hf

private theorem cell_faces_farA_left (ki : Fin I.Ma.cells.length) (pi : Fin D.farAIdx.length)
    (hpi : D.farAIdx[pi] = ki) (hki : ¬ IsKeptA I ki)
    {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1)
    (hi1 : i.1 = 1 + D.nearIdx.length + pi.1) (hiEq : D.allCells[i] = D.farACellOf ki)
    (hi : D.allCells[i].face < D.M.F) (hj : D.allCells[j].face < D.M.F) :
    ¬ D.M.SameFace ⟨D.allCells[i].face, hi⟩ ⟨D.allCells[j].face, hj⟩ := by
  have hfi_cases := D.farACellOf_face ki hki
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, _, _, _, hjEq, htj⟩ |
      ⟨kj, pj, hpj, hj1, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩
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
    obtain ⟨_, ⟨hAj, hfj⟩ | ⟨hBj, hfj⟩⟩ := D.farRACellOf_face kj hkj <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
      exact D.embFarA_ne_embFarRA _ _ _ _
  · obtain ⟨_, ⟨hAi, hfi⟩ | ⟨hBi, hfi⟩⟩ := hfi_cases <;>
    obtain ⟨_, ⟨hAj, hfj⟩ | ⟨hBj, hfj⟩⟩ := D.farRBCellOf_face kj hkj <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
      exact D.embFarA_ne_embFarRB _ _ _ _

private theorem cell_faces_farRA_left (ki : Fin I.MA.cells.length) (pi : Fin D.farRAIdx.length)
    (hpi : D.farRAIdx[pi] = ki) (hki : ¬ IsKeptRA I ki)
    {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1)
    (hi1 : i.1 = 1 + D.nearIdx.length + D.farAIdx.length + pi.1) (hiEq : D.allCells[i] = D.farRACellOf ki)
    (hi : D.allCells[i].face < D.M.F) (hj : D.allCells[j].face < D.M.F) :
    ¬ D.M.SameFace ⟨D.allCells[i].face, hi⟩ ⟨D.allCells[j].face, hj⟩ := by
  have hfi_cases := D.farRACellOf_face ki hki
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, _, _, _, hjEq, htj⟩ |
      ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, pj, hpj, hj1, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩
  · obtain ⟨_, ⟨hA, hfi⟩ | ⟨hB, hfi⟩⟩ := hfi_cases <;>
    · rw [D.face_eq hiEq hfi,
        show (⟨D.allCells[j].face, hj⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hjEq)]
      exact D.embFarRA_ne_hole _ _
  · obtain ⟨_, hfj⟩ := D.nearCellOf_face tj htj
    obtain ⟨_, ⟨hA, hfi⟩ | ⟨hB, hfi⟩⟩ := hfi_cases <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
      exact fun h => D.embNear_ne_embFarRA _ _ _ _ _ h.symm
  · obtain ⟨_, ⟨hAi, hfi⟩ | ⟨hBi, hfi⟩⟩ := hfi_cases <;>
    obtain ⟨_, ⟨hAj, hfj⟩ | ⟨hBj, hfj⟩⟩ := D.farACellOf_face kj hkj <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
      exact fun h => D.embFarA_ne_embFarRA _ _ _ _ h.symm
  · have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farRAIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    obtain ⟨hf1, hf2, hf3, hf4⟩ := I.MA.cell_faces ki kj hkne
    obtain ⟨_, ⟨hAi, hfi⟩ | ⟨hBi, hfi⟩⟩ := hfi_cases <;>
    obtain ⟨_, ⟨hAj, hfj⟩ | ⟨hBj, hfj⟩⟩ := D.farRACellOf_face kj hkj <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj, D.embFarRA_sameFace]
      first | exact hf1 | exact hf2 | exact hf3 | exact hf4
  · obtain ⟨_, ⟨hAi, hfi⟩ | ⟨hBi, hfi⟩⟩ := hfi_cases <;>
    obtain ⟨_, ⟨hAj, hfj⟩ | ⟨hBj, hfj⟩⟩ := D.farRBCellOf_face kj hkj <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
      exact D.embFarRA_ne_embFarRB _ _ _ _

private theorem cell_faces_farRB_left (ki : Fin I.MB.cells.length) (pi : Fin D.farRBIdx.length)
    (hpi : D.farRBIdx[pi] = ki) (hki : ¬ IsKeptRB I ki)
    {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1)
    (hi1 : i.1 = 1 + D.nearIdx.length + D.farAIdx.length + D.farRAIdx.length + pi.1)
    (hiEq : D.allCells[i] = D.farRBCellOf ki)
    (hi : D.allCells[i].face < D.M.F) (hj : D.allCells[j].face < D.M.F) :
    ¬ D.M.SameFace ⟨D.allCells[i].face, hi⟩ ⟨D.allCells[j].face, hj⟩ := by
  have hfi_cases := D.farRBCellOf_face ki hki
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, _, _, _, hjEq, htj⟩ |
      ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, pj, hpj, hj1, hjEq, hkj⟩
  · obtain ⟨_, ⟨hA, hfi⟩ | ⟨hB, hfi⟩⟩ := hfi_cases <;>
    · rw [D.face_eq hiEq hfi,
        show (⟨D.allCells[j].face, hj⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hjEq)]
      exact D.embFarRB_ne_hole _ _
  · obtain ⟨_, hfj⟩ := D.nearCellOf_face tj htj
    obtain ⟨_, ⟨hA, hfi⟩ | ⟨hB, hfi⟩⟩ := hfi_cases <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
      exact fun h => D.embNear_ne_embFarRB _ _ _ _ _ h.symm
  · obtain ⟨_, ⟨hAi, hfi⟩ | ⟨hBi, hfi⟩⟩ := hfi_cases <;>
    obtain ⟨_, ⟨hAj, hfj⟩ | ⟨hBj, hfj⟩⟩ := D.farACellOf_face kj hkj <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
      exact fun h => D.embFarA_ne_embFarRB _ _ _ _ h.symm
  · obtain ⟨_, ⟨hAi, hfi⟩ | ⟨hBi, hfi⟩⟩ := hfi_cases <;>
    obtain ⟨_, ⟨hAj, hfj⟩ | ⟨hBj, hfj⟩⟩ := D.farRACellOf_face kj hkj <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
      exact fun h => D.embFarRA_ne_embFarRB _ _ _ _ h.symm
  · have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farRBIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    obtain ⟨hf1, hf2, hf3, hf4⟩ := I.MB.cell_faces ki kj hkne
    obtain ⟨_, ⟨hAi, hfi⟩ | ⟨hBi, hfi⟩⟩ := hfi_cases <;>
    obtain ⟨_, ⟨hAj, hfj⟩ | ⟨hBj, hfj⟩⟩ := D.farRBCellOf_face kj hkj <;>
    · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj, D.embFarRB_sameFace]
      first | exact hf1 | exact hf2 | exact hf3 | exact hf4

theorem cell_faces (i j : Fin D.allCells.length) (hij : i ≠ j)
    (hi : D.allCells[i].face < D.M.F) (hj : D.allCells[j].face < D.M.F) :
    ¬ D.M.SameFace ⟨D.allCells[i].face, hi⟩ ⟨D.allCells[j].face, hj⟩ := by
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases D.idx_classify i with ⟨hi0, hiEq⟩ | ⟨ti, pi, hpi, hi1, hiEq, hti⟩ |
      ⟨ki, pi, hpi, hi1, hiEq, hki⟩ | ⟨ki, pi, hpi, hi1, hiEq, hki⟩ | ⟨ki, pi, hpi, hi1, hiEq, hki⟩
  · rcases D.idx_classify j with ⟨hj0, _⟩ | ⟨tj, _, _, _, hjEq, htj⟩ |
        ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩
    · exact absurd (by wr_omega) hne
    · obtain ⟨_, hfj⟩ := D.nearCellOf_face tj htj
      rw [show (⟨D.allCells[i].face, hi⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hiEq),
        D.face_eq hjEq hfj]
      exact fun h => D.embNear_ne_hole _ _ _ h.symm
    · obtain ⟨_, ⟨hA, hfj⟩ | ⟨hB, hfj⟩⟩ := D.farACellOf_face kj hkj <;>
      · rw [show (⟨D.allCells[i].face, hi⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hiEq),
          D.face_eq hjEq hfj]
        exact fun h => D.embFarA_ne_hole _ _ h.symm
    · obtain ⟨_, ⟨hA, hfj⟩ | ⟨hB, hfj⟩⟩ := D.farRACellOf_face kj hkj <;>
      · rw [show (⟨D.allCells[i].face, hi⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hiEq),
          D.face_eq hjEq hfj]
        exact fun h => D.embFarRA_ne_hole _ _ h.symm
    · obtain ⟨_, ⟨hA, hfj⟩ | ⟨hB, hfj⟩⟩ := D.farRBCellOf_face kj hkj <;>
      · rw [show (⟨D.allCells[i].face, hi⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hiEq),
          D.face_eq hjEq hfj]
        exact fun h => D.embFarRB_ne_hole _ _ h.symm
  · obtain ⟨_, hfi⟩ := D.nearCellOf_face ti hti
    rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, pj, hpj, hj1, hjEq, htj⟩ |
        ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩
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
    · obtain ⟨_, ⟨hA, hfj⟩ | ⟨hB, hfj⟩⟩ := D.farRACellOf_face kj hkj <;>
      · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
        exact D.embNear_ne_embFarRA _ _ _ _ _
    · obtain ⟨_, ⟨hA, hfj⟩ | ⟨hB, hfj⟩⟩ := D.farRBCellOf_face kj hkj <;>
      · rw [D.face_eq hiEq hfi, D.face_eq hjEq hfj]
        exact D.embNear_ne_embFarRB _ _ _ _ _
  · exact D.cell_faces_farA_left ki pi hpi hki hne hi1 hiEq hi hj
  · exact D.cell_faces_farRA_left ki pi hpi hki hne hi1 hiEq hi hj
  · exact D.cell_faces_farRB_left ki pi hpi hki hne hi1 hiEq hi hj

end HandleHostMapData

end

end MinorDecomp.HandleHost
