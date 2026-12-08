module

public import MinorDecomp.Nest.LetterHandleHostPaste
import MinorDecomp.Nest.LetterCrossHostCells
import all MinorDecomp.Nest.CycleSplit
import MinorDecomp.Wram.FastArithHook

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
        (⟨(D.farACellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarA (I.Ma.refs k).faceB hB) :=
  hostFarCell_face D.embFarA (farA_side hk)

theorem farRACellOf_face (k : Fin I.MA.cells.length) (hk : ¬ IsKeptRA I k) :
    ∃ hlt : (D.farRACellOf k).face < D.M.F,
      (∃ hA : onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceA,
        (⟨(D.farRACellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarRA (I.MA.refs k).faceA hA) ∨
      (∃ hB : onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceB,
        (⟨(D.farRACellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarRA (I.MA.refs k).faceB hB) :=
  hostFarCell_face D.embFarRA (farRA_side hk)

theorem farRBCellOf_face (k : Fin I.MB.cells.length) (hk : ¬ IsKeptRB I k) :
    ∃ hlt : (D.farRBCellOf k).face < D.M.F,
      (∃ hA : onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceA,
        (⟨(D.farRBCellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarRB (I.MB.refs k).faceA hA) ∨
      (∃ hB : onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceB,
        (⟨(D.farRBCellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarRB (I.MB.refs k).faceB hB) :=
  hostFarCell_face D.embFarRB (farRB_side hk)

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
    have hch : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω),
        ch.piece.IsNode v → M.IsNode v := fun ch h =>
      let ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff ch.hM ch.hχ ch.isCycle v).mp h; ⟨z, hl⟩
    have hZ : v ∉ Z := by
      rcases sph_isNode_imp I hsph with h | h | h | h | h | h | h | h
      · exact I.src_Z v (Or.inl (Or.inl (hch I.W1 h)))
      · exact I.src_Z v (Or.inr (Or.inr (Or.inl (hch I.SB1 h))))
      · exact I.src_Z v (Or.inl (Or.inl (hch I.W4 h)))
      · exact I.src_Z v (Or.inr (Or.inl (Or.inl (hch I.SA1 h))))
      · exact I.src_Z v (Or.inl (Or.inl (hch I.W3 h)))
      · exact I.src_Z v (Or.inr (Or.inr (Or.inl (hch I.SB2 h))))
      · exact I.src_Z v (Or.inl (Or.inl (hch I.W2 h)))
      · exact I.src_Z v (Or.inr (Or.inl (Or.inl (hch I.SA2 h))))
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

theorem cell_edisj (i j : Fin D.allCells.length) (hij : i ≠ j)
    {e : ℕ} (hei : e ∈ D.allCells[i].edges) : e ∉ D.allCells[j].edges := by
  intro hej
  refine hostPair_of_lt (P := fun a b => e ∈ D.allCells[a].edges → e ∈ D.allCells[b].edges → False)
    (fun _ _ h h1 h2 => h h2 h1) (fun a b hlt ha hb => ?_) i j hij hei hej
  rcases D.idx_classify a with ⟨ha0, haEq⟩ | ⟨ti, pi, hpi, ha1, haEq, _⟩ |
      ⟨ki, pi, hpi, ha1, haEq, _⟩ | ⟨ki, pi, hpi, ha1, haEq, _⟩ | ⟨ki, pi, hpi, ha1, haEq, _⟩
  · rw [haEq] at ha; simp [holeCell] at ha
  · rw [haEq, (D.nearCellOf_pve ti).2.2] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨tj, pj, hpj, hb1, hbEq, _⟩ |
        ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩
    · wr_omega
    · rw [hbEq, (D.nearCellOf_pve tj).2.2] at hb
      exact sph.cell_edisj ti tj (hostIdx_ne_of_nodup D.nearIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1) e ha hb
    · rw [hbEq, (D.farACellOf_pve kj).2.2] at hb
      rcases sph_cell_src I ti with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at ha; exact I.Ma.cell_edisj k' kj (fun h => hkj (h ▸ hk')) e ha hb
      · rw [hcs] at ha; exact I.shared_edges _ (List.getElem_mem kj.2) _ (List.mem_append_left _ (List.getElem_mem k'.2)) e hb ha
      · rw [hcs] at ha; exact I.shared_edges _ (List.getElem_mem kj.2) _ (List.mem_append_right _ (List.getElem_mem k'.2)) e hb ha
    · rw [hbEq, (D.farRACellOf_pve kj).2.2] at hb
      rcases sph_cell_src I ti with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at ha; exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.mem_append_left _ (List.getElem_mem kj.2)) e ha hb
      · rw [hcs] at ha; exact I.MA.cell_edisj k' kj (fun h => hkj (h ▸ hk')) e ha hb
      · rw [hcs] at ha; exact I.shared_edges_AB _ (List.getElem_mem kj.2) _ (List.getElem_mem k'.2) e hb ha
    · rw [hbEq, (D.farRBCellOf_pve kj).2.2] at hb
      rcases sph_cell_src I ti with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
      · rw [hcs] at ha; exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.mem_append_right _ (List.getElem_mem kj.2)) e ha hb
      · rw [hcs] at ha; exact I.shared_edges_AB _ (List.getElem_mem k'.2) _ (List.getElem_mem kj.2) e ha hb
      · rw [hcs] at ha; exact I.MB.cell_edisj k' kj (fun h => hkj (h ▸ hk')) e ha hb
  · rw [haEq, (D.farACellOf_pve ki).2.2] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨kj, pj, hpj, hb1, hbEq, _⟩ | ⟨kj, _, _, _, hbEq, _⟩ | ⟨kj, _, _, _, hbEq, _⟩
    · wr_omega
    · have := pj.2; wr_omega
    · rw [hbEq, (D.farACellOf_pve kj).2.2] at hb
      exact I.Ma.cell_edisj ki kj (hostIdx_ne_of_nodup D.farAIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1) e ha hb
    · rw [hbEq, (D.farRACellOf_pve kj).2.2] at hb
      exact I.shared_edges _ (List.getElem_mem ki.2) _ (List.mem_append_left _ (List.getElem_mem kj.2)) e ha hb
    · rw [hbEq, (D.farRBCellOf_pve kj).2.2] at hb
      exact I.shared_edges _ (List.getElem_mem ki.2) _ (List.mem_append_right _ (List.getElem_mem kj.2)) e ha hb
  · rw [haEq, (D.farRACellOf_pve ki).2.2] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨_, pj, _, hb1, _, _⟩ | ⟨kj, pj, hpj, hb1, hbEq, _⟩ | ⟨kj, _, _, _, hbEq, _⟩
    · wr_omega
    · have := pj.2; wr_omega
    · have := pj.2; wr_omega
    · rw [hbEq, (D.farRACellOf_pve kj).2.2] at hb
      exact I.MA.cell_edisj ki kj (hostIdx_ne_of_nodup D.farRAIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1) e ha hb
    · rw [hbEq, (D.farRBCellOf_pve kj).2.2] at hb
      exact I.shared_edges_AB _ (List.getElem_mem ki.2) _ (List.getElem_mem kj.2) e ha hb
  · rw [haEq, (D.farRBCellOf_pve ki).2.2] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨_, pj, _, hb1, _, _⟩ | ⟨_, pj, _, hb1, _, _⟩ | ⟨kj, pj, hpj, hb1, hbEq, _⟩
    · wr_omega
    · have := pj.2; wr_omega
    · have := pj.2; wr_omega
    · have := pj.2; wr_omega
    · rw [hbEq, (D.farRBCellOf_pve kj).2.2] at hb
      exact I.MB.cell_edisj ki kj (hostIdx_ne_of_nodup D.farRBIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1) e ha hb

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
    have hnd := sph.cell_nd _ (List.getElem_mem t.2)
    exact hostCell_valid_of hEq (D.nearCellOf_pve t) ⟨hnd.1, hnd.2.1⟩ hV_c hlt hfeq (D.embNear_cell_app t ht)
  · rw [Fin.getElem_fin] at hEq
    have hnd := I.Ma.cell_nd _ (List.getElem_mem k.2)
    obtain ⟨hlt, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farACellOf_face k hk
    · exact hostCell_valid_of hEq (D.farACellOf_pve k) ⟨hnd.1, hnd.2.1⟩ hV_c hlt hfeq (D.embFarA_cell_appA k hA)
    · exact hostCell_valid_of hEq (D.farACellOf_pve k) ⟨hnd.1, hnd.2.1⟩ hV_c hlt hfeq (D.embFarA_cell_appB k hB)
  · rw [Fin.getElem_fin] at hEq
    have hnd := I.MA.cell_nd _ (List.getElem_mem k.2)
    obtain ⟨hlt, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farRACellOf_face k hk
    · exact hostCell_valid_of hEq (D.farRACellOf_pve k) ⟨hnd.1, hnd.2.1⟩ hV_c hlt hfeq (D.embFarRA_cell_appA k hA)
    · exact hostCell_valid_of hEq (D.farRACellOf_pve k) ⟨hnd.1, hnd.2.1⟩ hV_c hlt hfeq (D.embFarRA_cell_appB k hB)
  · rw [Fin.getElem_fin] at hEq
    have hnd := I.MB.cell_nd _ (List.getElem_mem k.2)
    obtain ⟨hlt, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farRBCellOf_face k hk
    · exact hostCell_valid_of hEq (D.farRBCellOf_pve k) ⟨hnd.1, hnd.2.1⟩ hV_c hlt hfeq (D.embFarRB_cell_appA k hA)
    · exact hostCell_valid_of hEq (D.farRBCellOf_pve k) ⟨hnd.1, hnd.2.1⟩ hV_c hlt hfeq (D.embFarRB_cell_appB k hB)

theorem cell_ne_outer : ∀ c ∈ D.allCells, ∀ (hcf : c.face < D.M.F) (ho : D.outer.1 < D.M.F),
    ¬ D.M.SameFace ⟨c.face, hcf⟩ ⟨D.outer.1, ho⟩ := by
  intro c hc hcf ho
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  rw [show (⟨D.outer.1, ho⟩ : Fin D.M.F) = D.outer from Fin.ext rfl]
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, ht⟩ |
      ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩
  · rw [Fin.getElem_fin] at hEq
    rw [show (⟨D.allCells[i].face, hcf⟩ : Fin D.M.F) = D.hole from Fin.ext (congrArg Cell.face hEq)]
    exact D.hole_ne_outer
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨_, hfeq⟩ := D.nearCellOf_face t ht
    rw [hostCell_face_eq hEq hfeq]; exact D.embNear_ne_outer _ _ _
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨_, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farACellOf_face k hk
    · rw [hostCell_face_eq hEq hfeq]; exact D.embFarA_ne_outer _ _ (I.Ma_off.2 k).1
    · rw [hostCell_face_eq hEq hfeq]; exact D.embFarA_ne_outer _ _ (I.Ma_off.2 k).2.1
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨_, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farRACellOf_face k hk <;>
    · rw [hostCell_face_eq hEq hfeq]; exact D.embFarRA_ne_outer _ _
  · rw [Fin.getElem_fin] at hEq
    obtain ⟨_, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farRBCellOf_face k hk <;>
    · rw [hostCell_face_eq hEq hfeq]; exact D.embFarRB_ne_outer _ _

theorem cell_faces (i j : Fin D.allCells.length) (hij : i ≠ j)
    (hi : D.allCells[i].face < D.M.F) (hj : D.allCells[j].face < D.M.F) :
    ¬ D.M.SameFace ⟨D.allCells[i].face, hi⟩ ⟨D.allCells[j].face, hj⟩ := by
  refine hostPair_of_lt
    (P := fun a b => ∀ (ha : D.allCells[a].face < D.M.F) (hb : D.allCells[b].face < D.M.F),
      ¬ D.M.SameFace ⟨D.allCells[a].face, ha⟩ ⟨D.allCells[b].face, hb⟩)
    (fun _ _ h ha hb hsf => h hb ha hsf.symm) (fun a b hlt ha hb => ?_) i j hij hi hj
  rcases D.idx_classify a with ⟨ha0, haEq⟩ | ⟨ti, pi, hpi, ha1, haEq, hti⟩ |
      ⟨ki, pi, hpi, ha1, haEq, hki⟩ | ⟨ki, pi, hpi, ha1, haEq, hki⟩ | ⟨ki, pi, hpi, ha1, haEq, hki⟩
  · have hfa : (⟨D.allCells[a].face, ha⟩ : Fin D.M.F) = D.hole := Fin.ext (congrArg Cell.face haEq)
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨tj, _, _, _, hbEq, htj⟩ |
        ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩
    · wr_omega
    · obtain ⟨_, hfb⟩ := D.nearCellOf_face tj htj
      rw [hfa, hostCell_face_eq hbEq hfb]; exact fun h => D.embNear_ne_hole _ _ _ h.symm
    · obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farACellOf_face kj hkj <;>
      · rw [hfa, hostCell_face_eq hbEq hfb]; exact fun h => D.embFarA_ne_hole _ _ h.symm
    · obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farRACellOf_face kj hkj <;>
      · rw [hfa, hostCell_face_eq hbEq hfb]; exact fun h => D.embFarRA_ne_hole _ _ h.symm
    · obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farRBCellOf_face kj hkj <;>
      · rw [hfa, hostCell_face_eq hbEq hfb]; exact fun h => D.embFarRB_ne_hole _ _ h.symm
  · obtain ⟨_, hfa⟩ := D.nearCellOf_face ti hti
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨tj, pj, hpj, hb1, hbEq, htj⟩ |
        ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩
    · wr_omega
    · obtain ⟨_, hfb⟩ := D.nearCellOf_face tj htj
      rw [hostCell_face_eq haEq hfa, hostCell_face_eq hbEq hfb, D.embNear_sameFace]
      exact (sph.cell_faces ti tj (hostIdx_ne_of_nodup D.nearIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1)).1
    · obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farACellOf_face kj hkj <;>
      · rw [hostCell_face_eq haEq hfa, hostCell_face_eq hbEq hfb]; exact D.embNear_ne_embFarA _ _ _ _ _
    · obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farRACellOf_face kj hkj <;>
      · rw [hostCell_face_eq haEq hfa, hostCell_face_eq hbEq hfb]; exact D.embNear_ne_embFarRA _ _ _ _ _
    · obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farRBCellOf_face kj hkj <;>
      · rw [hostCell_face_eq haEq hfa, hostCell_face_eq hbEq hfb]; exact D.embNear_ne_embFarRB _ _ _ _ _
  · rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨kj, pj, hpj, hb1, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩
    · wr_omega
    · have := pj.2; wr_omega
    · obtain ⟨_, hfa⟩ := D.farACellOf_face ki hki; obtain ⟨_, hfb⟩ := D.farACellOf_face kj hkj
      exact hostFarCell_same_faces D.embFarA (fun _ _ _ _ => D.embFarA_sameFace _ _ _ _)
        (I.Ma.cell_faces ki kj (hostIdx_ne_of_nodup D.farAIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1))
        (hfa.imp (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq haEq hf⟩) (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq haEq hf⟩))
        (hfb.imp (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq hbEq hf⟩) (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq hbEq hf⟩))
    · obtain ⟨_, ⟨_, hfa⟩ | ⟨_, hfa⟩⟩ := D.farACellOf_face ki hki <;>
      obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farRACellOf_face kj hkj <;>
      · rw [hostCell_face_eq haEq hfa, hostCell_face_eq hbEq hfb]; exact D.embFarA_ne_embFarRA _ _ _ _
    · obtain ⟨_, ⟨_, hfa⟩ | ⟨_, hfa⟩⟩ := D.farACellOf_face ki hki <;>
      obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farRBCellOf_face kj hkj <;>
      · rw [hostCell_face_eq haEq hfa, hostCell_face_eq hbEq hfb]; exact D.embFarA_ne_embFarRB _ _ _ _
  · rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨_, pj, _, hb1, _, _⟩ | ⟨kj, pj, hpj, hb1, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩
    · wr_omega
    · have := pj.2; wr_omega
    · have := pj.2; wr_omega
    · obtain ⟨_, hfa⟩ := D.farRACellOf_face ki hki; obtain ⟨_, hfb⟩ := D.farRACellOf_face kj hkj
      exact hostFarCell_same_faces D.embFarRA (fun _ _ _ _ => D.embFarRA_sameFace _ _ _ _)
        (I.MA.cell_faces ki kj (hostIdx_ne_of_nodup D.farRAIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1))
        (hfa.imp (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq haEq hf⟩) (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq haEq hf⟩))
        (hfb.imp (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq hbEq hf⟩) (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq hbEq hf⟩))
    · obtain ⟨_, ⟨_, hfa⟩ | ⟨_, hfa⟩⟩ := D.farRACellOf_face ki hki <;>
      obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farRBCellOf_face kj hkj <;>
      · rw [hostCell_face_eq haEq hfa, hostCell_face_eq hbEq hfb]; exact D.embFarRA_ne_embFarRB _ _ _ _
  · rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨_, pj, _, hb1, _, _⟩ | ⟨_, pj, _, hb1, _, _⟩ | ⟨kj, pj, hpj, hb1, hbEq, hkj⟩
    · wr_omega
    · have := pj.2; wr_omega
    · have := pj.2; wr_omega
    · have := pj.2; wr_omega
    · obtain ⟨_, hfa⟩ := D.farRBCellOf_face ki hki; obtain ⟨_, hfb⟩ := D.farRBCellOf_face kj hkj
      exact hostFarCell_same_faces D.embFarRB (fun _ _ _ _ => D.embFarRB_sameFace _ _ _ _)
        (I.MB.cell_faces ki kj (hostIdx_ne_of_nodup D.farRBIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1))
        (hfa.imp (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq haEq hf⟩) (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq haEq hf⟩))
        (hfb.imp (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq hbEq hf⟩) (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq hbEq hf⟩))

end HandleHostMapData

end

end MinorDecomp.HandleHost
