module

public import MinorDecomp.Nest.LetterCrossHostPaste
import all MinorDecomp.Nest.CycleSplit
import MinorDecomp.Wram.FastArithHook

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

/-- Shared helper: transfer a `Fin M.F` face identity along `c = c'`. -/
theorem hostCell_face_eq {M : NodeMap} {c c' : Cell} {h : c.face < M.F} {h' : c'.face < M.F}
    {f : Fin M.F} (heq : c = c') (hf : (⟨c'.face, h'⟩ : Fin M.F) = f) :
    (⟨c.face, h⟩ : Fin M.F) = f :=
  (Fin.ext (congrArg Cell.face heq)).trans hf

/-- Shared helper: distinct offsets in a duplicate-free index list yield distinct indices. -/
theorem hostIdx_ne_of_nodup {α : Type*} {L : List α} (hnd : L.Nodup)
    {pi pj : Fin L.length} {ki kj : α} (hpi : L[pi] = ki) (hpj : L[pj] = kj)
    {i j off : ℕ} (hne : i ≠ j) (hi : i = off + pi.1) (hj : j = off + pj.1) : ki ≠ kj :=
  fun h => hne (by
    have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff hnd).mp (hpi.trans (h.trans hpj.symm))
    wr_omega)

/-- Shared helper: symmetric relation on distinct `Fin n` indices reduces to `i.1 < j.1`. -/
theorem hostPair_of_lt {n : ℕ} {P : Fin n → Fin n → Prop}
    (hsym : ∀ i j, P i j → P j i) (hlt : ∀ i j, i.1 < j.1 → P i j)
    (i j : Fin n) (hij : i ≠ j) : P i j := by
  rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
  · exact hlt i j h
  · exact hsym j i (hlt j i h)

/-- Shared helper: cell validity from a `pve` equality, source `cell_nd`, and face appearance. -/
theorem hostCell_valid_of {M : NodeMap} {V : Set ℕ} {c c' c₀ : Cell} {f : Fin M.F}
    (hEq : c = c') (hpve : c'.ports = c₀.ports ∧ c'.verts = c₀.verts ∧ c'.edges = c₀.edges)
    (hnd : c₀.ports.Nodup ∧ ∀ v ∈ c₀.ports, v ∈ c₀.verts) (hV : ∀ v ∈ c.verts, v ∈ V)
    (hlt : c'.face < M.F) (hfeq : (⟨c'.face, hlt⟩ : Fin M.F) = f) (happ : M.AppearsAround f c₀.ports) :
    c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v ∈ V) ∧
    ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports := by
  refine ⟨by rw [hEq, hpve.1]; exact hnd.1,
    fun v hv => by rw [hEq, hpve.1] at hv; rw [hEq, hpve.2.1]; exact hnd.2 v hv,
    hV, hEq ▸ hlt, ?_⟩
  rw [hostCell_face_eq hEq hfeq, hEq, hpve.1]
  exact happ

/-- Shared helper: face index of a repackaged far cell (`faceA` or `faceB` on the far side). -/
theorem hostFarCell_face {M M' : NodeMap} {C : List (Fin M.F)} {side fA fB : Fin M.F} {c₀ : Cell}
    (emb : ∀ z, onChosenSide M.toMap C side z → Fin M'.F)
    (hside : onChosenSide M.toMap C side fA ∨ onChosenSide M.toMap C side fB) :
    let c : Cell :=
      open Classical in
      if hA : onChosenSide M.toMap C side fA then { c₀ with face := (emb fA hA).1 }
      else if hB : onChosenSide M.toMap C side fB then { c₀ with face := (emb fB hB).1 }
      else c₀
    ∃ hlt : c.face < M'.F,
      (∃ hA : onChosenSide M.toMap C side fA, (⟨c.face, hlt⟩ : Fin M'.F) = emb fA hA) ∨
      (∃ hB : onChosenSide M.toMap C side fB, (⟨c.face, hlt⟩ : Fin M'.F) = emb fB hB) := by
  classical
  dsimp only
  by_cases hA : onChosenSide M.toMap C side fA
  · have hEq : (if hA : onChosenSide M.toMap C side fA then { c₀ with face := (emb fA hA).1 }
        else if hB : onChosenSide M.toMap C side fB then { c₀ with face := (emb fB hB).1 }
        else c₀).face = (emb fA hA).1 := by simp [hA]
    exact ⟨hEq ▸ (emb fA hA).2, Or.inl ⟨hA, Fin.ext hEq⟩⟩
  · have hB : onChosenSide M.toMap C side fB := hside.resolve_left hA
    have hEq : (if hA : onChosenSide M.toMap C side fA then { c₀ with face := (emb fA hA).1 }
        else if hB : onChosenSide M.toMap C side fB then { c₀ with face := (emb fB hB).1 }
        else c₀).face = (emb fB hB).1 := by simp [hA, hB]
    exact ⟨hEq ▸ (emb fB hB).2, Or.inr ⟨hB, Fin.ext hEq⟩⟩

/-- Shared helper: two far cells from the same source have distinct host faces. -/
theorem hostFarCell_same_faces {M M' : NodeMap} {C : List (Fin M.F)} {side : Fin M.F}
    {fAi fBi fAj fBj : Fin M.F} {ci cj : Cell} {hi : ci.face < M'.F} {hj : cj.face < M'.F}
    (emb : ∀ z, onChosenSide M.toMap C side z → Fin M'.F)
    (hemb : ∀ z₁ h₁ z₂ h₂, M'.SameFace (emb z₁ h₁) (emb z₂ h₂) ↔ M.SameFace z₁ z₂)
    (hsrc : ¬ M.SameFace fAi fAj ∧ ¬ M.SameFace fAi fBj ∧ ¬ M.SameFace fBi fAj ∧ ¬ M.SameFace fBi fBj)
    (hfi : (∃ hA, (⟨ci.face, hi⟩ : Fin M'.F) = emb fAi hA) ∨ ∃ hB, (⟨ci.face, hi⟩ : Fin M'.F) = emb fBi hB)
    (hfj : (∃ hA, (⟨cj.face, hj⟩ : Fin M'.F) = emb fAj hA) ∨ ∃ hB, (⟨cj.face, hj⟩ : Fin M'.F) = emb fBj hB) :
    ¬ M'.SameFace ⟨ci.face, hi⟩ ⟨cj.face, hj⟩ := by
  rcases hfi with ⟨_, hfi⟩ | ⟨_, hfi⟩ <;> rcases hfj with ⟨_, hfj⟩ | ⟨_, hfj⟩ <;>
  · rw [hfi, hfj, hemb]; first | exact hsrc.1 | exact hsrc.2.1 | exact hsrc.2.2.1 | exact hsrc.2.2.2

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
  have hfz : M.SameFace f z := by by_contra hnf; exact hfar (F.onChosenSide_of_far hnf h1 h2)
  have hvΩ : v ∈ Ω := by
    have hmem := mem_faceLabs_of_sameFace F.hM hfz hlz
    rw [F.hΩ] at hmem
    obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
    exact Option.some.inj heq ▸ hw
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hvΩ
  have hFν : ∀ hν : Ω[m]'hm ∈ F.ν, F.farMap.IsNode (Ω[m]'hm) := fun hν => by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hν
    exact (NodeMap.splitSide_isNode_iff F.hM F.hχ F.isCycle _).mpr
      ⟨F.C[k]'(F.len_eq.symm ▸ hk), Or.inr ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩,
        hkeq ▸ F.lab_C ⟨k, F.len_eq.symm ▸ hk⟩⟩
  have hch : ∀ {ch : LetterChord M f Ω}, Ω[m]'hm ∈ ch.ν → ch.piece.IsNode (Ω[m]'hm) := fun {ch} hν => by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hν
    exact (NodeMap.splitSide_isNode_iff ch.hM ch.hχ ch.isCycle _).mpr
      ⟨ch.C[k]'(ch.len_eq.symm ▸ hk), Or.inr ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩,
        hkeq ▸ ch.lab_C ⟨k, ch.len_eq.symm ▸ hk⟩⟩
  rcases F.mod_cases m hm with ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩
  · exact Or.inl (hFν (F.mem_ν_iff.mpr (Or.inl ⟨d, hd, by congr 1⟩)))
  · exact Or.inr (Or.inl (hch (List.mem_append_right _ (F.mem_arcLabs.mpr ⟨d, hd, by congr 1⟩))))
  · exact Or.inl (hFν (F.mem_ν_iff.mpr (Or.inr (Or.inr (Or.inl ⟨d, hd, by congr 1⟩)))))
  · exact Or.inr (Or.inr (hch (List.mem_append_right _ (F.mem_arcLabs.mpr ⟨d, hd, by congr 1⟩))))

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
        (⟨(D.farACellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarA (I.Ma.refs k).faceB hB) :=
  hostFarCell_face D.embFarA (farA_side hk)

theorem farRCellOf_face (k : Fin I.Mr.cells.length) (hk : ¬ I.IsKeptR k) :
    ∃ hlt : (D.farRCellOf k).face < D.M.F,
      (∃ hA : onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceA,
        (⟨(D.farRCellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarR (I.Mr.refs k).faceA hA) ∨
      (∃ hB : onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceB,
        (⟨(D.farRCellOf k).face, hlt⟩ : Fin D.M.F) = D.embFarR (I.Mr.refs k).faceB hB) :=
  hostFarCell_face D.embFarR (farR_side hk)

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
  refine hostPair_of_lt (P := fun a b => e ∈ D.allCells[a].edges → e ∈ D.allCells[b].edges → False)
    (fun _ _ h h1 h2 => h h2 h1) (fun a b hlt ha hb => ?_) i j hij hei hej
  rcases D.idx_classify a with ⟨ha0, haEq⟩ | ⟨ti, pi, hpi, ha1, haEq, _⟩ |
      ⟨ki, pi, hpi, ha1, haEq, hki⟩ | ⟨ki, pi, hpi, ha1, haEq, hki⟩
  · rw [haEq] at ha; simp [holeCell] at ha
  · rw [haEq, (D.nearCellOf_pve ti).2.2] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨tj, pj, hpj, hb1, hbEq, _⟩ |
        ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩
    · wr_omega
    · rw [hbEq, (D.nearCellOf_pve tj).2.2] at hb
      exact sph.cell_edisj ti tj (hostIdx_ne_of_nodup D.nearIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1) e ha hb
    · rw [hbEq, (D.farACellOf_pve kj).2.2] at hb
      rcases I.sph_cell_src ti with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at ha; exact I.Ma.cell_edisj k' kj (fun h => hkj (h ▸ hk')) e ha hb
      · rw [hcs] at ha; exact I.shared_edges _ (List.getElem_mem kj.2) _ (List.getElem_mem k'.2) e hb ha
    · rw [hbEq, (D.farRCellOf_pve kj).2.2] at hb
      rcases I.sph_cell_src ti with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
      · rw [hcs] at ha; exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.getElem_mem kj.2) e ha hb
      · rw [hcs] at ha; exact I.Mr.cell_edisj k' kj (fun h => hkj (h ▸ hk')) e ha hb
  · rw [haEq, (D.farACellOf_pve ki).2.2] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨kj, pj, hpj, hb1, hbEq, _⟩ | ⟨kj, _, _, _, hbEq, _⟩
    · wr_omega
    · have := pj.2; wr_omega
    · rw [hbEq, (D.farACellOf_pve kj).2.2] at hb
      exact I.Ma.cell_edisj ki kj (hostIdx_ne_of_nodup D.farAIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1) e ha hb
    · rw [hbEq, (D.farRCellOf_pve kj).2.2] at hb
      exact I.shared_edges _ (List.getElem_mem ki.2) _ (List.getElem_mem kj.2) e ha hb
  · rw [haEq, (D.farRCellOf_pve ki).2.2] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨_, pj, _, hb1, _, _⟩ | ⟨kj, pj, hpj, hb1, hbEq, _⟩
    · wr_omega
    · have := pj.2; wr_omega
    · have := pj.2; wr_omega
    · rw [hbEq, (D.farRCellOf_pve kj).2.2] at hb
      exact I.Mr.cell_edisj ki kj (hostIdx_ne_of_nodup D.farRIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1) e ha hb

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
    have hnd := sph.cell_nd _ (List.getElem_mem t.2)
    exact hostCell_valid_of hEq (D.nearCellOf_pve t) ⟨hnd.1, hnd.2.1⟩ hV_c hlt hfeq (D.embNear_cell_app t ht)
  · rw [Fin.getElem_fin] at hEq
    have hnd := I.Ma.cell_nd _ (List.getElem_mem k.2)
    obtain ⟨hlt, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farACellOf_face k hk
    · exact hostCell_valid_of hEq (D.farACellOf_pve k) ⟨hnd.1, hnd.2.1⟩ hV_c hlt hfeq (D.embFarA_cell_appA k hA)
    · exact hostCell_valid_of hEq (D.farACellOf_pve k) ⟨hnd.1, hnd.2.1⟩ hV_c hlt hfeq (D.embFarA_cell_appB k hB)
  · rw [Fin.getElem_fin] at hEq
    have hnd := I.Mr.cell_nd _ (List.getElem_mem k.2)
    obtain ⟨hlt, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farRCellOf_face k hk
    · exact hostCell_valid_of hEq (D.farRCellOf_pve k) ⟨hnd.1, hnd.2.1⟩ hV_c hlt hfeq (D.embFarR_cell_appA k hA)
    · exact hostCell_valid_of hEq (D.farRCellOf_pve k) ⟨hnd.1, hnd.2.1⟩ hV_c hlt hfeq (D.embFarR_cell_appB k hB)

theorem cell_ne_outer : ∀ c ∈ D.allCells, ∀ (hcf : c.face < D.M.F) (ho : D.outer.1 < D.M.F),
    ¬ D.M.SameFace ⟨c.face, hcf⟩ ⟨D.outer.1, ho⟩ := by
  intro c hc hcf ho
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  rw [show (⟨D.outer.1, ho⟩ : Fin D.M.F) = D.outer from Fin.ext rfl]
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, ht⟩ | ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩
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
    obtain ⟨_, ⟨hA, hfeq⟩ | ⟨hB, hfeq⟩⟩ := D.farRCellOf_face k hk <;>
    · rw [hostCell_face_eq hEq hfeq]; exact D.embFarR_ne_outer _ _

theorem cell_faces (i j : Fin D.allCells.length) (hij : i ≠ j)
    (hi : D.allCells[i].face < D.M.F) (hj : D.allCells[j].face < D.M.F) :
    ¬ D.M.SameFace ⟨D.allCells[i].face, hi⟩ ⟨D.allCells[j].face, hj⟩ := by
  refine hostPair_of_lt
    (P := fun a b => ∀ (ha : D.allCells[a].face < D.M.F) (hb : D.allCells[b].face < D.M.F),
      ¬ D.M.SameFace ⟨D.allCells[a].face, ha⟩ ⟨D.allCells[b].face, hb⟩)
    (fun _ _ h ha hb hsf => h hb ha hsf.symm) (fun a b hlt ha hb => ?_) i j hij hi hj
  rcases D.idx_classify a with ⟨ha0, haEq⟩ | ⟨ti, pi, hpi, ha1, haEq, hti⟩ |
      ⟨ki, pi, hpi, ha1, haEq, hki⟩ | ⟨ki, pi, hpi, ha1, haEq, hki⟩
  · have hfa : (⟨D.allCells[a].face, ha⟩ : Fin D.M.F) = D.hole := Fin.ext (congrArg Cell.face haEq)
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨tj, _, _, _, hbEq, htj⟩ |
        ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩
    · wr_omega
    · obtain ⟨_, hfb⟩ := D.nearCellOf_face tj htj
      rw [hfa, hostCell_face_eq hbEq hfb]; exact fun h => D.embNear_ne_hole _ _ _ h.symm
    · obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farACellOf_face kj hkj <;>
      · rw [hfa, hostCell_face_eq hbEq hfb]; exact fun h => D.embFarA_ne_hole _ _ h.symm
    · obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farRCellOf_face kj hkj <;>
      · rw [hfa, hostCell_face_eq hbEq hfb]; exact fun h => D.embFarR_ne_hole _ _ h.symm
  · obtain ⟨_, hfa⟩ := D.nearCellOf_face ti hti
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨tj, pj, hpj, hb1, hbEq, htj⟩ |
        ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩
    · wr_omega
    · obtain ⟨_, hfb⟩ := D.nearCellOf_face tj htj
      rw [hostCell_face_eq haEq hfa, hostCell_face_eq hbEq hfb, D.embNear_sameFace]
      exact (sph.cell_faces ti tj (hostIdx_ne_of_nodup D.nearIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1)).1
    · obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farACellOf_face kj hkj <;>
      · rw [hostCell_face_eq haEq hfa, hostCell_face_eq hbEq hfb]; exact D.embNear_ne_embFarA _ _ _ _ _
    · obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farRCellOf_face kj hkj <;>
      · rw [hostCell_face_eq haEq hfa, hostCell_face_eq hbEq hfb]; exact D.embNear_ne_embFarR _ _ _ _ _
  · rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨kj, pj, hpj, hb1, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩
    · wr_omega
    · have := pj.2; wr_omega
    · obtain ⟨_, hfa⟩ := D.farACellOf_face ki hki
      obtain ⟨_, hfb⟩ := D.farACellOf_face kj hkj
      exact hostFarCell_same_faces D.embFarA (fun _ _ _ _ => D.embFarA_sameFace _ _ _ _)
        (I.Ma.cell_faces ki kj (hostIdx_ne_of_nodup D.farAIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1))
        (hfa.imp (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq haEq hf⟩) (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq haEq hf⟩))
        (hfb.imp (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq hbEq hf⟩) (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq hbEq hf⟩))
    · obtain ⟨_, ⟨_, hfa⟩ | ⟨_, hfa⟩⟩ := D.farACellOf_face ki hki <;>
      obtain ⟨_, ⟨_, hfb⟩ | ⟨_, hfb⟩⟩ := D.farRCellOf_face kj hkj <;>
      · rw [hostCell_face_eq haEq hfa, hostCell_face_eq hbEq hfb]; exact D.embFarA_ne_embFarR _ _ _ _
  · rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨_, pj, _, hb1, _, _⟩ | ⟨kj, pj, hpj, hb1, hbEq, hkj⟩
    · wr_omega
    · have := pj.2; wr_omega
    · have := pj.2; wr_omega
    · obtain ⟨_, hfa⟩ := D.farRCellOf_face ki hki
      obtain ⟨_, hfb⟩ := D.farRCellOf_face kj hkj
      exact hostFarCell_same_faces D.embFarR (fun _ _ _ _ => D.embFarR_sameFace _ _ _ _)
        (I.Mr.cell_faces ki kj (hostIdx_ne_of_nodup D.farRIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1))
        (hfa.imp (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq haEq hf⟩) (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq haEq hf⟩))
        (hfb.imp (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq hbEq hf⟩) (fun ⟨h, hf⟩ => ⟨h, hostCell_face_eq hbEq hf⟩))

end LetterCrossHostInput.CrossHostMapData

end

end MinorDecomp
