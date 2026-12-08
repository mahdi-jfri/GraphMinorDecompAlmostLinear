module

public import MinorDecomp.Nest.Lemma107LetterPiece
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The cells of the child sphere

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) reads the level cycles through
the cells of the band. For a letter, the child sphere `A` is made of pieces, each lifted into `A`
(`LetterLift`). The cells of `A` are the cells of the pieces, listed piece by piece (`letterCells`),
each with the lift of its refinement (`letterCellRefs`).

This file proves the conditions on these cells that the tracing (`traceSimplePath_in_cells`)
and `BandSphere` ask for: distinct cells have distinct faces, none is the opening, their
chords are on distinct edges, their edges are disjoint, and they share only nodes. Inside one
piece these come from the same facts in the source map. Across two pieces they come from the
lifts: lifted flags of different pieces are in different faces. Each condition is a separate
lemma, so that a reader can check it alone.
-/

namespace MinorDecomp

@[expose] public section

/-- The empty cell, a default value. -/
def letterNoCell : Cell := ⟨[], [], [], 0⟩

/-- The cells of the pieces, piece by piece: each entry is a piece and a place in its list. -/
def letterCellPairs {k : ℕ} (cs : Fin k → List Cell) : List (Fin k × ℕ) :=
  (List.finRange k).flatMap fun i => (List.range (cs i).length).map fun j => (i, j)

/-- The cells of all pieces, piece by piece. -/
def letterCells {k : ℕ} (cs : Fin k → List Cell) : List Cell :=
  (letterCellPairs cs).map fun p => (cs p.1).getD p.2 letterNoCell

/-- A refinement moved along an equality of cells. -/
def CellRefinement.letterCast {M : NodeMap} {c c' : Cell} (h : c = c')
    (cr : CellRefinement M c) : CellRefinement M c' := h ▸ cr

/-- Moving a refinement keeps its first face. -/
theorem CellRefinement.letterCast_faceA {M : NodeMap} {c c' : Cell} (h : c = c')
    (cr : CellRefinement M c) : (cr.letterCast h).faceA = cr.faceA := by subst h; rfl

/-- Moving a refinement keeps its second face. -/
theorem CellRefinement.letterCast_faceB {M : NodeMap} {c c' : Cell} (h : c = c')
    (cr : CellRefinement M c) : (cr.letterCast h).faceB = cr.faceB := by subst h; rfl

/-- Moving a refinement keeps its chords. -/
theorem CellRefinement.letterCast_chord {M : NodeMap} {c c' : Cell} (h : c = c')
    (cr : CellRefinement M c) (a b : ℕ) : (cr.letterCast h).chord a b = cr.chord a b := by
  subst h; rfl

section Pairs

variable {k : ℕ} (cs : Fin k → List Cell)

/-- The pairs are the pieces with a place in their list. -/
theorem mem_letterCellPairs {p : Fin k × ℕ} : p ∈ letterCellPairs cs ↔ p.2 < (cs p.1).length := by
  obtain ⟨i, j⟩ := p
  simp [letterCellPairs]

/-- No pair is listed twice. -/
theorem letterCellPairs_nodup : (letterCellPairs cs).Nodup := by
  unfold letterCellPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range).map fun a b h => by simpa using h, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange k)
  intro i i' _ _ hii p hp hp'
  simp only [List.mem_map, List.mem_range] at hp hp'
  obtain ⟨j, _, rfl⟩ := hp
  obtain ⟨j', _, h⟩ := hp'
  exact hii (congrArg Prod.fst h).symm

/-- One cell for each pair. -/
theorem letterCells_length : (letterCells cs).length = (letterCellPairs cs).length := by
  simp [letterCells]

/-- The place of a pair is in its list. -/
theorem letterCellPairs_lt (t : ℕ) (ht : t < (letterCellPairs cs).length) :
    (letterCellPairs cs)[t].2 < (cs (letterCellPairs cs)[t].1).length :=
  (mem_letterCellPairs cs).mp (List.getElem_mem _)

/-- Cell `t` is the cell of pair `t`. -/
theorem getElem_letterCells (t : ℕ) (ht : t < (letterCellPairs cs).length) :
    (letterCells cs)[t]'(by rw [letterCells_length]; exact ht) =
      (cs (letterCellPairs cs)[t].1)[(letterCellPairs cs)[t].2]'(letterCellPairs_lt cs t ht) := by
  simp only [letterCells, List.getElem_map]
  exact List.getD_eq_getElem _ _ _

/-- The cells are the cells of the pieces. -/
theorem mem_letterCells {c : Cell} : c ∈ letterCells cs ↔ ∃ i, c ∈ cs i := by
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
    have ht' : t < (letterCellPairs cs).length := by rw [← letterCells_length]; exact ht
    rw [getElem_letterCells cs t ht']
    exact ⟨_, List.getElem_mem _⟩
  · rintro ⟨i, hc⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hp : (i, j) ∈ letterCellPairs cs := (mem_letterCellPairs cs).mpr hj
    obtain ⟨t, ht, hpt⟩ := List.mem_iff_getElem.mp hp
    have ht' : t < (letterCells cs).length := by rw [letterCells_length]; exact ht
    refine List.mem_iff_getElem.mpr ⟨t, ht', ?_⟩
    rw [getElem_letterCells cs t ht]
    simp only [hpt]

/-- Distinct places hold distinct pairs. -/
theorem letterCellPairs_inj {t t' : ℕ} (ht : t < (letterCellPairs cs).length)
    (ht' : t' < (letterCellPairs cs).length)
    (h : (letterCellPairs cs)[t] = (letterCellPairs cs)[t']) : t = t' :=
  (List.Nodup.getElem_inj_iff (letterCellPairs_nodup cs)).mp h

/-- The place of a cell is a place of the pairs. -/
theorem letterCells_lt (t : Fin (letterCells cs).length) : t.1 < (letterCellPairs cs).length := by
  rw [← letterCells_length]; exact t.2

/-- Cell `t` is cell `j` of piece `i`. -/
theorem letterCells_pair_spec (t : Fin (letterCells cs).length) :
    ∃ i j, ∃ hj : j < (cs i).length,
      (letterCellPairs cs)[t.1]'(letterCells_lt cs t) = (i, j) ∧ (letterCells cs)[t] = (cs i)[j] :=
  ⟨_, _, letterCellPairs_lt cs t.1 (letterCells_lt cs t), rfl,
    getElem_letterCells cs t.1 (letterCells_lt cs t)⟩

/-- Two cells with the same piece and place are the same cell. -/
theorem letterCells_eq_of_pair {t t' : Fin (letterCells cs).length} {p : Fin k × ℕ}
    (h : (letterCellPairs cs)[t.1]'(letterCells_lt cs t) = p)
    (h' : (letterCellPairs cs)[t'.1]'(letterCells_lt cs t') = p) : t = t' :=
  Fin.ext (letterCellPairs_inj cs _ _ (h.trans h'.symm))

end Pairs

section Refs

variable {G : Graph} {A : NodeMap} {k : ℕ} {Ms : Fin k → NodeMap}
  {Us : (i : Fin k) → Fin (Ms i).F → Prop}
  (E : (i : Fin k) → LetterLift (Ms i) A (Us i)) (hMs : ∀ i, (Ms i).IsValid) (hA : A.IsValid)
  {cs : Fin k → List Cell}
  (refs : (i : Fin k) → (j : Fin (cs i).length) → CellRefinement (Ms i) (cs i)[j])
  (hfA : ∀ i j, ¬ Us i (refs i j).faceA) (hfB : ∀ i j, ¬ Us i (refs i j).faceB)
  (hfar : ∀ i x, ¬ Us i x → (E i).FarSide x)

/-- The piece of cell `t`. -/
def letterCellPiece (t : Fin (letterCells cs).length) : Fin k :=
  ((letterCellPairs cs)[t.1]'(letterCells_lt cs t)).1

/-- The place of cell `t` in the list of its piece. -/
def letterCellPlace (t : Fin (letterCells cs).length) : Fin (cs (letterCellPiece t)).length :=
  ⟨((letterCellPairs cs)[t.1]'(letterCells_lt cs t)).2,
    letterCellPairs_lt cs t.1 (letterCells_lt cs t)⟩

/-- Cell `t` is the cell at its place in its piece. -/
theorem letterCells_getElem_fin (t : Fin (letterCells cs).length) :
    (letterCells cs)[t] = (cs (letterCellPiece t))[letterCellPlace t] :=
  getElem_letterCells cs t.1 (letterCells_lt cs t)

include hMs hfA hfar in
/-- The chords of the cell at a place of a piece have the far side. -/
theorem letterCell_chord_far (i : Fin k) (j : Fin (cs i).length) :
    ∀ a ∈ (cs i)[j].ports, ∀ b ∈ (cs i)[j].ports, a ≠ b → (E i).FarSide ((refs i j).chord a b) :=
  fun a ha b hb hab => hfar i _ ((E i).not_U_of_sameFace (hMs i).1 (hfA i j)
    ((refs i j).chord_sameFace_faceA a ha b hb hab).symm)

/-- **The refinements of the cells of the child sphere**: the refinement of each cell in its
piece, lifted (`LetterLift.cellRef`). -/
noncomputable def letterCellRefs (t : Fin (letterCells cs).length) :
    CellRefinement A (letterCells cs)[t] :=
  ((E (letterCellPiece t)).cellRef (hMs (letterCellPiece t)) hA
    (refs (letterCellPiece t) (letterCellPlace t)) (hfA (letterCellPiece t) (letterCellPlace t))
    (hfB (letterCellPiece t) (letterCellPlace t))
    (letterCell_chord_far E hMs refs hfA hfar (letterCellPiece t) (letterCellPlace t))).letterCast
    (letterCells_getElem_fin t).symm

/-- Cell `t` is cell `j` of piece `i`, and its refinement is the lift of that of the piece. -/
theorem letterCellRefs_spec (t : Fin (letterCells cs).length) :
    ∃ i j, ∃ hj : j < (cs i).length,
      (letterCellPairs cs)[t.1]'(letterCells_lt cs t) = (i, j) ∧
      (letterCells cs)[t] = (cs i)[j] ∧
      (letterCellRefs E hMs hA refs hfA hfB hfar t).faceA = (E i).f (refs i ⟨j, hj⟩).faceA ∧
      (letterCellRefs E hMs hA refs hfA hfB hfar t).faceB = (E i).f (refs i ⟨j, hj⟩).faceB ∧
      ∀ a b, (letterCellRefs E hMs hA refs hfA hfB hfar t).chord a b =
        (E i).f ((refs i ⟨j, hj⟩).chord a b) :=
  ⟨letterCellPiece t, (letterCellPlace t).1, (letterCellPlace t).2, rfl,
    letterCells_getElem_fin t, CellRefinement.letterCast_faceA _ _,
    CellRefinement.letterCast_faceB _ _, fun a b => CellRefinement.letterCast_chord _ _ a b⟩

/-- **Distinct cells have distinct faces.** In one piece this is the same fact in the source map,
since a lift keeps faces. In two pieces, lifted flags of different pieces are in different
faces. -/
theorem letterCells_faces
    (hdisjF : ∀ i i', i ≠ i' → ∀ x y, ¬ Us i x → ¬ Us i' y → ¬ A.SameFace ((E i).f x) ((E i').f y))
    (hsrc : ∀ i (j j' : Fin (cs i).length), j ≠ j' →
      ¬ (Ms i).SameFace (refs i j).faceA (refs i j').faceA ∧
      ¬ (Ms i).SameFace (refs i j).faceA (refs i j').faceB ∧
      ¬ (Ms i).SameFace (refs i j).faceB (refs i j').faceA ∧
      ¬ (Ms i).SameFace (refs i j).faceB (refs i j').faceB)
    (t t' : Fin (letterCells cs).length) (htt : t ≠ t') :
    let R := letterCellRefs E hMs hA refs hfA hfB hfar
    ¬ A.SameFace (R t).faceA (R t').faceA ∧ ¬ A.SameFace (R t).faceA (R t').faceB ∧
      ¬ A.SameFace (R t).faceB (R t').faceA ∧ ¬ A.SameFace (R t).faceB (R t').faceB := by
  intro R
  obtain ⟨i, j, hj, hp, -, hA1, hB1, -⟩ := letterCellRefs_spec E hMs hA refs hfA hfB hfar t
  obtain ⟨i', j', hj', hp', -, hA2, hB2, -⟩ := letterCellRefs_spec E hMs hA refs hfA hfB hfar t'
  simp only [R, hA1, hB1, hA2, hB2]
  by_cases hii : i = i'
  · subst hii
    have hjj : (⟨j, hj⟩ : Fin (cs i).length) ≠ ⟨j', hj'⟩ := fun h => htt
      (letterCells_eq_of_pair cs hp (by rw [hp', Fin.mk.inj h]))
    obtain ⟨h1, h2, h3, h4⟩ := hsrc i _ _ hjj
    rw [(E i).sameFace_iff (hMs i).1 hA.1 (hfA _ _) (hfA _ _),
      (E i).sameFace_iff (hMs i).1 hA.1 (hfA _ _) (hfB _ _),
      (E i).sameFace_iff (hMs i).1 hA.1 (hfB _ _) (hfA _ _),
      (E i).sameFace_iff (hMs i).1 hA.1 (hfB _ _) (hfB _ _)]
    exact ⟨h1, h2, h3, h4⟩
  · exact ⟨hdisjF i i' hii _ _ (hfA _ _) (hfA _ _), hdisjF i i' hii _ _ (hfA _ _) (hfB _ _),
      hdisjF i i' hii _ _ (hfB _ _) (hfA _ _), hdisjF i i' hii _ _ (hfB _ _) (hfB _ _)⟩

/-- **No cell face is the opening.** -/
theorem letterCells_open {fo : Fin A.F} (hopen : ∀ i x, ¬ Us i x → ¬ A.SameFace ((E i).f x) fo)
    (t : Fin (letterCells cs).length) :
    let R := letterCellRefs E hMs hA refs hfA hfB hfar
    ¬ A.SameFace (R t).faceA fo ∧ ¬ A.SameFace (R t).faceB fo := by
  intro R
  obtain ⟨i, j, hj, -, -, hA1, hB1, -⟩ := letterCellRefs_spec E hMs hA refs hfA hfB hfar t
  simp only [R, hA1, hB1]
  exact ⟨hopen i _ (hfA _ _), hopen i _ (hfB _ _)⟩

/-- **Edges of distinct cells are distinct.** -/
theorem letterCells_edisj
    (hsrc : ∀ i (j j' : Fin (cs i).length), j ≠ j' → ∀ e, e ∈ (cs i)[j].edges →
      e ∉ (cs i)[j'].edges)
    (hX : ∀ i i', i ≠ i' → ∀ c ∈ cs i, ∀ c' ∈ cs i', ∀ e ∈ c.edges, e ∉ c'.edges)
    (t t' : Fin (letterCells cs).length) (htt : t ≠ t') :
    ∀ e, e ∈ (letterCells cs)[t].edges → e ∉ (letterCells cs)[t'].edges := by
  obtain ⟨i, j, hj, hp, hc1⟩ := letterCells_pair_spec cs t
  obtain ⟨i', j', hj', hp', hc2⟩ := letterCells_pair_spec cs t'
  rw [hc1, hc2]
  by_cases hii : i = i'
  · subst hii
    have hjj : (⟨j, hj⟩ : Fin (cs i).length) ≠ ⟨j', hj'⟩ := fun h => htt
      (letterCells_eq_of_pair cs hp (by rw [hp', Fin.mk.inj h]))
    exact hsrc i _ _ hjj
  · exact hX i i' hii _ (List.getElem_mem _) _ (List.getElem_mem _)

include E hMs refs hfA in
/-- **Distinct cells share only nodes.** In one piece, a shared vertex is a node of the source
map, so a terminal of the cell, so the label of a flag of its first face, which lifts. -/
theorem letterCells_sh
    (hsrc_np : ∀ i, ∀ c ∈ cs i, ∀ v ∈ c.verts, (Ms i).IsNode v → v ∈ c.ports)
    (hsrc : ∀ i (j j' : Fin (cs i).length), j ≠ j' →
      ∀ v ∈ (cs i)[j].verts, v ∈ (cs i)[j'].verts → (Ms i).IsNode v)
    (hX : ∀ i i', i ≠ i' → ∀ c ∈ cs i, ∀ c' ∈ cs i', ∀ v ∈ c.verts, v ∈ c'.verts → A.IsNode v)
    (t t' : Fin (letterCells cs).length) (htt : t ≠ t') :
    ∀ v ∈ (letterCells cs)[t].verts, v ∈ (letterCells cs)[t'].verts → A.IsNode v := by
  obtain ⟨i, j, hj, hp, hc1⟩ := letterCells_pair_spec cs t
  obtain ⟨i', j', hj', hp', hc2⟩ := letterCells_pair_spec cs t'
  rw [hc1, hc2]
  by_cases hii : i = i'
  · subst hii
    have hjj : (⟨j, hj⟩ : Fin (cs i).length) ≠ ⟨j', hj'⟩ := fun h => htt
      (letterCells_eq_of_pair cs hp (by rw [hp', Fin.mk.inj h]))
    intro v hv hv'
    have hnode := hsrc i _ _ hjj v hv hv'
    have hport := hsrc_np i _ (List.getElem_mem hj) v hv hnode
    obtain ⟨z, hz, hlz⟩ := (refs i ⟨j, hj⟩).port_in_faceA v hport
    have hzU : ¬ Us i z := (E i).not_U_of_sameFace (hMs i).1 (hfA _ _) hz.symm
    exact ⟨(E i).f z, ((E i).lab z hzU).trans hlz⟩
  · exact hX i i' hii _ (List.getElem_mem _) _ (List.getElem_mem _)

end Refs

end

end MinorDecomp
