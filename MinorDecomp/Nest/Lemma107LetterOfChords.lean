module

public import MinorDecomp.Nest.Lemma107LetterPieceLift
public import MinorDecomp.Nest.Lemma107LetterCells
public import MinorDecomp.Nest.Lemma107LetterCut
import all MinorDecomp.Nest.Lemma107LetterCells
import MinorDecomp.Wram.FastArithHook

/-!
# The child sphere of a letter from its chords

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle into pieces. Piece `i` is the kept side of a chord `ch i` of a face of a sphere
`Ms i` (the refined annulus or a refined rectangle). Here we paste the pieces into a skeleton
(`LetterRingData.ofChords`). The cells of the child sphere are the cells of the sources whose two
faces lie on the kept side (`letterKeptCells`), moved through the two lifts
(`LetterRingData.chordCells`, `LetterRingData.chordRefs`).
-/

namespace MinorDecomp

@[expose] public section

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)

/-- The piece of a chord: the kept side of the cut. -/
noncomputable abbrev piece : NodeMap := M.splitSide ch.hM ch.hχ ch.C ch.isCycle ch.side

/-- A flag of the sealing face of the piece. -/
noncomputable abbrev bdry : Fin ch.piece.F :=
  M.toMap.splitBdryFlag ch.hM.1 ch.hχ ch.C ch.isCycle ch.side

/-- The lift of the kept side into the piece. -/
noncomputable abbrev lift : LetterLift M ch.piece (fun a => ¬ onChosenSide M.toMap ch.C ch.side a) :=
  letterSplitLift ch.hM ch.hχ ch.isCycle ch.side

theorem piece_valid : ch.piece.IsValid := (ch.piece_face 0).1

theorem piece_euler : ch.piece.eulerChar = 2 := (ch.piece_face 0).2.1

/-- A lifted flag is not on the sealing face. -/
theorem lift_not_bdry {a : Fin M.F} (ha : onChosenSide M.toMap ch.C ch.side a) :
    ¬ ch.piece.SameFace ch.bdry (ch.lift.f a) :=
  letterSplitLift_not_bdry ch.hM ch.hχ ch.isCycle ch.side ha

/-- Across the cut, `t2` of a lifted flag is on the sealing face. -/
theorem lift_t2_bdry {x : Fin M.F} (hx : onChosenSide M.toMap ch.C ch.side x)
    (hx2 : ¬ onChosenSide M.toMap ch.C ch.side (M.t2 x)) :
    ch.piece.SameFace ch.bdry (ch.piece.t2 (ch.lift.f x)) :=
  letterSplitLift_t2_bdry ch.hM ch.hχ ch.isCycle ch.side hx hx2

end LetterChord

/-- **The data of a cycle of chord pieces.** Piece `i` is the kept side of the chord `ch i` of the
face `f i` of the sphere `Ms i`, with the flag `g i` of its sealing face. The skeleton `B` and its
faces `fs`, and the facts on labels and nodes, are as in `LetterRingData`. The cells of source `i`
are `cs i`, with their refinements `refs i`. -/
structure LetterChordRing (k : ℕ) where
  B : NodeMap
  fs : Fin (k + 2) → Fin B.F
  Ms : Fin k → NodeMap
  f : (i : Fin k) → Fin (Ms i).F
  Ω : Fin k → List ℕ
  ch : (i : Fin k) → LetterChord (Ms i) (f i) (Ω i)
  g : (i : Fin k) → Fin (ch i).piece.F
  hB : B.IsValid
  hBχ : B.eulerChar = 2
  hfs_simple : ∀ i, B.IsSimpleFace (fs i)
  hfs_ne : ∀ i j, B.SameFace (fs i) (fs j) → i = j
  hfs_cover : ∀ z, ∃ i, B.SameFace (fs i) z
  hB_lab : ∀ z, ∃ v, B.lab z = some v
  hg_simple : ∀ i, (ch i).piece.IsSimpleFace (g i)
  hg_labs : ∀ i : Fin k, (ch i).piece.faceLabs (g i) = B.faceLabs (fs ⟨i.1 + 2, by omega⟩)
  hnodesB : ∀ (i : Fin k) v, B.IsNode v → (ch i).piece.IsNode v →
    some v ∈ B.faceLabs (fs ⟨i.1 + 2, by omega⟩)
  hnodesP : ∀ (i i' : Fin k) v, i ≠ i' → (ch i).piece.IsNode v → (ch i').piece.IsNode v →
    some v ∈ B.faceLabs (fs ⟨i.1 + 2, by omega⟩)
  hOT : ∀ a, B.SameFace (fs 0) a → ¬ B.SameFace (fs 1) (B.t2 a)
  hg_bdry : ∀ i, (ch i).piece.SameFace (g i) (ch i).bdry
  cs : (i : Fin k) → List Cell
  refs : (i : Fin k) → (t : Fin (cs i).length) → CellRefinement (Ms i) (cs i)[t]

namespace LetterChordRing

variable {k : ℕ} (X : LetterChordRing k)

/-- **The cycle paste of the chord pieces.** -/
noncomputable def toRing : LetterRingData k where
  B := X.B
  fs := X.fs
  P := fun i => (X.ch i).piece
  g := X.g
  hB := X.hB
  hBχ := X.hBχ
  hfs_simple := X.hfs_simple
  hfs_ne := X.hfs_ne
  hfs_cover := X.hfs_cover
  hB_lab := X.hB_lab
  hP := fun i => (X.ch i).piece_valid
  hPχ := fun i => (X.ch i).piece_euler
  hg_simple := X.hg_simple
  hg_labs := X.hg_labs
  hnodesB := X.hnodesB
  hnodesP := X.hnodesP
  hOT := X.hOT

end LetterChordRing

/-! ## The kept cells of a source -/

section Kept

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω) (cs : List Cell)
  (refs : ∀ t : Fin cs.length, CellRefinement M cs[t])

/-- The places of the cells of a source whose two faces lie on the kept side of the cut. -/
noncomputable def letterKeptIdx : List (Fin cs.length) :=
  open Classical in
  (List.finRange cs.length).filter fun t =>
    decide (onChosenSide M.toMap ch.C ch.side (refs t).faceA ∧
      onChosenSide M.toMap ch.C ch.side (refs t).faceB)

/-- The cells of a source whose two faces lie on the kept side of the cut. -/
noncomputable def letterKeptCells : List Cell := (letterKeptIdx ch cs refs).map fun t => cs[t]

theorem letterKeptCells_length :
    (letterKeptCells ch cs refs).length = (letterKeptIdx ch cs refs).length := by
  simp [letterKeptCells]

/-- The place in the source of kept cell `j`. -/
noncomputable def letterKeptAt (j : Fin (letterKeptCells ch cs refs).length) : Fin cs.length :=
  (letterKeptIdx ch cs refs)[j.1]'(by rw [← letterKeptCells_length]; exact j.2)

theorem letterKeptCells_getElem (j : Fin (letterKeptCells ch cs refs).length) :
    (letterKeptCells ch cs refs)[j] = cs[letterKeptAt ch cs refs j] :=
  List.getElem_map _

theorem letterKeptAt_side (j : Fin (letterKeptCells ch cs refs).length) :
    onChosenSide M.toMap ch.C ch.side (refs (letterKeptAt ch cs refs j)).faceA ∧
      onChosenSide M.toMap ch.C ch.side (refs (letterKeptAt ch cs refs j)).faceB := by
  classical
  have hmem : letterKeptAt ch cs refs j ∈ letterKeptIdx ch cs refs := List.getElem_mem _
  unfold letterKeptIdx at hmem
  simpa using (List.mem_filter.mp hmem).2

/-- A source cell with both faces on the kept side is a kept cell. -/
theorem letterKeptAt_surj (t : Fin cs.length)
    (ht : onChosenSide M.toMap ch.C ch.side (refs t).faceA ∧
      onChosenSide M.toMap ch.C ch.side (refs t).faceB) :
    ∃ j, letterKeptAt ch cs refs j = t := by
  classical
  have hmem : t ∈ letterKeptIdx ch cs refs := by
    unfold letterKeptIdx
    simpa using ht
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨j, by rw [letterKeptCells_length]; exact hj⟩, hjt⟩

/-- Kept cells at different places come from different places of the source. -/
theorem letterKeptAt_inj : Function.Injective (letterKeptAt ch cs refs) := by
  classical
  intro j j' h
  have hnd : (letterKeptIdx ch cs refs).Nodup := (List.nodup_finRange _).filter _
  have h' := (List.Nodup.getElem_inj_iff hnd).mp h
  exact Fin.ext h'

/-- The refinement of kept cell `j`: that of its place in the source. -/
noncomputable def letterKeptRefs (j : Fin (letterKeptCells ch cs refs).length) :
    CellRefinement M (letterKeptCells ch cs refs)[j] :=
  (refs (letterKeptAt ch cs refs j)).letterCast (letterKeptCells_getElem ch cs refs j).symm

theorem letterKeptRefs_faceA (j : Fin (letterKeptCells ch cs refs).length) :
    (letterKeptRefs ch cs refs j).faceA = (refs (letterKeptAt ch cs refs j)).faceA :=
  CellRefinement.letterCast_faceA _ _

theorem letterKeptRefs_faceB (j : Fin (letterKeptCells ch cs refs).length) :
    (letterKeptRefs ch cs refs j).faceB = (refs (letterKeptAt ch cs refs j)).faceB :=
  CellRefinement.letterCast_faceB _ _

theorem letterKeptRefs_side (j : Fin (letterKeptCells ch cs refs).length) :
    onChosenSide M.toMap ch.C ch.side (letterKeptRefs ch cs refs j).faceA ∧
      onChosenSide M.toMap ch.C ch.side (letterKeptRefs ch cs refs j).faceB := by
  rw [letterKeptRefs_faceA, letterKeptRefs_faceB]
  exact letterKeptAt_side ch cs refs j

end Kept

namespace LetterChordRing

/-! ## The cells of the child sphere -/

variable {k : ℕ} (X : LetterChordRing k)

/-- The kept cells of source `i`. -/
noncomputable abbrev keptCells (i : Fin k) : List Cell := letterKeptCells (X.ch i) (X.cs i) (X.refs i)

/-- The lift of the kept side of source `i` into the child sphere, through piece `i`. -/
noncomputable abbrev lift (i : Fin k) :
    LetterLift (X.Ms i) X.toRing.fin.A (fun a => (¬ onChosenSide (X.Ms i).toMap (X.ch i).C
      (X.ch i).side a) ∨ (X.ch i).piece.SameFace (X.g i) ((X.ch i).lift.f a)) :=
  X.toRing.lpc (Ms := X.Ms) (fun i => (X.ch i).lift) i

/-- A flag on the kept side is lifted into the child sphere. -/
theorem kept_ok (i : Fin k) {x : Fin (X.Ms i).F}
    (hx : onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side x) :
    ¬ ((¬ onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side x) ∨
      (X.ch i).piece.SameFace (X.g i) ((X.ch i).lift.f x)) := by
  rintro (h | h)
  · exact h hx
  · exact (X.ch i).lift_not_bdry hx (((X.hg_bdry i).symm).trans h)

/-- The far side holds for every lifted flag. -/
theorem lift_farSide (i : Fin k) (x : Fin (X.Ms i).F)
    (hx : ¬ ((¬ onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side x) ∨
      (X.ch i).piece.SameFace (X.g i) ((X.ch i).lift.f x))) :
    (X.lift i).FarSide x :=
  X.toRing.lpc_farSide (Ms := X.Ms) (fun i => (X.ch i).lift)
    (fun i _ hx hx2 => (X.hg_bdry i).trans ((X.ch i).lift_t2_bdry (not_not.mp hx) hx2)) i x hx

/-- **The cells of the child sphere**: the kept cells of all sources. -/
noncomputable abbrev cells : List Cell := letterCells X.keptCells

/-- The refinements of the cells of the child sphere: those of the sources, lifted. -/
noncomputable def cellRefs (t : Fin X.cells.length) :
    CellRefinement X.toRing.fin.A X.cells[t] :=
  letterCellRefs (A := X.toRing.fin.A) (Ms := X.Ms) (cs := X.keptCells) X.lift
    (fun i => (X.ch i).hM) X.toRing.fin.valid
    (fun i => letterKeptRefs (X.ch i) (X.cs i) (X.refs i))
    (fun i j => X.kept_ok i (letterKeptRefs_side (X.ch i) (X.cs i) (X.refs i) j).1)
    (fun i j => X.kept_ok i (letterKeptRefs_side (X.ch i) (X.cs i) (X.refs i) j).2)
    (fun i x hx => X.lift_farSide i x hx) t

end LetterChordRing

end

end MinorDecomp
