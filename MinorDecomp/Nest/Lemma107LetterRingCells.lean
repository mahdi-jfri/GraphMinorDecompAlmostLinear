module

public import MinorDecomp.Nest.Lemma107LetterWalk
public import MinorDecomp.Nest.Lemma107LetterHost
import all MinorDecomp.Nest.Lemma107LetterOfChords
import MinorDecomp.Wram.FastArithHook

/-!
# The cell conditions of the child sphere of a cycle of chord pieces

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws the graph in the child
sphere through cells. For a letter, the cells of the child sphere are the cells of the sources that
the cuts keep (`LetterChordRing.cells`). Here we show that they meet the conditions of a traced
sphere (`cell_faces`, `cell_open`, `cell_chords`, `cell_edisj`, `cell_sh`, `cell_np`), given these
conditions in each source and a few facts on how two sources meet.

The only delicate one is `cells_chords`. A kept cell with three terminals may have a chord on the
cut, when the cut runs along a side of its triangle and the triangle is on the kept side. Then the
other side of the chord is not lifted, and the chord meets the cut of the chord along two
consecutive nodes (`LetterChord.kept_chord`). So two chords of different pieces can only share an
edge when two consecutive nodes of one chord are also consecutive nodes of the other.
-/

namespace MinorDecomp

@[expose] public section

/-- A label of a flag of a face is among the labels of the face. -/
theorem letterMem_faceLabs {M : NodeMap} (hM : M.IsValid) {x z : Fin M.F} {v : ℕ}
    (h : M.SameFace x z) (hl : M.lab z = some v) : some v ∈ M.faceLabs x := by
  obtain ⟨m, hm, bb, rfl⟩ := exists_letterFaceFlag hM.1 h
  cases bb
  · refine List.mem_map.mpr ⟨M.faceStep^[m] x, ?_, hl⟩
    unfold Map.faceFlags
    exact List.mem_ofFn.mpr ⟨⟨m, hm⟩, rfl⟩
  · have hpos : 0 < M.faceLength x := hM.1.faceLength_pos x
    have hstep : M.t1 (M.t0 (M.faceStep^[m] x)) = M.faceStep^[(m + 1) % M.faceLength x] x := by
      change M.faceStep (M.faceStep^[m] x) = _
      rw [← Function.iterate_succ_apply' M.faceStep m x, M.toMap.faceStep_iterate_mod_faceLength]
    have hlt1 : M.lab (M.faceStep^[(m + 1) % M.faceLength x] x) = some v := by
      rw [← hstep, (hM.2.1 _).1]; exact hl
    refine List.mem_map.mpr ⟨M.faceStep^[(m + 1) % M.faceLength x] x, ?_, hlt1⟩
    unfold Map.faceFlags
    exact List.mem_ofFn.mpr ⟨⟨(m + 1) % M.faceLength x, Nat.mod_lt _ hpos⟩, rfl⟩

/-- A label of a face labels a flag of the face. -/
theorem letterFlag_of_mem_faceLabs {M : NodeMap} {x : Fin M.F} {v : ℕ}
    (h : some v ∈ M.faceLabs x) : ∃ z, M.SameFace x z ∧ M.lab z = some v := by
  obtain ⟨z, hz, hl⟩ := List.mem_map.mp h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  exact ⟨_, M.toMap.sameFace_faceStep_iterate x i.1, hl⟩

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)
  {cs : List Cell} (refs : ∀ t : Fin cs.length, CellRefinement M cs[t])

/-- The two terminals `a` and `b` are consecutive nodes of the chord, in either order. -/
def IsStep (a b : ℕ) : Prop :=
  ∃ k, ∃ hk : k + 1 < ch.nds.length,
    (a = ch.nds[k] ∧ b = ch.nds[k + 1]) ∨ (a = ch.nds[k + 1] ∧ b = ch.nds[k])

theorem IsStep.symm {a b : ℕ} (h : ch.IsStep a b) : ch.IsStep b a := by
  obtain ⟨k, hk, h | h⟩ := h
  · exact ⟨k, hk, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨k, hk, Or.inl ⟨h.2, h.1⟩⟩

/-- **The chord of a kept cell.** Let the chord `ch` run on the cells of a source, whose chords
lie on distinct edges and miss `f` on both sides. Take a chord `x` of a kept cell. Then `t2 x` is on
the kept side, or the ends of `x` are two consecutive nodes of the chord. Indeed `x` is kept, and
if it is off the cut, so is `t2 x` (`t2_side`). Otherwise `x` shares an edge with a flag of the
cut. This flag is not on `f`, so it is a flag of the chord, a chord of a cell. That cell is the cell
of `x`, since chords of distinct cells are on distinct edges. So the two flags join the same two
terminals. -/
theorem kept_chord (hon : ch.OnCells refs)
    (hdisj : ∀ i j : Fin cs.length, i ≠ j → ∀ a ∈ cs[i].ports, ∀ b ∈ cs[i].ports, a ≠ b →
      ∀ a' ∈ cs[j].ports, ∀ b' ∈ cs[j].ports, a' ≠ b' →
        ¬ M.SameEdge ((refs i).chord a b) ((refs j).chord a' b'))
    (hoff : ∀ t : Fin cs.length, ∀ a ∈ cs[t].ports, ∀ b ∈ cs[t].ports, a ≠ b →
      ¬ M.SameFace f ((refs t).chord a b) ∧ ¬ M.SameFace f (M.t2 ((refs t).chord a b)))
    {t : Fin cs.length} (ht : ch.KeptCell refs t) {a b : ℕ} (ha : a ∈ cs[t].ports)
    (hb : b ∈ cs[t].ports) (hab : a ≠ b) :
    onChosenSide M.toMap ch.C ch.side (M.t2 ((refs t).chord a b)) ∨ ch.IsStep a b := by
  have hx : onChosenSide M.toMap ch.C ch.side ((refs t).chord a b) :=
    ch.kept_of_sameFace ht.1 ((refs t).chord_sameFace_faceA a ha b hb hab)
  by_cases hΦ : ∀ c ∈ ch.Φ, ¬ M.SameEdge c ((refs t).chord a b)
  · exact Or.inl (ch.t2_side hx
      (ch.not_onCycle (hoff t a ha b hb hab).1 (hoff t a ha b hb hab).2 hΦ))
  · push Not at hΦ
    obtain ⟨c, hc, hce⟩ := hΦ
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨t', a', ha', b', hb', hab', hck⟩ := hon ⟨k, hk⟩
    have hck' : ch.Φ[k] = (refs t').chord a' b' := hck
    rw [hck'] at hce
    have htt : t' = t := by
      by_contra hne
      exact hdisj t' t hne a' ha' b' hb' hab' a ha b hb hab hce
    subst htt
    have hl := ch.hlab ⟨k, hk⟩
    have hl' := (refs t').chord_lab a' ha' b' hb' hab'
    simp only [Fin.getElem_fin] at hl
    rw [hck'] at hl
    have ha'k : a' = ch.nds[k]'(by have := ch.hlen; wr_omega) :=
      Option.some.inj (hl'.1.symm.trans hl.1)
    have hb'k : b' = ch.nds[k + 1]'(by have := ch.hlen; wr_omega) :=
      Option.some.inj (hl'.2.symm.trans hl.2)
    refine Or.inr ⟨k, by have := ch.hlen; wr_omega, ?_⟩
    rcases ((refs t').chord_sameEdge_iff a' ha' b' hb' hab' a ha b hb hab).mp hce with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1 ▸ ha'k, h2 ▸ hb'k⟩
    · exact Or.inr ⟨h2 ▸ hb'k, h1 ▸ ha'k⟩

end LetterChord

namespace LetterChordRing

variable {k : ℕ} (X : LetterChordRing k)

/-! ## The cells of the child sphere are the kept cells -/

/-- A kept cell of source `i` is a cell of source `i` kept by its cut. -/
theorem mem_keptCells {i : Fin k} {c : Cell} :
    c ∈ X.keptCells i ↔ ∃ t, (X.ch i).KeptCell (X.refs i) t ∧ c = (X.cs i)[t] := by
  constructor
  · intro hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨letterKeptAt (X.ch i) (X.cs i) (X.refs i) ⟨j, hj⟩,
      letterKeptAt_side (X.ch i) (X.cs i) (X.refs i) ⟨j, hj⟩,
      letterKeptCells_getElem (X.ch i) (X.cs i) (X.refs i) ⟨j, hj⟩⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨j, rfl⟩ := letterKeptAt_surj (X.ch i) (X.cs i) (X.refs i) t ht
    rw [← letterKeptCells_getElem (X.ch i) (X.cs i) (X.refs i) j]
    exact List.getElem_mem _

/-- **The cells of the child sphere** are the cells of the sources kept by their cuts. -/
theorem mem_cells {c : Cell} :
    c ∈ X.cells ↔ ∃ i t, (X.ch i).KeptCell (X.refs i) t ∧ c = (X.cs i)[t] := by
  rw [cells, mem_letterCells]
  simp only [X.mem_keptCells]

/-- A kept cell of a source is a cell of the child sphere. -/
theorem kept_mem_cells {i : Fin k} {t : Fin (X.cs i).length}
    (ht : (X.ch i).KeptCell (X.refs i) t) : (X.cs i)[t] ∈ X.cells :=
  X.mem_cells.mpr ⟨i, t, ht, rfl⟩

/-- A property of all cells of the sources holds for all cells of the child sphere. -/
theorem cells_forall {P : Cell → Prop} (h : ∀ i, ∀ c ∈ X.cs i, P c) : ∀ c ∈ X.cells, P c := by
  intro c hc
  obtain ⟨i, t, -, rfl⟩ := X.mem_cells.mp hc
  exact h i _ (List.getElem_mem _)

/-- Cell `t` of the child sphere is a kept cell `j` of a source `i`, and its refinement is the
lift of that of `j`. -/
theorem cellRefs_spec (t : Fin X.cells.length) :
    ∃ i, ∃ j : Fin (letterKeptCells (X.ch i) (X.cs i) (X.refs i)).length,
      (letterCellPairs X.keptCells)[t.1]'(letterCells_lt X.keptCells t) = (i, j.1) ∧
      (X.ch i).KeptCell (X.refs i) (letterKeptAt (X.ch i) (X.cs i) (X.refs i) j) ∧
      X.cells[t] = (X.cs i)[letterKeptAt (X.ch i) (X.cs i) (X.refs i) j] ∧
      (X.cellRefs t).faceA =
        (X.lift i).f (X.refs i (letterKeptAt (X.ch i) (X.cs i) (X.refs i) j)).faceA ∧
      (X.cellRefs t).faceB =
        (X.lift i).f (X.refs i (letterKeptAt (X.ch i) (X.cs i) (X.refs i) j)).faceB ∧
      ∀ a b, (X.cellRefs t).chord a b =
        (X.lift i).f ((X.refs i (letterKeptAt (X.ch i) (X.cs i) (X.refs i) j)).chord a b) := by
  obtain ⟨i, j, hj, hp, hc, hA, hB, hC⟩ := letterCellRefs_spec X.lift
    (fun i => (X.ch i).hM) X.toRing.fin.valid
    (fun i => letterKeptRefs (X.ch i) (X.cs i) (X.refs i))
    (fun i j => X.kept_ok i (letterKeptRefs_side (X.ch i) (X.cs i) (X.refs i) j).1)
    (fun i j => X.kept_ok i (letterKeptRefs_side (X.ch i) (X.cs i) (X.refs i) j).2)
    (fun i x hx => X.lift_farSide i x hx) t
  refine ⟨i, ⟨j, hj⟩, hp, letterKeptAt_side _ _ _ _,
    hc.trans (letterKeptCells_getElem _ _ _ ⟨j, hj⟩), ?_, ?_, fun a b => ?_⟩
  · unfold cellRefs; rw [hA, letterKeptRefs_faceA]
  · unfold cellRefs; rw [hB, letterKeptRefs_faceB]
  · unfold cellRefs; rw [hC, letterKeptRefs, CellRefinement.letterCast_chord]

/-- Two cells of the child sphere from the same kept cell of a source are the same. -/
theorem cells_eq_of_kept {t t' : Fin X.cells.length} {i : Fin k}
    {j j' : Fin (letterKeptCells (X.ch i) (X.cs i) (X.refs i)).length}
    (hp : (letterCellPairs X.keptCells)[t.1]'(letterCells_lt X.keptCells t) = (i, j.1))
    (hp' : (letterCellPairs X.keptCells)[t'.1]'(letterCells_lt X.keptCells t') = (i, j'.1))
    (h : letterKeptAt (X.ch i) (X.cs i) (X.refs i) j =
      letterKeptAt (X.ch i) (X.cs i) (X.refs i) j') :
    t = t' := by
  have hjj := letterKeptAt_inj _ _ _ h
  subst hjj
  exact letterCells_eq_of_pair X.keptCells hp hp'

/-- A flag of a kept cell's face is lifted. -/
theorem kept_U {i : Fin k} {t : Fin (X.cs i).length} (ht : (X.ch i).KeptCell (X.refs i) t)
    {z : Fin (X.Ms i).F} (hz : (X.Ms i).SameFace z (X.refs i t).faceA) :
    ¬ ((¬ onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side z) ∨
      (X.ch i).piece.SameFace (X.g i) ((X.ch i).lift.f z)) :=
  X.kept_ok i ((X.ch i).kept_of_sameFace ht.1 hz)

/-! ## The nodes of the child sphere -/

/-- A node of the skeleton is a node of a piece. It labels a flag of a quadrilateral, or of the
opening or the outside. In the second case, the flag across its edge is in a quadrilateral, since
the opening and the outside are simple and do not touch. -/
theorem B_node_piece {v : ℕ} (hv : X.B.IsNode v) : ∃ i, (X.ch i).piece.IsNode v := by
  obtain ⟨z, hlz⟩ := hv
  obtain ⟨j, hj⟩ := X.hfs_cover z
  have hq : ∀ (l : Fin (k + 2)) (w : Fin X.B.F), 2 ≤ l.1 → X.B.SameFace (X.fs l) w →
      X.B.lab w = some v → ∃ i, (X.ch i).piece.IsNode v := fun l w hl2 hlw hlab => by
    let i : Fin k := ⟨l.1 - 2, by wr_omega⟩
    have hl_eq : l = ⟨i.1 + 2, by wr_omega⟩ := Fin.ext (by simp [i]; wr_omega)
    have hmem : some v ∈ X.B.faceLabs (X.fs ⟨i.1 + 2, by wr_omega⟩) :=
      letterMem_faceLabs X.hB (hl_eq ▸ hlw) hlab
    rw [← X.hg_labs i] at hmem
    obtain ⟨u, -, hlu⟩ := letterFlag_of_mem_faceLabs hmem
    exact ⟨i, u, hlu⟩
  by_cases hj2 : 2 ≤ j.1
  · exact hq j z hj2 hj hlz
  · have hlt2 : X.B.lab (X.B.t2 z) = some v := (X.hB.2.1 z).2.trans hlz
    obtain ⟨l, hl⟩ := X.hfs_cover (X.B.t2 z)
    have hl2 : 2 ≤ l.1 := by
      have h01 : ∀ m : Fin (k + 2), ¬ 2 ≤ m.1 → m = 0 ∨ m = 1 := fun m hm => by
        rcases Nat.lt_or_ge m.1 1 with h | h
        · exact Or.inl (Fin.ext (by rw [Fin.val_zero]; wr_omega))
        · exact Or.inr (Fin.ext (by
            change m.1 = 1 % (k + 2); rw [Nat.mod_eq_of_lt (by wr_omega)]; wr_omega))
      by_contra hnot
      rcases h01 j hj2 with rfl | rfl <;> rcases h01 l hnot with rfl | rfl
      · exact (X.hfs_simple 0).1 z hj hl
      · exact X.hOT z hj hl
      · exact X.hOT (X.B.t2 z) hl (by rw [X.hB.1.t2_t2]; exact hj)
      · exact (X.hfs_simple 1).1 z hj hl
    exact hq l (X.B.t2 z) hl2 hl hlt2

/-- **The nodes of the child sphere** are the nodes of the pieces. -/
theorem node_iff {v : ℕ} : X.toRing.fin.A.IsNode v ↔ ∃ i, (X.ch i).piece.IsNode v := by
  constructor
  · intro hv
    rcases (X.toRing.fin.nodes v).mp hv with hB | ⟨i, -, hp⟩
    · exact X.B_node_piece hB
    · exact ⟨i, hp⟩
  · rintro ⟨i, hi⟩
    exact (X.toRing.fin.nodes v).mpr (Or.inr ⟨i, i.2, hi⟩)

/-- A node of the child sphere is a node of a source. -/
theorem node_src {v : ℕ} (hv : X.toRing.fin.A.IsNode v) : ∃ i, (X.Ms i).IsNode v := by
  obtain ⟨i, hi⟩ := X.node_iff.mp hv
  exact ⟨i, (X.ch i).node_of_piece hi⟩

/-- A terminal of a cell of the child sphere is a node of the child sphere: it labels a flag of the
face `faceA` of the cell in its source, and that flag is lifted. -/
theorem port_node {c : Cell} (hc : c ∈ X.cells) {v : ℕ} (hv : v ∈ c.ports) :
    X.toRing.fin.A.IsNode v := by
  obtain ⟨i, t, ht, rfl⟩ := X.mem_cells.mp hc
  obtain ⟨z, hz, hlz⟩ := (X.refs i t).port_in_faceA v hv
  exact ⟨(X.lift i).f z, ((X.lift i).lab z (X.kept_U ht hz)).trans hlz⟩

/-! ## The cell conditions -/

/-- **Distinct cells have distinct faces**, given this in each source. -/
theorem cells_faces
    (hsrc : ∀ i (j j' : Fin (X.cs i).length), j ≠ j' →
      ¬ (X.Ms i).SameFace (X.refs i j).faceA (X.refs i j').faceA ∧
      ¬ (X.Ms i).SameFace (X.refs i j).faceA (X.refs i j').faceB ∧
      ¬ (X.Ms i).SameFace (X.refs i j).faceB (X.refs i j').faceA ∧
      ¬ (X.Ms i).SameFace (X.refs i j).faceB (X.refs i j').faceB)
    (t t' : Fin X.cells.length) (htt : t ≠ t') :
    ¬ X.toRing.fin.A.SameFace (X.cellRefs t).faceA (X.cellRefs t').faceA ∧
    ¬ X.toRing.fin.A.SameFace (X.cellRefs t).faceA (X.cellRefs t').faceB ∧
    ¬ X.toRing.fin.A.SameFace (X.cellRefs t).faceB (X.cellRefs t').faceA ∧
    ¬ X.toRing.fin.A.SameFace (X.cellRefs t).faceB (X.cellRefs t').faceB := by
  unfold cellRefs
  refine letterCells_faces X.lift (fun i => (X.ch i).hM) X.toRing.fin.valid
    (fun i => letterKeptRefs (X.ch i) (X.cs i) (X.refs i)) _ _ _
    (fun i i' hii x y hx hy => X.toRing.lpc_disjF (fun i => (X.ch i).lift) i i' hii x y hx hy)
    (fun i j j' hjj => ?_) t t' htt
  rw [letterKeptRefs_faceA, letterKeptRefs_faceA, letterKeptRefs_faceB, letterKeptRefs_faceB]
  exact hsrc i _ _ fun h => hjj (letterKeptAt_inj _ _ _ h)

/-- **No cell face is the opening**: every lifted flag is off the opening. -/
theorem cells_open (t : Fin X.cells.length) :
    ¬ X.toRing.fin.A.SameFace (X.cellRefs t).faceA X.toRing.fo ∧
    ¬ X.toRing.fin.A.SameFace (X.cellRefs t).faceB X.toRing.fo := by
  unfold cellRefs
  exact letterCells_open X.lift (fun i => (X.ch i).hM) X.toRing.fin.valid
    (fun i => letterKeptRefs (X.ch i) (X.cs i) (X.refs i)) _ _ _
    (fun i x hx => X.toRing.lpc_open (fun i => (X.ch i).lift) i x hx) t

/-- **Edges of distinct cells are distinct**, given this in each source and for kept cells of
two pieces. -/
theorem cells_edisj
    (hsrc : ∀ i (j j' : Fin (X.cs i).length), j ≠ j' →
      ∀ e, e ∈ (X.cs i)[j].edges → e ∉ (X.cs i)[j'].edges)
    (hX : ∀ i i', i ≠ i' → ∀ (j : Fin (X.cs i).length) (j' : Fin (X.cs i').length),
      (X.ch i).KeptCell (X.refs i) j → (X.ch i').KeptCell (X.refs i') j' →
      ∀ e ∈ (X.cs i)[j].edges, e ∉ (X.cs i')[j'].edges)
    (t t' : Fin X.cells.length) (htt : t ≠ t') :
    ∀ e, e ∈ X.cells[t].edges → e ∉ X.cells[t'].edges := by
  refine letterCells_edisj (fun i j j' hjj e he => ?_) (fun i i' hii c hc c' hc' => ?_) t t' htt
  · rw [letterKeptCells_getElem] at he ⊢
    exact hsrc i _ _ (fun h => hjj (letterKeptAt_inj _ _ _ h)) e he
  · obtain ⟨j, hj, rfl⟩ := X.mem_keptCells.mp hc
    obtain ⟨j', hj', rfl⟩ := X.mem_keptCells.mp hc'
    exact hX i i' hii j j' hj hj'

/-- **Distinct cells share only nodes**, given this in each source and for kept cells of two
pieces. -/
theorem cells_sh
    (hnp : ∀ i, ∀ c ∈ X.cs i, ∀ v ∈ c.verts, (X.Ms i).IsNode v → v ∈ c.ports)
    (hsrc : ∀ i (j j' : Fin (X.cs i).length), j ≠ j' →
      ∀ v ∈ (X.cs i)[j].verts, v ∈ (X.cs i)[j'].verts → (X.Ms i).IsNode v)
    (hX : ∀ i i', i ≠ i' → ∀ (j : Fin (X.cs i).length) (j' : Fin (X.cs i').length),
      (X.ch i).KeptCell (X.refs i) j → (X.ch i').KeptCell (X.refs i') j' →
      ∀ v ∈ (X.cs i)[j].verts, v ∈ (X.cs i')[j'].verts → X.toRing.fin.A.IsNode v)
    (t t' : Fin X.cells.length) (htt : t ≠ t') :
    ∀ v ∈ X.cells[t].verts, v ∈ X.cells[t'].verts → X.toRing.fin.A.IsNode v := by
  refine letterCells_sh X.lift (fun i => (X.ch i).hM)
    (fun i => letterKeptRefs (X.ch i) (X.cs i) (X.refs i))
    (fun i j => X.kept_ok i (letterKeptRefs_side (X.ch i) (X.cs i) (X.refs i) j).1)
    (fun i c hc => ?_) (fun i j j' hjj v hv hv' => ?_) (fun i i' hii c hc c' hc' => ?_) t t' htt
  · obtain ⟨j, -, rfl⟩ := X.mem_keptCells.mp hc
    exact hnp i _ (List.getElem_mem _)
  · rw [letterKeptCells_getElem] at hv hv'
    exact hsrc i _ _ (fun h => hjj (letterKeptAt_inj _ _ _ h)) v hv hv'
  · obtain ⟨j, hj, rfl⟩ := X.mem_keptCells.mp hc
    obtain ⟨j', hj', rfl⟩ := X.mem_keptCells.mp hc'
    exact hX i i' hii j j' hj hj'

/-- **A node of the child sphere in a cell is a terminal**, given this in each source, when a node
of the child sphere in a kept cell is a node of its source. -/
theorem cells_np
    (hnp : ∀ i, ∀ c ∈ X.cs i, ∀ v ∈ c.verts, (X.Ms i).IsNode v → v ∈ c.ports)
    (hnode : ∀ i (j : Fin (X.cs i).length), (X.ch i).KeptCell (X.refs i) j →
      ∀ v ∈ (X.cs i)[j].verts, X.toRing.fin.A.IsNode v → (X.Ms i).IsNode v) :
    ∀ c ∈ X.cells, ∀ v ∈ c.verts, X.toRing.fin.A.IsNode v → v ∈ c.ports := by
  intro c hc v hv hA
  obtain ⟨i, t, ht, rfl⟩ := X.mem_cells.mp hc
  exact hnp i _ (List.getElem_mem _) v hv (hnode i t ht v hv hA)

/-- **Chords of distinct cells are on distinct edges.** In one piece, a lift keeps edges. In two
pieces, the two flags of an edge on one side are lifted flags of their piece, and lifted flags of
different pieces are in different faces. So the chords can only meet across: the chord of one
cell is `t2` of the chord of the other. Then neither `t2` side is lifted, so both chords join two
consecutive nodes of their chord (`LetterChord.kept_chord`), and they join the same two terminals.
This is ruled out by `hpair`. -/
theorem cells_chords
    (hon : ∀ i, (X.ch i).OnCells (X.refs i))
    (hsrc : ∀ i (j j' : Fin (X.cs i).length), j ≠ j' →
      ∀ a ∈ (X.cs i)[j].ports, ∀ b ∈ (X.cs i)[j].ports, a ≠ b →
      ∀ a' ∈ (X.cs i)[j'].ports, ∀ b' ∈ (X.cs i)[j'].ports, a' ≠ b' →
        ¬ (X.Ms i).SameEdge ((X.refs i j).chord a b) ((X.refs i j').chord a' b'))
    (hoff : ∀ i (j : Fin (X.cs i).length), ∀ a ∈ (X.cs i)[j].ports, ∀ b ∈ (X.cs i)[j].ports,
      a ≠ b → ¬ (X.Ms i).SameFace (X.f i) ((X.refs i j).chord a b) ∧
        ¬ (X.Ms i).SameFace (X.f i) ((X.Ms i).t2 ((X.refs i j).chord a b)))
    (hpair : ∀ i i', i ≠ i' → ∀ a b, (X.ch i).IsStep a b → ¬ (X.ch i').IsStep a b)
    (t t' : Fin X.cells.length) (htt : t ≠ t') :
    ∀ a ∈ X.cells[t].ports, ∀ b ∈ X.cells[t].ports, a ≠ b →
    ∀ a' ∈ X.cells[t'].ports, ∀ b' ∈ X.cells[t'].ports, a' ≠ b' →
      ¬ X.toRing.fin.A.SameEdge ((X.cellRefs t).chord a b) ((X.cellRefs t').chord a' b') := by
  intro a ha b hb hab a' ha' b' hb' hab'
  obtain ⟨i, j, hp, hkj, hc, -, -, hC⟩ := X.cellRefs_spec t
  obtain ⟨i', j', hp', hkj', hc', -, -, hC'⟩ := X.cellRefs_spec t'
  rw [hC, hC']
  rw [hc] at ha hb
  rw [hc'] at ha' hb'
  have hA := X.toRing.fin.valid
  have hU := X.kept_U hkj ((X.refs i _).chord_sameFace_faceA a ha b hb hab)
  have hU' := X.kept_U hkj' ((X.refs i' _).chord_sameFace_faceA a' ha' b' hb' hab')
  by_cases hii : i = i'
  · subst hii
    have hJJ : letterKeptAt (X.ch i) (X.cs i) (X.refs i) j ≠
        letterKeptAt (X.ch i) (X.cs i) (X.refs i) j' := fun h => htt (X.cells_eq_of_kept hp hp' h)
    rw [(X.lift i).sameEdge_iff (X.ch i).hM.1 hA.1 hU hU' (X.lift_farSide i _ hU)]
    exact hsrc i _ _ hJJ a ha b hb hab a' ha' b' hb' hab'
  · intro hse
    wr_set x := (X.refs i (letterKeptAt (X.ch i) (X.cs i) (X.refs i) j)).chord a b with hx
    wr_set x' := (X.refs i' (letterKeptAt (X.ch i') (X.cs i') (X.refs i') j')).chord a' b' with hx'
    -- Lifted flags of different pieces differ.
    have hne : ∀ w w', ¬ ((¬ onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side w) ∨
        (X.ch i).piece.SameFace (X.g i) ((X.ch i).lift.f w)) →
        ¬ ((¬ onChosenSide (X.Ms i').toMap (X.ch i').C (X.ch i').side w') ∨
        (X.ch i').piece.SameFace (X.g i') ((X.ch i').lift.f w')) →
        (X.lift i).f w ≠ (X.lift i').f w' := fun w w' hw hw' h =>
      X.toRing.lpc_disjF (fun i => (X.ch i).lift) i i' hii w w' hw hw'
        (h ▸ X.toRing.fin.A.toMap.sameFace_refl _)
    have hT := (X.ch i).kept_chord (X.refs i) (hon i) (hsrc i) (hoff i) hkj ha hb hab
    have hT' := (X.ch i').kept_chord (X.refs i') (hon i') (hsrc i') (hoff i') hkj' ha' hb' hab'
    have hl := (X.refs i _).chord_lab a ha b hb hab
    have hl' := (X.refs i' _).chord_lab a' ha' b' hb' hab'
    have hlx : X.toRing.fin.A.lab ((X.lift i).f x) = some a := ((X.lift i).lab x hU).trans hl.1
    have hlx0 : X.toRing.fin.A.lab (X.toRing.fin.A.t0 ((X.lift i).f x)) = some b := by
      rw [(X.lift i).t0 x hU]
      exact ((X.lift i).lab _ ((X.lift i).U_t0 x hU)).trans hl.2
    have hlx' : X.toRing.fin.A.lab ((X.lift i').f x') = some a' :=
      ((X.lift i').lab x' hU').trans hl'.1
    have hlx0' : X.toRing.fin.A.lab (X.toRing.fin.A.t0 ((X.lift i').f x')) = some b' := by
      rw [(X.lift i').t0 x' hU']
      exact ((X.lift i').lab _ ((X.lift i').U_t0 x' hU')).trans hl'.2
    have hlab2 : ∀ w, X.toRing.fin.A.lab (X.toRing.fin.A.t2 w) = X.toRing.fin.A.lab w :=
      fun w => (hA.2.1 w).2
    rcases (X.toRing.fin.A.toMap.sameEdge_iff hA.1).mp hse with h | h | h | h
    · exact hne x x' hU hU' h.symm
    · rw [(X.lift i).t0 x hU] at h
      exact hne _ x' ((X.lift i).U_t0 x hU) hU' h.symm
    · -- `f x' = t2 (f x)`.
      rcases hT with hk | hstep
      · have hU2 := X.kept_ok i hk
        rw [(X.lift i).t2 x hU hU2] at h
        exact hne _ x' hU2 hU' h.symm
      rcases hT' with hk' | hstep'
      · have hU2' := X.kept_ok i' hk'
        have h2 := congrArg X.toRing.fin.A.t2 h
        rw [hA.1.t2_t2, (X.lift i').t2 x' hU' hU2'] at h2
        exact hne x _ hU hU2' h2.symm
      · have ha' : a' = a := by
          have := hlx'; rw [h, hlab2, hlx] at this; exact (Option.some.inj this).symm
        have hb' : b' = b := by
          have := hlx0'; rw [h, hA.1.t0_t2, hlab2, hlx0] at this; exact (Option.some.inj this).symm
        subst ha' hb'
        exact hpair i i' hii a' b' hstep hstep'
    · -- `f x' = t0 (t2 (f x))`.
      rcases hT with hk | hstep
      · have hU2 := X.kept_ok i hk
        rw [(X.lift i).t2 x hU hU2, (X.lift i).t0 _ hU2] at h
        exact hne _ x' ((X.lift i).U_t0 _ hU2) hU' h.symm
      rcases hT' with hk' | hstep'
      · have hU2' := X.kept_ok i' hk'
        have hU02' := (X.lift i').U_t0 _ hU2'
        rw [(X.ch i').hM.1.t0_t2] at hU02'
        have h2 : X.toRing.fin.A.t2 (X.toRing.fin.A.t0 ((X.lift i').f x')) = (X.lift i).f x := by
          rw [h, hA.1.t0_t0, hA.1.t2_t2]
        rw [(X.lift i').t0 x' hU', (X.lift i').t2 _ ((X.lift i').U_t0 x' hU') hU02'] at h2
        exact hne x _ hU hU02' h2.symm
      · have ha' : a' = b := by
          have := hlx'; rw [h, hA.1.t0_t2, hlab2, hlx0] at this; exact (Option.some.inj this).symm
        have hb' : b' = a := by
          have := hlx0'; rw [h, hA.1.t0_t0, hlab2, hlx] at this; exact (Option.some.inj this).symm
        subst ha' hb'
        exact hpair i i' hii b' a' hstep hstep'.symm

end LetterChordRing

end

end MinorDecomp
