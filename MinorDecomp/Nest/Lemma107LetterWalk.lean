module

public import MinorDecomp.Nest.Lemma107LetterTrace
public import MinorDecomp.Nest.Lemma107LetterFar
import MinorDecomp.Wram.FastArithHook

/-!
# Cells along a path stay on the kept side of a cut

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) traces the level cycles `D_1, …,
D_{3n+2}` in the child sphere. So every edge of these cycles must lie in a cell of a piece: a cell
of a source whose two faces are on the kept side of the cut of its chord (`KeptCell`).

We walk along a path of the graph, cell by cell. A cell with a terminal at an inner corner of the
arc of the cut is kept, since every flag there off the face is kept (`keptCell_of_corner`). A cell
with a terminal off the cut that labels a kept flag is kept, since all flags with that label are on
one side (`keptCell_of_flag`). Two consecutive edges of the path in different cells meet at a node,
which is a terminal of both cells. So if each node where the path changes cells is off the cut or a
corner, the next cell is kept too (`keptCell_walk`).

The walk may leave the source and come back: then it must come back at a corner. This is how a
level cycle runs along a boundary, in and out of the rectangle.
-/

namespace MinorDecomp

@[expose] public section

/-- The ends of an edge of a path lie in every cell that holds the edge. -/
theorem letterPath_ends_mem {G : Graph} {V E : Set ℕ} {Q : Path} (hQ : Q.IsPathIn G V E)
    {c : Cell} (hc : ∀ e ∈ c.edges, ∃ h : e < G.m,
      (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    {k : ℕ} (hk : k < Q.edges.length) (he : Q.edges[k] ∈ c.edges) :
    Q.verts.getD k 0 ∈ c.verts ∧ Q.verts.getD (k + 1) 0 ∈ c.verts := by
  obtain ⟨h, h1, h2⟩ := hc _ he
  obtain ⟨h', -, hj⟩ := hQ.2.2.2.2 ⟨k, hk⟩
  rcases hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
  · exact ⟨e2 ▸ h2, e1 ▸ h1⟩

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)

/-- An inner corner of the arc of the cut: corner `i₂ + d` of `f` with `0 < d < steps`. -/
def IsCorner (v : ℕ) : Prop :=
  ∃ d, 0 < d ∧ d < ch.steps ∧ v = Ω.getD ((ch.i₂ + d) % Ω.length) 0

/-- A cell is kept by the cut when both of its faces are on the kept side. -/
def KeptCell {cs : List Cell} (refs : ∀ t : Fin cs.length, CellRefinement M cs[t])
    (t : Fin cs.length) : Prop :=
  onChosenSide M.toMap ch.C ch.side (refs t).faceA ∧
    onChosenSide M.toMap ch.C ch.side (refs t).faceB

variable {cs : List Cell} (refs : ∀ t : Fin cs.length, CellRefinement M cs[t])

/-- A flag of a face of a cell is kept when that face is kept. -/
theorem kept_of_sameFace {x z : Fin M.F} (hx : onChosenSide M.toMap ch.C ch.side x)
    (h : M.SameFace z x) : onChosenSide M.toMap ch.C ch.side z :=
  Relation.EqvGen.trans _ _ _ (sameFaceSide_of_sameFace h) hx

/-- **A cell with a terminal at an inner corner of the arc is kept**, when its faces are not `f`. -/
theorem keptCell_of_corner {t : Fin cs.length}
    (hoff : ¬ M.SameFace (refs t).faceA f ∧ ¬ M.SameFace (refs t).faceB f) {v : ℕ}
    (hv : v ∈ cs[t].ports) (hc : ch.IsCorner v) : ch.KeptCell refs t := by
  obtain ⟨d, hd0, hd, rfl⟩ := hc
  obtain ⟨zA, hzA, hlA⟩ := (refs t).port_in_faceA _ hv
  obtain ⟨zB, hzB, hlB⟩ := (refs t).port_in_faceB _ hv
  exact ⟨ch.kept_of_sameFace (ch.corner_side d hd0 hd hlA fun h => hoff.1 (h.trans hzA).symm)
      hzA.symm,
    ch.kept_of_sameFace (ch.corner_side d hd0 hd hlB fun h => hoff.2 (h.trans hzB).symm)
      hzB.symm⟩

/-- **A cell with a terminal off the cut that labels a kept flag is kept.** -/
theorem keptCell_of_flag {t : Fin cs.length} {v : ℕ} (hv : v ∈ cs[t].ports) (hvν : v ∉ ch.ν)
    {z : Fin M.F} (hz : onChosenSide M.toMap ch.C ch.side z) (hlz : M.lab z = some v) :
    ch.KeptCell refs t := by
  obtain ⟨zA, hzA, hlA⟩ := (refs t).port_in_faceA _ hv
  obtain ⟨zB, hzB, hlB⟩ := (refs t).port_in_faceB _ hv
  exact ⟨ch.kept_of_sameFace (Relation.EqvGen.trans _ _ _ (ch.side_of_sameLab hvν hlA hlz) hz)
      hzA.symm,
    ch.kept_of_sameFace (Relation.EqvGen.trans _ _ _ (ch.side_of_sameLab hvν hlB hlz) hz)
      hzB.symm⟩

/-- Each terminal of a kept cell labels a kept flag. -/
theorem flag_of_keptCell {t : Fin cs.length} (h : ch.KeptCell refs t) {v : ℕ}
    (hv : v ∈ cs[t].ports) : ∃ z, onChosenSide M.toMap ch.C ch.side z ∧ M.lab z = some v := by
  obtain ⟨zA, hzA, hlA⟩ := (refs t).port_in_faceA _ hv
  exact ⟨zA, ch.kept_of_sameFace h.1 hzA, hlA⟩

/-- **The walk along a path.** Let `Q` be a path of `G`, and `inS k` say that edge `k` of `Q`
belongs to this source; such an edge lies in a cell. Each run of edges of the source starts at a
node that is an inner corner of the arc, or with an edge whose cells are known to be kept. Inside
a run, each node is off the cut or an inner corner. Then every cell of the source that holds an
edge of a run is kept. -/
theorem keptCell_walk {G : Graph} {V E : Set ℕ}
    (hedges : ∀ c ∈ cs, ∀ e ∈ c.edges, ∃ h : e < G.m,
      (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hnp : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hsh : ∀ i j : Fin cs.length, i ≠ j → ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    (hoff : ∀ t, ¬ M.SameFace (refs t).faceA f ∧ ¬ M.SameFace (refs t).faceB f)
    {Q : Path} (hQ : Q.IsPathIn G V E) (inS : ℕ → Prop)
    (hQe : ∀ k (hk : k < Q.edges.length), inS k → ∃ c ∈ cs, Q.edges[k] ∈ c.edges)
    (hstart : ∀ k (hk : k < Q.edges.length), inS k → (k = 0 ∨ ¬ inS (k - 1)) →
      (M.IsNode (Q.verts.getD k 0) ∧ ch.IsCorner (Q.verts.getD k 0)) ∨
      ∀ t : Fin cs.length, Q.edges[k] ∈ cs[t].edges → ch.KeptCell refs t)
    (hmid : ∀ k, k + 1 < Q.edges.length → inS k → inS (k + 1) →
      M.IsNode (Q.verts.getD (k + 1) 0) →
      Q.verts.getD (k + 1) 0 ∉ ch.ν ∨ ch.IsCorner (Q.verts.getD (k + 1) 0)) :
    ∀ k (hk : k < Q.edges.length), inS k →
      ∀ t : Fin cs.length, Q.edges[k] ∈ cs[t].edges → ch.KeptCell refs t := by
  -- A cell of an edge whose start is a corner node is kept.
  have hcorner : ∀ k (hk : k < Q.edges.length), M.IsNode (Q.verts.getD k 0) →
      ch.IsCorner (Q.verts.getD k 0) →
      ∀ t : Fin cs.length, Q.edges[k] ∈ cs[t].edges → ch.KeptCell refs t := by
    intro k hk hn hc t ht
    have hmem := (letterPath_ends_mem hQ (hedges _ (List.getElem_mem t.2)) hk ht).1
    exact ch.keptCell_of_corner refs (hoff t)
      (hnp _ (List.getElem_mem t.2) _ hmem hn) hc
  intro k
  induction k with
  | zero =>
    intro hk hin t ht
    rcases hstart 0 hk hin (Or.inl rfl) with ⟨hn, hc⟩ | hK
    · exact hcorner 0 hk hn hc t ht
    · exact hK t ht
  | succ k ih =>
    intro hk hin t ht
    by_cases hprev : inS k
    · obtain ⟨c₀, hc₀, he₀⟩ := hQe k (by omega) hprev
      obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hc₀
      have hkept := ih (by omega) hprev ⟨i₀, hi₀⟩ he₀
      have hv₀ := (letterPath_ends_mem hQ (hedges _ (List.getElem_mem hi₀)) (by omega) he₀).2
      have hv := (letterPath_ends_mem hQ (hedges _ (List.getElem_mem t.2)) hk ht).1
      by_cases htt : (⟨i₀, hi₀⟩ : Fin cs.length) = t
      · exact htt ▸ hkept
      have hn := hsh _ t htt _ hv₀ hv
      have hp₀ := hnp _ (List.getElem_mem hi₀) _ hv₀ hn
      have hp := hnp _ (List.getElem_mem t.2) _ hv hn
      rcases hmid k hk hprev hin hn with hνv | hc
      · obtain ⟨z, hz, hlz⟩ := ch.flag_of_keptCell refs (t := ⟨i₀, hi₀⟩) hkept hp₀
        exact ch.keptCell_of_flag refs hp hνv hz hlz
      · exact ch.keptCell_of_corner refs (hoff t) hp hc
    · rcases hstart (k + 1) hk hin (Or.inr (by simpa using hprev)) with ⟨hn, hc⟩ | hK
      · exact hcorner (k + 1) hk hn hc t ht
      · exact hK t ht

end LetterChord

end

end MinorDecomp
