module

public import MinorDecomp.Drivers.SmallSocietyOwnershipCount
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn

/-!
# Ownership counts and rendition coverage

Exactly one cell owns each edge. A vertex that is not a node must also
occur in exactly one cell.
-/

public section

namespace MinorDecomp

/-- A count of one singles out a cell index, including when two records have the same data. -/
theorem cellOwners_eq_one_iff (cs : List Cell) (key useEdges : ℕ) :
    cellOwners cs key useEdges = 1 ↔
      ∃ i : Fin cs.length, key ∈ cellMemberWords cs[i] useEdges ∧
        ∀ j : Fin cs.length, key ∈ cellMemberWords cs[j] useEdges → j = i := by
  let indexes := (List.finRange cs.length).filter fun i =>
    decide (key ∈ cellMemberWords cs[i] useEdges)
  have hnd : indexes.Nodup := (List.nodup_finRange _).filter _
  have hm (i : Fin cs.length) : i ∈ indexes.toFinset ↔ key ∈ cellMemberWords cs[i] useEdges := by
    simp [indexes]
  have hmap : (List.finRange cs.length).map (fun i => cs[i]) = cs := by
    apply List.ext_getElem
    · simp
    · simp
  have hcount : cellOwners cs key useEdges = indexes.length := by
    unfold cellOwners
    rw [show indexes.length = (List.finRange cs.length).countP (fun i =>
      decide (key ∈ cellMemberWords cs[i] useEdges)) from List.countP_eq_length_filter.symm]
    exact (congrArg (List.countP (fun C => decide (key ∈ cellMemberWords C useEdges))) hmap.symm).trans List.countP_map
  rw [hcount, ← List.toFinset_card_of_nodup hnd, Finset.card_eq_one_iff_existsUnique]
  simp only [ExistsUnique, hm]

/-- With the cell vertices in range, the two vertex coverage clauses of Section 4
are equivalent to having exactly one owner for each nonnode. -/
theorem Rendition.vertexCoverage_iff (S : Society) (R : Rendition)
    (hv : ∀ c ∈ R.cells, ∀ v ∈ c.verts, v < S.graph.n) :
    (∀ v < S.graph.n, ¬ R.map.IsNode v → cellOwners R.cells v 0 = 1) ↔
      (∀ v < S.graph.n, R.map.IsNode v ∨ ∃ c ∈ R.cells, v ∈ c.verts) ∧
      (∀ i j : Fin R.cells.length, i ≠ j →
        ∀ v ∈ R.cells[i].verts, v ∈ R.cells[j].verts → R.map.IsNode v) := by
  have ho (v : ℕ) : cellOwners R.cells v 0 = 1 ↔
      ∃ i : Fin R.cells.length, v ∈ R.cells[i].verts ∧
        ∀ j : Fin R.cells.length, v ∈ R.cells[j].verts → j = i := by
    simpa [cellMemberWords] using cellOwners_eq_one_iff R.cells v 0
  classical
  constructor
  · intro h
    constructor
    · intro v hn
      by_cases hm : R.map.IsNode v
      · exact Or.inl hm
      · obtain ⟨i, hi, _⟩ := (ho v).mp (h v hn hm)
        exact Or.inr ⟨_, List.getElem_mem i.isLt, hi⟩
    · intro i j hij v hvi hvj
      by_contra hno
      obtain ⟨_, _, hu⟩ := (ho v).mp (h v (hv _ (List.getElem_mem i.isLt) _ hvi) hno)
      exact hij ((hu _ hvi).trans (hu _ hvj).symm)
  · rintro ⟨hcov, hdis⟩ v hn hno
    obtain ⟨c, hc, hvc⟩ := (hcov v hn).resolve_left hno
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    refine (ho v).mpr ⟨⟨i, hi⟩, hvc, fun j hj => ?_⟩
    by_contra hne
    exact hno (hdis j ⟨i, hi⟩ hne v hj hvc)

end MinorDecomp
