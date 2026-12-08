module

public import MinorDecomp.Wall.FlatTransAlgoSearchMarkSets
import MinorDecomp.Wall.FlatTransAlgoLeafFamilies
import MinorDecomp.Wram.FastArithHook

/-!
# Forest meaning of the prepared endpoint sets

GSW Lemma 7.1 maintains the active marks, degree arrays, column
labels, and leaf-conflict history. These invariants identify the masks used
by the escape search: targets are degree-two forest vertices, available
sources lie outside the old forest, and the barrier contains both the
forest and all terminals.
-/

namespace MinorDecomp.Wall

public section

/-- A prepared target is a degree-two vertex of the mathematical forest. -/
theorem flatSearchMarks_target_degree {G : SimpleGraph ℕ} (F : FinSubgraph G)
    (x : FlatSearchMarksData) (htarget : x.target.length = x.active.length)
    (hdegrees : ∀ v < x.active.length, flatForestDegree x.active.length x.parents x.kids v = F.deg v)
    (hactive : ∀ v < x.active.length, x.active.getD v 0 ≠ 0 ↔ v ∈ F.verts) :
    ∀ v ∈ Wram.markSet (flatWriteMaskPrefix
      (flatAttachmentVertexBit x.active.length x.parents x.kids x.active) x.target x.active.length),
      v ∈ F.verts ∧ F.deg v = 2 := by
  intro v hv
  rw [flatSearchMarks_target_set x htarget] at hv
  exact ⟨(hactive v hv.1).mp hv.2.1, (hdegrees v hv.1).symm.trans hv.2.2⟩

/-- On bounded vertices the barrier has no entries beyond the forest and
terminal union. This direction is used by the stopping proof. -/
theorem flatSearchMarks_barrier_iff {G : SimpleGraph ℕ} (F : FinSubgraph G)
    (𝒜 : Finset (Finset ℕ)) (x : FlatSearchMarksData)
    (hbarrier : x.barrier.length = x.active.length)
    (hactive : ∀ v < x.active.length, x.active.getD v 0 ≠ 0 ↔ v ∈ F.verts)
    (hterminal : ∀ v < x.active.length, x.labels.getD v 0 ≠ 0 ↔ v ∈ unionFamily 𝒜) :
    ∀ v < x.active.length,
      v ∈ Wram.markSet (flatWriteMaskPrefix (flatBarrierVertexBit x.active x.labels)
        x.barrier x.active.length) ↔ v ∈ F.verts ∨ v ∈ unionFamily 𝒜 := by
  intro v hv
  rw [flatSearchMarks_barrier_set x hbarrier]
  change (v < x.active.length ∧ (x.active.getD v 0 ≠ 0 ∨ x.labels.getD v 0 ≠ 0)) ↔ _
  simp only [hv, true_and, hactive v hv, hterminal v hv]

/-- Every bounded degree-two forest vertex is included in the target mask. -/
theorem flatSearchMarks_target_of_degree {G : SimpleGraph ℕ} (F : FinSubgraph G)
    (x : FlatSearchMarksData) (htarget : x.target.length = x.active.length)
    (hdegrees : ∀ v < x.active.length, flatForestDegree x.active.length x.parents x.kids v = F.deg v)
    (hactive : ∀ v < x.active.length, x.active.getD v 0 ≠ 0 ↔ v ∈ F.verts) :
    ∀ v < x.active.length, v ∈ F.verts → F.deg v = 2 →
      v ∈ Wram.markSet (flatWriteMaskPrefix
        (flatAttachmentVertexBit x.active.length x.parents x.kids x.active) x.target x.active.length) := by
  intro v hv hvF hd
  rw [flatSearchMarks_target_set x htarget]
  exact ⟨hv, (hactive v hv).mpr hvF, (hdegrees v hv).trans hd⟩

end

end MinorDecomp.Wall
