module

public import MinorDecomp.Nest.Lemma107LetterHandleRail
import MinorDecomp.Nest.LetterHandleHostExcl
import MinorDecomp.Wram.FastArithHook

/-!
# The cells of the sources of a handle (Lemma 10.7)

This file proves `letterHandleCells : LetterHandleCellsStatement` (Lemma 10.7 of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026)): for the host input `I` of a handle, every cell of the annulus `Ma` and of the two rectangles
`MA`, `MB` either belongs to the traced sphere `sph.cells` (if kept by one of its source's chords)
or has no vertex in the vortex `sph.coreV` (if it lies on the far side).
-/

namespace MinorDecomp

/-- **The cells of the sources of a handle** (Lemma 10.7). A kept cell of `Ma`,
`MA`, or `MB` lies in `sph.cells` (`keptA_mem_sph`, `keptRA_mem_sph`, `keptRB_mem_sph`). Any
non-kept cell lies on the far side of its source, and its vertices miss `sph.coreV`
(`farA_cell_not_coreV`, `farRA_cell_not_coreV`, `farRB_cell_not_coreV`). -/
public theorem letterHandleCells : LetterHandleCellsStatement := by
  intro S n Z Vout Eout sph I c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      by_cases hK : HandleHost.IsKeptA I ⟨k, hk⟩
      · obtain ⟨t, ht⟩ := HandleHost.keptA_mem_sph I hK
        exact Or.inl (ht ▸ List.getElem_mem _)
      · exact Or.inr fun v hv => HandleHost.farA_cell_not_coreV I hK hv
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      by_cases hK : HandleHost.IsKeptRA I ⟨k, hk⟩
      · obtain ⟨t, ht⟩ := HandleHost.keptRA_mem_sph I hK
        exact Or.inl (ht ▸ List.getElem_mem _)
      · exact Or.inr fun v hv => HandleHost.farRA_cell_not_coreV I hK hv
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    by_cases hK : HandleHost.IsKeptRB I ⟨k, hk⟩
    · obtain ⟨t, ht⟩ := HandleHost.keptRB_mem_sph I hK
      exact Or.inl (ht ▸ List.getElem_mem _)
    · exact Or.inr fun v hv => HandleHost.farRB_cell_not_coreV I hK hv

end MinorDecomp
