module

public import MinorDecomp.Nest.Lemma107BandSides
import MinorDecomp.Wram.FastArithHook

/-!
# Walking out of the top closed inside (Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) takes the middle paths of a band
to the next step. They must stay out of the top closed inside of each traced sphere.

A middle path starts at a society vertex, which is outside, and it misses the top cycle. We walk
along it. Each edge lies in a cell of a source of the sphere. Such a cell is a cell of the sphere,
or none of its vertices is in the vortex `coreV`. In the first case the cell lies on one side of the
top trace, so the walk cannot enter the inside there (`letterStep_out`). In the second case the next
vertex is not in the vortex, and off the top cycle the top closed inside is the vortex. So the walk
never enters (`letterPath_out`).
-/

namespace MinorDecomp

@[expose] public section

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-- **One step along a cell.** Let `c` be a cell of `B`, or a cell with no vertex in the vortex.
Let `u` and `w` be vertices of `c`, with `u` outside the top closed inside and `w` off the top
cycle. Then `w` is outside the top closed inside.

Suppose `w` is inside. If `c` is a cell of `B`, then its face `faceA` is on the opening side of
the top trace (`face_side`), so `u` is inside too. Otherwise `w` is in the vortex, since it is off
the top cycle (`coreV_of_insideV_top`), but no vertex of `c` is. -/
theorem letterStep_out {c : Cell} (hc : c ∈ B.cells ∨ ∀ v ∈ c.verts, v ∉ B.coreV) {u w : ℕ}
    (hu : u ∈ c.verts) (hw : w ∈ c.verts) (hu_out : u ∉ B.insideV (top n))
    (hwD : w ∉ (B.D (top n)).verts) : w ∉ B.insideV (top n) := by
  intro hin
  rcases hc with hc | hc
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
    exact hu_out (Or.inr (Or.inl ⟨⟨t, ht⟩, B.face_side (k := ⟨t, ht⟩) hin hwD hw, hu⟩))
  · exact hc w hw (B.coreV_of_insideV_top hin hwD)

/-- **Walking along a path out of the top closed inside.** Take a list `cs` of cells that covers
every edge with no end in `Z` and not in `Eout`, whose edges join vertices of the cell, and each
of which is a cell of `B` or has no vertex in the vortex. Let `P` be a path whose first vertex is
outside the top closed inside, whose vertices miss `Z` and the top cycle, and whose edges miss
`Eout`. Then every vertex of `P` is outside the top closed inside.

By induction along `P`: the edge from one vertex to the next lies in a cell of `cs`, which holds
both ends, so `letterStep_out` carries the claim over the edge. -/
theorem letterPath_out {cs : List Cell} {Z : Finset ℕ} {Eout : Set ℕ}
    (hcov : ∀ e (h : e < G.m), (G.edge ⟨e, h⟩).1 ∉ Z → (G.edge ⟨e, h⟩).2 ∉ Z → e ∉ Eout →
      ∃ c ∈ cs, e ∈ c.edges)
    (hends : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcs : ∀ c ∈ cs, c ∈ B.cells ∨ ∀ v ∈ c.verts, v ∉ B.coreV)
    {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E) (hfirst : P.first ∉ B.insideV (top n))
    (hZ : ∀ v ∈ P.verts, v ∉ Z) (hD : ∀ v ∈ P.verts, v ∉ (B.D (top n)).verts)
    (hE : ∀ e ∈ P.edges, e ∉ Eout) : ∀ v ∈ P.verts, v ∉ B.insideV (top n) := by
  have hlen := hP.2.2.1
  have key : ∀ j (hj : j < P.verts.length), P.verts[j] ∉ B.insideV (top n) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : P.first = P.verts[0] := by
        unfold Path.first
        rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hj]
        rfl
      exact h0 ▸ hfirst
    | succ j ih =>
      intro hj
      have hje : j < P.edges.length := by wr_omega
      obtain ⟨hm, -, hJ⟩ := hP.2.2.2.2 ⟨j, hje⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hj] at hJ
      have hm0 : P.verts[j] ∈ P.verts := List.getElem_mem _
      have hm1 : P.verts[j + 1] ∈ P.verts := List.getElem_mem _
      have hZ1 : (G.edge ⟨P.edges[j], hm⟩).1 ∉ Z := by
        rcases hJ with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1 ▸ hZ _ hm0
        · exact h1 ▸ hZ _ hm1
      have hZ2 : (G.edge ⟨P.edges[j], hm⟩).2 ∉ Z := by
        rcases hJ with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact h2 ▸ hZ _ hm1
        · exact h2 ▸ hZ _ hm0
      obtain ⟨c, hc, hec⟩ := hcov _ hm hZ1 hZ2 (hE _ (List.getElem_mem _))
      obtain ⟨hm2, h1c, h2c⟩ := hends c hc _ hec
      have hu : P.verts[j] ∈ c.verts := by
        rcases hJ with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact h1 ▸ h1c
        · exact h2 ▸ h2c
      have hw : P.verts[j + 1] ∈ c.verts := by
        rcases hJ with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact h2 ▸ h2c
        · exact h1 ▸ h1c
      exact B.letterStep_out (hcs c hc) hu hw (ih (by wr_omega)) (hD _ hm1)
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact key j hj

end BandSphere

end

end MinorDecomp
