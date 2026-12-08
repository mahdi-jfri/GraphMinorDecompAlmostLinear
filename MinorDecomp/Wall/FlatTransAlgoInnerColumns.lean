module

public import MinorDecomp.Wall.FlatTransDisj
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Finite vertex sets for the inner columns

GSW Lemma 7.1 uses the part of each transaction path inside the
outer cycle, together with its two assigned cycle arcs. `OrthTransData.innerHVerts`
defines these sets. Here they are finite vertex sets with the original graph's
vertex numbers. Disjointness and one vertex from each path give the size bound
needed to initialize the forest program in linear time.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- The finite vertex set of an inner column in GSW Lemma 7.1. -/
noncomputable def OrthTransData.flatInnerColumnVerts
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) : Finset ℕ := by
  classical
  exact (Finset.range S.graph.n).filter (fun v => v ∈ D.innerHVerts i)

/-- Membership records both the original vertex bound and the column set. -/
theorem OrthTransData.mem_flatInnerColumnVerts
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) (v : ℕ) :
    v ∈ D.flatInnerColumnVerts i ↔ v < S.graph.n ∧ v ∈ D.innerHVerts i := by
  classical
  simp only [flatInnerColumnVerts, Finset.mem_filter, Finset.mem_range]

/-- Different inner columns have disjoint vertex sets. -/
theorem OrthTransData.flatInnerColumnVerts_disjoint
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (i j : Fin w) (hne : i ≠ j) :
    Disjoint (D.flatInnerColumnVerts i) (D.flatInnerColumnVerts j) := by
  classical
  refine Finset.disjoint_left.mpr fun v hi hj => ?_
  exact (ft_innerHVerts_disj_col D i j hne v
    ((D.mem_flatInnerColumnVerts i v).mp hi).2).2
    ((D.mem_flatInnerColumnVerts j v).mp hj).2

/-- Every inner column contains the first society vertex where its path meets the outer cycle. -/
theorem OrthTransData.flatInnerColumnVerts_nonempty
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) :
    (D.flatInnerColumnVerts i).Nonempty := by
  let r0 : Fin s := ⟨0, hs⟩
  have hord := D.hxy_ord i r0
  have hlt : D.xLo i r0 < (D.pO i).verts.length := by omega
  refine ⟨(D.pO i).verts[D.xLo i r0], (D.mem_flatInnerColumnVerts i _).mpr ⟨?_, ?_⟩⟩
  · exact (D.hpO_path i).1.2.2.2.1 _ (List.getElem_mem hlt)
  · exact Or.inl ((pathSlice_verts_mem _ _ _).mpr
      ⟨D.xLo i r0, le_rfl, by change D.xLo i r0 ≤ D.yHi i r0; omega, hlt, rfl⟩)

end

end MinorDecomp.Wall
