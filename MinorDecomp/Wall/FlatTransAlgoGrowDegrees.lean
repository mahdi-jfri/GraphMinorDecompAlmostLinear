module

public import MinorDecomp.Wall.FlatTransAlgoGrowForest
import MinorDecomp.Wram.FastArithHook

/-!
# Degrees after a forest path extension

For GSW Lemma 7.1, an extension path attaches at a degree-two
vertex of the old forest and ends at a new terminal. The old attachment
increases its degree by one, other old vertices keep their degrees, the new
endpoint has degree one, and the new internal vertices have degree two.
These formulas verify the subcubic and terminal conditions after a pass.
-/

namespace MinorDecomp.Wall

public section

/-- Old vertices other than the path attachment retain their degrees. -/
theorem flatGrowForestPath_old_degree {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b x : V} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts)
    (hp : p.IsPath) (hmeet : ∀ v ∈ p.support, v ∈ F.verts → v = a)
    (hx : x ∈ F.verts) (hxa : x ≠ a) :
    (flatGrowForestPath p F ha).deg x = F.deg x := by
  induction p generalizing F with
  | nil => rfl
  | @cons a c b hadj rest ih =>
    obtain ⟨hc, hmeet'⟩ := flatGrowForestPath_cons_fresh hadj rest F ha hp hmeet
    have hxc : x ≠ c := fun heq => hc (heq ▸ hx)
    rw [flatGrowForestPath, ih _ _ hp.of_cons hmeet' (Finset.mem_insert_of_mem hx) hxc]
    exact flatAddForestLeaf_other_degree F ha hadj hxa hxc

/-- A nonempty extension path adds one edge at its old attachment. -/
theorem flatGrowForestPath_start_degree {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts)
    (hp : p.IsPath) (hmeet : ∀ v ∈ p.support, v ∈ F.verts → v = a)
    (hpos : 0 < p.length) :
    (flatGrowForestPath p F ha).deg a = F.deg a + 1 := by
  cases p with
  | nil => simp only [SimpleGraph.Walk.length_nil] at hpos; omega
  | @cons a c b hadj rest =>
    obtain ⟨hc, hmeet'⟩ := flatGrowForestPath_cons_fresh hadj rest F ha hp hmeet
    rw [flatGrowForestPath, flatGrowForestPath_old_degree rest _ _ hp.of_cons hmeet'
      (Finset.mem_insert_of_mem ha) hadj.ne]
    exact flatAddForestLeaf_parent_degree F ha hc hadj

/-- The new endpoint of a nonempty extension path has degree one. -/
theorem flatGrowForestPath_end_degree {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts)
    (hp : p.IsPath) (hmeet : ∀ v ∈ p.support, v ∈ F.verts → v = a)
    (hpos : 0 < p.length) :
    (flatGrowForestPath p F ha).deg b = 1 := by
  induction p generalizing F with
  | nil => simp only [SimpleGraph.Walk.length_nil] at hpos; omega
  | @cons a c b hadj rest ih =>
    obtain ⟨hc, hmeet'⟩ := flatGrowForestPath_cons_fresh hadj rest F ha hp hmeet
    cases rest with
    | nil => exact flatAddForestLeaf_child_degree F ha hc hadj
    | cons hnext rest =>
      exact ih _ _ hp.of_cons hmeet' (by simp)

/-- New internal vertices of the extension path have degree two. -/
theorem flatGrowForestPath_internal_degree {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b x : V} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts)
    (hp : p.IsPath) (hmeet : ∀ v ∈ p.support, v ∈ F.verts → v = a)
    (hx : x ∈ p.support) (hxF : x ∉ F.verts) (hxb : x ≠ b) :
    (flatGrowForestPath p F ha).deg x = 2 := by
  induction p generalizing F with
  | nil =>
    have heq : x = _ := List.mem_singleton.mp hx
    exact (hxF (heq ▸ ha)).elim
  | @cons a c b hadj rest ih =>
    obtain ⟨hc, hmeet'⟩ := flatGrowForestPath_cons_fresh hadj rest F ha hp hmeet
    by_cases hxc : x = c
    · subst x
      have hpos : 0 < rest.length := by
        by_contra h
        have hz : rest.length = 0 := by omega
        have heq : rest.getVert 0 = rest.getVert rest.length := congrArg rest.getVert hz.symm
        rw [rest.getVert_zero, rest.getVert_length] at heq
        exact hxb heq
      rw [flatGrowForestPath, flatGrowForestPath_start_degree rest _ _ hp.of_cons hmeet' hpos,
        flatAddForestLeaf_child_degree F ha hc hadj]
    · have hxrest : x ∈ rest.support := by
        rcases List.mem_cons.mp hx with heq | hmem
        · exact (hxF (heq ▸ ha)).elim
        · exact hmem
      have hxnew : x ∉ (flatAddForestLeaf F a c ha hadj).verts := by
        intro h
        rcases Finset.mem_insert.mp h with heq | hmem
        · exact hxc heq
        · exact hxF hmem
      exact ih _ _ hp.of_cons hmeet' hxrest hxnew hxb

end

end MinorDecomp.Wall
