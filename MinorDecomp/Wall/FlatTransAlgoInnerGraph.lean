module

public import MinorDecomp.Wram.Induced
import MinorDecomp.Wram.FastArithHook

/-!
# The native and finite versions of the inner graph

GSW Lemma 7.1 works in the graph inside the outer cycle, with its
original vertex names. The standard induced-subgraph program renumbers that
graph. Its verified isomorphism gives exactly the finite inner graph used by
the mesh contradiction, when the input mask marks the closed inner region.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- The finite graph induced by a region, retaining original vertex names.
For the closed inner region this is the graph in the proof of GSW Lemma 7.1. -/
def flatFiniteInducedGraph (G : Graph) (U : Set ℕ) :
    SimpleGraph {v : Fin G.n // v.1 ∈ U} where
  Adj u v := G.adj.Adj u.1.1 v.1.1
  symm := ⟨fun _ _ h => G.adj.symm.symm _ _ h⟩
  loopless := ⟨fun u h => G.adj.loopless.irrefl u.1.1 h⟩

/-- The output graph of `inducedSubgraph` is the finite region graph.
The mask condition states exactly which original vertices are retained. -/
noncomputable def flatNativeInducedGraphIso {G : Graph} (hG : G.IsValid)
    (marks : List ℕ) (U : Set ℕ)
    (hmarks : ∀ v, v < G.n → (marks.getD v 0 ≠ 0 ↔ v ∈ U)) :
    ((Wram.inducedGraph G marks).adj.induce
      {v : ℕ | v < (Wram.inducedGraph G marks).n}) ≃g flatFiniteInducedGraph G U := by
  let e := Wram.inducedGraph_iso hG marks
  exact {
    toFun := fun x => ⟨⟨(e x).1, (e x).2.1⟩,
      (hmarks _ (e x).2.1).mp (e x).2.2⟩
    invFun := fun y => e.symm ⟨y.1.1, y.1.2, (hmarks _ y.1.2).mpr y.2⟩
    left_inv := fun x => by
      change e.symm (e x) = x
      exact e.symm_apply_apply x
    right_inv := fun y => by
      apply Subtype.ext
      apply Fin.ext
      exact congrArg Subtype.val (e.apply_symm_apply
        ⟨y.1.1, y.1.2, (hmarks _ y.1.2).mpr y.2⟩)
    map_rel_iff' := by
      intro a b
      exact e.map_rel_iff }

end

end MinorDecomp.Wall
