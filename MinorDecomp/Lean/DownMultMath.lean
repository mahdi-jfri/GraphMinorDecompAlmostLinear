module

public import MinorDecomp.Lean.DownSicMath
import MinorDecomp.Wram.FastArithHook

/-!
# Semi-internal connectivity of the new sides of Lemma 9.4

Lemma 9.4 (`lem:algdownwlsemiconmult`) splits a node `t` by classes of hyperedges of `torso(t)`
with the same vertex set, and then replaces each new node of high degree by a cubic tree. Each
new side is `C ▷ 𝒯` for a set `C` of hyperedges of a torso that all have the same vertex set.
Such a side need not be a union of sides with the same boundary as the union: when a vertex of
the class is in no other hyperedge of the torso, the union has a smaller boundary. The new side is
semi-internally connected for the following reason:

* `HGraph.isSemiInternallyConnected_of_inc_eq`: a set `C` of hyperedges that all have the same
  vertex set `X` is semi-internally connected. Its boundary lies in `X`, and every internal
  component of `C` has all of `X` in its vertex set.

So `C` is semi-internally connected in the torso, and `expandTorso_isSemiInternallyConnected`
(`DownSicMath.lean`) gives that `C ▷ 𝒯` is semi-internally connected in `G` when the sides of
the hyperedges of `C` are. The same holds for the sets of two hyperedges that the cubic trees
split off, and for the classes of the later rounds of Lemma 9.4.

The second lemma is the form for unions of sides that keep their common boundary:

* `HGraph.isSemiInternallyConnected_of_cover`: if every hyperedge of `U` lies in a
  semi-internally connected set `S ⊆ U` with `bd(S) = X`, then `U` is semi-internally connected.
-/

@[expose] public section

namespace MinorDecomp

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- **Hyperedges with one vertex set.** If all hyperedges of `C ⊆ E(G)` have the vertex set `X`,
then `C` is semi-internally connected. The internal component `K` of `e ∈ C` has
`bd(K) = V(K) ∩ bd(C)` (`bd_intComp_eq`), and `V(K) ⊇ V(e) = X ⊇ bd(C)`. -/
theorem isSemiInternallyConnected_of_inc_eq {G : HGraph V E} {C : Finset E} {X : Finset V}
    (hC : C ⊆ G.edges) (hX : ∀ e ∈ C, G.inc e = X) : G.IsSemiInternallyConnected C := by
  intro K hK
  obtain ⟨e, he, rfl⟩ := (isInternalComponent_iff_exists_intComp hC).mp hK
  apply Finset.Subset.antisymm G.intComp_bd_subset
  intro v hv
  rw [bd_intComp_eq hC e]
  refine Finset.mem_inter.mpr ⟨?_, hv⟩
  obtain ⟨⟨f, hf, -, hvf⟩, -⟩ := mem_bd.mp hv
  rw [hX f hf, ← hX e he] at hvf
  exact mem_edgeVerts.mpr ⟨e, G.mem_intComp_self he, hvf⟩

/-- **A cover by sets with one boundary.** Let every hyperedge of `U ⊆ E(G)` lie in a
semi-internally connected set `S ⊆ U` with `bd(S) = X`. Then `U` is semi-internally connected.
First `bd(U) ⊆ X`: a vertex of `bd(U)` is in a hyperedge of some such `S` and in a hyperedge
outside `U`, so outside `S`. Let `K` be the internal component of `e ∈ S` in `U`. The internal
component of `e` in `S` lies in `K` (`intComp_mono`) and its boundary is `bd(S) = X`, so
`X ⊆ V(K)`. Then `bd(U) ⊆ V(K) ∩ bd(U) = bd(K)` (`bd_intComp_eq`). -/
theorem isSemiInternallyConnected_of_cover {G : HGraph V E} {U : Finset E} {X : Finset V}
    (hU : U ⊆ G.edges)
    (hcov : ∀ e ∈ U, ∃ S ⊆ U, e ∈ S ∧ G.IsSemiInternallyConnected S ∧ G.bd S = X) :
    G.IsSemiInternallyConnected U := by
  have hbdU : G.bd U ⊆ X := by
    intro v hv
    obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂U, hv₂⟩⟩ := mem_bd.mp hv
    obtain ⟨S, hSU, he₁S, -, hSX⟩ := hcov e₁ he₁
    rw [← hSX]
    exact mem_bd.mpr ⟨⟨e₁, he₁S, he₁G, hv₁⟩, ⟨e₂, he₂G, fun h => he₂U (hSU h), hv₂⟩⟩
  intro K hK
  obtain ⟨e, he, rfl⟩ := (isInternalComponent_iff_exists_intComp hU).mp hK
  obtain ⟨S, hSU, heS, hsic, hSX⟩ := hcov e he
  have hSG : S ⊆ G.edges := hSU.trans hU
  have hKS : G.bd (G.intComp S e) = X :=
    (hsic _ (intComp_isInternalComponent hSG heS)).trans hSX
  apply Finset.Subset.antisymm G.intComp_bd_subset
  intro v hv
  rw [bd_intComp_eq hU e]
  refine Finset.mem_inter.mpr ⟨?_, hv⟩
  have hvS : v ∈ G.edgeVerts (G.intComp S e) := by
    have := hbdU hv
    rw [← hKS] at this
    exact G.bd_subset_edgeVerts ((G.intComp_subset S e).trans hSG) this
  exact G.edgeVerts_mono (intComp_mono hSU hSG e) hvS

end HGraph

end MinorDecomp
