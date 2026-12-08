module

public import MinorDecomp.Lean.UnbrLean
import MinorDecomp.Wram.FastArithHook

/-!
# Lean tree decompositions under a renaming of the nodes

Main Lemma 4.9 builds its answer from the decompositions of Lemma 15.13 and the star of
Lemma 15.12, as in Korhonen's Lemma 15.8 (`lem:mergeintolean`). The program numbers the nodes in
its own way, and it writes the tree edges from a table of distances. So we need that the
properties we use do not depend on how the nodes are numbered or how the tree edges are listed.

`TreeDecomp.isLean_of_equiv`: if `σ` is a bijection from the nodes of `D` to the nodes of `D'`
that keeps the bags and the tree edges, and the edge list of `D'` is well formed, then `D'` is a
`h`-lean tree decomposition of `G` when `D` is.
-/

@[expose] public section

namespace MinorDecomp

namespace TreeDecomp

variable {G : Graph} {D D' : TreeDecomp}

/-- The tree of `D` and the tree of `D'` are isomorphic through `σ`. -/
def treeIsoOfEquiv (σ : Fin D.k ≃ Fin D'.k)
    (hadj : ∀ i j, D'.tree.Adj (σ i) (σ j) ↔ D.tree.Adj i j) : D.tree ≃g D'.tree where
  toEquiv := σ
  map_rel_iff' := fun {i j} => hadj i j

lemma isTreeDecomposition_of_equiv (hD : D.IsTreeDecomposition G)
    (hE : ∀ e ∈ D'.treeEdges, e.1 < D'.k ∧ e.2 < D'.k ∧ e.1 ≠ e.2)
    (hN : (D'.treeEdges.map fun e => s(e.1, e.2)).Nodup) (σ : Fin D.k ≃ Fin D'.k)
    (hbag : ∀ i, D'.bag (σ i) = D.bag i)
    (hadj : ∀ i j, D'.tree.Adj (σ i) (σ j) ↔ D.tree.Adj i j) : D'.IsTreeDecomposition G := by
  have hk : D.k = D'.k := by simpa using Fintype.card_congr σ
  have hbag' : ∀ j : Fin D'.k, D'.bag j = D.bag (σ.symm j) := fun j => by
    rw [← hbag, Equiv.apply_symm_apply]
  refine ⟨hE, hN, (treeIsoOfEquiv σ hadj).isTree_iff.mp hD.2.2.1, fun h0 => hk ▸ hD.2.2.2.1 h0,
    fun t v hv => hD.2.2.2.2.1 (σ.symm t) v (hbag' t ▸ hv), fun v hv => ?_, fun e he => ?_,
    fun v hv => ?_⟩
  · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 v hv
    exact ⟨σ t, by rw [hbag]; exact ht⟩
  · obtain ⟨t, h1, h2⟩ := hD.2.2.2.2.2.2.1 e he
    exact ⟨σ t, by rw [hbag]; exact h1, by rw [hbag]; exact h2⟩
  · -- the nodes whose bags hold `v` are matched by `σ`
    let isoV : D.tree.induce {t : Fin D.k | v ∈ D.bag t} ≃g
        D'.tree.induce {t : Fin D'.k | v ∈ D'.bag t} :=
      { toFun := fun t => ⟨σ t.1, by
          change v ∈ D'.bag (σ t.1); rw [hbag]; exact t.2⟩
        invFun := fun t => ⟨σ.symm t.1, by
          change v ∈ D.bag (σ.symm t.1); rw [← hbag']; exact t.2⟩
        left_inv := fun t => Subtype.ext (σ.symm_apply_apply t.1)
        right_inv := fun t => Subtype.ext (σ.apply_symm_apply t.1)
        map_rel_iff' := fun {a b} => hadj a.1 b.1 }
    exact isoV.connected_iff.mp (hD.2.2.2.2.2.2.2 v hv)

/-- A path adhesion of `D` is a path adhesion of `D'`, through `σ`. -/
lemma isPathAdhesion_of_equiv (σ : Fin D.k ≃ Fin D'.k) (hbag : ∀ i, D'.bag (σ i) = D.bag i)
    (hadj : ∀ i j, D'.tree.Adj (σ i) (σ j) ↔ D.tree.Adj i j) {t₁ t₂ : Fin D.k} {A : Finset ℕ}
    (hA : D.IsPathAdhesion t₁ t₂ A) : D'.IsPathAdhesion (σ t₁) (σ t₂) A := by
  obtain ⟨p, hp, u, v, he, rfl⟩ := hA
  let f := (treeIsoOfEquiv σ hadj).toHom
  have hinj : Function.Injective f := (treeIsoOfEquiv σ hadj).injective
  have hmem : s(f u, f v) ∈ (p.map f).edges := by
    rw [SimpleGraph.Walk.edges_map]; exact List.mem_map.mpr ⟨s(u, v), he, rfl⟩
  refine ⟨p.map f, hp.map hinj, f u, f v, hmem, ?_⟩
  show D.bag u ∩ D.bag v = D'.bag (σ u) ∩ D'.bag (σ v)
  rw [hbag, hbag]

/-- **Lean tree decompositions under a renaming of the nodes.** -/
theorem isLean_of_equiv {h : ℕ} (hD : D.IsLean G h)
    (hE : ∀ e ∈ D'.treeEdges, e.1 < D'.k ∧ e.2 < D'.k ∧ e.1 ≠ e.2)
    (hN : (D'.treeEdges.map fun e => s(e.1, e.2)).Nodup) (σ : Fin D.k ≃ Fin D'.k)
    (hbag : ∀ i, D'.bag (σ i) = D.bag i)
    (hadj : ∀ i j, D'.tree.Adj (σ i) (σ j) ↔ D.tree.Adj i j) : D'.IsLean G h := by
  have hbag' : ∀ j : Fin D'.k, D'.bag j = D.bag (σ.symm j) := fun j => by
    rw [← hbag, Equiv.apply_symm_apply]
  have hadj' : ∀ a b, D'.tree.Adj a b ↔ D.tree.Adj (σ.symm a) (σ.symm b) := fun a b => by
    rw [← hadj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨isTreeDecomposition_of_equiv hD.1 hE hN σ hbag hadj, fun a b hab => ?_,
    fun t₁ t₂ X₁ X₂ h₁ h₂ S hS hcard => ?_⟩
  · rw [hbag', hbag']
    exact hD.2.1 _ _ ((hadj' a b).mp hab)
  · rw [hbag'] at h₁ h₂
    obtain ⟨A, hA, hAS⟩ := hD.2.2 _ _ X₁ X₂ h₁ h₂ S hS hcard
    refine ⟨A, ?_, hAS⟩
    have := isPathAdhesion_of_equiv σ hbag hadj hA
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

end TreeDecomp

end MinorDecomp
