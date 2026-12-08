module

public import MinorDecomp.Wall.FlatTransAlgoEscapeData
public import MinorDecomp.Wall.FlatTransAlgoGrowValid
import MinorDecomp.Wram.FastArithHook

/-!
# Correctness of a successful graft search

GSW Lemma 7.1 searches from degree-two forest vertices to
available terminals while blocking all other forest and terminal vertices
internally. This file combines the existing escape-path result with the
proved graph extension. A successful search preserves every Gallai forest
condition and increases its number of leaves by one.
-/

namespace MinorDecomp.Wall

public section

/-- A successful graft search gives a canonical simple walk whose extension
preserves the GSW forest conditions and adds one leaf. The set conditions
are supplied by the prepared masks and the leaf-history invariant. -/
theorem flatEscapePath_grow_valid {G : Graph} (F : FinSubgraph G.adj)
    (𝒜 : Finset (Finset ℕ)) {S T B : Set ℕ} {vs : List ℕ}
    (h : IsEscapePath G S T B vs)
    (hacyclic : F.adj.IsAcyclic)
    (hdegree : ∀ v ∈ F.verts, 1 ≤ F.deg v ∧ F.deg v ≤ 3)
    (hleaf : ∀ v ∈ F.verts, F.deg v = 1 ↔ v ∈ unionFamily 𝒜)
    (hfamily : ∀ X ∈ 𝒜, (F.leaves ∩ X).card ≤ 1)
    (htarget : ∀ v ∈ T, v ∈ F.verts ∧ F.deg v = 2)
    (hsource : ∀ v ∈ S, v ∈ unionFamily 𝒜 ∧ v ∉ F.verts ∧
      ∀ X ∈ 𝒜, v ∈ X → F.leaves ∩ X = ∅)
    (hcover : ∀ v < G.n, (v ∈ F.verts ∨ v ∈ unionFamily 𝒜) → v ∈ B) :
    let ha := (htarget _ h.2.2.2.1).1
    ∃ w : G.adj.Walk (vs.headD 0) (vs.getLastD 0), w.IsPath ∧ w.support = vs ∧
      let F' := flatGrowForestPath w F ha
      F'.adj.IsAcyclic ∧
        (∀ v ∈ F'.verts, 1 ≤ F'.deg v ∧ F'.deg v ≤ 3) ∧
        (∀ v ∈ F'.verts, F'.deg v = 1 ↔ v ∈ unionFamily 𝒜) ∧
        (∀ X ∈ 𝒜, (F'.leaves ∩ X).card ≤ 1) ∧ F'.leaves.card = F.leaves.card + 1 := by
  obtain ⟨w, hp, hsupp⟩ := flatEscapePath_walk h
  let ha := (htarget _ h.2.2.2.1).1
  have hgraft := flatEscapePath_graft_meets F h htarget (fun v hv => (hsource v hv).2.1)
    (fun v hv hF => hcover v hv (Or.inl hF))
  have hmeet : ∀ v ∈ w.support, v ∈ F.verts → v = vs.headD 0 := by
    rw [hsupp]
    exact hgraft.2.2
  have hinner : ∀ v ∈ w.support, v ≠ vs.headD 0 → v ≠ vs.getLastD 0 → v ∉ unionFamily 𝒜 := by
    rw [hsupp]
    exact flatEscapePath_inner_avoids h (fun v hv hA => hcover v hv (Or.inr hA))
  have hend := hsource _ h.2.2.2.2.1
  have hpos : 0 < w.length := by
    have hlen := h.1
    rw [← hsupp, w.length_support] at hlen
    wr_omega
  exact ⟨w, hp, hsupp,
    flatGrowForestPath_valid 𝒜 w F ha hacyclic hdegree hleaf hfamily hp hmeet
      hgraft.2.1 hpos hend.1 hinner hend.2.2⟩

end

end MinorDecomp.Wall
