module

public import MinorDecomp.Wall.FlatTransAlgoEscapeData
public import MinorDecomp.Wall.FlatTransAlgoDisjointValid
import MinorDecomp.Wram.FastArithHook

/-!
# Correctness of a successful disjoint extension search

GSW Lemma 7.1 adds a new tree when the two selected terminals
can be joined outside the old forest. The existing escape search returns
an exact simple path. Its barrier excludes old forest vertices and internal
terminals. Availability and independent endpoint families then preserve
all forest conditions and add two leaves.
-/

namespace MinorDecomp.Wall

public section

/-- A successful search between available independent endpoint sets adds a
disjoint tree, preserves the GSW forest conditions, and adds two leaves. -/
theorem flatEscapePath_newTree_valid {G : Graph} (F : FinSubgraph G.adj)
    (𝒜 : Finset (Finset ℕ)) {S T B : Set ℕ} {vs : List ℕ}
    (h : IsEscapePath G S T B vs)
    (hacyclic : F.adj.IsAcyclic)
    (hdegree : ∀ v ∈ F.verts, 1 ≤ F.deg v ∧ F.deg v ≤ 3)
    (hleaf : ∀ v ∈ F.verts, F.deg v = 1 ↔ v ∈ unionFamily 𝒜)
    (hfamily : ∀ X ∈ 𝒜, (F.leaves ∩ X).card ≤ 1)
    (htarget : ∀ v ∈ T, v ∈ unionFamily 𝒜 ∧ v ∉ F.verts ∧
      ∀ X ∈ 𝒜, v ∈ X → F.leaves ∩ X = ∅)
    (hsource : ∀ v ∈ S, v ∈ unionFamily 𝒜 ∧ v ∉ F.verts ∧
      ∀ X ∈ 𝒜, v ∈ X → F.leaves ∩ X = ∅)
    (hsep : ∀ a ∈ T, ∀ b ∈ S, ∀ X ∈ 𝒜, ¬ (a ∈ X ∧ b ∈ X))
    (hcover : ∀ v < G.n, (v ∈ F.verts ∨ v ∈ unionFamily 𝒜) → v ∈ B) :
    ∃ w : G.adj.Walk (vs.headD 0) (vs.getLastD 0), w.IsPath ∧ w.support = vs ∧
      let F₀ := flatInsertForestRoot F (vs.headD 0)
      let F' := flatGrowForestPath w F₀ (flatInsertForestRoot_mem F (vs.headD 0))
      F'.adj.IsAcyclic ∧
        (∀ v ∈ F'.verts, 1 ≤ F'.deg v ∧ F'.deg v ≤ 3) ∧
        (∀ v ∈ F'.verts, F'.deg v = 1 ↔ v ∈ unionFamily 𝒜) ∧
        (∀ X ∈ 𝒜, (F'.leaves ∩ X).card ≤ 1) ∧ F'.leaves.card = F.leaves.card + 2 := by
  obtain ⟨w, hp, hsupp⟩ := flatEscapePath_walk h
  have hstart := htarget _ h.2.2.2.1
  have hend := hsource _ h.2.2.2.2.1
  have hdisj : ∀ v ∈ w.support, v ∉ F.verts := by
    rw [hsupp]
    exact flatEscapePath_disjoint F h (fun v hv => (hsource v hv).2.1)
      (fun v hv => (htarget v hv).2.1) (fun v hv hF => hcover v hv (Or.inl hF))
  have hinner : ∀ v ∈ w.support, v ≠ vs.headD 0 → v ≠ vs.getLastD 0 →
      v ∉ unionFamily 𝒜 := by
    rw [hsupp]
    exact flatEscapePath_inner_avoids h (fun v hv hA => hcover v hv (Or.inr hA))
  have hpos : 0 < w.length := by
    have hlen := h.1
    rw [← hsupp, w.length_support] at hlen
    wr_omega
  refine ⟨w, hp, hsupp, flatDisjointForestPath_valid 𝒜 w F hacyclic hdegree hleaf hfamily
    hp hdisj hpos hstart.1 hend.1 hinner ?_ ?_⟩
  · intro X hX hmem
    rcases hmem with hmem | hmem
    · exact hstart.2.2 X hX hmem
    · exact hend.2.2 X hX hmem
  · exact hsep _ h.2.2.2.1 _ h.2.2.2.2.1

end

end MinorDecomp.Wall
