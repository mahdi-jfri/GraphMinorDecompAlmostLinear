module

public import MinorDecomp.Wall.FlatTransAlgoExtensionWitness
import MinorDecomp.Wram.FastArithHook

/-!
# The stopping certificate for a forest extension pass

The first Gallai pass in the proof of GSW Lemma 7.1 stops when
its graft, edge, and component searches all fail. Their absence certificates
force every cut-avoiding path between independent terminal columns to have
a blocked endpoint column. This is the path-hitting condition used by the
subsequent two-pass jump elimination.
-/

namespace MinorDecomp.Wall

public section

/-- When all three extension searches fail, a cut-avoiding path between
independent columns has a blocked endpoint column. -/
theorem flatForest_stopping_columns {G : Graph} (F : FinSubgraph G.adj)
    (𝒜 : Finset (Finset ℕ)) {S T B : Set ℕ}
    {count : ℕ} {componentLabels labels columns low high lowSite highSite : List ℕ}
    {neighbors : ℕ → List ℕ}
    (hout : Wram.IsCompOff G B count componentLabels neighbors)
    (hrep : FlatExtremaRep count columns.length (flatAllAttachmentTrace labels columns neighbors count)
      low high lowSite highSite)
    {a b : ℕ} (p : G.adj.Walk a b) (hp : p.IsPath) (hpos : 0 < p.length)
    (hbound : ∀ v ∈ p.support, v < G.n) (ha : a ∈ S) (hb : b ∈ S)
    (hsource : ∀ v ∈ S, v ∉ F.verts ∧ v ∈ unionFamily 𝒜)
    (htarget : ∀ v < G.n, v ∈ F.verts → F.deg v = 2 → v ∈ T)
    (htargetSub : ∀ v ∈ T, v ∈ F.verts)
    (hbarrier : ∀ v < G.n, v ∈ B ↔ v ∈ F.verts ∨ v ∈ unionFamily 𝒜)
    (hdegree : ∀ v ∈ F.verts, 1 ≤ F.deg v ∧ F.deg v ≤ 3)
    (hinner : ∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ unionFamily 𝒜)
    (havoid : ∀ v ∈ p.support, v ∉ F.leaves ∪ F.deg3Verts)
    {i j : Fin columns.length}
    (hlabelA : labels.getD a 0 = i.1 + 1) (hlabelB : labels.getD b 0 = j.1 + 1)
    (hind : SeqIndep i j)
    (hnoGraft : ∀ vs, ¬ IsEscapePath G S T B vs)
    (hnoEdge : ∀ e < G.m, ¬ FlatAvailablePair labels columns
      (G.edges.getD e (0, 0)).1 (G.edges.getD e (0, 0)).2)
    (hnoWide : ∀ c < count, ¬ (low.getD c 0 + 1 < high.getD c 0)) :
    columns.getD i.1 0 ≠ 0 ∨ columns.getD j.1 0 ≠ 0 := by
  by_cases hi : columns.getD i.1 0 = 0
  · by_cases hj : columns.getD j.1 0 = 0
    · obtain hg | he | hc := flatForest_extension_witness F 𝒜 hout hrep p hp hpos
        hbound ha hb hsource htarget htargetSub hbarrier hdegree hinner havoid
        hlabelA hlabelB hi hj hind
      · obtain ⟨vs, hvs⟩ := hg
        exact (hnoGraft vs hvs).elim
      · obtain ⟨e, he, hpair⟩ := he
        exact (hnoEdge e he hpair).elim
      · obtain ⟨c, hc, hwide⟩ := hc
        exact (hnoWide c hc hwide).elim
    · exact Or.inr hj
  · exact Or.inl hi

end

end MinorDecomp.Wall
