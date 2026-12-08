module

public import MinorDecomp.Wall.FlatTransAlgoFirstHit
import MinorDecomp.Wram.FastArithHook

/-!
# Completeness of the graft search

In the stopping argument of GSW Lemma 7.1, a path avoiding the
forest's leaves and degree-three vertices can enter the forest only at a
degree-two vertex. Its first-entry segment is therefore a graft that the
escape search must find. This file proves that implication with the actual
endpoint and barrier sets used by that search.
-/

namespace MinorDecomp.Wall

public section

/-- A path between available terminals that avoids the proposed cut and
meets the forest supplies an escape witness for the graft search. -/
theorem flatGraftSearch_complete {G : Graph} (F : FinSubgraph G.adj)
    (𝒜 : Finset (Finset ℕ)) {S T B : Set ℕ} {a b : ℕ} (p : G.adj.Walk a b)
    (hp : p.IsPath) (hbound : ∀ v ∈ p.support, v < G.n)
    (ha : a ∈ S) (hb : b ∈ S)
    (hsource : ∀ v ∈ S, v ∉ F.verts ∧ v ∈ unionFamily 𝒜)
    (htarget : ∀ v < G.n, v ∈ F.verts → F.deg v = 2 → v ∈ T)
    (htargetSub : ∀ v ∈ T, v ∈ F.verts)
    (hbarrier : ∀ v < G.n, v ∈ B ↔ v ∈ F.verts ∨ v ∈ unionFamily 𝒜)
    (hdegree : ∀ v ∈ F.verts, 1 ≤ F.deg v ∧ F.deg v ≤ 3)
    (hinner : ∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ unionFamily 𝒜)
    (havoid : ∀ v ∈ p.support, v ∉ F.leaves ∪ F.deg3Verts)
    (hhit : ∃ v ∈ p.support, v ∈ F.verts) :
    ∃ vs, IsEscapePath G S T B vs := by
  obtain ⟨c, hcF, q, hq, hpos, hsub, hmeet⟩ :=
    flatWalk_first_hit p hp (F.verts : Set ℕ) (hsource a ha).1 (hsource b hb).1 hhit
  have hcP := (hsub c q.start_mem_support).1
  have hcN := hbound c hcP
  have hdegC := hdegree c hcF
  have hc1 : F.deg c ≠ 1 := by
    intro heq
    exact havoid c hcP (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcF, heq⟩))
  have hc3 : F.deg c ≠ 3 := by
    intro heq
    exact havoid c hcP (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcF, heq⟩))
  have hc2 : F.deg c = 2 := by wr_omega
  have hqBound : ∀ v ∈ q.support, v < G.n := fun v hv => hbound v (hsub v hv).1
  have hqInner : ∀ v ∈ q.support, v ≠ c → v ≠ a → v ∉ B ∧ v ∉ T ∧ v ∉ S := by
    intro v hv hvc hva
    have hvP := (hsub v hv).1
    have hvb := (hsub v hv).2
    have hvF : v ∉ F.verts := fun hF => hvc (hmeet v hv hF)
    have hvA := hinner v hvP hva hvb
    refine ⟨?_, ?_, ?_⟩
    · intro hB
      rcases (hbarrier v (hqBound v hv)).mp hB with hF | hA
      · exact hvF hF
      · exact hvA hA
    · intro hT
      exact hvF (htargetSub v hT)
    · intro hS
      exact hvA (hsource v hS).2
  exact ⟨q.support, flatWalk_escape q hq hpos hqBound (htarget c hcN hcF hc2) ha hqInner⟩

end

end MinorDecomp.Wall
