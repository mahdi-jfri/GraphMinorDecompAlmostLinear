module

public import MinorDecomp.Wall.FlatTransAlgoGraftComplete
public import MinorDecomp.Wall.FlatTransAlgoDisjointDetect
import MinorDecomp.Wram.FastArithHook

/-!
# A witness for one of the forest extension searches

In GSW Lemma 7.1, a cut-avoiding path between available independent
terminal columns either meets the current forest, is a direct edge, or has
its two endpoints on one outside component boundary. This file combines
those cases into the exact alternatives tested by an extension pass.
-/

namespace MinorDecomp.Wall

public section

/-- A cut-avoiding path between available independent columns supplies a
witness for the graft search, the direct-edge scan, or the wide-component scan. -/
theorem flatForest_extension_witness {G : Graph} (F : FinSubgraph G.adj)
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
    (hzeroA : columns.getD i.1 0 = 0) (hzeroB : columns.getD j.1 0 = 0)
    (hind : SeqIndep i j) :
    (∃ vs, IsEscapePath G S T B vs) ∨
      (∃ e < G.m, FlatAvailablePair labels columns
        (G.edges.getD e (0, 0)).1 (G.edges.getD e (0, 0)).2) ∨
      (∃ c < count, low.getD c 0 + 1 < high.getD c 0) := by
  classical
  by_cases hhit : ∃ v ∈ p.support, v ∈ F.verts
  · exact Or.inl (flatGraftSearch_complete F 𝒜 p hp hbound ha hb hsource htarget htargetSub
      hbarrier hdegree hinner havoid hhit)
  · have hdisj : ∀ v ∈ p.support, v ∉ F.verts := by
      intro v hv hvF
      exact hhit ⟨v, hv, hvF⟩
    right
    by_cases hlen : p.length = 1
    · left
      have hpair : FlatAvailablePair labels columns a b := by
        refine ⟨by rw [hlabelA]; wr_omega, by rw [hlabelB]; wr_omega, ?_, ?_, ?_⟩
        · simpa only [hlabelA, Nat.add_sub_cancel] using hzeroA
        · simpa only [hlabelB, Nat.add_sub_cancel] using hzeroB
        · simpa only [hlabelA, hlabelB, Nat.add_sub_cancel, SeqIndep] using hind
      exact flatTerminalEdge_of_walk p hlen hpair
    · right
      have hlen2 : 2 ≤ p.length := by wr_omega
      have haB : a ∈ B := (hbarrier a (hbound a p.start_mem_support)).mpr (Or.inr (hsource a ha).2)
      have hbB : b ∈ B := (hbarrier b (hbound b p.end_mem_support)).mpr (Or.inr (hsource b hb).2)
      have hinnerB : ∀ k, 0 < k → k < p.length → p.getVert k ∉ B := by
        intro k hk0 hkLen hkB
        have hvP := p.getVert_mem_support k
        have hkA : p.getVert k ≠ a := by
          intro heq
          have := (hp.getVert_eq_start_iff (Nat.le_of_lt hkLen)).mp heq
          wr_omega
        have hkB' : p.getVert k ≠ b := by
          intro heq
          have := (hp.getVert_eq_end_iff (Nat.le_of_lt hkLen)).mp heq
          wr_omega
        rcases (hbarrier _ (hbound _ hvP)).mp hkB with hvF | hvA
        · exact hdisj _ hvP hvF
        · exact hinner _ hvP hkA hkB' hvA
      exact flatAttachmentSearch_detects_path hout hrep p hlen2 hbound haB hbB hinnerB
        hlabelA hlabelB hzeroA hzeroB hind

end

end MinorDecomp.Wall
