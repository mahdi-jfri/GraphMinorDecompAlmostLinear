module

public import MinorDecomp.Lean.ConnChip
public import MinorDecomp.Lean.LocalKWL
public import MinorDecomp.Lean.LocalSearchWl
import MinorDecomp.Wram.FastArithHook

/-!
# The tests in Korhonen's Lemma 11.2

Section 11 (arXiv:2411.02658v1) tests the boundary,
the sizes of the two sides, the number of incident vertices, internal connectivity,
and then well-linkedness of both sides. The numerical tests below use the stored
edge count to test the size of the complement without scanning it. The remaining
lemmas justify interpreting the outputs of Lemmas 7.4 and 7.2 as tests for ordinary
well-linkedness when the boundary has order less than `k`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The numerical tests in Lemma 11.2, before the connectivity and linkedness tests. -/
wram_def connChipSizes (boundary, count, total, vertices, s, k) {
  if boundary < k { skip } else { return 0 }
  if count < 2 { return 0 }
  rest := total - count
  if rest < 2 { return 0 }
  if s < vertices { return 0 }
  return 1
}

/-- Lemma 11.2, numerical tests. The input numbers are the boundary order, the size
of `C`, the stored total edge count, and `|V(C)|`. The result is `1` exactly when
all four numerical conditions in the definition of a connchip hold. -/
def connChipSizesSpec (w : ℕ) : Spec (HGraph ℕ ℕ × Finset ℕ × ℕ × ℕ) where
  pre := fun (G, C, s, k) args =>
    ⌜args = [G.lam C, C.card, G.edges.card, (G.edgeVerts C).card, s, k] ∧
      C ⊆ G.edges ∧ 2 < 2 ^ w⌝
  post := fun (G, C, s, k) _ r =>
    ⌜(r = 0 ∨ r = 1) ∧
      (r = 1 ↔ G.lam C < k ∧ 2 ≤ C.card ∧ 2 ≤ (G.compl C).card ∧
        (G.edgeVerts C).card ≤ s)⌝

/-- The four numerical tests take at most `60` steps and use no heap cells. -/
theorem connChipSizes_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some connChipSizes) :
    Meets w p f ((connChipSizesSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨G, C, s, k⟩ with hC hw
  have hcard : (G.compl C).card = G.edges.card - C.card := Finset.card_sdiff_of_subset hC
  sep_run

namespace HGraph

variable {G : HGraph ℕ ℕ} {C : Finset ℕ} {s k : ℕ}

/-- For the boundary orders tested in Lemma 11.2, the conclusion of Lemma 7.4
that the complement is `k`-well-linked gives ordinary well-linkedness. -/
theorem connChip_compl_wellLinked (hboundary : G.lam C < k)
    (h : G.IsKWellLinked k (G.compl C)) : G.IsWellLinked (G.compl C) :=
  h.isWellLinked_of_lam_le (by rw [G.lam_compl]; exact hboundary.le)

end HGraph

/-- The split outcome of Lemma 7.4 rejects `C` in Lemma 11.2: the displayed split
of its complement has both boundary orders below `λ(C)`. -/
theorem KwSplit.not_connChip {G : HGraph ℕ ℕ} {s k : ℕ} {C B : Finset ℕ}
    (h : KwSplit G s k C B) : ¬ G.IsConnChip s k C := by
  intro hchip
  obtain ⟨hB, _, h1, h2, _⟩ := h
  have hcwl := hchip.2.2.2.2.2.2.2
  rcases hcwl B (G.compl C \ B) (Finset.union_sdiff_of_subset hB) Finset.disjoint_sdiff with h | h
  · rw [G.lam_compl] at h
    exact (not_le_of_gt h1) h
  · rw [G.lam_compl] at h
    exact (not_le_of_gt h2) h

/-- The failure outcome of Lemma 7.2 rejects `C` in Lemma 11.2. Its flagged
partition has both boundary orders below `λ(C)`. -/
theorem LsWlOut.not_connChip {G : HGraph ℕ ℕ} {s k : ℕ} {C F : List ℕ}
    (h : LsWlOut G C F k) : ¬ G.IsConnChip s k C.toFinset := by
  intro hchip
  obtain ⟨hu, hd, h1, h2⟩ := h.1
  have hcwl := hchip.2.2.2.2.2.2.1
  rcases hcwl _ _ hu hd with h | h
  · exact (not_le_of_gt (lt_of_lt_of_le h1 (min_le_left _ _))) h
  · exact (not_le_of_gt h2) h

/-- Interpret the non-violator outcomes of `kwMain` as the complement test of
Lemma 11.2. The violator outcome is kept as the first alternative. -/
theorem KwMainOut.connChip_test {G : HGraph ℕ ℕ} {s k : ℕ} {C mb best : List ℕ} {c : ℕ}
    (hboundary : G.lam C.toFinset < k) (h : KwMainOut G s k 3 C c mb best) :
    (c = 1 ∧ mb.Nodup ∧ G.IsMultViolator 3 mb.toFinset) ∨
    (c = 0 ∧ G.IsWellLinked (G.compl C.toFinset)) ∨
    (2 ≤ c ∧ ¬ G.IsConnChip s k C.toFinset) := by
  rcases h with h | ⟨hc, hwl⟩ | ⟨hc, _, _, hsplit⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hc, HGraph.connChip_compl_wellLinked hboundary hwl⟩)
  · exact Or.inr (Or.inr ⟨hc, hsplit.not_connChip⟩)

end MinorDecomp
