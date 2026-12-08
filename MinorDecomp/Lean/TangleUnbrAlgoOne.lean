module

public import MinorDecomp.Lean.TangleUnbrAlgoGeometry
import MinorDecomp.Wram.FastArithHook

/-!
# The case `s=k=1` of Korhonen's Lemma 11.2

When the boundary has order zero, both sides are well-linked, so the geometric
tests already decide the connchip condition. Before traversing incidences we
check stored edge sizes. A candidate with at most one incident vertex cannot
contain an edge of size greater than one. Thus every surviving candidate has
linear incidence work, independent of the rank of the rest of the graph.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Check that each listed edge has stored size at most one. -/
wram_def connChipSmallSizes (sizes, a, n) {
  for i in 0 .. n {
    if 1 < mem[sizes + mem[a + i]] { return 0 }
  }
  return 1
}

/-- The edge-size scan reads the size array at the candidate indices and preserves
both arrays. -/
def connChipSmallSizesSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (sizes, A) args => ⨆ (sizesP : ℕ) (aP : ℕ),
    ⌜args = [sizesP, aP, A.length] ∧ (∀ e ∈ A, e < sizes.length) ∧ 1 < 2 ^ w⌝ *
      Assn.list sizesP sizes * Assn.list aP A
  post := fun (sizes, A) args r => ⨆ (sizesP : ℕ) (aP : ℕ),
    ⌜args = [sizesP, aP, A.length] ∧ (r = 0 ∨ r = 1) ∧
      (r = 1 ↔ ∀ i < A.length, sizes.getD (A.getD i 0) 0 ≤ 1)⌝ *
      Assn.list sizesP sizes * Assn.list aP A

/-- The edge-size scan takes linear time, even if the graph has large rank. -/
theorem connChipSmallSizes_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipSmallSizes) :
    Meets w prog f ((connChipSmallSizesSpec w).withCost fun x _ => 30 * x.2.length + 30) := by
  sep_enter ⟨sizes, A⟩ with hindices hw
  sep_for fun i => ⟨[sizesP, aP, A.length, i],
    ∀ j < i, sizes.getD (A.getD j 0) 0 ≤ 1,
    20 * (A.length - i) + 5, [Assn.list sizesP sizes, Assn.list aP A]⟩
  · have hai : A[i]'hhi = A.getD i 0 := (List.getD_eq_getElem A 0 hhi).symm
    have he : A[i]'hhi < sizes.length := hindices _ (List.getElem_mem hhi)
    have hget : sizes[A[i]'hhi]'he = sizes.getD (A.getD i 0) 0 := by
      rw [← hai]
      exact (List.getD_eq_getElem sizes 0 he).symm
    sep_step
    · have hbad : 1 < sizes.getD (A.getD i 0) 0 := hget ▸ hcond
      sep_run
      exact ⟨by wr_omega, fun h => (not_le_of_gt hbad (h i hhi)).elim⟩
    · have hgood : sizes.getD (A.getD i 0) 0 ≤ 1 := hget ▸ hcond
      sep_run
      intro j hj
      rcases Nat.lt_or_ge j i with hji | hji
      · exact hinv j hji
      · exact (show j = i by wr_omega) ▸ hgood
  · sep_run
    exact iff_of_true rfl hinv

/-- When `s=k=1`, zero boundary makes the two linkedness conditions automatic. -/
theorem isConnChip_one_iff {G : HGraph ℕ ℕ} {C : Finset ℕ} (hC : C ⊆ G.edges) :
    G.IsConnChip 1 1 C ↔ G.lam C < 1 ∧ 2 ≤ C.card ∧ 2 ≤ (G.compl C).card ∧
      (G.edgeVerts C).card ≤ 1 ∧ G.IsInternallyConnected C := by
  constructor
  · rintro ⟨_, h1, h2, h3, h4, h5, _⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hz : G.lam C = 0 := by wr_omega
    have hcz : G.lam (G.compl C) = 0 := (G.lam_compl C).trans hz
    exact ⟨hC, h1, h2, h3, h4, h5,
      fun _ _ _ _ => Or.inl (hz ▸ Nat.zero_le _),
      fun _ _ _ _ => Or.inl (hcz ▸ Nat.zero_le _)⟩

end MinorDecomp
