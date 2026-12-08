module

public import MinorDecomp.Lean.TangleUnbrAlgoOne
import MinorDecomp.Wram.FastArithHook

/-!
# Reading edge sizes for the small-parameter connchip test

For `s=k=1`, a connchip can use only hyperedges of size at most one. The
hypergraph store records these sizes, so we can reject large hyperedges before
following their incidence lists. This file connects the linear array scan to
the stored hypergraph and proves its mathematical meaning.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Read the edge-size array from the descriptor and scan the candidate. -/
wram_def connChipSmallStore (scanP : ℕ) (descP, aP, n) {
  sizes := mem[descP + 5]
  r := scanP(sizes, aP, n)
  return r
}

/-- Check the candidate edge sizes without traversing incidences. -/
def connChipSmallStoreSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ) where
  pre := fun (L, S, A) args => ⨆ aP : ℕ,
    ⌜args = [L.descP, aP, A.length] ∧ S.Valid ∧
      (∀ e ∈ A, e ∈ S.toHGraph.edges) ∧ L.descP + 13 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      hgAssn L S * Assn.list aP A
  post := fun (L, S, A) args r => ⨆ aP : ℕ,
    ⌜args = [L.descP, aP, A.length] ∧ (r = 0 ∨ r = 1) ∧
      (r = 1 ↔ ∀ e ∈ A, (S.toHGraph.inc e).card ≤ 1)⌝ *
      hgAssn L S * Assn.list aP A

private lemma smallStore_labels_iff {S : HGState} {A : List ℕ} (hV : S.Valid)
    (hAE : ∀ e ∈ A, e ∈ S.toHGraph.edges) :
    (∀ i < A.length, S.eSize.getD (A.getD i 0) 0 ≤ 1) ↔
      ∀ e ∈ A, (S.toHGraph.inc e).card ≤ 1 := by
  constructor
  · intro h e he
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
    have hget : A.getD i 0 = e := (List.getD_eq_getElem A 0 hi).trans hie
    have hsize := hV.eSize_eq_card_inc (hAE e he)
    rw [← hsize, ← hget]
    exact h i hi
  · intro h i hi
    have he : A.getD i 0 ∈ A := by
      rw [List.getD_eq_getElem A 0 hi]
      exact List.getElem_mem hi
    rw [hV.eSize_eq_card_inc (hAE _ he)]
    exact h _ he

/-- The stored-size test costs at most `30 |A| + 60`, regardless of graph rank. -/
theorem connChipSmallStore_meets {w : ℕ} {prog : Program} {f scanP : ℕ}
    (hp : prog.procs[f]? = some (connChipSmallStore scanP))
    (hs : Meets w prog scanP ((connChipSmallSizesSpec w).withCost fun x _ => 30 * x.2.length + 30)) :
    Meets w prog f ((connChipSmallStoreSpec w).withCost fun x _ => 30 * x.2.2.length + 60) := by
  sep_enter ⟨L, S, A⟩ with hV hAE hd hw
  have hindices : ∀ e ∈ A, e < S.eSize.length := by
    intro e he
    rw [hV.len_eSize]
    exact hV.lt_capE (hAE e he)
  have hiff := smallStore_labels_iff hV hAE
  unfold hgAssn HGLayout.descList
  sep_step
  change sizes = L.eSizeP at hsizes
  subst sizes
  sep_step from (S.eSize, A)
  simp only [Spec.withCost, connChipSmallStoreSpec, hgAssn, HGLayout.descList]
  sep_run
  exact h_1.trans hiff

/-- If a candidate has at most one incident vertex, it passes the stored-size
check. This proves that the early rejection cannot discard a connchip. -/
theorem connChip_small_sizes {G : HGraph ℕ ℕ} {C : Finset ℕ}
    (hsmall : (G.edgeVerts C).card ≤ 1) : ∀ e ∈ C, (G.inc e).card ≤ 1 := by
  intro e he
  exact (Finset.card_le_card (fun v hv => HGraph.mem_edgeVerts.mpr ⟨e, he, hv⟩)).trans hsmall

end MinorDecomp
