module

public import MinorDecomp.Lean.HGraphDelBd
import MinorDecomp.Wram.FastArithHook

/-!
# Linear resource bounds for the initial star of Lemma 11.4

Each leaf of the initial star has adhesion `bd({e})`. Computing these
boundaries separately takes linear total work: each source incidence is
visited once. Their total length also bounds the incidence space of the
center's arena and the space for the adhesion lists.
-/

public section

namespace MinorDecomp

/-- The singleton boundaries used to initialize Lemma 11.4 require no more
incidences than the original hypergraph, including when it is not normal. -/
theorem connChipStar_adhesionSpace (G : HGraph ℕ ℕ) :
    (∑ e ∈ G.edges, G.lam {e}) ≤ ∑ e ∈ G.edges, (G.inc e).card := by
  apply Finset.sum_le_sum
  intro e _
  exact Finset.card_le_card (G.bd_singleton_subset e)

end MinorDecomp
