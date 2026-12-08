module

public import MinorDecomp.Wall.FlatTransAlgoColumnFamilies
public import MinorDecomp.Wall.FlatTransAlgoPairTest
import MinorDecomp.Wram.FastArithHook

/-!
# Leaf marks certify terminal availability

GSW Lemma 7.1 stores conflicts with existing leaf columns in an
array. A zero entry means that every old leaf column is independent of the
new column. For unions of consecutive columns, this is exactly the
availability condition used by the forest-extension proofs. The endpoint
pair test also gives bounded column indices and their independence.
-/

namespace MinorDecomp.Wall

public section

/-- A successful endpoint test gives valid independent column indices and
zero marks for both columns. -/
theorem flatAvailablePair_columns {labels blocked : List ℕ} {u v : ℕ}
    (hu : labels.getD u 0 ≤ blocked.length) (hv : labels.getD v 0 ≤ blocked.length)
    (hpair : FlatAvailablePair labels blocked u v) :
    ∃ i j : Fin blocked.length,
      labels.getD u 0 = i.1 + 1 ∧ labels.getD v 0 = j.1 + 1 ∧
      SeqIndep i j ∧ blocked.getD i.1 0 = 0 ∧ blocked.getD j.1 0 = 0 := by
  refine ⟨⟨labels.getD u 0 - 1, by have := hpair.1; wr_omega⟩,
    ⟨labels.getD v 0 - 1, by have := hpair.2.1; wr_omega⟩,
    ?_, ?_, hpair.2.2.2.2, hpair.2.2.1, hpair.2.2.2.1⟩
  · change labels.getD u 0 = (labels.getD u 0 - 1) + 1
    have := hpair.1
    wr_omega
  · change labels.getD v 0 = (labels.getD v 0 - 1) + 1
    have := hpair.2.1
    wr_omega

end

end MinorDecomp.Wall
