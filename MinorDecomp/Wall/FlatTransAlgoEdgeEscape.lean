module

public import MinorDecomp.Wall.FlatTransAlgoPairTest
public import MinorDecomp.Wall.Claim13AEscapeAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# A selected direct edge is an escape-path witness

The disjoint extension search of GSW Lemma 7.1 tests direct
terminal edges before computing components. An available independent pair
has distinct endpoints. The edge itself is therefore a simple escape path
for any barrier, because it has no internal vertices.
-/

namespace MinorDecomp.Wall

public section

/-- An edge whose ends pass the available-pair test supplies a nonempty
singleton-endpoint instance of the existing escape search. -/
theorem flatTerminalEdge_escape {G : Graph} (hG : G.IsValid)
    {labels columns : List ℕ} {e : ℕ × ℕ} (he : e ∈ G.edges)
    (hpair : FlatAvailablePair labels columns e.1 e.2) (B : Set ℕ) :
    IsEscapePath G {e.2} {e.1} B [e.1, e.2] := by
  obtain ⟨ha, hb⟩ := hG e he
  refine ⟨by simp, ?_, ?_, by simp, by simp, ?_, ?_⟩
  · simp [hpair.ne]
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ha
    · have hv' : v = e.2 := List.mem_singleton.mp hv
      exact hv'.symm ▸ hb
  · intro i hi hil
    simp only [List.length_cons, List.length_nil] at hil
    wr_omega
  · intro i hi
    have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; wr_omega
    subst i
    exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

end

end MinorDecomp.Wall
