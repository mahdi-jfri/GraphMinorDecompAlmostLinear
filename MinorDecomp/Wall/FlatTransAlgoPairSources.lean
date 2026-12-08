module

public import MinorDecomp.Wall.FlatTransAlgoSearchMarkSets
public import MinorDecomp.Wall.FlatTransAlgoPairTest
public import MinorDecomp.Wall.FlatTransAlgoColumnFamilies
public import MinorDecomp.Wall.FlatTransAlgoEscapeWalk
import MinorDecomp.Wall.FlatTransAlgoLeafFamilies
import MinorDecomp.Wram.FastArithHook

/-!
# Available endpoint pairs in the prepared source set

The disjoint branch of GSW Lemma 7.1 returns two terminals passing
the available-pair test. This file places them in the same prepared source
set used by the graft branch and proves that they share no consecutive-column
family. It also extracts bounded endpoints from the actual escape path.
-/

namespace MinorDecomp.Wall

public section

/-- The endpoint pair test also gives independence of every consecutive-column
family containing either endpoint. -/
theorem flatAvailablePair_no_common_family {w n : ℕ}
    (parts : Fin w → Finset ℕ) (𝒜 : Finset (Finset ℕ)) (labels columns : List ℕ)
    (hlen : columns.length = w)
    (hcap : ∀ v < n, labels.getD v 0 ≤ columns.length)
    (hparts : ∀ v < n, ∀ i : Fin w, v ∈ parts i ↔ labels.getD v 0 = i.1 + 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (parts i) (parts j))
    (hfamily : ∀ X ∈ 𝒜, ∃ k : Fin (w - 1),
      X = parts ⟨k.1, by wr_omega⟩ ∪ parts ⟨k.1 + 1, by wr_omega⟩)
    {a b : ℕ} (ha : a < n) (hb : b < n) (hpair : FlatAvailablePair labels columns a b) :
    ∀ X ∈ 𝒜, ¬ (a ∈ X ∧ b ∈ X) := by
  subst w
  obtain ⟨i, j, hi, hj, hind, _, _⟩ := flatAvailablePair_columns (hcap a ha) (hcap b hb) hpair
  exact flatIndependentColumns_no_common_family parts 𝒜 hdisj hfamily
    ((hparts a ha i).mpr hi) ((hparts b hb j).mpr hj) hind

/-- Both endpoints of an actual escape path are bounded vertices of its native graph. -/
theorem flatEscapePath_endpoints_bound {G : Graph} {S T B : Set ℕ} {vs : List ℕ}
    (h : IsEscapePath G S T B vs) : vs.headD 0 < G.n ∧ vs.getLastD 0 < G.n := by
  obtain ⟨p, _, hsupp⟩ := flatEscapePath_walk h
  have hstart := p.start_mem_support
  have hend := p.end_mem_support
  rw [hsupp] at hstart hend
  exact ⟨h.2.2.1 _ hstart, h.2.2.1 _ hend⟩

/-- Singleton endpoint masks identify the bounded vertices returned in a pair buffer. -/
theorem flatPairEscape_endpoints_bound {G : Graph} {a b : ℕ} {B : Set ℕ} {vs : List ℕ}
    (h : IsEscapePath G {b} {a} B vs) : a < G.n ∧ b < G.n := by
  have ha : vs.headD 0 = a := h.2.2.2.1
  have hb : vs.getLastD 0 = b := h.2.2.2.2.1
  simpa only [ha, hb] using flatEscapePath_endpoints_bound h

end

end MinorDecomp.Wall
