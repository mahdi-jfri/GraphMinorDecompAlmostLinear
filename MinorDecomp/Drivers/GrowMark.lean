module

public import MinorDecomp.Drivers.GrowBucketProgram
public import MinorDecomp.Society.OrderedBagsParts
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Marking the centre and incoming boundary

The split output starts with a length-prefixed centre. Mark its vertices
and then the boundary in the same array. The component pass deletes exactly
the union, including when a centre vertex also belongs to the boundary.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Wram

/-- Mark the union of the centre and the incoming boundary in Lemma 5.2. -/
wram_def markGrowCentre (markP : ℕ) (centre, boundary, sizeX, mask) {
  len := mem[centre]
  tmp := markP(centre + 1, len, mask)
  tmp := markP(boundary, sizeX, mask)
  return 0
}

/-- The mask used to find the child components after splitting. -/
def growCentreMask (n : ℕ) (K X : List ℕ) : List ℕ :=
  markListRun (markListRun (List.replicate n 0) K) X

theorem growCentreMask_length (n : ℕ) (K X : List ℕ) :
    (growCentreMask n K X).length = n := by
  simp [growCentreMask, length_markListRun]

/-- The marker array deletes exactly the set (K ∪ X) in the component scan. -/
theorem markSet_growCentreMask {n : ℕ} {K X : List ℕ}
    (hK : ∀ v ∈ K, v < n) (hX : ∀ v ∈ X, v < n) :
    markSet (growCentreMask n K X) = (K.toFinset ∪ X.toFinset : Finset ℕ) := by
  ext v
  change (v < (growCentreMask n K X).length ∧ (growCentreMask n K X).getD v 0 ≠ 0) ↔
    v ∈ K.toFinset ∪ X.toFinset
  rw [growCentreMask_length, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
  have htest (hv : v < n) :
      (growCentreMask n K X).getD v 0 ≠ 0 ↔ v ∈ K ∨ v ∈ X := by
    have hn : v < (List.replicate n (0 : ℕ)).length := by simpa using hv
    have hn' : v < (markListRun (List.replicate n (0 : ℕ)) K).length := by
      rw [length_markListRun]
      exact hn
    change (markListRun (markListRun (List.replicate n (0 : ℕ)) K) X).getD v 0 ≠ 0 ↔ _
    rw [markListRun_getD_ne_zero _ _ hn', markListRun_getD_ne_zero _ _ hn]
    simp
  exact ⟨fun ⟨hv, hm⟩ => (htest hv).mp hm, fun h =>
    have hv := h.elim (hK v) (hX v)
    ⟨hv, (htest hv).mpr h⟩⟩

/-- Marking preserves both encodings and returns the exact union mask. -/
def markGrowCentreSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, K, X) args => ⨆ (k : ℕ) (x : ℕ) (m : ℕ),
    ⌜args = [k, x, X.length, m] ∧ 1 < 2 ^ w ∧ k + (encList K).length < 2 ^ w ∧
      (∀ v ∈ K, v < n) ∧ (∀ v ∈ X, v < n)⌝ *
    Assn.list k (encList K) * Assn.list x X * Assn.list m (List.replicate n 0)
  post := fun (n, K, X) args v => ⨆ (k : ℕ) (x : ℕ) (m : ℕ),
    ⌜args = [k, x, X.length, m] ∧ v = 0⌝ *
    Assn.list k (encList K) * Assn.list x X * Assn.list m (growCentreMask n K X)

/-- Preparing the centre mask takes linear time in the two lists. -/
theorem markGrowCentre_meets {w : ℕ} {p : Program} {f markP : ℕ}
    (hp : p.procs[f]? = some (markGrowCentre markP))
    (hm : p.procs[markP]? = some ordMarkList) :
    Meets w p f ((markGrowCentreSpec w).withCost
      fun t _ => 40 * (t.2.1.length + t.2.2.length) + 100) := by
  have hmark := ordMarkList_meets (w := w) hm
  sep_enter ⟨n, K, X⟩ with hw hfit hK hX
  have hx' : ∀ v ∈ X, v < (markListRun (List.replicate n 0) K).length := by
    simpa [length_markListRun] using hX
  have hk' : ∀ v ∈ K, v < (List.replicate n (0 : ℕ)).length := by simpa using hK
  have henc : encList K = K.length :: K := rfl
  rw [henc]
  have hkfit : k + 1 < 2 ^ w := by simp only [henc, List.length_cons] at hfit; wr_omega
  sep_apply Assn.list_cons k K.length K
  sep_step
  sep_step from (K, List.replicate n 0)
  sep_step from (X, markListRun (List.replicate n 0) K)
  sep_apply (Assn.list_cons k K.length K).symm
  sep_run

end MinorDecomp
