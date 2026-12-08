module

public import MinorDecomp.Wall.FlatTransAlgoLabelTransaction
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Meaning of the transaction-path labels

The inner path segments in GSW Lemma 7.1 belong to disjoint transaction
paths. Labeling one segment therefore cannot overwrite another column's
label. The completed pass has label `j + 1` exactly on the inner segment of
path `j`, with zero reserved for vertices outside the labeled segments.
-/

namespace MinorDecomp.Wall

public section

/-- With disjoint transaction paths, a column label occurs exactly on its
specified inner slice, as soon as that path has been processed. -/
theorem flatLabelTransactionPrefix_column (P : Transaction) (n : ℕ)
    (bounds : ℕ → ℕ × ℕ × ℕ × ℕ)
    (hbound : ∀ k (hk : k < P.paths.length), (bounds k).2.2.2 ≤ (P.paths[k]'hk).verts.length)
    (hdisj : ∀ i (hi : i < P.paths.length) j (hj : j < P.paths.length), i ≠ j →
      ∀ v ∈ (P.paths[i]'hi).verts, v ∉ (P.paths[j]'hj).verts)
    {j v : ℕ} (hj : j < P.paths.length) (hv : v < n) :
    ∀ k, k ≤ P.paths.length →
      ((flatLabelTransactionPrefix P (List.replicate n 0) bounds k).getD v 0 = j + 1 ↔
        j < k ∧ ∃ t < (bounds j).2.2.2 - (bounds j).1,
          (P.paths.getD j ⟨[], []⟩).verts.getD ((bounds j).1 + t) 0 = v) := by
  let hit := fun i => ∃ t < (bounds i).2.2.2 - (bounds i).1,
    (P.paths.getD i ⟨[], []⟩).verts.getD ((bounds i).1 + t) 0 = v
  have hmem (i : ℕ) (hi : i < P.paths.length) (hhit : hit i) :
      v ∈ (P.paths[i]'hi).verts := by
    obtain ⟨t, ht, heq⟩ := hhit
    rw [List.getD_eq_getElem _ _ hi] at heq
    have hidx : (bounds i).1 + t < (P.paths[i]'hi).verts.length := by
      have hb := hbound i hi
      wr_omega
    rw [List.getD_eq_getElem _ _ hidx] at heq
    exact heq ▸ List.getElem_mem hidx
  change ∀ k, k ≤ P.paths.length →
    ((flatLabelTransactionPrefix P (List.replicate n 0) bounds k).getD v 0 = j + 1 ↔ j < k ∧ hit j)
  intro k
  induction k with
  | zero =>
    intro _
    rw [flatLabelTransactionPrefix, List.getD_replicate 0 hv]
    simp only [Nat.not_lt_zero, false_and]
    exact ⟨fun h => Nat.noConfusion h, False.elim⟩
  | succ k ih =>
    intro hk
    have hklt : k < P.paths.length := by wr_omega
    have hprev := ih (by wr_omega)
    have hlen := flatLabelTransactionPrefix_length P (List.replicate n 0) bounds k
    rw [flatLabelTransactionPrefix, flatLabelSlicePrefix_getD _ _ _ _ _ v (by
      rw [hlen, List.length_replicate]
      exact hv)]
    change ((if hit k then k + 1 else
      (flatLabelTransactionPrefix P (List.replicate n 0) bounds k).getD v 0) = j + 1 ↔
        j < k + 1 ∧ hit j)
    by_cases hhit : hit k
    · rw [ite_eq_left hhit]
      by_cases heq : k = j
      · subst k
        exact ⟨fun _ => ⟨Nat.lt_succ_self j, hhit⟩, fun _ => rfl⟩
      · have hmiss : ¬ hit j := by
          intro hhj
          exact hdisj k hklt j hj heq v (hmem k hklt hhit) (hmem j hj hhj)
        simp only [hmiss, and_false, iff_false]
        wr_omega
    · rw [ite_eq_right hhit, hprev]
      constructor
      · rintro ⟨hjk, hhj⟩
        exact ⟨by wr_omega, hhj⟩
      · rintro ⟨hjk, hhj⟩
        have hne : j ≠ k := fun h => hhit (h ▸ hhj)
        exact ⟨by wr_omega, hhj⟩

/-- A prefix of `k` path labels contains only labels from zero through `k`. -/
theorem flatLabelTransactionPrefix_le (P : Transaction) (n : ℕ)
    (bounds : ℕ → ℕ × ℕ × ℕ × ℕ) (k : ℕ) {v : ℕ} (hv : v < n) :
    (flatLabelTransactionPrefix P (List.replicate n 0) bounds k).getD v 0 ≤ k := by
  induction k with
  | zero => rw [flatLabelTransactionPrefix, List.getD_replicate 0 hv]
  | succ k ih =>
    have hlen := flatLabelTransactionPrefix_length P (List.replicate n 0) bounds k
    rw [flatLabelTransactionPrefix, flatLabelSlicePrefix_getD _ _ _ _ _ v (by
      rw [hlen, List.length_replicate]
      exact hv)]
    split
    · exact le_refl _
    · exact Nat.le_succ_of_le ih

end

end MinorDecomp.Wall
