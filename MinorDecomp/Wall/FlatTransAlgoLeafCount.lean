module

public import MinorDecomp.Wall.FlatTransAlgoLeafHistory
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Counting blocked columns from the stored leaves

The first Gallai pass in GSW Lemma 7.1 blocks a leaf column and
its two neighbors. Every recorded column must still contain a leaf. This
file preserves that witness when adding a leaf and bounds the blocked
columns by three times the number of leaves.
-/

namespace MinorDecomp.Wall

public section

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Recording a new leaf preserves a leaf witness for every recorded column. -/
theorem flatLeafColumns_witness_insert {V : Type*} [DecidableEq V] {w : ℕ}
    (parts : Fin w → Finset V) (used : Finset (Fin w)) (leaves : Finset V)
    (hwitness : ∀ i ∈ used, ∃ v ∈ leaves, v ∈ parts i)
    {v : V} {col : Fin w} (hv : v ∈ parts col) :
    ∀ i ∈ insert col used, ∃ u ∈ insert v leaves, u ∈ parts i := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact ⟨v, Finset.mem_insert_self _ _, hv⟩
  · obtain ⟨u, hu, hui⟩ := hwitness i hi
    exact ⟨u, Finset.mem_insert_of_mem hu, hui⟩

/-- Disjoint columns with leaf witnesses are no more numerous than the leaves. -/
theorem flatLeafColumns_card_le {V : Type*} [DecidableEq V] {w : ℕ}
    (parts : Fin w → Finset V) (used : Finset (Fin w)) (leaves : Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (parts i) (parts j))
    (hwitness : ∀ i ∈ used, ∃ v ∈ leaves, v ∈ parts i) :
    used.card ≤ leaves.card := by
  classical
  choose f hfL hfP using fun i : {i // i ∈ used} => hwitness i.1 i.2
  let g : {i // i ∈ used} → {v // v ∈ leaves} := fun i => ⟨f i, hfL i⟩
  apply Finset.card_le_card_of_injective (f := g)
  intro i j hij
  apply Subtype.ext
  by_contra hne
  have heq : f i = f j := congrArg Subtype.val hij
  exact Finset.disjoint_left.mp (hdisj i.1 j.1 hne) (hfP i) (heq ▸ hfP j)

/-- A column has at most three conflicting columns, including itself. -/
theorem flatColumn_conflicts_card_le {w : ℕ} (i : Fin w) :
    ((Finset.univ : Finset (Fin w)).filter fun j => ¬ SeqIndep i j).card ≤ 3 := by
  classical
  let bad := (Finset.univ : Finset (Fin w)).filter fun j => ¬ SeqIndep i j
  let f : Fin w → Fin 3 := fun j =>
    if j.1 + 1 = i.1 then 0 else if j.1 = i.1 then 1 else 2
  have hinj : Set.InjOn f (bad : Set (Fin w)) := by
    intro a ha b hb heq
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    unfold SeqIndep at ha' hb'
    dsimp [f] at heq
    apply Fin.ext
    split_ifs at heq <;> wr_omega
  calc bad.card = (bad.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 3 := by simp

/-- The exact history invariant bounds blocked columns by three per stored leaf. -/
theorem flatLeafHistory_blocked_card_le {w : ℕ} (marks : List ℕ)
    (used : Finset (Fin w))
    (hhistory : ∀ j : Fin w, marks.getD j.1 0 ≠ 0 ↔ ∃ i ∈ used, ¬ SeqIndep i j) :
    ((Finset.univ : Finset (Fin w)).filter fun j => marks.getD j.1 0 ≠ 0).card ≤
      3 * used.card := by
  classical
  have heq : ((Finset.univ : Finset (Fin w)).filter fun j => marks.getD j.1 0 ≠ 0) =
      used.biUnion (fun i => Finset.univ.filter fun j => ¬ SeqIndep i j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact hhistory j
  rw [heq]
  calc (used.biUnion (fun i => Finset.univ.filter fun j => ¬ SeqIndep i j)).card
      ≤ ∑ i ∈ used, (Finset.univ.filter fun j => ¬ SeqIndep i j).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ used, 3 := Finset.sum_le_sum fun i _ => flatColumn_conflicts_card_le i
    _ = 3 * used.card := by simp [Nat.mul_comm]

/-- Fewer than `4q` leaves block fewer than `12q` columns, as required by
one Gallai pass in the proof of GSW Lemma 7.1. -/
theorem flatLeafHistory_blocked_card_lt {V : Type*} [DecidableEq V] {w q : ℕ}
    (parts : Fin w → Finset V) (used : Finset (Fin w)) (leaves : Finset V)
    (marks : List ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (parts i) (parts j))
    (hwitness : ∀ i ∈ used, ∃ v ∈ leaves, v ∈ parts i)
    (hhistory : ∀ j : Fin w, marks.getD j.1 0 ≠ 0 ↔ ∃ i ∈ used, ¬ SeqIndep i j)
    (hsmall : leaves.card < 4 * q) :
    ((Finset.univ : Finset (Fin w)).filter fun j => marks.getD j.1 0 ≠ 0).card <
      12 * q := by
  have hcount := flatLeafHistory_blocked_card_le marks used hhistory
  have hused := flatLeafColumns_card_le parts used leaves hdisj hwitness
  wr_omega

end

end MinorDecomp.Wall
