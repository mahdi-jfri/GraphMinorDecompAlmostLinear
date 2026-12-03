module

public import MinorDecomp.Drivers.GrowChildPrepare
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Sizing one child of Grow

Read the two offsets for each of the boundary, private vertex, and edge
lists. Their differences give the size of the child's input block.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Read the size of a child's input block from its bucket offsets (Lemma 5.2). -/
wram_def growChildSize (no, vo, eo, c) {
  lo := mem[no + c]
  b := mem[no + c + 1] - lo
  vlo := mem[vo + c]
  u := mem[vo + c + 1] - vlo
  elo := mem[eo + c]
  m := mem[eo + c + 1] - elo
  n := b + u
  return 2 + (m + m) + n + b + n
}

def growChildSizeSpec (w : ℕ) :
    Spec ((ℕ → List ℕ) × (ℕ → List ℕ) × (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun (N, V, E, count, c) args => ⨆ (no : ℕ) (vo : ℕ) (eo : ℕ),
    ⌜args = [no, vo, eo, c] ∧ c < count ∧
      growChildInputWords (N c).length (V c).length (E c).length < 2 ^ w⌝ *
    Assn.list no (offsets count N) * Assn.list vo (offsets (count + 1) V) *
    Assn.list eo (offsets (count + 1) E)
  post := fun (N, V, E, count, c) args ret => ⨆ (no : ℕ) (vo : ℕ) (eo : ℕ),
    ⌜args = [no, vo, eo, c] ∧
      ret = growChildInputWords (N c).length (V c).length (E c).length⌝ *
    Assn.list no (offsets count N) * Assn.list vo (offsets (count + 1) V) *
    Assn.list eo (offsets (count + 1) E)

/-- The workspace size is computed in constant time without scanning any bucket. -/
theorem growChildSize_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some growChildSize) :
    Meets w p f ((growChildSizeSpec w).withCost fun _ _ => 150) := by
  sep_enter ⟨N, V, E, count, c⟩ with hc hfit
  have hc' : c < count + 1 := by wr_omega
  have hnlen := length_offsets count N
  have hvlen := length_offsets (count + 1) V
  have helen := length_offsets (count + 1) E
  have hN := grow_offsets_getElem_start count N hc
  have hV := grow_offsets_getElem_start (count + 1) V hc'
  have hE := grow_offsets_getElem_start (count + 1) E hc'
  unfold growChildInputWords at hfit
  dsimp only at hfit
  sep_step
  rw [hN.1] at hlo
  rw [hlo]
  sep_step
  rw [hN.2, Nat.add_sub_cancel_left] at hb
  rw [hb]
  sep_step
  rw [hV.1] at hvlo
  rw [hvlo]
  sep_step
  rw [hV.2, Nat.add_sub_cancel_left] at hu
  rw [hu]
  sep_step
  rw [hE.1] at helo
  rw [helo]
  sep_step
  rw [hE.2, Nat.add_sub_cancel_left] at hm
  rw [hm]
  sep_step
  rw [hn]
  sep_run

end MinorDecomp
