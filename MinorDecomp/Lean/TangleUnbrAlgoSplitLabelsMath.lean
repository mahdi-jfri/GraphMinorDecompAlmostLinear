module

public import MinorDecomp.Lean.TangleUnbrAlgoSplitLabels
import MinorDecomp.Lean.HGraphStore
import MinorDecomp.Lean.TangleUnbrAlgoCopyLabelData
import Mathlib.Data.List.GetD

/-!
# Meaning of the moved-edge reverse-label updates

The reverse-label scatter writes the local position of every moved arena
edge. A duplicate-free moved prefix makes every such lookup equal to its
position. Entries outside the moved prefix stay unchanged. These facts
connect the exact array update to the chipping loop's edge-label invariant.
-/

public section

namespace MinorDecomp

private theorem take_succ_getD {A : List ℕ} {n : ℕ} (hn : n < A.length) :
    A.take (n+1) = A.take n ++ [A.getD n 0] := by
  rw [List.take_add_one,List.getElem?_eq_getElem hn,Option.toList_some,
    List.getD_eq_getElem A 0 hn]

private theorem prefix_getD_inj {A : List ℕ} {n i j : ℕ} (hn : n ≤ A.length)
    (hnd : (A.take n).Nodup) (hi : i < n) (hj : j < n)
    (heq : A.getD i 0 = A.getD j 0) : i = j := by
  have hLen : (A.take n).length = n := by rw [List.length_take,Nat.min_eq_left hn]
  have hget (k : ℕ) (hk : k < n) : (A.take n).getD k 0 = A.getD k 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [hLen]; exact hk),
      List.getD_eq_getElem A 0 (lt_of_lt_of_le hk hn)]
    exact List.getElem_take
  apply connChipCopy_getD_injOn hnd
    (Finset.mem_range.mpr (by rw [hLen]; exact hi))
    (Finset.mem_range.mpr (by rw [hLen]; exact hj))
  dsimp only
  rwa [hget i hi,hget j hj]

/-- Reverse entries outside the moved prefix retain their old values. -/
theorem connChipSplitInversePrefix_getD_of_not_mem {R A : List ℕ} {n v : ℕ}
    (hn : n ≤ A.length) (hv : v ∉ A.take n) :
    (connChipSplitInversePrefix R A n).getD v 0 = R.getD v 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < A.length := lt_of_lt_of_le (Nat.lt_succ_self n) hn
    rw [take_succ_getD hn',List.mem_append,not_or] at hv
    have hne : A.getD n 0 ≠ v := fun h => hv.2 (by simp only [List.mem_singleton]; exact h.symm)
    rw [connChipSplitInversePrefix,hg_getD_set_ne hne]
    exact ih (Nat.le_trans (Nat.le_succ n) hn) hv.1

/-- For a duplicate-free moved prefix, each reverse lookup gives the
consecutive local edge index assigned by child copying. -/
theorem connChipSplitInversePrefix_getD {R A : List ℕ} {n i : ℕ}
    (hn : n ≤ A.length) (hnd : (A.take n).Nodup)
    (hidx : ∀ j < n, A.getD j 0 < R.length) (hi : i < n) :
    (connChipSplitInversePrefix R A n).getD (A.getD i 0) 0 = i := by
  induction n generalizing i with
  | zero => wr_omega
  | succ n ih =>
    by_cases hieq : i = n
    · subst i
      rw [connChipSplitInversePrefix,hg_getD_set_self]
      rw [connChipSplitInversePrefix_length]
      exact hidx n (Nat.lt_succ_self n)
    · have hi' : i < n := by wr_omega
      have hne : A.getD n 0 ≠ A.getD i 0 := fun heq => hieq
        (prefix_getD_inj hn hnd (Nat.lt_succ_self n) hi heq).symm
      rw [connChipSplitInversePrefix,hg_getD_set_ne hne]
      have hndTake : ((A.take (n+1)).take n).Nodup := hnd.take
      have hnd' : (A.take n).Nodup := by
        simpa only [List.take_take,Nat.min_eq_left (Nat.le_succ n)] using hndTake
      exact ih (Nat.le_trans (Nat.le_succ n) hn) hnd'
        (fun j hj => hidx j (Nat.lt_succ_of_lt hj)) hi'

/-- Installing the two boundary labels makes the child's boundary reverse
lookup equal to its new local edge index. -/
theorem connChipSplitLabels_child_reverse {R A : List ℕ} {n pLocal pArena cArena : ℕ}
    (hc : cArena < R.length) :
    (((connChipSplitInversePrefix R A n).set pArena pLocal).set cArena n).getD cArena 0 = n := by
  apply hg_getD_set_self
  rwa [List.length_set,connChipSplitInversePrefix_length]

/-- The remaining torso's new boundary reverse lookup survives the child's
boundary write because the two arena IDs are distinct. -/
theorem connChipSplitLabels_parent_reverse {R A : List ℕ} {n pLocal pArena cArena : ℕ}
    (hp : pArena < R.length) (hne : cArena ≠ pArena) :
    (((connChipSplitInversePrefix R A n).set pArena pLocal).set cArena n).getD pArena 0 = pLocal := by
  rw [hg_getD_set_ne hne]
  apply hg_getD_set_self
  rwa [connChipSplitInversePrefix_length]

/-- Neither new boundary write changes the reverse lookup of a moved edge
whose arena ID differs from both boundary IDs. -/
theorem connChipSplitLabels_moved_reverse {R A : List ℕ} {n i pLocal pArena cArena : ℕ}
    (hn : n ≤ A.length) (hnd : (A.take n).Nodup)
    (hidx : ∀ j < n, A.getD j 0 < R.length) (hi : i < n)
    (hp : pArena ≠ A.getD i 0) (hc : cArena ≠ A.getD i 0) :
    (((connChipSplitInversePrefix R A n).set pArena pLocal).set cArena n).getD (A.getD i 0) 0 = i := by
  rw [hg_getD_set_ne hc,hg_getD_set_ne hp]
  exact connChipSplitInversePrefix_getD hn hnd hidx hi

/-- Old reverse labels outside the moved prefix and both new boundary IDs
are unchanged by the complete split-label update. -/
theorem connChipSplitLabels_old_reverse {R A : List ℕ} {n v pLocal pArena cArena : ℕ}
    (hn : n ≤ A.length) (hv : v ∉ A.take n) (hp : pArena ≠ v) (hc : cArena ≠ v) :
    (((connChipSplitInversePrefix R A n).set pArena pLocal).set cArena n).getD v 0 = R.getD v 0 := by
  rw [hg_getD_set_ne hc,hg_getD_set_ne hp]
  exact connChipSplitInversePrefix_getD_of_not_mem hn hv

/-- The child's old-edge prefix has precisely the arena labels returned by
the stored split, and the appended boundary write leaves that prefix intact. -/
theorem connChipSplitLabels_child_forward {A D : List ℕ} {n i cArena : ℕ}
    (hn : n ≤ A.length) (hi : i < n) :
    ((A.take n ++ D.drop n).set n cArena).getD i 0 = A.getD i 0 := by
  rw [hg_getD_set_ne (Nat.ne_of_gt hi)]
  have hi' : i < (A.take n).length := by rw [List.length_take,Nat.min_eq_left hn]; exact hi
  rw [List.getD_append _ _ _ _ hi',List.getD_eq_getElem _ _ hi',
    List.getD_eq_getElem A 0 (lt_of_lt_of_le hi hn)]
  exact List.getElem_take

/-- The child's next local edge holds its new arena boundary ID. -/
theorem connChipSplitLabels_child_boundary {A D : List ℕ} {n cArena : ℕ}
    (hn : n ≤ A.length) (hD : n < D.length) :
    ((A.take n ++ D.drop n).set n cArena).getD n 0 = cArena := by
  apply hg_getD_set_self
  simp only [List.length_append,List.length_take,Nat.min_eq_left hn,List.length_drop]
  wr_omega

end MinorDecomp
