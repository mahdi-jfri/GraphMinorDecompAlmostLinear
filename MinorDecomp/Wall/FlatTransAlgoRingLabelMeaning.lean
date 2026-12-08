module

public import MinorDecomp.Wall.FlatTransAlgoRingLabels
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Meaning of the outer-cycle label scan

A column's assigned arc starts with one of its contacts and continues until
the next contact. While the scan remains in that arc, every original nonzero
label is the same column label. The carried value is therefore that label.
Since a cycle has no repeated vertex, later writes preserve each completed arc.
-/

namespace MinorDecomp.Wall

public section

/-- After a nonzero contact label, zeros and repeated occurrences of that
same label preserve the carried value throughout the arc. -/
theorem flatRingLabelCarry_arc (ring labels : List ℕ) (a label : ℕ)
    (hne : label ≠ 0) (hstart : labels.getD (ring.getD a 0) 0 = label) :
    ∀ t, (∀ j < t, labels.getD (ring.getD (a + j + 1) 0) 0 = 0 ∨
      labels.getD (ring.getD (a + j + 1) 0) 0 = label) →
      flatRingLabelCarry ring labels (a + t + 1) = label := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.add_zero, flatRingLabelCarry_succ, hstart]
    exact ite_eq_left hne
  | succ t ih =>
    intro hsame
    have hprev := ih (fun j hj => hsame j (by wr_omega))
    have hcurrent := hsame t (Nat.lt_succ_self t)
    have hindex : a + (t + 1) + 1 = (a + t + 1) + 1 := by wr_omega
    rw [hindex, flatRingLabelCarry_succ]
    rcases hcurrent with hzero | heq
    · simp only [hzero, ne_self_iff_false, ↓reduceIte, hprev]
    · simp only [heq]
      exact ite_eq_left hne

/-- On a cycle without repeated vertices, the completed scan stores the carried
value at each visited vertex, unaffected by all later writes. -/
theorem flatRingLabelsPrefix_getD (ring labels initial : List ℕ) (hnd : ring.Nodup)
    {i : ℕ} (hi : i < ring.length) (hbound : ring.getD i 0 < initial.length) :
    ∀ k, i < k → k ≤ ring.length →
      (flatRingLabelsPrefix ring labels initial k).getD (ring.getD i 0) 0 =
        flatRingLabelCarry ring labels (i + 1) := by
  intro k
  induction k with
  | zero => intro hik; wr_omega
  | succ k ih =>
    intro hik hk
    have hkRing : k < ring.length := by wr_omega
    have hlen := flatRingLabelsPrefix_length ring labels initial k
    by_cases heq : i = k
    · subst i
      rw [flatRingLabelsPrefix, List.getD_eq_getElem _ _ (by
        rw [List.length_set, hlen]
        exact hbound), List.getElem_set_self]
    · have hneq : ring.getD k 0 ≠ ring.getD i 0 := by
        intro h
        rw [List.getD_eq_getElem _ _ hkRing, List.getD_eq_getElem _ _ hi] at h
        exact heq ((hnd.getElem_inj_iff.mp h).symm)
      rw [flatRingLabelsPrefix, List.getD_eq_getElem _ _ (by
        rw [List.length_set, hlen]
        exact hbound), List.getElem_set_ne (by wr_omega),
        ← List.getD_eq_getElem _ 0 (by wr_omega)]
      exact ih (by wr_omega) (by wr_omega)

/-- Each final arc entry has its nonzero column label. -/
theorem flatRingLabels_arc (ring labels initial : List ℕ) (hnd : ring.Nodup)
    (a t label : ℕ) (hne : label ≠ 0) (hstart : labels.getD (ring.getD a 0) 0 = label)
    (hsame : ∀ j < t, labels.getD (ring.getD (a + j + 1) 0) 0 = 0 ∨
      labels.getD (ring.getD (a + j + 1) 0) 0 = label)
    (hi : a + t < ring.length) (hbound : ring.getD (a + t) 0 < initial.length) :
    (flatRingLabelsPrefix ring labels initial ring.length).getD (ring.getD (a + t) 0) 0 =
      label := by
  rw [flatRingLabelsPrefix_getD ring labels initial hnd hi hbound ring.length hi (le_refl _)]
  exact flatRingLabelCarry_arc ring labels a label hne hstart t hsame

end

end MinorDecomp.Wall
