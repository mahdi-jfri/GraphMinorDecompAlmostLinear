module

public import MinorDecomp.Crooked.Bijection
import Mathlib.Data.List.Rotate

/-!
# Changing the ends of paths (Lemma 11.5)

This file formalizes and proves **Lemma 11.5 (Changing the ends of paths)** from Section 11,
Subsection "Disjoint paths with ordered ends" of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

> **Lemma 11.5 (Changing the ends of paths).**
> Let `m` be an integer at least four. Suppose `m` disjoint paths have ends on two disjoint
> boundary intervals, one on each interval per path, with no pair of mates consecutive among the
> ends. Mark an interior vertex on one path and assign it a fresh cyclic position, where a new arm
> or a society visit supplies its new end. Keeping either end piece is allowed. If both choices
> lose crookedness, this path crosses every other path. With two distinct marks and fresh positions
> one can retain a crooked family of order `m` by a single such restriction, or by taking the two
> disjoint end pieces of the same path and discarding one path from the resulting family.

## Reading of each phrase

* "`m ≥ 4` disjoint paths have ends on two disjoint boundary intervals, one on each interval per
  path, with no pair of mates consecutive among the ends": a list `pairs : List (ℕ × ℕ)` of
  endpoint pairs with `4 ≤ pairs.length` and `IsCrookedPairing Ω pairs` on a cyclic boundary
  `Ω : List ℕ` (`Ω.Nodup`). Here `Ω` carries the cyclic order containing all old ends together with
  any fresh cyclic positions (e.g., all society vertices of a society `(G, Ω)`, or an extended
  cyclic order after inserting new-arm positions).
* "Mark an interior vertex on one path and assign it a fresh cyclic position ... Keeping either end
  piece is allowed": given path index `i : Fin pairs.length` and a fresh cyclic position `x ∈ Ω`
  with `x ∉ pairEnds pairs`, the two single-restriction choices replace `pairs[i] = (u, v)` by
  `(u, x)` (`cropFirst pairs i x`) or by `(x, v)` (`cropSecond pairs i x`).
* "If both choices lose crookedness, this path crosses every other path": if neither
  `cropFirst pairs i x` nor `cropSecond pairs i x` satisfies `IsCrookedPairing Ω`, then for every
  `j : Fin pairs.length` with `j ≠ i`, `Crosses Ω pairs[i].1 pairs[i].2 pairs[j].1 pairs[j].2`.
* "With two distinct marks and fresh positions one can retain a crooked family of order `m` by a
  single such restriction, or by taking the two disjoint end pieces of the same path and discarding
  one path from the resulting family": given two marks `(i₁, x₁)` and `(i₂, x₂)` with `x₁, x₂ ∈ Ω`,
  `x₁, x₂ ∉ pairEnds pairs`, `x₁ ≠ x₂` (ordered along the path when `i₁ = i₂` so `x₁` is nearer to
  `pairs[i₁].1` and `x₂` is nearer to `pairs[i₁].2`), either one of the four single restrictions
  `cropFirst`/ `cropSecond` at `(i₁, x₁)` or `(i₂, x₂)` satisfies `IsCrookedPairing Ω`, or `i₁ = i₂`
  and there exists another path `d ≠ i₁` such that `doubleCropDiscard pairs i₁ d x₁ x₂` (keeping
  both disjoint end pieces `(pairs[i₁].1, x₁)` and `(x₂, pairs[i₁].2)` and discarding path `d`)
  satisfies `IsCrookedPairing Ω`.

The proof follows the paper's proof step by step: write the old blocks as
`a_0, …, a_{m-1}` and `b_0, …, b_{m-1}`, check the two gaps between endpoint blocks in all four
regions (first block, second block, and the two intervening gaps) to classify obstructed marks,
and for two obstructed marks on the unique obstructed path construct the new block split and
discard an untouched path avoiding all four block extremes.

We also include `isCrookedPairing_crop_same_gap`, formalizing the Section 12 observation that two
fresh positions in the same gap among the current ends yield equivalent single-restriction tests.
-/

namespace MinorDecomp

/-! ## Restricting operations on endpoint pairings -/

/-- Single restriction at a fresh position `x` on path `i`, keeping the first end piece
`(pairs[i].1, x)`. -/
@[expose] public def cropFirst (pairs : List (ℕ × ℕ)) (i : Fin pairs.length) (x : ℕ) :
    List (ℕ × ℕ) :=
  pairs.set i.1 (pairs[i].1, x)

/-- Single restriction at a fresh position `x` on path `i`, keeping the second end piece
`(x, pairs[i].2)`. -/
@[expose] public def cropSecond (pairs : List (ℕ × ℕ)) (i : Fin pairs.length) (x : ℕ) :
    List (ℕ × ℕ) :=
  pairs.set i.1 (x, pairs[i].2)

/-- Double restriction on path `p` (keeping both disjoint end pieces `(pairs[p].1, x₁)` and
`(x₂, pairs[p].2)`) while discarding path `d`. -/
@[expose] public def doubleCropDiscard (pairs : List (ℕ × ℕ)) (p d : Fin pairs.length)
    (x₁ x₂ : ℕ) : List (ℕ × ℕ) :=
  ((pairs.set p.1 (pairs[p].1, x₁)).eraseIdx d.1) ++ [(x₂, pairs[p].2)]

/-! ## Rotation index helper and block-split crookedness criterion -/

private theorem idxOf_rotate_shift {L : List ℕ} (hL : L.Nodup) {d : ℕ} (hd : d < L.length)
    {v : ℕ} (hv : v ∈ L) :
    (L.rotate d).idxOf v =
      if d ≤ L.idxOf v then L.idxOf v - d else L.idxOf v + L.length - d := by
  rw [CyclicSublist.idxOf_rotate hL d hv]
  have hvi : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hv
  rw [Nat.mod_eq_of_lt hd]
  split_ifs with hle
  · have h1 : L.idxOf v + (L.length - d) = (L.idxOf v - d) + L.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have h1 : L.idxOf v + (L.length - d) = L.idxOf v + L.length - d := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]

/-- A general block-split criterion for `IsCrookedPairing`: if a rotation `Ω' = Ω.rotate r` has a
threshold `t ≤ Ω.length` separating every pair of `pairs'` across `< t` and `≥ t`, with minimum
and maximum indices `lmin, lmax` on the left (`< t`) and `rmin, rmax` on the right (`≥ t`), and
neither gap pair `{lmin, rmax}` nor `{lmax, rmin}` belongs to `pairs'`, then
`IsCrookedPairing Ω pairs'`. -/
private theorem isCrookedPairing_of_split {Ω : List ℕ} (hΩ : Ω.Nodup) {r : ℕ}
    {Ω' : List ℕ} (hΩ'eq : Ω' = Ω.rotate r) (t : ℕ)
    (ht : t ≤ Ω.length) {pairs' : List (ℕ × ℕ)} (hnd : (pairEnds pairs').Nodup)
    (lmin lmax rmin rmax : ℕ)
    (hsplit : ∀ p ∈ pairs',
      (p.1 ∈ Ω' ∧ Ω'.idxOf p.1 < t ∧ p.2 ∈ Ω' ∧ t ≤ Ω'.idxOf p.2) ∨
      (p.2 ∈ Ω' ∧ Ω'.idxOf p.2 < t ∧ p.1 ∈ Ω' ∧ t ≤ Ω'.idxOf p.1))
    (hlmin_mem : lmin ∈ pairEnds pairs') (hlmin_lt : Ω'.idxOf lmin < t)
    (hlmin_le : ∀ u ∈ pairEnds pairs', Ω'.idxOf u < t → Ω'.idxOf lmin ≤ Ω'.idxOf u)
    (hlmax_mem : lmax ∈ pairEnds pairs') (hlmax_lt : Ω'.idxOf lmax < t)
    (hlmax_ge : ∀ u ∈ pairEnds pairs', Ω'.idxOf u < t → Ω'.idxOf u ≤ Ω'.idxOf lmax)
    (hrmin_mem : rmin ∈ pairEnds pairs') (hrmin_ge : t ≤ Ω'.idxOf rmin)
    (hrmin_le : ∀ v ∈ pairEnds pairs', t ≤ Ω'.idxOf v → Ω'.idxOf rmin ≤ Ω'.idxOf v)
    (hrmax_mem : rmax ∈ pairEnds pairs') (hrmax_ge : t ≤ Ω'.idxOf rmax)
    (hrmax_ge_all : ∀ v ∈ pairEnds pairs', t ≤ Ω'.idxOf v → Ω'.idxOf v ≤ Ω'.idxOf rmax)
    (hgap1 : ∀ p ∈ pairs', s(p.1, p.2) ≠ s(lmin, rmax))
    (hgap2 : ∀ p ∈ pairs', s(p.1, p.2) ≠ s(lmax, rmin)) :
    IsCrookedPairing Ω pairs' := by
  classical
  subst hΩ'eq
  set Ω' := Ω.rotate r
  have hΩ' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  have hlenΩ' : Ω'.length = Ω.length := List.length_rotate Ω r
  have hmemΩ' : ∀ v ∈ pairEnds pairs', v ∈ Ω' := by
    intro v hv
    rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
    · rcases hsplit p hp with ⟨h1, _, _, _⟩ | ⟨_, _, h1, _⟩ <;> exact h1
    · rcases hsplit p hp with ⟨_, _, h2, _⟩ | ⟨h2, _, _, _⟩ <;> exact h2
  let L := (Ω'.take t).filter fun v => decide (v ∈ pairEnds pairs')
  let R := (Ω'.drop t).filter fun v => decide (v ∈ pairEnds pairs')
  have hLR_sub : (L ++ R).Sublist Ω' := by
    rw [← List.take_append_drop t Ω']
    exact List.filter_sublist.append List.filter_sublist
  have hLR_cyc : CyclicSublist (L ++ R) Ω := ⟨r, hLR_sub⟩
  have hLR_nodup : (L ++ R).Nodup := hLR_cyc.nodup hΩ
  have hL_mem : ∀ v, v ∈ L ↔ v ∈ pairEnds pairs' ∧ Ω'.idxOf v < t := by
    intro v
    simp only [L, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hvtake, hvpe⟩
      refine ⟨hvpe, ?_⟩
      rcases List.mem_iff_getElem.mp hvtake with ⟨j, hj, rfl⟩
      have hj' : j < Ω'.length := by
        have := List.length_take_le t Ω'; omega
      have hjt : j < t := by
        have : (Ω'.take t).length = t := by rw [List.length_take, hlenΩ']; omega
        omega
      have hget : (Ω'.take t)[j]'hj = Ω'[j]'hj' := List.getElem_take
      rw [hget, List.Nodup.idxOf_getElem hΩ' j hj']
      exact hjt
    · rintro ⟨hvpe, hvlt⟩
      refine ⟨?_, hvpe⟩
      have hvΩ' := hmemΩ' v hvpe
      have hjt : Ω'.idxOf v < (Ω'.take t).length := by
        rw [List.length_take, hlenΩ']; omega
      have hget : (Ω'.take t)[Ω'.idxOf v]'hjt = v := by
        rw [List.getElem_take, List.getElem_idxOf]
      rw [← hget]
      exact List.getElem_mem hjt
  have hR_mem : ∀ v, v ∈ R ↔ v ∈ pairEnds pairs' ∧ t ≤ Ω'.idxOf v := by
    intro v
    simp only [R, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hvdrop, hvpe⟩
      refine ⟨hvpe, ?_⟩
      rcases List.mem_iff_getElem.mp hvdrop with ⟨j, hj, rfl⟩
      have hj' : t + j < Ω'.length := by
        rw [List.length_drop] at hj; omega
      have hget : (Ω'.drop t)[j]'hj = Ω'[t + j]'hj' := List.getElem_drop
      rw [hget, List.Nodup.idxOf_getElem hΩ' (t + j) hj']
      omega
    · rintro ⟨hvpe, hvge⟩
      refine ⟨?_, hvpe⟩
      have hvΩ' := hmemΩ' v hvpe
      have hvi : Ω'.idxOf v < Ω'.length := List.idxOf_lt_length_iff.mpr hvΩ'
      have hj : Ω'.idxOf v - t < (Ω'.drop t).length := by
        rw [List.length_drop]; omega
      have hget : (Ω'.drop t)[Ω'.idxOf v - t]'hj = v := by
        rw [List.getElem_drop]
        have hadd : t + (Ω'.idxOf v - t) = Ω'.idxOf v := by omega
        simp only [hadd, List.getElem_idxOf]
      rw [← hget]
      exact List.getElem_mem hj
  have hLR_ends : ∀ z, z ∈ pairEnds pairs' ↔ z ∈ L ++ R := by
    intro z
    rw [List.mem_append, hL_mem, hR_mem]
    by_cases hlt : Ω'.idxOf z < t
    · simp [hlt, show ¬ t ≤ Ω'.idxOf z by omega]
    · simp [hlt, show t ≤ Ω'.idxOf z by omega]
  -- Part 1: `IsTwoBankPairing Ω pairs'`
  have htb : IsTwoBankPairing Ω pairs' := by
    rcases hLR_cyc.exists_disjoint_segments hΩ with ⟨A, B, hA, hB, hdisj, hmemA, hmemB⟩
    refine ⟨hnd, A, B, hA, hB, hdisj, fun p hp => ?_⟩
    have hp1 : p.1 ∈ pairEnds pairs' := mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩
    have hp2 : p.2 ∈ pairEnds pairs' := mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩
    rcases hsplit p hp with ⟨_, h1lt, _, h2ge⟩ | ⟨_, h2lt, _, h1ge⟩
    · left; exact ⟨hmemA _ ((hL_mem _).mpr ⟨hp1, h1lt⟩), hmemB _ ((hR_mem _).mpr ⟨hp2, h2ge⟩)⟩
    · right; exact ⟨hmemB _ ((hR_mem _).mpr ⟨hp1, h1ge⟩), hmemA _ ((hL_mem _).mpr ⟨hp2, h2lt⟩)⟩
  -- Identify the four boundary elements of `L` and `R`
  have hL_pos : 0 < L.length := List.length_pos_of_mem ((hL_mem lmin).mpr ⟨hlmin_mem, hlmin_lt⟩)
  have hR_pos : 0 < R.length := List.length_pos_of_mem ((hR_mem rmin).mpr ⟨hrmin_mem, hrmin_ge⟩)
  have hL_sub : L.Sublist Ω' := List.filter_sublist.trans (List.take_sublist t Ω')
  have hR_sub : R.Sublist Ω' := List.filter_sublist.trans (List.drop_sublist t Ω')
  have hL_mono := CyclicSublist.sublist_idxOf_strictMono hL_sub hΩ'
  have hR_mono := CyclicSublist.sublist_idxOf_strictMono hR_sub hΩ'
  have hL_zero : L[0]'hL_pos = lmin := by
    have hmem0 : L[0]'hL_pos ∈ L := List.getElem_mem hL_pos
    have hmem_lm : lmin ∈ L := (hL_mem lmin).mpr ⟨hlmin_mem, hlmin_lt⟩
    rcases List.mem_iff_getElem.mp hmem_lm with ⟨j, hj, hjeq⟩
    by_cases hj0 : j = 0
    · subst hj0; exact hjeq
    · have hlt := hL_mono 0 j hL_pos hj (by omega)
      have hle := hlmin_le (L[0]'hL_pos) ((hL_mem _).mp hmem0).1 ((hL_mem _).mp hmem0).2
      rw [hjeq] at hlt
      omega
  have hL_last : L[L.length - 1]'(by omega) = lmax := by
    have hmemL : L[L.length - 1]'(by omega) ∈ L := List.getElem_mem (by omega)
    have hmem_lm : lmax ∈ L := (hL_mem lmax).mpr ⟨hlmax_mem, hlmax_lt⟩
    rcases List.mem_iff_getElem.mp hmem_lm with ⟨j, hj, hjeq⟩
    by_cases hjl : j = L.length - 1
    · subst hjl; exact hjeq
    · have hlt := hL_mono j (L.length - 1) hj (by omega) (by omega)
      have hle := hlmax_ge (L[L.length - 1]'(by omega)) ((hL_mem _).mp hmemL).1 ((hL_mem _).mp hmemL).2
      rw [hjeq] at hlt
      omega
  have hR_zero : R[0]'hR_pos = rmin := by
    have hmem0 : R[0]'hR_pos ∈ R := List.getElem_mem hR_pos
    have hmem_rm : rmin ∈ R := (hR_mem rmin).mpr ⟨hrmin_mem, hrmin_ge⟩
    rcases List.mem_iff_getElem.mp hmem_rm with ⟨j, hj, hjeq⟩
    by_cases hj0 : j = 0
    · subst hj0; exact hjeq
    · have hlt := hR_mono 0 j hR_pos hj (by omega)
      have hle := hrmin_le (R[0]'hR_pos) ((hR_mem _).mp hmem0).1 ((hR_mem _).mp hmem0).2
      rw [hjeq] at hlt
      omega
  have hR_last : R[R.length - 1]'(by omega) = rmax := by
    have hmemR : R[R.length - 1]'(by omega) ∈ R := List.getElem_mem (by omega)
    have hmem_rm : rmax ∈ R := (hR_mem rmax).mpr ⟨hrmax_mem, hrmax_ge⟩
    rcases List.mem_iff_getElem.mp hmem_rm with ⟨j, hj, hjeq⟩
    by_cases hjl : j = R.length - 1
    · subst hjl; exact hjeq
    · have hlt := hR_mono j (R.length - 1) hj (by omega) (by omega)
      have hle := hrmax_ge_all (R[R.length - 1]'(by omega)) ((hR_mem _).mp hmemR).1
        ((hR_mem _).mp hmemR).2
      rw [hjeq] at hlt
      omega
  -- Part 2: `IsCrookedPairs Ω pairs'`
  refine ⟨htb, fun p hp hconsec => ?_⟩
  have hp1_pe : p.1 ∈ pairEnds pairs' := mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩
  have hp2_pe : p.2 ∈ pairEnds pairs' := mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩
  have hp1_LR : p.1 ∈ L ++ R := (hLR_ends p.1).mp hp1_pe
  have hp2_LR : p.2 ∈ L ++ R := (hLR_ends p.2).mp hp2_pe
  have hpne : p.1 ≠ p.2 := htb.fst_ne_snd hp
  rw [hLR_cyc.consecutiveIn_iff hΩ hLR_ends hp1_LR hp2_LR,
    consecutiveIn_self_iff hLR_nodup hp1_LR hp2_LR hpne] at hconsec
  -- Helper: if `u ∈ L` and `v ∈ R` are cyclically adjacent in `L ++ R`, then `{u, v}` is a gap pair
  have hcheck : ∀ {u v : ℕ}, u ∈ L → v ∈ R →
      ((L ++ R).idxOf u + 1) % (L ++ R).length = (L ++ R).idxOf v ∨
      ((L ++ R).idxOf v + 1) % (L ++ R).length = (L ++ R).idxOf u →
      (u = lmax ∧ v = rmin) ∨ (u = lmin ∧ v = rmax) := by
    intro u v hu hv hadj
    have hLnd : L.Nodup := (List.nodup_append.mp hLR_nodup).1
    have hRnd : R.Nodup := (List.nodup_append.mp hLR_nodup).2.1
    have hu_idx : (L ++ R).idxOf u = L.idxOf u := by
      have hlt : L.idxOf u < L.length := List.idxOf_lt_length_iff.mpr hu
      have hlt' : L.idxOf u < (L ++ R).length := by simp; omega
      have hget : (L ++ R)[L.idxOf u]'hlt' = u := by
        rw [List.getElem_append_left hlt, List.getElem_idxOf]
      have := List.Nodup.idxOf_getElem hLR_nodup (L.idxOf u) hlt'
      rwa [hget] at this
    have hv_idx : (L ++ R).idxOf v = L.length + R.idxOf v := by
      have hlt : R.idxOf v < R.length := List.idxOf_lt_length_iff.mpr hv
      have hlt' : L.length + R.idxOf v < (L ++ R).length := by simp; omega
      have hget : (L ++ R)[L.length + R.idxOf v]'hlt' = v := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp [List.getElem_idxOf]
      have := List.Nodup.idxOf_getElem hLR_nodup (L.length + R.idxOf v) hlt'
      rwa [hget] at this
    rw [hu_idx, hv_idx, List.length_append] at hadj
    have hu_lt : L.idxOf u < L.length := List.idxOf_lt_length_iff.mpr hu
    have hv_lt : R.idxOf v < R.length := List.idxOf_lt_length_iff.mpr hv
    rcases hadj with h1 | h2
    · rw [Nat.mod_eq_of_lt (by omega)] at h1
      left
      have hu_eq : L.idxOf u = L.length - 1 := by omega
      have hv_eq : R.idxOf v = 0 := by omega
      constructor
      · have := List.getElem_idxOf hu_lt; simp only [hu_eq, hL_last] at this; exact this.symm
      · have := List.getElem_idxOf hv_lt; simp only [hv_eq, hR_zero] at this; exact this.symm
    · right
      by_cases htop : L.length + R.idxOf v + 1 < L.length + R.length
      · rw [Nat.mod_eq_of_lt htop] at h2; omega
      · have hsum : L.length + R.idxOf v + 1 = L.length + R.length := by omega
        rw [hsum, Nat.mod_self] at h2
        have hu_eq : L.idxOf u = 0 := h2.symm
        have hv_eq : R.idxOf v = R.length - 1 := by omega
        constructor
        · have := List.getElem_idxOf hu_lt; simp only [hu_eq, hL_zero] at this; exact this.symm
        · have := List.getElem_idxOf hv_lt; simp only [hv_eq, hR_last] at this; exact this.symm
  rcases hsplit p hp with ⟨_, h1lt, _, h2ge⟩ | ⟨_, h2lt, _, h1ge⟩
  · rcases hcheck ((hL_mem _).mpr ⟨hp1_pe, h1lt⟩) ((hR_mem _).mpr ⟨hp2_pe, h2ge⟩) hconsec with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hgap2 p hp (by rw [h1, h2])
    · exact hgap1 p hp (by rw [h1, h2])
  · rcases hcheck ((hL_mem _).mpr ⟨hp2_pe, h2lt⟩) ((hR_mem _).mpr ⟨hp1_pe, h1ge⟩) hconsec.symm with
      ⟨h2, h1⟩ | ⟨h2, h1⟩
    · exact hgap2 p hp (by rw [h1, h2, Sym2.eq_swap])
    · exact hgap1 p hp (by rw [h1, h2, Sym2.eq_swap])

/-! ## Canonical rotation for two consecutive ordered boundaries -/

private theorem sublist_drop_of_head {x : ℕ} {xs L : List ℕ} (h : (x :: xs).Sublist L) :
    (x :: xs).Sublist (L.drop (L.idxOf x)) := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy; simp [h]
    · rw [List.idxOf_cons_ne _ hxy, List.drop_succ_cons]
      cases h with
      | cons _ h' => exact ih h'
      | cons_cons _ _ => exact (hxy rfl).elim

/-- Rotate `Ω` so that `a 0` lies at index `0` and `a 0, …, a (m-1), b 0, …, b (m-1)` appear in
strictly increasing index order. -/
private theorem exists_canonical_rotation {m : ℕ} (hm : 1 ≤ m) {Ω : List ℕ} (hΩ : Ω.Nodup)
    (a b : Fin m → ℕ) (hord : CyclicSublist (List.ofFn a ++ List.ofFn b) Ω) :
    ∃ r,
      (List.ofFn a ++ List.ofFn b).Sublist (Ω.rotate r) ∧
      (Ω.rotate r).idxOf (a ⟨0, by omega⟩) = 0 ∧
      (∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (a j)) ∧
      (∀ i j : Fin m, (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (b j)) ∧
      (∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (b i) < (Ω.rotate r).idxOf (b j)) := by
  rcases hord with ⟨r₀, hr₀⟩
  set L := Ω.rotate r₀
  have hL_nodup : L.Nodup := List.nodup_rotate.mpr hΩ
  set xs := List.ofFn a ++ List.ofFn b
  have hxs_len : xs.length = 2 * m := by simp [xs]; omega
  have hxs_head : xs = a ⟨0, by omega⟩ :: xs.tail := by
    cases h : xs with
    | nil => simp [h] at hxs_len; omega
    | cons y ys =>
      have h0 : xs[0]'(by omega) = a ⟨0, by omega⟩ := by
        simp [xs, List.getElem_append_left (show 0 < (List.ofFn a).length by simp; omega)]
      simp only [h, List.getElem_cons_zero] at h0
      simp [h0]
  have hdrop : xs.Sublist (L.drop (L.idxOf (a ⟨0, by omega⟩))) := by
    rw [hxs_head] at hr₀ ⊢
    exact sublist_drop_of_head hr₀
  set p₀ := L.idxOf (a ⟨0, by omega⟩)
  have ha0_mem : a ⟨0, by omega⟩ ∈ L := hr₀.subset (by rw [hxs_head]; exact List.mem_cons_self)
  have hp₀_lt : p₀ < L.length := List.idxOf_lt_length_iff.mpr ha0_mem
  have hsub_rot : xs.Sublist (Ω.rotate (r₀ + p₀)) := by
    rw [← List.rotate_rotate]
    have hrot : L.rotate p₀ = L.drop p₀ ++ L.take p₀ :=
      List.rotate_eq_drop_append_take (le_of_lt hp₀_lt)
    rw [hrot]
    exact hdrop.trans (List.sublist_append_left _ _)
  have hrot_nodup : (Ω.rotate (r₀ + p₀)).Nodup := List.nodup_rotate.mpr hΩ
  have hmono := CyclicSublist.sublist_idxOf_strictMono hsub_rot hrot_nodup
  have ha0_idx : (Ω.rotate (r₀ + p₀)).idxOf (a ⟨0, by omega⟩) = 0 := by
    have hpos : 0 < (Ω.rotate (r₀ + p₀)).length := by
      rw [List.length_rotate]; exact List.length_pos_of_mem (List.mem_rotate.mp ha0_mem)
    have hget : (Ω.rotate (r₀ + p₀))[0]'hpos = a ⟨0, by omega⟩ := by
      have hrot_eq : Ω.rotate (r₀ + p₀) = L.drop p₀ ++ L.take p₀ := by
        rw [← List.rotate_rotate]
        exact List.rotate_eq_drop_append_take (le_of_lt hp₀_lt)
      have h0 : 0 < (L.drop p₀).length := by simp; omega
      have h1 : (L.drop p₀ ++ L.take p₀)[0]'(by simp; omega) = a ⟨0, by omega⟩ := by
        simp only [List.getElem_append_left h0, List.getElem_drop, Nat.add_zero]
        exact List.getElem_idxOf hp₀_lt
      rw [List.getElem_of_eq hrot_eq]
      exact h1
    have := List.Nodup.idxOf_getElem hrot_nodup 0 hpos
    rwa [hget] at this
  have hget_a : ∀ i : Fin m, xs[i.1]'(by omega) = a i := fun i => by
    simp [xs, List.getElem_append_left (show i.1 < (List.ofFn a).length by simp)]
  have hget_b : ∀ j : Fin m, xs[m + j.1]'(by omega) = b j := fun j => by
    simp [xs, List.getElem_append_right (show (List.ofFn a).length ≤ m + j.1 by simp)]
  refine ⟨r₀ + p₀, hsub_rot, ha0_idx, ?_, ?_, ?_⟩
  · intro i j hij
    have := hmono i.1 j.1 (by omega) (by omega) hij
    rwa [hget_a i, hget_a j] at this
  · intro i j
    have := hmono i.1 (m + j.1) (by omega) (by omega) (by omega)
    rwa [hget_a i, hget_b j] at this
  · intro i j hij
    have := hmono (m + i.1) (m + j.1) (by omega) (by omega) (by omega)
    rwa [hget_b i, hget_b j] at this

/-! ## Helper lemmas for `cropFirst`, `cropSecond` and `doubleCropDiscard` on `bijectionPairs` -/

private theorem mem_cropFirst_iff {pairs : List (ℕ × ℕ)} {i : Fin pairs.length} {x : ℕ}
    {p : ℕ × ℕ} :
    p ∈ cropFirst pairs i x ↔
      p = (pairs[i].1, x) ∨ ∃ k : Fin pairs.length, k ≠ i ∧ p = pairs[k] := by
  simp only [cropFirst, List.mem_iff_getElem, List.length_set]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hki : k = i.1
    · left; subst hki; simp
    · right; refine ⟨⟨k, hk⟩, fun heq => hki (congrArg Fin.val heq), ?_⟩
      simp [List.getElem_set_ne (Ne.symm hki)]
  · rintro (rfl | ⟨k, hki, rfl⟩)
    · exact ⟨i.1, i.2, by simp⟩
    · refine ⟨k.1, k.2, ?_⟩
      simp [List.getElem_set_ne (fun h => hki (Fin.ext h.symm))]

private theorem mem_cropSecond_iff {pairs : List (ℕ × ℕ)} {i : Fin pairs.length} {x : ℕ}
    {p : ℕ × ℕ} :
    p ∈ cropSecond pairs i x ↔
      p = (x, pairs[i].2) ∨ ∃ k : Fin pairs.length, k ≠ i ∧ p = pairs[k] := by
  simp only [cropSecond, List.mem_iff_getElem, List.length_set]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hki : k = i.1
    · left; subst hki; simp
    · right; refine ⟨⟨k, hk⟩, fun heq => hki (congrArg Fin.val heq), ?_⟩
      simp [List.getElem_set_ne (Ne.symm hki)]
  · rintro (rfl | ⟨k, hki, rfl⟩)
    · exact ⟨i.1, i.2, by simp⟩
    · refine ⟨k.1, k.2, ?_⟩
      simp [List.getElem_set_ne (fun h => hki (Fin.ext h.symm))]

private theorem pairEnds_cropFirst_nodup {pairs : List (ℕ × ℕ)} (hnd : (pairEnds pairs).Nodup)
    (i : Fin pairs.length) {x : ℕ} (hx : x ∉ pairEnds pairs) :
    (pairEnds (cropFirst pairs i x)).Nodup := by
  have h1 := List.nodup_flatMap.mp hnd
  rw [pairEnds, List.nodup_flatMap]
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases mem_cropFirst_iff.mp hp with rfl | ⟨k, _, rfl⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_self, and_true]
      intro heq
      exact hx (heq ▸ mem_pairEnds_iff.mpr ⟨pairs[i], List.getElem_mem i.2, Or.inl rfl⟩)
    · exact h1.1 _ (List.getElem_mem k.2)
  · rw [List.pairwise_iff_getElem]
    have hpw := List.pairwise_iff_getElem.mp h1.2
    intro a b ha hb hab z hza hzb
    have ha' : a < pairs.length := by simpa [cropFirst] using ha
    have hb' : b < pairs.length := by simpa [cropFirst] using hb
    by_cases hai : a = i.1
    · subst hai
      have hbi : b ≠ i.1 := by omega
      simp only [cropFirst, List.getElem_set_self, List.getElem_set_ne hbi.symm] at hza hzb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hza hzb
      rcases hza with rfl | rfl
      · exact hpw i.1 b i.2 hb' hab (a := pairs[i].1)
          (by simp only [List.mem_cons, Fin.getElem_fin, true_or])
          (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hzb)
      · have hmb : pairs[b] ∈ pairs := List.mem_iff_getElem.mpr ⟨b, hb', rfl⟩
        exact hx (mem_pairEnds_iff.mpr ⟨pairs[b], hmb, hzb⟩)
    · by_cases hbi : b = i.1
      · subst hbi
        simp only [cropFirst, List.getElem_set_self, List.getElem_set_ne (Ne.symm hai)] at hza hzb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hza hzb
        rcases hzb with rfl | rfl
        · exact hpw a i.1 ha' i.2 hab (a := pairs[i].1)
            (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hza)
            (by simp only [List.mem_cons, Fin.getElem_fin, true_or])
        · have hma : pairs[a] ∈ pairs := List.mem_iff_getElem.mpr ⟨a, ha', rfl⟩
          exact hx (mem_pairEnds_iff.mpr ⟨pairs[a], hma, hza⟩)
      · simp only [cropFirst, List.getElem_set_ne (Ne.symm hai),
          List.getElem_set_ne (Ne.symm hbi)] at hza hzb
        exact hpw a b ha' hb' hab hza hzb

private theorem pairEnds_cropSecond_nodup {pairs : List (ℕ × ℕ)} (hnd : (pairEnds pairs).Nodup)
    (i : Fin pairs.length) {x : ℕ} (hx : x ∉ pairEnds pairs) :
    (pairEnds (cropSecond pairs i x)).Nodup := by
  have h1 := List.nodup_flatMap.mp hnd
  rw [pairEnds, List.nodup_flatMap]
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases mem_cropSecond_iff.mp hp with rfl | ⟨k, _, rfl⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_self, and_true]
      intro heq
      exact hx (heq ▸ mem_pairEnds_iff.mpr ⟨pairs[i], List.getElem_mem i.2, Or.inr rfl⟩)
    · exact h1.1 _ (List.getElem_mem k.2)
  · rw [List.pairwise_iff_getElem]
    have hpw := List.pairwise_iff_getElem.mp h1.2
    intro a b ha hb hab z hza hzb
    have ha' : a < pairs.length := by simpa [cropSecond] using ha
    have hb' : b < pairs.length := by simpa [cropSecond] using hb
    by_cases hai : a = i.1
    · subst hai
      have hbi : b ≠ i.1 := by omega
      simp only [cropSecond, List.getElem_set_self, List.getElem_set_ne hbi.symm] at hza hzb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hza hzb
      rcases hza with rfl | rfl
      · have hmb : pairs[b] ∈ pairs := List.mem_iff_getElem.mpr ⟨b, hb', rfl⟩
        exact hx (mem_pairEnds_iff.mpr ⟨pairs[b], hmb, hzb⟩)
      · exact hpw i.1 b i.2 hb' hab (a := pairs[i].2)
          (by simp only [List.mem_cons, Fin.getElem_fin, or_true, true_or])
          (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hzb)
    · by_cases hbi : b = i.1
      · subst hbi
        simp only [cropSecond, List.getElem_set_self, List.getElem_set_ne (Ne.symm hai)] at hza hzb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hza hzb
        rcases hzb with rfl | rfl
        · have hma : pairs[a] ∈ pairs := List.mem_iff_getElem.mpr ⟨a, ha', rfl⟩
          exact hx (mem_pairEnds_iff.mpr ⟨pairs[a], hma, hza⟩)
        · exact hpw a i.1 ha' i.2 hab (a := pairs[i].2)
            (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hza)
            (by simp only [List.mem_cons, Fin.getElem_fin, or_true, true_or])
      · simp only [cropSecond, List.getElem_set_ne (Ne.symm hai),
          List.getElem_set_ne (Ne.symm hbi)] at hza hzb
        exact hpw a b ha' hb' hab hza hzb

private theorem mem_doubleCropDiscard_iff {pairs : List (ℕ × ℕ)} {p d : Fin pairs.length}
    (hdp : d ≠ p) {x₁ x₂ : ℕ} {q : ℕ × ℕ} :
    q ∈ doubleCropDiscard pairs p d x₁ x₂ ↔
      q = (pairs[p].1, x₁) ∨ q = (x₂, pairs[p].2) ∨
        ∃ k : Fin pairs.length, k ≠ p ∧ k ≠ d ∧ q = pairs[k] := by
  unfold doubleCropDiscard
  rw [List.mem_append, List.mem_singleton]
  set L := pairs.set p.1 (pairs[p].1, x₁)
  have hL_len : L.length = pairs.length := List.length_set
  have hd_lt : d.1 < L.length := by have := d.2; omega
  have hmem_erase : q ∈ L.eraseIdx d.1 ↔
      ∃ k : Fin pairs.length, k ≠ d ∧ q = L[k.1]'(by have := k.2; omega) := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < L.length - 1 := by rwa [List.length_eraseIdx_of_lt hd_lt] at hj
      by_cases hjd : j < d.1
      · refine ⟨⟨j, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega, ?_⟩
        exact List.getElem_eraseIdx_of_lt _ hjd
      · refine ⟨⟨j + 1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega, ?_⟩
        exact List.getElem_eraseIdx_of_ge _ (by omega)
    · rintro ⟨k, hkd, rfl⟩
      have hkd' : k.1 ≠ d.1 := fun h => hkd (Fin.ext h)
      have hk_lt : k.1 < pairs.length := k.2
      by_cases hlt : k.1 < d.1
      · refine ⟨k.1, by rw [List.length_eraseIdx_of_lt hd_lt]; omega, ?_⟩
        exact List.getElem_eraseIdx_of_lt _ hlt
      · refine ⟨k.1 - 1, by rw [List.length_eraseIdx_of_lt hd_lt]; omega, ?_⟩
        rw [List.getElem_eraseIdx_of_ge _ (by omega)]
        congr 1; omega
  rw [hmem_erase]
  constructor
  · rintro (⟨k, hkd, rfl⟩ | rfl)
    · by_cases hkp : k = p
      · subst hkp; left; simp [L]
      · right; right; refine ⟨k, hkp, hkd, ?_⟩
        simp [L, List.getElem_set_ne (fun h => hkp (Fin.ext h.symm))]
    · right; left; rfl
  · rintro (rfl | rfl | ⟨k, hkp, hkd, rfl⟩)
    · left; refine ⟨p, hdp.symm, by simp [L]⟩
    · right; rfl
    · left; refine ⟨k, hkd, ?_⟩
      simp [L, List.getElem_set_ne (fun h => hkp (Fin.ext h.symm))]

private theorem pairEnds_doubleCropDiscard_nodup {pairs : List (ℕ × ℕ)}
    (hnd : (pairEnds pairs).Nodup) {p d : Fin pairs.length} (_hdp : d ≠ p)
    {x₁ x₂ : ℕ} (hx₁ : x₁ ∉ pairEnds pairs) (hx₂ : x₂ ∉ pairEnds pairs) (hx12 : x₁ ≠ x₂) :
    (pairEnds (doubleCropDiscard pairs p d x₁ x₂)).Nodup := by
  have hcf := pairEnds_cropFirst_nodup hnd p hx₁
  have hsub : ((pairs.set p.1 (pairs[p].1, x₁)).eraseIdx d.1).Sublist (cropFirst pairs p x₁) :=
    List.eraseIdx_sublist _ _
  have hnd1 : (pairEnds ((pairs.set p.1 (pairs[p].1, x₁)).eraseIdx d.1)).Nodup :=
    (hsub.flatMap fun r => [r.1, r.2]).nodup hcf
  unfold doubleCropDiscard
  simp only [pairEnds, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.nodup_append]
  have hx₂_ne_p2 : x₂ ≠ pairs[p].2 := fun h =>
    hx₂ (h ▸ mem_pairEnds_iff.mpr ⟨pairs[p], List.getElem_mem p.2, Or.inr rfl⟩)
  refine ⟨hnd1, by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, not_false_eq_true, and_self, and_true]; exact hx₂_ne_p2, ?_⟩
  intro u hu v hv huv
  subst huv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  have hu' : u ∈ pairEnds ((pairs.set p.1 (pairs[p].1, x₁)).eraseIdx d.1) := hu
  rcases mem_pairEnds_iff.mp hu' with ⟨q, hq, huq⟩
  have hq_cf : q ∈ cropFirst pairs p x₁ := hsub.subset hq
  rcases mem_cropFirst_iff.mp hq_cf with rfl | ⟨k, hkp, rfl⟩
  · rcases huq with rfl | rfl
    · rcases hv with h | h
      · exact hx₂ (h ▸ mem_pairEnds_iff.mpr ⟨pairs[p], List.getElem_mem p.2, Or.inl rfl⟩)
      · have h1 := (List.nodup_flatMap.mp hnd).1 pairs[p] (List.getElem_mem p.2)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, not_false_eq_true, and_self, and_true] at h1
        exact h1 h
    · rcases hv with h | h
      · exact hx12 h
      · exact hx₁ (h ▸ mem_pairEnds_iff.mpr ⟨pairs[p], List.getElem_mem p.2, Or.inr rfl⟩)
  · have hmem_k : u ∈ pairEnds pairs :=
      mem_pairEnds_iff.mpr ⟨pairs[k], List.getElem_mem k.2, huq⟩
    rcases hv with rfl | rfl
    · exact hx₂ hmem_k
    · have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hnd).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkp) with hlt | hgt
      · exact hpw k.1 p.1 k.2 p.2 hlt (a := pairs[p].2) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; exact huq) (by simp)
      · exact hpw p.1 k.1 p.2 k.2 hgt (a := pairs[p].2) (by simp) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; exact huq)

/-! ## Step 1 of Lemma 11.5: Obstruction classification on ordered boundaries -/

/-- Following the proof of Lemma 11.5: on two consecutive ordered boundaries `a_0, …, a_{m-1}` and
`b_0, …, b_{m-1}` (`m ≥ 4`) with crooked bijection `π`, if both single restrictions at a fresh
position `x` on path `i` lose crookedness, then either:
* (**Type 0**) `i = 0`, `π 0 = 0`, `π 1 = m - 1`, `π (m - 1) = 1`, and `x` lies strictly between
  `a 1, a (m - 1)` or strictly between `b 1, b (m - 1)`; or
* (**Type 1**, reversal) `i = m - 1`, `π (m - 1) = m - 1`, `π (m - 2) = 0`, `π 0 = m - 2`, and `x`
  lies strictly between `a 0, a (m - 2)` or strictly between `b 0, b (m - 2)`. -/
private theorem obstructed_classify_lt_b0 {m : ℕ} (hm : 4 ≤ m) {Ω : List ℕ} (hΩ : Ω.Nodup)
    (a b : Fin m → ℕ) (π : Equiv.Perm (Fin m))
    (hπ0 : π ⟨0, by omega⟩ ≠ ⟨m - 1, by omega⟩)
    (hπm : π ⟨m - 1, by omega⟩ ≠ ⟨0, by omega⟩)
    {r : ℕ}
    (hsub : (List.ofFn a ++ List.ofFn b).Sublist (Ω.rotate r))
    (ha0 : (Ω.rotate r).idxOf (a ⟨0, by omega⟩) = 0)
    (ha_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (a j))
    (hab_lt : ∀ i j : Fin m, (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (b j))
    (hb_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (b i) < (Ω.rotate r).idxOf (b j))
    (i : Fin m) {x : ℕ} (hxΩ : x ∈ Ω) (hx : x ∉ pairEnds (bijectionPairs a b π))
    (hfail1 : ¬ IsCrookedPairing Ω (cropFirst (bijectionPairs a b π) ⟨i.1, by simp [bijectionPairs]⟩ x))
    (hfail2 : ¬ IsCrookedPairing Ω (cropSecond (bijectionPairs a b π) ⟨i.1, by simp [bijectionPairs]⟩ x))
    (hlt_b0 : (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf (b ⟨0, by omega⟩)) :
    (i.1 = 0 ∧ (π i).1 = 0 ∧ (π ⟨1, by omega⟩).1 = m - 1 ∧ (π ⟨m - 1, by omega⟩).1 = 1 ∧
      (((Ω.rotate r).idxOf (a ⟨1, by omega⟩) < (Ω.rotate r).idxOf x ∧
        (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf (a ⟨m - 1, by omega⟩)) ∨
       ((Ω.rotate r).idxOf (b ⟨1, by omega⟩) < (Ω.rotate r).idxOf x ∧
        (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf (b ⟨m - 1, by omega⟩)))) ∨
    (i.1 = m - 1 ∧ (π i).1 = m - 1 ∧ (π ⟨m - 2, by omega⟩).1 = 0 ∧ (π ⟨0, by omega⟩).1 = m - 2 ∧
      (((Ω.rotate r).idxOf (a ⟨0, by omega⟩) < (Ω.rotate r).idxOf x ∧
        (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf (a ⟨m - 2, by omega⟩)) ∨
       ((Ω.rotate r).idxOf (b ⟨0, by omega⟩) < (Ω.rotate r).idxOf x ∧
        (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf (b ⟨m - 2, by omega⟩)))) := by
  set Ω' := Ω.rotate r
  set pairs := bijectionPairs a b π
  have hΩ' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  have hord : CyclicSublist (List.ofFn a ++ List.ofFn b) Ω := ⟨r, hsub⟩
  have htb : IsTwoBankPairing Ω pairs := isTwoBankPairing_bijection hΩ a b hord π
  have hnd : (pairEnds pairs).Nodup := htb.1
  have hlen_pairs : pairs.length = m := by simp [pairs, bijectionPairs]
  let i' : Fin pairs.length := ⟨i.1, by omega⟩
  have hpair_get : ∀ k : Fin m, pairs[k.1]'(by omega) = (a k, b (π k)) := fun k => by
    simp [pairs, bijectionPairs]
  have ha_mem : ∀ k : Fin m, a k ∈ Ω' := fun k =>
    hsub.subset (List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩))
  have hb_mem : ∀ k : Fin m, b k ∈ Ω' := fun k =>
    hsub.subset (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩))
  have hxΩ' : x ∈ Ω' := List.mem_rotate.mpr hxΩ
  have hidx_x_lt : Ω'.idxOf x < Ω'.length := List.idxOf_lt_length_iff.mpr hxΩ'
  have hidx_a_lt : ∀ k : Fin m, Ω'.idxOf (a k) < Ω'.length := fun k =>
    List.idxOf_lt_length_iff.mpr (ha_mem k)
  have hidx_b_lt : ∀ k : Fin m, Ω'.idxOf (b k) < Ω'.length := fun k =>
    List.idxOf_lt_length_iff.mpr (hb_mem k)
  have hidx_x_ne_a : ∀ k : Fin m, Ω'.idxOf x ≠ Ω'.idxOf (a k) := fun k heq => by
    have h1 := List.getElem_idxOf hidx_x_lt
    have h2 := List.getElem_idxOf (hidx_a_lt k)
    have hxak : x = a k := by simp only [heq] at h1; exact h1.symm.trans h2
    exact hx (hxak ▸ mem_pairEnds_iff.mpr ⟨pairs[k.1]'(by omega), List.getElem_mem (by omega),
      by rw [hpair_get k]; exact Or.inl rfl⟩)
  have hidx_x_ne_b : ∀ k : Fin m, Ω'.idxOf x ≠ Ω'.idxOf (b k) := fun k heq => by
    have h1 := List.getElem_idxOf hidx_x_lt
    have h2 := List.getElem_idxOf (hidx_b_lt k)
    have hxbk : x = b k := by simp only [heq] at h1; exact h1.symm.trans h2
    exact hx (hxbk ▸ mem_pairEnds_iff.mpr ⟨pairs[(π.symm k).1]'(by omega),
      List.getElem_mem (by omega), by rw [hpair_get (π.symm k)]; simp⟩)
  have ha_inj : ∀ k₁ k₂ : Fin m, a k₁ = a k₂ → k₁ = k₂ := fun k₁ k₂ h => by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact (Nat.ne_of_lt (ha_mono k₁ k₂ hlt) (congrArg Ω'.idxOf h)).elim
    · rfl
    · exact (Nat.ne_of_gt (ha_mono k₂ k₁ hgt) (congrArg Ω'.idxOf h)).elim
  have hb_inj : ∀ k₁ k₂ : Fin m, b k₁ = b k₂ → k₁ = k₂ := fun k₁ k₂ h => by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact (Nat.ne_of_lt (hb_mono k₁ k₂ hlt) (congrArg Ω'.idxOf h)).elim
    · rfl
    · exact (Nat.ne_of_gt (hb_mono k₂ k₁ hgt) (congrArg Ω'.idxOf h)).elim
  have hab_ne : ∀ k₁ k₂ : Fin m, a k₁ ≠ b k₂ := fun k₁ k₂ h =>
    Nat.ne_of_lt (hab_lt k₁ k₂) (congrArg Ω'.idxOf h)
  have hxa_ne : ∀ k : Fin m, x ≠ a k := fun k h => hidx_x_ne_a k (congrArg Ω'.idxOf h)
  have hxb_ne : ∀ k : Fin m, x ≠ b k := fun k h => hidx_x_ne_b k (congrArg Ω'.idxOf h)
  have ha_le : ∀ k₁ k₂ : Fin m, k₁ ≤ k₂ → Ω'.idxOf (a k₁) ≤ Ω'.idxOf (a k₂) := fun k₁ k₂ h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (ha_mono k₁ k₂ hlt)
  have hb_le : ∀ k₁ k₂ : Fin m, k₁ ≤ k₂ → Ω'.idxOf (b k₁) ≤ Ω'.idxOf (b k₂) := fun k₁ k₂ h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (hb_mono k₁ k₂ hlt)
  have hlenΩ' : Ω'.length = Ω.length := List.length_rotate Ω r
  have hidx_x_pos : 0 < Ω'.idxOf x := by
    have := hidx_x_ne_a ⟨0, by omega⟩; omega
  have hpair_i' : pairs[i'] = (a i, b (π i)) := hpair_get i
  have hcf_mem_iff : ∀ p, p ∈ cropFirst pairs i' x ↔
      p = (a i, x) ∨ ∃ k : Fin m, k ≠ i ∧ p = (a k, b (π k)) := by
    intro p
    rw [mem_cropFirst_iff, hpair_i']
    constructor
    · rintro (rfl | ⟨k, hki, rfl⟩)
      · exact Or.inl rfl
      · right; refine ⟨⟨k.1, by omega⟩, fun h => hki (Fin.ext (congrArg (Fin.val (n := m)) h)), ?_⟩
        exact hpair_get ⟨k.1, by omega⟩
    · rintro (rfl | ⟨k, hki, rfl⟩)
      · exact Or.inl rfl
      · right; refine ⟨⟨k.1, by omega⟩, fun h => hki (Fin.ext (congrArg (Fin.val (n := pairs.length)) h)), ?_⟩
        exact (hpair_get k).symm
  have hcs_mem_iff : ∀ p, p ∈ cropSecond pairs i' x ↔
      p = (x, b (π i)) ∨ ∃ k : Fin m, k ≠ i ∧ p = (a k, b (π k)) := by
    intro p
    rw [mem_cropSecond_iff, hpair_i']
    constructor
    · rintro (rfl | ⟨k, hki, rfl⟩)
      · exact Or.inl rfl
      · right; refine ⟨⟨k.1, by omega⟩, fun h => hki (Fin.ext (congrArg (Fin.val (n := m)) h)), ?_⟩
        exact hpair_get ⟨k.1, by omega⟩
    · rintro (rfl | ⟨k, hki, rfl⟩)
      · exact Or.inl rfl
      · right; refine ⟨⟨k.1, by omega⟩, fun h => hki (Fin.ext (congrArg (Fin.val (n := pairs.length)) h)), ?_⟩
        exact (hpair_get k).symm
  -- Split into the 4 cyclic regions for `Ω'.idxOf x`:
  -- Region 1: `idx x < idx (a (m - 1))` (inside Block 1)
  -- Region 2: `idx (a (m - 1)) < idx x < idx (b 0)` (Gap 1)
  -- Region 3: `idx (b 0) < idx x < idx (b (m - 1))` (inside Block 2)
  -- Region 4: `idx (b (m - 1)) < idx x` (Gap 2)
  by_cases hreg1 : Ω'.idxOf x < Ω'.idxOf (a ⟨m - 1, by omega⟩)
  · -- **Region 1: `x` lies inside the first block** (`a 0 < x < a (m - 1)`).
    -- First test `cropSecond` (`x b_j`) with threshold `t = idx (b 0)` on `Ω'`.
    have hcs_fail_cond :
        (i.1 = 0 ∧ Ω'.idxOf (a ⟨1, by omega⟩) < Ω'.idxOf x ∧ (π ⟨1, by omega⟩).1 = m - 1) ∨
        (i.1 = m - 1 ∧ Ω'.idxOf x < Ω'.idxOf (a ⟨m - 2, by omega⟩) ∧ (π ⟨m - 2, by omega⟩).1 = 0) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨hnot1, hnot2⟩ := hnot
      let lmin := if i.1 ≠ 0 then a ⟨0, by omega⟩
        else if Ω'.idxOf x < Ω'.idxOf (a ⟨1, by omega⟩) then x else a ⟨1, by omega⟩
      let lmax := if i.1 ≠ m - 1 then a ⟨m - 1, by omega⟩
        else if Ω'.idxOf (a ⟨m - 2, by omega⟩) < Ω'.idxOf x then x else a ⟨m - 2, by omega⟩
      apply hfail2
      apply isCrookedPairing_of_split hΩ (Ω' := Ω') rfl (Ω'.idxOf (b ⟨0, by omega⟩))
        (by have := hidx_b_lt ⟨0, by omega⟩; omega)
        (pairEnds_cropSecond_nodup hnd i' hx)
        (lmin := lmin) (lmax := lmax) (rmin := b ⟨0, by omega⟩) (rmax := b ⟨m - 1, by omega⟩)
      · intro p hp
        rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
        all_goals dsimp only at *
        · left; exact ⟨hxΩ', lt_trans hreg1 (hab_lt _ _), hb_mem _, hb_le _ _ (Nat.zero_le _)⟩
        · left; exact ⟨ha_mem k, hab_lt k _, hb_mem _, hb_le _ _ (Nat.zero_le _)⟩
      · -- `lmin ∈ pairEnds`
        by_cases hi0 : i.1 = 0
        · simp only [lmin, hi0, ne_eq, not_true_eq_false, ↓reduceIte]
          split_ifs
          · exact mem_pairEnds_iff.mpr ⟨(x, b (π i)), (hcs_mem_iff _).mpr (Or.inl rfl), Or.inl rfl⟩
          · exact mem_pairEnds_iff.mpr ⟨(a ⟨1, by omega⟩, b (π ⟨1, by omega⟩)),
              (hcs_mem_iff _).mpr (Or.inr ⟨⟨1, by omega⟩, (fun h => by have := congrArg Fin.val h; dsimp at this; omega), rfl⟩),
              Or.inl rfl⟩
        · simp only [lmin, hi0, ne_eq, not_false_eq_true, ↓reduceIte]
          exact mem_pairEnds_iff.mpr ⟨(a ⟨0, by omega⟩, b (π ⟨0, by omega⟩)),
            (hcs_mem_iff _).mpr (Or.inr ⟨⟨0, by omega⟩, (fun h => by have := congrArg Fin.val h; dsimp at this; omega), rfl⟩),
            Or.inl rfl⟩
      · -- `idx lmin < t`
        simp only [lmin]; split_ifs
        · exact hab_lt _ _
        · exact lt_trans hreg1 (hab_lt _ _)
        · exact hab_lt _ _
      · -- `lmin` is min on `< t`
        intro u hu hult
        rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
        · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
          · simp only [lmin]; split_ifs with h1 h2
            · rw [ha0]; exact Nat.zero_le _
            · exact le_refl _
            · have := hidx_x_ne_a ⟨1, by omega⟩; omega
          · simp only [lmin]; split_ifs with h1 h2
            · rw [ha0]; exact Nat.zero_le _
            · have hk1 : (⟨1, by omega⟩ : Fin m) ≤ k := by
                change 1 ≤ k.1; by_contra hlt
                exact hki (Fin.ext (by omega))
              exact le_of_lt (lt_of_lt_of_le h2 (ha_le _ _ hk1))
            · have hk1 : (⟨1, by omega⟩ : Fin m) ≤ k := by
                change 1 ≤ k.1; by_contra hlt
                exact hki (Fin.ext (by omega))
              exact ha_le _ _ hk1
        · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          all_goals dsimp only at *
          · exfalso; have := hb_le ⟨0, by omega⟩ (π i) (Nat.zero_le _); omega
          · exfalso; have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
      · -- `lmax ∈ pairEnds`
        by_cases him : i.1 = m - 1
        · simp only [lmax, him, ne_eq, not_true_eq_false, ↓reduceIte]
          split_ifs
          · exact mem_pairEnds_iff.mpr ⟨(x, b (π i)), (hcs_mem_iff _).mpr (Or.inl rfl), Or.inl rfl⟩
          · exact mem_pairEnds_iff.mpr ⟨(a ⟨m - 2, by omega⟩, b (π ⟨m - 2, by omega⟩)),
              (hcs_mem_iff _).mpr (Or.inr ⟨⟨m - 2, by omega⟩, (fun h => by have := congrArg Fin.val h; dsimp at this; omega), rfl⟩),
              Or.inl rfl⟩
        · simp only [lmax, him, ne_eq, not_false_eq_true, ↓reduceIte]
          exact mem_pairEnds_iff.mpr ⟨(a ⟨m - 1, by omega⟩, b (π ⟨m - 1, by omega⟩)),
            (hcs_mem_iff _).mpr (Or.inr ⟨⟨m - 1, by omega⟩, (fun h => by have := congrArg Fin.val h; dsimp at this; omega), rfl⟩),
            Or.inl rfl⟩
      · -- `idx lmax < t`
        simp only [lmax]; split_ifs
        · exact hab_lt _ _
        · exact lt_trans hreg1 (hab_lt _ _)
        · exact hab_lt _ _
      · -- `lmax` is max on `< t`
        intro u hu hult
        rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
        · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
          · simp only [lmax]; split_ifs with h1 h2
            · exact le_of_lt hreg1
            · exact le_refl _
            · have := hidx_x_ne_a ⟨m - 2, by omega⟩; omega
          · simp only [lmax]; split_ifs with h1 h2
            · exact ha_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega)
            · have hkm2 : k ≤ ⟨m - 2, by omega⟩ := by
                change k.1 ≤ m - 2; by_contra hgt
                exact hki (Fin.ext (by omega))
              exact le_of_lt (lt_of_le_of_lt (ha_le _ _ hkm2) h2)
            · have hkm2 : k ≤ ⟨m - 2, by omega⟩ := by
                change k.1 ≤ m - 2; by_contra hgt
                exact hki (Fin.ext (by omega))
              exact ha_le _ _ hkm2
        · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          all_goals dsimp only at *
          · exfalso; have := hb_le ⟨0, by omega⟩ (π i) (Nat.zero_le _); omega
          · exfalso; have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
      · -- `rmin ∈ pairEnds`
        by_cases hpi : π.symm ⟨0, by omega⟩ = i
        · exact mem_pairEnds_iff.mpr ⟨(x, b (π i)), (hcs_mem_iff _).mpr (Or.inl rfl),
            Or.inr (by rw [← hpi, Equiv.apply_symm_apply])⟩
        · exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨0, by omega⟩), b (π (π.symm ⟨0, by omega⟩))),
            (hcs_mem_iff _).mpr (Or.inr ⟨π.symm ⟨0, by omega⟩, hpi, rfl⟩),
            Or.inr (by simp)⟩
      · exact le_refl _
      · intro v hv hvge
        rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
        · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          all_goals dsimp only at *
          · exfalso; have := hab_lt ⟨m - 1, by omega⟩ ⟨0, by omega⟩; omega
          · exfalso; have := hab_lt k ⟨0, by omega⟩; omega
        · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          all_goals dsimp only at *
          · exact hb_le _ _ (Nat.zero_le _)
          · exact hb_le _ _ (Nat.zero_le _)
      · -- `rmax ∈ pairEnds`
        by_cases hpi : π.symm ⟨m - 1, by omega⟩ = i
        · exact mem_pairEnds_iff.mpr ⟨(x, b (π i)), (hcs_mem_iff _).mpr (Or.inl rfl),
            Or.inr (by rw [← hpi, Equiv.apply_symm_apply])⟩
        · exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨m - 1, by omega⟩), b (π (π.symm ⟨m - 1, by omega⟩))),
            (hcs_mem_iff _).mpr (Or.inr ⟨π.symm ⟨m - 1, by omega⟩, hpi, rfl⟩),
            Or.inr (by simp)⟩
      · exact hb_le _ _ (Nat.zero_le _)
      · intro v hv hvge
        rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
        · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          all_goals dsimp only at *
          · exfalso; have := hab_lt ⟨m - 1, by omega⟩ ⟨0, by omega⟩; omega
          · exfalso; have := hab_lt k ⟨0, by omega⟩; omega
        · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          all_goals dsimp only at *
          · exact hb_le _ _ (by change (π i).1 ≤ m - 1; omega)
          · exact hb_le _ _ (by change (π k).1 ≤ m - 1; omega)
      · -- Gap 1: `s(p.1, p.2) ≠ s(lmin, b (m - 1))`
        intro p hp hgap
        rw [Sym2.eq_iff] at hgap
        rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
        · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
          · simp only [lmin] at h1
            split_ifs at h1 with hi0 hx1
            · exact hxa_ne _ h1
            · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (not_ne_iff.mp hi0)
              exact hπ0 (hi_eq ▸ hb_inj _ _ h2)
            · exact hxa_ne _ h1
          · exact hxb_ne _ h1
        · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
          · simp only [lmin] at h1
            split_ifs at h1 with hi0 hx1
            · have hk0 := ha_inj _ _ h1; subst hk0
              exact hπ0 (hb_inj _ _ h2)
            · exact (hxa_ne _ h1.symm).elim
            · have hk1 := ha_inj _ _ h1; subst hk1
              have hlt : Ω'.idxOf (a ⟨1, by omega⟩) < Ω'.idxOf x := by
                have := hidx_x_ne_a ⟨1, by omega⟩; omega
              exact hnot1 (by omega) hlt (congrArg Fin.val (hb_inj _ _ h2))
          · exact hab_ne _ _ h1
      · -- Gap 2: `s(p.1, p.2) ≠ s(lmax, b 0)`
        intro p hp hgap
        rw [Sym2.eq_iff] at hgap
        rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
        · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
          · simp only [lmax] at h1
            split_ifs at h1 with him hxm2
            · exact hxa_ne _ h1
            · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (not_ne_iff.mp him)
              exact hπm (hi_eq ▸ hb_inj _ _ h2)
            · exact hxa_ne _ h1
          · exact hxb_ne _ h1
        · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
          · simp only [lmax] at h1
            split_ifs at h1 with him hxm2
            · have hkm := ha_inj _ _ h1; subst hkm
              exact hπm (hb_inj _ _ h2)
            · exact (hxa_ne _ h1.symm).elim
            · have hkm2 := ha_inj _ _ h1; subst hkm2
              have hlt : Ω'.idxOf x < Ω'.idxOf (a ⟨m - 2, by omega⟩) := by
                have := hidx_x_ne_a ⟨m - 2, by omega⟩; omega
              exact hnot2 (by omega) hlt (congrArg Fin.val (hb_inj _ _ h2))
          · exact hab_ne _ _ h1
    -- Now test `cropFirst` (`a_i x`) in the two remaining subcases!
    rcases hcs_fail_cond with ⟨hi0, hxa1, hπ1⟩ | ⟨him, hxm2, hπm2⟩
    · -- Subcase A1: `i = 0`, `a 1 < x < a (m - 1)`, `π 1 = m - 1`.
      -- Move `a 0` after `b (m - 1)` by rotating `Ω'` by `1`!
      left
      refine ⟨hi0, ?_⟩
      by_contra hnot
      have hcond : ¬ ((π i).1 = 0 ∧ (π ⟨m - 1, by omega⟩).1 = 1) := fun ⟨h1, h2⟩ =>
        hnot ⟨h1, hπ1, h2, Or.inl ⟨hxa1, hreg1⟩⟩
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hlen_gt1 : 1 < Ω'.length := by
        have := ha_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega)
        have := hidx_a_lt ⟨1, by omega⟩; omega
      have hrot1 : ∀ v ∈ Ω', (Ω.rotate (r + 1)).idxOf v =
          if v = a ⟨0, by omega⟩ then Ω.length - 1 else Ω'.idxOf v - 1 := by
        intro v hv
        rw [← List.rotate_rotate, idxOf_rotate_shift hΩ' hlen_gt1 hv, hlenΩ']
        by_cases hva : v = a ⟨0, by omega⟩
        · subst hva; simp [ha0]
        · have hvpos : 1 ≤ Ω'.idxOf v := by
            by_contra hlt
            have h0 : Ω'.idxOf v = 0 := by omega
            have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
            have hget0 := List.getElem_idxOf (hidx_a_lt ⟨0, by omega⟩)
            simp only [h0] at hget; simp only [ha0] at hget0
            exact hva (hget.symm.trans hget0)
          simp [hva, hvpos]
      have hrot1_a : ∀ k : Fin m, (Ω.rotate (r + 1)).idxOf (a k) =
          if k.1 = 0 then Ω.length - 1 else Ω'.idxOf (a k) - 1 := by
        intro k
        rw [hrot1 (a k) (ha_mem k)]
        by_cases hk0 : k.1 = 0
        · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0; simp [hk_eq]
        · have : a k ≠ a ⟨0, by omega⟩ := fun h => hk0 (congrArg Fin.val (ha_inj _ _ h))
          simp [hk0, this]
      have ha_pos : ∀ k : Fin m, k.1 ≠ 0 → 0 < Ω'.idxOf (a k) := fun k hk0 => by
        have := ha_mono ⟨0, by omega⟩ k (by change 0 < k.1; omega); omega
      have hrot1_b : ∀ k : Fin m, (Ω.rotate (r + 1)).idxOf (b k) = Ω'.idxOf (b k) - 1 := by
        intro k; rw [hrot1 (b k) (hb_mem k)]; simp [(hab_ne ⟨0, by omega⟩ k).symm]
      have hrot1_x : (Ω.rotate (r + 1)).idxOf x = Ω'.idxOf x - 1 := by
        rw [hrot1 x hxΩ']; simp [hxa_ne ⟨0, by omega⟩]
      let rmin := if (π i).1 = 0 then b ⟨1, by omega⟩ else b ⟨0, by omega⟩
      apply hfail1
      apply isCrookedPairing_of_split hΩ (r := r + 1) rfl (Ω'.idxOf (b ⟨0, by omega⟩) - 1)
        (by have := hidx_b_lt ⟨0, by omega⟩; omega)
        (pairEnds_cropFirst_nodup hnd i' hx)
        (lmin := a ⟨1, by omega⟩) (lmax := a ⟨m - 1, by omega⟩)
        (rmin := rmin) (rmax := a ⟨0, by omega⟩)
      · intro p hp
        rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
        · right
          refine ⟨List.mem_rotate.mpr hxΩ, ?_, List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem i)), ?_⟩
          · rw [hrot1_x]; have := hab_lt ⟨m - 1, by omega⟩ ⟨0, by omega⟩; omega
          · rw [hi_eq, hrot1_a ⟨0, by omega⟩]; simp only [↓reduceIte]
            have := hidx_b_lt ⟨0, by omega⟩; omega
        · left
          have hk0 : k.1 ≠ 0 := fun h => hki (Fin.ext (by omega))
          refine ⟨List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem k)), ?_,
            List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem (π k))), ?_⟩
          · simp only [hrot1_a k, hk0, ↓reduceIte]; have := ha_pos k hk0; have := hab_lt k ⟨0, by omega⟩; omega
          · rw [hrot1_b (π k)]; have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
      · exact mem_pairEnds_iff.mpr ⟨(a ⟨1, by omega⟩, b (π ⟨1, by omega⟩)),
          (hcf_mem_iff _).mpr (Or.inr ⟨⟨1, by omega⟩, (fun h => by have := congrArg Fin.val h; dsimp at this; omega), rfl⟩),
          Or.inl rfl⟩
      · rw [hrot1_a ⟨1, by omega⟩]; simp only [Nat.one_ne_zero, ↓reduceIte]
        have := ha_pos ⟨1, by omega⟩ (by change (1 : ℕ) ≠ 0; omega); have := hab_lt ⟨1, by omega⟩ ⟨0, by omega⟩; omega
      · intro u hu hult
        rw [hrot1_a ⟨1, by omega⟩]; simp only [Nat.one_ne_zero, ↓reduceIte]
        rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
        · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
          · exfalso; rw [hi_eq, hrot1_a ⟨0, by omega⟩] at hult; simp only [↓reduceIte] at hult
            have := hidx_b_lt ⟨0, by omega⟩; omega
          · have hk0 : k.1 ≠ 0 := fun h => hki (Fin.ext (by omega))
            simp only [hrot1_a k, hk0, ↓reduceIte]
            have := ha_le ⟨1, by omega⟩ k (by change 1 ≤ k.1; omega); omega
        · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          · rw [hrot1_x]; omega
          · exfalso; rw [hrot1_b (π k)] at hult
            have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
      · exact mem_pairEnds_iff.mpr ⟨(a ⟨m - 1, by omega⟩, b (π ⟨m - 1, by omega⟩)),
          (hcf_mem_iff _).mpr (Or.inr ⟨⟨m - 1, by omega⟩, (fun h => by have := congrArg Fin.val h; dsimp at this; omega), rfl⟩),
          Or.inl rfl⟩
      · rw [hrot1_a ⟨m - 1, by omega⟩]; simp only [show m - 1 ≠ 0 by omega, ↓reduceIte]
        have := hab_lt ⟨m - 1, by omega⟩ ⟨0, by omega⟩; omega
      · intro u hu hult
        rw [hrot1_a ⟨m - 1, by omega⟩]; simp only [show m - 1 ≠ 0 by omega, ↓reduceIte]
        rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
        · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
          · exfalso; rw [hi_eq, hrot1_a ⟨0, by omega⟩] at hult; simp only [↓reduceIte] at hult
            have := hidx_b_lt ⟨0, by omega⟩; omega
          · have hk0 : k.1 ≠ 0 := fun h => hki (Fin.ext (by omega))
            simp only [hrot1_a k, hk0, ↓reduceIte]
            have := ha_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega); omega
        · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          · rw [hrot1_x]; omega
          · exfalso; rw [hrot1_b (π k)] at hult
            have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
      · -- `rmin ∈ pairEnds`
        by_cases hpi0 : (π i).1 = 0
        · simp only [rmin, hpi0, ↓reduceIte]
          have hne : π.symm ⟨1, by omega⟩ ≠ i := fun h => by
            have := congrArg (fun k => (π k).1) h; simp at this; omega
          exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨1, by omega⟩), b (π (π.symm ⟨1, by omega⟩))),
            (hcf_mem_iff _).mpr (Or.inr ⟨π.symm ⟨1, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
        · simp only [rmin, hpi0, ↓reduceIte]
          have hne : π.symm ⟨0, by omega⟩ ≠ i := fun h => by
            have := congrArg (fun k => (π k).1) h; simp at this; omega
          exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨0, by omega⟩), b (π (π.symm ⟨0, by omega⟩))),
            (hcf_mem_iff _).mpr (Or.inr ⟨π.symm ⟨0, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
      · simp only [rmin]; split_ifs
        · rw [hrot1_b ⟨1, by omega⟩]; have := hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega); omega
        · rw [hrot1_b ⟨0, by omega⟩]
      · intro v hv hvge
        rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
        · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
          · rw [hi_eq, hrot1_a ⟨0, by omega⟩]; simp only [↓reduceIte]
            simp only [rmin]; split_ifs
            · rw [hrot1_b ⟨1, by omega⟩]; have := hidx_b_lt ⟨1, by omega⟩; omega
            · rw [hrot1_b ⟨0, by omega⟩]; have := hidx_b_lt ⟨0, by omega⟩; omega
          · exfalso; have hk0 : k.1 ≠ 0 := fun h => hki (Fin.ext (by omega))
            simp only [hrot1_a k, hk0, ↓reduceIte] at hvge; have := ha_pos k hk0; have := hab_lt k ⟨0, by omega⟩; omega
        · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
          · exfalso; rw [hrot1_x] at hvge
            have := hab_lt ⟨m - 1, by omega⟩ ⟨0, by omega⟩; omega
          · rw [hrot1_b (π k)]
            simp only [rmin]; split_ifs with hpi0
            · rw [hrot1_b ⟨1, by omega⟩]
              have hpk_ne0 : (π k).1 ≠ 0 := fun h =>
                hki (π.injective (Fin.ext (by omega)))
              have := hb_le ⟨1, by omega⟩ (π k) (by change 1 ≤ (π k).1; omega); omega
            · rw [hrot1_b ⟨0, by omega⟩]
              have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
      · exact mem_pairEnds_iff.mpr ⟨(a i, x), (hcf_mem_iff _).mpr (Or.inl rfl),
          Or.inl (by rw [hi_eq])⟩
      · rw [hrot1_a ⟨0, by omega⟩]; simp only [↓reduceIte]
        have := hidx_b_lt ⟨0, by omega⟩; omega
      · intro v hv _
        rw [hrot1_a ⟨0, by omega⟩]; simp only [↓reduceIte]
        have hvΩ' : v ∈ Ω.rotate (r + 1) := by
          rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
          · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            all_goals dsimp only at *
            · exact List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem i))
            · exact List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem k))
          · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            all_goals dsimp only at *
            · exact List.mem_rotate.mpr hxΩ
            · exact List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem (π k)))
        have := List.idxOf_lt_length_iff.mpr hvΩ'
        rw [List.length_rotate] at this; omega
      · -- Gap 1: `s(p.1, p.2) ≠ s(a 1, a 0)`
        intro p hp hgap
        rw [Sym2.eq_iff] at hgap
        rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
        · rcases hgap with ⟨h1, h2⟩ | ⟨_, h2⟩
          · exact hxa_ne _ h2
          · exact hxa_ne _ h2
        · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact (hab_ne ⟨0, by omega⟩ (π k)) h2.symm
          · exact (hab_ne ⟨1, by omega⟩ (π k)) h2.symm
      · -- Gap 2: `s(p.1, p.2) ≠ s(a (m - 1), rmin)`
        intro p hp hgap
        rw [Sym2.eq_iff] at hgap
        rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
        · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [hi_eq] at h1; have := ha_inj _ _ h1; have := congrArg Fin.val this; dsimp at this; omega
          · simp only [rmin] at h1; split_ifs at h1
            · exact hab_ne _ _ h1
            · exact hab_ne _ _ h1
        · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
          · have hkm := ha_inj _ _ h1; subst hkm
            simp only [rmin] at h2; split_ifs at h2 with hpi0
            · exact hcond ⟨hpi0, congrArg Fin.val (hb_inj _ _ h2)⟩
            · exact hπm (hb_inj _ _ h2)
          · simp only [rmin] at h1; split_ifs at h1
            · exact hab_ne _ _ h1
            · exact hab_ne _ _ h1
    · -- Subcase A2: `i = m - 1`, `a 0 < x < a (m - 2)`, `π (m - 2) = 0`.
      -- Move `a (m - 1)` before `b 0` into Block 2: NO rotation needed, just threshold `idx (a (m - 1))`!
      right
      refine ⟨him, ?_⟩
      by_contra hnot
      have hcond : ¬ ((π i).1 = m - 1 ∧ (π ⟨0, by omega⟩).1 = m - 2) := fun ⟨h1, h2⟩ =>
        hnot ⟨h1, hπm2, h2, Or.inl ⟨by rw [ha0]; exact hidx_x_pos, hxm2⟩⟩
      have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext him
      have hai_eq : a i = a ⟨m - 1, by omega⟩ := congrArg a hi_eq
      let rmax := if (π i).1 = m - 1 then b ⟨m - 2, by omega⟩ else b ⟨m - 1, by omega⟩
      apply hfail1
      apply isCrookedPairing_of_split hΩ (Ω' := Ω') rfl (Ω'.idxOf (a ⟨m - 1, by omega⟩))
        (by have := hidx_a_lt ⟨m - 1, by omega⟩; omega)
        (pairEnds_cropFirst_nodup hnd i' hx)
        (lmin := a ⟨0, by omega⟩) (lmax := a ⟨m - 2, by omega⟩)
        (rmin := a ⟨m - 1, by omega⟩) (rmax := rmax)
      · intro p hp
        rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
        · right; exact ⟨hxΩ', hreg1, ha_mem i, by rw [hai_eq]⟩
        · left
          have hkm : k < ⟨m - 1, by omega⟩ := by
            change k.1 < m - 1; by_contra hge; exact hki (Fin.ext (by omega))
          exact ⟨ha_mem k, ha_mono k ⟨m - 1, by omega⟩ hkm,
            hb_mem (π k), le_of_lt (hab_lt ⟨m - 1, by omega⟩ (π k))⟩
      · exact mem_pairEnds_iff.mpr ⟨(a ⟨0, by omega⟩, b (π ⟨0, by omega⟩)),
          (hcf_mem_iff _).mpr (Or.inr ⟨⟨0, by omega⟩, (fun h => by have := congrArg Fin.val h; dsimp at this; omega), rfl⟩),
          Or.inl rfl⟩
      · exact ha_mono ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (by change 0 < m - 1; omega)
      · intro u _ _; rw [ha0]; exact Nat.zero_le _
      · exact mem_pairEnds_iff.mpr ⟨(a ⟨m - 2, by omega⟩, b (π ⟨m - 2, by omega⟩)),
          (hcf_mem_iff _).mpr (Or.inr ⟨⟨m - 2, by omega⟩, (fun h => by have := congrArg Fin.val h; dsimp at this; omega), rfl⟩),
          Or.inl rfl⟩
      · exact ha_mono ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ (by change m - 2 < m - 1; omega)
      · intro u hu hult
        rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
        · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
          · exfalso; dsimp only at hult; rw [hai_eq] at hult; omega
          · exact ha_le k ⟨m - 2, by omega⟩ (by
              change k.1 ≤ m - 2; by_contra hgt; exact hki (Fin.ext (by omega)))
        · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          all_goals dsimp only at *
          · exact le_of_lt hxm2
          · exfalso; have := hab_lt ⟨m - 1, by omega⟩ (π k); omega
      · exact mem_pairEnds_iff.mpr ⟨(a i, x), (hcf_mem_iff _).mpr (Or.inl rfl),
          Or.inl (by rw [hai_eq])⟩
      · exact le_refl _
      · intro v _ hvge; exact hvge
      · -- `rmax ∈ pairEnds`
        by_cases hpim : (π i).1 = m - 1
        · simp only [rmax, hpim, ↓reduceIte]
          have hne : π.symm ⟨m - 2, by omega⟩ ≠ i := fun h => by
            have := congrArg (fun k => (π k).1) h; simp at this; omega
          exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨m - 2, by omega⟩), b (π (π.symm ⟨m - 2, by omega⟩))),
            (hcf_mem_iff _).mpr (Or.inr ⟨π.symm ⟨m - 2, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
        · simp only [rmax, hpim, ↓reduceIte]
          have hne : π.symm ⟨m - 1, by omega⟩ ≠ i := fun h => by
            have := congrArg (fun k => (π k).1) h; simp at this; omega
          exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨m - 1, by omega⟩), b (π (π.symm ⟨m - 1, by omega⟩))),
            (hcf_mem_iff _).mpr (Or.inr ⟨π.symm ⟨m - 1, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
      · simp only [rmax]; split_ifs
        · exact le_of_lt (hab_lt _ _)
        · exact le_of_lt (hab_lt _ _)
      · intro v hv hvge
        rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
        · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
          · dsimp only; rw [hai_eq]; simp only [rmax]; split_ifs
            · exact le_of_lt (hab_lt _ _)
            · exact le_of_lt (hab_lt _ _)
          · exfalso; dsimp only at hvge
            have hkm : k < ⟨m - 1, by omega⟩ := by
              change k.1 < m - 1; by_contra hge; exact hki (Fin.ext (by omega))
            have := ha_mono k ⟨m - 1, by omega⟩ hkm; omega
        · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
          · exfalso; dsimp only at hvge; omega
          · simp only [rmax]; split_ifs with hpim
            · have hpk_nem : (π k).1 ≠ m - 1 := fun h =>
                hki (π.injective (Fin.ext (by omega)))
              exact hb_le (π k) ⟨m - 2, by omega⟩ (by change (π k).1 ≤ m - 2; omega)
            · exact hb_le (π k) ⟨m - 1, by omega⟩ (by change (π k).1 ≤ m - 1; omega)
      · -- Gap 1: `s(p.1, p.2) ≠ s(a 0, rmax)`
        intro p hp hgap
        rw [Sym2.eq_iff] at hgap
        rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
        · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [hai_eq] at h1; have := ha_inj _ _ h1; have := congrArg Fin.val this; dsimp at this; omega
          · simp only [rmax] at h1; split_ifs at h1
            · exact hab_ne _ _ h1
            · exact hab_ne _ _ h1
        · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
          · have hk0 := ha_inj _ _ h1; subst hk0
            simp only [rmax] at h2; split_ifs at h2 with hpim
            · exact hcond ⟨hpim, congrArg Fin.val (hb_inj _ _ h2)⟩
            · exact hπ0 (hb_inj _ _ h2)
          · simp only [rmax] at h1; split_ifs at h1
            · exact hab_ne _ _ h1
            · exact hab_ne _ _ h1
      · -- Gap 2: `s(p.1, p.2) ≠ s(a (m - 2), a (m - 1))`
        intro p hp hgap
        rw [Sym2.eq_iff] at hgap
        rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
        · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hxa_ne _ h2
          · exact hxa_ne _ h2
        · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact (hab_ne ⟨m - 1, by omega⟩ (π k)) h2.symm
          · exact (hab_ne ⟨m - 2, by omega⟩ (π k)) h2.symm
  · -- Not in Region 1: `idx (a (m - 1)) < idx x`, and by `hlt_b0`, `idx x < idx (b 0)`.
    have hgt_am : Ω'.idxOf (a ⟨m - 1, by omega⟩) < Ω'.idxOf x := by
      have := hidx_x_ne_a ⟨m - 1, by omega⟩; omega
    have hreg2 : Ω'.idxOf x < Ω'.idxOf (b ⟨0, by omega⟩) := hlt_b0
    suffices False from this.elim
    · -- **Region 2: `x` lies in Gap 1 (`a (m - 1) < x < b 0`)** — never obstructed!
      -- Failure of `cropSecond` (`x b_j`) requires `j = 0 ∨ i = 0`.
      have hfail2_req : (π i).1 = 0 ∨ i.1 = 0 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨hpi0, hi0⟩ := hnot
        apply hfail2
        apply isCrookedPairing_of_split hΩ (Ω' := Ω') rfl (Ω'.idxOf (b ⟨0, by omega⟩))
          (by have := hidx_b_lt ⟨0, by omega⟩; omega)
          (pairEnds_cropSecond_nodup hnd i' hx)
          (lmin := a ⟨0, by omega⟩) (lmax := x)
          (rmin := b ⟨0, by omega⟩) (rmax := b ⟨m - 1, by omega⟩)
        · intro p hp
          rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          · left; exact ⟨hxΩ', hreg2, hb_mem _, hb_le _ _ (Nat.zero_le _)⟩
          · left; exact ⟨ha_mem k, hab_lt k _, hb_mem _, hb_le _ _ (Nat.zero_le _)⟩
        · exact mem_pairEnds_iff.mpr ⟨(a ⟨0, by omega⟩, b (π ⟨0, by omega⟩)),
            (hcs_mem_iff _).mpr (Or.inr ⟨⟨0, by omega⟩, fun h => hi0 (congrArg Fin.val h).symm, rfl⟩),
            Or.inl rfl⟩
        · exact hab_lt _ _
        · intro u _ _; rw [ha0]; exact Nat.zero_le _
        · exact mem_pairEnds_iff.mpr ⟨(x, b (π i)), (hcs_mem_iff _).mpr (Or.inl rfl), Or.inl rfl⟩
        · exact hreg2
        · intro u hu hult
          rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
          · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            all_goals dsimp only at *
            · exact le_refl _
            · exact le_of_lt (lt_of_le_of_lt (ha_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega)) hgt_am)
          · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            all_goals dsimp only at *
            · exfalso; have := hb_le ⟨0, by omega⟩ (π i) (Nat.zero_le _); omega
            · exfalso; have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
        · by_cases hpi : π.symm ⟨0, by omega⟩ = i
          · exact mem_pairEnds_iff.mpr ⟨(x, b (π i)), (hcs_mem_iff _).mpr (Or.inl rfl),
              Or.inr (by rw [← hpi, Equiv.apply_symm_apply])⟩
          · exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨0, by omega⟩), b (π (π.symm ⟨0, by omega⟩))),
              (hcs_mem_iff _).mpr (Or.inr ⟨π.symm ⟨0, by omega⟩, hpi, rfl⟩), Or.inr (by simp)⟩
        · exact le_refl _
        · intro v hv hvge
          rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
          · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            all_goals dsimp only at *
            · exfalso; omega
            · exfalso; have := hab_lt k ⟨0, by omega⟩; omega
          · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            all_goals dsimp only at *
            · exact hb_le _ _ (Nat.zero_le _)
            · exact hb_le _ _ (Nat.zero_le _)
        · by_cases hpi : π.symm ⟨m - 1, by omega⟩ = i
          · exact mem_pairEnds_iff.mpr ⟨(x, b (π i)), (hcs_mem_iff _).mpr (Or.inl rfl),
              Or.inr (by rw [← hpi, Equiv.apply_symm_apply])⟩
          · exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨m - 1, by omega⟩), b (π (π.symm ⟨m - 1, by omega⟩))),
              (hcs_mem_iff _).mpr (Or.inr ⟨π.symm ⟨m - 1, by omega⟩, hpi, rfl⟩), Or.inr (by simp)⟩
        · exact hb_le _ _ (Nat.zero_le _)
        · intro v hv hvge
          rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
          · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            all_goals dsimp only at *
            · exfalso; omega
            · exfalso; have := hab_lt k ⟨0, by omega⟩; omega
          · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            all_goals dsimp only at *
            · exact hb_le _ _ (by change (π i).1 ≤ m - 1; omega)
            · exact hb_le _ _ (by change (π k).1 ≤ m - 1; omega)
        · intro p hp hgap; rw [Sym2.eq_iff] at hgap
          rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hxa_ne _ h1
            · exact hxb_ne _ h1
          · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
            · have hk0 := ha_inj _ _ h1; subst hk0; exact hπ0 (hb_inj _ _ h2)
            · exact hab_ne _ _ h1
        · intro p hp hgap; rw [Sym2.eq_iff] at hgap
          rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          · rcases hgap with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hpi0 (congrArg Fin.val (hb_inj _ _ h2))
            · exact hxb_ne _ h1
          · rcases hgap with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (hxa_ne _ h1.symm).elim
            · exact (hxb_ne _ h2.symm).elim
      -- Failure of `cropFirst` (`a_i x`) requires `i = m - 1 ∨ j = m - 1`.
      have hfail1_req : i.1 = m - 1 ∨ (π i).1 = m - 1 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨him, hpim⟩ := hnot
        apply hfail1
        apply isCrookedPairing_of_split hΩ (Ω' := Ω') rfl (Ω'.idxOf x)
          (by omega)
          (pairEnds_cropFirst_nodup hnd i' hx)
          (lmin := a ⟨0, by omega⟩) (lmax := a ⟨m - 1, by omega⟩)
          (rmin := x) (rmax := b ⟨m - 1, by omega⟩)
        · intro p hp
          rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          · left; exact ⟨ha_mem i, lt_of_le_of_lt (ha_le i ⟨m - 1, by omega⟩ (by change i.1 ≤ m - 1; omega)) hgt_am,
              hxΩ', le_refl _⟩
          · left; exact ⟨ha_mem k, lt_of_le_of_lt (ha_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega)) hgt_am,
              hb_mem _, le_of_lt (lt_of_lt_of_le hreg2 (hb_le _ _ (Nat.zero_le _)))⟩
        · by_cases hi0 : i.1 = 0
          · exact mem_pairEnds_iff.mpr ⟨(a i, x), (hcf_mem_iff _).mpr (Or.inl rfl),
              Or.inl (by congr 1; exact Fin.ext hi0.symm)⟩
          · exact mem_pairEnds_iff.mpr ⟨(a ⟨0, by omega⟩, b (π ⟨0, by omega⟩)),
              (hcf_mem_iff _).mpr (Or.inr ⟨⟨0, by omega⟩, fun h => hi0 (congrArg Fin.val h).symm, rfl⟩),
              Or.inl rfl⟩
        · exact lt_of_le_of_lt (ha_le ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (Nat.zero_le _)) hgt_am
        · intro u _ _; rw [ha0]; exact Nat.zero_le _
        · exact mem_pairEnds_iff.mpr ⟨(a ⟨m - 1, by omega⟩, b (π ⟨m - 1, by omega⟩)),
            (hcf_mem_iff _).mpr (Or.inr ⟨⟨m - 1, by omega⟩, fun h => him (congrArg Fin.val h).symm, rfl⟩),
            Or.inl rfl⟩
        · exact hgt_am
        · intro u hu hult
          rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
          · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            all_goals dsimp only at *
            · exact ha_le i ⟨m - 1, by omega⟩ (by change i.1 ≤ m - 1; omega)
            · exact ha_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega)
          · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            all_goals dsimp only at *
            · exfalso; omega
            · exfalso; have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
        · exact mem_pairEnds_iff.mpr ⟨(a i, x), (hcf_mem_iff _).mpr (Or.inl rfl), Or.inr rfl⟩
        · exact le_refl _
        · intro v _ hvge; exact hvge
        · have hne : π.symm ⟨m - 1, by omega⟩ ≠ i := fun h => by
            have := congrArg (fun k => (π k).1) h; simp at this; omega
          exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨m - 1, by omega⟩), b (π (π.symm ⟨m - 1, by omega⟩))),
            (hcf_mem_iff _).mpr (Or.inr ⟨π.symm ⟨m - 1, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
        · exact le_of_lt (lt_of_lt_of_le hreg2 (hb_le _ _ (Nat.zero_le _)))
        · intro v hv hvge
          rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
          · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            all_goals dsimp only at *
            · exfalso; have := ha_le i ⟨m - 1, by omega⟩ (by change i.1 ≤ m - 1; omega); omega
            · exfalso; have := ha_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega); omega
          · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            all_goals dsimp only at *
            · exact le_of_lt (lt_of_lt_of_le hreg2 (hb_le _ _ (Nat.zero_le _)))
            · exact hb_le _ _ (by change (π k).1 ≤ m - 1; omega)
        · intro p hp hgap; rw [Sym2.eq_iff] at hgap
          rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hxb_ne _ h2
            · exact hxa_ne _ h2
          · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
            · have hk0 := ha_inj _ _ h1; subst hk0; exact hπ0 (hb_inj _ _ h2)
            · exact hab_ne _ _ h1
        · intro p hp hgap; rw [Sym2.eq_iff] at hgap
          rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
          · rcases hgap with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact him (congrArg Fin.val (ha_inj _ _ h1))
            · exact hxa_ne _ h2
          · rcases hgap with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact (hxb_ne _ h2.symm).elim
            · exact (hxa_ne _ h1.symm).elim
      -- Combine `hfail2_req` and `hfail1_req`: contradiction!
      rcases hfail2_req with hpi0 | hi0 <;> rcases hfail1_req with him | hpim
      · exact hπm (Fin.ext (by have hi' : i = ⟨m - 1, by omega⟩ := Fin.ext him; rw [← hi', hpi0]))
      · omega
      · omega
      · exact hπ0 (Fin.ext (by have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [← hi', hpim]))

private theorem obstructed_classify {m : ℕ} (hm : 4 ≤ m) {Ω : List ℕ} (hΩ : Ω.Nodup)
    (a b : Fin m → ℕ) (π : Equiv.Perm (Fin m))
    (hπ0 : π ⟨0, by omega⟩ ≠ ⟨m - 1, by omega⟩)
    (hπm : π ⟨m - 1, by omega⟩ ≠ ⟨0, by omega⟩)
    {r : ℕ}
    (hsub : (List.ofFn a ++ List.ofFn b).Sublist (Ω.rotate r))
    (ha0 : (Ω.rotate r).idxOf (a ⟨0, by omega⟩) = 0)
    (ha_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (a j))
    (hab_lt : ∀ i j : Fin m, (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (b j))
    (hb_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (b i) < (Ω.rotate r).idxOf (b j))
    (i : Fin m) {x : ℕ} (hxΩ : x ∈ Ω) (hx : x ∉ pairEnds (bijectionPairs a b π))
    (hfail1 : ¬ IsCrookedPairing Ω (cropFirst (bijectionPairs a b π) ⟨i.1, by simp [bijectionPairs]⟩ x))
    (hfail2 : ¬ IsCrookedPairing Ω (cropSecond (bijectionPairs a b π) ⟨i.1, by simp [bijectionPairs]⟩ x)) :
    (i.1 = 0 ∧ (π i).1 = 0 ∧ (π ⟨1, by omega⟩).1 = m - 1 ∧ (π ⟨m - 1, by omega⟩).1 = 1 ∧
      (((Ω.rotate r).idxOf (a ⟨1, by omega⟩) < (Ω.rotate r).idxOf x ∧
        (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf (a ⟨m - 1, by omega⟩)) ∨
       ((Ω.rotate r).idxOf (b ⟨1, by omega⟩) < (Ω.rotate r).idxOf x ∧
        (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf (b ⟨m - 1, by omega⟩)))) ∨
    (i.1 = m - 1 ∧ (π i).1 = m - 1 ∧ (π ⟨m - 2, by omega⟩).1 = 0 ∧ (π ⟨0, by omega⟩).1 = m - 2 ∧
      (((Ω.rotate r).idxOf (a ⟨0, by omega⟩) < (Ω.rotate r).idxOf x ∧
        (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf (a ⟨m - 2, by omega⟩)) ∨
       ((Ω.rotate r).idxOf (b ⟨0, by omega⟩) < (Ω.rotate r).idxOf x ∧
        (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf (b ⟨m - 2, by omega⟩)))) := by
  by_cases hlt_b0 : (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf (b ⟨0, by omega⟩)
  · exact obstructed_classify_lt_b0 hm hΩ a b π hπ0 hπm hsub ha0 ha_mono hab_lt hb_mono
      i hxΩ hx hfail1 hfail2 hlt_b0
  ·   set Ω' := Ω.rotate r
      set pairs := bijectionPairs a b π
      have hΩ' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
      have hord : CyclicSublist (List.ofFn a ++ List.ofFn b) Ω := ⟨r, hsub⟩
      have htb : IsTwoBankPairing Ω pairs := isTwoBankPairing_bijection hΩ a b hord π
      have hnd : (pairEnds pairs).Nodup := htb.1
      have hlen_pairs : pairs.length = m := by simp [pairs, bijectionPairs]
      let i' : Fin pairs.length := ⟨i.1, by omega⟩
      have hpair_get : ∀ k : Fin m, pairs[k.1]'(by omega) = (a k, b (π k)) := fun k => by
        simp [pairs, bijectionPairs]
      have ha_mem : ∀ k : Fin m, a k ∈ Ω' := fun k =>
        hsub.subset (List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩))
      have hb_mem : ∀ k : Fin m, b k ∈ Ω' := fun k =>
        hsub.subset (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩))
      have hxΩ' : x ∈ Ω' := List.mem_rotate.mpr hxΩ
      have hidx_x_lt : Ω'.idxOf x < Ω'.length := List.idxOf_lt_length_iff.mpr hxΩ'
      have hidx_a_lt : ∀ k : Fin m, Ω'.idxOf (a k) < Ω'.length := fun k =>
        List.idxOf_lt_length_iff.mpr (ha_mem k)
      have hidx_b_lt : ∀ k : Fin m, Ω'.idxOf (b k) < Ω'.length := fun k =>
        List.idxOf_lt_length_iff.mpr (hb_mem k)
      have hidx_x_ne_a : ∀ k : Fin m, Ω'.idxOf x ≠ Ω'.idxOf (a k) := fun k heq => by
        have h1 := List.getElem_idxOf hidx_x_lt
        have h2 := List.getElem_idxOf (hidx_a_lt k)
        have hxak : x = a k := by simp only [heq] at h1; exact h1.symm.trans h2
        exact hx (hxak ▸ mem_pairEnds_iff.mpr ⟨pairs[k.1]'(by omega), List.getElem_mem (by omega),
          by rw [hpair_get k]; exact Or.inl rfl⟩)
      have hidx_x_ne_b : ∀ k : Fin m, Ω'.idxOf x ≠ Ω'.idxOf (b k) := fun k heq => by
        have h1 := List.getElem_idxOf hidx_x_lt
        have h2 := List.getElem_idxOf (hidx_b_lt k)
        have hxbk : x = b k := by simp only [heq] at h1; exact h1.symm.trans h2
        exact hx (hxbk ▸ mem_pairEnds_iff.mpr ⟨pairs[(π.symm k).1]'(by omega),
          List.getElem_mem (by omega), by rw [hpair_get (π.symm k)]; simp⟩)
      have ha_inj : ∀ k₁ k₂ : Fin m, a k₁ = a k₂ → k₁ = k₂ := fun k₁ k₂ h => by
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · exact (Nat.ne_of_lt (ha_mono k₁ k₂ hlt) (congrArg Ω'.idxOf h)).elim
        · rfl
        · exact (Nat.ne_of_gt (ha_mono k₂ k₁ hgt) (congrArg Ω'.idxOf h)).elim
      have hb_inj : ∀ k₁ k₂ : Fin m, b k₁ = b k₂ → k₁ = k₂ := fun k₁ k₂ h => by
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · exact (Nat.ne_of_lt (hb_mono k₁ k₂ hlt) (congrArg Ω'.idxOf h)).elim
        · rfl
        · exact (Nat.ne_of_gt (hb_mono k₂ k₁ hgt) (congrArg Ω'.idxOf h)).elim
      have hab_ne : ∀ k₁ k₂ : Fin m, a k₁ ≠ b k₂ := fun k₁ k₂ h =>
        Nat.ne_of_lt (hab_lt k₁ k₂) (congrArg Ω'.idxOf h)
      have hxa_ne : ∀ k : Fin m, x ≠ a k := fun k h => hidx_x_ne_a k (congrArg Ω'.idxOf h)
      have hxb_ne : ∀ k : Fin m, x ≠ b k := fun k h => hidx_x_ne_b k (congrArg Ω'.idxOf h)
      have ha_le : ∀ k₁ k₂ : Fin m, k₁ ≤ k₂ → Ω'.idxOf (a k₁) ≤ Ω'.idxOf (a k₂) := fun k₁ k₂ h => by
        rcases eq_or_lt_of_le h with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (ha_mono k₁ k₂ hlt)
      have hb_le : ∀ k₁ k₂ : Fin m, k₁ ≤ k₂ → Ω'.idxOf (b k₁) ≤ Ω'.idxOf (b k₂) := fun k₁ k₂ h => by
        rcases eq_or_lt_of_le h with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (hb_mono k₁ k₂ hlt)
      have hlenΩ' : Ω'.length = Ω.length := List.length_rotate Ω r
      have hpair_i' : pairs[i'] = (a i, b (π i)) := hpair_get i
      have hcf_mem_iff : ∀ p, p ∈ cropFirst pairs i' x ↔
          p = (a i, x) ∨ ∃ k : Fin m, k ≠ i ∧ p = (a k, b (π k)) := by
        intro p
        rw [mem_cropFirst_iff, hpair_i']
        constructor
        · rintro (rfl | ⟨k, hki, rfl⟩)
          · exact Or.inl rfl
          · right; refine ⟨⟨k.1, by omega⟩, fun h => hki (Fin.ext (congrArg (Fin.val (n := m)) h)), ?_⟩
            exact hpair_get ⟨k.1, by omega⟩
        · rintro (rfl | ⟨k, hki, rfl⟩)
          · exact Or.inl rfl
          · right; refine ⟨⟨k.1, by omega⟩, fun h => hki (Fin.ext (congrArg (Fin.val (n := pairs.length)) h)), ?_⟩
            exact (hpair_get k).symm
      have hcs_mem_iff : ∀ p, p ∈ cropSecond pairs i' x ↔
          p = (x, b (π i)) ∨ ∃ k : Fin m, k ≠ i ∧ p = (a k, b (π k)) := by
        intro p
        rw [mem_cropSecond_iff, hpair_i']
        constructor
        · rintro (rfl | ⟨k, hki, rfl⟩)
          · exact Or.inl rfl
          · right; refine ⟨⟨k.1, by omega⟩, fun h => hki (Fin.ext (congrArg (Fin.val (n := m)) h)), ?_⟩
            exact hpair_get ⟨k.1, by omega⟩
        · rintro (rfl | ⟨k, hki, rfl⟩)
          · exact Or.inl rfl
          · right; refine ⟨⟨k.1, by omega⟩, fun h => hki (Fin.ext (congrArg (Fin.val (n := pairs.length)) h)), ?_⟩
            exact (hpair_get k).symm
      have hgt_b0 : Ω'.idxOf (b ⟨0, by omega⟩) < Ω'.idxOf x := by
        have := hidx_x_ne_b ⟨0, by omega⟩; omega
      by_cases hreg3 : Ω'.idxOf x < Ω'.idxOf (b ⟨m - 1, by omega⟩)
      · -- **Region 3: `x` lies inside the second block (`b 0 < x < b (m - 1)`)**.
        -- First test `cropFirst` (`a_i x`) with threshold `idx (b 0)` on `Ω'`.
        have hcf_fail_cond :
            ((π i).1 = 0 ∧ Ω'.idxOf (b ⟨1, by omega⟩) < Ω'.idxOf x ∧ (π ⟨m - 1, by omega⟩).1 = 1) ∨
            ((π i).1 = m - 1 ∧ Ω'.idxOf x < Ω'.idxOf (b ⟨m - 2, by omega⟩) ∧ (π ⟨0, by omega⟩).1 = m - 2) := by
          by_contra hnot
          push Not at hnot
          obtain ⟨hnot1, hnot2⟩ := hnot
          let rmin := if (π i).1 ≠ 0 then b ⟨0, by omega⟩
            else if Ω'.idxOf x < Ω'.idxOf (b ⟨1, by omega⟩) then x else b ⟨1, by omega⟩
          let rmax := if (π i).1 ≠ m - 1 then b ⟨m - 1, by omega⟩
            else if Ω'.idxOf (b ⟨m - 2, by omega⟩) < Ω'.idxOf x then x else b ⟨m - 2, by omega⟩
          apply hfail1
          apply isCrookedPairing_of_split hΩ (Ω' := Ω') rfl (Ω'.idxOf (b ⟨0, by omega⟩))
            (by have := hidx_b_lt ⟨0, by omega⟩; omega)
            (pairEnds_cropFirst_nodup hnd i' hx)
            (lmin := a ⟨0, by omega⟩) (lmax := a ⟨m - 1, by omega⟩)
            (rmin := rmin) (rmax := rmax)
          · intro p hp
            rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · left; exact ⟨ha_mem i, hab_lt i _, hxΩ', le_of_lt hgt_b0⟩
            · left; exact ⟨ha_mem k, hab_lt k _, hb_mem _, hb_le _ _ (Nat.zero_le _)⟩
          · by_cases hi0 : i.1 = 0
            · exact mem_pairEnds_iff.mpr ⟨(a i, x), (hcf_mem_iff _).mpr (Or.inl rfl),
                Or.inl (by congr 1; exact Fin.ext hi0.symm)⟩
            · exact mem_pairEnds_iff.mpr ⟨(a ⟨0, by omega⟩, b (π ⟨0, by omega⟩)),
                (hcf_mem_iff _).mpr (Or.inr ⟨⟨0, by omega⟩, fun h => hi0 (congrArg Fin.val h).symm, rfl⟩),
                Or.inl rfl⟩
          · exact hab_lt _ _
          · intro u _ _; rw [ha0]; exact Nat.zero_le _
          · by_cases him : i.1 = m - 1
            · exact mem_pairEnds_iff.mpr ⟨(a i, x), (hcf_mem_iff _).mpr (Or.inl rfl),
                Or.inl (by congr 1; exact Fin.ext him.symm)⟩
            · exact mem_pairEnds_iff.mpr ⟨(a ⟨m - 1, by omega⟩, b (π ⟨m - 1, by omega⟩)),
                (hcf_mem_iff _).mpr (Or.inr ⟨⟨m - 1, by omega⟩, fun h => him (congrArg Fin.val h).symm, rfl⟩),
                Or.inl rfl⟩
          · exact hab_lt _ _
          · intro u hu hult
            rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
            · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exact ha_le i ⟨m - 1, by omega⟩ (by change i.1 ≤ m - 1; omega)
              · exact ha_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega)
            · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exfalso; omega
              · exfalso; have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
          · -- `rmin ∈ pairEnds`
            by_cases hpi0 : (π i).1 = 0
            · simp only [rmin, hpi0, ne_eq, not_true_eq_false, ↓reduceIte]
              split_ifs
              · exact mem_pairEnds_iff.mpr ⟨(a i, x), (hcf_mem_iff _).mpr (Or.inl rfl), Or.inr rfl⟩
              · have hne : π.symm ⟨1, by omega⟩ ≠ i := fun h => by
                  have := congrArg (fun k => (π k).1) h; simp at this; omega
                exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨1, by omega⟩), b (π (π.symm ⟨1, by omega⟩))),
                  (hcf_mem_iff _).mpr (Or.inr ⟨π.symm ⟨1, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
            · simp only [rmin, hpi0, ne_eq, not_false_eq_true, ↓reduceIte]
              have hne : π.symm ⟨0, by omega⟩ ≠ i := fun h => by
                have := congrArg (fun k => (π k).1) h; simp at this; omega
              exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨0, by omega⟩), b (π (π.symm ⟨0, by omega⟩))),
                (hcf_mem_iff _).mpr (Or.inr ⟨π.symm ⟨0, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
          · simp only [rmin]; split_ifs
            · exact le_refl _
            · exact le_of_lt hgt_b0
            · exact hb_le _ _ (Nat.zero_le _)
          · intro v hv hvge
            rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
            · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exfalso; have := hab_lt i ⟨0, by omega⟩; omega
              · exfalso; have := hab_lt k ⟨0, by omega⟩; omega
            · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
              · simp only [rmin]; split_ifs with h1 h2
                · exact le_of_lt hgt_b0
                · exact le_refl _
                · have := hidx_x_ne_b ⟨1, by omega⟩; omega
              · simp only [rmin]; split_ifs with h1 h2
                · exact hb_le _ _ (Nat.zero_le _)
                · have hpk1 : (⟨1, by omega⟩ : Fin m) ≤ π k := by
                    change 1 ≤ (π k).1; by_contra hlt
                    exact hki (π.injective (Fin.ext (by omega)))
                  exact le_of_lt (lt_of_lt_of_le h2 (hb_le _ _ hpk1))
                · have hpk1 : (⟨1, by omega⟩ : Fin m) ≤ π k := by
                    change 1 ≤ (π k).1; by_contra hlt
                    exact hki (π.injective (Fin.ext (by omega)))
                  exact hb_le _ _ hpk1
          · -- `rmax ∈ pairEnds`
            by_cases hpim : (π i).1 = m - 1
            · simp only [rmax, hpim, ne_eq, not_true_eq_false, ↓reduceIte]
              split_ifs
              · exact mem_pairEnds_iff.mpr ⟨(a i, x), (hcf_mem_iff _).mpr (Or.inl rfl), Or.inr rfl⟩
              · have hne : π.symm ⟨m - 2, by omega⟩ ≠ i := fun h => by
                  have := congrArg (fun k => (π k).1) h; simp at this; omega
                exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨m - 2, by omega⟩), b (π (π.symm ⟨m - 2, by omega⟩))),
                  (hcf_mem_iff _).mpr (Or.inr ⟨π.symm ⟨m - 2, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
            · simp only [rmax, hpim, ne_eq, not_false_eq_true, ↓reduceIte]
              have hne : π.symm ⟨m - 1, by omega⟩ ≠ i := fun h => by
                have := congrArg (fun k => (π k).1) h; simp at this; omega
              exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨m - 1, by omega⟩), b (π (π.symm ⟨m - 1, by omega⟩))),
                (hcf_mem_iff _).mpr (Or.inr ⟨π.symm ⟨m - 1, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
          · simp only [rmax]; split_ifs
            · exact hb_le _ _ (Nat.zero_le _)
            · exact le_of_lt hgt_b0
            · exact hb_le _ _ (Nat.zero_le _)
          · intro v hv hvge
            rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
            · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exfalso; have := hab_lt i ⟨0, by omega⟩; omega
              · exfalso; have := hab_lt k ⟨0, by omega⟩; omega
            · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
              · simp only [rmax]; split_ifs with h1 h2
                · exact le_of_lt hreg3
                · exact le_refl _
                · have := hidx_x_ne_b ⟨m - 2, by omega⟩; omega
              · simp only [rmax]; split_ifs with h1 h2
                · exact hb_le (π k) ⟨m - 1, by omega⟩ (by change (π k).1 ≤ m - 1; omega)
                · have hpkm2 : π k ≤ ⟨m - 2, by omega⟩ := by
                    change (π k).1 ≤ m - 2; by_contra hgt
                    exact hki (π.injective (Fin.ext (by omega)))
                  exact le_of_lt (lt_of_le_of_lt (hb_le _ _ hpkm2) h2)
                · have hpkm2 : π k ≤ ⟨m - 2, by omega⟩ := by
                    change (π k).1 ≤ m - 2; by_contra hgt
                    exact hki (π.injective (Fin.ext (by omega)))
                  exact hb_le _ _ hpkm2
          · -- Gap 1: `s(p.1, p.2) ≠ s(a 0, rmax)`
            intro p hp hgap; rw [Sym2.eq_iff] at hgap
            rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · rcases hgap with ⟨h1, h2⟩ | ⟨_, h2⟩
              · simp only [rmax] at h2
                split_ifs at h2 with hpim hxm2
                · exact hxb_ne _ h2
                · have hi0 := ha_inj _ _ h1
                  exact hπ0 (Fin.ext (by rw [← hi0]; exact not_ne_iff.mp hpim))
                · exact hxb_ne _ h2
              · exact hxa_ne _ h2
            · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
              · have hk0 := ha_inj _ _ h1; subst hk0
                simp only [rmax] at h2; split_ifs at h2 with hpim hxm2
                · exact hπ0 (hb_inj _ _ h2)
                · exact (hxb_ne _ h2.symm).elim
                · have hlt : Ω'.idxOf x < Ω'.idxOf (b ⟨m - 2, by omega⟩) := by
                    have := hidx_x_ne_b ⟨m - 2, by omega⟩; omega
                  exact hnot2 (by omega) hlt (congrArg Fin.val (hb_inj _ _ h2))
              · simp only [rmax] at h1; split_ifs at h1
                · exact hab_ne _ _ h1
                · exact (hxa_ne _ h1.symm).elim
                · exact hab_ne _ _ h1
          · -- Gap 2: `s(p.1, p.2) ≠ s(a (m - 1), rmin)`
            intro p hp hgap; rw [Sym2.eq_iff] at hgap
            rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · rcases hgap with ⟨h1, h2⟩ | ⟨_, h2⟩
              · simp only [rmin] at h2
                split_ifs at h2 with hpi0 hx1
                · exact hxb_ne _ h2
                · have him := ha_inj _ _ h1
                  exact hπm (Fin.ext (by rw [← him]; exact not_ne_iff.mp hpi0))
                · exact hxb_ne _ h2
              · exact hxa_ne _ h2
            · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
              · have hkm := ha_inj _ _ h1; subst hkm
                simp only [rmin] at h2; split_ifs at h2 with hpi0 hx1
                · exact hπm (hb_inj _ _ h2)
                · exact (hxb_ne _ h2.symm).elim
                · have hlt : Ω'.idxOf (b ⟨1, by omega⟩) < Ω'.idxOf x := by
                    have := hidx_x_ne_b ⟨1, by omega⟩; omega
                  exact hnot1 (by omega) hlt (congrArg Fin.val (hb_inj _ _ h2))
              · simp only [rmin] at h1; split_ifs at h1
                · exact hab_ne _ _ h1
                · exact (hxa_ne _ h1.symm).elim
                · exact hab_ne _ _ h1
        -- Now test `cropSecond` (`x b_j`) in the two remaining subcases!
        rcases hcf_fail_cond with ⟨hpi0, hxb1, hπm1⟩ | ⟨hpim, hxbm2, hπ0m2⟩
        · -- Subcase B1: `j = 0`, `b 1 < x < b (m - 1)`, `π (m - 1) = 1`.
          -- Move `b 0` after `a (m - 1)` into Block 1: NO rotation needed, threshold `idx (b 0) + 1`!
          left
          by_contra hnot
          have hcond : ¬ (i.1 = 0 ∧ (π ⟨1, by omega⟩).1 = m - 1) := fun ⟨h1, h2⟩ =>
            hnot ⟨h1, hpi0, h2, hπm1, Or.inr ⟨hxb1, hreg3⟩⟩
          have hpi_eq : π i = ⟨0, by omega⟩ := Fin.ext hpi0
          let lmin := if i.1 = 0 then a ⟨1, by omega⟩ else a ⟨0, by omega⟩
          apply hfail2
          apply isCrookedPairing_of_split hΩ (Ω' := Ω') rfl (Ω'.idxOf (b ⟨0, by omega⟩) + 1)
            (by have := hidx_b_lt ⟨0, by omega⟩; omega)
            (pairEnds_cropSecond_nodup hnd i' hx)
            (lmin := lmin) (lmax := b ⟨0, by omega⟩)
            (rmin := b ⟨1, by omega⟩) (rmax := b ⟨m - 1, by omega⟩)
          · intro p hp
            rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
            · right; dsimp only
              have hlt1 := hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega)
              refine ⟨hb_mem (π i), by rw [hpi_eq]; omega, hxΩ', by omega⟩
            · left; dsimp only
              have hpk_ne0 : (π k).1 ≠ 0 := fun h => hki (π.injective (Fin.ext (by omega)))
              have hpk1 : (⟨1, by omega⟩ : Fin m) ≤ π k := by change 1 ≤ (π k).1; omega
              have hlt1 := hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega)
              have hle2 := hb_le ⟨1, by omega⟩ (π k) hpk1
              exact ⟨ha_mem k, lt_trans (hab_lt k ⟨0, by omega⟩) (by omega),
                hb_mem (π k), by omega⟩
          · -- `lmin ∈ pairEnds`
            by_cases hi0 : i.1 = 0
            · simp only [lmin, hi0, ↓reduceIte]
              exact mem_pairEnds_iff.mpr ⟨(a ⟨1, by omega⟩, b (π ⟨1, by omega⟩)),
                (hcs_mem_iff _).mpr (Or.inr ⟨⟨1, by omega⟩, (fun h => by have := congrArg Fin.val h; dsimp at this; omega), rfl⟩),
                Or.inl rfl⟩
            · simp only [lmin, hi0, ↓reduceIte]
              exact mem_pairEnds_iff.mpr ⟨(a ⟨0, by omega⟩, b (π ⟨0, by omega⟩)),
                (hcs_mem_iff _).mpr (Or.inr ⟨⟨0, by omega⟩, fun h => hi0 (congrArg Fin.val h).symm, rfl⟩),
                Or.inl rfl⟩
          · simp only [lmin]; split_ifs
            · have := hab_lt ⟨1, by omega⟩ ⟨0, by omega⟩; omega
            · have := hab_lt ⟨0, by omega⟩ ⟨0, by omega⟩; omega
          · intro u hu hult
            rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
              · exfalso; dsimp only at hult
                have := hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega); omega
              · simp only [lmin]; split_ifs with hi0
                · exact ha_le ⟨1, by omega⟩ k (by
                    change 1 ≤ k.1; by_contra hlt; exact hki (Fin.ext (by omega)))
                · exact ha_le ⟨0, by omega⟩ k (Nat.zero_le _)
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
              · dsimp only; rw [hpi_eq]; simp only [lmin]; split_ifs
                · exact le_of_lt (hab_lt _ _)
                · exact le_of_lt (hab_lt _ _)
              · exfalso; dsimp only at hult
                have hpk_ne0 : (π k).1 ≠ 0 := fun h => hki (π.injective (Fin.ext (by omega)))
                have := hb_mono ⟨0, by omega⟩ (π k) (by change 0 < (π k).1; omega); omega
          · exact mem_pairEnds_iff.mpr ⟨(x, b (π i)), (hcs_mem_iff _).mpr (Or.inl rfl),
              Or.inr (by rw [hpi_eq])⟩
          · omega
          · intro u _ hult; omega
          · have hne : π.symm ⟨1, by omega⟩ ≠ i := fun h => by
              have := congrArg (fun k => (π k).1) h; simp at this; omega
            exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨1, by omega⟩), b (π (π.symm ⟨1, by omega⟩))),
              (hcs_mem_iff _).mpr (Or.inr ⟨π.symm ⟨1, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
          · have := hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega); omega
          · intro v hv hvge
            rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exact le_of_lt hxb1
              · exfalso; have := hab_lt k ⟨0, by omega⟩; omega
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
              · exfalso; dsimp only at hvge; rw [hpi_eq] at hvge; omega
              · have hpk_ne0 : (π k).1 ≠ 0 := fun h => hki (π.injective (Fin.ext (by omega)))
                exact hb_le ⟨1, by omega⟩ (π k) (by change 1 ≤ (π k).1; omega)
          · have hne : π.symm ⟨m - 1, by omega⟩ ≠ i := fun h => by
              have := congrArg (fun k => (π k).1) h; simp at this; omega
            exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨m - 1, by omega⟩), b (π (π.symm ⟨m - 1, by omega⟩))),
              (hcs_mem_iff _).mpr (Or.inr ⟨π.symm ⟨m - 1, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
          · have := hb_mono ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (by change 0 < m - 1; omega); omega
          · intro v hv hvge
            rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exact le_of_lt hreg3
              · exfalso; have := hab_lt k ⟨0, by omega⟩; omega
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exfalso; rw [hpi_eq] at hvge; omega
              · exact hb_le (π k) ⟨m - 1, by omega⟩ (by change (π k).1 ≤ m - 1; omega)
          · -- Gap 1: `s(p.1, p.2) ≠ s(lmin, b (m - 1))`
            intro p hp hgap; rw [Sym2.eq_iff] at hgap
            rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
              · simp only [lmin] at h1; split_ifs at h1 <;> exact hxa_ne _ h1
              · exact hxb_ne _ h1
            · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
              · simp only [lmin] at h1; split_ifs at h1 with hi0
                · have hk1 := ha_inj _ _ h1; subst hk1
                  exact hcond ⟨hi0, congrArg Fin.val (hb_inj _ _ h2)⟩
                · have hk0 := ha_inj _ _ h1; subst hk0
                  exact hπ0 (hb_inj _ _ h2)
              · exact hab_ne _ _ h1
          · -- Gap 2: `s(p.1, p.2) ≠ s(b 0, b 1)`
            intro p hp hgap; rw [Sym2.eq_iff] at hgap
            rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxb_ne _ h1
              · exact hxb_ne _ h1
            · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hab_ne _ _ h1
              · exact hab_ne _ _ h1
        · -- Subcase B2: `j = m - 1`, `b 0 < x < b (m - 2)`, `π 0 = m - 2`.
          -- Move `b (m - 1)` before `a 0` into Block 1 by rotating `Ω'` by `d := idx (b (m - 1))`!
          right
          by_contra hnot
          have hcond : ¬ (i.1 = m - 1 ∧ (π ⟨m - 2, by omega⟩).1 = 0) := fun ⟨h1, h2⟩ =>
            hnot ⟨h1, hpim, h2, hπ0m2, Or.inr ⟨hgt_b0, hxbm2⟩⟩
          have hpi_eq : π i = ⟨m - 1, by omega⟩ := Fin.ext hpim
          set d := Ω'.idxOf (b ⟨m - 1, by omega⟩)
          have hd_lt : d < Ω'.length := hidx_b_lt ⟨m - 1, by omega⟩
          have hrot_d : ∀ v ∈ Ω', (Ω.rotate (r + d)).idxOf v =
              if d ≤ Ω'.idxOf v then Ω'.idxOf v - d else Ω'.idxOf v + Ω.length - d := by
            intro v hv
            rw [← List.rotate_rotate, idxOf_rotate_shift hΩ' hd_lt hv, hlenΩ']
          have hrot_bm : (Ω.rotate (r + d)).idxOf (b ⟨m - 1, by omega⟩) = 0 := by
            rw [hrot_d _ (hb_mem _)]; simp [d]
          have hrot_a : ∀ k : Fin m, (Ω.rotate (r + d)).idxOf (a k) =
              Ω'.idxOf (a k) + Ω.length - d := by
            intro k; rw [hrot_d _ (ha_mem k)]
            have := hab_lt k ⟨m - 1, by omega⟩; simp [d, show ¬ d ≤ Ω'.idxOf (a k) by omega]
          have hrot_b_lt : ∀ k : Fin m, k.1 < m - 1 → (Ω.rotate (r + d)).idxOf (b k) =
              Ω'.idxOf (b k) + Ω.length - d := by
            intro k hk; rw [hrot_d _ (hb_mem k)]
            have := hb_mono k ⟨m - 1, by omega⟩ (by change k.1 < m - 1; omega)
            simp [d, show ¬ d ≤ Ω'.idxOf (b k) by omega]
          have hrot_x : (Ω.rotate (r + d)).idxOf x = Ω'.idxOf x + Ω.length - d := by
            rw [hrot_d x hxΩ']; simp [d, show ¬ d ≤ Ω'.idxOf x by omega]
          let lmax := if i.1 = m - 1 then a ⟨m - 2, by omega⟩ else a ⟨m - 1, by omega⟩
          set t := Ω'.idxOf (b ⟨0, by omega⟩) + Ω.length - d
          have ht_le : t ≤ Ω.length := by
            have := hb_mono ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (by change 0 < m - 1; omega)
            omega
          apply hfail2
          apply isCrookedPairing_of_split hΩ (r := r + d) rfl t ht_le
            (pairEnds_cropSecond_nodup hnd i' hx)
            (lmin := b ⟨m - 1, by omega⟩) (lmax := lmax)
            (rmin := b ⟨0, by omega⟩) (rmax := b ⟨m - 2, by omega⟩)
          · intro p hp
            rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
            · right
              refine ⟨List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem (π i))), ?_,
                List.mem_rotate.mpr hxΩ, ?_⟩
              · rw [hpi_eq, hrot_bm]; have := hb_mono ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (by change 0 < m - 1; omega); omega
              · rw [hrot_x]; omega
            · left
              have hpk_lt : (π k).1 < m - 1 := by
                have hne : (π k).1 ≠ m - 1 := fun h => hki (π.injective (Fin.ext (by omega)))
                omega
              refine ⟨List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem k)), ?_,
                List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem (π k))), ?_⟩
              · rw [hrot_a k]; have := hab_lt k ⟨0, by omega⟩; omega
              · rw [hrot_b_lt (π k) hpk_lt]; have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
          · exact mem_pairEnds_iff.mpr ⟨(x, b (π i)), (hcs_mem_iff _).mpr (Or.inl rfl),
              Or.inr (by rw [hpi_eq])⟩
          · rw [hrot_bm]; have := hb_mono ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (by change 0 < m - 1; omega); omega
          · intro u _ _; rw [hrot_bm]; exact Nat.zero_le _
          · by_cases him : i.1 = m - 1
            · simp only [lmax, him, ↓reduceIte]
              exact mem_pairEnds_iff.mpr ⟨(a ⟨m - 2, by omega⟩, b (π ⟨m - 2, by omega⟩)),
                (hcs_mem_iff _).mpr (Or.inr ⟨⟨m - 2, by omega⟩, (fun h => by have := congrArg Fin.val h; dsimp at this; omega), rfl⟩),
                Or.inl rfl⟩
            · simp only [lmax, him, ↓reduceIte]
              exact mem_pairEnds_iff.mpr ⟨(a ⟨m - 1, by omega⟩, b (π ⟨m - 1, by omega⟩)),
                (hcs_mem_iff _).mpr (Or.inr ⟨⟨m - 1, by omega⟩, fun h => him (congrArg Fin.val h).symm, rfl⟩),
                Or.inl rfl⟩
          · simp only [lmax]; split_ifs
            · rw [hrot_a]; have := hab_lt ⟨m - 2, by omega⟩ ⟨0, by omega⟩; omega
            · rw [hrot_a]; have := hab_lt ⟨m - 1, by omega⟩ ⟨0, by omega⟩; omega
          · intro u hu hult
            rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
              · exfalso; rw [hrot_x] at hult; omega
              · rw [hrot_a k]; simp only [lmax]; split_ifs with him
                · rw [hrot_a]
                  have := ha_le k ⟨m - 2, by omega⟩ (by
                    change k.1 ≤ m - 2; by_contra hgt; exact hki (Fin.ext (by omega)))
                  omega
                · rw [hrot_a]
                  have := ha_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega); omega
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
              · rw [hpi_eq, hrot_bm]; exact Nat.zero_le _
              · exfalso
                have hpk_lt : (π k).1 < m - 1 := by
                  have hne : (π k).1 ≠ m - 1 := fun h => hki (π.injective (Fin.ext (by omega)))
                  omega
                rw [hrot_b_lt (π k) hpk_lt] at hult
                have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
          · have hne : π.symm ⟨0, by omega⟩ ≠ i := fun h => by
              have := congrArg (fun k => (π k).1) h; simp at this; omega
            exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨0, by omega⟩), b (π (π.symm ⟨0, by omega⟩))),
              (hcs_mem_iff _).mpr (Or.inr ⟨π.symm ⟨0, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
          · rw [hrot_b_lt ⟨0, by omega⟩ (by change 0 < m - 1; omega)]
          · intro v _ hvge; rw [hrot_b_lt ⟨0, by omega⟩ (by change 0 < m - 1; omega)]; exact hvge
          · have hne : π.symm ⟨m - 2, by omega⟩ ≠ i := fun h => by
              have := congrArg (fun k => (π k).1) h; simp at this; omega
            exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨m - 2, by omega⟩), b (π (π.symm ⟨m - 2, by omega⟩))),
              (hcs_mem_iff _).mpr (Or.inr ⟨π.symm ⟨m - 2, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
          · rw [hrot_b_lt ⟨m - 2, by omega⟩ (by change m - 2 < m - 1; omega)]
            have := hb_le ⟨0, by omega⟩ ⟨m - 2, by omega⟩ (Nat.zero_le _); omega
          · intro v hv hvge
            rw [hrot_b_lt ⟨m - 2, by omega⟩ (by change m - 2 < m - 1; omega)]
            rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · rw [hrot_x]; omega
              · exfalso; rw [hrot_a k] at hvge; have := hab_lt k ⟨0, by omega⟩; omega
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, hki, rfl⟩
              · exfalso; rw [hpi_eq, hrot_bm] at hvge
                have := hb_mono ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (by change 0 < m - 1; omega); omega
              · have hpk_lt : (π k).1 < m - 1 := by
                  have hne : (π k).1 ≠ m - 1 := fun h => hki (π.injective (Fin.ext (by omega)))
                  omega
                rw [hrot_b_lt (π k) hpk_lt]
                have := hb_le (π k) ⟨m - 2, by omega⟩ (by change (π k).1 ≤ m - 2; omega); omega
          · -- Gap 1: `s(p.1, p.2) ≠ s(b (m - 1), b (m - 2))`
            intro p hp hgap; rw [Sym2.eq_iff] at hgap
            rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxb_ne _ h1
              · exact hxb_ne _ h1
            · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hab_ne _ _ h1
              · exact hab_ne _ _ h1
          · -- Gap 2: `s(p.1, p.2) ≠ s(lmax, b 0)`
            intro p hp hgap; rw [Sym2.eq_iff] at hgap
            rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
              · simp only [lmax] at h1; split_ifs at h1 <;> exact hxa_ne _ h1
              · exact hxb_ne _ h1
            · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
              · simp only [lmax] at h1; split_ifs at h1 with him
                · have hkm2 := ha_inj _ _ h1; subst hkm2
                  exact hcond ⟨him, congrArg Fin.val (hb_inj _ _ h2)⟩
                · have hkm := ha_inj _ _ h1; subst hkm
                  exact hπm (hb_inj _ _ h2)
              · exact hab_ne _ _ h1
      · -- **Region 4: `x` lies in Gap 2 (`b (m - 1) < x`)** — never obstructed!
        exfalso
        have hgt_bm : Ω'.idxOf (b ⟨m - 1, by omega⟩) < Ω'.idxOf x := by
          have := hidx_x_ne_b ⟨m - 1, by omega⟩; omega
        -- Failure of `cropFirst` (`a_i x`) requires `i = 0 ∨ j = 0`.
        have hfail1_req : i.1 = 0 ∨ (π i).1 = 0 := by
          by_contra hnot
          push Not at hnot
          obtain ⟨hi0, hpi0⟩ := hnot
          apply hfail1
          apply isCrookedPairing_of_split hΩ (Ω' := Ω') rfl (Ω'.idxOf (b ⟨0, by omega⟩))
            (by have := hidx_b_lt ⟨0, by omega⟩; omega)
            (pairEnds_cropFirst_nodup hnd i' hx)
            (lmin := a ⟨0, by omega⟩) (lmax := a ⟨m - 1, by omega⟩)
            (rmin := b ⟨0, by omega⟩) (rmax := x)
          · intro p hp
            rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · left; exact ⟨ha_mem i, hab_lt i _, hxΩ', le_of_lt hgt_b0⟩
            · left; exact ⟨ha_mem k, hab_lt k _, hb_mem _, hb_le _ _ (Nat.zero_le _)⟩
          · exact mem_pairEnds_iff.mpr ⟨(a ⟨0, by omega⟩, b (π ⟨0, by omega⟩)),
              (hcf_mem_iff _).mpr (Or.inr ⟨⟨0, by omega⟩, fun h => hi0 (congrArg Fin.val h).symm, rfl⟩),
              Or.inl rfl⟩
          · exact hab_lt _ _
          · intro u _ _; rw [ha0]; exact Nat.zero_le _
          · by_cases him : i.1 = m - 1
            · exact mem_pairEnds_iff.mpr ⟨(a i, x), (hcf_mem_iff _).mpr (Or.inl rfl),
                Or.inl (by congr 1; exact Fin.ext him.symm)⟩
            · exact mem_pairEnds_iff.mpr ⟨(a ⟨m - 1, by omega⟩, b (π ⟨m - 1, by omega⟩)),
                (hcf_mem_iff _).mpr (Or.inr ⟨⟨m - 1, by omega⟩, fun h => him (congrArg Fin.val h).symm, rfl⟩),
                Or.inl rfl⟩
          · exact hab_lt _ _
          · intro u hu hult
            rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
            · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exact ha_le i ⟨m - 1, by omega⟩ (by change i.1 ≤ m - 1; omega)
              · exact ha_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega)
            · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exfalso; omega
              · exfalso; have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
          · have hne : π.symm ⟨0, by omega⟩ ≠ i := fun h => by
              have := congrArg (fun k => (π k).1) h; simp at this; omega
            exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨0, by omega⟩), b (π (π.symm ⟨0, by omega⟩))),
              (hcf_mem_iff _).mpr (Or.inr ⟨π.symm ⟨0, by omega⟩, hne, rfl⟩), Or.inr (by simp)⟩
          · exact le_refl _
          · intro v _ hvge; exact hvge
          · exact mem_pairEnds_iff.mpr ⟨(a i, x), (hcf_mem_iff _).mpr (Or.inl rfl), Or.inr rfl⟩
          · exact le_of_lt hgt_b0
          · intro v hv hvge
            rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
            · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exfalso; have := hab_lt i ⟨0, by omega⟩; omega
              · exfalso; have := hab_lt k ⟨0, by omega⟩; omega
            · rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exact le_refl _
              · exact le_of_lt (lt_of_le_of_lt (hb_le (π k) ⟨m - 1, by omega⟩ (by change (π k).1 ≤ m - 1; omega)) hgt_bm)
          · intro p hp hgap; rw [Sym2.eq_iff] at hgap
            rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · rcases hgap with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hi0 (congrArg Fin.val (ha_inj _ _ h1))
              · exact hxa_ne _ h2
            · rcases hgap with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact (hxb_ne _ h2.symm).elim
              · exact (hxa_ne _ h1.symm).elim
          · intro p hp hgap; rw [Sym2.eq_iff] at hgap
            rcases (hcf_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hxb_ne _ h2
              · exact hxa_ne _ h2
            · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
              · have hkm := ha_inj _ _ h1; subst hkm; exact hπm (hb_inj _ _ h2)
              · exact hab_ne _ _ h1
        -- Failure of `cropSecond` (`x b_j`) requires `j = m - 1 ∨ i = m - 1`.
        have hfail2_req : (π i).1 = m - 1 ∨ i.1 = m - 1 := by
          by_contra hnot
          push Not at hnot
          obtain ⟨hpim, him⟩ := hnot
          set d := Ω'.idxOf x
          have hd_lt : d < Ω'.length := hidx_x_lt
          have hrot_d : ∀ v ∈ Ω', (Ω.rotate (r + d)).idxOf v =
              if d ≤ Ω'.idxOf v then Ω'.idxOf v - d else Ω'.idxOf v + Ω.length - d := by
            intro v hv; rw [← List.rotate_rotate, idxOf_rotate_shift hΩ' hd_lt hv, hlenΩ']
          have hrot_x : (Ω.rotate (r + d)).idxOf x = 0 := by
            rw [hrot_d x hxΩ']; simp [d]
          have hrot_a : ∀ k : Fin m, (Ω.rotate (r + d)).idxOf (a k) =
              Ω'.idxOf (a k) + Ω.length - d := by
            intro k; rw [hrot_d _ (ha_mem k)]
            have := hab_lt k ⟨m - 1, by omega⟩; simp [d, show ¬ d ≤ Ω'.idxOf (a k) by omega]
          have hrot_b : ∀ k : Fin m, (Ω.rotate (r + d)).idxOf (b k) =
              Ω'.idxOf (b k) + Ω.length - d := by
            intro k; rw [hrot_d _ (hb_mem k)]
            have := hb_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega)
            simp [d, show ¬ d ≤ Ω'.idxOf (b k) by omega]
          set t := Ω'.idxOf (b ⟨0, by omega⟩) + Ω.length - d
          have ht_le : t ≤ Ω.length := by omega
          apply hfail2
          apply isCrookedPairing_of_split hΩ (r := r + d) rfl t ht_le
            (pairEnds_cropSecond_nodup hnd i' hx)
            (lmin := x) (lmax := a ⟨m - 1, by omega⟩)
            (rmin := b ⟨0, by omega⟩) (rmax := b ⟨m - 1, by omega⟩)
          · intro p hp
            rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · left
              refine ⟨List.mem_rotate.mpr hxΩ, ?_,
                List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem (π i))), ?_⟩
              · rw [hrot_x]; omega
              · rw [hrot_b (π i)]; have := hb_le ⟨0, by omega⟩ (π i) (Nat.zero_le _); omega
            · left
              refine ⟨List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem k)), ?_,
                List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem (π k))), ?_⟩
              · rw [hrot_a k]; have := hab_lt k ⟨0, by omega⟩; omega
              · rw [hrot_b (π k)]; have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
          · exact mem_pairEnds_iff.mpr ⟨(x, b (π i)), (hcs_mem_iff _).mpr (Or.inl rfl), Or.inl rfl⟩
          · rw [hrot_x]; omega
          · intro u _ _; rw [hrot_x]; exact Nat.zero_le _
          · exact mem_pairEnds_iff.mpr ⟨(a ⟨m - 1, by omega⟩, b (π ⟨m - 1, by omega⟩)),
              (hcs_mem_iff _).mpr (Or.inr ⟨⟨m - 1, by omega⟩, fun h => him (congrArg Fin.val h).symm, rfl⟩),
              Or.inl rfl⟩
          · rw [hrot_a]; have := hab_lt ⟨m - 1, by omega⟩ ⟨0, by omega⟩; omega
          · intro u hu hult
            rw [hrot_a ⟨m - 1, by omega⟩]
            rcases mem_pairEnds_iff.mp hu with ⟨p, hp, rfl | rfl⟩
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · rw [hrot_x]; exact Nat.zero_le _
              · rw [hrot_a k]; have := ha_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega); omega
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exfalso; rw [hrot_b (π i)] at hult
                have := hb_le ⟨0, by omega⟩ (π i) (Nat.zero_le _); omega
              · exfalso; rw [hrot_b (π k)] at hult
                have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
          · by_cases hpi : π.symm ⟨0, by omega⟩ = i
            · exact mem_pairEnds_iff.mpr ⟨(x, b (π i)), (hcs_mem_iff _).mpr (Or.inl rfl),
                Or.inr (by rw [← hpi, Equiv.apply_symm_apply])⟩
            · exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨0, by omega⟩), b (π (π.symm ⟨0, by omega⟩))),
                (hcs_mem_iff _).mpr (Or.inr ⟨π.symm ⟨0, by omega⟩, hpi, rfl⟩), Or.inr (by simp)⟩
          · rw [hrot_b ⟨0, by omega⟩]
          · intro v _ hvge; rw [hrot_b ⟨0, by omega⟩]; exact hvge
          · by_cases hpi : π.symm ⟨m - 1, by omega⟩ = i
            · exact mem_pairEnds_iff.mpr ⟨(x, b (π i)), (hcs_mem_iff _).mpr (Or.inl rfl),
                Or.inr (by rw [← hpi, Equiv.apply_symm_apply])⟩
            · exact mem_pairEnds_iff.mpr ⟨(a (π.symm ⟨m - 1, by omega⟩), b (π (π.symm ⟨m - 1, by omega⟩))),
                (hcs_mem_iff _).mpr (Or.inr ⟨π.symm ⟨m - 1, by omega⟩, hpi, rfl⟩), Or.inr (by simp)⟩
          · rw [hrot_b ⟨m - 1, by omega⟩]; have := hb_le ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (Nat.zero_le _); omega
          · intro v hv hvge
            rw [hrot_b ⟨m - 1, by omega⟩]
            rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · exfalso; rw [hrot_x] at hvge; omega
              · exfalso; rw [hrot_a k] at hvge; have := hab_lt k ⟨0, by omega⟩; omega
            · rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
              all_goals dsimp only at *
              · rw [hrot_b (π i)]; have := hb_le (π i) ⟨m - 1, by omega⟩ (by change (π i).1 ≤ m - 1; omega); omega
              · rw [hrot_b (π k)]; have := hb_le (π k) ⟨m - 1, by omega⟩ (by change (π k).1 ≤ m - 1; omega); omega
          · intro p hp hgap; rw [Sym2.eq_iff] at hgap
            rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · rcases hgap with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hpim (congrArg Fin.val (hb_inj _ _ h2))
              · exact hxb_ne _ h1
            · rcases hgap with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (hxa_ne _ h1.symm).elim
              · exact (hxb_ne _ h2.symm).elim
          · intro p hp hgap; rw [Sym2.eq_iff] at hgap
            rcases (hcs_mem_iff p).mp hp with rfl | ⟨k, _, rfl⟩
            · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxa_ne _ h1
              · exact hxb_ne _ h1
            · rcases hgap with ⟨h1, h2⟩ | ⟨h1, _⟩
              · have hkm := ha_inj _ _ h1; subst hkm; exact hπm (hb_inj _ _ h2)
              · exact hab_ne _ _ h1
        -- Combine `hfail1_req` and `hfail2_req`: contradiction!
        rcases hfail1_req with hi0 | hpi0 <;> rcases hfail2_req with hpim | him
        · exact hπ0 (Fin.ext (by have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [← hi', hpim]))
        · omega
        · omega
        · exact hπm (Fin.ext (by have hi' : i = ⟨m - 1, by omega⟩ := Fin.ext him; rw [← hi', hpi0]))

/-! ## Step 2 of Lemma 11.5: Double restriction and discard on the unique obstructed path -/

/-- Following the proof of Lemma 11.5: in the Type 0 obstructed configuration
(`π 0 = 0`, `π 1 = m - 1`, `π (m - 1) = 1`), given two distinct fresh positions `x₁, x₂` lying
strictly between `a 1, a (m - 1)` or strictly between `b 1, b (m - 1)`, keeping the two disjoint
end pieces `(a 0, x₁)` and `(x₂, b 0)` and discarding path `2` retains a crooked two-boundary
pairing of order `m`. -/
private theorem doubleCropDiscard_type0 {m : ℕ} (hm : 4 ≤ m) {Ω : List ℕ} (hΩ : Ω.Nodup)
    (a b : Fin m → ℕ) (π : Equiv.Perm (Fin m))
    (hπ0 : (π ⟨0, by omega⟩).1 = 0)
    (hπ1 : (π ⟨1, by omega⟩).1 = m - 1)
    (hπm : (π ⟨m - 1, by omega⟩).1 = 1)
    {r : ℕ}
    (hsub : (List.ofFn a ++ List.ofFn b).Sublist (Ω.rotate r))
    (ha0 : (Ω.rotate r).idxOf (a ⟨0, by omega⟩) = 0)
    (ha_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (a j))
    (hab_lt : ∀ i j : Fin m, (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (b j))
    (hb_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (b i) < (Ω.rotate r).idxOf (b j))
    {x₁ x₂ : ℕ} (hx₁Ω : x₁ ∈ Ω) (hx₂Ω : x₂ ∈ Ω)
    (hx₁ : x₁ ∉ pairEnds (bijectionPairs a b π)) (hx₂ : x₂ ∉ pairEnds (bijectionPairs a b π))
    (hx12 : x₁ ≠ x₂)
    (hx₁_loc :
      ((Ω.rotate r).idxOf (a ⟨1, by omega⟩) < (Ω.rotate r).idxOf x₁ ∧
       (Ω.rotate r).idxOf x₁ < (Ω.rotate r).idxOf (a ⟨m - 1, by omega⟩)) ∨
      ((Ω.rotate r).idxOf (b ⟨1, by omega⟩) < (Ω.rotate r).idxOf x₁ ∧
       (Ω.rotate r).idxOf x₁ < (Ω.rotate r).idxOf (b ⟨m - 1, by omega⟩)))
    (hx₂_loc :
      ((Ω.rotate r).idxOf (a ⟨1, by omega⟩) < (Ω.rotate r).idxOf x₂ ∧
       (Ω.rotate r).idxOf x₂ < (Ω.rotate r).idxOf (a ⟨m - 1, by omega⟩)) ∨
      ((Ω.rotate r).idxOf (b ⟨1, by omega⟩) < (Ω.rotate r).idxOf x₂ ∧
       (Ω.rotate r).idxOf x₂ < (Ω.rotate r).idxOf (b ⟨m - 1, by omega⟩))) :
    IsCrookedPairing Ω (doubleCropDiscard (bijectionPairs a b π)
      ⟨0, by simp [bijectionPairs]; omega⟩ ⟨2, by simp [bijectionPairs]; omega⟩ x₁ x₂) := by
  set Ω' := Ω.rotate r
  set pairs := bijectionPairs a b π
  have hΩ' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  have hlenΩ' : Ω'.length = Ω.length := List.length_rotate Ω r
  have hord : CyclicSublist (List.ofFn a ++ List.ofFn b) Ω := ⟨r, hsub⟩
  have hnd : (pairEnds pairs).Nodup := (isTwoBankPairing_bijection hΩ a b hord π).1
  have hlen_pairs : pairs.length = m := by simp [pairs, bijectionPairs]
  let p0 : Fin pairs.length := ⟨0, by omega⟩
  let d2 : Fin pairs.length := ⟨2, by omega⟩
  have hdp : d2 ≠ p0 := fun h => by have := congrArg Fin.val h; dsimp [p0, d2] at this; omega
  have hnd' := pairEnds_doubleCropDiscard_nodup hnd hdp hx₁ hx₂ hx12
  have hpair_get : ∀ k : Fin m, pairs[k.1]'(by omega) = (a k, b (π k)) := fun k => by
    simp [pairs, bijectionPairs]
  have hπ0' : π ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hπ0
  have hπ1' : π ⟨1, by omega⟩ = ⟨m - 1, by omega⟩ := Fin.ext hπ1
  have hπm' : π ⟨m - 1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hπm
  have hp0_get : pairs[p0] = (a ⟨0, by omega⟩, b ⟨0, by omega⟩) := by
    have := hpair_get ⟨0, by omega⟩; rw [hπ0'] at this; exact this
  have hd_mem : ∀ q, q ∈ doubleCropDiscard pairs p0 d2 x₁ x₂ ↔
      q = (a ⟨0, by omega⟩, x₁) ∨ q = (x₂, b ⟨0, by omega⟩) ∨
      ∃ k : Fin m, k.1 ≠ 0 ∧ k.1 ≠ 2 ∧ q = (a k, b (π k)) := by
    intro q
    rw [mem_doubleCropDiscard_iff hdp, hp0_get]
    constructor
    · rintro (rfl | rfl | ⟨k, hkp, hkd, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · right; right
        refine ⟨⟨k.1, by omega⟩, fun h => hkp (Fin.ext h), fun h => hkd (Fin.ext h),
          hpair_get ⟨k.1, by omega⟩⟩
    · rintro (rfl | rfl | ⟨k, hk0, hk2, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · right; right
        refine ⟨⟨k.1, by omega⟩, fun h => hk0 (congrArg (Fin.val (n := pairs.length)) h),
          fun h => hk2 (congrArg (Fin.val (n := pairs.length)) h),
          (hpair_get k).symm⟩
  have ha_mem : ∀ k : Fin m, a k ∈ Ω' := fun k =>
    hsub.subset (List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩))
  have hb_mem : ∀ k : Fin m, b k ∈ Ω' := fun k =>
    hsub.subset (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩))
  have hx₁Ω' : x₁ ∈ Ω' := List.mem_rotate.mpr hx₁Ω
  have hx₂Ω' : x₂ ∈ Ω' := List.mem_rotate.mpr hx₂Ω
  have hidx_a_lt : ∀ k : Fin m, Ω'.idxOf (a k) < Ω'.length := fun k =>
    List.idxOf_lt_length_iff.mpr (ha_mem k)
  have hidx_b_lt : ∀ k : Fin m, Ω'.idxOf (b k) < Ω'.length := fun k =>
    List.idxOf_lt_length_iff.mpr (hb_mem k)
  have ha_le : ∀ k₁ k₂ : Fin m, k₁ ≤ k₂ → Ω'.idxOf (a k₁) ≤ Ω'.idxOf (a k₂) := fun k₁ k₂ h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (ha_mono k₁ k₂ hlt)
  have hb_le : ∀ k₁ k₂ : Fin m, k₁ ≤ k₂ → Ω'.idxOf (b k₁) ≤ Ω'.idxOf (b k₂) := fun k₁ k₂ h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (hb_mono k₁ k₂ hlt)
  have ha_inj : ∀ k₁ k₂ : Fin m, a k₁ = a k₂ → k₁ = k₂ := fun k₁ k₂ h => by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact (Nat.ne_of_lt (ha_mono k₁ k₂ hlt) (congrArg Ω'.idxOf h)).elim
    · rfl
    · exact (Nat.ne_of_gt (ha_mono k₂ k₁ hgt) (congrArg Ω'.idxOf h)).elim
  have hb_inj : ∀ k₁ k₂ : Fin m, b k₁ = b k₂ → k₁ = k₂ := fun k₁ k₂ h => by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact (Nat.ne_of_lt (hb_mono k₁ k₂ hlt) (congrArg Ω'.idxOf h)).elim
    · rfl
    · exact (Nat.ne_of_gt (hb_mono k₂ k₁ hgt) (congrArg Ω'.idxOf h)).elim
  have hab_ne : ∀ k₁ k₂ : Fin m, a k₁ ≠ b k₂ := fun k₁ k₂ h =>
    Nat.ne_of_lt (hab_lt k₁ k₂) (congrArg Ω'.idxOf h)
  have hx₁a_ne : ∀ k : Fin m, x₁ ≠ a k := fun k h =>
    hx₁ (h ▸ mem_pairEnds_iff.mpr ⟨pairs[k.1]'(by omega), List.getElem_mem (by omega),
      by rw [hpair_get k]; exact Or.inl rfl⟩)
  have hx₁b_ne : ∀ k : Fin m, x₁ ≠ b k := fun k h =>
    hx₁ (h ▸ mem_pairEnds_iff.mpr ⟨pairs[(π.symm k).1]'(by omega), List.getElem_mem (by omega),
      by rw [hpair_get (π.symm k)]; simp⟩)
  have hx₂a_ne : ∀ k : Fin m, x₂ ≠ a k := fun k h =>
    hx₂ (h ▸ mem_pairEnds_iff.mpr ⟨pairs[k.1]'(by omega), List.getElem_mem (by omega),
      by rw [hpair_get k]; exact Or.inl rfl⟩)
  have hx₂b_ne : ∀ k : Fin m, x₂ ≠ b k := fun k h =>
    hx₂ (h ▸ mem_pairEnds_iff.mpr ⟨pairs[(π.symm k).1]'(by omega), List.getElem_mem (by omega),
      by rw [hpair_get (π.symm k)]; simp⟩)
  -- Helper: membership of the four untouched extreme ends in `pairEnds (doubleCropDiscard ...)`
  have ha0_in : a ⟨0, by omega⟩ ∈ pairEnds (doubleCropDiscard pairs p0 d2 x₁ x₂) :=
    mem_pairEnds_iff.mpr ⟨_, (hd_mem _).mpr (Or.inl rfl), Or.inl rfl⟩
  have hb0_in : b ⟨0, by omega⟩ ∈ pairEnds (doubleCropDiscard pairs p0 d2 x₁ x₂) :=
    mem_pairEnds_iff.mpr ⟨_, (hd_mem _).mpr (Or.inr (Or.inl rfl)), Or.inr rfl⟩
  have ha1_in : a ⟨1, by omega⟩ ∈ pairEnds (doubleCropDiscard pairs p0 d2 x₁ x₂) :=
    mem_pairEnds_iff.mpr ⟨_, (hd_mem _).mpr (Or.inr (Or.inr ⟨⟨1, by omega⟩, by omega, by omega, rfl⟩)),
      Or.inl rfl⟩
  have hbm_in : b ⟨m - 1, by omega⟩ ∈ pairEnds (doubleCropDiscard pairs p0 d2 x₁ x₂) :=
    mem_pairEnds_iff.mpr ⟨_, (hd_mem _).mpr (Or.inr (Or.inr ⟨⟨1, by omega⟩, by omega, by omega, rfl⟩)),
      Or.inr (by rw [hπ1'])⟩
  have ham_in : a ⟨m - 1, by omega⟩ ∈ pairEnds (doubleCropDiscard pairs p0 d2 x₁ x₂) :=
    mem_pairEnds_iff.mpr ⟨_, (hd_mem _).mpr (Or.inr (Or.inr ⟨⟨m - 1, by omega⟩, by omega, by omega, rfl⟩)),
      Or.inl rfl⟩
  have hb1_in : b ⟨1, by omega⟩ ∈ pairEnds (doubleCropDiscard pairs p0 d2 x₁ x₂) :=
    mem_pairEnds_iff.mpr ⟨_, (hd_mem _).mpr (Or.inr (Or.inr ⟨⟨m - 1, by omega⟩, by omega, by omega, rfl⟩)),
      Or.inr (by rw [hπm'])⟩
  -- Rotation by 1 helper (used when `x₁` is in Block 1, moving `a 0` after `b (m - 1)`)
  have hlen_gt1 : 1 < Ω'.length := by
    have := ha_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega)
    have := hidx_a_lt ⟨1, by omega⟩; omega
  have hrot1 : ∀ v ∈ Ω', (Ω.rotate (r + 1)).idxOf v =
      if v = a ⟨0, by omega⟩ then Ω.length - 1 else Ω'.idxOf v - 1 := by
    intro v hv
    rw [← List.rotate_rotate, idxOf_rotate_shift hΩ' hlen_gt1 hv, hlenΩ']
    by_cases hva : v = a ⟨0, by omega⟩
    · subst hva; simp [ha0]
    · have hvpos : 1 ≤ Ω'.idxOf v := by
        by_contra hlt
        have h0 : Ω'.idxOf v = 0 := by omega
        have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
        have hget0 := List.getElem_idxOf (hidx_a_lt ⟨0, by omega⟩)
        simp only [h0] at hget; simp only [ha0] at hget0
        exact hva (hget.symm.trans hget0)
      simp [hva, hvpos]
  have hrot1_a : ∀ k : Fin m, (Ω.rotate (r + 1)).idxOf (a k) =
      if k.1 = 0 then Ω.length - 1 else Ω'.idxOf (a k) - 1 := by
    intro k; rw [hrot1 (a k) (ha_mem k)]
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0; simp [hk_eq]
    · have : a k ≠ a ⟨0, by omega⟩ := fun h => hk0 (congrArg Fin.val (ha_inj _ _ h))
      simp [hk0, this]
  have ha_pos : ∀ k : Fin m, k.1 ≠ 0 → 0 < Ω'.idxOf (a k) := fun k hk0 => by
    have := ha_mono ⟨0, by omega⟩ k (by change 0 < k.1; omega); omega
  have hrot1_b : ∀ k : Fin m, (Ω.rotate (r + 1)).idxOf (b k) = Ω'.idxOf (b k) - 1 := by
    intro k; rw [hrot1 (b k) (hb_mem k)]; simp [(hab_ne ⟨0, by omega⟩ k).symm]
  have hrot1_x₁ : (Ω.rotate (r + 1)).idxOf x₁ = Ω'.idxOf x₁ - 1 := by
    rw [hrot1 x₁ hx₁Ω']; simp [hx₁a_ne ⟨0, by omega⟩]
  have hrot1_x₂ : (Ω.rotate (r + 1)).idxOf x₂ = Ω'.idxOf x₂ - 1 := by
    rw [hrot1 x₂ hx₂Ω']; simp [hx₂a_ne ⟨0, by omega⟩]
  have hpk_pos : ∀ k : Fin m, k.1 ≠ 0 → 1 ≤ (π k).1 := fun k hk0 => by
    by_contra hlt
    have hpk0 : π k = ⟨0, by omega⟩ := Fin.ext (by omega)
    exact hk0 (congrArg Fin.val (π.injective (hpk0.trans hπ0'.symm)))
  -- Four subcases: `(x₁ in B1 or B2) × (x₂ in B1 or B2)`
  rcases hx₁_loc with ⟨hx1_lo, hx1_hi⟩ | ⟨hx1_lo, hx1_hi⟩ <;>
    rcases hx₂_loc with ⟨hx2_lo, hx2_hi⟩ | ⟨hx2_lo, hx2_hi⟩
  · -- Subcase 1: `x₁, x₂ ∈ (a 1, a (m - 1))`. Move `a 0` after `b (m - 1)` (rotate by 1).
    -- Threshold `idx (b 0) - 1`, extremes `(a 1, a (m - 1), b 0, a 0)`.
    apply isCrookedPairing_of_split hΩ (r := r + 1) rfl (Ω'.idxOf (b ⟨0, by omega⟩) - 1)
      (by have := hidx_b_lt ⟨0, by omega⟩; omega) hnd'
      (lmin := a ⟨1, by omega⟩) (lmax := a ⟨m - 1, by omega⟩)
      (rmin := b ⟨0, by omega⟩) (rmax := a ⟨0, by omega⟩)
    · intro q hq
      rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
      all_goals dsimp only at *
      · right; refine ⟨List.mem_rotate.mpr hx₁Ω, ?_, List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem _)), ?_⟩
        · rw [hrot1_x₁]; have := hab_lt ⟨m - 1, by omega⟩ ⟨0, by omega⟩; omega
        · rw [hrot1_a ⟨0, by omega⟩]; simp only [↓reduceIte]; have := hidx_b_lt ⟨0, by omega⟩; omega
      · left; refine ⟨List.mem_rotate.mpr hx₂Ω, ?_, List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem _)), ?_⟩
        · rw [hrot1_x₂]; have := hab_lt ⟨m - 1, by omega⟩ ⟨0, by omega⟩; omega
        · rw [hrot1_b ⟨0, by omega⟩]
      · left; refine ⟨List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem k)), ?_,
          List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem (π k))), ?_⟩
        · simp only [hrot1_a k, hk0, ↓reduceIte]; have := ha_pos k hk0; have := hab_lt k ⟨0, by omega⟩; omega
        · rw [hrot1_b (π k)]; have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
    · exact ha1_in
    · rw [hrot1_a ⟨1, by omega⟩]; simp only [Nat.one_ne_zero, ↓reduceIte]
      have := ha_pos ⟨1, by omega⟩ (by change (1 : ℕ) ≠ 0; omega); have := hab_lt ⟨1, by omega⟩ ⟨0, by omega⟩; omega
    · intro u hu hult
      rw [hrot1_a ⟨1, by omega⟩]; simp only [Nat.one_ne_zero, ↓reduceIte]
      rcases mem_pairEnds_iff.mp hu with ⟨q, hq, rfl | rfl⟩
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
        all_goals dsimp only at *
        · exfalso; rw [hrot1_a ⟨0, by omega⟩] at hult; simp only [↓reduceIte] at hult
          have := hidx_b_lt ⟨0, by omega⟩; omega
        · rw [hrot1_x₂]; omega
        · simp only [hrot1_a k, hk0, ↓reduceIte]; have := ha_le ⟨1, by omega⟩ k (by change 1 ≤ k.1; omega); omega
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
        all_goals dsimp only at *
        · rw [hrot1_x₁]; omega
        · exfalso; rw [hrot1_b ⟨0, by omega⟩] at hult; omega
        · exfalso; rw [hrot1_b (π k)] at hult
          have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
    · exact ham_in
    · rw [hrot1_a ⟨m - 1, by omega⟩]; simp only [show m - 1 ≠ 0 by omega, ↓reduceIte]
      have := hab_lt ⟨m - 1, by omega⟩ ⟨0, by omega⟩; omega
    · intro u hu hult
      rw [hrot1_a ⟨m - 1, by omega⟩]; simp only [show m - 1 ≠ 0 by omega, ↓reduceIte]
      rcases mem_pairEnds_iff.mp hu with ⟨q, hq, rfl | rfl⟩
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
        all_goals dsimp only at *
        · exfalso; rw [hrot1_a ⟨0, by omega⟩] at hult; simp only [↓reduceIte] at hult
          have := hidx_b_lt ⟨0, by omega⟩; omega
        · rw [hrot1_x₂]; omega
        · simp only [hrot1_a k, hk0, ↓reduceIte]; have := ha_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega); omega
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
        all_goals dsimp only at *
        · rw [hrot1_x₁]; omega
        · exfalso; rw [hrot1_b ⟨0, by omega⟩] at hult; omega
        · exfalso; rw [hrot1_b (π k)] at hult
          have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
    · exact hb0_in
    · rw [hrot1_b ⟨0, by omega⟩]
    · intro v _ hvge; rw [hrot1_b ⟨0, by omega⟩]; exact hvge
    · exact ha0_in
    · rw [hrot1_a ⟨0, by omega⟩]; simp only [↓reduceIte]; have := hidx_b_lt ⟨0, by omega⟩; omega
    · intro v hv _
      rw [hrot1_a ⟨0, by omega⟩]; simp only [↓reduceIte]
      have hv_rot : v ∈ Ω.rotate (r + 1) := by
        rcases mem_pairEnds_iff.mp hv with ⟨q, hq, rfl | rfl⟩
        · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
          · exact List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem _))
          · exact List.mem_rotate.mpr hx₂Ω
          · exact List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem k))
        · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
          · exact List.mem_rotate.mpr hx₁Ω
          · exact List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem _))
          · exact List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem (π k)))
      have := List.idxOf_lt_length_iff.mpr hv_rot; rw [List.length_rotate] at this; omega
    · -- Gap 1: `s(q.1, q.2) ≠ s(a 1, a 0)`
      intro q hq hgap; rw [Sym2.eq_iff] at hgap
      rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
      all_goals dsimp only at *
      · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hx₁a_ne _ h2
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hx₂a_ne _ h1
      · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact (hab_ne _ _ h2.symm).elim
    · -- Gap 2: `s(q.1, q.2) ≠ s(a (m - 1), b 0)`
      intro q hq hgap; rw [Sym2.eq_iff] at hgap
      rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
      all_goals dsimp only at *
      · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hx₁b_ne _ h2
        · exact hx₁a_ne _ h2
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx₂a_ne _ h1
        · exact hx₂b_ne _ h1
      · rcases hgap with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hpk0 := hb_inj _ _ h2; have := hpk_pos k hk0; rw [hpk0] at this; omega
        · exact hab_ne _ _ h1
  · -- Subcase 2: `x₁ ∈ (a 1, a (m - 1))`, `x₂ ∈ (b 1, b (m - 1))`.
    -- Move `a 0` after `b (m - 1)` AND `b 0` after `a (m - 1)`: rotate by 1, threshold `idx (b 1) - 1`,
    -- extremes `(a 1, b 0, b 1, a 0)`.
    apply isCrookedPairing_of_split hΩ (r := r + 1) rfl (Ω'.idxOf (b ⟨1, by omega⟩) - 1)
      (by have := hidx_b_lt ⟨1, by omega⟩; omega) hnd'
      (lmin := a ⟨1, by omega⟩) (lmax := b ⟨0, by omega⟩)
      (rmin := b ⟨1, by omega⟩) (rmax := a ⟨0, by omega⟩)
    · intro q hq
      rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
      all_goals dsimp only at *
      · right; refine ⟨List.mem_rotate.mpr hx₁Ω, ?_, List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem _)), ?_⟩
        · rw [hrot1_x₁]; have := hab_lt ⟨m - 1, by omega⟩ ⟨1, by omega⟩; omega
        · rw [hrot1_a ⟨0, by omega⟩]; simp only [↓reduceIte]; have := hidx_b_lt ⟨1, by omega⟩; omega
      · right; refine ⟨List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem _)), ?_, List.mem_rotate.mpr hx₂Ω, ?_⟩
        · rw [hrot1_b ⟨0, by omega⟩]; have := hab_lt ⟨0, by omega⟩ ⟨0, by omega⟩
          have := hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega); omega
        · rw [hrot1_x₂]; omega
      · left; refine ⟨List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem k)), ?_,
          List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem (π k))), ?_⟩
        · simp only [hrot1_a k, hk0, ↓reduceIte]; have := ha_pos k hk0; have := hab_lt k ⟨1, by omega⟩; omega
        · rw [hrot1_b (π k)]; have := hb_le ⟨1, by omega⟩ (π k) (hpk_pos k hk0); omega
    · exact ha1_in
    · rw [hrot1_a ⟨1, by omega⟩]; simp only [Nat.one_ne_zero, ↓reduceIte]
      have := ha_pos ⟨1, by omega⟩ (by change (1 : ℕ) ≠ 0; omega)
      have := hab_lt ⟨1, by omega⟩ ⟨1, by omega⟩; omega
    · intro u hu hult
      rw [hrot1_a ⟨1, by omega⟩]; simp only [Nat.one_ne_zero, ↓reduceIte]
      rcases mem_pairEnds_iff.mp hu with ⟨q, hq, rfl | rfl⟩
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
        all_goals dsimp only at *
        · exfalso; rw [hrot1_a ⟨0, by omega⟩] at hult; simp only [↓reduceIte] at hult
          have := hidx_b_lt ⟨1, by omega⟩; omega
        · exfalso; rw [hrot1_x₂] at hult; omega
        · simp only [hrot1_a k, hk0, ↓reduceIte]; have := ha_le ⟨1, by omega⟩ k (by change 1 ≤ k.1; omega); omega
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
        all_goals dsimp only at *
        · rw [hrot1_x₁]; omega
        · rw [hrot1_b ⟨0, by omega⟩]; have := hab_lt ⟨1, by omega⟩ ⟨0, by omega⟩; omega
        · exfalso; rw [hrot1_b (π k)] at hult
          have := hb_le ⟨1, by omega⟩ (π k) (hpk_pos k hk0); omega
    · exact hb0_in
    · rw [hrot1_b ⟨0, by omega⟩]; have := hab_lt ⟨0, by omega⟩ ⟨0, by omega⟩
      have := hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega); omega
    · intro u hu hult
      rw [hrot1_b ⟨0, by omega⟩]
      rcases mem_pairEnds_iff.mp hu with ⟨q, hq, rfl | rfl⟩
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
        all_goals dsimp only at *
        · exfalso; rw [hrot1_a ⟨0, by omega⟩] at hult; simp only [↓reduceIte] at hult
          have := hidx_b_lt ⟨1, by omega⟩; omega
        · exfalso; rw [hrot1_x₂] at hult; omega
        · simp only [hrot1_a k, hk0, ↓reduceIte]; have := hab_lt k ⟨0, by omega⟩; omega
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
        all_goals dsimp only at *
        · rw [hrot1_x₁]; have := hab_lt ⟨m - 1, by omega⟩ ⟨0, by omega⟩; omega
        · rw [hrot1_b ⟨0, by omega⟩]
        · exfalso; rw [hrot1_b (π k)] at hult
          have := hb_le ⟨1, by omega⟩ (π k) (hpk_pos k hk0); omega
    · exact hb1_in
    · rw [hrot1_b ⟨1, by omega⟩]
    · intro v _ hvge; rw [hrot1_b ⟨1, by omega⟩]; exact hvge
    · exact ha0_in
    · rw [hrot1_a ⟨0, by omega⟩]; simp only [↓reduceIte]; have := hidx_b_lt ⟨1, by omega⟩; omega
    · intro v hv _
      rw [hrot1_a ⟨0, by omega⟩]; simp only [↓reduceIte]
      have hv_rot : v ∈ Ω.rotate (r + 1) := by
        rcases mem_pairEnds_iff.mp hv with ⟨q, hq, rfl | rfl⟩
        · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
          · exact List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem _))
          · exact List.mem_rotate.mpr hx₂Ω
          · exact List.mem_rotate.mpr (List.mem_rotate.mp (ha_mem k))
        · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
          · exact List.mem_rotate.mpr hx₁Ω
          · exact List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem _))
          · exact List.mem_rotate.mpr (List.mem_rotate.mp (hb_mem (π k)))
      have := List.idxOf_lt_length_iff.mpr hv_rot; rw [List.length_rotate] at this; omega
    · -- Gap 1: `s(q.1, q.2) ≠ s(a 1, a 0)`
      intro q hq hgap; rw [Sym2.eq_iff] at hgap
      rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
      all_goals dsimp only at *
      · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hx₁a_ne _ h2
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hx₂a_ne _ h1
      · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact (hab_ne _ _ h2.symm).elim
    · -- Gap 2: `s(q.1, q.2) ≠ s(b 0, b 1)`
      intro q hq hgap; rw [Sym2.eq_iff] at hgap
      rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
      all_goals dsimp only at *
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hab_ne _ _ h1
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hx₂b_ne _ h1
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hab_ne _ _ h1
  · -- Subcase 3: `x₁ ∈ (b 1, b (m - 1))`, `x₂ ∈ (a 1, a (m - 1))`.
    -- Keep `a 0` in Block 1 and `b 0` in Block 2! No rotation needed, threshold `idx (b 0)`,
    -- extremes `(a 0, a (m - 1), b 0, b (m - 1))`.
    apply isCrookedPairing_of_split hΩ (Ω' := Ω') rfl (Ω'.idxOf (b ⟨0, by omega⟩))
      (by have := hidx_b_lt ⟨0, by omega⟩; omega) hnd'
      (lmin := a ⟨0, by omega⟩) (lmax := a ⟨m - 1, by omega⟩)
      (rmin := b ⟨0, by omega⟩) (rmax := b ⟨m - 1, by omega⟩)
    · intro q hq
      rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
      all_goals dsimp only at *
      · left; refine ⟨ha_mem _, hab_lt _ _, hx₁Ω', ?_⟩
        have := hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega); omega
      · left; exact ⟨hx₂Ω', lt_trans hx2_hi (hab_lt _ _), hb_mem _, le_refl _⟩
      · left; exact ⟨ha_mem k, hab_lt k _, hb_mem _, hb_le _ _ (Nat.zero_le _)⟩
    · exact ha0_in
    · exact hab_lt _ _
    · intro u _ _; rw [ha0]; exact Nat.zero_le _
    · exact ham_in
    · exact hab_lt _ _
    · intro u hu hult
      rcases mem_pairEnds_iff.mp hu with ⟨q, hq, rfl | rfl⟩
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
        all_goals dsimp only at *
        · exact ha_le _ _ (Nat.zero_le _)
        · exact le_of_lt hx2_hi
        · exact ha_le k ⟨m - 1, by omega⟩ (by change k.1 ≤ m - 1; omega)
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
        all_goals dsimp only at *
        · exfalso; have := hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega); omega
        · exfalso; omega
        · exfalso; have := hb_le ⟨0, by omega⟩ (π k) (Nat.zero_le _); omega
    · exact hb0_in
    · exact le_refl _
    · intro v _ hvge; exact hvge
    · exact hbm_in
    · exact hb_le _ _ (Nat.zero_le _)
    · intro v hv hvge
      rcases mem_pairEnds_iff.mp hv with ⟨q, hq, rfl | rfl⟩
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
        all_goals dsimp only at *
        · exfalso; have := hab_lt ⟨0, by omega⟩ ⟨0, by omega⟩; omega
        · exfalso; have := hab_lt ⟨m - 1, by omega⟩ ⟨0, by omega⟩; omega
        · exfalso; have := hab_lt k ⟨0, by omega⟩; omega
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
        all_goals dsimp only at *
        · exact le_of_lt hx1_hi
        · exact hb_le _ _ (Nat.zero_le _)
        · exact hb_le (π k) ⟨m - 1, by omega⟩ (by change (π k).1 ≤ m - 1; omega)
    · -- Gap 1: `s(q.1, q.2) ≠ s(a 0, b (m - 1))`
      intro q hq hgap; rw [Sym2.eq_iff] at hgap
      rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
      all_goals dsimp only at *
      · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hx₁b_ne _ h2
        · exact hx₁a_ne _ h2
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx₂a_ne _ h1
        · exact hx₂b_ne _ h1
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hk0 (congrArg Fin.val (ha_inj _ _ h1))
        · exact hab_ne _ _ h1
    · -- Gap 2: `s(q.1, q.2) ≠ s(a (m - 1), b 0)`
      intro q hq hgap; rw [Sym2.eq_iff] at hgap
      rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
      all_goals dsimp only at *
      · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hx₁b_ne _ h2
        · exact hx₁a_ne _ h2
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx₂a_ne _ h1
        · exact hx₂b_ne _ h1
      · rcases hgap with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hpk0 := hb_inj _ _ h2; have := hpk_pos k hk0; rw [hpk0] at this; omega
        · exact hab_ne _ _ h1
  · -- Subcase 4: `x₁, x₂ ∈ (b 1, b (m - 1))`. Move `b 0` after `a (m - 1)` into Block 1!
    -- No rotation needed, threshold `idx (b 1)`, extremes `(a 0, b 0, b 1, b (m - 1))`.
    apply isCrookedPairing_of_split hΩ (Ω' := Ω') rfl (Ω'.idxOf (b ⟨1, by omega⟩))
      (by have := hidx_b_lt ⟨1, by omega⟩; omega) hnd'
      (lmin := a ⟨0, by omega⟩) (lmax := b ⟨0, by omega⟩)
      (rmin := b ⟨1, by omega⟩) (rmax := b ⟨m - 1, by omega⟩)
    · intro q hq
      rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
      all_goals dsimp only at *
      · left; exact ⟨ha_mem _, hab_lt _ _, hx₁Ω', le_of_lt hx1_lo⟩
      · right; exact ⟨hb_mem _, hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega),
          hx₂Ω', le_of_lt hx2_lo⟩
      · left; exact ⟨ha_mem k, hab_lt k _, hb_mem _, hb_le ⟨1, by omega⟩ (π k) (hpk_pos k hk0)⟩
    · exact ha0_in
    · exact hab_lt _ _
    · intro u _ _; rw [ha0]; exact Nat.zero_le _
    · exact hb0_in
    · exact hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega)
    · intro u hu hult
      rcases mem_pairEnds_iff.mp hu with ⟨q, hq, rfl | rfl⟩
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
        all_goals dsimp only at *
        · exact le_of_lt (hab_lt _ _)
        · exfalso; omega
        · exact le_of_lt (hab_lt _ _)
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
        all_goals dsimp only at *
        · exfalso; omega
        · exact le_refl _
        · exfalso; have := hb_le ⟨1, by omega⟩ (π k) (hpk_pos k hk0); omega
    · exact hb1_in
    · exact le_refl _
    · intro v _ hvge; exact hvge
    · exact hbm_in
    · exact hb_le ⟨1, by omega⟩ ⟨m - 1, by omega⟩ (by change 1 ≤ m - 1; omega)
    · intro v hv hvge
      rcases mem_pairEnds_iff.mp hv with ⟨q, hq, rfl | rfl⟩
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
        all_goals dsimp only at *
        · exfalso; have := hab_lt ⟨0, by omega⟩ ⟨1, by omega⟩; omega
        · exact le_of_lt hx2_hi
        · exfalso; have := hab_lt k ⟨1, by omega⟩; omega
      · rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
        all_goals dsimp only at *
        · exact le_of_lt hx1_hi
        · exfalso; have := hb_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by change 0 < 1; omega); omega
        · exact hb_le (π k) ⟨m - 1, by omega⟩ (by change (π k).1 ≤ m - 1; omega)
    · -- Gap 1: `s(q.1, q.2) ≠ s(a 0, b (m - 1))`
      intro q hq hgap; rw [Sym2.eq_iff] at hgap
      rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, hk0, _, rfl⟩
      all_goals dsimp only at *
      · rcases hgap with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hx₁b_ne _ h2
        · exact hx₁a_ne _ h2
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx₂a_ne _ h1
        · exact hx₂b_ne _ h1
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hk0 (congrArg Fin.val (ha_inj _ _ h1))
        · exact hab_ne _ _ h1
    · -- Gap 2: `s(q.1, q.2) ≠ s(b 0, b 1)`
      intro q hq hgap; rw [Sym2.eq_iff] at hgap
      rcases (hd_mem q).mp hq with rfl | rfl | ⟨k, _, _, rfl⟩
      all_goals dsimp only at *
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hab_ne _ _ h1
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hx₂b_ne _ h1
      · rcases hgap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hab_ne _ _ h1

private theorem perm_of_nodup_sym2_iff {l₁ l₂ : List (ℕ × ℕ)}
    (h1 : (pairEnds l₁).Nodup) (h2 : (pairEnds l₂).Nodup)
    (heq : ∀ s : Sym2 ℕ, s ∈ l₁.map (fun p => s(p.1, p.2)) ↔ s ∈ l₂.map (fun p => s(p.1, p.2))) :
    (l₁.map fun p => s(p.1, p.2)).Perm (l₂.map fun p => s(p.1, p.2)) := by
  have hnodup_sym2 : ∀ l : List (ℕ × ℕ), (pairEnds l).Nodup →
      (l.map fun p => s(p.1, p.2)).Nodup := by
    intro l hnd
    have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hnd).2
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have heq' : s(l[i.1]'(by simpa using i.2)|>.1, l[i.1]'(by simpa using i.2)|>.2) =
        s(l[j.1]'(by simpa using j.2)|>.1, l[j.1]'(by simpa using j.2)|>.2) := by
      simpa using hij
    rw [Sym2.eq_iff] at heq'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rcases heq' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hpw i.1 j.1 (by simpa using i.2) (by simpa using j.2) hlt
          (a := l[i.1].1) (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inl h1)
      · exact hpw i.1 j.1 (by simpa using i.2) (by simpa using j.2) hlt
          (a := l[i.1].1) (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr h1)
    · rcases heq' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hpw j.1 i.1 (by simpa using j.2) (by simpa using i.2) hgt
          (a := l[i.1].1) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inl h1) (by simp)
      · exact hpw j.1 i.1 (by simpa using j.2) (by simpa using i.2) hgt
          (a := l[i.1].1) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr h1) (by simp)
  exact (List.perm_ext_iff_of_nodup (hnodup_sym2 l₁ h1) (hnodup_sym2 l₂ h2)).mpr heq

/-- Reversal symmetry: the Type 1 double-restriction case reduces to Type 0 on `Ω.reverse`. -/
private theorem doubleCropDiscard_type1 {m : ℕ} (hm : 4 ≤ m) {Ω : List ℕ} (hΩ : Ω.Nodup)
    (a b : Fin m → ℕ) (π : Equiv.Perm (Fin m))
    (hπm : (π ⟨m - 1, by omega⟩).1 = m - 1)
    (hπm2 : (π ⟨m - 2, by omega⟩).1 = 0)
    (hπ0 : (π ⟨0, by omega⟩).1 = m - 2)
    {r : ℕ}
    (hsub : (List.ofFn a ++ List.ofFn b).Sublist (Ω.rotate r))
    (ha_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (a i) < (Ω.rotate r).idxOf (a j))
    (hb_mono : ∀ i j : Fin m, i < j → (Ω.rotate r).idxOf (b i) < (Ω.rotate r).idxOf (b j))
    {x₁ x₂ : ℕ} (hx₁Ω : x₁ ∈ Ω) (hx₂Ω : x₂ ∈ Ω)
    (hx₁ : x₁ ∉ pairEnds (bijectionPairs a b π)) (hx₂ : x₂ ∉ pairEnds (bijectionPairs a b π))
    (hx12 : x₁ ≠ x₂)
    (hx₁_loc :
      ((Ω.rotate r).idxOf (a ⟨0, by omega⟩) < (Ω.rotate r).idxOf x₁ ∧
       (Ω.rotate r).idxOf x₁ < (Ω.rotate r).idxOf (a ⟨m - 2, by omega⟩)) ∨
      ((Ω.rotate r).idxOf (b ⟨0, by omega⟩) < (Ω.rotate r).idxOf x₁ ∧
       (Ω.rotate r).idxOf x₁ < (Ω.rotate r).idxOf (b ⟨m - 2, by omega⟩)))
    (hx₂_loc :
      ((Ω.rotate r).idxOf (a ⟨0, by omega⟩) < (Ω.rotate r).idxOf x₂ ∧
       (Ω.rotate r).idxOf x₂ < (Ω.rotate r).idxOf (a ⟨m - 2, by omega⟩)) ∨
      ((Ω.rotate r).idxOf (b ⟨0, by omega⟩) < (Ω.rotate r).idxOf x₂ ∧
       (Ω.rotate r).idxOf x₂ < (Ω.rotate r).idxOf (b ⟨m - 2, by omega⟩))) :
    IsCrookedPairing Ω (doubleCropDiscard (bijectionPairs a b π)
      ⟨m - 1, by simp [bijectionPairs]; omega⟩ ⟨m - 3, by simp [bijectionPairs]; omega⟩ x₁ x₂) := by
  let a' : Fin m → ℕ := fun i => a i.rev
  let b' : Fin m → ℕ := fun j => b j.rev
  let revPerm : Equiv.Perm (Fin m) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let π' : Equiv.Perm (Fin m) := (revPerm.trans π).trans revPerm
  have hord : CyclicSublist (List.ofFn a ++ List.ofFn b) Ω := ⟨r, hsub⟩
  have hord' : CyclicSublist (List.ofFn a' ++ List.ofFn b') Ω.reverse := by
    have hrev : CyclicSublist (List.ofFn a ++ List.ofFn b).reverse Ω.reverse := hord.reverse
    have hrot : ((List.ofFn a ++ List.ofFn b).reverse).rotate m = List.ofFn a' ++ List.ofFn b' := by
      rw [List.reverse_append]
      have hlen_rb : (List.ofFn b).reverse.length = m := by simp
      have hrot_aux : ((List.ofFn b).reverse ++ (List.ofFn a).reverse).rotate (List.ofFn b).reverse.length =
          (List.ofFn a).reverse ++ (List.ofFn b).reverse := List.rotate_append_length_eq _ _
      rw [hlen_rb] at hrot_aux
      rw [hrot_aux]
      have hrev_fn : ∀ f : Fin m → ℕ, (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
        intro f
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Fin.rev]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hrev_fn a, hrev_fn b]
    rw [← hrot]
    exact hrev.rotate m
  have hΩrev : Ω.reverse.Nodup := List.nodup_reverse.mpr hΩ
  rcases exists_canonical_rotation (by omega) hΩrev a' b' hord' with
    ⟨r', hsub', ha0', ha_mono', hab_lt', hb_mono'⟩
  have hpe_eq : ∀ z, z ∈ pairEnds (bijectionPairs a' b' π') ↔ z ∈ pairEnds (bijectionPairs a b π) := by
    intro z
    simp only [mem_pairEnds_iff, bijectionPairs, List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl | rfl⟩
      · exact ⟨(a i.rev, b (π i.rev)), ⟨i.rev, rfl⟩, Or.inl rfl⟩
      · exact ⟨(a i.rev, b (π i.rev)), ⟨i.rev, rfl⟩, Or.inr (by simp [b', π', revPerm])⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl | rfl⟩
      · exact ⟨(a' i.rev, b' (π' i.rev)), ⟨i.rev, rfl⟩, Or.inl (by simp [a'])⟩
      · exact ⟨(a' i.rev, b' (π' i.rev)), ⟨i.rev, rfl⟩, Or.inr (by simp [b', π', revPerm])⟩
  have hx₁' : x₁ ∉ pairEnds (bijectionPairs a' b' π') := fun h => hx₁ ((hpe_eq x₁).mp h)
  have hx₂' : x₂ ∉ pairEnds (bijectionPairs a' b' π') := fun h => hx₂ ((hpe_eq x₂).mp h)
  have hbet_rev : ∀ {u v w : ℕ}, u ∈ Ω → v ∈ Ω → w ∈ Ω → u ≠ w →
      (Ω.rotate r).idxOf u < (Ω.rotate r).idxOf v →
      (Ω.rotate r).idxOf v < (Ω.rotate r).idxOf w →
      (Ω.reverse.rotate r').idxOf w < (Ω.reverse.rotate r').idxOf u →
      (Ω.reverse.rotate r').idxOf w < (Ω.reverse.rotate r').idxOf v ∧
      (Ω.reverse.rotate r').idxOf v < (Ω.reverse.rotate r').idxOf u := by
    intro u v w huΩ hvΩ hwΩ huw huv hvw hwu'
    have hcb_r : CyclicBetween ((Ω.rotate r).idxOf u) ((Ω.rotate r).idxOf w) ((Ω.rotate r).idxOf v) := by
      unfold CyclicBetween; simp only [lt_trans huv hvw, ↓reduceIte]; exact ⟨huv, hvw⟩
    have hcb_Ω : CyclicBetween (Ω.idxOf u) (Ω.idxOf w) (Ω.idxOf v) := by
      rw [CyclicSublist.idxOf_rotate hΩ r huΩ, CyclicSublist.idxOf_rotate hΩ r hwΩ,
        CyclicSublist.idxOf_rotate hΩ r hvΩ] at hcb_r
      exact (cyclicBetween_add_mod (List.idxOf_lt_length_iff.mpr huΩ)
        (List.idxOf_lt_length_iff.mpr hwΩ) (List.idxOf_lt_length_iff.mpr hvΩ)).mp hcb_r
    have hcb_Ωrev : CyclicBetween (Ω.reverse.idxOf w) (Ω.reverse.idxOf u) (Ω.reverse.idxOf v) := by
      have hu_lt := List.idxOf_lt_length_iff.mpr huΩ
      have hv_lt := List.idxOf_lt_length_iff.mpr hvΩ
      have hw_lt := List.idxOf_lt_length_iff.mpr hwΩ
      have hne_uw : Ω.idxOf u ≠ Ω.idxOf w := fun h => by
        have h1 := List.getElem_idxOf hu_lt; have h2 := List.getElem_idxOf hw_lt
        simp only [h] at h1
        exact huw (h1.symm.trans h2)
      have hrev_idx : ∀ z ∈ Ω, Ω.reverse.idxOf z = Ω.length - 1 - Ω.idxOf z := by
        intro z hz
        have hzi := List.idxOf_lt_length_iff.mpr hz
        have hidx : Ω.length - 1 - Ω.idxOf z < Ω.reverse.length := by rw [List.length_reverse]; omega
        have hget : Ω.reverse[Ω.length - 1 - Ω.idxOf z]'hidx = z := by
          rw [List.getElem_reverse]
          have : Ω.length - 1 - (Ω.length - 1 - Ω.idxOf z) = Ω.idxOf z := by omega
          simp only [this, List.getElem_idxOf]
        have := List.Nodup.idxOf_getElem hΩrev (Ω.length - 1 - Ω.idxOf z) hidx
        rwa [hget] at this
      rw [hrev_idx w hwΩ, hrev_idx u huΩ, hrev_idx v hvΩ,
        cyclicBetween_rev hw_lt hu_lt hv_lt hne_uw.symm]
      exact hcb_Ω
    have hcb_r' : CyclicBetween ((Ω.reverse.rotate r').idxOf w) ((Ω.reverse.rotate r').idxOf u)
        ((Ω.reverse.rotate r').idxOf v) := by
      rw [CyclicSublist.idxOf_rotate hΩrev r' (List.mem_reverse.mpr hwΩ),
        CyclicSublist.idxOf_rotate hΩrev r' (List.mem_reverse.mpr huΩ),
        CyclicSublist.idxOf_rotate hΩrev r' (List.mem_reverse.mpr hvΩ)]
      exact (cyclicBetween_add_mod (List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hwΩ))
        (List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr huΩ))
        (List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hvΩ))).mpr hcb_Ωrev
    unfold CyclicBetween at hcb_r'
    simpa only [hwu', ↓reduceIte] using hcb_r'
  have ha_memΩ : ∀ k : Fin m, a k ∈ Ω := fun k =>
    List.mem_rotate.mp (hsub.subset (List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)))
  have hb_memΩ : ∀ k : Fin m, b k ∈ Ω := fun k =>
    List.mem_rotate.mp (hsub.subset (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩)))
  have hrev_1 : (⟨1, by omega⟩ : Fin m).rev = ⟨m - 2, by omega⟩ := by ext; simp [Fin.rev]
  have hrev_m1 : (⟨m - 1, by omega⟩ : Fin m).rev = ⟨0, by omega⟩ := by ext; simp [Fin.rev]; omega
  have hrev_0 : (⟨0, by omega⟩ : Fin m).rev = ⟨m - 1, by omega⟩ := by ext; simp [Fin.rev]
  have hrev_2 : (⟨2, by omega⟩ : Fin m).rev = ⟨m - 3, by omega⟩ := by ext; simp [Fin.rev]
  have hx_loc_conv : ∀ {x : ℕ}, x ∈ Ω →
      (((Ω.rotate r).idxOf (a ⟨0, by omega⟩) < (Ω.rotate r).idxOf x ∧
        (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf (a ⟨m - 2, by omega⟩)) ∨
       ((Ω.rotate r).idxOf (b ⟨0, by omega⟩) < (Ω.rotate r).idxOf x ∧
        (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf (b ⟨m - 2, by omega⟩))) →
      (((Ω.reverse.rotate r').idxOf (a' ⟨1, by omega⟩) < (Ω.reverse.rotate r').idxOf x ∧
        (Ω.reverse.rotate r').idxOf x < (Ω.reverse.rotate r').idxOf (a' ⟨m - 1, by omega⟩)) ∨
       ((Ω.reverse.rotate r').idxOf (b' ⟨1, by omega⟩) < (Ω.reverse.rotate r').idxOf x ∧
        (Ω.reverse.rotate r').idxOf x < (Ω.reverse.rotate r').idxOf (b' ⟨m - 1, by omega⟩))) := by
    intro x hxΩ hloc
    rcases hloc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have ha1_eq : a' ⟨1, by omega⟩ = a ⟨m - 2, by omega⟩ := by simp [a', hrev_1]
      have ham_eq : a' ⟨m - 1, by omega⟩ = a ⟨0, by omega⟩ := by simp [a', hrev_m1]
      rw [ha1_eq, ham_eq]
      have hlt' : (Ω.reverse.rotate r').idxOf (a ⟨m - 2, by omega⟩) <
          (Ω.reverse.rotate r').idxOf (a ⟨0, by omega⟩) := by
        rw [← ha1_eq, ← ham_eq]; exact ha_mono' ⟨1, by omega⟩ ⟨m - 1, by omega⟩ (by change 1 < m - 1; omega)
      have hne : a ⟨0, by omega⟩ ≠ a ⟨m - 2, by omega⟩ := fun h =>
        Nat.ne_of_lt (ha_mono ⟨0, by omega⟩ ⟨m - 2, by omega⟩ (by change 0 < m - 2; omega))
          (congrArg (Ω.rotate r).idxOf h)
      exact hbet_rev (ha_memΩ _) hxΩ (ha_memΩ _) hne h1 h2 hlt'
    · right
      have hb1_eq : b' ⟨1, by omega⟩ = b ⟨m - 2, by omega⟩ := by simp [b', hrev_1]
      have hbm_eq : b' ⟨m - 1, by omega⟩ = b ⟨0, by omega⟩ := by simp [b', hrev_m1]
      rw [hb1_eq, hbm_eq]
      have hlt' : (Ω.reverse.rotate r').idxOf (b ⟨m - 2, by omega⟩) <
          (Ω.reverse.rotate r').idxOf (b ⟨0, by omega⟩) := by
        rw [← hb1_eq, ← hbm_eq]; exact hb_mono' ⟨1, by omega⟩ ⟨m - 1, by omega⟩ (by change 1 < m - 1; omega)
      have hne : b ⟨0, by omega⟩ ≠ b ⟨m - 2, by omega⟩ := fun h =>
        Nat.ne_of_lt (hb_mono ⟨0, by omega⟩ ⟨m - 2, by omega⟩ (by change 0 < m - 2; omega))
          (congrArg (Ω.rotate r).idxOf h)
      exact hbet_rev (hb_memΩ _) hxΩ (hb_memΩ _) hne h1 h2 hlt'
  have hres_rev : IsCrookedPairing Ω.reverse
      (doubleCropDiscard (bijectionPairs a' b' π')
        ⟨0, by simp [bijectionPairs]; omega⟩ ⟨2, by simp [bijectionPairs]; omega⟩ x₁ x₂) :=
    doubleCropDiscard_type0 hm hΩrev a' b' π'
      (by simp only [π', revPerm, Equiv.trans_apply, Equiv.coe_fn_mk, hrev_0, Fin.val_rev]; omega)
      (by simp only [π', revPerm, Equiv.trans_apply, Equiv.coe_fn_mk, hrev_1, Fin.val_rev]; omega)
      (by simp only [π', revPerm, Equiv.trans_apply, Equiv.coe_fn_mk, hrev_m1, Fin.val_rev]; omega)
      hsub' ha0' ha_mono' hab_lt' hb_mono'
      (List.mem_reverse.mpr hx₁Ω) (List.mem_reverse.mpr hx₂Ω) hx₁' hx₂' hx12
      (hx_loc_conv hx₁Ω hx₁_loc) (hx_loc_conv hx₂Ω hx₂_loc)
  rw [IsCrookedPairing.reverse_iff hΩ] at hres_rev
  have hnd_orig := (isTwoBankPairing_bijection hΩ a b hord π).1
  have hdp1 : (⟨m - 3, by simp [bijectionPairs]; omega⟩ : Fin (bijectionPairs a b π).length) ≠
      ⟨m - 1, by simp [bijectionPairs]; omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have hdp0 : (⟨2, by simp [bijectionPairs]; omega⟩ : Fin (bijectionPairs a' b' π').length) ≠
      ⟨0, by simp [bijectionPairs]; omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have hperm : ((doubleCropDiscard (bijectionPairs a' b' π')
      ⟨0, by simp [bijectionPairs]; omega⟩ ⟨2, by simp [bijectionPairs]; omega⟩ x₁ x₂).map
      fun p => s(p.1, p.2)).Perm
      ((doubleCropDiscard (bijectionPairs a b π)
      ⟨m - 1, by simp [bijectionPairs]; omega⟩ ⟨m - 3, by simp [bijectionPairs]; omega⟩ x₁ x₂).map
      fun p => s(p.1, p.2)) := by
    apply perm_of_nodup_sym2_iff hres_rev.1.1
      (pairEnds_doubleCropDiscard_nodup hnd_orig hdp1 hx₁ hx₂ hx12)
    intro s
    simp only [List.mem_map, mem_doubleCropDiscard_iff hdp0, mem_doubleCropDiscard_iff hdp1]
    have hget1 : ∀ k : Fin (bijectionPairs a b π).length,
        (bijectionPairs a b π)[k] = (a ⟨k.1, by have := k.2; simp [bijectionPairs] at this; exact this⟩,
          b (π ⟨k.1, by have := k.2; simp [bijectionPairs] at this; exact this⟩)) := by
      rintro ⟨k, hk⟩; simp [bijectionPairs]
    have hget0 : ∀ k : Fin (bijectionPairs a' b' π').length,
        (bijectionPairs a' b' π')[k] =
          (a' ⟨k.1, by have := k.2; simp [bijectionPairs] at this; exact this⟩,
           b' (π' ⟨k.1, by have := k.2; simp [bijectionPairs] at this; exact this⟩)) := by
      rintro ⟨k, hk⟩; simp [bijectionPairs]
    constructor
    · rintro ⟨_, (rfl | rfl | ⟨k, hk0, hk2, rfl⟩), rfl⟩
      · exact ⟨_, Or.inl rfl, by simp [hget0, hget1, a', hrev_0]⟩
      · exact ⟨_, Or.inr (Or.inl rfl), by simp [hget0, hget1, b', π', revPerm, hrev_0]⟩
      · let k' : Fin m := (⟨k.1, by have := k.2; simp [bijectionPairs] at this; exact this⟩ : Fin m).rev
        have hk_lt : k.1 < m := by have := k.2; simp [bijectionPairs] at this; exact this
        have hk'_nem1 : (⟨k'.1, by simp [bijectionPairs]⟩ : Fin (bijectionPairs a b π).length) ≠
            ⟨m - 1, by simp [bijectionPairs]; omega⟩ := fun h => by
          have hv : k'.1 = m - 1 := congrArg Fin.val h
          have : k.1 = 0 := by simp [k', Fin.rev] at hv; omega
          exact hk0 (Fin.ext this)
        have hk'_nem3 : (⟨k'.1, by simp [bijectionPairs]⟩ : Fin (bijectionPairs a b π).length) ≠
            ⟨m - 3, by simp [bijectionPairs]; omega⟩ := fun h => by
          have hv : k'.1 = m - 3 := congrArg Fin.val h
          have : k.1 = 2 := by simp [k', Fin.rev] at hv; omega
          exact hk2 (Fin.ext this)
        refine ⟨_, Or.inr (Or.inr ⟨⟨k'.1, by simp [bijectionPairs]⟩, hk'_nem1, hk'_nem3, rfl⟩), ?_⟩
        simp only [hget0, hget1, a', b', π', revPerm, Equiv.trans_apply, Equiv.coe_fn_mk,
          Fin.rev_rev]
        rfl
    · rintro ⟨_, (rfl | rfl | ⟨k, hkm1, hkm3, rfl⟩), rfl⟩
      · exact ⟨_, Or.inl rfl, by simp [hget0, hget1, a', hrev_0]⟩
      · exact ⟨_, Or.inr (Or.inl rfl), by simp [hget0, hget1, b', π', revPerm, hrev_0]⟩
      · let k' : Fin m := (⟨k.1, by have := k.2; simp [bijectionPairs] at this; exact this⟩ : Fin m).rev
        have hk_lt : k.1 < m := by have := k.2; simp [bijectionPairs] at this; exact this
        have hk'_ne0 : (⟨k'.1, by simp [bijectionPairs]⟩ : Fin (bijectionPairs a' b' π').length) ≠
            ⟨0, by simp [bijectionPairs]; omega⟩ := fun h => by
          have hv : k'.1 = 0 := congrArg Fin.val h
          have : k.1 = m - 1 := by simp [k', Fin.rev] at hv; omega
          exact hkm1 (Fin.ext this)
        have hk'_ne2 : (⟨k'.1, by simp [bijectionPairs]⟩ : Fin (bijectionPairs a' b' π').length) ≠
            ⟨2, by simp [bijectionPairs]; omega⟩ := fun h => by
          have hv : k'.1 = 2 := congrArg Fin.val h
          have : k.1 = m - 3 := by simp [k', Fin.rev] at hv; omega
          exact hkm3 (Fin.ext this)
        refine ⟨_, Or.inr (Or.inr ⟨⟨k'.1, by simp [bijectionPairs]⟩, hk'_ne0, hk'_ne2, rfl⟩), ?_⟩
        simp only [hget0, hget1, a', b', π', revPerm, Equiv.trans_apply, Equiv.coe_fn_mk,
          Fin.eta, k', Fin.rev_rev]
  exact (IsCrookedPairing.of_unordered_perm hperm).mp hres_rev

/-! ## Main theorem: Lemma 11.5 (Changing the ends of paths) -/

/-- **Lemma 11.5 (Changing the ends of paths)** (Section 11, Subsection "Disjoint paths with ordered
ends"):

> Let `m` be an integer at least four. Suppose `m` disjoint paths have ends on two disjoint
> boundary intervals, one on each interval per path, with no pair of mates consecutive among the
> ends. Mark an interior vertex on one path and assign it a fresh cyclic position, where a new arm
> or a society visit supplies its new end. Keeping either end piece is allowed. If both choices
> lose crookedness, this path crosses every other path. With two distinct marks and fresh positions
> one can retain a crooked family of order `m` by a single such restriction, or by taking the two
> disjoint end pieces of the same path and discarding one path from the resulting family.

### How each phrase is read

* **"`m ≥ 4` disjoint paths have ends on two disjoint boundary intervals, one on each interval per
  path, with no pair of mates consecutive among the ends"**:
  The cyclic boundary order is a duplicate-free list `Ω : List ℕ` (`hΩ : Ω.Nodup`), and the path
  endpoints are `pairs : List (ℕ × ℕ)` with `hm : 4 ≤ pairs.length` and
  `hcrooked : IsCrookedPairing Ω pairs` (`IsTwoBankPairing Ω pairs ∧ IsCrookedPairs Ω pairs`).
  By `Transaction.IsTransactionIn.isCrookedPairing`, every crooked transaction in a society
  satisfies `IsCrookedPairing Ω (T.paths.map fun P => (P.start, P.finish))`.
* **"Mark an interior vertex on one path and assign it a fresh cyclic position, where a new arm or a
  society visit supplies its new end. Keeping either end piece is allowed"**:
  An interior mark on path `i : Fin pairs.length` with fresh cyclic position `x ∈ Ω`,
  `x ∉ pairEnds pairs`. Keeping the first end piece `(pairs[i].1, x)` gives `cropFirst pairs i x`;
  keeping the second end piece `(x, pairs[i].2)` gives `cropSecond pairs i x`.
* **"If both choices lose crookedness, this path crosses every other path"**:
  If `¬ IsCrookedPairing Ω (cropFirst pairs i x)` and `¬ IsCrookedPairing Ω (cropSecond pairs i x)`,
  then for every `j ≠ i`, `Crosses Ω pairs[i].1 pairs[i].2 pairs[j].1 pairs[j].2` (their endpoint
  pairs interleave in the cyclic order `Ω`).
* **"With two distinct marks and fresh positions one can retain a crooked family of order `m` by a
  single such restriction, or by taking the two disjoint end pieces of the same path and discarding
  one path from the resulting family"**: Given marks on paths `i₁, i₂ : Fin pairs.length` and
  distinct fresh positions `x₁, x₂ ∈ Ω \ pairEnds pairs` (`x₁ ≠ x₂`), either one of the four single
  restrictions (`cropFirst`/`cropSecond` at `(i₁, x₁)` or `(i₂, x₂)`) satisfies
  `IsCrookedPairing Ω`, or `i₁ = i₂` and there exists `d ≠ i₁` such that
  `doubleCropDiscard pairs i₁ d x₁ x₂` — replacing `pairs[i₁]` by the two disjoint end pieces
  `(pairs[i₁].1, x₁)` and `(x₂, pairs[i₁].2)` and discarding `pairs[d]` — satisfies
  `IsCrookedPairing Ω` (with `m` pairs). This holds for any relative cyclic order of `x₁ ≠ x₂` and
  either ordering of the two marks along path `i₁`, matching both Section 12 uses (excursion
  restriction and internal society visits). -/
public theorem lemma_11_5 {Ω : List ℕ} (hΩ : Ω.Nodup) {pairs : List (ℕ × ℕ)}
    (hm : 4 ≤ pairs.length) (hcrooked : IsCrookedPairing Ω pairs) :
    (∀ (i : Fin pairs.length) {x : ℕ}, x ∈ Ω → x ∉ pairEnds pairs →
      ¬ IsCrookedPairing Ω (cropFirst pairs i x) →
      ¬ IsCrookedPairing Ω (cropSecond pairs i x) →
      ∀ j : Fin pairs.length, j ≠ i →
        Crosses Ω pairs[i].1 pairs[i].2 pairs[j].1 pairs[j].2) ∧
    (∀ (i₁ i₂ : Fin pairs.length) {x₁ x₂ : ℕ},
      x₁ ∈ Ω → x₂ ∈ Ω → x₁ ∉ pairEnds pairs → x₂ ∉ pairEnds pairs → x₁ ≠ x₂ →
      IsCrookedPairing Ω (cropFirst pairs i₁ x₁) ∨
      IsCrookedPairing Ω (cropSecond pairs i₁ x₁) ∨
      IsCrookedPairing Ω (cropFirst pairs i₂ x₂) ∨
      IsCrookedPairing Ω (cropSecond pairs i₂ x₂) ∨
      (i₁ = i₂ ∧ ∃ d : Fin pairs.length, d ≠ i₁ ∧
        IsCrookedPairing Ω (doubleCropDiscard pairs i₁ d x₁ x₂))) := by
  set m := pairs.length
  rcases hcrooked.1.exists_banks_perm hΩ with ⟨a, b, π, e, hord, hmatch⟩
  set bpairs := bijectionPairs a b π
  have hbp_len : bpairs.length = m := by simp [bpairs, bijectionPairs, m]
  have htb_bp : IsTwoBankPairing Ω bpairs := isTwoBankPairing_bijection hΩ a b hord π
  -- `pairs` and `bpairs` have the same unordered-pair permutation
  have hsym2_eq : ∀ s : Sym2 ℕ,
      s ∈ pairs.map (fun p => s(p.1, p.2)) ↔ s ∈ bpairs.map (fun p => s(p.1, p.2)) := by
    intro s
    simp only [List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      refine ⟨bpairs[(e ⟨k, hk⟩).1]'(by omega), List.mem_iff_getElem.mpr ⟨(e ⟨k, hk⟩).1, by omega, rfl⟩, ?_⟩
      simp only [bpairs, bijectionPairs, List.getElem_ofFn]
      rcases hmatch ⟨k, hk⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2]
      · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, Sym2.eq_swap]
    · rintro ⟨p, hp, rfl⟩
      rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      let k' : Fin m := e.symm ⟨k, by omega⟩
      refine ⟨pairs[k'.1]'k'.2, List.mem_iff_getElem.mpr ⟨k'.1, k'.2, rfl⟩, ?_⟩
      simp only [bpairs, bijectionPairs, List.getElem_ofFn]
      have hek : e k' = ⟨k, by omega⟩ := Equiv.apply_symm_apply e ⟨k, by omega⟩
      rcases hmatch k' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, hek]
      · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, hek, Sym2.eq_swap]
  have hperm_orig : (pairs.map fun p => s(p.1, p.2)).Perm (bpairs.map fun p => s(p.1, p.2)) :=
    perm_of_nodup_sym2_iff hcrooked.1.1 htb_bp.1 hsym2_eq
  have hcrooked_bp : IsCrookedPairing Ω bpairs :=
    (IsCrookedPairing.of_unordered_perm hperm_orig).mp hcrooked
  have ⟨hπ0, hπm⟩ := (isCrookedPairing_bijection_iff (by omega) hΩ a b hord π).mp hcrooked_bp
  rcases exists_canonical_rotation (by omega) hΩ a b hord with
    ⟨r, hsub, ha0, ha_mono, hab_lt, hb_mono⟩
  -- `pairEnds` membership equivalence between `pairs` and `bpairs`
  have hpe_iff : ∀ v, v ∈ pairEnds pairs ↔ v ∈ pairEnds bpairs := fun v => by
    have hperm_pe : (pairEnds pairs).Perm (pairEnds bpairs) := by
      have h1 : ∀ z, z ∈ pairEnds pairs ↔ ∃ s ∈ pairs.map (fun p => s(p.1, p.2)), z ∈ s := by
        intro z; simp only [mem_pairEnds_iff, List.mem_map]
        constructor
        · rintro ⟨p, hp, rfl | rfl⟩
          · exact ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, Sym2.mem_mk_left _ _⟩
          · exact ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, Sym2.mem_mk_right _ _⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, hz⟩
          rw [Sym2.mem_iff] at hz; exact ⟨p, hp, hz⟩
      have h2 : ∀ z, z ∈ pairEnds bpairs ↔ ∃ s ∈ bpairs.map (fun p => s(p.1, p.2)), z ∈ s := by
        intro z; simp only [mem_pairEnds_iff, List.mem_map]
        constructor
        · rintro ⟨p, hp, rfl | rfl⟩
          · exact ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, Sym2.mem_mk_left _ _⟩
          · exact ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, Sym2.mem_mk_right _ _⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, hz⟩
          rw [Sym2.mem_iff] at hz; exact ⟨p, hp, hz⟩
      exact (List.perm_ext_iff_of_nodup hcrooked.1.1 htb_bp.1).mpr fun z => by
        rw [h1, h2]; simp only [hsym2_eq]
    exact hperm_pe.mem_iff
  -- Single-restriction transfer: `{cropFirst pairs i x, cropSecond pairs i x}` matches
  -- `{cropFirst bpairs (e i) x, cropSecond bpairs (e i) x}` up to unordered-pair permutation
  have hcrop_transfer : ∀ (i : Fin m) {x : ℕ} (_hx : x ∉ pairEnds pairs),
      (IsCrookedPairing Ω (cropFirst pairs i x) ↔
        if pairs[i].1 = a (e i) then
          IsCrookedPairing Ω (cropFirst bpairs ⟨(e i).1, by omega⟩ x)
        else
          IsCrookedPairing Ω (cropSecond bpairs ⟨(e i).1, by omega⟩ x)) ∧
      (IsCrookedPairing Ω (cropSecond pairs i x) ↔
        if pairs[i].1 = a (e i) then
          IsCrookedPairing Ω (cropSecond bpairs ⟨(e i).1, by omega⟩ x)
        else
          IsCrookedPairing Ω (cropFirst bpairs ⟨(e i).1, by omega⟩ x)) := by
    intro i x hx
    have hxbp : x ∉ pairEnds bpairs := fun h => hx ((hpe_iff x).mpr h)
    have hbp_get : ∀ k : Fin m, bpairs[k.1]'(by omega) = (a k, b (π k)) := fun k => by
      simp [bpairs, bijectionPairs]
    have hbp_ei : bpairs[(⟨(e i).1, by omega⟩ : Fin bpairs.length)] = (a (e i), b (π (e i))) := hbp_get (e i)
    have hperm_cf_cf : pairs[i].1 = a (e i) →
        ((cropFirst pairs i x).map fun p => s(p.1, p.2)).Perm
        ((cropFirst bpairs ⟨(e i).1, by omega⟩ x).map fun p => s(p.1, p.2)) := by
      intro h1
      apply perm_of_nodup_sym2_iff (pairEnds_cropFirst_nodup hcrooked.1.1 i hx)
        (pairEnds_cropFirst_nodup htb_bp.1 ⟨(e i).1, by omega⟩ hxbp)
      intro s; simp only [List.mem_map, mem_cropFirst_iff, hbp_ei]
      constructor
      · rintro ⟨_, (rfl | ⟨k, hki, rfl⟩), rfl⟩
        · exact ⟨_, Or.inl rfl, by simp only [h1]⟩
        · refine ⟨bpairs[(e k).1]'(by omega), Or.inr ⟨⟨(e k).1, by omega⟩,
            fun h => hki (e.injective (Fin.ext (congrArg (Fin.val (n := bpairs.length)) h))), rfl⟩, ?_⟩
          rw [hbp_get (e k)]
          rcases hmatch k with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb]
          · rw [ha, hb, Sym2.eq_swap]
      · rintro ⟨_, (rfl | ⟨k, hki, rfl⟩), rfl⟩
        · exact ⟨_, Or.inl rfl, by simp only [h1]⟩
        · let k' : Fin m := e.symm ⟨k.1, by omega⟩
          have hk'i : k' ≠ i := fun h => hki (Fin.ext (by
            have := congrArg (fun t => (e t).1) h; simp [k'] at this; exact this))
          refine ⟨pairs[k'.1]'k'.2, Or.inr ⟨k', hk'i, rfl⟩, ?_⟩
          have hek : e k' = ⟨k.1, by omega⟩ := Equiv.apply_symm_apply e _
          have hgetk : bpairs[k] = (a ⟨k.1, by omega⟩, b (π ⟨k.1, by omega⟩)) := hbp_get ⟨k.1, by omega⟩
          rw [hgetk]
          rcases hmatch k' with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, hek]
          · simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, hek, Sym2.eq_swap]
    have hperm_cs_cs : pairs[i].2 = b (π (e i)) →
        ((cropSecond pairs i x).map fun p => s(p.1, p.2)).Perm
        ((cropSecond bpairs ⟨(e i).1, by omega⟩ x).map fun p => s(p.1, p.2)) := by
      intro h2
      apply perm_of_nodup_sym2_iff (pairEnds_cropSecond_nodup hcrooked.1.1 i hx)
        (pairEnds_cropSecond_nodup htb_bp.1 ⟨(e i).1, by omega⟩ hxbp)
      intro s; simp only [List.mem_map, mem_cropSecond_iff, hbp_ei]
      constructor
      · rintro ⟨_, (rfl | ⟨k, hki, rfl⟩), rfl⟩
        · exact ⟨_, Or.inl rfl, by simp only [h2]⟩
        · refine ⟨bpairs[(e k).1]'(by omega), Or.inr ⟨⟨(e k).1, by omega⟩,
            fun h => hki (e.injective (Fin.ext (congrArg (Fin.val (n := bpairs.length)) h))), rfl⟩, ?_⟩
          rw [hbp_get (e k)]
          rcases hmatch k with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb]
          · rw [ha, hb, Sym2.eq_swap]
      · rintro ⟨_, (rfl | ⟨k, hki, rfl⟩), rfl⟩
        · exact ⟨_, Or.inl rfl, by simp only [h2]⟩
        · let k' : Fin m := e.symm ⟨k.1, by omega⟩
          have hk'i : k' ≠ i := fun h => hki (Fin.ext (by
            have := congrArg (fun t => (e t).1) h; simp [k'] at this; exact this))
          refine ⟨pairs[k'.1]'k'.2, Or.inr ⟨k', hk'i, rfl⟩, ?_⟩
          have hek : e k' = ⟨k.1, by omega⟩ := Equiv.apply_symm_apply e _
          have hgetk : bpairs[k] = (a ⟨k.1, by omega⟩, b (π ⟨k.1, by omega⟩)) := hbp_get ⟨k.1, by omega⟩
          rw [hgetk]
          rcases hmatch k' with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, hek]
          · simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, hek, Sym2.eq_swap]
    have hperm_cf_cs : pairs[i].1 = b (π (e i)) →
        ((cropFirst pairs i x).map fun p => s(p.1, p.2)).Perm
        ((cropSecond bpairs ⟨(e i).1, by omega⟩ x).map fun p => s(p.1, p.2)) := by
      intro h1
      apply perm_of_nodup_sym2_iff (pairEnds_cropFirst_nodup hcrooked.1.1 i hx)
        (pairEnds_cropSecond_nodup htb_bp.1 ⟨(e i).1, by omega⟩ hxbp)
      intro s; simp only [List.mem_map, mem_cropFirst_iff, mem_cropSecond_iff, hbp_ei]
      constructor
      · rintro ⟨_, (rfl | ⟨k, hki, rfl⟩), rfl⟩
        · exact ⟨_, Or.inl rfl, by simp only [h1, Sym2.eq_swap]⟩
        · refine ⟨bpairs[(e k).1]'(by omega), Or.inr ⟨⟨(e k).1, by omega⟩,
            fun h => hki (e.injective (Fin.ext (congrArg (Fin.val (n := bpairs.length)) h))), rfl⟩, ?_⟩
          rw [hbp_get (e k)]
          rcases hmatch k with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb]
          · rw [ha, hb, Sym2.eq_swap]
      · rintro ⟨_, (rfl | ⟨k, hki, rfl⟩), rfl⟩
        · exact ⟨_, Or.inl rfl, by simp only [h1, Sym2.eq_swap]⟩
        · let k' : Fin m := e.symm ⟨k.1, by omega⟩
          have hk'i : k' ≠ i := fun h => hki (Fin.ext (by
            have := congrArg (fun t => (e t).1) h; simp [k'] at this; exact this))
          refine ⟨pairs[k'.1]'k'.2, Or.inr ⟨k', hk'i, rfl⟩, ?_⟩
          have hek : e k' = ⟨k.1, by omega⟩ := Equiv.apply_symm_apply e _
          have hgetk : bpairs[k] = (a ⟨k.1, by omega⟩, b (π ⟨k.1, by omega⟩)) := hbp_get ⟨k.1, by omega⟩
          rw [hgetk]
          rcases hmatch k' with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, hek]
          · simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, hek, Sym2.eq_swap]
    have hperm_cs_cf : pairs[i].2 = a (e i) →
        ((cropSecond pairs i x).map fun p => s(p.1, p.2)).Perm
        ((cropFirst bpairs ⟨(e i).1, by omega⟩ x).map fun p => s(p.1, p.2)) := by
      intro h2
      apply perm_of_nodup_sym2_iff (pairEnds_cropSecond_nodup hcrooked.1.1 i hx)
        (pairEnds_cropFirst_nodup htb_bp.1 ⟨(e i).1, by omega⟩ hxbp)
      intro s; simp only [List.mem_map, mem_cropFirst_iff, mem_cropSecond_iff, hbp_ei]
      constructor
      · rintro ⟨_, (rfl | ⟨k, hki, rfl⟩), rfl⟩
        · exact ⟨_, Or.inl rfl, by simp only [h2, Sym2.eq_swap]⟩
        · refine ⟨bpairs[(e k).1]'(by omega), Or.inr ⟨⟨(e k).1, by omega⟩,
            fun h => hki (e.injective (Fin.ext (congrArg (Fin.val (n := bpairs.length)) h))), rfl⟩, ?_⟩
          rw [hbp_get (e k)]
          rcases hmatch k with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb]
          · rw [ha, hb, Sym2.eq_swap]
      · rintro ⟨_, (rfl | ⟨k, hki, rfl⟩), rfl⟩
        · exact ⟨_, Or.inl rfl, by simp only [h2, Sym2.eq_swap]⟩
        · let k' : Fin m := e.symm ⟨k.1, by omega⟩
          have hk'i : k' ≠ i := fun h => hki (Fin.ext (by
            have := congrArg (fun t => (e t).1) h; simp [k'] at this; exact this))
          refine ⟨pairs[k'.1]'k'.2, Or.inr ⟨k', hk'i, rfl⟩, ?_⟩
          have hek : e k' = ⟨k.1, by omega⟩ := Equiv.apply_symm_apply e _
          have hgetk : bpairs[k] = (a ⟨k.1, by omega⟩, b (π ⟨k.1, by omega⟩)) := hbp_get ⟨k.1, by omega⟩
          rw [hgetk]
          rcases hmatch k' with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, hek]
          · simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, hek, Sym2.eq_swap]
    rcases hmatch i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, ↓reduceIte]
      exact ⟨IsCrookedPairing.of_unordered_perm (hperm_cf_cf h1),
        IsCrookedPairing.of_unordered_perm (hperm_cs_cs h2)⟩
    · have hne : pairs[i].1 ≠ a (e i) := by
        rw [h1]; exact fun h => Nat.ne_of_lt (hab_lt (e i) (π (e i))) (congrArg (Ω.rotate r).idxOf h.symm)
      simp only [hne, ↓reduceIte]
      exact ⟨IsCrookedPairing.of_unordered_perm (hperm_cf_cs h1),
        IsCrookedPairing.of_unordered_perm (hperm_cs_cf h2)⟩
  -- Helper: double-restriction transfer between `pairs` and `bpairs`
  have hdouble_transfer : ∀ (p d : Fin m) (_hdp : d ≠ p) {x₁ x₂ : ℕ}
      (_hx₁ : x₁ ∉ pairEnds pairs) (_hx₂ : x₂ ∉ pairEnds pairs) (_hx12 : x₁ ≠ x₂),
      IsCrookedPairing Ω (doubleCropDiscard pairs p d x₁ x₂) ↔
        if pairs[p].1 = a (e p) then
          IsCrookedPairing Ω (doubleCropDiscard bpairs ⟨(e p).1, by omega⟩ ⟨(e d).1, by omega⟩ x₁ x₂)
        else
          IsCrookedPairing Ω (doubleCropDiscard bpairs ⟨(e p).1, by omega⟩ ⟨(e d).1, by omega⟩ x₂ x₁) := by
    intro p d hdp x₁ x₂ hx₁ hx₂ hx12
    have hx₁bp : x₁ ∉ pairEnds bpairs := fun h => hx₁ ((hpe_iff x₁).mpr h)
    have hx₂bp : x₂ ∉ pairEnds bpairs := fun h => hx₂ ((hpe_iff x₂).mpr h)
    have hbp_get : ∀ k : Fin m, bpairs[k.1]'(by omega) = (a k, b (π k)) := fun k => by
      simp [bpairs, bijectionPairs]
    have hbp_ep : bpairs[(⟨(e p).1, by omega⟩ : Fin bpairs.length)] = (a (e p), b (π (e p))) := hbp_get (e p)
    have hdp_e : (⟨(e d).1, by omega⟩ : Fin bpairs.length) ≠ ⟨(e p).1, by omega⟩ := fun h =>
      hdp (e.injective (Fin.ext (congrArg (Fin.val (n := bpairs.length)) h)))
    rcases hmatch p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, ↓reduceIte]
      apply IsCrookedPairing.of_unordered_perm
      apply perm_of_nodup_sym2_iff
        (pairEnds_doubleCropDiscard_nodup hcrooked.1.1 hdp hx₁ hx₂ hx12)
        (pairEnds_doubleCropDiscard_nodup htb_bp.1 hdp_e hx₁bp hx₂bp hx12)
      intro s; simp only [List.mem_map, mem_doubleCropDiscard_iff hdp, mem_doubleCropDiscard_iff hdp_e, hbp_ep]
      constructor
      · rintro ⟨_, (rfl | rfl | ⟨k, hkp, hkd, rfl⟩), rfl⟩
        · exact ⟨_, Or.inl rfl, by simp only [h1]⟩
        · exact ⟨_, Or.inr (Or.inl rfl), by simp only [h2]⟩
        · refine ⟨bpairs[(e k).1]'(by omega), Or.inr (Or.inr ⟨⟨(e k).1, by omega⟩,
            fun h => hkp (e.injective (Fin.ext (congrArg (Fin.val (n := bpairs.length)) h))),
            fun h => hkd (e.injective (Fin.ext (congrArg (Fin.val (n := bpairs.length)) h))), rfl⟩), ?_⟩
          rw [hbp_get (e k)]
          rcases hmatch k with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb]
          · rw [ha, hb, Sym2.eq_swap]
      · rintro ⟨_, (rfl | rfl | ⟨k, hkp, hkd, rfl⟩), rfl⟩
        · exact ⟨_, Or.inl rfl, by simp only [h1]⟩
        · exact ⟨_, Or.inr (Or.inl rfl), by simp only [h2]⟩
        · let k' : Fin m := e.symm ⟨k.1, by omega⟩
          have hk'p : k' ≠ p := fun h => hkp (Fin.ext (by
            have := congrArg (fun t => (e t).1) h; simp [k'] at this; exact this))
          have hk'd : k' ≠ d := fun h => hkd (Fin.ext (by
            have := congrArg (fun t => (e t).1) h; simp [k'] at this; exact this))
          refine ⟨pairs[k'.1]'k'.2, Or.inr (Or.inr ⟨k', hk'p, hk'd, rfl⟩), ?_⟩
          have hek : e k' = ⟨k.1, by omega⟩ := Equiv.apply_symm_apply e _
          have hgetk : bpairs[k] = (a ⟨k.1, by omega⟩, b (π ⟨k.1, by omega⟩)) := hbp_get ⟨k.1, by omega⟩
          rw [hgetk]
          rcases hmatch k' with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, hek]
          · simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, hek, Sym2.eq_swap]
    · have hne : pairs[p].1 ≠ a (e p) := by
        rw [h1]; exact fun h => Nat.ne_of_lt (hab_lt (e p) (π (e p))) (congrArg (Ω.rotate r).idxOf h.symm)
      simp only [hne, ↓reduceIte]
      apply IsCrookedPairing.of_unordered_perm
      apply perm_of_nodup_sym2_iff
        (pairEnds_doubleCropDiscard_nodup hcrooked.1.1 hdp hx₁ hx₂ hx12)
        (pairEnds_doubleCropDiscard_nodup htb_bp.1 hdp_e hx₂bp hx₁bp hx12.symm)
      intro s; simp only [List.mem_map, mem_doubleCropDiscard_iff hdp, mem_doubleCropDiscard_iff hdp_e, hbp_ep]
      constructor
      · rintro ⟨_, (rfl | rfl | ⟨k, hkp, hkd, rfl⟩), rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), by simp only [h1, Sym2.eq_swap]⟩
        · exact ⟨_, Or.inl rfl, by simp only [h2, Sym2.eq_swap]⟩
        · refine ⟨bpairs[(e k).1]'(by omega), Or.inr (Or.inr ⟨⟨(e k).1, by omega⟩,
            fun h => hkp (e.injective (Fin.ext (congrArg (Fin.val (n := bpairs.length)) h))),
            fun h => hkd (e.injective (Fin.ext (congrArg (Fin.val (n := bpairs.length)) h))), rfl⟩), ?_⟩
          rw [hbp_get (e k)]
          rcases hmatch k with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb]
          · rw [ha, hb, Sym2.eq_swap]
      · rintro ⟨_, (rfl | rfl | ⟨k, hkp, hkd, rfl⟩), rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), by simp only [h2, Sym2.eq_swap]⟩
        · exact ⟨_, Or.inl rfl, by simp only [h1, Sym2.eq_swap]⟩
        · let k' : Fin m := e.symm ⟨k.1, by omega⟩
          have hk'p : k' ≠ p := fun h => hkp (Fin.ext (by
            have := congrArg (fun t => (e t).1) h; simp [k'] at this; exact this))
          have hk'd : k' ≠ d := fun h => hkd (Fin.ext (by
            have := congrArg (fun t => (e t).1) h; simp [k'] at this; exact this))
          refine ⟨pairs[k'.1]'k'.2, Or.inr (Or.inr ⟨k', hk'p, hk'd, rfl⟩), ?_⟩
          have hek : e k' = ⟨k.1, by omega⟩ := Equiv.apply_symm_apply e _
          have hgetk : bpairs[k] = (a ⟨k.1, by omega⟩, b (π ⟨k.1, by omega⟩)) := hbp_get ⟨k.1, by omega⟩
          rw [hgetk]
          rcases hmatch k' with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, hek]
          · simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, hek, Sym2.eq_swap]
  -- Now prove both parts of Lemma 11.5!
  constructor
  · -- **Part 1: Single obstructed mark implies path `i` crosses every other path `j ≠ i`.**
    intro i x hxΩ hx hfail1 hfail2 j hji
    have ⟨ht1, ht2⟩ := hcrop_transfer i hx
    have hxbp : x ∉ pairEnds bpairs := fun h => hx ((hpe_iff x).mpr h)
    have ⟨hbf1, hbf2⟩ :
        ¬ IsCrookedPairing Ω (cropFirst bpairs ⟨(e i).1, by omega⟩ x) ∧
        ¬ IsCrookedPairing Ω (cropSecond bpairs ⟨(e i).1, by omega⟩ x) := by
      split_ifs at ht1 ht2
      · exact ⟨fun h => hfail1 (ht1.mpr h), fun h => hfail2 (ht2.mpr h)⟩
      · exact ⟨fun h => hfail2 (ht2.mpr h), fun h => hfail1 (ht1.mpr h)⟩
    have hcls := obstructed_classify hm hΩ a b π hπ0 hπm hsub ha0 ha_mono hab_lt hb_mono
      (e i) hxΩ hxbp hbf1 hbf2
    have hene : e i ≠ e j := fun h => hji (e.injective h).symm
    have hπne : π (e i) ≠ π (e j) := fun h => hene (π.injective h)
    have hcross_ab : Crosses Ω (a (e i)) (b (π (e i))) (a (e j)) (b (π (e j))) := by
      rw [Crosses.two_banks_iff hΩ a b hord hene hπne]
      rcases hcls with ⟨hei0, hπi0, _, _, _⟩ | ⟨heim, hπim, _, _, _⟩
      · left
        have hj1 : (e i).1 < (e j).1 := by
          have := Fin.val_ne_of_ne hene; omega
        have hj2 : (π (e i)).1 < (π (e j)).1 := by
          have := Fin.val_ne_of_ne hπne; omega
        exact ⟨hj1, hj2⟩
      · right
        have hj1 : (e j).1 < (e i).1 := by
          have := Fin.val_ne_of_ne hene; have := (e j).2; omega
        have hj2 : (π (e j)).1 < (π (e i)).1 := by
          have := Fin.val_ne_of_ne hπne; have := (π (e j)).2; omega
        exact ⟨hj1, hj2⟩
    rcases hmatch i with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;> rcases hmatch j with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
    · rw [hi1, hi2, hj1, hj2]; exact hcross_ab
    · rw [hi1, hi2, hj1, hj2]; exact hcross_ab.symm_right
    · rw [hi1, hi2, hj1, hj2]; exact hcross_ab.symm_left
    · rw [hi1, hi2, hj1, hj2]; exact hcross_ab.symm_left.symm_right
  · -- **Part 2: Two distinct marks and fresh positions.**
    intro i₁ i₂ x₁ x₂ hx₁Ω hx₂Ω hx₁ hx₂ hx12
    by_cases hc1 : IsCrookedPairing Ω (cropFirst pairs i₁ x₁)
    · exact Or.inl hc1
    by_cases hc2 : IsCrookedPairing Ω (cropSecond pairs i₁ x₁)
    · exact Or.inr (Or.inl hc2)
    by_cases hc3 : IsCrookedPairing Ω (cropFirst pairs i₂ x₂)
    · exact Or.inr (Or.inr (Or.inl hc3))
    by_cases hc4 : IsCrookedPairing Ω (cropSecond pairs i₂ x₂)
    · exact Or.inr (Or.inr (Or.inr (Or.inl hc4)))
    right; right; right; right
    -- Both marks are obstructed!
    have hx₁bp : x₁ ∉ pairEnds bpairs := fun h => hx₁ ((hpe_iff x₁).mpr h)
    have hx₂bp : x₂ ∉ pairEnds bpairs := fun h => hx₂ ((hpe_iff x₂).mpr h)
    have ⟨ht11, ht12⟩ := hcrop_transfer i₁ hx₁
    have ⟨ht21, ht22⟩ := hcrop_transfer i₂ hx₂
    have ⟨hbf11, hbf12⟩ :
        ¬ IsCrookedPairing Ω (cropFirst bpairs ⟨(e i₁).1, by omega⟩ x₁) ∧
        ¬ IsCrookedPairing Ω (cropSecond bpairs ⟨(e i₁).1, by omega⟩ x₁) := by
      split_ifs at ht11 ht12
      · exact ⟨fun h => hc1 (ht11.mpr h), fun h => hc2 (ht12.mpr h)⟩
      · exact ⟨fun h => hc2 (ht12.mpr h), fun h => hc1 (ht11.mpr h)⟩
    have ⟨hbf21, hbf22⟩ :
        ¬ IsCrookedPairing Ω (cropFirst bpairs ⟨(e i₂).1, by omega⟩ x₂) ∧
        ¬ IsCrookedPairing Ω (cropSecond bpairs ⟨(e i₂).1, by omega⟩ x₂) := by
      split_ifs at ht21 ht22
      · exact ⟨fun h => hc3 (ht21.mpr h), fun h => hc4 (ht22.mpr h)⟩
      · exact ⟨fun h => hc4 (ht22.mpr h), fun h => hc3 (ht21.mpr h)⟩
    have hcls1 := obstructed_classify hm hΩ a b π hπ0 hπm hsub ha0 ha_mono hab_lt hb_mono
      (e i₁) hx₁Ω hx₁bp hbf11 hbf12
    have hcls2 := obstructed_classify hm hΩ a b π hπ0 hπm hsub ha0 ha_mono hab_lt hb_mono
      (e i₂) hx₂Ω hx₂bp hbf21 hbf22
    rcases hcls1 with ⟨he1, hπe1, hπ1, hπm1, hx1_loc⟩ | ⟨he1, hπe1, hπm2, hπ0m2, hx1_loc⟩ <;>
      rcases hcls2 with ⟨he2, hπe2, _, _, hx2_loc⟩ | ⟨he2, _, _, hπ0m2', hx2_loc⟩
    · -- Both Type 0: `e i₁ = 0 = e i₂`, discard `d = e.symm 2`!
      have hi_eq : i₁ = i₂ := e.injective (Fin.ext (by omega))
      refine ⟨hi_eq, e.symm ⟨2, by omega⟩, ?_, ?_⟩
      · intro h
        have := congrArg (fun k => (e k).1) h
        simp [he1] at this
      · have hdp : e.symm ⟨2, by omega⟩ ≠ i₁ := fun h => by
          have := congrArg (fun k => (e k).1) h; simp [he1] at this
        rw [hdouble_transfer i₁ (e.symm ⟨2, by omega⟩) hdp hx₁ hx₂ hx12]
        have hπ0_eq : (π ⟨0, by omega⟩).1 = 0 := by
          have : e i₁ = ⟨0, by omega⟩ := Fin.ext he1; rwa [this] at hπe1
        have hep_eq : (⟨(e i₁).1, by omega⟩ : Fin bpairs.length) = ⟨0, by omega⟩ := Fin.ext he1
        have hed_eq : (⟨(e (e.symm ⟨2, by omega⟩)).1, by omega⟩ : Fin bpairs.length) = ⟨2, by omega⟩ := by
          ext; simp
        rw [hep_eq, hed_eq]
        split_ifs
        · exact doubleCropDiscard_type0 hm hΩ a b π hπ0_eq hπ1 hπm1 hsub ha0 ha_mono hab_lt hb_mono
            hx₁Ω hx₂Ω hx₁bp hx₂bp hx12 hx1_loc hx2_loc
        · exact doubleCropDiscard_type0 hm hΩ a b π hπ0_eq hπ1 hπm1 hsub ha0 ha_mono hab_lt hb_mono
            hx₂Ω hx₁Ω hx₂bp hx₁bp hx12.symm hx2_loc hx1_loc
    · -- Type 0 and Type 1 simultaneously: impossible (`π 0 = 0` vs `π 0 = m - 2 ≥ 2`)!
      exfalso
      have : e i₁ = ⟨0, by omega⟩ := Fin.ext he1
      rw [this] at hπe1; omega
    · -- Type 1 and Type 0 simultaneously: impossible (`π 0 = m - 2 ≥ 2` vs `π 0 = 0`)!
      exfalso
      have : e i₂ = ⟨0, by omega⟩ := Fin.ext he2
      rw [this] at hπe2; omega
    · -- Both Type 1: `e i₁ = m - 1 = e i₂`, discard `d = e.symm (m - 3)`!
      have hi_eq : i₁ = i₂ := e.injective (Fin.ext (by omega))
      refine ⟨hi_eq, e.symm ⟨m - 3, by omega⟩, ?_, ?_⟩
      · intro h
        have := congrArg (fun k => (e k).1) h
        simp [he1] at this; omega
      · have hdp : e.symm ⟨m - 3, by omega⟩ ≠ i₁ := fun h => by
          have := congrArg (fun k => (e k).1) h; simp [he1] at this; omega
        rw [hdouble_transfer i₁ (e.symm ⟨m - 3, by omega⟩) hdp hx₁ hx₂ hx12]
        have hπm_eq : (π ⟨m - 1, by omega⟩).1 = m - 1 := by
          have : e i₁ = ⟨m - 1, by omega⟩ := Fin.ext he1; rwa [this] at hπe1
        have hep_eq : (⟨(e i₁).1, by omega⟩ : Fin bpairs.length) = ⟨m - 1, by omega⟩ := Fin.ext he1
        have hed_eq : (⟨(e (e.symm ⟨m - 3, by omega⟩)).1, by omega⟩ : Fin bpairs.length) =
            ⟨m - 3, by omega⟩ := by ext; simp
        rw [hep_eq, hed_eq]
        split_ifs
        · exact doubleCropDiscard_type1 hm hΩ a b π hπm_eq hπm2 hπ0m2 hsub ha_mono hb_mono
            hx₁Ω hx₂Ω hx₁bp hx₂bp hx12 hx1_loc hx2_loc
        · exact doubleCropDiscard_type1 hm hΩ a b π hπm_eq hπm2 hπ0m2 hsub ha_mono hb_mono
            hx₂Ω hx₁Ω hx₂bp hx₁bp hx12.symm hx2_loc hx1_loc

end MinorDecomp
