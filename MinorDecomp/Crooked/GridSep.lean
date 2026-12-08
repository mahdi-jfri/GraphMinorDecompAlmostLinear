module

public import MinorDecomp.Nest.GridNoCross
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Discrete rectangle separation for Left and Bottom boundary walks

This file extends the discrete `ZMod 2` dual-cell parity method of `MinorDecomp/Nest/GridNoCross.lean`
to simple grid walks in `[0 .. R - 1] × [0 .. C - 1]` whose endpoints lie on the Left side
`{(r, 0) | 1 ≤ r < R}` or the Bottom side `{(0, c) | 1 ≤ c < C}`.

Main results (used for all three topological claims in the proof of Lemma 12.1, Section 12):
* `grid_lb_same_side`: for a simple grid walk `W₁` with endpoints `p, q` on Left ∪ Bottom, any
  disjoint grid walk `W₂` with endpoints `u, v` on Left ∪ Bottom satisfies
  `lbParity p q u = lbParity p q v`.
* `grid_left_cap_separates`: a left-to-left path `(a, 0) — (b, 0)` (`a < b`) separates every
  left vertex `(k, 0)` with `a < k < b` from the entire Bottom side and from all outer left
  vertices (`k' < a` or `k' > b`).
* `grid_left_bottom_monotone`: two disjoint left-to-bottom paths `(r₁, 0) — (0, c₁)` and
  `(r₂, 0) — (0, c₂)` with `r₁ < r₂` cannot have `c₂ < c₁`.
* `grid_bottom_cap_separates`: a bottom-to-bottom excursion `(0, x) — (0, y)` (`x < y`) separates
  every bottom vertex `(0, z)` with `x < z < y` from the entire Left side and from all outer
  bottom vertices (`z' < x` or `z' > y`).
-/

namespace MinorDecomp

@[expose] public section

/-- A vertex lies on the Left side `{(r, 0) | 1 ≤ r < R}` or the Bottom side
`{(0, c) | 1 ≤ c < C}` of the grid `[0 .. R - 1] × [0 .. C - 1]` (excluding the corner `(0, 0)`). -/
def IsLBVert (R C : ℕ) (u : ℕ × ℕ) : Prop :=
  (0 < u.1 ∧ u.1 < R ∧ u.2 = 0) ∨ (u.1 = 0 ∧ 0 < u.2 ∧ u.2 < C)

end

/-! ## Local `ZMod 2` edge-parity helpers on `[0 .. R - 1] × [0 .. C - 1]` -/

private theorem gridAdj_symm' {u v : ℕ × ℕ} (h : GridAdj u v) : GridAdj v u := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private def walkHasEdge' (W : List (ℕ × ℕ)) (u v : ℕ × ℕ) : Bool :=
  (List.range (W.length - 1)).any fun i =>
    let a := W.getD i (0, 0)
    let b := W.getD (i + 1) (0, 0)
    decide ((a = u ∧ b = v) ∨ (a = v ∧ b = u))

private theorem walkHasEdge'_symm (W : List (ℕ × ℕ)) (u v : ℕ × ℕ) :
    walkHasEdge' W u v = walkHasEdge' W v u := by
  unfold walkHasEdge'
  congr 1; funext i
  simp only [decide_eq_decide]
  tauto

private theorem walkHasEdge'_eq_true_iff {W : List (ℕ × ℕ)} {u v : ℕ × ℕ} :
    walkHasEdge' W u v = true ↔
      ∃ i, ∃ hi : i + 1 < W.length,
        (W[i]'(by omega) = u ∧ W[i + 1]'hi = v) ∨ (W[i]'(by omega) = v ∧ W[i + 1]'hi = u) := by
  unfold walkHasEdge'
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    have hi1 : i + 1 < W.length := by omega
    rw [List.getD_eq_getElem _ _ (by omega : i < W.length),
        List.getD_eq_getElem _ _ hi1] at h
    exact ⟨i, hi1, h⟩
  · rintro ⟨i, hi1, h⟩
    refine ⟨i, by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega : i < W.length),
        List.getD_eq_getElem _ _ hi1]
    exact h

private theorem walkHasEdge'_false_of_not_mem_left {W : List (ℕ × ℕ)} {u v : ℕ × ℕ} (hu : u ∉ W) :
    walkHasEdge' W u v = false := by
  cases h : walkHasEdge' W u v
  · rfl
  · exfalso
    rcases walkHasEdge'_eq_true_iff.mp h with ⟨i, hi, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    · exact hu (List.getElem_mem (by omega))
    · exact hu (List.getElem_mem hi)

private theorem walkHasEdge'_false_of_not_mem_right {W : List (ℕ × ℕ)} {u v : ℕ × ℕ} (hv : v ∉ W) :
    walkHasEdge' W u v = false := by
  rw [walkHasEdge'_symm]
  exact walkHasEdge'_false_of_not_mem_left hv

private def b2z' (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem zmod2_add_self' (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_eq_of_add_eq_zero' {x y : ZMod 2} (h : x + y = 0) : x = y := by
  have h1 := congrArg (· + y) h
  rw [add_assoc, zmod2_add_self', add_zero, zero_add] at h1
  exact h1

private def vertDegZ2' (R C : ℕ) (W : List (ℕ × ℕ)) (v : ℕ × ℕ) : ZMod 2 :=
  (if 0 < v.1 then b2z' (walkHasEdge' W (v.1 - 1, v.2) v) else 0) +
  (if v.1 + 1 < R then b2z' (walkHasEdge' W v (v.1 + 1, v.2)) else 0) +
  (if 0 < v.2 then b2z' (walkHasEdge' W (v.1, v.2 - 1) v) else 0) +
  (if v.2 + 1 < C then b2z' (walkHasEdge' W v (v.1, v.2 + 1)) else 0)

private theorem vertDegZ2'_eq {R C : ℕ} {W : List (ℕ × ℕ)} (hW : IsGridWalk R C W)
    (hnd : W.Nodup) (h2 : 2 ≤ W.length) (v : ℕ × ℕ) (hvR : v.1 < R) (hvC : v.2 < C) :
    vertDegZ2' R C W v =
      (if v = W[0]'(by omega) then 1 else 0) + (if v = W[W.length - 1]'(by omega) then 1 else 0) := by
  have hpq : W[0]'(by omega) ≠ W[W.length - 1]'(by omega) := fun h => by
    have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have hsum_eq : (if v = W[0]'(by omega) ∨ v = W[W.length - 1]'(by omega) then (1 : ZMod 2) else 0) =
      (if v = W[0]'(by omega) then 1 else 0) + (if v = W[W.length - 1]'(by omega) then 1 else 0) := by
    by_cases h1 : v = W[0]'(by omega)
    · have h2' : v ≠ W[W.length - 1]'(by omega) := fun h => hpq (h1.symm.trans h)
      rw [ite_eq_left_iff.mpr (fun h => (h (Or.inl h1)).elim),
        ite_eq_left_iff.mpr (fun h => (h h1).elim),
        ite_eq_right_iff.mpr (fun h => (h2' h).elim), add_zero]
    · by_cases h2' : v = W[W.length - 1]'(by omega)
      · rw [ite_eq_left_iff.mpr (fun h => (h (Or.inr h2')).elim),
          ite_eq_right_iff.mpr (fun h => (h1 h).elim),
          ite_eq_left_iff.mpr (fun h => (h h2').elim), zero_add]
      · rw [ite_eq_right_iff.mpr (fun h => (h.elim h1 h2').elim),
          ite_eq_right_iff.mpr (fun h => (h1 h).elim),
          ite_eq_right_iff.mpr (fun h => (h2' h).elim), add_zero]
  rw [← hsum_eq]
  let nbrs : List (ℕ × ℕ) :=
    (if 0 < v.1 then [(v.1 - 1, v.2)] else []) ++
    (if v.1 + 1 < R then [(v.1 + 1, v.2)] else []) ++
    (if 0 < v.2 then [(v.1, v.2 - 1)] else []) ++
    (if v.2 + 1 < C then [(v.1, v.2 + 1)] else [])
  have hsum_nbrs : vertDegZ2' R C W v = (nbrs.map fun u => b2z' (walkHasEdge' W v u)).sum := by
    unfold vertDegZ2' nbrs
    simp only [List.map_append, List.sum_append]
    have h1 : (if 0 < v.1 then [(v.1 - 1, v.2)] else []).map (fun u => b2z' (walkHasEdge' W v u)) =
        if 0 < v.1 then [b2z' (walkHasEdge' W (v.1 - 1, v.2) v)] else [] := by
      split_ifs <;> simp [walkHasEdge'_symm]
    have h2' : (if v.1 + 1 < R then [(v.1 + 1, v.2)] else []).map (fun u => b2z' (walkHasEdge' W v u)) =
        if v.1 + 1 < R then [b2z' (walkHasEdge' W v (v.1 + 1, v.2))] else [] := by
      split_ifs <;> simp
    have h3 : (if 0 < v.2 then [(v.1, v.2 - 1)] else []).map (fun u => b2z' (walkHasEdge' W v u)) =
        if 0 < v.2 then [b2z' (walkHasEdge' W (v.1, v.2 - 1) v)] else [] := by
      split_ifs <;> simp [walkHasEdge'_symm]
    have h4 : (if v.2 + 1 < C then [(v.1, v.2 + 1)] else []).map (fun u => b2z' (walkHasEdge' W v u)) =
        if v.2 + 1 < C then [b2z' (walkHasEdge' W v (v.1, v.2 + 1))] else [] := by
      split_ifs <;> simp
    rw [h1, h2', h3, h4]
    split_ifs <;> simp
  have hnbrs_nd : nbrs.Nodup := by
    unfold nbrs
    have hdisj : ∀ (l₁ l₂ : List (ℕ × ℕ)),
        (∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b) → l₁.Nodup → l₂.Nodup → (l₁ ++ l₂).Nodup :=
      fun _ _ hd h1 h2 => List.nodup_append.mpr ⟨h1, h2, hd⟩
    apply hdisj
    · intro a ha b hb heq; subst heq
      simp only [List.mem_append] at ha
      rcases ha with (ha | ha) | ha <;> split_ifs at ha hb <;> simp at ha hb <;>
        (rw [ha] at hb; injection hb with h1 h2; omega)
    · apply hdisj
      · intro a ha b hb heq; subst heq
        simp only [List.mem_append] at ha
        rcases ha with ha | ha <;> split_ifs at ha hb <;> simp at ha hb <;>
          (rw [ha] at hb; injection hb with h1 h2; omega)
      · apply hdisj
        · intro a ha b hb heq; subst heq
          split_ifs at ha hb <;> simp at ha hb;
            (rw [ha] at hb; injection hb with h1 h2; omega)
        · split_ifs <;> simp
        · split_ifs <;> simp
      · split_ifs <;> simp
    · split_ifs <;> simp
  have hmem_nbrs : ∀ u, u ∈ nbrs ↔ u.1 < R ∧ u.2 < C ∧ GridAdj v u := by
    intro u
    unfold nbrs GridAdj
    simp only [List.mem_append]
    constructor
    · intro h
      rcases h with ((h | h) | h) | h <;> split_ifs at h <;> simp at h
      · subst h; exact ⟨by omega, hvC, Or.inr ⟨rfl, Or.inr (by omega)⟩⟩
      · subst h; exact ⟨by omega, hvC, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      · subst h; exact ⟨hvR, by omega, Or.inl ⟨rfl, Or.inr (by omega)⟩⟩
      · subst h; exact ⟨hvR, by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · rintro ⟨huR, huC, ⟨h1, h2' | h2'⟩ | ⟨h1, h2' | h2'⟩⟩
      · right; have hc : v.2 + 1 < C := by omega
        simp [hc]; exact Prod.ext h1.symm h2'.symm
      · left; right; have hc : 0 < v.2 := by omega
        simp [hc]; exact Prod.ext h1.symm (by omega)
      · left; left; right; have hr : v.1 + 1 < R := by omega
        simp [hr]; exact Prod.ext h2'.symm h1.symm
      · left; left; left; have hr : 0 < v.1 := by omega
        simp [hr]; exact Prod.ext (by omega) h1.symm
  have hsum_card : ∀ L : List (ℕ × ℕ),
      (L.map fun u => b2z' (walkHasEdge' W v u)).sum =
        ((L.filter fun u => walkHasEdge' W v u).length : ZMod 2) := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases h : walkHasEdge' W v a <;> simp [b2z', add_comm]
  rw [hsum_nbrs, hsum_card]
  by_cases hvW : v ∈ W
  · rcases List.mem_iff_getElem.mp hvW with ⟨k, hk, rfl⟩
    have hfilt_iff : ∀ u, u ∈ nbrs.filter (fun u => walkHasEdge' W (W[k]'hk) u) ↔
        (∃ h1 : 0 < k, u = W[k - 1]'(by omega)) ∨ (∃ h2' : k + 1 < W.length, u = W[k + 1]'h2') := by
      intro u
      rw [List.mem_filter, hmem_nbrs, walkHasEdge'_eq_true_iff]
      constructor
      · rintro ⟨_, i, hi, ⟨h1, rfl⟩ | ⟨rfl, h2'⟩⟩
        · have hik : i = k := (List.Nodup.getElem_inj_iff hnd).mp h1
          subst hik; exact Or.inr ⟨hi, rfl⟩
        · have hik : i + 1 = k := (List.Nodup.getElem_inj_iff hnd).mp h2'
          left; refine ⟨by omega, ?_⟩; congr 1; omega
      · rintro (⟨hpos, rfl⟩ | ⟨hk1, rfl⟩)
        · have hadj := hW.2.2 (k - 1) (by omega)
          have hge : W[k - 1 + 1]'(by omega) = W[k]'hk := by congr 1; omega
          rw [hge] at hadj
          refine ⟨⟨(hW.2.1 _ (List.getElem_mem _)).1, (hW.2.1 _ (List.getElem_mem _)).2, gridAdj_symm' hadj⟩,
            k - 1, by omega, Or.inr ⟨rfl, hge⟩⟩
        · have hadj := hW.2.2 k hk1
          refine ⟨⟨(hW.2.1 _ (List.getElem_mem _)).1, (hW.2.1 _ (List.getElem_mem _)).2, hadj⟩,
            k, hk1, Or.inl ⟨rfl, rfl⟩⟩
    have hfilt_nd : (nbrs.filter (fun u => walkHasEdge' W (W[k]'hk) u)).Nodup :=
      hnbrs_nd.filter _
    by_cases hk0 : k = 0
    · subst hk0
      simp only [true_or, ↓reduceIte]
      have hperm : (nbrs.filter (fun u => walkHasEdge' W (W[0]'hk) u)).Perm [W[1]'(by omega)] := by
        rw [List.perm_ext_iff_of_nodup hfilt_nd (List.nodup_singleton _)]
        intro u; rw [hfilt_iff]; simp only [List.mem_singleton]
        exact ⟨fun h => Or.elim h (fun ⟨h0, _⟩ => by omega) (fun ⟨_, hu⟩ => hu),
          fun hu => Or.inr ⟨by omega, hu⟩⟩
      rw [hperm.length_eq]; simp
    · by_cases hkl : k = W.length - 1
      · have hcond : W[k]'hk = W[0]'(by omega) ∨ W[k]'hk = W[W.length - 1]'(by omega) :=
          Or.inr (by congr 1)
        simp only [hcond, ↓reduceIte]
        have hperm : (nbrs.filter (fun u => walkHasEdge' W (W[k]'hk) u)).Perm [W[k - 1]'(by omega)] := by
          rw [List.perm_ext_iff_of_nodup hfilt_nd (List.nodup_singleton _)]
          intro u; rw [hfilt_iff]; simp only [List.mem_singleton]
          exact ⟨fun h => Or.elim h (fun ⟨_, hu⟩ => hu) (fun ⟨hlt, _⟩ => by omega),
            fun hu => Or.inl ⟨by omega, hu⟩⟩
        rw [hperm.length_eq]; simp
      · have hcond : ¬ (W[k]'hk = W[0]'(by omega) ∨ W[k]'hk = W[W.length - 1]'(by omega)) := by
          rintro (h | h)
          · exact hk0 ((List.Nodup.getElem_inj_iff hnd).mp h)
          · exact hkl ((List.Nodup.getElem_inj_iff hnd).mp h)
        simp only [hcond, ↓reduceIte]
        have hne12 : W[k - 1]'(by omega) ≠ W[k + 1]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
        have hnd2 : ([W[k - 1]'(by omega), W[k + 1]'(by omega)] : List (ℕ × ℕ)).Nodup := by
          simp [hne12]
        have hperm : (nbrs.filter (fun u => walkHasEdge' W (W[k]'hk) u)).Perm
            [W[k - 1]'(by omega), W[k + 1]'(by omega)] := by
          rw [List.perm_ext_iff_of_nodup hfilt_nd hnd2]
          intro u; rw [hfilt_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨fun h => by rcases h with ⟨_, hu⟩ | ⟨_, hu⟩; exact Or.inl hu; exact Or.inr hu,
            fun h => by rcases h with hu | hu; exact Or.inl ⟨by omega, hu⟩; exact Or.inr ⟨by omega, hu⟩⟩
        rw [hperm.length_eq]; change ((2 : ℕ) : ZMod 2) = 0; decide
  · have hcond : ¬ (v = W[0]'(by omega) ∨ v = W[W.length - 1]'(by omega)) := by
      rintro (h | h) <;> exact hvW (h ▸ List.getElem_mem _)
    simp only [hcond, ↓reduceIte]
    have hnil : nbrs.filter (fun u => walkHasEdge' W v u) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u _
      simp [walkHasEdge'_false_of_not_mem_left hvW]
    rw [hnil]; simp

private def vCut (R : ℕ) (W : List (ℕ × ℕ)) (i j : ℕ) : ZMod 2 :=
  if 0 < i ∧ i < R then ∑ c ∈ Finset.range j, b2z' (walkHasEdge' W (i - 1, c) (i, c)) else 0

private theorem vCut_zero (R : ℕ) (W : List (ℕ × ℕ)) (i : ℕ) : vCut R W i 0 = 0 := by
  simp [vCut]

private theorem vCut_succ (R : ℕ) (W : List (ℕ × ℕ)) (i j : ℕ) :
    vCut R W i (j + 1) =
      vCut R W i j + (if 0 < i ∧ i < R then b2z' (walkHasEdge' W (i - 1, j) (i, j)) else 0) := by
  unfold vCut
  split_ifs
  · exact Finset.sum_range_succ _ j
  · simp

private theorem horiz_sum_cancel' {C : ℕ} (W : List (ℕ × ℕ)) (r j : ℕ) (hj : j ≤ C) :
    (∑ c ∈ Finset.range j,
      ((if 0 < c then b2z' (walkHasEdge' W (r, c - 1) (r, c)) else 0) +
       (if c + 1 < C then b2z' (walkHasEdge' W (r, c) (r, c + 1)) else 0))) =
    if 0 < j ∧ j < C then b2z' (walkHasEdge' W (r, j - 1) (r, j)) else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hC1 : 1 < C <;> simp [hC1]
    · by_cases hjC : j + 1 < C
      · have hjlt : j < C := by omega
        have hjpos : 0 < j := by omega
        have hsucc_pos : 0 < j + 1 := Nat.succ_pos j
        simp only [hjpos, hjlt, hjC, hsucc_pos, and_self, ↓reduceIte, Nat.add_sub_cancel]
        rw [← add_assoc, zmod2_add_self', zero_add]
      · have hjlt : j < C := by omega
        have hjpos : 0 < j := by omega
        have hsucc_pos : 0 < j + 1 := Nat.succ_pos j
        simp only [hjpos, hjlt, hjC, hsucc_pos, and_self, and_false, ↓reduceIte, add_zero]
        exact zmod2_add_self' _

private theorem row_prefix_deg_sum' {R C : ℕ} (W : List (ℕ × ℕ)) (r j : ℕ)
    (hr : r < R) (hj : j ≤ C) :
    (∑ c ∈ Finset.range j, vertDegZ2' R C W (r, c)) =
      vCut R W r j + vCut R W (r + 1) j +
      (if 0 < j ∧ j < C then b2z' (walkHasEdge' W (r, j - 1) (r, j)) else 0) := by
  have hsplit : ∀ c, vertDegZ2' R C W (r, c) =
      (if 0 < r then b2z' (walkHasEdge' W (r - 1, c) (r, c)) else 0) +
      (if r + 1 < R then b2z' (walkHasEdge' W (r, c) (r + 1, c)) else 0) +
      ((if 0 < c then b2z' (walkHasEdge' W (r, c - 1) (r, c)) else 0) +
       (if c + 1 < C then b2z' (walkHasEdge' W (r, c) (r, c + 1)) else 0)) := fun c => by
    unfold vertDegZ2'; dsimp only; rw [add_assoc]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, horiz_sum_cancel' W r j hj]
  congr 1; congr 1
  · unfold vCut
    by_cases hr0 : 0 < r
    · simp [hr0, hr]
    · simp [hr0]
  · unfold vCut
    by_cases hr1 : r + 1 < R
    · simp [hr1]
    · simp [hr1]

/-! ## Boundary side parity and general separation theorem -/

/-- Side parity of a Left-or-Bottom vertex `v` relative to endpoints `p, q` on Left ∪ Bottom:
counts (mod 2) how many of `{p, q}` lie strictly between `(0, 0)` and `v` along the same side. -/
private def lbParity (p q v : ℕ × ℕ) : ZMod 2 :=
  if v.2 = 0 then
    (if p.2 = 0 ∧ p.1 < v.1 then 1 else 0) + (if q.2 = 0 ∧ q.1 < v.1 then 1 else 0)
  else
    (if p.1 = 0 ∧ p.2 < v.2 then 1 else 0) + (if q.1 = 0 ∧ q.2 < v.2 then 1 else 0)

private theorem sum_ite_eq_pair {r j : ℕ} {x : ℕ × ℕ} :
    (∑ c ∈ Finset.range j, if (r, c) = x then (1 : ZMod 2) else 0) =
      if x.1 = r ∧ x.2 < j then 1 else 0 := by
  by_cases h1 : x.1 = r
  · have hcongr : ∀ c ∈ Finset.range j,
        (if (r, c) = x then (1 : ZMod 2) else 0) = if c = x.2 then 1 else 0 := by
      intro c _
      by_cases h2 : c = x.2
      · have hpair : (r, c) = x := Prod.ext h1.symm h2
        rw [ite_eq_left_iff.mpr (fun h => (h hpair).elim), ite_eq_left_iff.mpr (fun h => (h h2).elim)]
      · have hpair : (r, c) ≠ x := fun h => h2 (congrArg Prod.snd h)
        rw [ite_eq_right_iff.mpr (fun h => (hpair h).elim), ite_eq_right_iff.mpr (fun h => (h2 h).elim)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' (Finset.range j) x.2]
    simp [h1]
  · have hzero : ∀ c ∈ Finset.range j, (if (r, c) = x then (1 : ZMod 2) else 0) = 0 := by
      intro c _
      have hne : (r, c) ≠ x := fun h => h1 (congrArg Prod.fst h).symm
      simp [hne]
    rw [Finset.sum_eq_zero hzero]
    simp [h1]

/-- **General Left-Bottom Grid Separation Theorem**: if `W₁` is a simple grid path in
`[0 .. R - 1] × [0 .. C - 1]` with endpoints `p, q` on Left ∪ Bottom, and `W₂` is a grid walk
disjoint from `W₁` with endpoints `u, v` on Left ∪ Bottom, then `u` and `v` have the same side
parity `lbParity p q u = lbParity p q v`. -/
private theorem grid_lb_same_side {R C : ℕ} (hR : 2 ≤ R) (_hC : 2 ≤ C)
    {W₁ W₂ : List (ℕ × ℕ)} (hW₁ : IsGridWalk R C W₁) (hW₁_nd : W₁.Nodup) (hW₁_len : 2 ≤ W₁.length)
    (hW₂ : IsGridWalk R C W₂) (hdisj : ∀ x ∈ W₁, x ∉ W₂)
    {p q u v : ℕ × ℕ}
    (hp : W₁[0]'(by omega) = p) (hq : W₁[W₁.length - 1]'(by omega) = q)
    (hu : W₂[0]'(List.length_pos_of_ne_nil hW₂.1) = u)
    (hv : W₂[W₂.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW₂.1) Nat.one_pos) = v)
    (hpLB : IsLBVert R C p) (hqLB : IsLBVert R C q)
    (huLB : IsLBVert R C u) (hvLB : IsLBVert R C v) :
    lbParity p q u = lbParity p q v := by
  let g : ℕ × ℕ → ZMod 2 := fun x =>
    vCut R W₁ (x.1 + 1) x.2 +
    (if p.1 ≤ x.1 ∧ p.2 = 0 then 1 else 0) +
    (if q.1 ≤ x.1 ∧ q.2 = 0 then 1 else 0)
  have hp_mem : p ∈ W₁ := hp ▸ List.getElem_mem (by omega)
  have hq_mem : q ∈ W₁ := hq ▸ List.getElem_mem (by omega)
  have hstep_r : ∀ r c, r < R → c + 1 < C → (r, c) ∉ W₁ → (r, c + 1) ∉ W₁ →
      g (r, c) = g (r, c + 1) := by
    intro r c hr hc hu1 _
    dsimp only [g]
    rw [vCut_succ]
    have h0 : (if 0 < r + 1 ∧ r + 1 < R then b2z' (walkHasEdge' W₁ (r + 1 - 1, c) (r + 1, c)) else 0) = 0 := by
      split_ifs
      · simp only [Nat.add_sub_cancel]
        rw [walkHasEdge'_false_of_not_mem_left hu1]; rfl
      · rfl
    rw [h0, add_zero]
  have hstep_u : ∀ r c, r + 1 < R → c < C → (r, c) ∉ W₁ → (r + 1, c) ∉ W₁ →
      g (r, c) = g (r + 1, c) := by
    intro r c hr hc _ hv1
    have hsum := row_prefix_deg_sum' (R := R) (C := C) W₁ (r + 1) c hr (by omega)
    have hhor0 : (if 0 < c ∧ c < C then b2z' (walkHasEdge' W₁ (r + 1, c - 1) (r + 1, c)) else 0) = 0 := by
      split_ifs
      · rw [walkHasEdge'_false_of_not_mem_right hv1]; rfl
      · rfl
    rw [hhor0, add_zero] at hsum
    have hdeg_sum : (∑ c' ∈ Finset.range c, vertDegZ2' R C W₁ (r + 1, c')) =
        (if p.1 = r + 1 ∧ p.2 < c then 1 else 0) + (if q.1 = r + 1 ∧ q.2 < c then 1 else 0) := by
      have hcongr : ∀ c' ∈ Finset.range c,
          vertDegZ2' R C W₁ (r + 1, c') =
            (if (r + 1, c') = p then (1 : ZMod 2) else 0) + (if (r + 1, c') = q then 1 else 0) := by
        intro c' hc'
        have hc'lt : c' < C := by have := Finset.mem_range.mp hc'; omega
        rw [vertDegZ2'_eq hW₁ hW₁_nd hW₁_len (r + 1, c') hr hc'lt, hp, hq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, sum_ite_eq_pair, sum_ite_eq_pair]
    rw [hdeg_sum] at hsum
    have hdiff_pt : ∀ x : ℕ × ℕ, x ∈ W₁ → IsLBVert R C x →
        (if x.1 ≤ r ∧ x.2 = 0 then (1 : ZMod 2) else 0) +
        (if x.1 ≤ r + 1 ∧ x.2 = 0 then 1 else 0) =
        if x.1 = r + 1 ∧ x.2 < c then 1 else 0 := by
      intro x hxW hxLB
      by_cases hx1 : x.1 = r + 1
      · have hx2 : x.2 = 0 := by
          rcases hxLB with ⟨_, _, h0⟩ | ⟨h0, _, _⟩
          · exact h0
          · omega
        by_cases hc0 : c = 0
        · subst hc0
          have hxne : x ≠ (r + 1, 0) := fun h => hv1 (h ▸ hxW)
          exact absurd (Prod.ext hx1 hx2) hxne
        · have hle1 : ¬ (x.1 ≤ r ∧ x.2 = 0) := by omega
          have hle2 : x.1 ≤ r + 1 ∧ x.2 = 0 := ⟨by omega, hx2⟩
          have hltc : x.1 = r + 1 ∧ x.2 < c := ⟨hx1, by omega⟩
          rw [ite_eq_right_iff.mpr (fun h => (hle1 h).elim),
            ite_eq_left_iff.mpr (fun h => (h hle2).elim),
            ite_eq_left_iff.mpr (fun h => (h hltc).elim), zero_add]
      · have hiff : (x.1 ≤ r ∧ x.2 = 0) ↔ (x.1 ≤ r + 1 ∧ x.2 = 0) := by omega
        have hnot : ¬ (x.1 = r + 1 ∧ x.2 < c) := fun h => hx1 h.1
        rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), if_congr hiff rfl rfl]
        exact zmod2_add_self' _
    apply zmod2_eq_of_add_eq_zero'
    dsimp only [g]
    have h1 : vCut R W₁ (r + 1) c + (if p.1 ≤ r ∧ p.2 = 0 then 1 else 0) +
          (if q.1 ≤ r ∧ q.2 = 0 then 1 else 0) +
          (vCut R W₁ (r + 1 + 1) c + (if p.1 ≤ r + 1 ∧ p.2 = 0 then 1 else 0) +
            (if q.1 ≤ r + 1 ∧ q.2 = 0 then 1 else 0)) =
        (vCut R W₁ (r + 1) c + vCut R W₁ (r + 1 + 1) c) +
        ((if p.1 ≤ r ∧ p.2 = 0 then 1 else 0) + (if p.1 ≤ r + 1 ∧ p.2 = 0 then 1 else 0)) +
        ((if q.1 ≤ r ∧ q.2 = 0 then 1 else 0) + (if q.1 ≤ r + 1 ∧ q.2 = 0 then 1 else 0)) := by ac_rfl
    rw [h1, ← hsum, hdiff_pt p hp_mem hpLB, hdiff_pt q hq_mem hqLB]
    have h2 : (if p.1 = r + 1 ∧ p.2 < c then (1 : ZMod 2) else 0) +
          (if q.1 = r + 1 ∧ q.2 < c then 1 else 0) +
          (if p.1 = r + 1 ∧ p.2 < c then 1 else 0) +
          (if q.1 = r + 1 ∧ q.2 < c then 1 else 0) =
        ((if p.1 = r + 1 ∧ p.2 < c then (1 : ZMod 2) else 0) +
          (if p.1 = r + 1 ∧ p.2 < c then 1 else 0)) +
        ((if q.1 = r + 1 ∧ q.2 < c then (1 : ZMod 2) else 0) +
          (if q.1 = r + 1 ∧ q.2 < c then 1 else 0)) := by ac_rfl
    rw [h2, zmod2_add_self', zmod2_add_self', add_zero]
  have hg_adj : ∀ a b, a.1 < R → a.2 < C → b.1 < R → b.2 < C →
      a ∉ W₁ → b ∉ W₁ → GridAdj a b → g a = g b := by
    intro a b haR haC hbR hbC ha hb hadj
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · have hb_eq : b = (a.1, a.2 + 1) := Prod.ext h1.symm h2.symm
      rw [hb_eq]; exact hstep_r a.1 a.2 haR (by omega) ha (hb_eq ▸ hb)
    · have ha_eq : a = (b.1, b.2 + 1) := Prod.ext h1 h2.symm
      rw [ha_eq]; exact (hstep_r b.1 b.2 hbR (by omega) hb (ha_eq ▸ ha)).symm
    · have hb_eq : b = (a.1 + 1, a.2) := Prod.ext h2.symm h1.symm
      rw [hb_eq]; exact hstep_u a.1 a.2 (by omega) haC ha (hb_eq ▸ hb)
    · have ha_eq : a = (b.1 + 1, b.2) := Prod.ext h2.symm h1
      rw [ha_eq]; exact (hstep_u b.1 b.2 (by omega) hbC hb (ha_eq ▸ ha)).symm
  have hg_const : ∀ k (hk : k < W₂.length),
      g (W₂[0]'(List.length_pos_of_ne_nil hW₂.1)) = g (W₂[k]'hk) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [ih (by omega)]
      have h1 := hW₂.2.1 _ (List.getElem_mem (by omega : k < W₂.length))
      have h2 := hW₂.2.1 _ (List.getElem_mem hk)
      exact hg_adj _ _ h1.1 h1.2 h2.1 h2.2
        (fun h => hdisj _ h (List.getElem_mem (by omega)))
        (fun h => hdisj _ h (List.getElem_mem hk))
        (hW₂.2.2 k hk)
  have hguv : g u = g v := by
    have h := hg_const (W₂.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hW₂.1) Nat.one_pos)
    rwa [hu, hv] at h
  have hg_eval : ∀ z : ℕ × ℕ, IsLBVert R C z → z ∉ W₁ → g z = lbParity p q z := by
    intro z hzLB hzNot
    rcases hzLB with ⟨hz1pos, hz1lt, hz2⟩ | ⟨hz1, hz2pos, hz2lt⟩
    · -- `z = (z.1, 0)` on Left
      dsimp only [g, lbParity]
      rw [hz2, vCut_zero, zero_add]
      simp only [↓reduceIte]
      have hpt : ∀ x : ℕ × ℕ, x ∈ W₁ → ((x.1 ≤ z.1 ∧ x.2 = 0) ↔ (x.2 = 0 ∧ x.1 < z.1)) := by
        intro x hxW
        constructor
        · rintro ⟨hle, hx2⟩
          refine ⟨hx2, ?_⟩
          by_contra hge
          have heq : x = z := Prod.ext (by omega) (hx2.trans hz2.symm)
          exact hzNot (heq ▸ hxW)
        · rintro ⟨hx2, hlt⟩; exact ⟨le_of_lt hlt, hx2⟩
      exact congrArg₂ (· + ·) (if_congr (hpt p hp_mem) rfl rfl) (if_congr (hpt q hq_mem) rfl rfl)
    · -- `z = (0, z.2)` on Bottom
      have hno0 : ∀ x : ℕ × ℕ, IsLBVert R C x → ¬ (x.1 ≤ 0 ∧ x.2 = 0) := by
        intro x hx ⟨h1, h2⟩
        rcases hx with ⟨hp1, _, _⟩ | ⟨_, hp2, _⟩ <;> omega
      dsimp only [g, lbParity]
      have hz2ne : z.2 ≠ 0 := by omega
      simp only [hz1, hz2ne, ↓reduceIte, hno0 p hpLB, hno0 q hqLB, add_zero]
      have hsum := row_prefix_deg_sum' (R := R) (C := C) W₁ 0 z.2 (by omega) (by omega)
      have hv0 : vCut R W₁ 0 z.2 = 0 := by simp [vCut]
      have hz_eq : (0, z.2) = z := Prod.ext hz1.symm rfl
      have hhor0 : (if 0 < z.2 ∧ z.2 < C then b2z' (walkHasEdge' W₁ (0, z.2 - 1) (0, z.2)) else 0) = 0 := by
        split_ifs
        · rw [hz_eq, walkHasEdge'_false_of_not_mem_right hzNot]; rfl
        · rfl
      rw [hv0, zero_add, hhor0, add_zero] at hsum
      rw [← hsum]
      have hcongr : ∀ c' ∈ Finset.range z.2,
          vertDegZ2' R C W₁ (0, c') =
            (if (0, c') = p then (1 : ZMod 2) else 0) + (if (0, c') = q then 1 else 0) := by
        intro c' hc'
        have hc'lt : c' < C := by have := Finset.mem_range.mp hc'; omega
        rw [vertDegZ2'_eq hW₁ hW₁_nd hW₁_len (0, c') (by omega) hc'lt, hp, hq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, sum_ite_eq_pair, sum_ite_eq_pair]
  have huNot : u ∉ W₁ := fun h => hdisj u h (hu ▸ List.getElem_mem (List.length_pos_of_ne_nil hW₂.1))
  have hvNot : v ∉ W₁ := fun h => hdisj v h (hv ▸ List.getElem_mem (Nat.sub_lt (List.length_pos_of_ne_nil hW₂.1) Nat.one_pos))
  rw [← hg_eval u huLB huNot, ← hg_eval v hvLB hvNot]
  exact hguv

public section

/-! ## The three separation corollaries for Lemma 12.1 -/

/-- **Left-cap separation (Lemma 12.1):** a simple grid path `W₁` in
`[0 .. R - 1] × [0 .. C - 1]` with both ends `(a, 0)` and `(b, 0)` (`1 ≤ a < b < R`) on the Left
side separates every enclosed left vertex `(k, 0)` (`a < k < b`) from the entire Bottom side
`{(0, c) | 1 ≤ c < C}` and from all outer left vertices `(r, 0)` (`r < a` or `b < r`). -/
theorem grid_left_cap_separates {R C : ℕ} (hR : 2 ≤ R) (hC : 2 ≤ C)
    {W₁ W₂ : List (ℕ × ℕ)} (hW₁ : IsGridWalk R C W₁) (hW₁_nd : W₁.Nodup)
    (hW₂ : IsGridWalk R C W₂) (hdisj : ∀ x ∈ W₁, x ∉ W₂)
    {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < R) (hak : a < k) (hkb : k < b)
    (hW₁_s : W₁[0]'(List.length_pos_of_ne_nil hW₁.1) = (a, 0))
    (hW₁_e : W₁[W₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW₁.1) Nat.one_pos) = (b, 0))
    (hW₂_s : W₂[0]'(List.length_pos_of_ne_nil hW₂.1) = (k, 0))
    {v : ℕ × ℕ}
    (hW₂_e : W₂[W₂.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW₂.1) Nat.one_pos) = v)
    (hvLB : IsLBVert R C v) :
    v.2 = 0 ∧ a < v.1 ∧ v.1 < b := by
  have hlen : 2 ≤ W₁.length := by
    by_contra hlt
    have h1 : W₁.length = 1 := by have := List.length_pos_of_ne_nil hW₁.1; omega
    have heq : (a, 0) = (b, 0) := hW₁_s.symm.trans (by
      have : W₁.length - 1 = 0 := by omega
      simpa [this] using hW₁_e)
    have := congrArg Prod.fst heq; omega
  have hpar := grid_lb_same_side hR hC hW₁ hW₁_nd hlen hW₂ hdisj hW₁_s hW₁_e hW₂_s hW₂_e
    (Or.inl ⟨ha, by omega, rfl⟩) (Or.inl ⟨by omega, hb, rfl⟩)
    (Or.inl ⟨by omega, by omega, rfl⟩) hvLB
  have hlhs : lbParity (a, 0) (b, 0) (k, 0) = 1 := by
    unfold lbParity
    have h1 : a < k := hak
    have h2 : ¬ (b < k) := by omega
    simp [h1, h2]
  rw [hlhs] at hpar
  rcases hvLB with ⟨hv1pos, hv1lt, hv2⟩ | ⟨hv1, hv2pos, hv2lt⟩
  · refine ⟨hv2, ?_, ?_⟩
    · by_contra hle
      have h1 : ¬ (a < v.1) := hle
      have h2 : ¬ (b < v.1) := by omega
      unfold lbParity at hpar
      simp [hv2, h1, h2] at hpar
    · by_contra hge
      have hv_ne : v ≠ (b, 0) := fun heq =>
        hdisj (b, 0) (hW₁_e ▸ List.getElem_mem _) (heq ▸ hW₂_e ▸ List.getElem_mem _)
      have hgt : b < v.1 := by
        by_contra hle'
        have hvb : v.1 = b := by omega
        exact hv_ne (Prod.ext hvb hv2)
      have h1 : a < v.1 := by omega
      unfold lbParity at hpar
      simp only [hv2, h1, hgt, and_self, ↓reduceIte] at hpar
      rw [zmod2_add_self'] at hpar
      exact one_ne_zero hpar
  · exfalso
    unfold lbParity at hpar
    have hv2ne : v.2 ≠ 0 := by omega
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    simp [hv2ne, ha0, hb0] at hpar

/-- **Left-to-bottom monotonicity (Lemma 12.1):** two vertex-disjoint simple grid
paths `W₁` (from `(r₁, 0)` to `(0, c₁)`) and `W₂` (from `(r₂, 0)` to `(0, c₂)`) in
`[0 .. R - 1] × [0 .. C - 1]` with `r₁ < r₂` cannot satisfy `c₂ < c₁`. -/
theorem grid_left_bottom_monotone {R C : ℕ} (hR : 2 ≤ R) (hC : 2 ≤ C)
    {W₁ W₂ : List (ℕ × ℕ)} (hW₁ : IsGridWalk R C W₁) (hW₁_nd : W₁.Nodup)
    (hW₂ : IsGridWalk R C W₂) (hdisj : ∀ x ∈ W₁, x ∉ W₂)
    {r₁ r₂ c₁ c₂ : ℕ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < R)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < C) (hc₂ : 0 < c₂) (hc₂_lt : c₂ < C)
    (hW₁_s : W₁[0]'(List.length_pos_of_ne_nil hW₁.1) = (r₁, 0))
    (hW₁_e : W₁[W₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW₁.1) Nat.one_pos) = (0, c₁))
    (hW₂_s : W₂[0]'(List.length_pos_of_ne_nil hW₂.1) = (r₂, 0))
    (hW₂_e : W₂[W₂.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW₂.1) Nat.one_pos) = (0, c₂)) :
    c₁ ≤ c₂ := by
  by_contra hlt
  have hc₂₁ : c₂ < c₁ := by omega
  have hlen : 2 ≤ W₁.length := by
    by_contra h2
    have h1 : W₁.length = 1 := by have := List.length_pos_of_ne_nil hW₁.1; omega
    have heq : (r₁, 0) = (0, c₁) := hW₁_s.symm.trans (by
      have : W₁.length - 1 = 0 := by omega
      simpa [this] using hW₁_e)
    have := congrArg Prod.fst heq; omega
  have hpar := grid_lb_same_side hR hC hW₁ hW₁_nd hlen hW₂ hdisj hW₁_s hW₁_e hW₂_s hW₂_e
    (Or.inl ⟨hr₁, by omega, rfl⟩) (Or.inr ⟨rfl, hc₁, hc₁_lt⟩)
    (Or.inl ⟨by omega, hr₂, rfl⟩) (Or.inr ⟨rfl, hc₂, hc₂_lt⟩)
  unfold lbParity at hpar
  have hc1ne : c₁ ≠ 0 := by omega
  have hc2ne : c₂ ≠ 0 := by omega
  have hr1ne : r₁ ≠ 0 := by omega
  have hnotc : ¬ (c₁ < c₂) := by omega
  simp [hr₁₂, hc1ne, hc2ne, hr1ne, hnotc] at hpar

/-- **Bottom-cap separation (Lemma 12.1):** a simple grid excursion `W₁` in
`[0 .. R - 1] × [0 .. C - 1]` with both ends `(0, x)` and `(0, y)` (`1 ≤ x < y < C`) on the Bottom
side separates every enclosed bottom vertex `(0, z)` (`x < z < y`) from the entire Left side
`{(r, 0) | 1 ≤ r < R}` and from all outer bottom vertices `(0, z')` (`z' < x` or `y < z'`). -/
theorem grid_bottom_cap_separates {R C : ℕ} (hR : 2 ≤ R) (hC : 2 ≤ C)
    {W₁ W₂ : List (ℕ × ℕ)} (hW₁ : IsGridWalk R C W₁) (hW₁_nd : W₁.Nodup)
    (hW₂ : IsGridWalk R C W₂) (hdisj : ∀ x ∈ W₁, x ∉ W₂)
    {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hy : y < C) (hxz : x < z) (hzy : z < y)
    (hW₁_s : W₁[0]'(List.length_pos_of_ne_nil hW₁.1) = (0, x))
    (hW₁_e : W₁[W₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW₁.1) Nat.one_pos) = (0, y))
    (hW₂_s : W₂[0]'(List.length_pos_of_ne_nil hW₂.1) = (0, z))
    {v : ℕ × ℕ}
    (hW₂_e : W₂[W₂.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW₂.1) Nat.one_pos) = v)
    (hvLB : IsLBVert R C v) :
    v.1 = 0 ∧ x < v.2 ∧ v.2 < y := by
  have hlen : 2 ≤ W₁.length := by
    by_contra hlt
    have h1 : W₁.length = 1 := by have := List.length_pos_of_ne_nil hW₁.1; omega
    have heq : (0, x) = (0, y) := hW₁_s.symm.trans (by
      have : W₁.length - 1 = 0 := by omega
      simpa [this] using hW₁_e)
    have := congrArg Prod.snd heq; omega
  have hpar := grid_lb_same_side hR hC hW₁ hW₁_nd hlen hW₂ hdisj hW₁_s hW₁_e hW₂_s hW₂_e
    (Or.inr ⟨rfl, hx, by omega⟩) (Or.inr ⟨rfl, by omega, hy⟩)
    (Or.inr ⟨rfl, by omega, by omega⟩) hvLB
  have hlhs : lbParity (0, x) (0, y) (0, z) = 1 := by
    unfold lbParity
    have hz0 : z ≠ 0 := by omega
    have h2 : ¬ (y < z) := by omega
    simp [hz0, hxz, h2]
  rw [hlhs] at hpar
  rcases hvLB with ⟨hv1pos, hv1lt, hv2⟩ | ⟨hv1, hv2pos, hv2lt⟩
  · exfalso
    unfold lbParity at hpar
    have hx0 : x ≠ 0 := by omega
    have hy0 : y ≠ 0 := by omega
    simp [hv2, hx0, hy0] at hpar
  · refine ⟨hv1, ?_, ?_⟩
    · by_contra hle
      have h1 : ¬ (x < v.2) := hle
      have h2 : ¬ (y < v.2) := by omega
      have hv2ne : v.2 ≠ 0 := by omega
      unfold lbParity at hpar
      simp [hv2ne, h1, h2] at hpar
    · by_contra hge
      have hv_ne : v ≠ (0, y) := fun heq =>
        hdisj (0, y) (hW₁_e ▸ List.getElem_mem _) (heq ▸ hW₂_e ▸ List.getElem_mem _)
      have hgt : y < v.2 := by
        by_contra hle'
        have hvy : v.2 = y := by omega
        exact hv_ne (Prod.ext hv1 hvy)
      have h1 : x < v.2 := by omega
      have hv2ne : v.2 ≠ 0 := by omega
      unfold lbParity at hpar
      simp only [hv2ne, h1, hgt, and_self, ↓reduceIte] at hpar
      rw [zmod2_add_self'] at hpar
      exact one_ne_zero hpar

end

end MinorDecomp
