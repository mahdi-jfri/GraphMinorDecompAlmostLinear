module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Discrete no-crossing lemma for rectangular grids

This file proves an elementary, self-contained discrete Jordan-separation theorem on the finite
rectangular grid `[0 .. R - 1] × [0 .. C - 1]` with 4-neighbor adjacency:

* `GridAdj u v`: `|u.1 - v.1| + |u.2 - v.2| = 1` on `ℕ × ℕ`.
* `IsGridWalk R C W`: a nonempty list of vertices in `[0 .. R - 1] × [0 .. C - 1]` with consecutive
  4-neighbor steps.
* `grid_no_crossing`: for `R ≥ 2`, there do not exist two vertex-disjoint simple grid paths `W₁`
  (from `(0, c₁)` to `(R - 1, d₁)`) and `W₂` (from `(0, c₂)` to `(R - 1, d₂)`) with `c₁ < c₂` and
  `d₁ > d₂`.
* `grid_disjoint_paths_order`: any `m` pairwise vertex-disjoint grid paths from strictly increasing
  top terminals `(0, c i)` to strictly increasing bottom terminals `(R - 1, d i)` must pair
  `(0, c i)` with `(R - 1, d i)` for every `i : Fin m`.

## Proof idea
For a simple path `W₁` from `(0, c₁)` to `(R - 1, d₁)`, assign to each dual cell `(i, j)`
(`0 ≤ i < R - 1`, `0 ≤ j ≤ C`) the parity `f i j : ZMod 2` of the number of vertical edges of `W₁`
between rows `i` and `i + 1` strictly to the left of column `j` (`col < j`).
By summing vertex degrees of `W₁` modulo `2` over the row prefix `{(i, col) | col < j}`:
* horizontal steps `(i, j) → (i, j + 1)` flip `f` iff `((i, j), (i + 1, j))` is an edge of `W₁`;
* vertical steps `(i - 1, j) → (i, j)` flip `f` iff `((i, j - 1), (i, j))` is an edge of `W₁`.
Hence on every vertex of a disjoint path `W₂`, the induced side value `g` is invariant under every
step of `W₂`, giving `f 0 c₂ = f (R - 2) d₂`. Summing degrees on rows `0` and `R - 1` yields
`f 0 c₂ = 1` (since `c₁ < c₂`) and `f (R - 2) d₂ = 0` (since `d₂ < d₁`), a contradiction.
-/

namespace MinorDecomp

@[expose] public section

/-- 4-neighbor adjacency on `ℕ × ℕ`. -/
def GridAdj (u v : ℕ × ℕ) : Prop :=
  (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2)) ∨
  (u.2 = v.2 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))

/-- A nonempty 4-neighbor walk inside `[0 .. R - 1] × [0 .. C - 1]`. -/
def IsGridWalk (R C : ℕ) (W : List (ℕ × ℕ)) : Prop :=
  W ≠ [] ∧
  (∀ u ∈ W, u.1 < R ∧ u.2 < C) ∧
  ∀ i (hi : i + 1 < W.length), GridAdj (W[i]'(by omega)) (W[i + 1]'hi)

end

/-! ## Edge indicator and degree-sum parity along a simple grid path -/

private theorem gridAdj_symm {u v : ℕ × ℕ} (h : GridAdj u v) : GridAdj v u := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

/-- Undirected edge indicator of a walk `W`: `true` iff `{u, v}` occurs as a consecutive pair of `W`. -/
private def walkHasEdge (W : List (ℕ × ℕ)) (u v : ℕ × ℕ) : Bool :=
  (List.range (W.length - 1)).any fun i =>
    let a := W.getD i (0, 0)
    let b := W.getD (i + 1) (0, 0)
    decide ((a = u ∧ b = v) ∨ (a = v ∧ b = u))

private theorem walkHasEdge_symm (W : List (ℕ × ℕ)) (u v : ℕ × ℕ) :
    walkHasEdge W u v = walkHasEdge W v u := by
  unfold walkHasEdge
  congr 1; funext i
  simp only [decide_eq_decide]
  tauto

private theorem walkHasEdge_eq_true_iff {W : List (ℕ × ℕ)} {u v : ℕ × ℕ} :
    walkHasEdge W u v = true ↔
      ∃ i, ∃ hi : i + 1 < W.length,
        (W[i]'(by omega) = u ∧ W[i + 1]'hi = v) ∨ (W[i]'(by omega) = v ∧ W[i + 1]'hi = u) := by
  unfold walkHasEdge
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

private theorem walkHasEdge_false_of_not_mem_left {W : List (ℕ × ℕ)} {u v : ℕ × ℕ} (hu : u ∉ W) :
    walkHasEdge W u v = false := by
  cases h : walkHasEdge W u v
  · rfl
  · exfalso
    rcases walkHasEdge_eq_true_iff.mp h with ⟨i, hi, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    · exact hu (List.getElem_mem (by omega))
    · exact hu (List.getElem_mem hi)

private theorem walkHasEdge_false_of_not_mem_right {W : List (ℕ × ℕ)} {u v : ℕ × ℕ} (hv : v ∉ W) :
    walkHasEdge W u v = false := by
  rw [walkHasEdge_symm]
  exact walkHasEdge_false_of_not_mem_left hv

/-- Indicator value in `ZMod 2`. -/
private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem b2z_false : b2z false = 0 := rfl

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  have h1 := congrArg (· + y) h
  rw [add_assoc, zmod2_add_self, add_zero, zero_add] at h1
  exact h1

/-- The 4-neighborhood degree parity of vertex `v` in a simple grid path `W` (sum of `b2z (walkHasEdge W v u)`
over the 4 grid neighbors of `v` in `[0 .. R - 1] × [0 .. C - 1]`). -/
private def vertDegZ2 (R C : ℕ) (W : List (ℕ × ℕ)) (v : ℕ × ℕ) : ZMod 2 :=
  (if 0 < v.1 then b2z (walkHasEdge W (v.1 - 1, v.2) v) else 0) +
  (if v.1 + 1 < R then b2z (walkHasEdge W v (v.1 + 1, v.2)) else 0) +
  (if 0 < v.2 then b2z (walkHasEdge W (v.1, v.2 - 1) v) else 0) +
  (if v.2 + 1 < C then b2z (walkHasEdge W v (v.1, v.2 + 1)) else 0)

/-- For a simple grid path `W` of length `≥ 2` in `[0 .. R - 1] × [0 .. C - 1]`, the mod-2 degree
`vertDegZ2 R C W v` is `1` at the two endpoints `W.headD (0, 0)` and `W.getLastD (0, 0)`, and `0`
at every other vertex `v`! -/
private theorem vertDegZ2_eq {R C : ℕ} {W : List (ℕ × ℕ)} (hW : IsGridWalk R C W)
    (hnd : W.Nodup) (h2 : 2 ≤ W.length) (v : ℕ × ℕ) (hvR : v.1 < R) (hvC : v.2 < C) :
    vertDegZ2 R C W v =
      if v = W[0]'(by omega) ∨ v = W[W.length - 1]'(by omega) then 1 else 0 := by
  -- Express `vertDegZ2` as a sum over all `i < W.length - 1` of whether edge `i` touches `v`.
  -- Every incident edge of `W` at `v` is one of the 4 distinct neighbors of `v`!
  let nbrs : List (ℕ × ℕ) :=
    (if 0 < v.1 then [(v.1 - 1, v.2)] else []) ++
    (if v.1 + 1 < R then [(v.1 + 1, v.2)] else []) ++
    (if 0 < v.2 then [(v.1, v.2 - 1)] else []) ++
    (if v.2 + 1 < C then [(v.1, v.2 + 1)] else [])
  have hsum_nbrs : vertDegZ2 R C W v = (nbrs.map fun u => b2z (walkHasEdge W v u)).sum := by
    unfold vertDegZ2 nbrs
    simp only [List.map_append, List.sum_append]
    have h1 : (if 0 < v.1 then [(v.1 - 1, v.2)] else []).map (fun u => b2z (walkHasEdge W v u)) =
        if 0 < v.1 then [b2z (walkHasEdge W (v.1 - 1, v.2) v)] else [] := by
      split_ifs <;> simp [walkHasEdge_symm]
    have h2' : (if v.1 + 1 < R then [(v.1 + 1, v.2)] else []).map (fun u => b2z (walkHasEdge W v u)) =
        if v.1 + 1 < R then [b2z (walkHasEdge W v (v.1 + 1, v.2))] else [] := by
      split_ifs <;> simp
    have h3 : (if 0 < v.2 then [(v.1, v.2 - 1)] else []).map (fun u => b2z (walkHasEdge W v u)) =
        if 0 < v.2 then [b2z (walkHasEdge W (v.1, v.2 - 1) v)] else [] := by
      split_ifs <;> simp [walkHasEdge_symm]
    have h4 : (if v.2 + 1 < C then [(v.1, v.2 + 1)] else []).map (fun u => b2z (walkHasEdge W v u)) =
        if v.2 + 1 < C then [b2z (walkHasEdge W v (v.1, v.2 + 1))] else [] := by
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
          split_ifs at ha hb <;> simp at ha hb <;>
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
  -- Helper: sum of `b2z (walkHasEdge W v u)` over `nbrs` equals `(nbrs.filter (walkHasEdge W v ·)).length` in `ZMod 2`.
  have hsum_card : ∀ L : List (ℕ × ℕ),
      (L.map fun u => b2z (walkHasEdge W v u)).sum = ((L.filter fun u => walkHasEdge W v u).length : ZMod 2) := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases h : walkHasEdge W v a <;> simp [b2z, add_comm]
  rw [hsum_nbrs, hsum_card]
  by_cases hvW : v ∈ W
  · rcases List.mem_iff_getElem.mp hvW with ⟨k, hk, rfl⟩
    -- Identify the exact elements of `nbrs.filter (walkHasEdge W W[k] ·)`!
    have hfilt_iff : ∀ u, u ∈ nbrs.filter (fun u => walkHasEdge W (W[k]'hk) u) ↔
        (∃ h1 : 0 < k, u = W[k - 1]'(by omega)) ∨ (∃ h2' : k + 1 < W.length, u = W[k + 1]'h2') := by
      intro u
      rw [List.mem_filter, hmem_nbrs, walkHasEdge_eq_true_iff]
      constructor
      · rintro ⟨_, i, hi, ⟨h1, rfl⟩ | ⟨rfl, h2'⟩⟩
        · have hik : i = k := (List.Nodup.getElem_inj_iff hnd).mp h1
          subst hik; exact Or.inr ⟨hi, rfl⟩
        · have hik : i + 1 = k := (List.Nodup.getElem_inj_iff hnd).mp h2'
          have hpos : 0 < k := by omega
          left; refine ⟨hpos, ?_⟩; congr 1; omega
      · rintro (⟨hpos, rfl⟩ | ⟨hk1, rfl⟩)
        · have hadj := hW.2.2 (k - 1) (by omega)
          have hge : W[k - 1 + 1]'(by omega) = W[k]'hk := by congr 1; omega
          rw [hge] at hadj
          refine ⟨⟨(hW.2.1 _ (List.getElem_mem _)).1, (hW.2.1 _ (List.getElem_mem _)).2, gridAdj_symm hadj⟩,
            k - 1, by omega, Or.inr ⟨rfl, hge⟩⟩
        · have hadj := hW.2.2 k hk1
          refine ⟨⟨(hW.2.1 _ (List.getElem_mem _)).1, (hW.2.1 _ (List.getElem_mem _)).2, hadj⟩,
            k, hk1, Or.inl ⟨rfl, rfl⟩⟩
    have hfilt_nd : (nbrs.filter (fun u => walkHasEdge W (W[k]'hk) u)).Nodup :=
      hnbrs_nd.filter _
    by_cases hk0 : k = 0
    · subst hk0
      simp only [true_or, ↓reduceIte]
      have hperm : (nbrs.filter (fun u => walkHasEdge W (W[0]'hk) u)).Perm [W[1]'(by omega)] := by
        rw [List.perm_ext_iff_of_nodup hfilt_nd (List.nodup_singleton _)]
        intro u; rw [hfilt_iff]; simp only [List.mem_singleton]
        exact ⟨fun h => Or.elim h (fun ⟨h0, _⟩ => by omega) (fun ⟨_, hu⟩ => hu),
          fun hu => Or.inr ⟨by omega, hu⟩⟩
      rw [hperm.length_eq]; simp
    · by_cases hkl : k = W.length - 1
      · have hcond : W[k]'hk = W[0]'(by omega) ∨ W[k]'hk = W[W.length - 1]'(by omega) :=
          Or.inr (by congr 1)
        simp only [hcond, ↓reduceIte]
        have hperm : (nbrs.filter (fun u => walkHasEdge W (W[k]'hk) u)).Perm [W[k - 1]'(by omega)] := by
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
        have hperm : (nbrs.filter (fun u => walkHasEdge W (W[k]'hk) u)).Perm
            [W[k - 1]'(by omega), W[k + 1]'(by omega)] := by
          rw [List.perm_ext_iff_of_nodup hfilt_nd hnd2]
          intro u; rw [hfilt_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨fun h => by rcases h with ⟨_, hu⟩ | ⟨_, hu⟩; exact Or.inl hu; exact Or.inr hu,
            fun h => by rcases h with hu | hu; exact Or.inl ⟨by omega, hu⟩; exact Or.inr ⟨by omega, hu⟩⟩
        rw [hperm.length_eq]; change ((2 : ℕ) : ZMod 2) = 0; decide
  · have hcond : ¬ (v = W[0]'(by omega) ∨ v = W[W.length - 1]'(by omega)) := by
      rintro (h | h) <;> exact hvW (h ▸ List.getElem_mem _)
    simp only [hcond, ↓reduceIte]
    have hnil : nbrs.filter (fun u => walkHasEdge W v u) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u _
      simp [walkHasEdge_false_of_not_mem_left hvW]
    rw [hnil]; simp

/-- Dual-cell parity function `f i j` (`0 ≤ i < R - 1`, `0 ≤ j ≤ C`): number of vertical edges
`((i, c), (i + 1, c))` of `W` with `c < j`, modulo `2`. -/
private def dualParity (W : List (ℕ × ℕ)) (i j : ℕ) : ZMod 2 :=
  ∑ c ∈ Finset.range j, b2z (walkHasEdge W (i, c) (i + 1, c))

private theorem dualParity_succ (W : List (ℕ × ℕ)) (i j : ℕ) :
    dualParity W i (j + 1) = dualParity W i j + b2z (walkHasEdge W (i, j) (i + 1, j)) := by
  simp [dualParity, Finset.sum_range_succ]

/-- Telescoping sum of horizontal edge indicators along a row prefix `c < j`. -/
private theorem horiz_sum_cancel {C : ℕ} (W : List (ℕ × ℕ)) (r j : ℕ) (hj : j ≤ C) :
    (∑ c ∈ Finset.range j,
      ((if 0 < c then b2z (walkHasEdge W (r, c - 1) (r, c)) else 0) +
       (if c + 1 < C then b2z (walkHasEdge W (r, c) (r, c + 1)) else 0))) =
    if 0 < j ∧ j < C then b2z (walkHasEdge W (r, j - 1) (r, j)) else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hC1 : 1 < C
      · simp [hC1]
      · simp [hC1]
    · by_cases hjC : j + 1 < C
      · have hjlt : j < C := by omega
        have hjpos : 0 < j := by omega
        have hsucc_pos : 0 < j + 1 := Nat.succ_pos j
        simp only [hjpos, hjlt, hjC, hsucc_pos, and_self, ↓reduceIte, Nat.add_sub_cancel]
        rw [← add_assoc, zmod2_add_self, zero_add]
      · have hjlt : j < C := by omega
        have hjpos : 0 < j := by omega
        have hsucc_pos : 0 < j + 1 := Nat.succ_pos j
        simp only [hjpos, hjlt, hjC, hsucc_pos, and_self, and_false, ↓reduceIte, add_zero]
        exact zmod2_add_self _

/-- Row-prefix degree sum identity in `ZMod 2`: for any row `r < R` and prefix length `j ≤ C`,
`∑ c < j, vertDegZ2 R C W (r, c)` equals the sum of vertical edges above (`r > 0`), vertical edges
below (`r + 1 < R`), and the single boundary horizontal edge `((r, j - 1), (r, j))` (when `0 < j < C`). -/
private theorem row_prefix_deg_sum {R C : ℕ} (W : List (ℕ × ℕ)) (r j : ℕ) (hj : j ≤ C) :
    (∑ c ∈ Finset.range j, vertDegZ2 R C W (r, c)) =
      (if 0 < r then dualParity W (r - 1) j else 0) +
      (if r + 1 < R then dualParity W r j else 0) +
      (if 0 < j ∧ j < C then b2z (walkHasEdge W (r, j - 1) (r, j)) else 0) := by
  have hsplit : ∀ c, vertDegZ2 R C W (r, c) =
      (if 0 < r then b2z (walkHasEdge W (r - 1, c) (r, c)) else 0) +
      (if r + 1 < R then b2z (walkHasEdge W (r, c) (r + 1, c)) else 0) +
      ((if 0 < c then b2z (walkHasEdge W (r, c - 1) (r, c)) else 0) +
       (if c + 1 < C then b2z (walkHasEdge W (r, c) (r, c + 1)) else 0)) := fun c => by
    unfold vertDegZ2; dsimp only; rw [add_assoc]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, horiz_sum_cancel W r j hj]
  congr 1; congr 1
  · split_ifs with hr
    · unfold dualParity
      congr 1; funext c
      have : r - 1 + 1 = r := by omega
      rw [this]
    · simp
  · split_ifs with hr
    · rfl
    · simp

public section

/-- **Discrete Grid No-Crossing Theorem**: in `[0 .. R - 1] × [0 .. C - 1]` (`R ≥ 2`), there do not
exist two vertex-disjoint simple grid paths `W₁` (from `(0, c₁)` to `(R - 1, d₁)`) and `W₂` (from
`(0, c₂)` to `(R - 1, d₂)`) with `c₁ < c₂` and `d₁ > d₂`. -/
theorem grid_no_crossing {R C : ℕ} (hR : 2 ≤ R)
    {W₁ W₂ : List (ℕ × ℕ)} (hW₁ : IsGridWalk R C W₁) (hW₁_nd : W₁.Nodup)
    (hW₂ : IsGridWalk R C W₂)
    (hdisj : ∀ u ∈ W₁, u ∉ W₂)
    {c₁ c₂ d₁ d₂ : ℕ}
    (hW₁_start : W₁[0]'(List.length_pos_of_ne_nil hW₁.1) = (0, c₁))
    (hW₁_end : W₁[W₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW₁.1) Nat.one_pos) = (R - 1, d₁))
    (hW₂_start : W₂[0]'(List.length_pos_of_ne_nil hW₂.1) = (0, c₂))
    (hW₂_end : W₂[W₂.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW₂.1) Nat.one_pos) = (R - 1, d₂))
    (hc : c₁ < c₂) (hd : d₂ < d₁) : False := by
  have hW₁_len2 : 2 ≤ W₁.length := by
    by_contra hlt
    have h1 : W₁.length = 1 := by have := List.length_pos_of_ne_nil hW₁.1; omega
    have heq : (0, c₁) = (R - 1, d₁) := hW₁_start.symm.trans (by
      have : W₁.length - 1 = 0 := by omega
      simpa [this] using hW₁_end)
    have := congrArg Prod.fst heq; omega
  have hc₂_lt : c₂ < C := by
    have := (hW₂.2.1 _ (List.getElem_mem (List.length_pos_of_ne_nil hW₂.1))).2
    rwa [hW₂_start] at this
  have hd₂_lt : d₂ < C := by
    have := (hW₂.2.1 _ (List.getElem_mem (Nat.sub_lt (List.length_pos_of_ne_nil hW₂.1) Nat.one_pos))).2
    rwa [hW₂_end] at this
  -- Side value `g u` on vertices `u` of `[0 .. R - 1] × [0 .. C - 1]`.
  let g : ℕ × ℕ → ZMod 2 := fun u =>
    if u.1 + 1 < R then dualParity W₁ u.1 u.2 else dualParity W₁ (R - 2) u.2
  -- Key step 1: `dualParity W₁ (i - 1) j = dualParity W₁ i j` whenever `1 ≤ i < R - 1` and `(i, j) ∉ W₁`.
  have hvert_step : ∀ i j, 0 < i → i + 1 < R → j < C → (i, j) ∉ W₁ →
      dualParity W₁ (i - 1) j = dualParity W₁ i j := by
    intro i j hi0 hiR hjC hnot
    have hsum := row_prefix_deg_sum (R := R) (C := C) W₁ i j (by omega)
    have hdeg0 : ∑ c ∈ Finset.range j, vertDegZ2 R C W₁ (i, c) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc'
      rw [vertDegZ2_eq hW₁ hW₁_nd hW₁_len2 (i, c) (by omega) (by have := Finset.mem_range.mp hc'; omega)]
      have hne : ¬ ((i, c) = W₁[0]'(by omega) ∨ (i, c) = W₁[W₁.length - 1]'(by omega)) := by
        rw [hW₁_start, hW₁_end]; rintro (h | h) <;> have := congrArg Prod.fst h <;> omega
      simp [hne]
    rw [hdeg0] at hsum
    simp only [hi0, hiR, ↓reduceIte] at hsum
    have hhor0 : (if 0 < j ∧ j < C then b2z (walkHasEdge W₁ (i, j - 1) (i, j)) else 0) = 0 := by
      split_ifs
      · rw [walkHasEdge_false_of_not_mem_right hnot]; rfl
      · rfl
    rw [hhor0, add_zero] at hsum
    exact zmod2_eq_of_add_eq_zero hsum.symm
  -- Key step 2: `g u = g v` for every 4-neighbor pair `u, v ∈ [0 .. R - 1] × [0 .. C - 1]` avoiding `W₁`.
  have hg_adj : ∀ u v, u.1 < R → u.2 < C → v.1 < R → v.2 < C →
      u ∉ W₁ → v ∉ W₁ → GridAdj u v → g u = g v := by
    have hstep_r : ∀ r c, r < R → c + 1 < C → (r, c) ∉ W₁ → (r, c + 1) ∉ W₁ →
        g (r, c) = g (r, c + 1) := by
      intro r c hr hc' hu _
      dsimp only [g]
      split_ifs with hr'
      · rw [dualParity_succ, walkHasEdge_false_of_not_mem_left hu, b2z_false, add_zero]
      · have hr_eq : r = R - 1 := by omega
        have hR2 : R - 2 + 1 = r := by omega
        rw [dualParity_succ, hR2, walkHasEdge_false_of_not_mem_right hu, b2z_false, add_zero]
    have hstep_d : ∀ r c, r + 1 < R → c < C → (r, c) ∉ W₁ → (r + 1, c) ∉ W₁ →
        g (r, c) = g (r + 1, c) := by
      intro r c hr hc' _ hv
      dsimp only [g]
      by_cases hr2 : r + 1 + 1 < R
      · simp only [hr, hr2, ↓reduceIte]
        have h := hvert_step (r + 1) c (by omega) hr2 hc' hv
        simpa using h
      · have hr_eq : r = R - 2 := by omega
        simp only [hr, hr2, ↓reduceIte]
        rw [hr_eq]
    intro u v huR huC hvR hvC hu hv hadj
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · have hv_eq : v = (u.1, u.2 + 1) := Prod.ext h1.symm h2.symm
      rw [hv_eq]; exact hstep_r u.1 u.2 huR (by omega) hu (hv_eq ▸ hv)
    · have hu_eq : u = (v.1, v.2 + 1) := Prod.ext h1 h2.symm
      rw [hu_eq]; exact (hstep_r v.1 v.2 hvR (by omega) hv (hu_eq ▸ hu)).symm
    · have hv_eq : v = (u.1 + 1, u.2) := Prod.ext h2.symm h1.symm
      rw [hv_eq]; exact hstep_d u.1 u.2 (by omega) huC hu (hv_eq ▸ hv)
    · have hu_eq : u = (v.1 + 1, v.2) := Prod.ext h2.symm h1
      rw [hu_eq]; exact (hstep_d v.1 v.2 (by omega) hvC hv (hu_eq ▸ hu)).symm
  -- Key step 3: `g` is constant along `W₂`, so `g (0, c₂) = g (R - 1, d₂)`.
  have hg_const : ∀ k (hk : k < W₂.length), g (W₂[0]'(List.length_pos_of_ne_nil hW₂.1)) = g (W₂[k]'hk) := by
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
  have hge_ends : g (0, c₂) = g (R - 1, d₂) := by
    have h := hg_const (W₂.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hW₂.1) Nat.one_pos)
    rwa [hW₂_start, hW₂_end] at h
  -- Evaluate `g (0, c₂) = dualParity W₁ 0 c₂ = 1` from row `0`.
  have htop : g (0, c₂) = 1 := by
    have h0_eq : g (0, c₂) = dualParity W₁ 0 c₂ := by dsimp only [g]; simp [show 0 + 1 < R by omega]
    rw [h0_eq]
    have hsum := row_prefix_deg_sum (R := R) (C := C) W₁ 0 c₂ (by omega)
    have hnot : (0, c₂) ∉ W₁ := fun h => hdisj _ h (hW₂_start ▸ List.getElem_mem _)
    have hhor0 : (if 0 < c₂ ∧ c₂ < C then b2z (walkHasEdge W₁ (0, c₂ - 1) (0, c₂)) else 0) = 0 := by
      split_ifs
      · rw [walkHasEdge_false_of_not_mem_right hnot]; rfl
      · rfl
    simp only [Nat.not_lt_zero, ↓reduceIte, zero_add, show 0 + 1 < R by omega, hhor0, add_zero] at hsum
    rw [← hsum]
    have hdeg_sum : (∑ c ∈ Finset.range c₂, vertDegZ2 R C W₁ (0, c)) =
        ∑ c ∈ Finset.range c₂, if c = c₁ then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro c hc'
      rw [vertDegZ2_eq hW₁ hW₁_nd hW₁_len2 (0, c) (by omega) (by have := Finset.mem_range.mp hc'; omega)]
      rw [hW₁_start, hW₁_end]
      have hne_end : (0, c) ≠ (R - 1, d₁) := fun h => by have := congrArg Prod.fst h; omega
      simp [hne_end]
    rw [hdeg_sum, Finset.sum_ite_eq' (Finset.range c₂) c₁]
    simp [Finset.mem_range.mpr hc]
  -- Evaluate `g (R - 1, d₂) = dualParity W₁ (R - 2) d₂ = 0` from row `R - 1`.
  have hbot : g (R - 1, d₂) = 0 := by
    have h1_eq : g (R - 1, d₂) = dualParity W₁ (R - 2) d₂ := by
      dsimp only [g]; simp [show ¬ (R - 1 + 1 < R) by omega]
    rw [h1_eq]
    have hsum := row_prefix_deg_sum (R := R) (C := C) W₁ (R - 1) d₂ (by omega)
    have hnot : (R - 1, d₂) ∉ W₁ := fun h => hdisj _ h (hW₂_end ▸ List.getElem_mem _)
    have hhor0 : (if 0 < d₂ ∧ d₂ < C then b2z (walkHasEdge W₁ (R - 1, d₂ - 1) (R - 1, d₂)) else 0) = 0 := by
      split_ifs
      · rw [walkHasEdge_false_of_not_mem_right hnot]; rfl
      · rfl
    have hr_pos : 0 < R - 1 := by omega
    have hr_sub : R - 1 - 1 = R - 2 := by omega
    have hr_not : ¬ (R - 1 + 1 < R) := by omega
    simp only [hr_pos, hr_sub, hr_not, ↓reduceIte, add_zero, hhor0] at hsum
    rw [← hsum]
    apply Finset.sum_eq_zero
    intro c hc'
    have hc_lt : c < d₂ := Finset.mem_range.mp hc'
    rw [vertDegZ2_eq hW₁ hW₁_nd hW₁_len2 (R - 1, c) (by omega) (by omega)]
    rw [hW₁_start, hW₁_end]
    have hne1 : (R - 1, c) ≠ (0, c₁) := fun h => by have := congrArg Prod.fst h; omega
    have hne2 : (R - 1, c) ≠ (R - 1, d₁) := fun h => by have := congrArg Prod.snd h; omega
    simp [hne1, hne2]
  rw [htop, hbot] at hge_ends
  exact one_ne_zero hge_ends

/-- Corollary: any `m` pairwise vertex-disjoint simple grid paths in `[0 .. R - 1] × [0 .. C - 1]`
(`R ≥ 2`) matching strictly increasing top terminals `(0, c i)` to strictly increasing bottom
terminals `(R - 1, d (π i))` must use the identity permutation `π = id`. -/
theorem grid_disjoint_paths_order {R C m : ℕ} (hR : 2 ≤ R)
    (c d : Fin m → ℕ) (hc : ∀ i j : Fin m, i < j → c i < c j)
    (hd : ∀ i j : Fin m, i < j → d i < d j)
    (W : Fin m → List (ℕ × ℕ)) (π : Equiv.Perm (Fin m))
    (hW : ∀ i : Fin m, IsGridWalk R C (W i))
    (hW_nd : ∀ i : Fin m, (W i).Nodup)
    (hdisj : ∀ i j : Fin m, i ≠ j → ∀ u ∈ W i, u ∉ W j)
    (hstart : ∀ i : Fin m, (W i)[0]'(List.length_pos_of_ne_nil (hW i).1) = (0, c i))
    (hend : ∀ i : Fin m, (W i)[(W i).length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil (hW i).1) Nat.one_pos) =
      (R - 1, d (π i))) :
    ∀ i : Fin m, π i = i := by
  intro i
  by_contra hne
  classical
  have hex_nat : ∃ k : ℕ, ∃ hk : k < m, π ⟨k, hk⟩ ≠ ⟨k, hk⟩ := ⟨i.1, i.2, hne⟩
  let k0 := Nat.find hex_nat
  have hk0_lt : k0 < m := (Nat.find_spec hex_nat).1
  let a : Fin m := ⟨k0, hk0_lt⟩
  have ha_ne : π a ≠ a := (Nat.find_spec hex_nat).2
  let b : Fin m := π.symm a
  have ha_lt_πa : a < π a := by
    by_contra hle
    have hlt : (π a).1 < k0 := by
      have hne' : (π a).1 ≠ k0 := fun h => ha_ne (Fin.ext h)
      have : ¬ k0 < (π a).1 := hle
      omega
    have hfix : π (π a) = π a := by
      by_contra hne2
      exact Nat.find_min hex_nat hlt ⟨(π a).2, hne2⟩
    exact ha_ne (π.injective hfix)
  have ha_lt_b : a < b := by
    by_contra hle
    have hlt : b.1 < k0 := by
      have hne' : b.1 ≠ k0 := fun h => ha_ne (by
        have hb : b = a := Fin.ext h
        have := congrArg π hb; simpa [b] using this.symm)
      have : ¬ k0 < b.1 := hle
      omega
    have hfix : π b = b := by
      by_contra hne2
      exact Nat.find_min hex_nat hlt ⟨b.2, hne2⟩
    have hba : a = b := by simpa [b] using hfix
    exact ha_ne (by rw [hba]; exact hfix)
  have hπb : π b = a := by simp [b]
  exact grid_no_crossing hR (hW a) (hW_nd a) (hW b) (hdisj a b (ne_of_lt ha_lt_b))
    (hstart a) (hend a) (hstart b) (hend b)
    (hc a b ha_lt_b) (by rw [hπb]; exact hd a (π a) ha_lt_πa)

/-- Loop-erasure: every `IsGridWalk` contains a duplicate-free (`Nodup`) `IsGridWalk` with the same
start and end vertices and a subset of vertices. -/
theorem exists_simple_gridWalk {R C : ℕ} {W : List (ℕ × ℕ)} (hW : IsGridWalk R C W) :
    ∃ W' : List (ℕ × ℕ), ∃ hW' : IsGridWalk R C W', W'.Nodup ∧ (∀ u ∈ W', u ∈ W) ∧
      W'[0]'(List.length_pos_of_ne_nil hW'.1) = W[0]'(List.length_pos_of_ne_nil hW.1) ∧
      W'[W'.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW'.1) Nat.one_pos) =
        W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW.1) Nat.one_pos) := by
  classical
  suffices h : ∀ n, ∀ W₀ : List (ℕ × ℕ), W₀.length = n → ∀ hW₀ : IsGridWalk R C W₀,
      ∃ W' : List (ℕ × ℕ), ∃ hW' : IsGridWalk R C W', W'.Nodup ∧ (∀ u ∈ W', u ∈ W₀) ∧
        W'[0]'(List.length_pos_of_ne_nil hW'.1) = W₀[0]'(List.length_pos_of_ne_nil hW₀.1) ∧
        W'[W'.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW'.1) Nat.one_pos) =
          W₀[W₀.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW₀.1) Nat.one_pos) from
    h W.length W rfl hW
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hlen hW
    by_cases hnd : W.Nodup
    · exact ⟨W, hW, hnd, fun _ hu => hu, rfl, rfl⟩
    · have hdup : ∃ i j : ℕ, ∃ _ : i < j, ∃ hj : j < W.length, W[i]'(by omega) = W[j]'hj := by
        by_contra hall
        push Not at hall
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        apply Fin.ext
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact (hall i j hlt hj heq).elim
        · rfl
        · exact (hall j i hgt hi heq.symm).elim
      rcases hdup with ⟨i, j, hij, hj, heq⟩
      let W₁ : List (ℕ × ℕ) := W.take i ++ W.drop j
      have hW₁_len : W₁.length = i + (W.length - j) := by
        simp [W₁, List.length_take, List.length_drop]; omega
      have hW₁_lt : W₁.length < n := by omega
      have hW₁_pos : 0 < W₁.length := by omega
      have hW₁_get : ∀ k (hk : k < W₁.length),
          W₁[k]'hk = if hk' : k < i then W[k]'(by omega) else W[k - i + j]'(by omega) := by
        intro k hk
        dsimp only [W₁]
        by_cases hk' : k < i
        · simp only [hk', ↓reduceDIte]
          rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
        · simp only [hk', ↓reduceDIte]
          have hti : (W.take i).length = i := by simp [List.length_take]; omega
          rw [List.getElem_append_right (by omega), List.getElem_drop]
          congr 1; omega
      have hW₁_sub : ∀ u ∈ W₁, u ∈ W := by
        intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
      have hW₁_walk : IsGridWalk R C W₁ := by
        refine ⟨List.ne_nil_of_length_pos hW₁_pos, fun u hu => hW.2.1 u (hW₁_sub u hu), fun k hk => ?_⟩
        rw [hW₁_get k (by omega), hW₁_get (k + 1) hk]
        by_cases hk1 : k + 1 < i
        · have hk0 : k < i := by omega
          simp only [hk0, hk1, ↓reduceDIte]
          exact hW.2.2 k (by omega)
        · by_cases hk0 : k < i
          · simp only [hk0, hk1, ↓reduceDIte]
            have hki : k + 1 = i := by omega
            have hge1 : W[k + 1 - i + j]'(by omega) = W[j]'hj := by congr 1; omega
            rw [hge1, ← heq]
            have hge2 : W[i]'(by omega) = W[k + 1]'(by omega) := by congr 1; omega
            rw [hge2]
            exact hW.2.2 k (by omega)
          · simp only [hk0, hk1, ↓reduceDIte]
            have hge : W[k + 1 - i + j]'(by omega) = W[(k - i + j) + 1]'(by omega) := by congr 1; omega
            rw [hge]
            exact hW.2.2 (k - i + j) (by omega)
      have hW₁_start : W₁[0]'hW₁_pos = W[0]'(List.length_pos_of_ne_nil hW.1) := by
        rw [hW₁_get 0 hW₁_pos]
        by_cases hi0 : 0 < i
        · simp [hi0]
        · have hi0' : i = 0 := by omega
          simp only [hi0, ↓reduceDIte]
          have hge : W[0 - i + j]'(by omega) = W[j]'hj := by congr 1; omega
          rw [hge, ← heq]; congr 1
      have hW₁_end : W₁[W₁.length - 1]'(by omega) = W[W.length - 1]'(by omega) := by
        rw [hW₁_get (W₁.length - 1) (by omega)]
        have hnot : ¬ (W₁.length - 1 < i) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; omega
      obtain ⟨W', hW', hW'_nd, hW'_sub, hW'_s, hW'_e⟩ := ih W₁.length hW₁_lt W₁ rfl hW₁_walk
      exact ⟨W', hW', hW'_nd, fun u hu => hW₁_sub u (hW'_sub u hu), hW'_s.trans hW₁_start, hW'_e.trans hW₁_end⟩

/-- Walk version of `grid_disjoint_paths_order` (no `.Nodup` hypothesis needed). -/
theorem grid_disjoint_walks_order {R C m : ℕ} (hR : 2 ≤ R)
    (c d : Fin m → ℕ) (hc : ∀ i j : Fin m, i < j → c i < c j)
    (hd : ∀ i j : Fin m, i < j → d i < d j)
    (W : Fin m → List (ℕ × ℕ)) (π : Equiv.Perm (Fin m))
    (hW : ∀ i : Fin m, IsGridWalk R C (W i))
    (hdisj : ∀ i j : Fin m, i ≠ j → ∀ u ∈ W i, u ∉ W j)
    (hstart : ∀ i : Fin m, (W i)[0]'(List.length_pos_of_ne_nil (hW i).1) = (0, c i))
    (hend : ∀ i : Fin m, (W i)[(W i).length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil (hW i).1) Nat.one_pos) =
      (R - 1, d (π i))) :
    ∀ i : Fin m, π i = i := by
  classical
  have hex : ∀ i : Fin m, ∃ W' : List (ℕ × ℕ), ∃ hW' : IsGridWalk R C W', W'.Nodup ∧ (∀ u ∈ W', u ∈ W i) ∧
      W'[0]'(List.length_pos_of_ne_nil hW'.1) = (0, c i) ∧
      W'[W'.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW'.1) Nat.one_pos) = (R - 1, d (π i)) := fun i => by
    obtain ⟨W', h1, h2, h3, h4, h5⟩ := exists_simple_gridWalk (hW i)
    exact ⟨W', h1, h2, h3, h4.trans (hstart i), h5.trans (hend i)⟩
  choose W' hW' hW'_nd hW'_sub hW'_s hW'_e using hex
  exact grid_disjoint_paths_order hR c d hc hd W' π hW' hW'_nd
    (fun i j hij u hui huj => hdisj i j hij u (hW'_sub i u hui) (hW'_sub j u huj))
    hW'_s hW'_e

end

end MinorDecomp
