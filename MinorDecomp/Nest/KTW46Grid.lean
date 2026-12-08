module

public import MinorDecomp.Nest.PathOps
public import MinorDecomp.Nest.GridNoCross
import MinorDecomp.Bridge.Menger
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Abstract cylindrical grid routing for `[KTW, Lemma 4.6]`

This file isolates the pure graph-theoretic and discrete-grid heart of `[KTW, Lemma 4.6]`
(Claim 10.B, "Rotate specified ends"):

* Elementary grid-walk connectors (`horizWalk`, `vertDownWalk`, `gridWalkAppend`, `lShapeWalk`)
  and `cut_cycle_reachable`.
* `KTW46GridData`: bundles the `4k` cut oriented cycles `C'`, `m ≥ 4k` disjoint radial paths `P`,
  their ordered contact intervals `[lo r c, hi r c]` along each cycle and `[a₀ r c, a₁ r c]` along
  each radial path, the first-cycle arrival index `a₀_0 c`, and the two monotone endpoint selections
  `oldSel, newSel : Fin (2 * k) → Fin m`.
* `KTW46GridData.menger_linkage`: builds the cut subgraph `E_cut = E_rings ∪ E_cols ∪ E_top ∪ E_bot`
  and applies Menger's theorem (`Graph.exists_disjointPaths_of_separator`) to find `2k` pairwise
  vertex-disjoint paths `L` from `xNew` to `yOld` with some permutation `π`.
* `KTW46GridData.perm_eq_id`: embeds every vertex of `V_cut` and every edge of `E_cut` into a
  discrete rectangular grid `[0 .. R_grid - 1] × [0 .. C_grid - 1]` with disjoint edge-interior
  boxes (`boxOwner`) and applies `grid_disjoint_walks_order` (`GridNoCross.lean`) to prove
  `∀ i, π i = i`.
* `KTW46GridData.exists_ordered_linkage`: combines both to return the ordered linkage `L`.
-/

namespace MinorDecomp

/-! ## 1. Elementary grid-walk connectors -/

private def horizWalk (r c₁ c₂ : ℕ) : List (ℕ × ℕ) :=
  if c₁ ≤ c₂ then
    (List.range (c₂ - c₁ + 1)).map fun d => (r, c₁ + d)
  else
    (List.range (c₁ - c₂ + 1)).map fun d => (r, c₁ - d)

private def vertDownWalk (r₁ r₂ c : ℕ) : List (ℕ × ℕ) :=
  (List.range (r₂ - r₁ + 1)).map fun d => (r₁ + d, c)

private theorem horizWalk_ne_nil (r c₁ c₂ : ℕ) : horizWalk r c₁ c₂ ≠ [] := by
  unfold horizWalk; split_ifs <;> simp

private theorem horizWalk_first (r c₁ c₂ : ℕ) :
    (horizWalk r c₁ c₂)[0]'(List.length_pos_of_ne_nil (horizWalk_ne_nil r c₁ c₂)) = (r, c₁) := by
  unfold horizWalk; split_ifs <;> simp

private theorem horizWalk_last (r c₁ c₂ : ℕ) :
    (horizWalk r c₁ c₂)[(horizWalk r c₁ c₂).length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil (horizWalk_ne_nil r c₁ c₂)) Nat.one_pos) = (r, c₂) := by
  unfold horizWalk; split_ifs with h <;> simp <;> omega

private theorem horizWalk_mem_iff (r c₁ c₂ : ℕ) (u : ℕ × ℕ) :
    u ∈ horizWalk r c₁ c₂ ↔
      u.1 = r ∧ (if c₁ ≤ c₂ then c₁ ≤ u.2 ∧ u.2 ≤ c₂ else c₂ ≤ u.2 ∧ u.2 ≤ c₁) := by
  unfold horizWalk
  split_ifs with h
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨d, hd, rfl⟩; exact ⟨rfl, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨u.2 - c₁, by omega, Prod.ext h1.symm (by omega)⟩
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨d, hd, rfl⟩; exact ⟨rfl, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨c₁ - u.2, by omega, Prod.ext h1.symm (by omega)⟩

private theorem horizWalk_isGridWalk {R C : ℕ} (r c₁ c₂ : ℕ) (hr : r < R) (h1 : c₁ < C) (h2 : c₂ < C) :
    IsGridWalk R C (horizWalk r c₁ c₂) := by
  refine ⟨horizWalk_ne_nil r c₁ c₂, fun u hu => ?_, fun i hi => ?_⟩
  · have hm := (horizWalk_mem_iff r c₁ c₂ u).mp hu
    split_ifs at hm <;> omega
  · unfold horizWalk at hi ⊢
    split_ifs at hi ⊢ with h
    · simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      exact Or.inl ⟨rfl, Or.inl (by omega)⟩
    · simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      exact Or.inl ⟨rfl, Or.inr (by omega)⟩

private theorem vertDownWalk_ne_nil (r₁ r₂ c : ℕ) : vertDownWalk r₁ r₂ c ≠ [] := by
  unfold vertDownWalk; simp

private theorem vertDownWalk_first (r₁ r₂ c : ℕ) :
    (vertDownWalk r₁ r₂ c)[0]'(List.length_pos_of_ne_nil (vertDownWalk_ne_nil r₁ r₂ c)) = (r₁, c) := by
  unfold vertDownWalk; simp

private theorem vertDownWalk_last (r₁ r₂ c : ℕ) (h : r₁ ≤ r₂) :
    (vertDownWalk r₁ r₂ c)[(vertDownWalk r₁ r₂ c).length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil (vertDownWalk_ne_nil r₁ r₂ c)) Nat.one_pos) = (r₂, c) := by
  unfold vertDownWalk; simp; omega

private theorem vertDownWalk_mem_iff (r₁ r₂ c : ℕ) (h : r₁ ≤ r₂) (u : ℕ × ℕ) :
    u ∈ vertDownWalk r₁ r₂ c ↔ r₁ ≤ u.1 ∧ u.1 ≤ r₂ ∧ u.2 = c := by
  unfold vertDownWalk
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨by omega, by omega, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨u.1 - r₁, by omega, Prod.ext (by omega) h3.symm⟩

private theorem vertDownWalk_isGridWalk {R C : ℕ} (r₁ r₂ c : ℕ) (h : r₁ ≤ r₂) (hr : r₂ < R) (hc : c < C) :
    IsGridWalk R C (vertDownWalk r₁ r₂ c) := by
  refine ⟨vertDownWalk_ne_nil r₁ r₂ c, fun u hu => ?_, fun i hi => ?_⟩
  · have hm := (vertDownWalk_mem_iff r₁ r₂ c h u).mp hu; omega
  · unfold vertDownWalk at hi ⊢
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact Or.inr ⟨rfl, Or.inl (by omega)⟩

private def gridWalkAppend (W₁ W₂ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  W₁ ++ W₂.tail

private theorem gridWalkAppend_ne_nil {W₁ W₂ : List (ℕ × ℕ)} (h1 : W₁ ≠ []) :
    gridWalkAppend W₁ W₂ ≠ [] := by
  unfold gridWalkAppend; simp [h1]

private theorem gridWalkAppend_first {W₁ W₂ : List (ℕ × ℕ)} (h1 : W₁ ≠ []) :
    (gridWalkAppend W₁ W₂)[0]'(List.length_pos_of_ne_nil (gridWalkAppend_ne_nil h1)) =
      W₁[0]'(List.length_pos_of_ne_nil h1) := by
  unfold gridWalkAppend; rw [List.getElem_append_left (List.length_pos_of_ne_nil h1)]

private theorem gridWalkAppend_last {W₁ W₂ : List (ℕ × ℕ)} (h1 : W₁ ≠ []) (h2 : W₂ ≠ [])
    (hjoin : W₁[W₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h1) Nat.one_pos) =
      W₂[0]'(List.length_pos_of_ne_nil h2)) :
    (gridWalkAppend W₁ W₂)[(gridWalkAppend W₁ W₂).length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil (gridWalkAppend_ne_nil h1)) Nat.one_pos) =
      W₂[W₂.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h2) Nat.one_pos) := by
  unfold gridWalkAppend
  have h1p := List.length_pos_of_ne_nil h1
  have h2p := List.length_pos_of_ne_nil h2
  by_cases ht : W₂.tail.length = 0
  · have ht0 : W₂.tail = [] := List.eq_nil_of_length_eq_zero ht
    have h21 : W₂.length = 1 := by have := List.length_tail (l := W₂); omega
    simp only [ht0, List.append_nil]
    rw [hjoin]; congr 1; omega
  · have ht_len := List.length_tail (l := W₂)
    rw [List.getElem_append_right (by simp [ht_len]; omega)]
    rw [List.getElem_tail]
    congr 1; simp only [List.length_append, List.length_tail]; omega

private theorem gridWalkAppend_mem_iff {W₁ W₂ : List (ℕ × ℕ)} (h1 : W₁ ≠ []) (h2 : W₂ ≠ [])
    (hjoin : W₁[W₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h1) Nat.one_pos) =
      W₂[0]'(List.length_pos_of_ne_nil h2)) (u : ℕ × ℕ) :
    u ∈ gridWalkAppend W₁ W₂ ↔ u ∈ W₁ ∨ u ∈ W₂ := by
  unfold gridWalkAppend
  rw [List.mem_append]
  constructor
  · rintro (h | h); exact Or.inl h; exact Or.inr (List.mem_of_mem_tail h)
  · rintro (h | h)
    · exact Or.inl h
    · cases hW₂ : W₂ with
      | nil => exact (h2 hW₂).elim
      | cons x xs =>
        rw [hW₂] at h
        rcases List.mem_cons.mp h with rfl | hxs
        · left
          have hx : u = W₂[0]'(List.length_pos_of_ne_nil h2) := by simp [hW₂]
          rw [hx, ← hjoin]; exact List.getElem_mem _
        · right; simpa [hW₂] using hxs

private theorem gridWalkAppend_isGridWalk {R C : ℕ} {W₁ W₂ : List (ℕ × ℕ)}
    (h1 : IsGridWalk R C W₁) (h2 : IsGridWalk R C W₂)
    (hjoin : W₁[W₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h1.1) Nat.one_pos) =
      W₂[0]'(List.length_pos_of_ne_nil h2.1)) :
    IsGridWalk R C (gridWalkAppend W₁ W₂) := by
  refine ⟨gridWalkAppend_ne_nil h1.1, fun u hu => ?_, fun i hi => ?_⟩
  · rcases (gridWalkAppend_mem_iff h1.1 h2.1 hjoin u).mp hu with hu1 | hu2
    · exact h1.2.1 u hu1
    · exact h2.2.1 u hu2
  · have hlen : (gridWalkAppend W₁ W₂).length = W₁.length + (W₂.length - 1) := by
      simp [gridWalkAppend]
    have h1p := List.length_pos_of_ne_nil h1.1
    have h2p := List.length_pos_of_ne_nil h2.1
    by_cases hi1 : i + 1 < W₁.length
    · simp only [gridWalkAppend, List.getElem_append_left (by omega : i < W₁.length),
        List.getElem_append_left hi1]
      exact h1.2.2 i hi1
    · by_cases hi_eq : i + 1 = W₁.length
      · simp only [gridWalkAppend, List.getElem_append_left (by omega : i < W₁.length),
          List.getElem_append_right (by omega : W₁.length ≤ i + 1), List.getElem_tail]
        have hg1 : W₁[i]'(by omega) = W₂[0]'h2p := by
          rw [← hjoin]; congr 1; omega
        have hg2 : W₂[i + 1 - W₁.length + 1]'(by omega) = W₂[1]'(by omega) := by
          congr 1; omega
        rw [hg1, hg2]
        exact h2.2.2 0 (by omega)
      · simp only [gridWalkAppend, List.getElem_append_right (by omega : W₁.length ≤ i),
          List.getElem_append_right (by omega : W₁.length ≤ i + 1), List.getElem_tail]
        have hg2 : W₂[i + 1 - W₁.length + 1]'(by omega) = W₂[(i - W₁.length + 1) + 1]'(by omega) := by
          congr 1; omega
        rw [hg2]
        exact h2.2.2 (i - W₁.length + 1) (by omega)

private theorem gridWalk_reverse_isGridWalk {R C : ℕ} {W : List (ℕ × ℕ)} (hW : IsGridWalk R C W) :
    IsGridWalk R C W.reverse := by
  refine ⟨List.reverse_ne_nil_iff.mpr hW.1, fun u hu => hW.2.1 u (List.mem_reverse.mp hu), fun i hi => ?_⟩
  have hi' : i + 1 < W.length := by simpa using hi
  simp only [List.getElem_reverse]
  have hadj := hW.2.2 (W.length - 1 - (i + 1)) (by omega)
  have hge : W[W.length - 1 - (i + 1) + 1]'(by omega) = W[W.length - 1 - i]'(by omega) := by
    congr 1; omega
  rw [hge] at hadj
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private def lShapeWalk (r₁ r₂ c₁ c₂ : ℕ) : List (ℕ × ℕ) :=
  gridWalkAppend (gridWalkAppend (vertDownWalk r₁ (r₂ - 1) c₁) (horizWalk (r₂ - 1) c₁ c₂))
    [(r₂ - 1, c₂), (r₂, c₂)]

private theorem lShapeWalk_ne_nil (r₁ r₂ c₁ c₂ : ℕ) : lShapeWalk r₁ r₂ c₁ c₂ ≠ [] :=
  gridWalkAppend_ne_nil (gridWalkAppend_ne_nil (vertDownWalk_ne_nil _ _ _))

private theorem lShapeWalk_first (r₁ r₂ c₁ c₂ : ℕ) :
    (lShapeWalk r₁ r₂ c₁ c₂)[0]'(List.length_pos_of_ne_nil (lShapeWalk_ne_nil r₁ r₂ c₁ c₂)) =
      (r₁, c₁) := by
  unfold lShapeWalk
  rw [gridWalkAppend_first (gridWalkAppend_ne_nil (vertDownWalk_ne_nil _ _ _)),
      gridWalkAppend_first (vertDownWalk_ne_nil _ _ _), vertDownWalk_first]

private theorem lShapeWalk_last (r₁ r₂ c₁ c₂ : ℕ) (hr : r₁ < r₂) :
    (lShapeWalk r₁ r₂ c₁ c₂)[(lShapeWalk r₁ r₂ c₁ c₂).length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil (lShapeWalk_ne_nil r₁ r₂ c₁ c₂)) Nat.one_pos) = (r₂, c₂) := by
  unfold lShapeWalk
  have h1 : (vertDownWalk r₁ (r₂ - 1) c₁)[(vertDownWalk r₁ (r₂ - 1) c₁).length - 1]'
      (Nat.sub_lt (List.length_pos_of_ne_nil (vertDownWalk_ne_nil _ _ _)) Nat.one_pos) =
      (horizWalk (r₂ - 1) c₁ c₂)[0]'(List.length_pos_of_ne_nil (horizWalk_ne_nil _ _ _)) := by
    rw [vertDownWalk_last _ _ _ (by omega), horizWalk_first]
  have h2 : (gridWalkAppend (vertDownWalk r₁ (r₂ - 1) c₁) (horizWalk (r₂ - 1) c₁ c₂))[
      (gridWalkAppend (vertDownWalk r₁ (r₂ - 1) c₁) (horizWalk (r₂ - 1) c₁ c₂)).length - 1]'
      (Nat.sub_lt (List.length_pos_of_ne_nil (gridWalkAppend_ne_nil (vertDownWalk_ne_nil _ _ _))) Nat.one_pos) =
      ([(r₂ - 1, c₂), (r₂, c₂)] : List (ℕ × ℕ))[0]'(by simp) := by
    rw [gridWalkAppend_last (vertDownWalk_ne_nil _ _ _) (horizWalk_ne_nil _ _ _) h1, horizWalk_last]; rfl
  rw [gridWalkAppend_last (gridWalkAppend_ne_nil (vertDownWalk_ne_nil _ _ _)) (by simp) h2]; simp

private theorem lShapeWalk_isGridWalk {R C : ℕ} (r₁ r₂ c₁ c₂ : ℕ)
    (hr : r₁ < r₂) (hrR : r₂ < R) (hc1 : c₁ < C) (hc2 : c₂ < C) :
    IsGridWalk R C (lShapeWalk r₁ r₂ c₁ c₂) := by
  unfold lShapeWalk
  have hw1 := vertDownWalk_isGridWalk (R := R) (C := C) r₁ (r₂ - 1) c₁ (by omega) (by omega) hc1
  have hw2 := horizWalk_isGridWalk (R := R) (C := C) (r₂ - 1) c₁ c₂ (by omega) hc1 hc2
  have hj1 : (vertDownWalk r₁ (r₂ - 1) c₁)[(vertDownWalk r₁ (r₂ - 1) c₁).length - 1]'
      (Nat.sub_lt (List.length_pos_of_ne_nil hw1.1) Nat.one_pos) =
      (horizWalk (r₂ - 1) c₁ c₂)[0]'(List.length_pos_of_ne_nil hw2.1) := by
    rw [vertDownWalk_last _ _ _ (by omega), horizWalk_first]
  have hw12 := gridWalkAppend_isGridWalk hw1 hw2 hj1
  have hw3 : IsGridWalk R C [(r₂ - 1, c₂), (r₂, c₂)] := by
    refine ⟨by simp, ?_, ?_⟩
    · intro u hu; simp at hu; rcases hu with rfl | rfl <;> exact ⟨by omega, hc2⟩
    · intro i hi; simp at hi; have hi0 : i = 0 := by omega
      subst hi0; exact Or.inr ⟨rfl, Or.inl (by show r₂ - 1 + 1 = r₂; omega)⟩
  have hj2 : (gridWalkAppend (vertDownWalk r₁ (r₂ - 1) c₁) (horizWalk (r₂ - 1) c₁ c₂))[
      (gridWalkAppend (vertDownWalk r₁ (r₂ - 1) c₁) (horizWalk (r₂ - 1) c₁ c₂)).length - 1]'
      (Nat.sub_lt (List.length_pos_of_ne_nil hw12.1) Nat.one_pos) =
      ([(r₂ - 1, c₂), (r₂, c₂)] : List (ℕ × ℕ))[0]'(by simp) := by
    rw [gridWalkAppend_last hw1.1 hw2.1 hj1, horizWalk_last]; rfl
  exact gridWalkAppend_isGridWalk hw12 hw3 hj2

private theorem lShapeWalk_mem_iff (r₁ r₂ c₁ c₂ : ℕ) (hr : r₁ < r₂) (u : ℕ × ℕ) :
    u ∈ lShapeWalk r₁ r₂ c₁ c₂ ↔
      u = (r₁, c₁) ∨ u = (r₂, c₂) ∨
      (r₁ < u.1 ∧ u.1 < r₂ ∧ u.2 = c₁) ∨
      (u.1 = r₂ - 1 ∧ (if c₁ ≤ c₂ then c₁ ≤ u.2 ∧ u.2 ≤ c₂ else c₂ ≤ u.2 ∧ u.2 ≤ c₁)) := by
  unfold lShapeWalk
  have h1 : (vertDownWalk r₁ (r₂ - 1) c₁)[(vertDownWalk r₁ (r₂ - 1) c₁).length - 1]'
      (Nat.sub_lt (List.length_pos_of_ne_nil (vertDownWalk_ne_nil _ _ _)) Nat.one_pos) =
      (horizWalk (r₂ - 1) c₁ c₂)[0]'(List.length_pos_of_ne_nil (horizWalk_ne_nil _ _ _)) := by
    rw [vertDownWalk_last _ _ _ (by omega), horizWalk_first]
  have h2 : (gridWalkAppend (vertDownWalk r₁ (r₂ - 1) c₁) (horizWalk (r₂ - 1) c₁ c₂))[
      (gridWalkAppend (vertDownWalk r₁ (r₂ - 1) c₁) (horizWalk (r₂ - 1) c₁ c₂)).length - 1]'
      (Nat.sub_lt (List.length_pos_of_ne_nil (gridWalkAppend_ne_nil (vertDownWalk_ne_nil _ _ _))) Nat.one_pos) =
      ([(r₂ - 1, c₂), (r₂, c₂)] : List (ℕ × ℕ))[0]'(by simp) := by
    rw [gridWalkAppend_last (vertDownWalk_ne_nil _ _ _) (horizWalk_ne_nil _ _ _) h1, horizWalk_last]; rfl
  rw [gridWalkAppend_mem_iff (gridWalkAppend_ne_nil (vertDownWalk_ne_nil _ _ _)) (by simp) h2,
      gridWalkAppend_mem_iff (vertDownWalk_ne_nil _ _ _) (horizWalk_ne_nil _ _ _) h1,
      vertDownWalk_mem_iff _ _ _ (by omega), horizWalk_mem_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨h1a, h1b, h1c⟩ | h2') | (rfl | rfl))
    · by_cases hu1 : u.1 = r₁
      · exact Or.inl (Prod.ext hu1 h1c)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h1c⟩))
    · exact Or.inr (Or.inr (Or.inr h2'))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, by split_ifs <;> omega⟩))
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | ⟨h1a, h1b, h1c⟩ | h2')
    · exact Or.inl (Or.inl ⟨le_refl _, by omega, rfl⟩)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inl ⟨by omega, by omega, h1c⟩)
    · exact Or.inl (Or.inr h2')

private theorem cut_cycle_reachable {G : Graph} {E_set : Finset (Fin G.m)}
    {C : Cycle} (hC : C.IsCycleIn G) (rot q_cut : ℕ) (hq_cut : q_cut < C.verts.length)
    (hE : ∀ q (hq : q < C.verts.length), q ≠ q_cut →
      let idx := (q + rot) % C.verts.length
      ⟨C.edges[idx]'(hC.2.1.symm ▸ Nat.mod_lt _ hC.1), hC.edge_lt ⟨idx, hC.2.1.symm ▸ Nat.mod_lt _ hC.1⟩⟩ ∈ E_set)
    {Z : Finset ℕ} (hZ : ∀ v ∈ C.verts, v ∉ Z)
    {a b : ℕ} (ha : a ∈ C.verts) (hb : b ∈ C.verts) :
    ∃ w : (G.edgeSubgraph E_set).adj.Walk a b, ∀ v ∈ w.support, v ∉ Z := by
  let L := C.verts.length
  have hL : 0 < L := hC.1
  let Rring := C.verts.rotate rot
  have hR_len : Rring.length = L := List.length_rotate C.verts rot
  let vAt : ℕ → ℕ := fun t => Rring[(q_cut + 1 + t) % L]'(by rw [hR_len]; exact Nat.mod_lt _ hL)
  have hvAt_mem : ∀ t, vAt t ∈ C.verts := fun t => List.mem_rotate.mp (List.getElem_mem _)
  have hstep : ∀ t (ht : t + 1 < L), (G.edgeSubgraph E_set).adj.Adj (vAt t) (vAt (t + 1)) := by
    intro t ht
    let q := (q_cut + 1 + t) % L
    have hq_lt : q < L := Nat.mod_lt _ hL
    have hq_ne : q ≠ q_cut := by
      dsimp only [q]; intro heq
      have h1 : (q_cut + 1 + t) % L = q_cut % L := heq.trans (Nat.mod_eq_of_lt hq_cut).symm
      have h2 : (1 + t) % L = 0 := by
        by_cases hwrap : q_cut + (1 + t) < L
        · have : (q_cut + 1 + t) % L = q_cut + 1 + t := Nat.mod_eq_of_lt (by omega)
          omega
        · have hm : (q_cut + 1 + t) % L = q_cut + 1 + t - L := by
            calc (q_cut + 1 + t) % L = ((q_cut + 1 + t - L) + L) % L := by congr 1; omega
              _ = (q_cut + 1 + t - L) % L := Nat.add_mod_right _ _
              _ = q_cut + 1 + t - L := Nat.mod_eq_of_lt (by omega)
          omega
      rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
    let idx := (q + rot) % L
    have hidx_lt : idx < L := Nat.mod_lt _ hL
    have hidx_e : idx < C.edges.length := hC.2.1.symm ▸ hidx_lt
    have hmem_e := hE q hq_lt hq_ne
    have hJ := hC.edge_joins ⟨idx, hidx_e⟩
    have hv1 : vAt t = C.verts[idx]'hidx_lt := by
      dsimp only [vAt, Rring, idx, q]; rw [List.getElem_rotate]
    have hv2 : vAt (t + 1) = C.verts[(idx + 1) % L]'(Nat.mod_lt _ hL) := by
      dsimp only [vAt, Rring, idx, q, L]
      rw [List.getElem_rotate]; congr 1
      calc ((q_cut + 1 + (t + 1)) % C.verts.length + rot) % C.verts.length
          = (q_cut + 1 + (t + 1) + rot) % C.verts.length := Nat.mod_add_mod _ _ _
        _ = (q_cut + 1 + t + rot + 1) % C.verts.length := by congr 1; omega
        _ = ((q_cut + 1 + t + rot) % C.verts.length + 1) % C.verts.length := (Nat.mod_add_mod _ _ _).symm
        _ = (((q_cut + 1 + t) % C.verts.length + rot) % C.verts.length + 1) % C.verts.length := by
              rw [Nat.mod_add_mod (q_cut + 1 + t) C.verts.length rot]
    have hne : vAt t ≠ vAt (t + 1) := by
      rw [hv1, hv2]; intro heq
      have hidx_eq := (List.Nodup.getElem_inj_iff hC.2.2.1).mp heq
      by_cases hlast : idx + 1 = L
      · rw [hlast, Nat.mod_self] at hidx_eq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hidx_eq; omega
    rw [Graph.edgeSubgraph_adj_iff]
    refine ⟨hne, ⟨C.edges[idx]'hidx_e, hC.edge_lt ⟨idx, hidx_e⟩⟩, hmem_e, ?_⟩
    rw [hv1, hv2]; exact hJ
  have hreach_from0 : ∀ t (ht : t < L), ∃ w : (G.edgeSubgraph E_set).adj.Walk (vAt 0) (vAt t),
      ∀ v ∈ w.support, v ∉ Z := by
    intro t; induction t with
    | zero =>
      intro _; exact ⟨SimpleGraph.Walk.nil, fun v hv => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv; exact hv ▸ hZ _ (hvAt_mem 0)⟩
    | succ t ih =>
      intro ht; obtain ⟨w, hw⟩ := ih (by omega)
      refine ⟨w.concat (hstep t ht), fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with h | rfl
      · exact hw v h
      · exact hZ _ (hvAt_mem (t + 1))
  have hfind : ∀ x ∈ C.verts, ∃ t < L, vAt t = x := by
    intro x hx
    rcases List.mem_iff_getElem.mp (List.mem_rotate.mpr hx) with ⟨q, hq, hqeq⟩
    have hqL : q < L := hR_len ▸ hq
    let t := (q + L - (q_cut + 1) % L) % L
    refine ⟨t, Nat.mod_lt _ hL, ?_⟩
    rw [← hqeq]; dsimp only [vAt]; congr 1; dsimp only [t]
    rw [Nat.add_mod_mod]
    have h1 : (q_cut + 1 + (q + L - (q_cut + 1) % L)) % L =
        ((q_cut + 1) % L + (q + L - (q_cut + 1) % L)) % L := (Nat.mod_add_mod (q_cut + 1) L _).symm
    rw [h1]
    have hm_lt : (q_cut + 1) % L < L := Nat.mod_lt _ hL
    have h2 : (q_cut + 1) % L + (q + L - (q_cut + 1) % L) = q + L := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hqL]
  obtain ⟨ta, hta, rfl⟩ := hfind a ha
  obtain ⟨tb, htb, rfl⟩ := hfind b hb
  obtain ⟨wa, hwa⟩ := hreach_from0 ta hta
  obtain ⟨wb, hwb⟩ := hreach_from0 tb htb
  refine ⟨wa.reverse.append wb, fun v hv => ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
  rcases hv with h | h
  · rw [SimpleGraph.Walk.support_reverse] at h; exact hwa v (List.mem_reverse.mp h)
  · exact hwb v (List.mem_of_mem_tail h)

/-! ## 2. Abstract cylindrical grid data and cut subgraph -/

/-- Pure graph/grid interface for `[KTW, Lemma 4.6]`, independent of renditions and traced maps. -/
public structure KTW46GridData where
  G : Graph
  hG : G.IsValid
  k : ℕ
  hk : 1 ≤ k
  m : ℕ
  hm : 4 * k ≤ m
  C' : Fin (4 * k) → Cycle
  hC'_cyc : ∀ r, (C' r).IsCycleIn G
  hC'_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint {v | v ∈ (C' r₁).verts} {v | v ∈ (C' r₂).verts}
  rot : Fin (4 * k) → ℕ
  lo : Fin (4 * k) → Fin m → ℕ
  hi : Fin (4 * k) → Fin m → ℕ
  hlo0 : ∀ r, lo r ⟨0, by omega⟩ = 0
  hlo_hi : ∀ r c, lo r c ≤ hi r c ∧ hi r c < (C' r).verts.length
  hhi_lt_lo : ∀ r c₁ c₂, c₁ < c₂ → hi r c₁ < lo r c₂
  P : Fin m → Path
  hP_path : ∀ c, (P c).IsPathIn G {v | v < G.n} {e | e < G.m}
  hP_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts}
  a₀ : Fin (4 * k) → Fin m → ℕ
  a₁ : Fin (4 * k) → Fin m → ℕ
  ha01 : ∀ r c, a₀ r c ≤ a₁ r c
  ha1lt : ∀ r c, a₁ r c < (P c).verts.length
  ha0_pos : ∀ r c, 0 < a₀ r c
  haV : ∀ r c (q : Fin (P c).verts.length),
    (P c).verts[q] ∈ (C' r).verts ↔ a₀ r c ≤ q.1 ∧ q.1 ≤ a₁ r c
  haE : ∀ r c (q : Fin (P c).edges.length),
    (P c).edges[q] ∈ (C' r).edges ↔ a₀ r c ≤ q.1 ∧ q.1 < a₁ r c
  hcontact_iff : ∀ r c v, (v ∈ (P c).verts ∧ v ∈ (C' r).verts) ↔
    ∃ q, lo r c ≤ q ∧ q ≤ hi r c ∧ ∃ hq : q < ((C' r).verts.rotate (rot r)).length,
      ((C' r).verts.rotate (rot r))[q]'hq = v
  a₀_0 : Fin m → ℕ
  ha0_0_lt : ∀ c, a₀_0 c < (P c).verts.length
  hrad_ord : ∀ r₁ r₂, r₁ < r₂ → ∀ c, a₁ r₂ c < a₀ r₁ c
  ha1_0_lt_a00 : ∀ c, a₁ ⟨0, by omega⟩ c < a₀_0 c
  oldSel : Fin (2 * k) → Fin m
  newSel : Fin (2 * k) → Fin m
  hnew0 : newSel ⟨0, by omega⟩ = ⟨0, by omega⟩
  hnew_mono : ∀ i j, i < j → newSel i < newSel j
  hold_mono : let d := (oldSel ⟨0, by omega⟩).1
    ∀ i j, i < j → ((oldSel i).1 + m - d) % m < ((oldSel j).1 + m - d) % m

namespace KTW46GridData

section Defs

variable (D : KTW46GridData)

@[expose] public def d : ℕ := (D.oldSel ⟨0, by have := D.hk; omega⟩).1

@[expose] public def Rring (r : Fin (4 * D.k)) : List ℕ := (D.C' r).verts.rotate (D.rot r)

@[expose] public def qCut (r : Fin (4 * D.k)) : ℕ :=
  if 2 * D.k ≤ r.1 then (D.C' r).verts.length - 1
  else (D.lo r ⟨D.d, (D.oldSel ⟨0, by have := D.hk; omega⟩).2⟩ + (D.C' r).verts.length - 1) %
    (D.C' r).verts.length

@[expose] public def isCutCol (c : Fin D.m) : Bool :=
  if D.d ≤ D.m / 2 then decide (c.1 < D.d) else decide (D.d ≤ c.1)

@[expose] public def ringEdge (r : Fin (4 * D.k)) (q : ℕ) : Fin D.G.m :=
  let idx := (q + D.rot r) % (D.C' r).verts.length
  have hidx : idx < (D.C' r).edges.length := (D.hC'_cyc r).2.1.symm ▸ Nat.mod_lt _ (D.hC'_cyc r).1
  ⟨(D.C' r).edges[idx]'hidx, (D.hC'_cyc r).edge_lt ⟨idx, hidx⟩⟩

@[expose] public def radEdge (c : Fin D.m) (q : ℕ) (hq : q < (D.P c).edges.length) : Fin D.G.m :=
  ⟨(D.P c).edges[q]'hq, ((D.hP_path c).2.2.2.2 ⟨q, hq⟩).1⟩

@[expose] public def E_rings : Finset (Fin D.G.m) :=
  Finset.univ.biUnion fun r : Fin (4 * D.k) =>
    ((Finset.range (D.C' r).verts.length).filter fun q => q ≠ D.qCut r).image (D.ringEdge r)

@[expose] public def E_cols : Finset (Fin D.G.m) :=
  Finset.univ.biUnion fun r : Fin (4 * D.k - 1) =>
    Finset.univ.biUnion fun c : Fin D.m =>
      if r.1 = 2 * D.k - 1 ∧ D.isCutCol c = true then ∅
      else
        ((Finset.Ico (D.a₁ ⟨r.1 + 1, by omega⟩ c) (D.a₀ ⟨r.1, by omega⟩ c)).attach).image fun q =>
          D.radEdge c q.1 (by
            have h1 := (Finset.mem_Ico.mp q.2).2
            have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c
            have := (D.hP_path c).2.2.1; omega)

@[expose] public def E_top : Finset (Fin D.G.m) :=
  Finset.univ.biUnion fun i : Fin (2 * D.k) =>
    ((Finset.range (D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i))).attach).image fun q =>
      D.radEdge (D.newSel i) q.1 (by
        have h1 := Finset.mem_range.mp q.2
        have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
        have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
        have := (D.hP_path (D.newSel i)).2.2.1; omega)

@[expose] public def E_bot : Finset (Fin D.G.m) :=
  Finset.univ.biUnion fun i : Fin (2 * D.k) =>
    ((Finset.Ico (D.a₁ ⟨0, by have := D.hk; omega⟩ (D.oldSel i)) (D.a₀_0 (D.oldSel i))).attach).image fun q =>
      D.radEdge (D.oldSel i) q.1 (by
        have h1 := (Finset.mem_Ico.mp q.2).2
        have := D.ha0_0_lt (D.oldSel i); have := (D.hP_path (D.oldSel i)).2.2.1; omega)

@[expose] public def E_cut : Finset (Fin D.G.m) :=
  D.E_rings ∪ D.E_cols ∪ D.E_top ∪ D.E_bot

@[expose] public def xNew (i : Fin (2 * D.k)) : ℕ := (D.P (D.newSel i)).first

@[expose] public def yOld (i : Fin (2 * D.k)) : ℕ :=
  (D.P (D.oldSel i)).verts[D.a₀_0 (D.oldSel i)]'(D.ha0_0_lt (D.oldSel i))

@[expose] public def isRingV (v : ℕ) : Prop := ∃ r : Fin (4 * D.k), v ∈ (D.C' r).verts

@[expose] public def isColV (v : ℕ) : Prop :=
  ∃ (r : Fin (4 * D.k - 1)) (c : Fin D.m) (q : ℕ),
    D.a₁ ⟨r.1 + 1, by omega⟩ c < q ∧ q < D.a₀ ⟨r.1, by omega⟩ c ∧
    ∃ hq : q < (D.P c).verts.length, (D.P c).verts[q]'hq = v

@[expose] public def isTopV (v : ℕ) : Prop :=
  ∃ (i : Fin (2 * D.k)) (q : ℕ),
    q < D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i) ∧
    ∃ hq : q < (D.P (D.newSel i)).verts.length, (D.P (D.newSel i)).verts[q]'hq = v

@[expose] public def isBotV (v : ℕ) : Prop :=
  ∃ (i : Fin (2 * D.k)) (q : ℕ),
    D.a₁ ⟨0, by have := D.hk; omega⟩ (D.oldSel i) < q ∧ q ≤ D.a₀_0 (D.oldSel i) ∧
    ∃ hq : q < (D.P (D.oldSel i)).verts.length, (D.P (D.oldSel i)).verts[q]'hq = v

@[expose] public def V_cut (v : ℕ) : Prop :=
  D.isRingV v ∨ D.isColV v ∨ D.isTopV v ∨ D.isBotV v

end Defs

/-! ## 3. Basic structural properties of `KTW46GridData` -/

section Basic

variable (D : KTW46GridData)

private theorem hm_pos : 0 < D.m := by have := D.hk; have := D.hm; omega
private theorem hk2 : 0 < 2 * D.k := by have := D.hk; omega
private theorem h4k : 0 < 4 * D.k := by have := D.hk; omega
private theorem hd_lt : D.d < D.m := (D.oldSel ⟨0, D.hk2⟩).2

private theorem hnew_inj : Function.Injective D.newSel := fun i j heq => by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (D.hnew_mono i j hlt))
  · rfl
  · exact absurd heq.symm (ne_of_lt (D.hnew_mono j i hgt))

private theorem hold_inj : Function.Injective D.oldSel := fun i j heq => by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := D.hold_mono i j hlt; rw [heq] at this; exact absurd this (lt_irrefl _)
  · rfl
  · have := D.hold_mono j i hgt; rw [heq] at this; exact absurd this (lt_irrefl _)

private theorem hR_len (r : Fin (4 * D.k)) : (D.Rring r).length = (D.C' r).verts.length :=
  List.length_rotate (D.C' r).verts (D.rot r)

private theorem hR_nd (r : Fin (4 * D.k)) : (D.Rring r).Nodup :=
  List.nodup_rotate.mpr (D.hC'_cyc r).2.2.1

private theorem hR_mem_C (r : Fin (4 * D.k)) (v : ℕ) : v ∈ D.Rring r ↔ v ∈ (D.C' r).verts :=
  List.mem_rotate

private theorem hqCut_lt (r : Fin (4 * D.k)) : D.qCut r < (D.C' r).verts.length := by
  dsimp only [qCut]; split_ifs
  · have := (D.hC'_cyc r).1; omega
  · exact Nat.mod_lt _ (D.hC'_cyc r).1

private theorem hringEdge_joins (r : Fin (4 * D.k)) (q : ℕ) (hq : q < (D.C' r).verts.length) :
    Joins (D.G.edge (D.ringEdge r q))
      ((D.Rring r)[q]'(by rw [D.hR_len]; exact hq))
      ((D.Rring r)[(q + 1) % (D.C' r).verts.length]'(by rw [D.hR_len]; exact Nat.mod_lt _ (D.hC'_cyc r).1)) := by
  let idx := (q + D.rot r) % (D.C' r).verts.length
  have hidx_lt : idx < (D.C' r).verts.length := Nat.mod_lt _ (D.hC'_cyc r).1
  have hidx_e : idx < (D.C' r).edges.length := (D.hC'_cyc r).2.1.symm ▸ hidx_lt
  have h1 : (D.Rring r)[q]'(by rw [D.hR_len]; exact hq) = (D.C' r).verts[idx]'hidx_lt := by
    unfold Rring; rw [List.getElem_rotate]
  have h2 : (D.Rring r)[(q + 1) % (D.C' r).verts.length]'(by rw [D.hR_len]; exact Nat.mod_lt _ (D.hC'_cyc r).1) =
      (D.C' r).verts[(idx + 1) % (D.C' r).verts.length]'(Nat.mod_lt _ (D.hC'_cyc r).1) := by
    unfold Rring; dsimp only [idx]; rw [List.getElem_rotate]; congr 1
    calc ((q + 1) % (D.C' r).verts.length + D.rot r) % (D.C' r).verts.length
        = (q + 1 + D.rot r) % (D.C' r).verts.length := Nat.mod_add_mod _ _ _
      _ = (q + D.rot r + 1) % (D.C' r).verts.length := by congr 1; omega
      _ = ((q + D.rot r) % (D.C' r).verts.length + 1) % (D.C' r).verts.length := (Nat.mod_add_mod _ _ _).symm
  rw [h1, h2]; exact (D.hC'_cyc r).edge_joins ⟨idx, hidx_e⟩

private theorem hradEdge_joins (c : Fin D.m) (q : ℕ) (hq : q < (D.P c).edges.length) :
    Joins (D.G.edge (D.radEdge c q hq))
      ((D.P c).verts[q]'(by have := (D.hP_path c).2.2.1; omega))
      ((D.P c).verts[q + 1]'(by have := (D.hP_path c).2.2.1; omega)) := by
  have hEL := (D.hP_path c).2.2.1
  have hJ := ((D.hP_path c).2.2.2.2 ⟨q, hq⟩).2.2
  rw [List.getD_eq_getElem _ _ (by omega : q < (D.P c).verts.length),
      List.getD_eq_getElem _ _ (by omega : q + 1 < (D.P c).verts.length)] at hJ
  exact hJ

private theorem hcontact_edge_in_Erings (r : Fin (4 * D.k)) (c : Fin D.m) (q : ℕ)
    (hq1 : D.a₀ r c ≤ q) (hq2 : q < D.a₁ r c) :
    D.radEdge c q (by have := D.ha1lt r c; have := (D.hP_path c).2.2.1; omega) ∈ D.E_rings := by
  have hEL := (D.hP_path c).2.2.1
  have hq_e : q < (D.P c).edges.length := by have := D.ha1lt r c; omega
  have heC' : (D.P c).edges[q]'hq_e ∈ (D.C' r).edges := (D.haE r c ⟨q, hq_e⟩).mpr ⟨hq1, hq2⟩
  rcases List.mem_iff_getElem.mp heC' with ⟨idx, hidx_e, hidx_eq⟩
  let L := (D.C' r).verts.length
  have hL : 0 < L := (D.hC'_cyc r).1
  have hidx_lt : idx < L := by dsimp only [L]; rw [← (D.hC'_cyc r).2.1]; exact hidx_e
  let pos_q := (idx + L - D.rot r % L) % L
  have hpos_lt : pos_q < L := Nat.mod_lt _ hL
  have hmod_idx : (pos_q + D.rot r) % L = idx := by
    dsimp only [pos_q]; rw [Nat.mod_add_mod]
    have h1 : (idx + L - D.rot r % L + D.rot r) % L = (idx + L - D.rot r % L + D.rot r % L) % L :=
      (Nat.add_mod_mod _ (D.rot r) L).symm
    rw [h1]
    have hm_lt : D.rot r % L < L := Nat.mod_lt _ hL
    have h2 : idx + L - D.rot r % L + D.rot r % L = idx + L := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hidx_lt]
  have hring_eq : D.ringEdge r pos_q = D.radEdge c q hq_e := by
    apply Fin.ext; dsimp only [ringEdge, radEdge]
    have hge : (D.C' r).edges[(pos_q + D.rot r) % L]'((D.hC'_cyc r).2.1.symm ▸ Nat.mod_lt _ hL) =
        (D.C' r).edges[idx]'hidx_e := by congr 1
    rw [hge]; exact hidx_eq
  have hpos_ne_cut : pos_q ≠ D.qCut r := by
    intro hcut
    have hJ1 := D.hradEdge_joins c q hq_e
    have hJ2 := D.hringEdge_joins r pos_q hpos_lt
    rw [hring_eq] at hJ2
    have ha1_lt := D.ha1lt r c
    have hv1_K : (D.P c).verts[q]'(by omega) ∈ (D.P c).verts ∧ (D.P c).verts[q]'(by omega) ∈ (D.C' r).verts :=
      ⟨List.getElem_mem _, (D.haV r c ⟨q, by omega⟩).mpr (show D.a₀ r c ≤ q ∧ q ≤ D.a₁ r c by omega)⟩
    have hv2_K : (D.P c).verts[q + 1]'(by omega) ∈ (D.P c).verts ∧ (D.P c).verts[q + 1]'(by omega) ∈ (D.C' r).verts :=
      ⟨List.getElem_mem _, (D.haV r c ⟨q + 1, by omega⟩).mpr (show D.a₀ r c ≤ q + 1 ∧ q + 1 ≤ D.a₁ r c by omega)⟩
    have hR_in_K : ∀ w, (w = (D.P c).verts[q]'(by omega) ∨ w = (D.P c).verts[q + 1]'(by omega)) →
        w ∈ (D.P c).verts ∧ w ∈ (D.C' r).verts := by
      rintro w (rfl | rfl); exact hv1_K; exact hv2_K
    have hpair : ((D.Rring r)[pos_q]'(by rw [D.hR_len]; exact hpos_lt) = (D.P c).verts[q]'(by omega) ∧
        (D.Rring r)[(pos_q + 1) % L]'(by rw [D.hR_len]; exact Nat.mod_lt _ hL) = (D.P c).verts[q + 1]'(by omega)) ∨
        ((D.Rring r)[pos_q]'(by rw [D.hR_len]; exact hpos_lt) = (D.P c).verts[q + 1]'(by omega) ∧
        (D.Rring r)[(pos_q + 1) % L]'(by rw [D.hR_len]; exact Nat.mod_lt _ hL) = (D.P c).verts[q]'(by omega)) := by
      rcases hJ1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hJ2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact Or.inl ⟨b1.symm.trans a1, b2.symm.trans a2⟩
      · exact Or.inr ⟨b2.symm.trans a2, b1.symm.trans a1⟩
      · exact Or.inr ⟨b1.symm.trans a1, b2.symm.trans a2⟩
      · exact Or.inl ⟨b2.symm.trans a2, b1.symm.trans a1⟩
    have hmem_pos := hR_in_K _ (by rcases hpair with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h)
    have hmem_next := hR_in_K _ (by rcases hpair with ⟨_, h⟩ | ⟨_, h⟩; exact Or.inr h; exact Or.inl h)
    rcases (D.hcontact_iff r c _).mp hmem_pos with ⟨q1, hq1a, hq1b, hq1l, hq1eq⟩
    rcases (D.hcontact_iff r c _).mp hmem_next with ⟨q2, hq2a, hq2b, hq2l, hq2eq⟩
    have heq1 : pos_q = q1 := (List.Nodup.getElem_inj_iff (D.hR_nd r)).mp hq1eq.symm
    have heq2 : (pos_q + 1) % L = q2 := (List.Nodup.getElem_inj_iff (D.hR_nd r)).mp hq2eq.symm
    have h0_lt_1 := D.hhi_lt_lo r ⟨0, D.hm_pos⟩ ⟨1, by have := D.hk; have := D.hm; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have hlo0' := D.hlo0 r
    have hhi0 := D.hlo_hi r ⟨0, D.hm_pos⟩
    have hhi1 := D.hlo_hi r ⟨1, by have := D.hk; have := D.hm; omega⟩
    dsimp only [qCut] at hcut
    split_ifs at hcut with htop
    · have h2_0 : q2 = 0 := by rw [← heq2, hcut, Nat.sub_add_cancel (by omega), Nat.mod_self]
      have h1_last : q1 = L - 1 := by rw [← heq1, hcut]
      have hc0 : c = ⟨0, D.hm_pos⟩ := by
        by_contra hne
        have hne' : c.1 ≠ 0 := fun h => hne (Fin.ext h)
        have := D.hhi_lt_lo r ⟨0, D.hm_pos⟩ c (Fin.mk_lt_mk.mpr (by omega))
        omega
      subst hc0; omega
    · have hlo_d_lt : D.lo r ⟨D.d, D.hd_lt⟩ < L := by have := D.hlo_hi r ⟨D.d, D.hd_lt⟩; omega
      have h2_d : q2 = D.lo r ⟨D.d, D.hd_lt⟩ := by
        rw [← heq2, hcut, Nat.mod_add_mod]
        have hsum : D.lo r ⟨D.d, D.hd_lt⟩ + L - 1 + 1 = D.lo r ⟨D.d, D.hd_lt⟩ + L := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlo_d_lt]
      have hcd : c = ⟨D.d, D.hd_lt⟩ := by
        rcases lt_trichotomy c ⟨D.d, D.hd_lt⟩ with hlt | heq | hgt
        · have := D.hhi_lt_lo r c ⟨D.d, D.hd_lt⟩ hlt; omega
        · exact heq
        · have := D.hhi_lt_lo r ⟨D.d, D.hd_lt⟩ c hgt; have := D.hlo_hi r ⟨D.d, D.hd_lt⟩; omega
      subst hcd
      by_cases hd0 : D.lo r ⟨D.d, D.hd_lt⟩ = 0
      · have h1_last : q1 = L - 1 := by rw [← heq1, hcut, hd0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have hd_is0 : D.d = 0 := by
          by_contra hne
          have := D.hhi_lt_lo r ⟨0, D.hm_pos⟩ ⟨D.d, D.hd_lt⟩ (Fin.mk_lt_mk.mpr (by omega)); omega
        have := D.hhi_lt_lo r ⟨D.d, D.hd_lt⟩ ⟨1, by have := D.hk; have := D.hm; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        omega
      · have h1_prev : q1 = D.lo r ⟨D.d, D.hd_lt⟩ - 1 := by
          rw [← heq1, hcut]
          have hsum : D.lo r ⟨D.d, D.hd_lt⟩ + L - 1 = (D.lo r ⟨D.d, D.hd_lt⟩ - 1) + L := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
  rw [← hring_eq]
  exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image.mpr
    ⟨pos_q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos_lt, hpos_ne_cut⟩, rfl⟩⟩

private theorem hrad_edges_in_Ecut (c : Fin D.m) (r_lo r_hi : Fin (4 * D.k)) (hr : r_lo ≤ r_hi)
    (huncut : (r_lo.1 < 2 * D.k ∧ 2 * D.k ≤ r_hi.1) → D.isCutCol c = false)
    (q : ℕ) (hq1 : D.a₀ r_hi c ≤ q) (hq2 : q < D.a₁ r_lo c) :
    D.radEdge c q (by have := D.ha1lt r_lo c; have := (D.hP_path c).2.2.1; omega) ∈ D.E_cut := by
  classical
  have hex_r : ∃ r : ℕ, ∃ hrl : r < 4 * D.k, r_lo.1 ≤ r ∧ r ≤ r_hi.1 ∧ D.a₀ ⟨r, hrl⟩ c ≤ q :=
    ⟨r_hi.1, r_hi.2, hr, le_refl _, hq1⟩
  let r_min := Nat.find hex_r
  have hr_spec := Nat.find_spec hex_r
  rcases hr_spec with ⟨hr_lt, hr_ge, hr_le, hq_ge⟩
  by_cases hq_in : q < D.a₁ ⟨r_min, hr_lt⟩ c
  · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
    exact D.hcontact_edge_in_Erings ⟨r_min, hr_lt⟩ c q hq_ge hq_in
  · have hr_gt : r_lo.1 < r_min := by
      by_contra hle
      have heq : (⟨r_min, hr_lt⟩ : Fin (4 * D.k)) = r_lo := Fin.ext (show r_min = r_lo.1 by omega)
      rw [heq] at hq_in; omega
    have hq_lt_prev : q < D.a₀ ⟨r_min - 1, by omega⟩ c := by
      by_contra hge
      exact Nat.find_min hex_r (show r_min - 1 < r_min by omega) ⟨by omega, by omega, by omega, by omega⟩
    have hnot_cut : ¬ (r_min - 1 = 2 * D.k - 1 ∧ D.isCutCol c = true) := by
      rintro ⟨heq_gap, hcut⟩
      have hcross : r_lo.1 < 2 * D.k ∧ 2 * D.k ≤ r_hi.1 := by omega
      have := huncut hcross; rw [this] at hcut; exact Bool.false_ne_true hcut
    apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨⟨r_min - 1, by omega⟩, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, ?_⟩⟩
    simp only [hnot_cut, ↓reduceIte, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    have hr1_eq : (⟨r_min - 1 + 1, by omega⟩ : Fin (4 * D.k)) = ⟨r_min, hr_lt⟩ :=
      Fin.ext (show r_min - 1 + 1 = r_min by omega)
    refine ⟨q, Finset.mem_Ico.mpr ⟨by rw [hr1_eq]; omega, hq_lt_prev⟩, rfl⟩

/-! ## 4. Stage A: Menger linkage in `G.edgeSubgraph D.E_cut` -/

private theorem menger_linkage :
    ∃ (L : Fin (2 * D.k) → Path) (π : Equiv.Perm (Fin (2 * D.k))),
      (∀ i, (L i).IsPathIn D.G {v | v < D.G.n} {e | ∃ h : e < D.G.m, ⟨e, h⟩ ∈ D.E_cut}) ∧
      (∀ i j, i ≠ j → Disjoint {v | v ∈ (L i).verts} {v | v ∈ (L j).verts}) ∧
      (∀ i, (L i).first = D.xNew i ∧ (L i).last = D.yOld (π i)) := by
  classical
  let H_graph := D.G.edgeSubgraph D.E_cut
  have hH_valid : H_graph.IsValid := Graph.edgeSubgraph_isValid D.hG D.E_cut
  let X' : Finset ℕ := Finset.univ.image D.xNew
  let Y : Finset ℕ := Finset.univ.image D.yOld
  have hrad_walk : ∀ (c : Fin D.m) (lo_p hi_p : ℕ) (hlo : lo_p ≤ hi_p) (hhi : hi_p < (D.P c).verts.length)
      (hE_in : ∀ q (hq1 : lo_p ≤ q) (hq2 : q < hi_p),
        D.radEdge c q (by have := (D.hP_path c).2.2.1; omega) ∈ D.E_cut)
      {Z : Finset ℕ} (hZ : ∀ q (hq1 : lo_p ≤ q) (hq2 : q ≤ hi_p), (D.P c).verts[q]'(by omega) ∉ Z),
      ∃ w : H_graph.adj.Walk ((D.P c).verts[lo_p]'(by omega)) ((D.P c).verts[hi_p]'hhi),
        ∀ v ∈ w.support, v ∉ Z := by
    intro c lo_p hi_p hlo hhi hE_in Z hZ
    have hsub_path : ((D.P c).subpath lo_p hi_p).IsPathIn D.G {v | v < D.G.n}
        {e | ∃ h : e < D.G.m, ⟨e, h⟩ ∈ D.E_cut} := by
      have hp0 := Path.subpath_isPathIn (D.hP_path c) hlo hhi
      refine ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, fun idx => ?_⟩
      obtain ⟨hlt, _, hJ⟩ := hp0.2.2.2.2 idx
      refine ⟨hlt, ⟨hlt, ?_⟩, hJ⟩
      have hd : idx.1 < hi_p - lo_p := by simpa [Path.subpath_edges_length] using idx.2
      have hEL := (D.hP_path c).2.2.1
      have hge := Path.subpath_edges_getElem (P := D.P c) (lo := lo_p) (hi := hi_p) hd (by omega)
      have heq_f : (⟨((D.P c).subpath lo_p hi_p).edges[idx], hlt⟩ : Fin D.G.m) =
          D.radEdge c (lo_p + idx.1) (by omega) := Fin.ext hge
      rw [heq_f]; exact hE_in (lo_p + idx.1) (by omega) (by omega)
    obtain ⟨w, hw⟩ := path_to_walk_in_edgeSubgraph hsub_path
    refine ⟨w.copy (Path.subpath_first hlo hhi) (Path.subpath_last hlo hhi), fun v hv => ?_⟩
    rw [SimpleGraph.Walk.support_copy, hw] at hv
    rcases (Path.mem_subpath_verts_iff hlo hhi v).mp hv with ⟨q, hq1, hq2, _, rfl⟩
    exact hZ q hq1 hq2
  have hX'_sub : X' ⊆ Finset.range H_graph.n := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    have hp := List.length_pos_of_ne_nil (D.hP_path (D.newSel i)).1
    have hf : (D.P (D.newSel i)).verts[0]'hp = D.xNew i := by
      dsimp only [xNew]; unfold Path.first
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl
    exact Finset.mem_range.mpr ((D.hP_path (D.newSel i)).2.2.2.1 _ (hf ▸ List.getElem_mem hp))
  have hdisj_paths : H_graph.HasDisjointPaths X' Y (2 * D.k) := by
    apply Graph.exists_disjointPaths_of_separator hH_valid hX'_sub
    intro Z hZ
    by_contra hlt_Z
    have hZ_lt : Z.card < 2 * D.k := by omega
    have hex_top : ∃ i : Fin (2 * D.k), ∀ v ∈ (D.P (D.newSel i)).verts, v ∉ Z := by
      by_contra hall; push Not at hall
      choose f hfV hfZ using hall
      have hinj : Function.Injective (fun i : Fin (2 * D.k) => (⟨f i, hfZ i⟩ : Z)) := fun i j heq => by
        by_contra hne
        have hfeq : f i = f j := congrArg Subtype.val heq
        exact Set.disjoint_left.mp (D.hP_disj (D.newSel i) (D.newSel j) (fun h => hne (D.hnew_inj h)))
          (hfV i) (hfeq ▸ hfV j)
      have := Fintype.card_le_of_injective _ hinj; simp at this; omega
    obtain ⟨i_top, hi_top⟩ := hex_top
    have hex_bot : ∃ i : Fin (2 * D.k), ∀ v ∈ (D.P (D.oldSel i)).verts, v ∉ Z := by
      by_contra hall; push Not at hall
      choose f hfV hfZ using hall
      have hinj : Function.Injective (fun i : Fin (2 * D.k) => (⟨f i, hfZ i⟩ : Z)) := fun i j heq => by
        by_contra hne
        have hfeq : f i = f j := congrArg Subtype.val heq
        exact Set.disjoint_left.mp (D.hP_disj (D.oldSel i) (D.oldSel j) (fun h => hne (D.hold_inj h)))
          (hfV i) (hfeq ▸ hfV j)
      have := Fintype.card_le_of_injective _ hinj; simp at this; omega
    obtain ⟨i_bot, hi_bot⟩ := hex_bot
    have hex_rtop : ∃ r : Fin (2 * D.k), ∀ v ∈ (D.C' ⟨2 * D.k + r.1, by omega⟩).verts, v ∉ Z := by
      by_contra hall; push Not at hall
      choose f hfV hfZ using hall
      have hinj : Function.Injective (fun r : Fin (2 * D.k) => (⟨f r, hfZ r⟩ : Z)) := fun r₁ r₂ heq => by
        by_contra hne
        have hfeq : f r₁ = f r₂ := congrArg Subtype.val heq
        have hne_r : (⟨2 * D.k + r₁.1, by omega⟩ : Fin (4 * D.k)) ≠ ⟨2 * D.k + r₂.1, by omega⟩ := fun h =>
          hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        exact Set.disjoint_left.mp (D.hC'_disj _ _ hne_r) (hfV r₁) (hfeq ▸ hfV r₂)
      have := Fintype.card_le_of_injective _ hinj; simp at this; omega
    obtain ⟨r_top0, hr_top0⟩ := hex_rtop
    let r_top : Fin (4 * D.k) := ⟨2 * D.k + r_top0.1, by omega⟩
    have hex_rbot : ∃ r : Fin (2 * D.k), ∀ v ∈ (D.C' ⟨r.1, by omega⟩).verts, v ∉ Z := by
      by_contra hall; push Not at hall
      choose f hfV hfZ using hall
      have hinj : Function.Injective (fun r : Fin (2 * D.k) => (⟨f r, hfZ r⟩ : Z)) := fun r₁ r₂ heq => by
        by_contra hne
        have hfeq : f r₁ = f r₂ := congrArg Subtype.val heq
        have hne_r : (⟨r₁.1, by omega⟩ : Fin (4 * D.k)) ≠ ⟨r₂.1, by omega⟩ := fun h =>
          hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        exact Set.disjoint_left.mp (D.hC'_disj _ _ hne_r) (hfV r₁) (hfeq ▸ hfV r₂)
      have := Fintype.card_le_of_injective _ hinj; simp at this; omega
    obtain ⟨r_bot0, hr_bot0⟩ := hex_rbot
    let r_bot : Fin (4 * D.k) := ⟨r_bot0.1, by omega⟩
    have hex_mid : ∃ c : Fin D.m, D.isCutCol c = false ∧ ∀ v ∈ (D.P c).verts, v ∉ Z := by
      let uncut : Fin (2 * D.k) → Fin D.m := fun j =>
        if hdm : D.d ≤ D.m / 2 then ⟨D.d + j.1, by have := D.hm; omega⟩ else ⟨j.1, by have := D.hm; omega⟩
      have huncut_false : ∀ j : Fin (2 * D.k), D.isCutCol (uncut j) = false := fun j => by
        dsimp only [isCutCol, uncut]; split_ifs with hdm
        · simp [show ¬ (D.d + j.1 < D.d) by omega]
        · simp [show ¬ (D.d ≤ j.1) by have := D.hm; omega]
      have huncut_inj : Function.Injective uncut := fun j₁ j₂ heq => by
        dsimp only [uncut] at heq; split_ifs at heq
        · exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
        · exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
      by_contra hall; push Not at hall
      have hall' : ∀ j : Fin (2 * D.k), ∃ v ∈ (D.P (uncut j)).verts, v ∈ Z := fun j =>
        hall (uncut j) (huncut_false j)
      choose f hfV hfZ using hall'
      have hinj : Function.Injective (fun j : Fin (2 * D.k) => (⟨f j, hfZ j⟩ : Z)) := fun j₁ j₂ heq => by
        by_contra hne
        have hfeq : f j₁ = f j₂ := congrArg Subtype.val heq
        exact Set.disjoint_left.mp (D.hP_disj (uncut j₁) (uncut j₂) (fun h => hne (huncut_inj h)))
          (hfV j₁) (hfeq ▸ hfV j₂)
      have := Fintype.card_le_of_injective _ hinj; simp at this; omega
    obtain ⟨c_mid, hc_mid_uncut, hc_mid_Z⟩ := hex_mid
    have hpos_top := List.length_pos_of_ne_nil (D.hP_path (D.newSel i_top)).1
    have hf_top : (D.P (D.newSel i_top)).verts[0]'hpos_top = D.xNew i_top := by
      dsimp only [xNew]; unfold Path.first
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_top]; rfl
    obtain ⟨w1, hw1⟩ := hrad_walk (D.newSel i_top) 0 (D.a₀ r_top (D.newSel i_top)) (Nat.zero_le _)
      (by have := D.ha01 r_top (D.newSel i_top); have := D.ha1lt r_top (D.newSel i_top); omega)
      (fun q _ hq2 => by
        by_cases htop_stub : q < D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i_top)
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨i_top, Finset.mem_univ _, Finset.mem_image.mpr
            ⟨⟨q, Finset.mem_range.mpr htop_stub⟩, Finset.mem_attach _ _, rfl⟩⟩
        · by_cases hr_last : r_top = ⟨4 * D.k - 1, by have := D.hk; omega⟩
          · rw [hr_last] at hq2; omega
          · have hlt_r : r_top < ⟨4 * D.k - 1, by have := D.hk; omega⟩ := Fin.mk_lt_mk.mpr (by
              have := Fin.val_ne_of_ne hr_last; dsimp only [r_top] at this ⊢; omega)
            have hq_lt_a1 : q < D.a₁ r_top (D.newSel i_top) := by have := D.ha01 r_top (D.newSel i_top); omega
            exact D.hrad_edges_in_Ecut (D.newSel i_top) r_top ⟨4 * D.k - 1, by have := D.hk; omega⟩ (le_of_lt hlt_r)
              (fun h => by dsimp only [r_top] at h; omega) q (by omega) hq_lt_a1)
      (fun q _ _ => hi_top _ (List.getElem_mem _))
    obtain ⟨w2, hw2⟩ := cut_cycle_reachable (D.hC'_cyc r_top) (D.rot r_top) (D.qCut r_top) (D.hqCut_lt r_top)
      (fun q hq hne => show D.ringEdge r_top q ∈ D.E_cut from
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨r_top, Finset.mem_univ _, Finset.mem_image.mpr
            ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hne⟩, rfl⟩⟩))))
      hr_top0
      ((D.haV r_top (D.newSel i_top) ⟨D.a₀ r_top (D.newSel i_top), by
        have := D.ha01 r_top (D.newSel i_top); have := D.ha1lt r_top (D.newSel i_top); omega⟩).mpr
        ⟨le_refl _, D.ha01 _ _⟩)
      ((D.haV r_top c_mid ⟨D.a₀ r_top c_mid, by
        have := D.ha01 r_top c_mid; have := D.ha1lt r_top c_mid; omega⟩).mpr ⟨le_refl _, D.ha01 _ _⟩)
    have hr_bot_lt_top : r_bot < r_top := Fin.mk_lt_mk.mpr (show r_bot.1 < r_top.1 by dsimp only [r_bot, r_top]; omega)
    have hord_mid := D.hrad_ord r_bot r_top hr_bot_lt_top c_mid
    obtain ⟨w3, hw3⟩ := hrad_walk c_mid (D.a₀ r_top c_mid) (D.a₁ r_bot c_mid)
      (by have := D.ha01 r_top c_mid; have := D.ha01 r_bot c_mid; omega) (D.ha1lt r_bot c_mid)
      (fun q hq1 hq2 => D.hrad_edges_in_Ecut c_mid r_bot r_top (le_of_lt hr_bot_lt_top)
        (fun _ => hc_mid_uncut) q hq1 hq2)
      (fun q _ _ => hc_mid_Z _ (List.getElem_mem _))
    obtain ⟨w4, hw4⟩ := cut_cycle_reachable (D.hC'_cyc r_bot) (D.rot r_bot) (D.qCut r_bot) (D.hqCut_lt r_bot)
      (fun q hq hne => show D.ringEdge r_bot q ∈ D.E_cut from
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨r_bot, Finset.mem_univ _, Finset.mem_image.mpr
            ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hne⟩, rfl⟩⟩))))
      hr_bot0
      ((D.haV r_bot c_mid ⟨D.a₁ r_bot c_mid, D.ha1lt r_bot c_mid⟩).mpr ⟨D.ha01 _ _, le_refl _⟩)
      ((D.haV r_bot (D.oldSel i_bot) ⟨D.a₁ r_bot (D.oldSel i_bot), D.ha1lt r_bot (D.oldSel i_bot)⟩).mpr
        ⟨D.ha01 _ _, le_refl _⟩)
    have hle_bot : D.a₁ r_bot (D.oldSel i_bot) ≤ D.a₀_0 (D.oldSel i_bot) := by
      by_cases hr0 : r_bot.1 = 0
      · have hfin : r_bot = ⟨0, D.h4k⟩ := Fin.ext hr0
        rw [hfin]; exact le_of_lt (D.ha1_0_lt_a00 (D.oldSel i_bot))
      · have := D.hrad_ord ⟨0, D.h4k⟩ r_bot (Fin.mk_lt_mk.mpr (show 0 < r_bot.1 by omega)) (D.oldSel i_bot)
        have := D.ha01 ⟨0, D.h4k⟩ (D.oldSel i_bot); have := D.ha1_0_lt_a00 (D.oldSel i_bot); omega
    obtain ⟨w5, hw5⟩ := hrad_walk (D.oldSel i_bot) (D.a₁ r_bot (D.oldSel i_bot)) (D.a₀_0 (D.oldSel i_bot))
      hle_bot (D.ha0_0_lt (D.oldSel i_bot))
      (fun q hq1 hq2 => by
        by_cases hbot_stub : D.a₁ ⟨0, D.h4k⟩ (D.oldSel i_bot) ≤ q
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i_bot, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨⟨q, Finset.mem_Ico.mpr ⟨hbot_stub, hq2⟩⟩, Finset.mem_attach _ _, rfl⟩⟩)
        · exact D.hrad_edges_in_Ecut (D.oldSel i_bot) ⟨0, D.h4k⟩ r_bot (Nat.zero_le _)
            (fun h => by dsimp only [r_bot] at h; omega) q (by have := D.ha01 r_bot (D.oldSel i_bot); omega) (by omega))
      (fun q _ _ => hi_bot _ (List.getElem_mem _))
    let wAll : H_graph.adj.Walk (D.xNew i_top) (D.yOld i_bot) :=
      (w1.copy hf_top rfl).append (w2.append (w3.append (w4.append w5)))
    obtain ⟨v, hv_supp, hv_Z⟩ := (Graph.isSeparator_iff_walk.mp hZ).2
      (D.xNew i_top) (Finset.mem_image.mpr ⟨i_top, Finset.mem_univ _, rfl⟩)
      (D.yOld i_bot) (Finset.mem_image.mpr ⟨i_bot, Finset.mem_univ _, rfl⟩) wAll
    have hmem_app : ∀ {a b c : ℕ} {wa : H_graph.adj.Walk a b} {wb : H_graph.adj.Walk b c} {x : ℕ},
        x ∈ (wa.append wb).support → x ∈ wa.support ∨ x ∈ wb.support := fun hx => by
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_tail h)
    rcases hmem_app hv_supp with h1 | hrest
    · rw [SimpleGraph.Walk.support_copy] at h1; exact hw1 v h1 hv_Z
    · rcases hmem_app hrest with h2 | hrest2
      · exact hw2 v h2 hv_Z
      · rcases hmem_app hrest2 with h3 | hrest3
        · exact hw3 v h3 hv_Z
        · rcases hmem_app hrest3 with h4 | h5
          · exact hw4 v h4 hv_Z
          · exact hw5 v h5 hv_Z
  rcases hdisj_paths with ⟨P_xy, hP_xy_disj⟩
  have hxy_start : ∀ idx : Fin (2 * D.k), ∃ i : Fin (2 * D.k), D.xNew i = (P_xy idx).start := fun idx => by
    rcases Finset.mem_image.mp (P_xy idx).start_mem with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  have hxy_end : ∀ idx : Fin (2 * D.k), ∃ j : Fin (2 * D.k), D.yOld j = (P_xy idx).finish := fun idx => by
    rcases Finset.mem_image.mp (P_xy idx).finish_mem with ⟨j, _, hj⟩; exact ⟨j, hj⟩
  choose startOf hstartOf using hxy_start
  choose endOf hendOf using hxy_end
  have hstartOf_inj : Function.Injective startOf := fun a b heq => by
    by_contra hne
    have hst : (P_xy a).start = (P_xy b).start := (hstartOf a).symm.trans ((congrArg D.xNew heq).trans (hstartOf b))
    have hmem_b : (P_xy a).start ∈ (P_xy b).walk.support := by rw [hst]; exact (P_xy b).walk.start_mem_support
    exact hP_xy_disj a b hne (P_xy a).start (P_xy a).walk.start_mem_support hmem_b
  have hendOf_inj : Function.Injective endOf := fun a b heq => by
    by_contra hne
    have hen : (P_xy a).finish = (P_xy b).finish := (hendOf a).symm.trans ((congrArg D.yOld heq).trans (hendOf b))
    have hmem_b : (P_xy a).finish ∈ (P_xy b).walk.support := by rw [hen]; exact (P_xy b).walk.end_mem_support
    exact hP_xy_disj a b hne (P_xy a).finish (P_xy a).walk.end_mem_support hmem_b
  let eStart : Fin (2 * D.k) ≃ Fin (2 * D.k) := Equiv.ofBijective startOf (Finite.injective_iff_bijective.mp hstartOf_inj)
  let eEnd : Fin (2 * D.k) ≃ Fin (2 * D.k) := Equiv.ofBijective endOf (Finite.injective_iff_bijective.mp hendOf_inj)
  let π : Equiv.Perm (Fin (2 * D.k)) := eStart.symm.trans eEnd
  have hL_build : ∀ i : Fin (2 * D.k), ∃ L : Path,
      L.IsPathIn D.G {v | v < D.G.n} {e | ∃ h : e < D.G.m, ⟨e, h⟩ ∈ D.E_cut} ∧
      L.verts = (P_xy (eStart.symm i)).walk.support ∧
      L.first = D.xNew i ∧ L.last = D.yOld (π i) := fun i => by
    let idx := eStart.symm i
    have hu_lt : (P_xy idx).start < D.G.n := Finset.mem_range.mp (hX'_sub (P_xy idx).start_mem)
    obtain ⟨L, hL_p, hL_v, hL_f, hL_l⟩ := walk_to_path_in_edgeSubgraph D.hG hu_lt (P_xy idx).walk (P_xy idx).isPath
    have hf_eq : (P_xy idx).start = D.xNew i := (hstartOf idx).symm.trans (congrArg D.xNew (eStart.apply_symm_apply i))
    have hl_eq : (P_xy idx).finish = D.yOld (π i) := (hendOf idx).symm
    exact ⟨L, hL_p, hL_v, hL_f.trans hf_eq, hL_l.trans hl_eq⟩
  choose L hL_path hL_verts hL_first hL_last using hL_build
  refine ⟨L, π, hL_path, fun i j hij => ?_, fun i => ⟨hL_first i, hL_last i⟩⟩
  rw [Set.disjoint_left]; intro v hvi hvj
  rw [hL_verts i] at hvi; rw [hL_verts j] at hvj
  exact hP_xy_disj _ _ (fun h => hij (eStart.symm.injective h)) v hvi hvj

end Basic

/-! ## 5. Stage B: Grid embedding, exclusive interior boxes, and `π = id` -/

section GridEmbed

variable (D : KTW46GridData)

private def B : ℕ :=
  4 + (List.finRange (4 * D.k)).foldl (fun acc r => max acc (D.C' r).verts.length) 0 +
    (List.finRange D.m).foldl (fun acc c => max acc (D.P c).verts.length) 0

private def xTop (c : Fin D.m) : ℕ := if D.d ≤ D.m / 2 then c.1 else c.1 + D.m
private def xBot (c : Fin D.m) : ℕ := if D.d ≤ c.1 then c.1 else c.1 + D.m
private def xCoord (r : Fin (4 * D.k)) (c : Fin D.m) : ℕ :=
  if 2 * D.k ≤ r.1 then D.xTop c else D.xBot c

private def ringRow (r : Fin (4 * D.k)) : ℕ := (4 * D.k - 1 - r.1) * D.B + D.B
private def R_grid : ℕ := (4 * D.k + 1) * D.B + 2
private def C_grid : ℕ := (2 * D.m) * D.B + 2

private theorem hB_pos : 0 < D.B := by dsimp only [B]; omega

private theorem hB_ring (r : Fin (4 * D.k)) : (D.C' r).verts.length + 2 < D.B := by
  have hfold : ∀ (ls : List (Fin (4 * D.k))) (init : ℕ),
      init ≤ ls.foldl (fun acc x => max acc (D.C' x).verts.length) init ∧
      ∀ x ∈ ls, (D.C' x).verts.length ≤ ls.foldl (fun acc x => max acc (D.C' x).verts.length) init := by
    intro ls; induction ls with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by simp at h⟩
    | cons a as ih =>
      intro init; have h1 := ih (max init (D.C' a).verts.length)
      refine ⟨le_trans (le_max_left _ _) h1.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right _ _) h1.1
      · exact h1.2 x hx'
  have := (hfold (List.finRange (4 * D.k)) 0).2 r (List.mem_finRange r)
  dsimp only [B]; omega

private theorem hB_rad (c : Fin D.m) : (D.P c).verts.length + 2 < D.B := by
  have hfold : ∀ (ls : List (Fin D.m)) (init : ℕ),
      init ≤ ls.foldl (fun acc x => max acc (D.P x).verts.length) init ∧
      ∀ x ∈ ls, (D.P x).verts.length ≤ ls.foldl (fun acc x => max acc (D.P x).verts.length) init := by
    intro ls; induction ls with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by simp at h⟩
    | cons a as ih =>
      intro init; have h1 := ih (max init (D.P a).verts.length)
      refine ⟨le_trans (le_max_left _ _) h1.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right _ _) h1.1
      · exact h1.2 x hx'
  have := (hfold (List.finRange D.m) 0).2 c (List.mem_finRange c)
  dsimp only [B]; omega

private theorem hxTop_lt (c : Fin D.m) : D.xTop c < 2 * D.m := by
  dsimp only [xTop]; split_ifs <;> have := c.2 <;> omega

private theorem hxBot_lt (c : Fin D.m) : D.xBot c < 2 * D.m := by
  dsimp only [xBot]; split_ifs <;> have := c.2 <;> omega

private theorem hxCoord_lt (r : Fin (4 * D.k)) (c : Fin D.m) : D.xCoord r c < 2 * D.m := by
  dsimp only [xCoord]; split_ifs; exact D.hxTop_lt c; exact D.hxBot_lt c

private theorem hxTop_inj : Function.Injective D.xTop := fun c₁ c₂ h => by
  dsimp only [xTop] at h; split_ifs at h <;> exact Fin.ext (by omega)

private theorem hxBot_inj : Function.Injective D.xBot := fun c₁ c₂ h => by
  dsimp only [xBot] at h; split_ifs at h <;> (have := c₁.2; have := c₂.2; exact Fin.ext (by omega))

private theorem hxCoord_inj (r : Fin (4 * D.k)) : Function.Injective (D.xCoord r) := fun c₁ c₂ h => by
  dsimp only [xCoord] at h; split_ifs at h; exact D.hxTop_inj h; exact D.hxBot_inj h

private theorem hxCoord_uncut (c : Fin D.m) (h : D.isCutCol c = false) : D.xTop c = D.xBot c := by
  dsimp only [isCutCol] at h; dsimp only [xTop, xBot]; split_ifs at h ⊢ <;> simp_all <;> omega

private theorem hringRow_lt (r : Fin (4 * D.k)) : D.ringRow r + D.B < D.R_grid := by
  dsimp only [ringRow, R_grid]
  have h1 : (4 * D.k - 1 - r.1) * D.B + D.B + D.B = (4 * D.k - r.1 + 1) * D.B := by
    calc (4 * D.k - 1 - r.1) * D.B + D.B + D.B
        = (4 * D.k - 1 - r.1 + 1 + 1) * D.B := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      _ = (4 * D.k - r.1 + 1) * D.B := by congr 1; omega
  have h2 : (4 * D.k - r.1 + 1) * D.B ≤ (4 * D.k + 1) * D.B := Nat.mul_le_mul_right D.B (by omega)
  omega

private theorem hringRow_step (r : Fin (4 * D.k - 1)) :
    D.ringRow ⟨r.1 + 1, by omega⟩ + D.B = D.ringRow ⟨r.1, by omega⟩ := by
  dsimp only [ringRow]
  calc (4 * D.k - 1 - (r.1 + 1)) * D.B + D.B + D.B
      = ((4 * D.k - 1 - (r.1 + 1)) + 1) * D.B + D.B := by rw [Nat.add_mul, Nat.one_mul]
    _ = (4 * D.k - 1 - r.1) * D.B + D.B := by congr 2; omega

private theorem hringRow_eq_mul (r : Fin (4 * D.k)) : D.ringRow r = (4 * D.k - r.1) * D.B := by
  dsimp only [ringRow]
  calc (4 * D.k - 1 - r.1) * D.B + D.B
      = (4 * D.k - 1 - r.1 + 1) * D.B := by rw [Nat.add_mul, Nat.one_mul]
    _ = (4 * D.k - r.1) * D.B := by congr 1; omega

private theorem hdiv_mod (a b : ℕ) (hb : b < D.B) : (a * D.B + b) / D.B = a ∧ (a * D.B + b) % D.B = b := by
  rw [Nat.mul_comm a D.B, Nat.mul_add_div D.hB_pos, Nat.div_eq_of_lt hb, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

private theorem hring_col_of (r : Fin (4 * D.k)) (q : ℕ) :
    ∃ c : Fin D.m, D.lo r c ≤ q ∧ ∀ c' : Fin D.m, c < c' → q < D.lo r c' := by
  classical
  have hex : ∃ n : ℕ, n < D.m ∧ ∀ c : Fin D.m, n < c.1 → q < D.lo r c :=
    ⟨D.m - 1, by have := D.hm_pos; omega, fun c hc => by have := c.2; omega⟩
  let c0 := Nat.find hex
  have hc0_lt : c0 < D.m := (Nat.find_spec hex).1
  have hc0_ub : ∀ c' : Fin D.m, (⟨c0, hc0_lt⟩ : Fin D.m) < c' → q < D.lo r c' :=
    fun c' hc' => (Nat.find_spec hex).2 c' hc'
  have hc0_lb : D.lo r ⟨c0, hc0_lt⟩ ≤ q := by
    by_cases hz : c0 = 0
    · have hfin : (⟨c0, hc0_lt⟩ : Fin D.m) = ⟨0, D.hm_pos⟩ := Fin.ext hz
      rw [hfin, D.hlo0 r]; exact Nat.zero_le _
    · by_contra hgt
      apply Nat.find_min hex (show c0 - 1 < c0 by omega)
      refine ⟨by omega, fun c' hc' => ?_⟩
      by_cases heq : c'.1 = c0
      · have hfin : c' = ⟨c0, hc0_lt⟩ := Fin.ext heq; rw [hfin]; omega
      · exact hc0_ub c' (Fin.mk_lt_mk.mpr (by omega))
  exact ⟨⟨c0, hc0_lt⟩, hc0_lb, hc0_ub⟩

private noncomputable def ringCol (r : Fin (4 * D.k)) (q : ℕ) : Fin D.m :=
  (D.hring_col_of r q).choose

private theorem hringCol_lo (r : Fin (4 * D.k)) (q : ℕ) : D.lo r (D.ringCol r q) ≤ q :=
  (D.hring_col_of r q).choose_spec.1

private theorem hringCol_ub (r : Fin (4 * D.k)) (q : ℕ) (c' : Fin D.m) (h : D.ringCol r q < c') :
    q < D.lo r c' := (D.hring_col_of r q).choose_spec.2 c' h

private theorem hringCol_contact (r : Fin (4 * D.k)) (c : Fin D.m) (q : ℕ)
    (h1 : D.lo r c ≤ q) (h2 : q ≤ D.hi r c) : D.ringCol r q = c := by
  rcases lt_trichotomy (D.ringCol r q) c with hlt | heq | hgt
  · have := D.hringCol_ub r q c hlt; omega
  · exact heq
  · have := D.hhi_lt_lo r c (D.ringCol r q) hgt; have := D.hringCol_lo r q; omega

private theorem hrad_ring_idx (r : Fin (4 * D.k)) (c : Fin D.m) (q : ℕ)
    (hq1 : D.a₀ r c ≤ q) (hq2 : q ≤ D.a₁ r c) :
    ∃ p_idx : ℕ, D.lo r c ≤ p_idx ∧ p_idx ≤ D.hi r c ∧ ∃ hp : p_idx < (D.Rring r).length,
      (D.Rring r)[p_idx]'hp = (D.P c).verts[q]'(by have := D.ha1lt r c; omega) := by
  have hlt : q < (D.P c).verts.length := by have := D.ha1lt r c; omega
  exact (D.hcontact_iff r c _).mp ⟨List.getElem_mem hlt, (D.haV r c ⟨q, hlt⟩).mpr ⟨hq1, hq2⟩⟩

private noncomputable def contactOffset (r : Fin (4 * D.k)) (c : Fin D.m) (q : ℕ)
    (h1 : D.a₀ r c ≤ q) (h2 : q ≤ D.a₁ r c) : ℕ :=
  (D.hrad_ring_idx r c q h1 h2).choose - D.lo r c

private theorem hcontactOffset_lt (r : Fin (4 * D.k)) (c : Fin D.m) (q : ℕ)
    (h1 : D.a₀ r c ≤ q) (h2 : q ≤ D.a₁ r c) : D.contactOffset r c q h1 h2 < D.B := by
  dsimp only [contactOffset]
  have := (D.hrad_ring_idx r c q h1 h2).choose_spec.2.1
  have := D.hlo_hi r c; have := D.hB_ring r; omega

-- Mutual disjointness of the 4 vertex classes `isRingV`, `isColV`, `isTopV`, `isBotV`.
private theorem hcol_not_ring (v : ℕ) : D.isColV v → ¬ D.isRingV v := by
  rintro ⟨r, c, q, hq1, hq2, hql, rfl⟩ ⟨r', hr'⟩
  have hq_in := (D.haV r' c ⟨q, hql⟩).mp hr'; dsimp only at hq_in
  rcases lt_trichotomy r' ⟨r.1, by omega⟩ with hlt | heq | hgt
  · have := D.hrad_ord r' ⟨r.1, by omega⟩ hlt c; have := D.ha01 ⟨r.1, by omega⟩ c; omega
  · rw [heq] at hq_in; omega
  · by_cases hadj : r'.1 = r.1 + 1
    · have hfin : r' = ⟨r.1 + 1, by omega⟩ := Fin.ext hadj
      rw [hfin] at hq_in; omega
    · have hgt' : r.1 < r'.1 := hgt
      have := D.hrad_ord ⟨r.1 + 1, by omega⟩ r' (Fin.mk_lt_mk.mpr (show r.1 + 1 < r'.1 by omega)) c
      have := D.ha01 ⟨r.1 + 1, by omega⟩ c; omega

private theorem htop_not_ring (v : ℕ) : D.isTopV v → ¬ D.isRingV v := by
  rintro ⟨i, q, hq, hql, rfl⟩ ⟨r', hr'⟩
  have hq_in := (D.haV r' (D.newSel i) ⟨q, hql⟩).mp hr'; dsimp only at hq_in
  by_cases hlast : r'.1 = 4 * D.k - 1
  · have hfin : r' = ⟨4 * D.k - 1, by have := D.hk; omega⟩ := Fin.ext hlast
    rw [hfin] at hq_in; omega
  · have := D.hrad_ord r' ⟨4 * D.k - 1, by have := D.hk; omega⟩ (Fin.mk_lt_mk.mpr (by omega)) (D.newSel i)
    have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega

private theorem hbot_not_ring (v : ℕ) : D.isBotV v → ¬ D.isRingV v := by
  rintro ⟨i, q, hq1, _, hql, rfl⟩ ⟨r', hr'⟩
  have hq_in := (D.haV r' (D.oldSel i) ⟨q, hql⟩).mp hr'; dsimp only at hq_in
  by_cases h0 : r'.1 = 0
  · have hfin : r' = ⟨0, D.h4k⟩ := Fin.ext h0; rw [hfin] at hq_in; omega
  · have := D.hrad_ord ⟨0, D.h4k⟩ r' (Fin.mk_lt_mk.mpr (by omega)) (D.oldSel i)
    have := D.ha01 ⟨0, D.h4k⟩ (D.oldSel i); omega

private theorem htop_not_col (v : ℕ) : D.isTopV v → ¬ D.isColV v := by
  rintro ⟨i, q1, hq1, hql1, rfl⟩ ⟨r, c, q2, hq2a, _, hql2, heq⟩
  have hc_eq : c = D.newSel i := by
    by_contra hne
    exact Set.disjoint_left.mp (D.hP_disj c (D.newSel i) hne) (List.getElem_mem hql2) (heq ▸ List.getElem_mem hql1)
  subst hc_eq
  have hq_eq : q2 = q1 := (List.Nodup.getElem_inj_iff (D.hP_path (D.newSel i)).2.1).mp heq
  subst hq_eq
  by_cases hr_last : r.1 + 1 = 4 * D.k - 1
  · have hfin : (⟨r.1 + 1, by omega⟩ : Fin (4 * D.k)) = ⟨4 * D.k - 1, by have := D.hk; omega⟩ := Fin.ext hr_last
    rw [hfin] at hq2a; have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega
  · have := D.hrad_ord ⟨r.1 + 1, by omega⟩ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (Fin.mk_lt_mk.mpr (by omega)) (D.newSel i)
    have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha01 ⟨r.1 + 1, by omega⟩ (D.newSel i); omega

private theorem hbot_not_col (v : ℕ) : D.isBotV v → ¬ D.isColV v := by
  rintro ⟨i, q1, hq1a, _, hql1, rfl⟩ ⟨r, c, q2, _, hq2b, hql2, heq⟩
  have hc_eq : c = D.oldSel i := by
    by_contra hne
    exact Set.disjoint_left.mp (D.hP_disj c (D.oldSel i) hne) (List.getElem_mem hql2) (heq ▸ List.getElem_mem hql1)
  subst hc_eq
  have hq_eq : q2 = q1 := (List.Nodup.getElem_inj_iff (D.hP_path (D.oldSel i)).2.1).mp heq
  subst hq_eq
  by_cases hr0 : r.1 = 0
  · have hfin : (⟨r.1, by omega⟩ : Fin (4 * D.k)) = ⟨0, D.h4k⟩ := Fin.ext hr0
    rw [hfin] at hq2b; have := D.ha01 ⟨0, D.h4k⟩ (D.oldSel i); omega
  · have := D.hrad_ord ⟨0, D.h4k⟩ ⟨r.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) (D.oldSel i)
    have := D.ha01 ⟨0, D.h4k⟩ (D.oldSel i); have := D.ha01 ⟨r.1, by omega⟩ (D.oldSel i); omega

private theorem htop_not_bot (v : ℕ) : D.isTopV v → ¬ D.isBotV v := by
  rintro ⟨i, q1, hq1, hql1, rfl⟩ ⟨j, q2, hq2a, _, hql2, heq⟩
  have hc_eq : D.oldSel j = D.newSel i := by
    by_contra hne
    exact Set.disjoint_left.mp (D.hP_disj (D.oldSel j) (D.newSel i) hne) (List.getElem_mem hql2) (heq ▸ List.getElem_mem hql1)
  have hget_eq : ∀ {c₁ c₂ : Fin D.m} {q₁ q₂ : ℕ} {h1 : q₁ < (D.P c₁).verts.length}
      {h2 : q₂ < (D.P c₂).verts.length}, c₁ = c₂ → (D.P c₁).verts[q₁]'h1 = (D.P c₂).verts[q₂]'h2 → q₁ = q₂ := by
    rintro c _ q₁ q₂ h1 h2 rfl h; exact (List.Nodup.getElem_inj_iff (D.hP_path c).2.1).mp h
  have hq_eq : q2 = q1 := hget_eq hc_eq heq
  have hord := D.hrad_ord ⟨0, D.h4k⟩ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (Fin.mk_lt_mk.mpr (by have := D.hk; omega)) (D.newSel i)
  have ha01_0' := D.ha01 ⟨0, D.h4k⟩ (D.newSel i)
  have ha01_t' := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
  rw [hc_eq] at hq2a; omega

private noncomputable def posRing (r : Fin (4 * D.k)) (q : ℕ) : ℕ × ℕ :=
  (D.ringRow r, D.xCoord r (D.ringCol r q) * D.B + (q - D.lo r (D.ringCol r q)))

private noncomputable def posCol (r : Fin (4 * D.k - 1)) (c : Fin D.m) (q : ℕ) : ℕ × ℕ :=
  (D.ringRow ⟨r.1 + 1, by omega⟩ + (q - D.a₁ ⟨r.1 + 1, by omega⟩ c),
   D.xCoord ⟨r.1 + 1, by omega⟩ c * D.B + D.contactOffset ⟨r.1 + 1, by omega⟩ c (D.a₁ ⟨r.1 + 1, by omega⟩ c) (D.ha01 _ _) (le_refl _))

private def posTop (i : Fin (2 * D.k)) (q : ℕ) : ℕ × ℕ := (q, D.xTop (D.newSel i) * D.B)

private noncomputable def posBot (i : Fin (2 * D.k)) (q : ℕ) : ℕ × ℕ :=
  if q < D.a₀_0 (D.oldSel i) then
    (D.ringRow ⟨0, D.h4k⟩ + (q - D.a₁ ⟨0, D.h4k⟩ (D.oldSel i)),
     D.xBot (D.oldSel i) * D.B + D.contactOffset ⟨0, D.h4k⟩ (D.oldSel i) (D.a₁ ⟨0, D.h4k⟩ (D.oldSel i)) (D.ha01 _ _) (le_refl _))
  else (D.R_grid - 1, D.xBot (D.oldSel i) * D.B)

private noncomputable def pos (v : ℕ) : ℕ × ℕ := by
  classical
  exact
    if h1 : D.isRingV v then
      D.posRing h1.choose ((D.Rring h1.choose).idxOf v)
    else if h2 : D.isColV v then
      D.posCol h2.choose h2.choose_spec.choose h2.choose_spec.choose_spec.choose
    else if h3 : D.isTopV v then
      D.posTop h3.choose h3.choose_spec.choose
    else if h4 : D.isBotV v then
      D.posBot h4.choose h4.choose_spec.choose
    else (0, 0)

private theorem hpos_ring (r : Fin (4 * D.k)) (q : ℕ) (hq : q < (D.C' r).verts.length) :
    D.pos ((D.Rring r)[q]'(by rw [D.hR_len]; exact hq)) = D.posRing r q := by
  classical
  have h1 : D.isRingV ((D.Rring r)[q]'(by rw [D.hR_len]; exact hq)) :=
    ⟨r, (D.hR_mem_C r _).mp (List.getElem_mem _)⟩
  unfold pos; simp only [h1, ↓reduceDIte]
  have hr_eq : h1.choose = r := by
    by_contra hne
    exact Set.disjoint_left.mp (D.hC'_disj _ _ hne) h1.choose_spec ((D.hR_mem_C r _).mp (List.getElem_mem _))
  have hq_eq : (D.Rring h1.choose).idxOf ((D.Rring r)[q]'(by rw [D.hR_len]; exact hq)) = q := by
    rw [hr_eq]; exact List.Nodup.idxOf_getElem (D.hR_nd r) q (by rw [D.hR_len]; exact hq)
  exact congrArg₂ D.posRing hr_eq hq_eq

private theorem hpos_contact (r : Fin (4 * D.k)) (c : Fin D.m) (q : ℕ)
    (h1 : D.a₀ r c ≤ q) (h2 : q ≤ D.a₁ r c) :
    D.pos ((D.P c).verts[q]'(by have := D.ha1lt r c; omega)) =
      (D.ringRow r, D.xCoord r c * D.B + D.contactOffset r c q h1 h2) := by
  have hspec := (D.hrad_ring_idx r c q h1 h2).choose_spec
  let p_idx := (D.hrad_ring_idx r c q h1 h2).choose
  have hp_lt : p_idx < (D.C' r).verts.length := by have := hspec.2.1; have := D.hlo_hi r c; omega
  have hveq : (D.P c).verts[q]'(by have := D.ha1lt r c; omega) = (D.Rring r)[p_idx]'(by rw [D.hR_len]; exact hp_lt) :=
    hspec.2.2.2.symm
  rw [hveq, D.hpos_ring r p_idx hp_lt]
  dsimp only [posRing, contactOffset]
  rw [D.hringCol_contact r c p_idx hspec.1 hspec.2.1]

private theorem hrad_getElem_inj {c₁ c₂ : Fin D.m} {q₁ q₂ : ℕ}
    {h1 : q₁ < (D.P c₁).verts.length} {h2 : q₂ < (D.P c₂).verts.length}
    (hc : c₁ = c₂) (heq : (D.P c₁).verts[q₁]'h1 = (D.P c₂).verts[q₂]'h2) : q₁ = q₂ := by
  subst hc; exact (List.Nodup.getElem_inj_iff (D.hP_path c₁).2.1).mp heq

private theorem hpos_col (r : Fin (4 * D.k - 1)) (c : Fin D.m) (q : ℕ)
    (hq1 : D.a₁ ⟨r.1 + 1, by omega⟩ c < q) (hq2 : q < D.a₀ ⟨r.1, by omega⟩ c) :
    D.pos ((D.P c).verts[q]'(by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega)) =
      D.posCol r c q := by
  classical
  have hql : q < (D.P c).verts.length := by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega
  have h2 : D.isColV ((D.P c).verts[q]'hql) := ⟨r, c, q, hq1, hq2, hql, rfl⟩
  have hn1 := D.hcol_not_ring _ h2
  unfold pos; simp only [hn1, h2, ↓reduceDIte]
  rcases h2.choose_spec.choose_spec.choose_spec with ⟨h1a, h1b, h1l, h1eq⟩
  have hc_eq : h2.choose_spec.choose = c := by
    by_contra hne
    exact Set.disjoint_left.mp (D.hP_disj _ c hne) (List.getElem_mem h1l) (h1eq.symm ▸ List.getElem_mem hql)
  have hq_eq : h2.choose_spec.choose_spec.choose = q := D.hrad_getElem_inj hc_eq h1eq
  have hsubst : ∀ {c₁ c₂ q₁ q₂}, c₁ = c₂ → q₁ = q₂ →
      D.a₁ ⟨h2.choose.1 + 1, by omega⟩ c₁ < q₁ → q₁ < D.a₀ ⟨h2.choose.1, by omega⟩ c₁ →
      D.a₁ ⟨h2.choose.1 + 1, by omega⟩ c₂ < q₂ ∧ q₂ < D.a₀ ⟨h2.choose.1, by omega⟩ c₂ := by
    rintro _ _ _ _ rfl rfl ha hb; exact ⟨ha, hb⟩
  obtain ⟨h1a', h1b'⟩ := hsubst hc_eq hq_eq h1a h1b
  have hr_eq : h2.choose = r := by
    rcases lt_trichotomy h2.choose r with hlt | heq | hgt
    · by_cases hadj : r.1 = h2.choose.1 + 1
      · have hfin : (⟨h2.choose.1 + 1, by omega⟩ : Fin (4 * D.k)) = ⟨r.1, by omega⟩ := Fin.ext hadj.symm
        have := D.ha01 ⟨r.1, by omega⟩ c; rw [hfin] at h1a'; omega
      · have := D.hrad_ord ⟨h2.choose.1 + 1, by omega⟩ ⟨r.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) c
        have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha01 ⟨h2.choose.1 + 1, by omega⟩ c; omega
    · exact heq
    · by_cases hadj : h2.choose.1 = r.1 + 1
      · have hfin : (⟨r.1 + 1, by omega⟩ : Fin (4 * D.k)) = ⟨h2.choose.1, by omega⟩ := Fin.ext hadj.symm
        have := D.ha01 ⟨h2.choose.1, by omega⟩ c; rw [hfin] at hq1; omega
      · have := D.hrad_ord ⟨r.1 + 1, by omega⟩ ⟨h2.choose.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) c
        have := D.ha01 ⟨r.1 + 1, by omega⟩ c; have := D.ha01 ⟨h2.choose.1, by omega⟩ c; omega
  have hcongr : ∀ {r₁ r₂ c₁ c₂ q₁ q₂}, r₁ = r₂ → c₁ = c₂ → q₁ = q₂ → D.posCol r₁ c₁ q₁ = D.posCol r₂ c₂ q₂ := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  exact hcongr hr_eq hc_eq hq_eq

private theorem hpos_top (i : Fin (2 * D.k)) (q : ℕ)
    (hq : q < D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)) :
    D.pos ((D.P (D.newSel i)).verts[q]'(by
      have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
      have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega)) = D.posTop i q := by
  classical
  have hql : q < (D.P (D.newSel i)).verts.length := by
    have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
    have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega
  have h3 : D.isTopV ((D.P (D.newSel i)).verts[q]'hql) := ⟨i, q, hq, hql, rfl⟩
  have hn1 := D.htop_not_ring _ h3
  have hn2 := D.htop_not_col _ h3
  unfold pos; simp only [hn1, hn2, h3, ↓reduceDIte]
  rcases h3.choose_spec.choose_spec with ⟨_, h3l, h3eq⟩
  have hi_eq : h3.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (D.hP_disj (D.newSel h3.choose) (D.newSel i) (fun h => hne (D.hnew_inj h)))
      (List.getElem_mem h3l) (h3eq.symm ▸ List.getElem_mem hql)
  have hq_eq : h3.choose_spec.choose = q := D.hrad_getElem_inj (congrArg D.newSel hi_eq) h3eq
  exact congrArg₂ D.posTop hi_eq hq_eq

private theorem hpos_bot (i : Fin (2 * D.k)) (q : ℕ)
    (hq1 : D.a₁ ⟨0, D.h4k⟩ (D.oldSel i) < q) (hq2 : q ≤ D.a₀_0 (D.oldSel i)) :
    D.pos ((D.P (D.oldSel i)).verts[q]'(by have := D.ha0_0_lt (D.oldSel i); omega)) = D.posBot i q := by
  classical
  have hql : q < (D.P (D.oldSel i)).verts.length := by have := D.ha0_0_lt (D.oldSel i); omega
  have h4 : D.isBotV ((D.P (D.oldSel i)).verts[q]'hql) := ⟨i, q, hq1, hq2, hql, rfl⟩
  have hn1 := D.hbot_not_ring _ h4
  have hn2 := D.hbot_not_col _ h4
  have hn3 : ¬ D.isTopV ((D.P (D.oldSel i)).verts[q]'hql) := fun ht => D.htop_not_bot _ ht h4
  unfold pos; simp only [hn1, hn2, hn3, h4, ↓reduceDIte]
  rcases h4.choose_spec.choose_spec with ⟨_, _, h4l, h4eq⟩
  have hi_eq : h4.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (D.hP_disj (D.oldSel h4.choose) (D.oldSel i) (fun h => hne (D.hold_inj h)))
      (List.getElem_mem h4l) (h4eq.symm ▸ List.getElem_mem hql)
  have hq_eq : h4.choose_spec.choose = q := D.hrad_getElem_inj (congrArg D.oldSel hi_eq) h4eq
  exact congrArg₂ D.posBot hi_eq hq_eq

private theorem hpos_xNew (i : Fin (2 * D.k)) : D.pos (D.xNew i) = (0, D.xTop (D.newSel i) * D.B) := by
  have hpos_i := List.length_pos_of_ne_nil (D.hP_path (D.newSel i)).1
  have hf : D.xNew i = (D.P (D.newSel i)).verts[0]'hpos_i := by
    dsimp only [xNew]; unfold Path.first
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_i]; rfl
  rw [hf, D.hpos_top i 0 (D.ha0_pos ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i))]; rfl

private theorem hpos_yOld (i : Fin (2 * D.k)) : D.pos (D.yOld i) = (D.R_grid - 1, D.xBot (D.oldSel i) * D.B) := by
  dsimp only [yOld]
  rw [D.hpos_bot i (D.a₀_0 (D.oldSel i)) (D.ha1_0_lt_a00 (D.oldSel i)) (le_refl _)]
  simp [posBot]

private theorem hpos_bound (v : ℕ) : (D.pos v).1 < D.R_grid ∧ (D.pos v).2 < D.C_grid := by
  classical
  unfold pos; split_ifs with h1 h2 h3 h4
  · dsimp only [posRing]
    have hrr := D.hringRow_lt h1.choose
    have hqlt : (D.Rring h1.choose).idxOf v < (D.C' h1.choose).verts.length :=
      D.hR_len h1.choose ▸ List.idxOf_lt_length_iff.mpr ((D.hR_mem_C h1.choose v).mpr h1.choose_spec)
    have hxc := D.hxCoord_lt h1.choose (D.ringCol h1.choose ((D.Rring h1.choose).idxOf v))
    have hbr := D.hB_ring h1.choose
    have hmul : (D.xCoord h1.choose (D.ringCol h1.choose ((D.Rring h1.choose).idxOf v)) + 1) * D.B ≤ (2 * D.m) * D.B :=
      Nat.mul_le_mul_right D.B (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [C_grid]; exact ⟨by omega, by omega⟩
  · dsimp only [posCol]
    have hstep := D.hringRow_step h2.choose
    have hr0 := D.hringRow_lt ⟨h2.choose.1, by omega⟩
    have hxc := D.hxCoord_lt ⟨h2.choose.1 + 1, by omega⟩ h2.choose_spec.choose
    have hbd := D.hB_rad h2.choose_spec.choose
    have hspec := h2.choose_spec.choose_spec.choose_spec
    have hco := D.hcontactOffset_lt ⟨h2.choose.1 + 1, by omega⟩ h2.choose_spec.choose _ (D.ha01 _ _) (le_refl _)
    have := D.ha01 ⟨h2.choose.1, by omega⟩ h2.choose_spec.choose
    have := D.ha1lt ⟨h2.choose.1, by omega⟩ h2.choose_spec.choose
    have hmul : (D.xCoord ⟨h2.choose.1 + 1, by omega⟩ h2.choose_spec.choose + 1) * D.B ≤ (2 * D.m) * D.B :=
      Nat.mul_le_mul_right D.B (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [C_grid]; exact ⟨by omega, by omega⟩
  · dsimp only [posTop]
    have hspec := h3.choose_spec.choose_spec
    have hbd := D.hB_rad (D.newSel h3.choose)
    have hxt := D.hxTop_lt (D.newSel h3.choose)
    have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel h3.choose)
    have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel h3.choose)
    have hmul : (D.xTop (D.newSel h3.choose) + 1) * D.B ≤ (2 * D.m) * D.B := Nat.mul_le_mul_right D.B (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have h1' : D.B ≤ (4 * D.k + 1) * D.B := Nat.le_mul_of_pos_left D.B (by have := D.hk; omega)
    dsimp only [R_grid, C_grid]; exact ⟨by omega, by omega⟩
  · dsimp only [posBot]
    have hxb := D.hxBot_lt (D.oldSel h4.choose)
    have hmul : (D.xBot (D.oldSel h4.choose) + 1) * D.B ≤ (2 * D.m) * D.B := Nat.mul_le_mul_right D.B (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    split_ifs with hlt
    · have hrr := D.hringRow_lt ⟨0, D.h4k⟩
      have hbd := D.hB_rad (D.oldSel h4.choose)
      have hspec := h4.choose_spec.choose_spec
      have := D.ha0_0_lt (D.oldSel h4.choose)
      have hco := D.hcontactOffset_lt ⟨0, D.h4k⟩ (D.oldSel h4.choose) _ (D.ha01 _ _) (le_refl _)
      dsimp only [C_grid]; exact ⟨by omega, by omega⟩
    · dsimp only [R_grid, C_grid]; exact ⟨by omega, by omega⟩
  · dsimp only [R_grid, C_grid]; exact ⟨by omega, by omega⟩

private theorem hrow_ring (r : Fin (4 * D.k)) (q : ℕ) :
    (D.posRing r q).1 / D.B = 4 * D.k - r.1 ∧ (D.posRing r q).1 % D.B = 0 := by
  dsimp only [posRing]; rw [D.hringRow_eq_mul r]
  simpa only [Nat.add_zero] using D.hdiv_mod (4 * D.k - r.1) 0 D.hB_pos

private theorem hrow_col (r : Fin (4 * D.k - 1)) (c : Fin D.m) (q : ℕ)
    (hq1 : D.a₁ ⟨r.1 + 1, by omega⟩ c < q) (hq2 : q < D.a₀ ⟨r.1, by omega⟩ c) :
    (D.posCol r c q).1 / D.B = 4 * D.k - 1 - r.1 ∧
    (D.posCol r c q).1 % D.B = q - D.a₁ ⟨r.1 + 1, by omega⟩ c := by
  dsimp only [posCol]
  rw [D.hringRow_eq_mul ⟨r.1 + 1, by omega⟩]
  have hsub : 4 * D.k - (r.1 + 1) = 4 * D.k - 1 - r.1 := by omega
  rw [hsub]
  have hbd := D.hB_rad c; have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c
  exact D.hdiv_mod (4 * D.k - 1 - r.1) _ (by omega)

private theorem hrow_top (i : Fin (2 * D.k)) (q : ℕ)
    (hq : q < D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)) :
    (D.posTop i q).1 / D.B = 0 ∧ (D.posTop i q).1 % D.B = q := by
  dsimp only [posTop]
  have hbd := D.hB_rad (D.newSel i)
  have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
  have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
  simpa using D.hdiv_mod 0 q (by omega)

private theorem hrow_bot (i : Fin (2 * D.k)) (q : ℕ)
    (hq1 : D.a₁ ⟨0, D.h4k⟩ (D.oldSel i) < q) (hq2 : q ≤ D.a₀_0 (D.oldSel i)) :
    if q < D.a₀_0 (D.oldSel i) then
      (D.posBot i q).1 / D.B = 4 * D.k ∧ (D.posBot i q).1 % D.B = q - D.a₁ ⟨0, D.h4k⟩ (D.oldSel i)
    else (D.posBot i q).1 / D.B = 4 * D.k + 1 ∧ (D.posBot i q).1 % D.B = 1 := by
  dsimp only [posBot, R_grid]
  split_ifs with hlt
  · rw [D.hringRow_eq_mul ⟨0, D.h4k⟩, Nat.sub_zero]
    have hbd := D.hB_rad (D.oldSel i); have := D.ha0_0_lt (D.oldSel i)
    exact D.hdiv_mod (4 * D.k) _ (by omega)
  · have h1 : (4 * D.k + 1) * D.B + 2 - 1 = (4 * D.k + 1) * D.B + 1 := by omega
    rw [h1]; exact D.hdiv_mod (4 * D.k + 1) 1 (by dsimp only [B]; omega)

private theorem hpos_inj (u v : ℕ) (hu : D.V_cut u) (hv : D.V_cut v) (hpeq : D.pos u = D.pos v) :
    u = v := by
  have hdiv_eq : (D.pos u).1 / D.B = (D.pos v).1 / D.B := congrArg (fun p => p.1 / D.B) hpeq
  have hmod_eq : (D.pos u).1 % D.B = (D.pos v).1 % D.B := congrArg (fun p => p.1 % D.B) hpeq
  have hcdiv_eq : (D.pos u).2 / D.B = (D.pos v).2 / D.B := congrArg (fun p => p.2 / D.B) hpeq
  have hcmod_eq : (D.pos u).2 % D.B = (D.pos v).2 % D.B := congrArg (fun p => p.2 % D.B) hpeq
  rcases hu with ⟨ru, hru⟩ | ⟨ru, cu, qu, hqu1, hqu2, hqul, rfl⟩ | ⟨iu, qu, hqu, hqul, rfl⟩ | ⟨iu, qu, hqu1, hqu2, hqul, rfl⟩
  · rcases List.mem_iff_getElem.mp ((D.hR_mem_C ru u).mpr hru) with ⟨qu, hqu, rfl⟩
    have hquL : qu < (D.C' ru).verts.length := D.hR_len ru ▸ hqu
    rw [D.hpos_ring ru qu hquL] at hdiv_eq hmod_eq hcdiv_eq hcmod_eq
    have hru_dm := D.hrow_ring ru qu
    rcases hv with ⟨rv, hrv⟩ | ⟨rv, cv, qv, hqv1, hqv2, hqvl, rfl⟩ | ⟨iv, qv, hqv, hqvl, rfl⟩ | ⟨iv, qv, hqv1, hqv2, hqvl, rfl⟩
    · rcases List.mem_iff_getElem.mp ((D.hR_mem_C rv v).mpr hrv) with ⟨qv, hqv, rfl⟩
      have hqvL : qv < (D.C' rv).verts.length := D.hR_len rv ▸ hqv
      rw [D.hpos_ring rv qv hqvL] at hdiv_eq hcdiv_eq hcmod_eq
      have hrv_dm := D.hrow_ring rv qv
      have hreq : ru = rv := Fin.ext (by omega)
      subst hreq
      have hcu_dm := D.hdiv_mod (D.xCoord ru (D.ringCol ru qu)) (qu - D.lo ru (D.ringCol ru qu)) (by have := D.hB_ring ru; omega)
      have hcv_dm := D.hdiv_mod (D.xCoord ru (D.ringCol ru qv)) (qv - D.lo ru (D.ringCol ru qv)) (by have := D.hB_ring ru; omega)
      dsimp only [posRing] at hcdiv_eq hcmod_eq
      have hcol_eq : D.ringCol ru qu = D.ringCol ru qv := D.hxCoord_inj ru (by omega)
      have hqeq : qu = qv := by
        have hlu := D.hringCol_lo ru qu; have hlv := D.hringCol_lo ru qv
        rw [hcol_eq] at hcu_dm hlu hcmod_eq; omega
      subst hqeq; rfl
    · rw [D.hpos_col rv cv qv hqv1 hqv2] at hmod_eq
      have := D.hrow_col rv cv qv hqv1 hqv2; omega
    · rw [D.hpos_top iv qv hqv] at hdiv_eq
      have := D.hrow_top iv qv hqv; omega
    · rw [D.hpos_bot iv qv hqv1 hqv2] at hmod_eq
      have := D.hrow_bot iv qv hqv1 hqv2; split_ifs at this <;> omega
  · rw [D.hpos_col ru cu qu hqu1 hqu2] at hdiv_eq hmod_eq hcdiv_eq hcmod_eq
    have hru_dm := D.hrow_col ru cu qu hqu1 hqu2
    rcases hv with ⟨rv, hrv⟩ | ⟨rv, cv, qv, hqv1, hqv2, hqvl, rfl⟩ | ⟨iv, qv, hqv, hqvl, rfl⟩ | ⟨iv, qv, hqv1, hqv2, hqvl, rfl⟩
    · rcases List.mem_iff_getElem.mp ((D.hR_mem_C rv v).mpr hrv) with ⟨qv, hqv, rfl⟩
      have hqvL : qv < (D.C' rv).verts.length := D.hR_len rv ▸ hqv
      rw [D.hpos_ring rv qv hqvL] at hmod_eq
      have := D.hrow_ring rv qv; omega
    · rw [D.hpos_col rv cv qv hqv1 hqv2] at hdiv_eq hmod_eq hcdiv_eq
      have hrv_dm := D.hrow_col rv cv qv hqv1 hqv2
      have hreq : ru = rv := Fin.ext (by omega)
      subst hreq
      have hcu_dm := D.hdiv_mod (D.xCoord ⟨ru.1 + 1, by omega⟩ cu) _ (D.hcontactOffset_lt ⟨ru.1 + 1, by omega⟩ cu _ (D.ha01 _ _) (le_refl _))
      have hcv_dm := D.hdiv_mod (D.xCoord ⟨ru.1 + 1, by omega⟩ cv) _ (D.hcontactOffset_lt ⟨ru.1 + 1, by omega⟩ cv _ (D.ha01 _ _) (le_refl _))
      dsimp only [posCol] at hcdiv_eq
      have hceq : cu = cv := D.hxCoord_inj ⟨ru.1 + 1, by omega⟩ (by omega)
      subst hceq
      have hqeq : qu = qv := by omega
      subst hqeq; rfl
    · rw [D.hpos_top iv qv hqv] at hdiv_eq
      have := D.hrow_top iv qv hqv; omega
    · rw [D.hpos_bot iv qv hqv1 hqv2] at hdiv_eq
      have := D.hrow_bot iv qv hqv1 hqv2; split_ifs at this <;> omega
  · rw [D.hpos_top iu qu hqu] at hdiv_eq hmod_eq hcdiv_eq hcmod_eq
    have hru_dm := D.hrow_top iu qu hqu
    rcases hv with ⟨rv, hrv⟩ | ⟨rv, cv, qv, hqv1, hqv2, hqvl, rfl⟩ | ⟨iv, qv, hqv, hqvl, rfl⟩ | ⟨iv, qv, hqv1, hqv2, hqvl, rfl⟩
    · rcases List.mem_iff_getElem.mp ((D.hR_mem_C rv v).mpr hrv) with ⟨qv, hqv, rfl⟩
      have hqvL : qv < (D.C' rv).verts.length := D.hR_len rv ▸ hqv
      rw [D.hpos_ring rv qv hqvL] at hdiv_eq
      have := D.hrow_ring rv qv; omega
    · rw [D.hpos_col rv cv qv hqv1 hqv2] at hdiv_eq
      have := D.hrow_col rv cv qv hqv1 hqv2; omega
    · rw [D.hpos_top iv qv hqv] at hmod_eq hcdiv_eq
      have hrv_dm := D.hrow_top iv qv hqv
      have hcu_dm := D.hdiv_mod (D.xTop (D.newSel iu)) 0 D.hB_pos
      have hcv_dm := D.hdiv_mod (D.xTop (D.newSel iv)) 0 D.hB_pos
      dsimp only [posTop] at hcdiv_eq
      have hieq : iu = iv := D.hnew_inj (D.hxTop_inj (by rw [Nat.add_zero] at hcu_dm hcv_dm; omega))
      subst hieq; have hqeq : qu = qv := by omega
      subst hqeq; rfl
    · rw [D.hpos_bot iv qv hqv1 hqv2] at hdiv_eq
      have hdm := D.hrow_bot iv qv hqv1 hqv2; have := D.hk; split_ifs at hdm <;> omega
  · rw [D.hpos_bot iu qu hqu1 hqu2] at hdiv_eq hmod_eq hcdiv_eq hcmod_eq
    have hru_dm := D.hrow_bot iu qu hqu1 hqu2
    rcases hv with ⟨rv, hrv⟩ | ⟨rv, cv, qv, hqv1, hqv2, hqvl, rfl⟩ | ⟨iv, qv, hqv, hqvl, rfl⟩ | ⟨iv, qv, hqv1, hqv2, hqvl, rfl⟩
    · rcases List.mem_iff_getElem.mp ((D.hR_mem_C rv v).mpr hrv) with ⟨qv, hqv, rfl⟩
      have hqvL : qv < (D.C' rv).verts.length := D.hR_len rv ▸ hqv
      rw [D.hpos_ring rv qv hqvL] at hmod_eq
      have := D.hrow_ring rv qv; split_ifs at hru_dm <;> omega
    · rw [D.hpos_col rv cv qv hqv1 hqv2] at hdiv_eq
      have := D.hrow_col rv cv qv hqv1 hqv2; split_ifs at hru_dm <;> omega
    · rw [D.hpos_top iv qv hqv] at hdiv_eq
      have := D.hrow_top iv qv hqv; have := D.hk; split_ifs at hru_dm <;> omega
    · rw [D.hpos_bot iv qv hqv1 hqv2] at hdiv_eq hmod_eq hcdiv_eq
      have hrv_dm := D.hrow_bot iv qv hqv1 hqv2
      dsimp only [posBot] at hcdiv_eq
      split_ifs at hru_dm hrv_dm hcdiv_eq with hlt_u hlt_v
      · have hcu_dm := D.hdiv_mod (D.xBot (D.oldSel iu)) _ (D.hcontactOffset_lt ⟨0, D.h4k⟩ (D.oldSel iu) _ (D.ha01 _ _) (le_refl _))
        have hcv_dm := D.hdiv_mod (D.xBot (D.oldSel iv)) _ (D.hcontactOffset_lt ⟨0, D.h4k⟩ (D.oldSel iv) _ (D.ha01 _ _) (le_refl _))
        rw [hcu_dm.1, hcv_dm.1] at hcdiv_eq
        have hieq : iu = iv := D.hold_inj (D.hxBot_inj hcdiv_eq)
        subst hieq; have hqeq : qu = qv := by omega
        subst hqeq; rfl
      · omega
      · omega
      · have hcu_dm := D.hdiv_mod (D.xBot (D.oldSel iu)) 0 D.hB_pos
        have hcv_dm := D.hdiv_mod (D.xBot (D.oldSel iv)) 0 D.hB_pos
        rw [Nat.add_zero] at hcu_dm hcv_dm
        rw [hcu_dm.1, hcv_dm.1] at hcdiv_eq
        have hieq : iu = iv := D.hold_inj (D.hxBot_inj hcdiv_eq)
        subst hieq; have hqeq : qu = qv := by omega
        subst hqeq; rfl

/-! ### Exclusive edge-interior boxes (`boxOwner`) -/

private noncomputable def boxOwner (x : ℕ × ℕ) : Option (Fin D.G.m) := by
  classical
  exact
    if h1 : ∃ r : Fin (4 * D.k), x.1 = D.ringRow r ∧ ∃ c : Fin D.m,
        D.xCoord r c * D.B ≤ x.2 ∧ x.2 < (D.xCoord r c + 1) * D.B then
      let r := h1.choose
      let c := h1.choose_spec.2.choose
      let next_c : Fin D.m := ⟨(c.1 + 1) % D.m, Nat.mod_lt _ D.hm_pos⟩
      let q_last := (D.lo r next_c + (D.C' r).verts.length - 1) % (D.C' r).verts.length
      some (D.ringEdge r q_last)
    else if h2 : ∃ (r : Fin (4 * D.k - 1)) (c : Fin D.m),
        D.ringRow ⟨r.1 + 1, by omega⟩ < x.1 ∧ x.1 < D.ringRow ⟨r.1, by omega⟩ ∧
        D.xCoord ⟨r.1 + 1, by omega⟩ c * D.B ≤ x.2 ∧ x.2 < (D.xCoord ⟨r.1 + 1, by omega⟩ c + 1) * D.B then
      let r := h2.choose
      let c := h2.choose_spec.choose
      some (D.radEdge c (D.a₀ ⟨r.1, by omega⟩ c - 1) (by
        have := D.ha0_pos ⟨r.1, by omega⟩ c; have := D.ha01 ⟨r.1, by omega⟩ c
        have := D.ha1lt ⟨r.1, by omega⟩ c; have := (D.hP_path c).2.2.1; omega))
    else if h3 : ∃ i : Fin (2 * D.k),
        x.1 < D.B ∧ D.xTop (D.newSel i) * D.B ≤ x.2 ∧ x.2 < (D.xTop (D.newSel i) + 1) * D.B then
      let i := h3.choose
      some (D.radEdge (D.newSel i) (D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i) - 1) (by
        have := D.ha0_pos ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
        have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
        have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
        have := (D.hP_path (D.newSel i)).2.2.1; omega))
    else if h4 : ∃ i : Fin (2 * D.k),
        D.ringRow ⟨0, D.h4k⟩ < x.1 ∧ x.1 < D.R_grid - 1 ∧
        D.xBot (D.oldSel i) * D.B ≤ x.2 ∧ x.2 < (D.xBot (D.oldSel i) + 1) * D.B then
      let i := h4.choose
      some (D.radEdge (D.oldSel i) (D.a₀_0 (D.oldSel i) - 1) (by
        have := D.ha1_0_lt_a00 (D.oldSel i); have := D.ha0_0_lt (D.oldSel i)
        have := (D.hP_path (D.oldSel i)).2.2.1; omega))
    else none

private def I_prop (e : Fin D.G.m) (x : ℕ × ℕ) : Prop :=
  (∀ w, D.V_cut w → x ≠ D.pos w) ∧ D.boxOwner x = some e

private theorem hbox_ring (r : Fin (4 * D.k)) (c : Fin D.m) (x : ℕ × ℕ)
    (hx1 : x.1 = D.ringRow r) (hx2a : D.xCoord r c * D.B ≤ x.2) (hx2b : x.2 < (D.xCoord r c + 1) * D.B) :
    D.boxOwner x = some (D.ringEdge r ((D.lo r ⟨(c.1 + 1) % D.m, Nat.mod_lt _ D.hm_pos⟩ + (D.C' r).verts.length - 1) % (D.C' r).verts.length)) := by
  classical
  have h1 : ∃ r' : Fin (4 * D.k), x.1 = D.ringRow r' ∧ ∃ c' : Fin D.m,
      D.xCoord r' c' * D.B ≤ x.2 ∧ x.2 < (D.xCoord r' c' + 1) * D.B := ⟨r, hx1, c, hx2a, hx2b⟩
  unfold boxOwner; simp only [h1, ↓reduceDIte]
  have hr_eq : h1.choose = r := by
    have h1r : D.ringRow r = D.ringRow h1.choose := hx1.symm.trans h1.choose_spec.1
    rw [D.hringRow_eq_mul, D.hringRow_eq_mul] at h1r
    have := Nat.eq_of_mul_eq_mul_right D.hB_pos h1r
    exact Fin.ext (by omega)
  have hsub : ∀ {r₁ r₂ : Fin (4 * D.k)} {c' : Fin D.m}, r₁ = r₂ →
      D.xCoord r₁ c' * D.B ≤ x.2 ∧ x.2 < (D.xCoord r₁ c' + 1) * D.B →
      D.xCoord r₂ c' * D.B ≤ x.2 ∧ x.2 < (D.xCoord r₂ c' + 1) * D.B := by
    rintro _ _ _ rfl h; exact h
  have hc_eq : h1.choose_spec.2.choose = c := by
    obtain ⟨hca, hcb⟩ := hsub hr_eq h1.choose_spec.2.choose_spec
    have hle1 := Nat.lt_of_mul_lt_mul_right (show D.xCoord r h1.choose_spec.2.choose * D.B < (D.xCoord r c + 1) * D.B by omega)
    have hle2 := Nat.lt_of_mul_lt_mul_right (show D.xCoord r c * D.B < (D.xCoord r h1.choose_spec.2.choose + 1) * D.B by omega)
    exact D.hxCoord_inj r (by omega)
  have hcongr : ∀ {r₁ r₂ : Fin (4 * D.k)} {c₁ c₂ : Fin D.m}, r₁ = r₂ → c₁ = c₂ →
      some (D.ringEdge r₁ ((D.lo r₁ ⟨(c₁.1 + 1) % D.m, Nat.mod_lt _ D.hm_pos⟩ + (D.C' r₁).verts.length - 1) % (D.C' r₁).verts.length)) =
      some (D.ringEdge r₂ ((D.lo r₂ ⟨(c₂.1 + 1) % D.m, Nat.mod_lt _ D.hm_pos⟩ + (D.C' r₂).verts.length - 1) % (D.C' r₂).verts.length)) := by
    rintro _ _ _ _ rfl rfl; rfl
  exact hcongr hr_eq hc_eq

private theorem hbox_col (r : Fin (4 * D.k - 1)) (c : Fin D.m) (x : ℕ × ℕ)
    (hx1a : D.ringRow ⟨r.1 + 1, by omega⟩ < x.1) (hx1b : x.1 < D.ringRow ⟨r.1, by omega⟩)
    (hx2a : D.xCoord ⟨r.1 + 1, by omega⟩ c * D.B ≤ x.2) (hx2b : x.2 < (D.xCoord ⟨r.1 + 1, by omega⟩ c + 1) * D.B) :
    D.boxOwner x = some (D.radEdge c (D.a₀ ⟨r.1, by omega⟩ c - 1) (by
      have := D.ha0_pos ⟨r.1, by omega⟩ c; have := D.ha01 ⟨r.1, by omega⟩ c
      have := D.ha1lt ⟨r.1, by omega⟩ c; have := (D.hP_path c).2.2.1; omega)) := by
  classical
  have hn1 : ¬ ∃ r' : Fin (4 * D.k), x.1 = D.ringRow r' ∧ ∃ c' : Fin D.m,
      D.xCoord r' c' * D.B ≤ x.2 ∧ x.2 < (D.xCoord r' c' + 1) * D.B := by
    rintro ⟨r', hr', _⟩
    rw [hr', D.hringRow_eq_mul, D.hringRow_eq_mul] at hx1a hx1b
    have hlt1 := Nat.lt_of_mul_lt_mul_right hx1a
    have hlt2 := Nat.lt_of_mul_lt_mul_right hx1b
    dsimp only at hlt1 hlt2; omega
  have h2 : ∃ (r' : Fin (4 * D.k - 1)) (c' : Fin D.m),
      D.ringRow ⟨r'.1 + 1, by omega⟩ < x.1 ∧ x.1 < D.ringRow ⟨r'.1, by omega⟩ ∧
      D.xCoord ⟨r'.1 + 1, by omega⟩ c' * D.B ≤ x.2 ∧ x.2 < (D.xCoord ⟨r'.1 + 1, by omega⟩ c' + 1) * D.B :=
    ⟨r, c, hx1a, hx1b, hx2a, hx2b⟩
  unfold boxOwner; simp only [hn1, h2, ↓reduceDIte]
  have hr_eq : h2.choose = r := by
    have hs := h2.choose_spec.choose_spec
    have h1 := hs.1; have h2' := hs.2.1
    rw [D.hringRow_eq_mul] at h1; rw [D.hringRow_eq_mul] at h2'
    rw [D.hringRow_eq_mul] at hx1a; rw [D.hringRow_eq_mul] at hx1b
    dsimp only at h1 h2' hx1a hx1b
    have hlt1 := Nat.lt_of_mul_lt_mul_right (show (4 * D.k - (r.1 + 1)) * D.B < (4 * D.k - h2.choose.1) * D.B by omega)
    have hlt2 := Nat.lt_of_mul_lt_mul_right (show (4 * D.k - (h2.choose.1 + 1)) * D.B < (4 * D.k - r.1) * D.B by omega)
    exact Fin.ext (by omega)
  have hsub : ∀ {r₁ r₂ : Fin (4 * D.k - 1)} {c' : Fin D.m}, r₁ = r₂ →
      D.xCoord ⟨r₁.1 + 1, by omega⟩ c' * D.B ≤ x.2 ∧ x.2 < (D.xCoord ⟨r₁.1 + 1, by omega⟩ c' + 1) * D.B →
      D.xCoord ⟨r₂.1 + 1, by omega⟩ c' * D.B ≤ x.2 ∧ x.2 < (D.xCoord ⟨r₂.1 + 1, by omega⟩ c' + 1) * D.B := by
    rintro _ _ _ rfl h; exact h
  have hc_eq : h2.choose_spec.choose = c := by
    obtain ⟨hca, hcb⟩ := hsub hr_eq ⟨h2.choose_spec.choose_spec.2.2.1, h2.choose_spec.choose_spec.2.2.2⟩
    have hle1 := Nat.lt_of_mul_lt_mul_right (show D.xCoord ⟨r.1 + 1, by omega⟩ h2.choose_spec.choose * D.B < (D.xCoord ⟨r.1 + 1, by omega⟩ c + 1) * D.B by omega)
    have hle2 := Nat.lt_of_mul_lt_mul_right (show D.xCoord ⟨r.1 + 1, by omega⟩ c * D.B < (D.xCoord ⟨r.1 + 1, by omega⟩ h2.choose_spec.choose + 1) * D.B by omega)
    exact D.hxCoord_inj ⟨r.1 + 1, by omega⟩ (by omega)
  have hcongr : ∀ {r₁ r₂ : Fin (4 * D.k - 1)} {c₁ c₂ : Fin D.m}
      {h₁ : D.a₀ ⟨r₁.1, by omega⟩ c₁ - 1 < (D.P c₁).edges.length}
      {h₂ : D.a₀ ⟨r₂.1, by omega⟩ c₂ - 1 < (D.P c₂).edges.length}, r₁ = r₂ → c₁ = c₂ →
      some (D.radEdge c₁ (D.a₀ ⟨r₁.1, by omega⟩ c₁ - 1) h₁) =
      some (D.radEdge c₂ (D.a₀ ⟨r₂.1, by omega⟩ c₂ - 1) h₂) := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  exact hcongr hr_eq hc_eq

private theorem hbox_top (i : Fin (2 * D.k)) (x : ℕ × ℕ)
    (hx1 : x.1 < D.B) (hx2a : D.xTop (D.newSel i) * D.B ≤ x.2) (hx2b : x.2 < (D.xTop (D.newSel i) + 1) * D.B) :
    D.boxOwner x = some (D.radEdge (D.newSel i) (D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i) - 1) (by
      have := D.ha0_pos ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
      have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
      have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
      have := (D.hP_path (D.newSel i)).2.2.1; omega)) := by
  classical
  have hn1 : ¬ ∃ r' : Fin (4 * D.k), x.1 = D.ringRow r' ∧ ∃ c' : Fin D.m,
      D.xCoord r' c' * D.B ≤ x.2 ∧ x.2 < (D.xCoord r' c' + 1) * D.B := by
    rintro ⟨r', hr', _⟩; dsimp only [ringRow] at hr'; omega
  have hn2 : ¬ ∃ (r' : Fin (4 * D.k - 1)) (c' : Fin D.m),
      D.ringRow ⟨r'.1 + 1, by omega⟩ < x.1 ∧ x.1 < D.ringRow ⟨r'.1, by omega⟩ ∧
      D.xCoord ⟨r'.1 + 1, by omega⟩ c' * D.B ≤ x.2 ∧ x.2 < (D.xCoord ⟨r'.1 + 1, by omega⟩ c' + 1) * D.B := by
    rintro ⟨r', _, h1, _⟩; dsimp only [ringRow] at h1; omega
  have h3 : ∃ i' : Fin (2 * D.k), x.1 < D.B ∧ D.xTop (D.newSel i') * D.B ≤ x.2 ∧ x.2 < (D.xTop (D.newSel i') + 1) * D.B :=
    ⟨i, hx1, hx2a, hx2b⟩
  unfold boxOwner; simp only [hn1, hn2, h3, ↓reduceDIte]
  have hi_eq : h3.choose = i := by
    have hs := h3.choose_spec
    have hle1 := Nat.lt_of_mul_lt_mul_right (show D.xTop (D.newSel h3.choose) * D.B < (D.xTop (D.newSel i) + 1) * D.B by omega)
    have hle2 := Nat.lt_of_mul_lt_mul_right (show D.xTop (D.newSel i) * D.B < (D.xTop (D.newSel h3.choose) + 1) * D.B by omega)
    exact D.hnew_inj (D.hxTop_inj (by omega))
  have hcongr : ∀ {i₁ i₂ : Fin (2 * D.k)}
      {h₁ : D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i₁) - 1 < (D.P (D.newSel i₁)).edges.length}
      {h₂ : D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i₂) - 1 < (D.P (D.newSel i₂)).edges.length}, i₁ = i₂ →
      some (D.radEdge (D.newSel i₁) (D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i₁) - 1) h₁) =
      some (D.radEdge (D.newSel i₂) (D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i₂) - 1) h₂) := by
    rintro _ _ _ _ rfl; rfl
  exact hcongr hi_eq

private theorem hbox_bot (i : Fin (2 * D.k)) (x : ℕ × ℕ)
    (hx1a : D.ringRow ⟨0, D.h4k⟩ < x.1) (hx1b : x.1 < D.R_grid - 1)
    (hx2a : D.xBot (D.oldSel i) * D.B ≤ x.2) (hx2b : x.2 < (D.xBot (D.oldSel i) + 1) * D.B) :
    D.boxOwner x = some (D.radEdge (D.oldSel i) (D.a₀_0 (D.oldSel i) - 1) (by
      have := D.ha1_0_lt_a00 (D.oldSel i); have := D.ha0_0_lt (D.oldSel i)
      have := (D.hP_path (D.oldSel i)).2.2.1; omega)) := by
  classical
  have hrr_le : ∀ r' : Fin (4 * D.k), D.ringRow r' ≤ D.ringRow ⟨0, D.h4k⟩ := fun r' => by
    rw [D.hringRow_eq_mul, D.hringRow_eq_mul]; exact Nat.mul_le_mul_right D.B (show 4 * D.k - r'.1 ≤ 4 * D.k - 0 by omega)
  have hn1 : ¬ ∃ r' : Fin (4 * D.k), x.1 = D.ringRow r' ∧ ∃ c' : Fin D.m,
      D.xCoord r' c' * D.B ≤ x.2 ∧ x.2 < (D.xCoord r' c' + 1) * D.B := by
    rintro ⟨r', hr', _⟩; have := hrr_le r'; omega
  have hn2 : ¬ ∃ (r' : Fin (4 * D.k - 1)) (c' : Fin D.m),
      D.ringRow ⟨r'.1 + 1, by omega⟩ < x.1 ∧ x.1 < D.ringRow ⟨r'.1, by omega⟩ ∧
      D.xCoord ⟨r'.1 + 1, by omega⟩ c' * D.B ≤ x.2 ∧ x.2 < (D.xCoord ⟨r'.1 + 1, by omega⟩ c' + 1) * D.B := by
    rintro ⟨r', _, _, h2', _⟩; have := hrr_le ⟨r'.1, by omega⟩; omega
  have hn3 : ¬ ∃ i' : Fin (2 * D.k), x.1 < D.B ∧ D.xTop (D.newSel i') * D.B ≤ x.2 ∧ x.2 < (D.xTop (D.newSel i') + 1) * D.B := by
    rintro ⟨_, h1, _⟩; dsimp only [ringRow] at hx1a; omega
  have h4 : ∃ i' : Fin (2 * D.k), D.ringRow ⟨0, D.h4k⟩ < x.1 ∧ x.1 < D.R_grid - 1 ∧
      D.xBot (D.oldSel i') * D.B ≤ x.2 ∧ x.2 < (D.xBot (D.oldSel i') + 1) * D.B :=
    ⟨i, hx1a, hx1b, hx2a, hx2b⟩
  unfold boxOwner; simp only [hn1, hn2, hn3, h4, ↓reduceDIte]
  have hi_eq : h4.choose = i := by
    have hs := h4.choose_spec
    have hle1 := Nat.lt_of_mul_lt_mul_right (show D.xBot (D.oldSel h4.choose) * D.B < (D.xBot (D.oldSel i) + 1) * D.B by omega)
    have hle2 := Nat.lt_of_mul_lt_mul_right (show D.xBot (D.oldSel i) * D.B < (D.xBot (D.oldSel h4.choose) + 1) * D.B by omega)
    exact D.hold_inj (D.hxBot_inj (by omega))
  have hcongr : ∀ {i₁ i₂ : Fin (2 * D.k)} {h₁ h₂}, i₁ = i₂ →
      some (D.radEdge (D.oldSel i₁) (D.a₀_0 (D.oldSel i₁) - 1) h₁) =
      some (D.radEdge (D.oldSel i₂) (D.a₀_0 (D.oldSel i₂) - 1) h₂) := by
    rintro _ _ _ _ rfl; rfl
  exact hcongr hi_eq

/-! ### Edge-to-grid-walk lifting for each of the 4 edge sets -/

private theorem hedge_walk_sym {e : Fin D.G.m} {a b u v : ℕ}
    (hJ1 : Joins (D.G.edge e) a b) (hJ2 : Joins (D.G.edge e) u v)
    (hAB : ∃ W : List (ℕ × ℕ), ∃ hW : IsGridWalk D.R_grid D.C_grid W,
      W[0]'(List.length_pos_of_ne_nil hW.1) = D.pos a ∧
      W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW.1) Nat.one_pos) = D.pos b ∧
      ∀ x ∈ W, x = D.pos a ∨ x = D.pos b ∨ D.I_prop e x) :
    ∃ W : List (ℕ × ℕ), ∃ hW : IsGridWalk D.R_grid D.C_grid W,
      W[0]'(List.length_pos_of_ne_nil hW.1) = D.pos u ∧
      W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW.1) Nat.one_pos) = D.pos v ∧
      ∀ x ∈ W, x = D.pos u ∨ x = D.pos v ∨ D.I_prop e x := by
  rcases hAB with ⟨W, hW, hs, he, hmem⟩
  have hpair : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    rcases hJ1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hJ2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Or.inl ⟨b1.symm.trans a1, b2.symm.trans a2⟩
    · exact Or.inr ⟨b2.symm.trans a2, b1.symm.trans a1⟩
    · exact Or.inr ⟨b1.symm.trans a1, b2.symm.trans a2⟩
    · exact Or.inl ⟨b2.symm.trans a2, b1.symm.trans a1⟩
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨W, hW, hs, he, hmem⟩
  · refine ⟨W.reverse, gridWalk_reverse_isGridWalk hW, ?_, ?_, fun x hx => ?_⟩
    · simp only [List.getElem_reverse, Nat.sub_zero]; exact he
    · simp only [List.getElem_reverse, List.length_reverse]
      have : W.length - 1 - (W.length - 1) = 0 := by omega
      simpa only [this] using hs
    · rcases hmem x (List.mem_reverse.mp hx) with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

private theorem hedge_walk_ring (r : Fin (4 * D.k)) (q : ℕ) (hq_lt : q < (D.C' r).verts.length)
    (hq_ne : q ≠ D.qCut r) :
    let L := (D.C' r).verts.length
    let q' := (q + 1) % L
    ∃ W : List (ℕ × ℕ), ∃ hW : IsGridWalk D.R_grid D.C_grid W,
      W[0]'(List.length_pos_of_ne_nil hW.1) = D.pos ((D.Rring r)[q]'(by rw [D.hR_len]; exact hq_lt)) ∧
      W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW.1) Nat.one_pos) =
        D.pos ((D.Rring r)[q']'(by rw [D.hR_len]; exact Nat.mod_lt _ (D.hC'_cyc r).1)) ∧
      ∀ x ∈ W, x = D.pos ((D.Rring r)[q]'(by rw [D.hR_len]; exact hq_lt)) ∨
        x = D.pos ((D.Rring r)[q']'(by rw [D.hR_len]; exact Nat.mod_lt _ (D.hC'_cyc r).1)) ∨
        D.I_prop (D.ringEdge r q) x := by
  let L := (D.C' r).verts.length
  have hL : 0 < L := (D.hC'_cyc r).1
  let q' := (q + 1) % L
  have hq'_lt : q' < L := Nat.mod_lt _ hL
  dsimp only
  rw [D.hpos_ring r q hq_lt, D.hpos_ring r q' hq'_lt]
  let c := D.ringCol r q
  let c' := D.ringCol r q'
  by_cases hcc : c' = c
  · have hq1_lt : q + 1 < L := by
      by_contra hge
      have hlast : q = L - 1 := by omega
      have hq'0 : q' = 0 := by dsimp only [q']; rw [hlast, Nat.sub_add_cancel hL, Nat.mod_self]
      have hc'0 : c' = ⟨0, D.hm_pos⟩ := by
        dsimp only [c']; rw [hq'0]
        exact D.hringCol_contact r ⟨0, D.hm_pos⟩ 0 (le_of_eq (D.hlo0 r)) (Nat.zero_le _)
      have hc0 : c = ⟨0, D.hm_pos⟩ := hcc.symm.trans hc'0
      have hlt_01 : c < ⟨1, by have := D.hk; have := D.hm; omega⟩ := by
        rw [hc0]; exact Fin.mk_lt_mk.mpr (by omega)
      have := D.hringCol_ub r q ⟨1, by have := D.hk; have := D.hm; omega⟩ hlt_01
      have := D.hlo_hi r ⟨1, by have := D.hk; have := D.hm; omega⟩; omega
    have hq'_eq : q' = q + 1 := Nat.mod_eq_of_lt hq1_lt
    have hlo_le : D.lo r c ≤ q := D.hringCol_lo r q
    have hstep : (D.posRing r q').1 = (D.posRing r q).1 ∧ (D.posRing r q').2 = (D.posRing r q).2 + 1 := by
      dsimp only [posRing]
      change D.ringRow r = D.ringRow r ∧
        D.xCoord r c' * D.B + (q' - D.lo r c') = D.xCoord r c * D.B + (q - D.lo r c) + 1
      rw [hcc, hq'_eq]; exact ⟨rfl, by omega⟩
    have hb1 := D.hpos_bound ((D.Rring r)[q]'(by rw [D.hR_len]; exact hq_lt))
    have hb2 := D.hpos_bound ((D.Rring r)[q']'(by rw [D.hR_len]; exact hq'_lt))
    rw [D.hpos_ring r q hq_lt] at hb1; rw [D.hpos_ring r q' hq'_lt] at hb2
    refine ⟨[D.posRing r q, D.posRing r q'], ⟨by simp, fun x hx => by
      simp at hx; rcases hx with rfl | rfl; exact hb1; exact hb2, fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; show GridAdj (D.posRing r q) (D.posRing r q')
      exact Or.inl ⟨hstep.1.symm, Or.inl hstep.2.symm⟩⟩, rfl, rfl, fun x hx => by
      simp at hx; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)⟩
  · have hc'_eq : c' = ⟨(c.1 + 1) % D.m, Nat.mod_lt _ D.hm_pos⟩ := by
      by_cases hlast : q + 1 = L
      · have hq'0 : q' = 0 := by dsimp only [q']; rw [hlast, Nat.mod_self]
        have hc'0 : c' = ⟨0, D.hm_pos⟩ := by
          dsimp only [c']; rw [hq'0]
          exact D.hringCol_contact r ⟨0, D.hm_pos⟩ 0 (le_of_eq (D.hlo0 r)) (Nat.zero_le _)
        have hcm : c.1 = D.m - 1 := by
          by_contra hne
          have h1 := D.hringCol_ub r q ⟨D.m - 1, by have := D.hm_pos; omega⟩
            (Fin.mk_lt_mk.mpr (show c.1 < D.m - 1 by have := c.2; omega))
          have := D.hlo_hi r ⟨D.m - 1, by have := D.hm_pos; omega⟩; omega
        apply Fin.ext; rw [hc'0]; dsimp only; rw [show c.1 + 1 = D.m by have := D.hm_pos; omega, Nat.mod_self]
      · have hq'_eq : q' = q + 1 := Nat.mod_eq_of_lt (by omega)
        have hcm : c.1 + 1 < D.m := by
          by_contra hge
          have hc_last : c.1 = D.m - 1 := by have := c.2; omega
          have hc'ne : c'.1 ≠ c.1 := Fin.val_ne_of_ne hcc
          have hlt_c : c' < c := Fin.mk_lt_mk.mpr (show c'.1 < c.1 by have := c'.2; omega)
          have h1 : q' < D.lo r c := D.hringCol_ub r q' c hlt_c
          have h2 : D.lo r c ≤ q := D.hringCol_lo r q; omega
        have hq'_lo : q' = D.lo r ⟨c.1 + 1, hcm⟩ := by
          have h1 : q < D.lo r ⟨c.1 + 1, hcm⟩ := D.hringCol_ub r q ⟨c.1 + 1, hcm⟩ (Fin.mk_lt_mk.mpr (show c.1 < c.1 + 1 by omega))
          have h2 : D.lo r ⟨c.1 + 1, hcm⟩ ≤ q' := by
            by_contra hgt
            have hlt_c' : c' < ⟨c.1 + 1, hcm⟩ := by
              rcases lt_trichotomy c' ⟨c.1 + 1, hcm⟩ with h | heq | h
              · exact h
              · have hlo' : D.lo r c' ≤ q' := D.hringCol_lo r q'; rw [heq] at hlo'; omega
              · have := D.hhi_lt_lo r ⟨c.1 + 1, hcm⟩ c' h; have := D.hlo_hi r ⟨c.1 + 1, hcm⟩
                have hlo' : D.lo r c' ≤ q' := D.hringCol_lo r q'; omega
            have hc'ne : c'.1 ≠ c.1 := Fin.val_ne_of_ne hcc
            have hc'_lt_c : c' < c := Fin.mk_lt_mk.mpr (show c'.1 < c.1 by have : c'.1 < c.1 + 1 := hlt_c'; omega)
            have h3 : q' < D.lo r c := D.hringCol_ub r q' c hc'_lt_c
            have h4 : D.lo r c ≤ q := D.hringCol_lo r q; omega
          omega
        have hc'_is : c' = ⟨c.1 + 1, hcm⟩ :=
          D.hringCol_contact r ⟨c.1 + 1, hcm⟩ q' (by omega) (by rw [hq'_lo]; exact (D.hlo_hi r _).1)
        rw [hc'_is]; apply Fin.ext; exact (Nat.mod_eq_of_lt hcm).symm
    have hq'_lo : q' = D.lo r c' := by
      by_cases hlast : q + 1 = L
      · have hq'0 : q' = 0 := by dsimp only [q']; rw [hlast, Nat.mod_self]
        have hc'0 : c' = ⟨0, D.hm_pos⟩ := by
          dsimp only [c']; rw [hq'0]
          exact D.hringCol_contact r ⟨0, D.hm_pos⟩ 0 (le_of_eq (D.hlo0 r)) (Nat.zero_le _)
        rw [hc'0, D.hlo0 r, hq'0]
      · have hq'_eq : q' = q + 1 := Nat.mod_eq_of_lt (by omega)
        have hlt : c < c' := by
          have hcm : c.1 + 1 < D.m := by
            by_contra hge
            have hc'ne : c'.1 ≠ c.1 := Fin.val_ne_of_ne hcc
            have hc'lt : c' < c := Fin.mk_lt_mk.mpr (show c'.1 < c.1 by have := c.2; have := c'.2; omega)
            have h3 : q' < D.lo r c := D.hringCol_ub r q' c hc'lt
            have h4 : D.lo r c ≤ q := D.hringCol_lo r q; omega
          rw [hc'_eq]; exact Fin.mk_lt_mk.mpr (show c.1 < (c.1 + 1) % D.m by rw [Nat.mod_eq_of_lt hcm]; omega)
        have h1 : q < D.lo r c' := D.hringCol_ub r q c' hlt
        have h2 : D.lo r c' ≤ q' := D.hringCol_lo r q'; omega
    have hx_succ : D.xCoord r c' = D.xCoord r c + 1 := by
      dsimp only [xCoord, xTop, xBot]
      by_cases htop : 2 * D.k ≤ r.1
      · simp only [htop, ↓reduceIte]
        have hcm : c.1 + 1 < D.m := by
          by_contra hge
          have hq_last : q = L - 1 := by
            by_contra hne'
            have hq'_eq : q' = q + 1 := Nat.mod_eq_of_lt (by omega)
            have hc'0 : c' = ⟨0, D.hm_pos⟩ := by
              rw [hc'_eq]; apply Fin.ext; dsimp only; rw [show c.1 + 1 = D.m by have := c.2; omega, Nat.mod_self]
            rw [hc'0, D.hlo0 r] at hq'_lo; omega
          dsimp only [qCut] at hq_ne; simp only [htop, ↓reduceIte] at hq_ne; exact hq_ne hq_last
        have hc'v : c'.1 = c.1 + 1 := by rw [hc'_eq]; exact Nat.mod_eq_of_lt hcm
        split_ifs <;> omega
      · simp only [htop, ↓reduceIte]
        have hne_d : c'.1 ≠ D.d := by
          intro hcd
          have hfin : c' = ⟨D.d, D.hd_lt⟩ := Fin.ext hcd
          rw [hfin] at hq'_lo
          have hq_eq_cut : q = D.qCut r := by
            dsimp only [qCut]; simp only [htop, ↓reduceIte]
            by_cases hlast : q + 1 = L
            · have hq'0 : q' = 0 := by dsimp only [q']; rw [hlast, Nat.mod_self]
              rw [← hq'_lo, hq'0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            · have hq'_eq : q' = q + 1 := Nat.mod_eq_of_lt (by omega)
              have hlo_eq : D.lo r ⟨D.d, D.hd_lt⟩ = q + 1 := hq'_lo.symm.trans hq'_eq
              have hsum : D.lo r ⟨D.d, D.hd_lt⟩ + L - 1 = q + L := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hq_lt]
          exact hq_ne hq_eq_cut
        by_cases hcm : c.1 + 1 < D.m
        · have hc'v : c'.1 = c.1 + 1 := by rw [hc'_eq]; exact Nat.mod_eq_of_lt hcm
          split_ifs <;> omega
        · have hc'v : c'.1 = 0 := by
            rw [hc'_eq]; dsimp only; rw [show c.1 + 1 = D.m by have := c.2; omega, Nat.mod_self]
          have := c.2; have := D.hd_lt; split_ifs <;> omega
    have hq_eq_qlast : q = (D.lo r c' + L - 1) % L := by
      by_cases hlast : q + 1 = L
      · have hq'0 : q' = 0 := by dsimp only [q']; rw [hlast, Nat.mod_self]
        rw [← hq'_lo, hq'0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have hq'_eq : q' = q + 1 := Nat.mod_eq_of_lt (by omega)
        have hlo_eq : D.lo r c' = q + 1 := hq'_lo.symm.trans hq'_eq
        have hsum : D.lo r c' + L - 1 = q + L := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hq_lt]
    let c1 := D.xCoord r c * D.B + (q - D.lo r c)
    let c2 := D.xCoord r c' * D.B
    have hpos1 : D.posRing r q = (D.ringRow r, c1) := rfl
    have hpos2 : D.posRing r q' = (D.ringRow r, c2) := by
      dsimp only [posRing, c2]
      change (D.ringRow r, D.xCoord r c' * D.B + (q' - D.lo r c')) = _
      rw [hq'_lo, Nat.sub_self, Nat.add_zero]
    have hc1_lt_c2 : c1 < c2 := by
      dsimp only [c1, c2]; rw [hx_succ, Nat.add_mul, Nat.one_mul]; have := D.hB_ring r; omega
    have hb1 := D.hpos_bound ((D.Rring r)[q]'(by rw [D.hR_len]; exact hq_lt))
    have hb2 := D.hpos_bound ((D.Rring r)[q']'(by rw [D.hR_len]; exact hq'_lt))
    rw [D.hpos_ring r q hq_lt, hpos1] at hb1; rw [D.hpos_ring r q' hq'_lt, hpos2] at hb2
    rw [hpos1, hpos2]
    refine ⟨horizWalk (D.ringRow r) c1 c2, horizWalk_isGridWalk _ _ _ hb1.1 hb1.2 hb2.2,
      horizWalk_first _ _ _, horizWalk_last _ _ _, fun x hx => ?_⟩
    rcases (horizWalk_mem_iff _ _ _ x).mp hx with ⟨hx1, hx2⟩
    simp only [le_of_lt hc1_lt_c2, ↓reduceIte] at hx2
    by_cases hx_l : x.2 = c1
    · exact Or.inl (Prod.ext hx1 hx_l)
    · by_cases hx_r : x.2 = c2
      · exact Or.inr (Or.inl (Prod.ext hx1 hx_r))
      · right; right
        have hx2_ub : x.2 < (D.xCoord r c + 1) * D.B := by
          have : c2 = (D.xCoord r c + 1) * D.B := by dsimp only [c2]; rw [hx_succ]
          omega
        have hbox : D.boxOwner x = some (D.ringEdge r q) := by
          have h := D.hbox_ring r c x hx1 (by dsimp only [c1] at hx2; omega) hx2_ub
          rw [h]; congr 2; rw [← hc'_eq]; exact hq_eq_qlast.symm
        refine ⟨fun w hw heqw => ?_, hbox⟩
        subst heqw
        have hrr_mod : (D.ringRow r) % D.B = 0 := by
          rw [D.hringRow_eq_mul]; simpa only [Nat.add_zero] using (D.hdiv_mod (4 * D.k - r.1) 0 D.hB_pos).2
        rcases hw with ⟨rw', hrw'⟩ | ⟨rw', cw', qw', hqw1, hqw2, _, rfl⟩ | ⟨iw', qw', hqw, _, rfl⟩ | ⟨iw', qw', hqw1, hqw2, _, rfl⟩
        · rcases List.mem_iff_getElem.mp ((D.hR_mem_C rw' w).mpr hrw') with ⟨qw, hqw, rfl⟩
          have hqwL : qw < (D.C' rw').verts.length := D.hR_len rw' ▸ hqw
          rw [D.hpos_ring rw' qw hqwL] at hx1 hx2 hx_l hx_r hx2_ub
          dsimp only [posRing] at hx1 hx2 hx_l hx_r hx2_ub
          have hrw_eq : rw' = r := by
            rw [D.hringRow_eq_mul, D.hringRow_eq_mul] at hx1
            have := Nat.eq_of_mul_eq_mul_right D.hB_pos hx1
            exact Fin.ext (by omega)
          subst rw'
          have hcw_eq : D.ringCol r qw = c := by
            have hlt1 := Nat.lt_of_mul_lt_mul_right (show D.xCoord r (D.ringCol r qw) * D.B < (D.xCoord r c + 1) * D.B by omega)
            have hlt2 := Nat.lt_of_mul_lt_mul_right (show D.xCoord r c * D.B < (D.xCoord r (D.ringCol r qw) + 1) * D.B by
              dsimp only [c1] at hx2; rw [Nat.add_mul, Nat.one_mul]; have := D.hB_ring r; omega)
            exact D.hxCoord_inj r (by omega)
          have hqw_gt : q < qw := by
            dsimp only [c1] at hx2 hx_l; rw [hcw_eq] at hx2 hx_l
            have := D.hringCol_lo r q; have h2 := D.hringCol_lo r qw; rw [hcw_eq] at h2; omega
          by_cases hlast : q + 1 = L
          · omega
          · have hlt_cc' : c < c' := by
              have hcm : c.1 + 1 < D.m := by
                by_contra hge
                have hc'0 : c' = ⟨0, D.hm_pos⟩ := by
                  rw [hc'_eq]; apply Fin.ext; dsimp only; rw [show c.1 + 1 = D.m by have := c.2; omega, Nat.mod_self]
                rw [hc'0, D.hlo0 r] at hq'_lo
                have : q' = q + 1 := Nat.mod_eq_of_lt (by omega); omega
              rw [hc'_eq]; exact Fin.mk_lt_mk.mpr (show c.1 < (c.1 + 1) % D.m by rw [Nat.mod_eq_of_lt hcm]; omega)
            have hub := D.hringCol_ub r qw c' (hcw_eq.symm ▸ hlt_cc')
            have : q' = q + 1 := Nat.mod_eq_of_lt (by omega); omega
        · rw [D.hpos_col rw' cw' qw' hqw1 hqw2] at hx1
          have hmod := (D.hrow_col rw' cw' qw' hqw1 hqw2).2
          rw [hx1, hrr_mod] at hmod; omega
        · rw [D.hpos_top iw' qw' hqw] at hx1; dsimp only [posTop, ringRow] at hx1
          have := D.hB_rad (D.newSel iw'); have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel iw')
          have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel iw'); omega
        · rw [D.hpos_bot iw' qw' hqw1 hqw2] at hx1
          have hdm := D.hrow_bot iw' qw' hqw1 hqw2
          split_ifs at hdm <;> (rw [hx1, hrr_mod] at hdm; omega)

private theorem hedge_walk_col (r : Fin (4 * D.k - 1)) (c : Fin D.m) (q : ℕ)
    (hnot_cut : ¬ (r.1 = 2 * D.k - 1 ∧ D.isCutCol c = true))
    (hq1 : D.a₁ ⟨r.1 + 1, by omega⟩ c ≤ q) (hq2 : q < D.a₀ ⟨r.1, by omega⟩ c) :
    let hEL := (D.hP_path c).2.2.1
    have hq_e : q < (D.P c).edges.length := by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega
    ∃ W : List (ℕ × ℕ), ∃ hW : IsGridWalk D.R_grid D.C_grid W,
      W[0]'(List.length_pos_of_ne_nil hW.1) = D.pos ((D.P c).verts[q]'(by omega)) ∧
      W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW.1) Nat.one_pos) =
        D.pos ((D.P c).verts[q + 1]'(by omega)) ∧
      ∀ x ∈ W, x = D.pos ((D.P c).verts[q]'(by omega)) ∨
        x = D.pos ((D.P c).verts[q + 1]'(by omega)) ∨ D.I_prop (D.radEdge c q hq_e) x := by
  have hEL := (D.hP_path c).2.2.1
  have hq_e : q < (D.P c).edges.length := by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega
  have hx_same : D.xCoord ⟨r.1 + 1, by omega⟩ c = D.xCoord ⟨r.1, by omega⟩ c := by
    dsimp only [xCoord]
    by_cases h2k : 2 * D.k ≤ r.1
    · have h2k' : 2 * D.k ≤ r.1 + 1 := by omega
      simp only [h2k, h2k', ↓reduceIte]
    · by_cases h2k' : 2 * D.k ≤ r.1 + 1
      · have hr_gap : r.1 = 2 * D.k - 1 := by omega
        have huncut : D.isCutCol c = false := by cases hc' : D.isCutCol c; rfl; exact (hnot_cut ⟨hr_gap, hc'⟩).elim
        simp only [h2k, h2k', ↓reduceIte]; exact D.hxCoord_uncut c huncut
      · simp only [h2k, h2k', ↓reduceIte]
  let δ₁ := D.contactOffset ⟨r.1 + 1, by omega⟩ c (D.a₁ ⟨r.1 + 1, by omega⟩ c) (D.ha01 _ _) (le_refl _)
  let δ₂ := D.contactOffset ⟨r.1, by omega⟩ c (D.a₀ ⟨r.1, by omega⟩ c) (le_refl _) (D.ha01 _ _)
  have hpos_q : D.pos ((D.P c).verts[q]'(by omega)) =
      (D.ringRow ⟨r.1 + 1, by omega⟩ + (q - D.a₁ ⟨r.1 + 1, by omega⟩ c), D.xCoord ⟨r.1 + 1, by omega⟩ c * D.B + δ₁) := by
    by_cases hq_eq : q = D.a₁ ⟨r.1 + 1, by omega⟩ c
    · have hge : (D.P c).verts[q]'(by omega) = (D.P c).verts[D.a₁ ⟨r.1 + 1, by omega⟩ c]'(D.ha1lt _ _) := by
        congr 1
      have hsub : q - D.a₁ ⟨r.1 + 1, by omega⟩ c = 0 := by omega
      simp only [hge, hsub, Nat.add_zero]
      exact D.hpos_contact ⟨r.1 + 1, by omega⟩ c _ (D.ha01 _ _) (le_refl _)
    · exact D.hpos_col r c q (by omega) hq2
  by_cases hlast : q + 1 < D.a₀ ⟨r.1, by omega⟩ c
  · have hpos_q1 : D.pos ((D.P c).verts[q + 1]'(by omega)) =
        (D.ringRow ⟨r.1 + 1, by omega⟩ + (q + 1 - D.a₁ ⟨r.1 + 1, by omega⟩ c), D.xCoord ⟨r.1 + 1, by omega⟩ c * D.B + δ₁) :=
      D.hpos_col r c (q + 1) (by omega) hlast
    have hb1 := D.hpos_bound ((D.P c).verts[q]'(by omega))
    have hb2 := D.hpos_bound ((D.P c).verts[q + 1]'(by omega))
    refine ⟨[D.pos ((D.P c).verts[q]'(by omega)), D.pos ((D.P c).verts[q + 1]'(by omega))],
      ⟨by simp, fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hb1; exact hb2,
      fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; show GridAdj (D.pos ((D.P c).verts[q]'(by omega))) (D.pos ((D.P c).verts[q + 1]'(by omega)))
        rw [hpos_q, hpos_q1]; exact Or.inr ⟨rfl, Or.inl (by omega)⟩⟩,
      rfl, rfl, fun x hx => by simp at hx; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)⟩
  · have hq_last : q = D.a₀ ⟨r.1, by omega⟩ c - 1 := by omega
    have hpos_q1 : D.pos ((D.P c).verts[q + 1]'(by omega)) =
        (D.ringRow ⟨r.1, by omega⟩, D.xCoord ⟨r.1 + 1, by omega⟩ c * D.B + δ₂) := by
      have hge : (D.P c).verts[q + 1]'(by omega) = (D.P c).verts[D.a₀ ⟨r.1, by omega⟩ c]'(by
          have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega) := by congr 1; omega
      rw [hge, D.hpos_contact ⟨r.1, by omega⟩ c _ (le_refl _) (D.ha01 _ _), hx_same]
    let r₁ := D.ringRow ⟨r.1 + 1, by omega⟩ + (q - D.a₁ ⟨r.1 + 1, by omega⟩ c)
    let r₂ := D.ringRow ⟨r.1, by omega⟩
    let col₁ := D.xCoord ⟨r.1 + 1, by omega⟩ c * D.B + δ₁
    let col₂ := D.xCoord ⟨r.1 + 1, by omega⟩ c * D.B + δ₂
    have hstep_r := D.hringRow_step r
    have hbd := D.hB_rad c; have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c
    have hr1_lt_r2 : r₁ < r₂ := by dsimp only [r₁, r₂]; omega
    have hb1 := D.hpos_bound ((D.P c).verts[q]'(by omega))
    have hb2 := D.hpos_bound ((D.P c).verts[q + 1]'(by omega))
    rw [hpos_q] at hb1; rw [hpos_q1] at hb2
    dsimp only; rw [hpos_q, hpos_q1]
    refine ⟨lShapeWalk r₁ r₂ col₁ col₂, lShapeWalk_isGridWalk _ _ _ _ hr1_lt_r2 hb2.1 hb1.2 hb2.2,
      lShapeWalk_first _ _ _ _, lShapeWalk_last _ _ _ _ hr1_lt_r2, fun x hx => ?_⟩
    have hδ1_lt : δ₁ < D.B := D.hcontactOffset_lt ⟨r.1 + 1, by omega⟩ c _ (D.ha01 _ _) (le_refl _)
    have hδ2_lt : δ₂ < D.B := D.hcontactOffset_lt ⟨r.1, by omega⟩ c _ (le_refl _) (D.ha01 _ _)
    rcases (lShapeWalk_mem_iff r₁ r₂ col₁ col₂ hr1_lt_r2 x).mp hx with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · have hx1_gt : r₁ < x.1 := h3.1
      have hx1_lt : x.1 < r₂ := h3.2.1
      have hbox : D.boxOwner x = some (D.radEdge c q hq_e) := by
        have h := D.hbox_col r c x (by dsimp only [r₁] at hx1_gt; omega) hx1_lt
          (by rw [h3.2.2]; dsimp only [col₁]; omega)
          (by rw [h3.2.2]; dsimp only [col₁]; rw [Nat.add_mul, Nat.one_mul]; omega)
        rw [h]; congr 1; apply Fin.ext; dsimp only [radEdge]; congr 1; exact hq_last.symm
      right; right; refine ⟨fun w hw heqw => ?_, hbox⟩
      subst heqw
      rcases hw with ⟨rw', hrw'⟩ | ⟨rw', cw', qw', hqw1, hqw2, _, rfl⟩ | ⟨iw', qw', hqw, _, rfl⟩ | ⟨iw', qw', hqw1, hqw2, _, rfl⟩
      · rcases List.mem_iff_getElem.mp ((D.hR_mem_C rw' w).mpr hrw') with ⟨qw, hqw, rfl⟩
        have hqwL : qw < (D.C' rw').verts.length := D.hR_len rw' ▸ hqw
        rw [D.hpos_ring rw' qw hqwL] at hx1_gt hx1_lt; dsimp only [posRing, r₁, r₂] at hx1_gt hx1_lt
        rw [D.hringRow_eq_mul, D.hringRow_eq_mul] at hx1_gt hx1_lt; dsimp only at hx1_gt hx1_lt
        have hlt1 := Nat.lt_of_mul_lt_mul_right (show (4 * D.k - (r.1 + 1)) * D.B < (4 * D.k - rw'.1) * D.B by omega)
        have hlt2 := Nat.lt_of_mul_lt_mul_right (show (4 * D.k - rw'.1) * D.B < (4 * D.k - r.1) * D.B by omega)
        omega
      · rw [D.hpos_col rw' cw' qw' hqw1 hqw2] at hx1_gt hx1_lt h3; dsimp only [posCol, r₁, r₂] at hx1_gt hx1_lt h3
        have hbd' := D.hB_rad cw'; have := D.ha01 ⟨rw'.1, by omega⟩ cw'; have := D.ha1lt ⟨rw'.1, by omega⟩ cw'
        have hrw_eq : rw' = r := by
          have hstep' := D.hringRow_step rw'
          rw [D.hringRow_eq_mul, D.hringRow_eq_mul] at hx1_gt hx1_lt hstep'; dsimp only at hx1_gt hx1_lt hstep'
          have hlt1 := Nat.lt_of_mul_lt_mul_right (show (4 * D.k - (r.1 + 1)) * D.B < (4 * D.k - rw'.1) * D.B by omega)
          have hlt2 := Nat.lt_of_mul_lt_mul_right (show (4 * D.k - (rw'.1 + 1)) * D.B < (4 * D.k - r.1) * D.B by omega)
          exact Fin.ext (by omega)
        subst rw'
        have hco' := D.hcontactOffset_lt ⟨r.1 + 1, by omega⟩ cw' _ (D.ha01 _ _) (le_refl _)
        have hcw_eq : cw' = c := by
          have hcol_eq := h3.2.2; dsimp only [col₁] at hcol_eq
          have hlt1 := Nat.lt_of_mul_lt_mul_right (show D.xCoord ⟨r.1 + 1, by omega⟩ cw' * D.B < (D.xCoord ⟨r.1 + 1, by omega⟩ c + 1) * D.B by rw [Nat.add_mul, Nat.one_mul]; omega)
          have hlt2 := Nat.lt_of_mul_lt_mul_right (show D.xCoord ⟨r.1 + 1, by omega⟩ c * D.B < (D.xCoord ⟨r.1 + 1, by omega⟩ cw' + 1) * D.B by rw [Nat.add_mul, Nat.one_mul]; omega)
          exact D.hxCoord_inj ⟨r.1 + 1, by omega⟩ (by omega)
        subst cw'; omega
      · rw [D.hpos_top iw' qw' hqw] at hx1_gt; dsimp only [posTop, r₁, ringRow] at hx1_gt
        have := D.hB_rad (D.newSel iw'); have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel iw')
        have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel iw'); omega
      · rw [D.hpos_bot iw' qw' hqw1 hqw2] at hx1_lt; dsimp only [posBot, r₂, R_grid] at hx1_lt
        have hrr_le : D.ringRow ⟨r.1, by omega⟩ ≤ D.ringRow ⟨0, D.h4k⟩ := by
          rw [D.hringRow_eq_mul, D.hringRow_eq_mul]; exact Nat.mul_le_mul_right D.B (show 4 * D.k - r.1 ≤ 4 * D.k - 0 by omega)
        split_ifs at hx1_lt
        · omega
        · have h1 : D.ringRow ⟨0, D.h4k⟩ ≤ (4 * D.k + 1) * D.B := by
            rw [D.hringRow_eq_mul]; exact Nat.mul_le_mul_right D.B (by omega)
          omega
    · have hx2_in : D.xCoord ⟨r.1 + 1, by omega⟩ c * D.B ≤ x.2 ∧ x.2 < (D.xCoord ⟨r.1 + 1, by omega⟩ c + 1) * D.B := by
        have h2' := h4.2; dsimp only [col₁, col₂] at h2'
        rw [Nat.add_mul, Nat.one_mul]; split_ifs at h2' <;> omega
      have hbox : D.boxOwner x = some (D.radEdge c q hq_e) := by
        have h := D.hbox_col r c x (by rw [h4.1]; dsimp only [r₂]; omega) (by rw [h4.1]; dsimp only [r₂]; omega)
          hx2_in.1 hx2_in.2
        rw [h]; congr 1; apply Fin.ext; dsimp only [radEdge]; congr 1; exact hq_last.symm
      right; right; refine ⟨fun w hw heqw => ?_, hbox⟩
      subst heqw
      have hx_mod : (D.pos w).1 % D.B = D.B - 1 := by
        rw [h4.1]; dsimp only [r₂]
        have h1 : D.ringRow ⟨r.1, by omega⟩ - 1 = (4 * D.k - 1 - r.1) * D.B + (D.B - 1) := by
          dsimp only [ringRow]; have := D.hB_pos; omega
        rw [h1]; exact (D.hdiv_mod _ (D.B - 1) (by have := D.hB_pos; omega)).2
      rcases hw with ⟨rw', hrw'⟩ | ⟨rw', cw', qw', hqw1, hqw2, _, rfl⟩ | ⟨iw', qw', hqw, _, rfl⟩ | ⟨iw', qw', hqw1, hqw2, _, rfl⟩
      · rcases List.mem_iff_getElem.mp ((D.hR_mem_C rw' w).mpr hrw') with ⟨qw, hqw, rfl⟩
        have hqwL : qw < (D.C' rw').verts.length := D.hR_len rw' ▸ hqw
        rw [D.hpos_ring rw' qw hqwL] at hx_mod; have := (D.hrow_ring rw' qw).2
        have hB4 : 4 ≤ D.B := by dsimp only [B]; omega
        omega
      · rw [D.hpos_col rw' cw' qw' hqw1 hqw2] at hx_mod
        have := (D.hrow_col rw' cw' qw' hqw1 hqw2).2
        have := D.hB_rad cw'; have := D.ha01 ⟨rw'.1, by omega⟩ cw'; have := D.ha1lt ⟨rw'.1, by omega⟩ cw'; omega
      · rw [D.hpos_top iw' qw' hqw] at hx_mod
        have := (D.hrow_top iw' qw' hqw).2
        have := D.hB_rad (D.newSel iw'); have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel iw')
        have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel iw'); omega
      · rw [D.hpos_bot iw' qw' hqw1 hqw2] at hx_mod
        have hdm := D.hrow_bot iw' qw' hqw1 hqw2
        have := D.hB_rad (D.oldSel iw'); have := D.ha0_0_lt (D.oldSel iw')
        have hB4 : 4 ≤ D.B := by dsimp only [B]; omega
        split_ifs at hdm <;> omega

private theorem hedge_walk_top (i : Fin (2 * D.k)) (q : ℕ)
    (hq_lt : q < D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)) :
    let hEL := (D.hP_path (D.newSel i)).2.2.1
    have hq_e : q < (D.P (D.newSel i)).edges.length := by
      have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
      have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega
    ∃ W : List (ℕ × ℕ), ∃ hW : IsGridWalk D.R_grid D.C_grid W,
      W[0]'(List.length_pos_of_ne_nil hW.1) = D.pos ((D.P (D.newSel i)).verts[q]'(by omega)) ∧
      W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW.1) Nat.one_pos) =
        D.pos ((D.P (D.newSel i)).verts[q + 1]'(by omega)) ∧
      ∀ x ∈ W, x = D.pos ((D.P (D.newSel i)).verts[q]'(by omega)) ∨
        x = D.pos ((D.P (D.newSel i)).verts[q + 1]'(by omega)) ∨ D.I_prop (D.radEdge (D.newSel i) q hq_e) x := by
  have hEL := (D.hP_path (D.newSel i)).2.2.1
  have hq_e : q < (D.P (D.newSel i)).edges.length := by
    have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
    have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega
  have hpos_q := D.hpos_top i q hq_lt
  by_cases hlast : q + 1 < D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
  · have hpos_q1 := D.hpos_top i (q + 1) hlast
    have hb1 := D.hpos_bound ((D.P (D.newSel i)).verts[q]'(by omega))
    have hb2 := D.hpos_bound ((D.P (D.newSel i)).verts[q + 1]'(by omega))
    refine ⟨[D.pos ((D.P (D.newSel i)).verts[q]'(by omega)), D.pos ((D.P (D.newSel i)).verts[q + 1]'(by omega))],
      ⟨by simp, fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hb1; exact hb2,
      fun j hj => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; show GridAdj (D.pos ((D.P (D.newSel i)).verts[q]'(by omega))) (D.pos ((D.P (D.newSel i)).verts[q + 1]'(by omega)))
        rw [hpos_q, hpos_q1]; exact Or.inr ⟨rfl, Or.inl rfl⟩⟩,
      rfl, rfl, fun x hx => by simp at hx; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)⟩
  · have hq_last : q = D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i) - 1 := by omega
    let δ := D.contactOffset ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
      (D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)) (le_refl _) (D.ha01 _ _)
    have hrr_top : D.ringRow ⟨4 * D.k - 1, by have := D.hk; omega⟩ = D.B := by dsimp only [ringRow]; simp
    have hxc_top : D.xCoord ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i) = D.xTop (D.newSel i) := by
      dsimp only [xCoord]; simp [show 2 * D.k ≤ 4 * D.k - 1 by have := D.hk; omega]
    have hpos_q1 : D.pos ((D.P (D.newSel i)).verts[q + 1]'(by omega)) = (D.B, D.xTop (D.newSel i) * D.B + δ) := by
      have hge : (D.P (D.newSel i)).verts[q + 1]'(by omega) =
          (D.P (D.newSel i)).verts[D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)]'(by
            have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
            have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega) := by congr 1; omega
      rw [hge, D.hpos_contact ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i) _ (le_refl _) (D.ha01 _ _), hrr_top, hxc_top]
    have hbd := D.hB_rad (D.newSel i)
    have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
    have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
    have hq_lt_B : q < D.B := by omega
    have hb1 := D.hpos_bound ((D.P (D.newSel i)).verts[q]'(by omega))
    have hb2 := D.hpos_bound ((D.P (D.newSel i)).verts[q + 1]'(by omega))
    rw [hpos_q] at hb1; rw [hpos_q1] at hb2
    dsimp only; rw [hpos_q, hpos_q1]; dsimp only [posTop] at hb1 ⊢
    refine ⟨lShapeWalk q D.B (D.xTop (D.newSel i) * D.B) (D.xTop (D.newSel i) * D.B + δ),
      lShapeWalk_isGridWalk _ _ _ _ hq_lt_B hb2.1 hb1.2 hb2.2,
      lShapeWalk_first _ _ _ _, lShapeWalk_last _ _ _ _ hq_lt_B, fun x hx => ?_⟩
    rcases (lShapeWalk_mem_iff q D.B (D.xTop (D.newSel i) * D.B) (D.xTop (D.newSel i) * D.B + δ) hq_lt_B x).mp hx with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · have hbox : D.boxOwner x = some (D.radEdge (D.newSel i) q hq_e) := by
        have h := D.hbox_top i x h3.2.1 (by rw [h3.2.2]) (by rw [h3.2.2, Nat.add_mul, Nat.one_mul]; have := D.hB_pos; omega)
        rw [h]; congr 1; apply Fin.ext; dsimp only [radEdge]; congr 1; exact hq_last.symm
      right; right; refine ⟨fun w hw heqw => ?_, hbox⟩
      subst heqw
      rcases hw with ⟨rw', hrw'⟩ | ⟨rw', cw', qw', hqw1, hqw2, _, rfl⟩ | ⟨iw', qw', hqw, _, rfl⟩ | ⟨iw', qw', hqw1, hqw2, _, rfl⟩
      · rcases List.mem_iff_getElem.mp ((D.hR_mem_C rw' w).mpr hrw') with ⟨qw, hqw, rfl⟩
        have hqwL : qw < (D.C' rw').verts.length := D.hR_len rw' ▸ hqw
        rw [D.hpos_ring rw' qw hqwL] at h3; dsimp only [posRing, ringRow] at h3; omega
      · rw [D.hpos_col rw' cw' qw' hqw1 hqw2] at h3; dsimp only [posCol, ringRow] at h3; omega
      · rw [D.hpos_top iw' qw' hqw] at h3; dsimp only [posTop] at h3
        have hi_eq : iw' = i := D.hnew_inj (D.hxTop_inj (Nat.eq_of_mul_eq_mul_right D.hB_pos h3.2.2))
        subst iw'; omega
      · rw [D.hpos_bot iw' qw' hqw1 hqw2] at h3; dsimp only [posBot, ringRow, R_grid] at h3
        split_ifs at h3
        · omega
        · have : D.B ≤ (4 * D.k + 1) * D.B := Nat.le_mul_of_pos_left D.B (by have := D.hk; omega); omega
    · have hδ_lt : δ < D.B := D.hcontactOffset_lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i) _ (le_refl _) (D.ha01 _ _)
      have hle_c : D.xTop (D.newSel i) * D.B ≤ D.xTop (D.newSel i) * D.B + δ := Nat.le_add_right _ _
      have hx2 := h4.2; simp only [hle_c, ↓reduceIte] at hx2
      have hbox : D.boxOwner x = some (D.radEdge (D.newSel i) q hq_e) := by
        have h := D.hbox_top i x (by rw [h4.1]; have := D.hB_pos; omega) hx2.1 (by rw [Nat.add_mul, Nat.one_mul]; omega)
        rw [h]; congr 1; apply Fin.ext; dsimp only [radEdge]; congr 1; exact hq_last.symm
      right; right; refine ⟨fun w hw heqw => ?_, hbox⟩
      subst heqw
      rcases hw with ⟨rw', hrw'⟩ | ⟨rw', cw', qw', hqw1, hqw2, _, rfl⟩ | ⟨iw', qw', hqw, _, rfl⟩ | ⟨iw', qw', hqw1, hqw2, _, rfl⟩
      · rcases List.mem_iff_getElem.mp ((D.hR_mem_C rw' w).mpr hrw') with ⟨qw, hqw, rfl⟩
        have hqwL : qw < (D.C' rw').verts.length := D.hR_len rw' ▸ hqw
        rw [D.hpos_ring rw' qw hqwL] at h4; dsimp only [posRing, ringRow] at h4; omega
      · rw [D.hpos_col rw' cw' qw' hqw1 hqw2] at h4; dsimp only [posCol, ringRow] at h4; omega
      · rw [D.hpos_top iw' qw' hqw] at h4; dsimp only [posTop] at h4
        have := D.hB_rad (D.newSel iw'); have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel iw')
        have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel iw'); omega
      · rw [D.hpos_bot iw' qw' hqw1 hqw2] at h4; dsimp only [posBot, ringRow, R_grid] at h4
        split_ifs at h4
        · omega
        · have : D.B ≤ (4 * D.k + 1) * D.B := Nat.le_mul_of_pos_left D.B (by have := D.hk; omega); omega

private theorem hedge_walk_bot (i : Fin (2 * D.k)) (q : ℕ)
    (hq1 : D.a₁ ⟨0, D.h4k⟩ (D.oldSel i) ≤ q) (hq2 : q < D.a₀_0 (D.oldSel i)) :
    let hEL := (D.hP_path (D.oldSel i)).2.2.1
    have hq_e : q < (D.P (D.oldSel i)).edges.length := by have := D.ha0_0_lt (D.oldSel i); omega
    ∃ W : List (ℕ × ℕ), ∃ hW : IsGridWalk D.R_grid D.C_grid W,
      W[0]'(List.length_pos_of_ne_nil hW.1) = D.pos ((D.P (D.oldSel i)).verts[q]'(by omega)) ∧
      W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW.1) Nat.one_pos) =
        D.pos ((D.P (D.oldSel i)).verts[q + 1]'(by omega)) ∧
      ∀ x ∈ W, x = D.pos ((D.P (D.oldSel i)).verts[q]'(by omega)) ∨
        x = D.pos ((D.P (D.oldSel i)).verts[q + 1]'(by omega)) ∨ D.I_prop (D.radEdge (D.oldSel i) q hq_e) x := by
  have hEL := (D.hP_path (D.oldSel i)).2.2.1
  have hq_e : q < (D.P (D.oldSel i)).edges.length := by have := D.ha0_0_lt (D.oldSel i); omega
  let δ := D.contactOffset ⟨0, D.h4k⟩ (D.oldSel i) (D.a₁ ⟨0, D.h4k⟩ (D.oldSel i)) (D.ha01 _ _) (le_refl _)
  have hxc_bot : D.xCoord ⟨0, D.h4k⟩ (D.oldSel i) = D.xBot (D.oldSel i) := by
    dsimp only [xCoord]; simp [show ¬ (2 * D.k ≤ 0) by have := D.hk; omega]
  have hpos_q : D.pos ((D.P (D.oldSel i)).verts[q]'(by omega)) =
      (D.ringRow ⟨0, D.h4k⟩ + (q - D.a₁ ⟨0, D.h4k⟩ (D.oldSel i)), D.xBot (D.oldSel i) * D.B + δ) := by
    by_cases hq_eq : q = D.a₁ ⟨0, D.h4k⟩ (D.oldSel i)
    · have hge : (D.P (D.oldSel i)).verts[q]'(by omega) = (D.P (D.oldSel i)).verts[D.a₁ ⟨0, D.h4k⟩ (D.oldSel i)]'(D.ha1lt _ _) := by
        congr 1
      have hsub : q - D.a₁ ⟨0, D.h4k⟩ (D.oldSel i) = 0 := by omega
      rw [hge, hsub, Nat.add_zero, D.hpos_contact ⟨0, D.h4k⟩ (D.oldSel i) _ (D.ha01 _ _) (le_refl _), hxc_bot]
    · rw [D.hpos_bot i q (by omega) (by omega)]; dsimp only [posBot]; simp only [hq2, ↓reduceIte]; rfl
  by_cases hlast : q + 1 < D.a₀_0 (D.oldSel i)
  · have hpos_q1 : D.pos ((D.P (D.oldSel i)).verts[q + 1]'(by omega)) =
        (D.ringRow ⟨0, D.h4k⟩ + (q + 1 - D.a₁ ⟨0, D.h4k⟩ (D.oldSel i)), D.xBot (D.oldSel i) * D.B + δ) := by
      rw [D.hpos_bot i (q + 1) (by omega) (by omega)]; dsimp only [posBot]; simp only [hlast, ↓reduceIte]; rfl
    have hb1 := D.hpos_bound ((D.P (D.oldSel i)).verts[q]'(by omega))
    have hb2 := D.hpos_bound ((D.P (D.oldSel i)).verts[q + 1]'(by omega))
    refine ⟨[D.pos ((D.P (D.oldSel i)).verts[q]'(by omega)), D.pos ((D.P (D.oldSel i)).verts[q + 1]'(by omega))],
      ⟨by simp, fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hb1; exact hb2,
      fun j hj => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; show GridAdj (D.pos ((D.P (D.oldSel i)).verts[q]'(by omega))) (D.pos ((D.P (D.oldSel i)).verts[q + 1]'(by omega)))
        rw [hpos_q, hpos_q1]; exact Or.inr ⟨rfl, Or.inl (by omega)⟩⟩,
      rfl, rfl, fun x hx => by simp at hx; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)⟩
  · have hq_last : q = D.a₀_0 (D.oldSel i) - 1 := by omega
    have hpos_q1 : D.pos ((D.P (D.oldSel i)).verts[q + 1]'(by omega)) = (D.R_grid - 1, D.xBot (D.oldSel i) * D.B) := by
      rw [D.hpos_bot i (q + 1) (by omega) (by omega)]; dsimp only [posBot]; simp only [hlast, ↓reduceIte]
    let r₁ := D.ringRow ⟨0, D.h4k⟩ + (q - D.a₁ ⟨0, D.h4k⟩ (D.oldSel i))
    let r₂ := D.R_grid - 1
    have hbd := D.hB_rad (D.oldSel i); have := D.ha0_0_lt (D.oldSel i)
    have hrr0 : D.ringRow ⟨0, D.h4k⟩ = 4 * D.k * D.B := by rw [D.hringRow_eq_mul]; simp
    have hr2_eq : r₂ = 4 * D.k * D.B + D.B + 1 := by
      dsimp only [r₂, R_grid]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hr1_lt_r2 : r₁ < r₂ := by dsimp only [r₁]; rw [hrr0, hr2_eq]; omega
    have hb1 := D.hpos_bound ((D.P (D.oldSel i)).verts[q]'(by omega))
    have hb2 := D.hpos_bound ((D.P (D.oldSel i)).verts[q + 1]'(by omega))
    rw [hpos_q] at hb1; rw [hpos_q1] at hb2
    dsimp only; rw [hpos_q, hpos_q1]
    refine ⟨lShapeWalk r₁ r₂ (D.xBot (D.oldSel i) * D.B + δ) (D.xBot (D.oldSel i) * D.B),
      lShapeWalk_isGridWalk _ _ _ _ hr1_lt_r2 hb2.1 hb1.2 hb2.2,
      lShapeWalk_first _ _ _ _, lShapeWalk_last _ _ _ _ hr1_lt_r2, fun x hx => ?_⟩
    have hδ_lt : δ < D.B := D.hcontactOffset_lt ⟨0, D.h4k⟩ (D.oldSel i) _ (D.ha01 _ _) (le_refl _)
    have hrr_le : ∀ r' : Fin (4 * D.k), D.ringRow r' ≤ 4 * D.k * D.B := fun r' => by
      rw [D.hringRow_eq_mul]; exact Nat.mul_le_mul_right D.B (by omega)
    rcases (lShapeWalk_mem_iff r₁ r₂ (D.xBot (D.oldSel i) * D.B + δ) (D.xBot (D.oldSel i) * D.B) hr1_lt_r2 x).mp hx with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · have hbox : D.boxOwner x = some (D.radEdge (D.oldSel i) q hq_e) := by
        have h := D.hbox_bot i x (by dsimp only [r₁] at h3; omega) h3.2.1
          (by rw [h3.2.2]; omega) (by rw [h3.2.2, Nat.add_mul, Nat.one_mul]; omega)
        rw [h]; congr 1; apply Fin.ext; dsimp only [radEdge]; congr 1; exact hq_last.symm
      right; right; refine ⟨fun w hw heqw => ?_, hbox⟩
      subst heqw
      rcases hw with ⟨rw', hrw'⟩ | ⟨rw', cw', qw', hqw1, hqw2, _, rfl⟩ | ⟨iw', qw', hqw, _, rfl⟩ | ⟨iw', qw', hqw1, hqw2, _, rfl⟩
      · rcases List.mem_iff_getElem.mp ((D.hR_mem_C rw' w).mpr hrw') with ⟨qw, hqw, rfl⟩
        have hqwL : qw < (D.C' rw').verts.length := D.hR_len rw' ▸ hqw
        rw [D.hpos_ring rw' qw hqwL] at h3; dsimp only [posRing, r₁] at h3
        have := hrr_le rw'; rw [hrr0] at h3; omega
      · rw [D.hpos_col rw' cw' qw' hqw1 hqw2] at h3; dsimp only [posCol, r₁] at h3
        have := D.hB_rad cw'; have := D.ha01 ⟨rw'.1, by omega⟩ cw'; have := D.ha1lt ⟨rw'.1, by omega⟩ cw'
        have := D.hringRow_step rw'; have := hrr_le ⟨rw'.1, by omega⟩; rw [hrr0] at h3; omega
      · rw [D.hpos_top iw' qw' hqw] at h3; dsimp only [posTop, r₁] at h3
        have := D.hB_rad (D.newSel iw'); have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel iw')
        have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel iw')
        have : D.B ≤ 4 * D.k * D.B := Nat.le_mul_of_pos_left D.B (by have := D.hk; omega); rw [hrr0] at h3; omega
      · rw [D.hpos_bot iw' qw' hqw1 hqw2] at h3; dsimp only [posBot, r₁, r₂] at h3
        split_ifs at h3 with hltw
        · have hco' := D.hcontactOffset_lt ⟨0, D.h4k⟩ (D.oldSel iw') _ (D.ha01 _ _) (le_refl _)
          have hi_eq : iw' = i := by
            have hlt1 := Nat.lt_of_mul_lt_mul_right (show D.xBot (D.oldSel iw') * D.B < (D.xBot (D.oldSel i) + 1) * D.B by rw [Nat.add_mul, Nat.one_mul]; omega)
            have hlt2 := Nat.lt_of_mul_lt_mul_right (show D.xBot (D.oldSel i) * D.B < (D.xBot (D.oldSel iw') + 1) * D.B by rw [Nat.add_mul, Nat.one_mul]; omega)
            exact D.hold_inj (D.hxBot_inj (by omega))
          subst iw'; omega
        · omega
    · have hx2_in : D.xBot (D.oldSel i) * D.B ≤ x.2 ∧ x.2 < (D.xBot (D.oldSel i) + 1) * D.B := by
        have h2' := h4.2; rw [Nat.add_mul, Nat.one_mul]; split_ifs at h2' <;> omega
      have hbox : D.boxOwner x = some (D.radEdge (D.oldSel i) q hq_e) := by
        have h := D.hbox_bot i x (by rw [h4.1, hr2_eq, hrr0]; have := D.hB_pos; omega)
          (by rw [h4.1]; dsimp only [r₂]; omega) hx2_in.1 hx2_in.2
        rw [h]; congr 1; apply Fin.ext; dsimp only [radEdge]; congr 1; exact hq_last.symm
      right; right; refine ⟨fun w hw heqw => ?_, hbox⟩
      subst heqw
      have hx_eq : (D.pos w).1 = 4 * D.k * D.B + D.B := by rw [h4.1, hr2_eq]; omega
      have hx_div : (D.pos w).1 / D.B = 4 * D.k + 1 ∧ (D.pos w).1 % D.B = 0 := by
        have h1 : 4 * D.k * D.B + D.B = (4 * D.k + 1) * D.B + 0 := by rw [Nat.add_mul, Nat.one_mul, Nat.add_zero]
        rw [hx_eq, h1]; exact D.hdiv_mod (4 * D.k + 1) 0 D.hB_pos
      rcases hw with ⟨rw', hrw'⟩ | ⟨rw', cw', qw', hqw1, hqw2, _, rfl⟩ | ⟨iw', qw', hqw, _, rfl⟩ | ⟨iw', qw', hqw1, hqw2, _, rfl⟩
      · rcases List.mem_iff_getElem.mp ((D.hR_mem_C rw' w).mpr hrw') with ⟨qw, hqw, rfl⟩
        have hqwL : qw < (D.C' rw').verts.length := D.hR_len rw' ▸ hqw
        rw [D.hpos_ring rw' qw hqwL] at hx_div; have := (D.hrow_ring rw' qw).1; omega
      · rw [D.hpos_col rw' cw' qw' hqw1 hqw2] at hx_div; have := (D.hrow_col rw' cw' qw' hqw1 hqw2).1; omega
      · rw [D.hpos_top iw' qw' hqw] at hx_div; have := (D.hrow_top iw' qw' hqw).1; omega
      · rw [D.hpos_bot iw' qw' hqw1 hqw2] at hx_div
        have hdm := D.hrow_bot iw' qw' hqw1 hqw2; split_ifs at hdm <;> omega

private theorem hedge_walk (e : Fin D.G.m) (he : e ∈ D.E_cut) (u v : ℕ) (hJ : Joins (D.G.edge e) u v) :
    ∃ W : List (ℕ × ℕ), ∃ hW : IsGridWalk D.R_grid D.C_grid W,
      W[0]'(List.length_pos_of_ne_nil hW.1) = D.pos u ∧
      W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW.1) Nat.one_pos) = D.pos v ∧
      ∀ x ∈ W, x = D.pos u ∨ x = D.pos v ∨ D.I_prop e x := by
  rcases Finset.mem_union.mp he with he123 | he4
  · rcases Finset.mem_union.mp he123 with he12 | he3
    · rcases Finset.mem_union.mp he12 with he1 | he2
      · rcases Finset.mem_biUnion.mp he1 with ⟨r, _, hre⟩
        rcases Finset.mem_image.mp hre with ⟨q, hq_f, rfl⟩
        rcases Finset.mem_filter.mp hq_f with ⟨hq_r, hq_ne⟩
        have hq_lt : q < (D.C' r).verts.length := Finset.mem_range.mp hq_r
        exact D.hedge_walk_sym (D.hringEdge_joins r q hq_lt) hJ (D.hedge_walk_ring r q hq_lt hq_ne)
      · rcases Finset.mem_biUnion.mp he2 with ⟨r, _, hre⟩
        rcases Finset.mem_biUnion.mp hre with ⟨c, _, hce⟩
        by_cases hcut : r.1 = 2 * D.k - 1 ∧ D.isCutCol c = true
        · simp [hcut] at hce
        · simp only [hcut, ↓reduceIte, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hce
          rcases hce with ⟨q, hq_ico, rfl⟩
          rcases Finset.mem_Ico.mp hq_ico with ⟨hq1, hq2⟩
          exact D.hedge_walk_sym (D.hradEdge_joins c q _) hJ (D.hedge_walk_col r c q hcut hq1 hq2)
    · rcases Finset.mem_biUnion.mp he3 with ⟨i, _, hie⟩
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hie
      rcases hie with ⟨q, hq_r, rfl⟩
      exact D.hedge_walk_sym (D.hradEdge_joins (D.newSel i) q _) hJ
        (D.hedge_walk_top i q (Finset.mem_range.mp hq_r))
  · rcases Finset.mem_biUnion.mp he4 with ⟨i, _, hie⟩
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hie
    rcases hie with ⟨q, hq_ico, rfl⟩
    rcases Finset.mem_Ico.mp hq_ico with ⟨hq1, hq2⟩
    exact D.hedge_walk_sym (D.hradEdge_joins (D.oldSel i) q _) hJ (D.hedge_walk_bot i q hq1 hq2)

public theorem mem_V_cut_of_mem_E_cut (e : Fin D.G.m) (he : e ∈ D.E_cut) (w : ℕ)
    (hw : w = (D.G.edge e).1 ∨ w = (D.G.edge e).2) : D.V_cut w := by
  have hmem_pair : ∀ {a b : ℕ}, Joins (D.G.edge e) a b → D.V_cut a → D.V_cut b → D.V_cut w := by
    intro a b hJ ha hb
    rcases hw with rfl | rfl <;> rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h1 ▸ ha; exact h1 ▸ hb; exact h2 ▸ hb; exact h2 ▸ ha]
  rcases Finset.mem_union.mp he with he123 | he4
  · rcases Finset.mem_union.mp he123 with he12 | he3
    · rcases Finset.mem_union.mp he12 with he1 | he2
      · rcases Finset.mem_biUnion.mp he1 with ⟨r, _, hre⟩
        rcases Finset.mem_image.mp hre with ⟨q, hq_f, rfl⟩
        have hq_lt := Finset.mem_range.mp (Finset.mem_filter.mp hq_f).1
        exact hmem_pair (D.hringEdge_joins r q hq_lt)
          (Or.inl ⟨r, (D.hR_mem_C r _).mp (List.getElem_mem _)⟩)
          (Or.inl ⟨r, (D.hR_mem_C r _).mp (List.getElem_mem _)⟩)
      · rcases Finset.mem_biUnion.mp he2 with ⟨r, _, hre⟩
        rcases Finset.mem_biUnion.mp hre with ⟨c, _, hce⟩
        by_cases hcut : r.1 = 2 * D.k - 1 ∧ D.isCutCol c = true
        · simp [hcut] at hce
        · simp only [hcut, ↓reduceIte, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hce
          rcases hce with ⟨q, hq_ico, rfl⟩
          rcases Finset.mem_Ico.mp hq_ico with ⟨hq1, hq2⟩
          have haV_q : D.V_cut ((D.P c).verts[q]'(by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega)) := by
            by_cases h : q = D.a₁ ⟨r.1 + 1, by omega⟩ c
            · exact Or.inl ⟨⟨r.1 + 1, by omega⟩, (D.haV ⟨r.1 + 1, by omega⟩ c ⟨q, by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega⟩).mpr (show D.a₀ ⟨r.1 + 1, by omega⟩ c ≤ q ∧ q ≤ D.a₁ ⟨r.1 + 1, by omega⟩ c by have := D.ha01 ⟨r.1 + 1, by omega⟩ c; omega)⟩
            · exact Or.inr (Or.inl ⟨r, c, q, by omega, hq2, by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega, rfl⟩)
          have haV_q1 : D.V_cut ((D.P c).verts[q + 1]'(by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega)) := by
            by_cases h : q + 1 < D.a₀ ⟨r.1, by omega⟩ c
            · exact Or.inr (Or.inl ⟨r, c, q + 1, by omega, h, by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega, rfl⟩)
            · exact Or.inl ⟨⟨r.1, by omega⟩, (D.haV ⟨r.1, by omega⟩ c ⟨q + 1, by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega⟩).mpr (show D.a₀ ⟨r.1, by omega⟩ c ≤ q + 1 ∧ q + 1 ≤ D.a₁ ⟨r.1, by omega⟩ c by have := D.ha01 ⟨r.1, by omega⟩ c; omega)⟩
          exact hmem_pair (D.hradEdge_joins c q _) haV_q haV_q1
    · rcases Finset.mem_biUnion.mp he3 with ⟨i, _, hie⟩
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hie
      rcases hie with ⟨q, hq_r, rfl⟩
      have hq_lt := Finset.mem_range.mp hq_r
      have haV_q : D.V_cut ((D.P (D.newSel i)).verts[q]'(by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega)) :=
        Or.inr (Or.inr (Or.inl ⟨i, q, hq_lt, by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega, rfl⟩))
      have haV_q1 : D.V_cut ((D.P (D.newSel i)).verts[q + 1]'(by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega)) := by
        by_cases h : q + 1 < D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
        · exact Or.inr (Or.inr (Or.inl ⟨i, q + 1, h, by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega, rfl⟩))
        · exact Or.inl ⟨⟨4 * D.k - 1, by have := D.hk; omega⟩, (D.haV ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i) ⟨q + 1, by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega⟩).mpr (show D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i) ≤ q + 1 ∧ q + 1 ≤ D.a₁ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i) by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega)⟩
      exact hmem_pair (D.hradEdge_joins (D.newSel i) q _) haV_q haV_q1
  · rcases Finset.mem_biUnion.mp he4 with ⟨i, _, hie⟩
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hie
    rcases hie with ⟨q, hq_ico, rfl⟩
    rcases Finset.mem_Ico.mp hq_ico with ⟨hq1, hq2⟩
    have haV_q : D.V_cut ((D.P (D.oldSel i)).verts[q]'(by have := D.ha0_0_lt (D.oldSel i); omega)) := by
      by_cases h : q = D.a₁ ⟨0, D.h4k⟩ (D.oldSel i)
      · exact Or.inl ⟨⟨0, D.h4k⟩, (D.haV ⟨0, D.h4k⟩ (D.oldSel i) ⟨q, by have := D.ha0_0_lt (D.oldSel i); omega⟩).mpr (show D.a₀ ⟨0, D.h4k⟩ (D.oldSel i) ≤ q ∧ q ≤ D.a₁ ⟨0, D.h4k⟩ (D.oldSel i) by have := D.ha01 ⟨0, D.h4k⟩ (D.oldSel i); omega)⟩
      · exact Or.inr (Or.inr (Or.inr ⟨i, q, by omega, by omega, by have := D.ha0_0_lt (D.oldSel i); omega, rfl⟩))
    have haV_q1 : D.V_cut ((D.P (D.oldSel i)).verts[q + 1]'(by have := D.ha0_0_lt (D.oldSel i); omega)) :=
      Or.inr (Or.inr (Or.inr ⟨i, q + 1, by omega, by omega, by have := D.ha0_0_lt (D.oldSel i); omega, rfl⟩))
    exact hmem_pair (D.hradEdge_joins (D.oldSel i) q _) haV_q haV_q1

public theorem mem_V_cut_of_mem_path {P_l : Path}
    (hP : P_l.IsPathIn D.G {v | v < D.G.n} {e | ∃ h : e < D.G.m, ⟨e, h⟩ ∈ D.E_cut})
    (hfirst : D.V_cut P_l.first) {v : ℕ} (hv : v ∈ P_l.verts) : D.V_cut v := by
  rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
  have hEL := hP.2.2.1
  by_cases h0 : idx = 0
  · subst h0
    have hf : P_l.verts[0]'hidx = P_l.first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hidx]; rfl
    exact hf ▸ hfirst
  · have hlt' : idx - 1 < P_l.edges.length := by omega
    obtain ⟨helt, ⟨_, he_mem⟩, hJ⟩ := hP.2.2.2.2 ⟨idx - 1, hlt'⟩
    rw [List.getD_eq_getElem _ _ (by omega : idx - 1 < P_l.verts.length),
        List.getD_eq_getElem _ _ (by omega : idx - 1 + 1 < P_l.verts.length)] at hJ
    have hge : P_l.verts[idx - 1 + 1]'(by omega) = P_l.verts[idx]'hidx := by congr 1; omega
    rw [hge] at hJ
    exact D.mem_V_cut_of_mem_E_cut ⟨P_l.edges[idx - 1]'hlt', helt⟩ he_mem _
      (by rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2.symm; exact Or.inl h1.symm)

private theorem perm_eq_id (L : Fin (2 * D.k) → Path) (π : Equiv.Perm (Fin (2 * D.k)))
    (hL_path : ∀ i, (L i).IsPathIn D.G {v | v < D.G.n} {e | ∃ h : e < D.G.m, ⟨e, h⟩ ∈ D.E_cut})
    (hL_disj : ∀ i j, i ≠ j → Disjoint {v | v ∈ (L i).verts} {v | v ∈ (L j).verts})
    (hL_ends : ∀ i, (L i).first = D.xNew i ∧ (L i).last = D.yOld (π i)) :
    ∀ i : Fin (2 * D.k), π i = i := by
  have hL_Vcut : ∀ i v, v ∈ (L i).verts → D.V_cut v := fun i v hv =>
    D.mem_V_cut_of_mem_path (hL_path i) (by
      rw [(hL_ends i).1]; dsimp only [xNew]
      have hp := List.length_pos_of_ne_nil (D.hP_path (D.newSel i)).1
      have hf : (D.P (D.newSel i)).verts[0]'hp = (D.P (D.newSel i)).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl
      exact Or.inr (Or.inr (Or.inl ⟨i, 0, D.ha0_pos ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i), hp, hf⟩))) hv
  have hW_ex : ∀ i : Fin (2 * D.k), ∃ W : List (ℕ × ℕ), ∃ hW : IsGridWalk D.R_grid D.C_grid W,
      W[0]'(List.length_pos_of_ne_nil hW.1) = (0, D.xTop (D.newSel i) * D.B) ∧
      W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW.1) Nat.one_pos) = (D.R_grid - 1, D.xBot (D.oldSel (π i)) * D.B) ∧
      ∀ x ∈ W, (∃ v ∈ (L i).verts, x = D.pos v) ∨ ∃ idx : Fin (L i).edges.length,
        D.I_prop ⟨(L i).edges[idx], ((hL_path i).2.2.2.2 idx).1⟩ x := fun i => by
    have hEL := (hL_path i).2.2.1
    have hpos_len := List.length_pos_of_ne_nil (hL_path i).1
    suffices hsuff : ∀ t (ht : t ≤ (L i).edges.length),
        ∃ W : List (ℕ × ℕ), ∃ hW : IsGridWalk D.R_grid D.C_grid W,
          W[0]'(List.length_pos_of_ne_nil hW.1) = D.pos ((L i).verts[0]'hpos_len) ∧
          W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW.1) Nat.one_pos) =
            D.pos ((L i).verts[t]'(by omega)) ∧
          ∀ x ∈ W, (∃ v ∈ (L i).verts, x = D.pos v) ∨ ∃ idx : Fin (L i).edges.length,
            D.I_prop ⟨(L i).edges[idx], ((hL_path i).2.2.2.2 idx).1⟩ x by
      obtain ⟨W, hW, hs, he, hmem⟩ := hsuff (L i).edges.length (le_refl _)
      have hf : (L i).verts[0]'hpos_len = D.xNew i := by
        rw [← (hL_ends i).1]; unfold Path.first
        rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_len]; rfl
      have hl : (L i).verts[(L i).edges.length]'(by omega) = D.yOld (π i) := by
        rw [← (hL_ends i).2]; unfold Path.last
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by omega : (L i).verts.length - 1 < (L i).verts.length)]
        simp only [Option.getD_some]; congr 1; omega
      exact ⟨W, hW, hs.trans (by rw [hf, D.hpos_xNew i]), he.trans (by rw [hl, D.hpos_yOld (π i)]), hmem⟩
    intro t; induction t with
    | zero =>
      intro _
      refine ⟨[D.pos ((L i).verts[0]'hpos_len)], ⟨by simp, fun u hu => by simp at hu; subst hu; exact D.hpos_bound _,
        fun j hj => by simp at hj⟩, rfl, rfl, fun x hx => by simp at hx; exact Or.inl ⟨_, List.getElem_mem hpos_len, hx⟩⟩
    | succ t ih =>
      intro ht
      obtain ⟨W₁, hW₁, hs₁, he₁, hmem₁⟩ := ih (by omega)
      have hte : t < (L i).edges.length := by omega
      obtain ⟨hlt, ⟨_, he_mem⟩, hJ⟩ := (hL_path i).2.2.2.2 ⟨t, hte⟩
      rw [List.getD_eq_getElem _ _ (by omega : t < (L i).verts.length),
          List.getD_eq_getElem _ _ (by omega : t + 1 < (L i).verts.length)] at hJ
      obtain ⟨W₂, hW₂, hs₂, he₂, hmem₂⟩ := D.hedge_walk ⟨(L i).edges[t]'hte, hlt⟩ he_mem _ _ hJ
      have hjoin : W₁[W₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW₁.1) Nat.one_pos) =
          W₂[0]'(List.length_pos_of_ne_nil hW₂.1) := he₁.trans hs₂.symm
      refine ⟨gridWalkAppend W₁ W₂, gridWalkAppend_isGridWalk hW₁ hW₂ hjoin,
        (gridWalkAppend_first hW₁.1).trans hs₁,
        (gridWalkAppend_last hW₁.1 hW₂.1 hjoin).trans he₂, fun x hx => ?_⟩
      rcases (gridWalkAppend_mem_iff hW₁.1 hW₂.1 hjoin x).mp hx with hx1 | hx2
      · exact hmem₁ x hx1
      · rcases hmem₂ x hx2 with rfl | rfl | hI'
        · exact Or.inl ⟨(L i).verts[t]'(by omega), List.getElem_mem _, rfl⟩
        · exact Or.inl ⟨(L i).verts[t + 1]'(by omega), List.getElem_mem _, rfl⟩
        · exact Or.inr ⟨⟨t, hte⟩, hI'⟩
  choose W hW hW_start hW_end hW_mem using hW_ex
  have hW_disj : ∀ i j : Fin (2 * D.k), i ≠ j → ∀ x ∈ W i, x ∉ W j := by
    intro i j hij x hxi hxj
    rcases hW_mem i x hxi with ⟨vi, hvi, rfl⟩ | ⟨idxi, hIi⟩
    · rcases hW_mem j _ hxj with ⟨vj, hvj, hpeq⟩ | ⟨idxj, hIj⟩
      · have hveq : vi = vj := D.hpos_inj vi vj (hL_Vcut i vi hvi) (hL_Vcut j vj hvj) hpeq
        exact Set.disjoint_left.mp (hL_disj i j hij) hvi (hveq ▸ hvj)
      · exact hIj.1 vi (hL_Vcut i vi hvi) rfl
    · rcases hW_mem j x hxj with ⟨vj, hvj, rfl⟩ | ⟨idxj, hIj⟩
      · exact hIi.1 vj (hL_Vcut j vj hvj) rfl
      · have he_eq : (⟨(L i).edges[idxi], ((hL_path i).2.2.2.2 idxi).1⟩ : Fin D.G.m) =
            ⟨(L j).edges[idxj], ((hL_path j).2.2.2.2 idxj).1⟩ :=
          Option.some.inj (hIi.2.symm.trans hIj.2)
        have hELi := (hL_path i).2.2.1
        have hELj := (hL_path j).2.2.1
        have hJi := ((hL_path i).2.2.2.2 idxi).2.2
        have hJj := ((hL_path j).2.2.2.2 idxj).2.2
        rw [List.getD_eq_getElem _ _ (by omega : idxi.1 < (L i).verts.length),
            List.getD_eq_getElem _ _ (by omega : idxi.1 + 1 < (L i).verts.length)] at hJi
        rw [List.getD_eq_getElem _ _ (by omega : idxj.1 < (L j).verts.length),
            List.getD_eq_getElem _ _ (by omega : idxj.1 + 1 < (L j).verts.length)] at hJj
        have hedge_eq : D.G.edge ⟨(L i).edges[idxi], ((hL_path i).2.2.2.2 idxi).1⟩ =
            D.G.edge ⟨(L j).edges[idxj], ((hL_path j).2.2.2.2 idxj).1⟩ := congrArg D.G.edge he_eq
        rw [hedge_eq] at hJi
        have hv_share : (L i).verts[idxi.1]'(by omega) = (L j).verts[idxj.1]'(by omega) ∨
            (L i).verts[idxi.1]'(by omega) = (L j).verts[idxj.1 + 1]'(by omega) := by
          rcases hJi with ⟨a1, _⟩ | ⟨_, a2⟩ <;> rcases hJj with ⟨b1, b2⟩ | ⟨b1, b2⟩
          · exact Or.inl (a1.symm.trans b1)
          · exact Or.inr (a1.symm.trans b1)
          · exact Or.inr (a2.symm.trans b2)
          · exact Or.inl (a2.symm.trans b2)
        rcases hv_share with h | h <;>
          exact Set.disjoint_left.mp (hL_disj i j hij) (List.getElem_mem _) (h.symm ▸ List.getElem_mem _)
  have hc_mono : ∀ i j : Fin (2 * D.k), i < j → D.xTop (D.newSel i) * D.B < D.xTop (D.newSel j) * D.B :=
    fun i j hij => Nat.mul_lt_mul_of_pos_right (by
      have := D.hnew_mono i j hij; dsimp only [xTop]; split_ifs <;> omega) D.hB_pos
  have hd_mono : ∀ i j : Fin (2 * D.k), i < j → D.xBot (D.oldSel i) * D.B < D.xBot (D.oldSel j) * D.B :=
    fun i j hij => Nat.mul_lt_mul_of_pos_right (by
      have hmod : ((D.oldSel i).1 + D.m - D.d) % D.m < ((D.oldSel j).1 + D.m - D.d) % D.m := D.hold_mono i j hij
      have hxb_eq : ∀ t : Fin (2 * D.k), D.xBot (D.oldSel t) = D.d + ((D.oldSel t).1 + D.m - D.d) % D.m := fun t => by
        dsimp only [xBot]
        have := D.hd_lt; have := (D.oldSel t).2
        split_ifs with hle
        · have h1 : (D.oldSel t).1 + D.m - D.d = ((D.oldSel t).1 - D.d) + D.m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hxb_eq i, hxb_eq j]; omega) D.hB_pos
  exact grid_disjoint_walks_order (by dsimp only [R_grid]; omega)
    (fun i => D.xTop (D.newSel i) * D.B) (fun i => D.xBot (D.oldSel i) * D.B)
    hc_mono hd_mono W π hW hW_disj hW_start hW_end

/-- Any edge `e ∈ D.E_cut` incident to a vertex satisfying `D.isTopV` belongs to `D.E_top`. -/
public theorem mem_E_top_of_mem_E_cut_of_isTopV {e : Fin D.G.m} (he : e ∈ D.E_cut)
    {v : ℕ} (hv : D.isTopV v) (hinc : v = (D.G.edge e).1 ∨ v = (D.G.edge e).2) :
    e ∈ D.E_top := by
  have hmem_pair : ∀ {a b : ℕ} {P_a : Prop}, Joins (D.G.edge e) a b →
      (a = v → P_a) → (b = v → P_a) → P_a := by
    intro a b _ hJ ha hb
    rcases hinc with rfl | rfl <;> rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ha h1.symm
    · exact hb h1.symm
    · exact hb h2.symm
    · exact ha h2.symm
  rcases Finset.mem_union.mp he with he123 | he4
  · rcases Finset.mem_union.mp he123 with he12 | he3
    · rcases Finset.mem_union.mp he12 with he1 | he2
      · exfalso
        rcases Finset.mem_biUnion.mp he1 with ⟨r, _, hre⟩
        rcases Finset.mem_image.mp hre with ⟨q, hq_f, rfl⟩
        have hq_lt := Finset.mem_range.mp (Finset.mem_filter.mp hq_f).1
        have hvR : D.isRingV v := hmem_pair (D.hringEdge_joins r q hq_lt)
          (fun h => ⟨r, (D.hR_mem_C r _).mp (h ▸ List.getElem_mem _)⟩)
          (fun h => ⟨r, (D.hR_mem_C r _).mp (h ▸ List.getElem_mem _)⟩)
        exact D.htop_not_ring _ hv hvR
      · exfalso
        rcases Finset.mem_biUnion.mp he2 with ⟨r, _, hre⟩
        rcases Finset.mem_biUnion.mp hre with ⟨c, _, hce⟩
        by_cases hcut : r.1 = 2 * D.k - 1 ∧ D.isCutCol c = true
        · simp [hcut] at hce
        · simp only [hcut, ↓reduceIte, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hce
          rcases hce with ⟨q, hq_ico, rfl⟩
          rcases Finset.mem_Ico.mp hq_ico with ⟨hq1, hq2⟩
          have ha : D.isRingV ((D.P c).verts[q]'(by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega)) ∨
              D.isColV ((D.P c).verts[q]'(by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega)) := by
            by_cases h : q = D.a₁ ⟨r.1 + 1, by omega⟩ c
            · exact Or.inl ⟨⟨r.1 + 1, by omega⟩, (D.haV ⟨r.1 + 1, by omega⟩ c ⟨q, by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega⟩).mpr (show D.a₀ ⟨r.1 + 1, by omega⟩ c ≤ q ∧ q ≤ D.a₁ ⟨r.1 + 1, by omega⟩ c by have := D.ha01 ⟨r.1 + 1, by omega⟩ c; omega)⟩
            · exact Or.inr ⟨r, c, q, by omega, hq2, by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega, rfl⟩
          have hb : D.isRingV ((D.P c).verts[q + 1]'(by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega)) ∨
              D.isColV ((D.P c).verts[q + 1]'(by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega)) := by
            by_cases h : q + 1 < D.a₀ ⟨r.1, by omega⟩ c
            · exact Or.inr ⟨r, c, q + 1, by omega, h, by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega, rfl⟩
            · exact Or.inl ⟨⟨r.1, by omega⟩, (D.haV ⟨r.1, by omega⟩ c ⟨q + 1, by have := D.ha01 ⟨r.1, by omega⟩ c; have := D.ha1lt ⟨r.1, by omega⟩ c; omega⟩).mpr (show D.a₀ ⟨r.1, by omega⟩ c ≤ q + 1 ∧ q + 1 ≤ D.a₁ ⟨r.1, by omega⟩ c by have := D.ha01 ⟨r.1, by omega⟩ c; omega)⟩
          have hrc : D.isRingV v ∨ D.isColV v := hmem_pair (D.hradEdge_joins c q _) (fun h => h ▸ ha) (fun h => h ▸ hb)
          rcases hrc with h1 | h2
          · exact D.htop_not_ring _ hv h1
          · exact D.htop_not_col _ hv h2
    · exact he3
  · exfalso
    rcases Finset.mem_biUnion.mp he4 with ⟨j, _, hje⟩
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hje
    rcases hje with ⟨q, hq_ico, rfl⟩
    rcases Finset.mem_Ico.mp hq_ico with ⟨hq1, hq2⟩
    have ha : D.isRingV ((D.P (D.oldSel j)).verts[q]'(by have := D.ha0_0_lt (D.oldSel j); omega)) ∨
        D.isBotV ((D.P (D.oldSel j)).verts[q]'(by have := D.ha0_0_lt (D.oldSel j); omega)) := by
      by_cases h : q = D.a₁ ⟨0, D.h4k⟩ (D.oldSel j)
      · exact Or.inl ⟨⟨0, D.h4k⟩, (D.haV ⟨0, D.h4k⟩ (D.oldSel j) ⟨q, by have := D.ha0_0_lt (D.oldSel j); omega⟩).mpr (show D.a₀ ⟨0, D.h4k⟩ (D.oldSel j) ≤ q ∧ q ≤ D.a₁ ⟨0, D.h4k⟩ (D.oldSel j) by have := D.ha01 ⟨0, D.h4k⟩ (D.oldSel j); omega)⟩
      · exact Or.inr ⟨j, q, by omega, by omega, by have := D.ha0_0_lt (D.oldSel j); omega, rfl⟩
    have hb : D.isBotV ((D.P (D.oldSel j)).verts[q + 1]'(by have := D.ha0_0_lt (D.oldSel j); omega)) :=
      ⟨j, q + 1, by omega, by omega, by have := D.ha0_0_lt (D.oldSel j); omega, rfl⟩
    have hrb : D.isRingV v ∨ D.isBotV v := hmem_pair (D.hradEdge_joins (D.oldSel j) q _)
      (fun h => h ▸ ha) (fun h => Or.inr (h ▸ hb))
    rcases hrb with h1 | h2
    · exact D.htop_not_ring _ hv h1
    · exact D.htop_not_bot _ hv h2

/-- Pendant-stub forcing in `D.E_cut`: any path `P_l` in `D.E_cut` from `D.xNew i` to `D.yOld i`
starts by traversing the entire outer stub `(D.P (D.newSel i))[0 .. a₀ ⟨4k - 1, _⟩ (D.newSel i)]`. -/
public theorem stub_forced {P_l : Path} {i : Fin (2 * D.k)}
    (hP : P_l.IsPathIn D.G {v | v < D.G.n} {e | ∃ h : e < D.G.m, ⟨e, h⟩ ∈ D.E_cut})
    (hfirst : P_l.first = D.xNew i) (hlast : P_l.last = D.yOld i) :
    (∀ t (ht : t ≤ D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)),
      ∃ hlt : t < P_l.verts.length,
        P_l.verts[t]'hlt = (D.P (D.newSel i)).verts[t]'(by
          have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
          have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega)) ∧
    (∀ t (ht : t < D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)),
      ∃ hlt : t < P_l.edges.length,
        P_l.edges[t]'hlt = (D.P (D.newSel i)).edges[t]'(by
          have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
          have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
          have := (D.hP_path (D.newSel i)).2.2.1; omega)) := by
  have hinc_stub : ∀ (t : ℕ) (ht : t < D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i))
      (e : Fin D.G.m) (he : e ∈ D.E_cut) (w : ℕ),
      Joins (D.G.edge e) ((D.P (D.newSel i)).verts[t]'(by
        have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
        have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega)) w →
      (e.1 = (D.P (D.newSel i)).edges[t]'(by
          have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
          have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
          have := (D.hP_path (D.newSel i)).2.2.1; omega) ∧
        w = (D.P (D.newSel i)).verts[t + 1]'(by
          have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
          have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega)) ∨
      (0 < t ∧
        e.1 = (D.P (D.newSel i)).edges[t - 1]'(by
          have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
          have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
          have := (D.hP_path (D.newSel i)).2.2.1; omega) ∧
        w = (D.P (D.newSel i)).verts[t - 1]'(by
          have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
          have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega)) := by
    intro t ht e he w hJ
    have hv_top : D.isTopV ((D.P (D.newSel i)).verts[t]'(by
      have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
      have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega)) :=
      ⟨i, t, ht, by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega, rfl⟩
    have he_top : e ∈ D.E_top := D.mem_E_top_of_mem_E_cut_of_isTopV he hv_top
      (by rcases hJ with ⟨a1, _⟩ | ⟨_, a2⟩; exact Or.inl a1.symm; exact Or.inr a2.symm)
    rcases Finset.mem_biUnion.mp he_top with ⟨j, _, hje⟩
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hje
    rcases hje with ⟨q, hq_r, rfl⟩
    have hq_lt := Finset.mem_range.mp hq_r
    have hq_e : q < (D.P (D.newSel j)).edges.length := by
      have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel j)
      have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel j)
      have := (D.hP_path (D.newSel j)).2.2.1; omega
    have hJr := D.hradEdge_joins (D.newSel j) q hq_e
    have hv_in_j : (D.P (D.newSel i)).verts[t]'(by
        have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
        have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega) ∈ (D.P (D.newSel j)).verts := by
      rcases hJ with ⟨a1, _⟩ | ⟨_, a1⟩ <;> rcases hJr with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact (a1.symm.trans b1) ▸ List.getElem_mem _
      · exact (a1.symm.trans b1) ▸ List.getElem_mem _
      · exact (a1.symm.trans b2) ▸ List.getElem_mem _
      · exact (a1.symm.trans b2) ▸ List.getElem_mem _
    have hj_eq : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp (D.hP_disj (D.newSel i) (D.newSel j) (fun h => hne (D.hnew_inj h).symm))
        (List.getElem_mem _) hv_in_j
    subst j
    have hEL := (D.hP_path (D.newSel i)).2.2.1
    have hpair : ((D.P (D.newSel i)).verts[t]'(by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega) =
          (D.P (D.newSel i)).verts[q]'(by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega) ∧
          w = (D.P (D.newSel i)).verts[q + 1]'(by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega)) ∨
        ((D.P (D.newSel i)).verts[t]'(by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega) =
          (D.P (D.newSel i)).verts[q + 1]'(by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega) ∧
          w = (D.P (D.newSel i)).verts[q]'(by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega)) := by
      rcases hJ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hJr with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact Or.inl ⟨a1.symm.trans b1, a2.symm.trans b2⟩
      · exact Or.inr ⟨a1.symm.trans b1, a2.symm.trans b2⟩
      · exact Or.inr ⟨a2.symm.trans b2, a1.symm.trans b1⟩
      · exact Or.inl ⟨a2.symm.trans b2, a1.symm.trans b1⟩
    rcases hpair with ⟨htq, hw⟩ | ⟨htq, hw⟩
    · have hteq : t = q := (List.Nodup.getElem_inj_iff (D.hP_path (D.newSel i)).2.1).mp htq
      subst hteq; exact Or.inl ⟨rfl, hw⟩
    · have hteq : t = q + 1 := (List.Nodup.getElem_inj_iff (D.hP_path (D.newSel i)).2.1).mp htq
      right; refine ⟨by omega, ?_, ?_⟩
      · dsimp only [radEdge]; congr 1; omega
      · rw [hw]; congr 1; omega
  have hV_step : ∀ t (ht : t ≤ D.a₀ ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)),
      ∃ hlt : t < P_l.verts.length,
        P_l.verts[t]'hlt = (D.P (D.newSel i)).verts[t]'(by
          have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
          have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega) := by
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht; cases t with
      | zero =>
        have hpos := List.length_pos_of_ne_nil hP.1
        refine ⟨hpos, ?_⟩
        have hf1 : P_l.verts[0]'hpos = P_l.first := by
          unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl
        have hf2 : (D.P (D.newSel i)).verts[0]'(List.length_pos_of_ne_nil (D.hP_path (D.newSel i)).1) = D.xNew i := by
          dsimp only [xNew]; unfold Path.first
          rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil (D.hP_path (D.newSel i)).1)]; rfl
        exact hf1.trans (hfirst.trans hf2.symm)
      | succ t =>
        obtain ⟨hlt, hvt⟩ := ih t (by omega) (by omega)
        have ht1_lt : t + 1 < P_l.verts.length := by
          by_contra hge
          have hlast_idx : t = P_l.verts.length - 1 := by omega
          have hlast_eq : P_l.verts[t]'hlt = P_l.last := by
            unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]; simp [← hlast_idx, hlt]
          have heq_y : (D.P (D.newSel i)).verts[t]'(by
              have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i)
              have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega) = D.yOld i :=
            hvt.symm.trans (hlast_eq.trans hlast)
          exact D.htop_not_bot _ ⟨i, t, by omega, by have := D.ha01 ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); have := D.ha1lt ⟨4 * D.k - 1, by have := D.hk; omega⟩ (D.newSel i); omega, rfl⟩
            ⟨i, D.a₀_0 (D.oldSel i), D.ha1_0_lt_a00 (D.oldSel i), le_refl _, D.ha0_0_lt (D.oldSel i), heq_y.symm⟩
        have hte : t < P_l.edges.length := by have := hP.2.2.1; omega
        obtain ⟨helt, ⟨_, he_mem⟩, hJ⟩ := hP.2.2.2.2 ⟨t, hte⟩
        rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ ht1_lt, hvt] at hJ
        rcases hinc_stub t (by omega) ⟨P_l.edges[t]'hte, helt⟩ he_mem (P_l.verts[t + 1]'ht1_lt) hJ with
          ⟨_, hw⟩ | ⟨htpos, _, hw⟩
        · exact ⟨ht1_lt, hw⟩
        · exfalso
          obtain ⟨hlt1, hvt1⟩ := ih (t - 1) (by omega) (by omega)
          have := (List.Nodup.getElem_inj_iff hP.2.1).mp (hw.trans hvt1.symm); omega
  refine ⟨hV_step, fun t ht => ?_⟩
  obtain ⟨hlt, hvt⟩ := hV_step t (by omega)
  obtain ⟨hlt1, hvt1⟩ := hV_step (t + 1) (by omega)
  have hte : t < P_l.edges.length := by have := hP.2.2.1; omega
  obtain ⟨helt, ⟨_, he_mem⟩, hJ⟩ := hP.2.2.2.2 ⟨t, hte⟩
  rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt1, hvt, hvt1] at hJ
  rcases hinc_stub t ht ⟨P_l.edges[t]'hte, helt⟩ he_mem _ hJ with ⟨he, _⟩ | ⟨_, _, hw⟩
  · exact ⟨hte, he⟩
  · exfalso; have := (List.Nodup.getElem_inj_iff (D.hP_path (D.newSel i)).2.1).mp hw; omega

/-! ## 6. Combined output: ordered disjoint linkage from `xNew` to `yOld` -/

/-- Combined Stage A + Stage B: `D.G.edgeSubgraph D.E_cut` contains `2k` pairwise vertex-disjoint
paths `L i` from `D.xNew i` to `D.yOld i` in exact order (`π = id`). -/
public theorem exists_ordered_linkage :
    ∃ L : Fin (2 * D.k) → Path,
      (∀ i, (L i).IsPathIn D.G {v | v < D.G.n} {e | ∃ h : e < D.G.m, ⟨e, h⟩ ∈ D.E_cut}) ∧
      (∀ i j, i ≠ j → Disjoint {v | v ∈ (L i).verts} {v | v ∈ (L j).verts}) ∧
      (∀ i, (L i).first = D.xNew i ∧ (L i).last = D.yOld i) := by
  obtain ⟨L, π, hL_path, hL_disj, hL_ends⟩ := D.menger_linkage
  have hπ := D.perm_eq_id L π hL_path hL_disj hL_ends
  exact ⟨L, hL_path, hL_disj, fun i => ⟨(hL_ends i).1, by rw [(hL_ends i).2, hπ i]⟩⟩

end GridEmbed

end KTW46GridData

end MinorDecomp
