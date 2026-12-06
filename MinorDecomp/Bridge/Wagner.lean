module

public import MinorDecomp.Rim.Defs

import MinorDecomp.Planar.WagnerGlue
import MinorDecomp.Planar.WagnerUncontract
import MinorDecomp.Rim.PlanarOps
import MinorDecomp.Planar.Defs
import MinorDecomp.Planar.Statement
import MinorDecomp.Grid.Basic
import GraphMinor.Wagner.ContractibleEdge
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Sort

/-!
# Wagner's Theorem for All Finite Simple Graphs

This file proves Wagner's theorem (`wagnerStatement : WagnerStatement`): every finite simple graph
`G : MinorDecomp.Graph` with neither a `K_5`-minor nor a `K_{3,3}`-minor embeds in the sphere
(`G.EmbedsIn 2 True`).

## Proof outline (Thomassen's contractible-edge proof on combinatorial sphere maps)

1. **Cycle separation dichotomy (`cycle_separation_dichotomy`)**: given two vertex subsets `X, Y`
   of size `≥ 2` on a cycle of length `L ≥ 3`, either `X` and `Y` are separated into complementary
   closed arcs `[p, q]` and `[q, p]`, or `|X ∩ Y| ≥ 3`, or `X` and `Y` strictly alternate
   `(a₁, b₁, a₂, b₂)` around the cycle.
2. **Minor extraction (`hasK5MinorSimple_of_three_common`, `hasK33MinorSimple_of_strictCyclic4`)**:
   when `x₀y₀` is an edge and `X = N(x₀) ∩ V(C)`, `Y = N(y₀) ∩ V(C)` on a cycle `C` avoiding
   `x₀, y₀`, the two non-separated cases yield `HasK5MinorSimple K` and `HasK33MinorSimple K`.
3. **3-connected uncontraction (`embedsSphereFin_of_three_conn`)**: using
   `GraphMinor.Wagner.exists_contractible_edge`, `deleteVertex_to_simpleFace`,
   `cycle_separation_dichotomy`, and `NodeMap.insertEdgeInFace`, an embedding of the contracted
   `3`-connected graph `K'` lifts to an embedding of `K`.
4. **`(≤ 2)`-cut reduction (`embedsSphereFin_of_no_k5_k33`)**: strong induction on `N`, handling
   `N ≤ 4` (`embedsSphereFin_of_le_four`), `0`-cuts (`embedsSphereFin_glue_zero`), `1`-cuts
   (`embedsSphereFin_glue_one`), minimal `2`-cuts (torso minor lifting + `embedsSphereFin_glue_two`),
   and `3`-connected graphs (`embedsSphereFin_of_three_conn`).
5. **Bridge (`wagnerStatement`)**: converts `G : MinorDecomp.Graph` to `SimpleGraph (Fin G.n)`,
   lifts `HasK5MinorSimple`/`HasK33MinorSimple` to `HasMinor` via `exists_minorModel_of_branches`,
   and converts `EmbedsSphereFin` to `G.EmbedsIn 2 True` via `embedsIn_sphere_iff_adj_nodeMap`.
-/

namespace MinorDecomp

open GraphMinor.Wagner

/-! ## 1. Cycle separation dichotomy -/

private def cyclicDist (L : ℕ) (p q : Fin L) : ℕ :=
  (q.1 + L - p.1) % L

private def inClosedArc {L : ℕ} (p q x : Fin L) : Prop :=
  cyclicDist L p x ≤ cyclicDist L p q

private def StrictCyclic4 {L : ℕ} (a₁ b₁ a₂ b₂ : Fin L) : Prop :=
  0 < cyclicDist L a₁ b₁ ∧
  cyclicDist L a₁ b₁ < cyclicDist L a₁ a₂ ∧
  cyclicDist L a₁ a₂ < cyclicDist L a₁ b₂

private lemma cyclicDist_lt {L : ℕ} (p q : Fin L) : cyclicDist L p q < L :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt p.2)

private lemma cyclicDist_of_le {L : ℕ} {p q : Fin L} (h : p.1 ≤ q.1) :
    cyclicDist L p q = q.1 - p.1 := by
  unfold cyclicDist
  have h1 : q.1 + L - p.1 = (q.1 - p.1) + L := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cyclicDist_of_gt {L : ℕ} {p q : Fin L} (h : q.1 < p.1) :
    cyclicDist L p q = q.1 + L - p.1 := by
  unfold cyclicDist
  exact Nat.mod_eq_of_lt (by omega)

private lemma cyclicDist_self {L : ℕ} (p : Fin L) : cyclicDist L p p = 0 := by
  rw [cyclicDist_of_le le_rfl]; omega

private lemma cyclicDist_inj {L : ℕ} (p : Fin L) : Function.Injective (cyclicDist L p) := by
  intro x y hxy
  by_cases hx : p.1 ≤ x.1 <;> by_cases hy : p.1 ≤ y.1
  · rw [cyclicDist_of_le hx, cyclicDist_of_le hy] at hxy; exact Fin.ext (by omega)
  · rw [cyclicDist_of_le hx, cyclicDist_of_gt (by omega)] at hxy; omega
  · rw [cyclicDist_of_gt (by omega), cyclicDist_of_le hy] at hxy; omega
  · rw [cyclicDist_of_gt (by omega), cyclicDist_of_gt (by omega)] at hxy; exact Fin.ext (by omega)

private lemma cyclicDist_pos_iff {L : ℕ} (p q : Fin L) : 0 < cyclicDist L p q ↔ p ≠ q := by
  constructor
  · intro h heq; subst heq; rw [cyclicDist_self] at h; omega
  · intro hne
    by_contra h0
    have hz : cyclicDist L p q = cyclicDist L p p := by rw [cyclicDist_self]; omega
    exact hne (cyclicDist_inj p hz).symm

private lemma inClosedArc_iff_of_le {L : ℕ} {p q : Fin L} (h : p.1 ≤ q.1) (x : Fin L) :
    inClosedArc p q x ↔ p.1 ≤ x.1 ∧ x.1 ≤ q.1 := by
  unfold inClosedArc
  rw [cyclicDist_of_le h]
  by_cases hx : p.1 ≤ x.1
  · rw [cyclicDist_of_le hx]; omega
  · rw [cyclicDist_of_gt (by omega)]; have := q.2; omega

private lemma inClosedArc_iff_of_gt {L : ℕ} {p q : Fin L} (h : q.1 < p.1) (x : Fin L) :
    inClosedArc p q x ↔ p.1 ≤ x.1 ∨ x.1 ≤ q.1 := by
  unfold inClosedArc
  rw [cyclicDist_of_gt h]
  by_cases hx : p.1 ≤ x.1
  · rw [cyclicDist_of_le hx]; have := x.2; omega
  · rw [cyclicDist_of_gt (by omega)]; omega

private lemma cyclicDist_of_inClosedArc_comp {L : ℕ} {p q y : Fin L} (hpq : p ≠ q)
    (hy : inClosedArc q p y) (hyp : y ≠ p) :
    cyclicDist L p q ≤ cyclicDist L p y ∧ cyclicDist L p y < L := by
  refine ⟨?_, cyclicDist_lt p y⟩
  by_cases h : p.1 ≤ q.1
  · have hlt : p.1 < q.1 := Nat.lt_of_le_of_ne h (Fin.val_ne_of_ne hpq)
    have hy' := (inClosedArc_iff_of_gt hlt y).mp hy
    rw [cyclicDist_of_le h]
    rcases hy' with h1 | h2
    · rw [cyclicDist_of_le (by omega)]; omega
    · have hylt : y.1 < p.1 := Nat.lt_of_le_of_ne h2 (Fin.val_ne_of_ne hyp)
      rw [cyclicDist_of_gt hylt]; have := q.2; omega
  · have hlt : q.1 < p.1 := by omega
    have hy' := (inClosedArc_iff_of_le (le_of_lt hlt) y).mp hy
    have hylt : y.1 < p.1 := Nat.lt_of_le_of_ne hy'.2 (Fin.val_ne_of_ne hyp)
    rw [cyclicDist_of_gt hlt, cyclicDist_of_gt hylt]; omega

private lemma strictCyclic4_of_val_lt {L : ℕ} {a₁ b₁ a₂ b₂ : Fin L}
    (h1 : a₁.1 < b₁.1) (h2 : b₁.1 < a₂.1) (h3 : a₂.1 < b₂.1) :
    StrictCyclic4 a₁ b₁ a₂ b₂ := by
  unfold StrictCyclic4
  rw [cyclicDist_of_le (le_of_lt h1), cyclicDist_of_le (by omega), cyclicDist_of_le (by omega)]
  omega

private lemma strictCyclic4_of_wrap {L : ℕ} {a₁ b₁ a₂ b₂ : Fin L}
    (h1 : a₁.1 < b₁.1) (h2 : b₁.1 < a₂.1) (h3 : b₂.1 < a₁.1) :
    StrictCyclic4 a₁ b₁ a₂ b₂ := by
  unfold StrictCyclic4
  rw [cyclicDist_of_le (le_of_lt h1), cyclicDist_of_le (by omega), cyclicDist_of_gt h3]
  have := a₂.2; omega

/-- **Cycle separation dichotomy**: for `L ≥ 3` and subsets `X, Y ⊆ Fin L` each of size `≥ 2`,
either `X` and `Y` are separated into complementary closed arcs `[p, q]` and `[q, p]`,
or `|X ∩ Y| ≥ 3`, or there exist `a₁, a₂ ∈ X` and `b₁, b₂ ∈ Y` in strict cyclic order
`(a₁, b₁, a₂, b₂)`. -/
private theorem cycle_separation_dichotomy {L : ℕ} (_hL : 3 ≤ L)
    (X Y : Finset (Fin L)) (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card) :
    (∃ p q : Fin L, p ≠ q ∧ (∀ x ∈ X, inClosedArc p q x) ∧ (∀ y ∈ Y, inClosedArc q p y)) ∨
    3 ≤ (X ∩ Y).card ∨
    (∃ a₁ ∈ X, ∃ a₂ ∈ X, ∃ b₁ ∈ Y, ∃ b₂ ∈ Y, StrictCyclic4 a₁ b₁ a₂ b₂) := by
  classical
  let xs : List (Fin L) := X.sort (· ≤ ·)
  have hxs_len : xs.length = X.card := Finset.length_sort (· ≤ ·)
  have hxs_mem : ∀ z : Fin L, z ∈ xs ↔ z ∈ X := fun z => Finset.mem_sort (· ≤ ·)
  have hxs_le : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort X (· ≤ ·)
  have hxs_nd : xs.Nodup := Finset.sort_nodup X (· ≤ ·)
  have hm : 2 ≤ xs.length := by omega
  let m := xs.length
  let x (i : Fin m) : Fin L := xs[i]
  have hx_mem : ∀ i : Fin m, x i ∈ X := fun i => (hxs_mem (x i)).mp (List.getElem_mem i.2)
  have hx_lt : ∀ i j : Fin m, i.1 < j.1 → (x i).1 < (x j).1 := fun i j hij => by
    have hle : x i ≤ x j := List.pairwise_iff_getElem.mp hxs_le i.1 j.1 i.2 j.2 hij
    have hne : x i ≠ x j := fun h => by
      have := (List.nodup_iff_injective_getElem.mp hxs_nd) h
      have := congrArg Fin.val this; omega
    exact Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
  have hx_le : ∀ i j : Fin m, i.1 ≤ j.1 → (x i).1 ≤ (x j).1 := fun i j hij => by
    rcases Nat.eq_or_lt_of_le hij with h | h
    · have : i = j := Fin.ext h; subst this; exact le_rfl
    · exact le_of_lt (hx_lt i j h)
  have hx_surj : ∀ u ∈ X, ∃ i : Fin m, x i = u := fun u hu => by
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem ((hxs_mem u).mpr hu)
    exact ⟨⟨k, hk⟩, hkeq⟩
  let next (i : Fin m) : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnext_ne : ∀ i : Fin m, x i ≠ x (next i) := by
    intro i heq
    by_cases hi : i.1 + 1 < m
    · have h1 : (next i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi
      have hlt := hx_lt i (next i) (by omega)
      rw [heq] at hlt; omega
    · have h1 : (next i).1 = 0 := by
        have : i.1 + 1 = m := by omega
        simp [next, this]
      have hlt := hx_lt (next i) i (by omega)
      rw [heq] at hlt; omega
  -- For every gap `[x i, x (next i)]`, all of `X` lies in the complementary arc `[x (next i), x i]`.
  have hX_comp : ∀ i : Fin m, ∀ u ∈ X, inClosedArc (x (next i)) (x i) u := by
    intro i u hu
    obtain ⟨j, rfl⟩ := hx_surj u hu
    by_cases hi : i.1 + 1 < m
    · have hn : (next i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi
      have hgt : (x i).1 < (x (next i)).1 := hx_lt i (next i) (by omega)
      rw [inClosedArc_iff_of_gt hgt]
      by_cases hj : j.1 ≤ i.1
      · exact Or.inr (hx_le j i hj)
      · exact Or.inl (hx_le (next i) j (by omega))
    · have hn : (next i).1 = 0 := by
        have : i.1 + 1 = m := by omega
        simp [next, this]
      have hle : (x (next i)).1 ≤ (x i).1 := hx_le (next i) i (by omega)
      rw [inClosedArc_iff_of_le hle]
      exact ⟨hx_le (next i) j (by omega), hx_le j i (by have := j.2; omega)⟩
  -- Case 1: some gap `[x i, x (next i)]` contains all of `Y`.
  by_cases hgap : ∃ i : Fin m, ∀ y ∈ Y, inClosedArc (x i) (x (next i)) y
  · obtain ⟨i, hi⟩ := hgap
    exact Or.inl ⟨x (next i), x i, (hnext_ne i).symm, hX_comp i, hi⟩
  -- Otherwise no gap contains all of `Y`.
  push Not at hgap
  by_cases h3 : 3 ≤ (X ∩ Y).card
  · exact Or.inr (Or.inl h3)
  right; right
  -- Subcase 2a: there is `b₁ ∈ Y \ X`.
  by_cases hex_out : ∃ b₁ ∈ Y, b₁ ∉ X
  · obtain ⟨b₁, hb₁Y, hb₁X⟩ := hex_out
    -- Find the gap `r` containing `b₁`.
    have hr_ex : ∃ r : Fin m, inClosedArc (x r) (x (next r)) b₁ := by
      let i0 : Fin m := ⟨0, by omega⟩
      let ilast : Fin m := ⟨m - 1, by omega⟩
      by_cases hout : b₁.1 < (x i0).1 ∨ (x ilast).1 < b₁.1
      · refine ⟨ilast, ?_⟩
        have hn : next ilast = i0 := Fin.ext (by
          change (m - 1 + 1) % m = 0
          rw [show m - 1 + 1 = m by omega, Nat.mod_self])
        rw [hn]
        have hgt : (x i0).1 < (x ilast).1 := hx_lt i0 ilast (by dsimp [i0, ilast]; omega)
        rw [inClosedArc_iff_of_gt hgt]
        rcases hout with h1 | h2
        · exact Or.inr (le_of_lt h1)
        · exact Or.inl (le_of_lt h2)
      · push Not at hout
        -- `x 0 ≤ b₁ ≤ x (m-1)`, and since `b₁ ∉ X`, both inequalities are strict.
        have hS_ne : (Finset.univ.filter (fun i : Fin m => (x i).1 < b₁.1)).Nonempty := by
          refine ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hne : x i0 ≠ b₁ := fun h => hb₁X (h ▸ hx_mem i0)
          exact Nat.lt_of_le_of_ne hout.1 (Fin.val_ne_of_ne hne)
        let S := Finset.univ.filter (fun i : Fin m => (x i).1 < b₁.1)
        let r := S.max' hS_ne
        have hr_lt : (x r).1 < b₁.1 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
        have hr_not_last : r.1 + 1 < m := by
          by_contra hge
          have heq : r = ilast := Fin.ext (by have := r.2; dsimp [ilast]; omega)
          rw [heq] at hr_lt; omega
        have hn : (next r).1 = r.1 + 1 := Nat.mod_eq_of_lt hr_not_last
        have hnext_gt : b₁.1 < (x (next r)).1 := by
          have hnot : next r ∉ S := fun hm => by
            have hle := Finset.le_max' S (next r) hm
            have : (next r).1 ≤ r.1 := hle
            omega
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          have hne : b₁ ≠ x (next r) := fun h => hb₁X (h ▸ hx_mem (next r))
          exact Nat.lt_of_le_of_ne hnot (Fin.val_ne_of_ne hne)
        refine ⟨r, ?_⟩
        rw [inClosedArc_iff_of_le (le_of_lt (hx_lt r (next r) (by omega)))]
        exact ⟨le_of_lt hr_lt, le_of_lt hnext_gt⟩
    obtain ⟨r, hrb₁⟩ := hr_ex
    obtain ⟨b₂, hb₂Y, hrb₂⟩ := hgap r
    refine ⟨x r, hx_mem r, x (next r), hx_mem (next r), b₁, hb₁Y, b₂, hb₂Y, ?_⟩
    have hb₁_ne1 : x r ≠ b₁ := fun h => hb₁X (h ▸ hx_mem r)
    have hb₁_ne2 : b₁ ≠ x (next r) := fun h => hb₁X (h ▸ hx_mem (next r))
    refine ⟨(cyclicDist_pos_iff _ _).mpr hb₁_ne1, ?_, ?_⟩
    · exact Nat.lt_of_le_of_ne hrb₁ (fun h => hb₁_ne2 (cyclicDist_inj (x r) h))
    · unfold inClosedArc at hrb₂; omega
  -- Subcase 2b: `Y ⊆ X`, so `|Y| = 2`, say `Y = {x i, x j}` with `i < j`.
  · push Not at hex_out
    have hYX : Y ⊆ X := fun y hy => hex_out y hy
    have hYcard : Y.card = 2 := by
      have : X ∩ Y = Y := Finset.inter_eq_right.mpr hYX
      rw [this] at h3; omega
    obtain ⟨y₁, y₂, hy₁₂, hYeq⟩ := Finset.card_eq_two.mp hYcard
    have hy₁Y : y₁ ∈ Y := by rw [hYeq]; simp
    have hy₂Y : y₂ ∈ Y := by rw [hYeq]; simp
    obtain ⟨i₁, rfl⟩ := hx_surj y₁ (hYX hy₁Y)
    obtain ⟨i₂, rfl⟩ := hx_surj y₂ (hYX hy₂Y)
    have hi12 : i₁ ≠ i₂ := fun h => hy₁₂ (congrArg x h)
    have hmain : ∀ j₁ j₂ : Fin m, j₁.1 < j₂.1 → Y = {x j₁, x j₂} →
        ∃ a₁ ∈ X, ∃ a₂ ∈ X, ∃ b₁ ∈ Y, ∃ b₂ ∈ Y, StrictCyclic4 a₁ b₁ a₂ b₂ := by
      intro j₁ j₂ hlt hYpair
      have hj1Y : x j₁ ∈ Y := by rw [hYpair]; simp
      have hj2Y : x j₂ ∈ Y := by rw [hYpair]; simp
      have hnot_adj : j₁.1 + 1 < j₂.1 := by
        by_contra hle
        have heq : next j₁ = j₂ := Fin.ext (by
          have hj1 : j₁.1 + 1 < m := by have := j₂.2; omega
          change (j₁.1 + 1) % m = j₂.1
          rw [Nat.mod_eq_of_lt hj1]; omega)
        obtain ⟨y, hy, hny⟩ := hgap j₁
        rw [hYpair, Finset.mem_insert, Finset.mem_singleton] at hy
        rw [heq] at hny
        rcases hy with rfl | rfl
        · exact hny (by unfold inClosedArc; rw [cyclicDist_self]; exact Nat.zero_le _)
        · exact hny (by unfold inClosedArc; exact le_rfl)
      have hnot_ends : 0 < j₁.1 ∨ j₂.1 + 1 < m := by
        by_contra hno
        push Not at hno
        have hj1_0 : j₁.1 = 0 := by omega
        have hj2_last : j₂.1 = m - 1 := by have := j₂.2; omega
        have heq : next j₂ = j₁ := Fin.ext (by
          change (j₂.1 + 1) % m = j₁.1
          rw [hj1_0, show j₂.1 + 1 = m by omega, Nat.mod_self])
        obtain ⟨y, hy, hny⟩ := hgap j₂
        rw [hYpair, Finset.mem_insert, Finset.mem_singleton] at hy
        rw [heq] at hny
        rcases hy with rfl | rfl
        · exact hny (by unfold inClosedArc; exact le_rfl)
        · exact hny (by unfold inClosedArc; rw [cyclicDist_self]; exact Nat.zero_le _)
      let mid : Fin m := ⟨j₁.1 + 1, by have := j₂.2; omega⟩
      rcases hnot_ends with hpos | htop
      · let i0 : Fin m := ⟨0, by omega⟩
        exact ⟨x i0, hx_mem i0, x mid, hx_mem mid, x j₁, hj1Y, x j₂, hj2Y,
          strictCyclic4_of_val_lt (hx_lt i0 j₁ (by dsimp [i0]; omega))
            (hx_lt j₁ mid (by dsimp [mid]; omega))
            (hx_lt mid j₂ (by dsimp [mid]; omega))⟩
      · let ilast : Fin m := ⟨m - 1, by omega⟩
        exact ⟨x mid, hx_mem mid, x ilast, hx_mem ilast, x j₂, hj2Y, x j₁, hj1Y,
          strictCyclic4_of_wrap (hx_lt mid j₂ (by dsimp [mid]; omega))
            (hx_lt j₂ ilast (by dsimp [ilast]; omega))
            (hx_lt j₁ mid (by dsimp [mid]; omega))⟩
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi12) with h | h
    · exact hmain i₁ i₂ h hYeq
    · exact hmain i₂ i₁ h (by rw [hYeq]; ext z; simp [or_comm])

/-! ## 2. Minor extraction from a cycle `C` and edge `x₀y₀` -/

private def cycShift {L : ℕ} (hL : 0 < L) (p : Fin L) (k : ℕ) : Fin L :=
  ⟨(p.1 + k) % L, Nat.mod_lt _ hL⟩

private lemma cycShift_succ {L : ℕ} (hL : 0 < L) (p : Fin L) (k : ℕ) :
    cycShift hL p (k + 1) = ⟨((cycShift hL p k).1 + 1) % L, Nat.mod_lt _ hL⟩ := by
  apply Fin.ext
  change (p.1 + (k + 1)) % L = ((p.1 + k) % L + 1) % L
  rw [Nat.add_mod ((p.1 + k) % L), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma cycShift_zero {L : ℕ} (hL : 0 < L) (p : Fin L) : cycShift hL p 0 = p := by
  apply Fin.ext; change (p.1 + 0) % L = p.1; rw [Nat.add_zero, Nat.mod_eq_of_lt p.2]

private lemma cycShift_L {L : ℕ} (hL : 0 < L) (p : Fin L) : cycShift hL p L = p := by
  apply Fin.ext; change (p.1 + L) % L = p.1; rw [Nat.add_mod_right, Nat.mod_eq_of_lt p.2]

private lemma cycShift_cyclicDist {L : ℕ} (hL : 0 < L) (p q : Fin L) :
    cycShift hL p (cyclicDist L p q) = q := by
  apply Fin.ext
  change (p.1 + (q.1 + L - p.1) % L) % L = q.1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : p.1 + (q.1 + L - p.1) = q.1 + L := by have := p.2; omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt q.2]

private lemma cycShift_inj_lt {L : ℕ} (hL : 0 < L) (p : Fin L) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < L) (hk₂ : k₂ < L) (heq : cycShift hL p k₁ = cycShift hL p k₂) : k₁ = k₂ := by
  have hp : p.1 < L := p.2
  have hval : (p.1 + k₁) % L = (p.1 + k₂) % L := congrArg Fin.val heq
  have hmod_ge : ∀ k < L, ¬ (p.1 + k < L) → (p.1 + k) % L = p.1 + k - L := fun k hk hge => by
    have h1 : (p.1 + k) % L = ((p.1 + k - L) + L) % L := by congr 1; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases h1 : p.1 + k₁ < L <;> by_cases h2 : p.1 + k₂ < L
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
  · rw [Nat.mod_eq_of_lt h1, hmod_ge k₂ hk₂ h2] at hval; omega
  · rw [hmod_ge k₁ hk₁ h1, Nat.mod_eq_of_lt h2] at hval; omega
  · rw [hmod_ge k₁ hk₁ h1, hmod_ge k₂ hk₂ h2] at hval; omega

private def cycArc {N L : ℕ} (hL : 0 < L) (v : Fin L → Fin N) (p : Fin L) (a b : ℕ) : Set (Fin N) :=
  {u | ∃ k, a ≤ k ∧ k < b ∧ u = v (cycShift hL p k)}

private lemma cycArc_nonempty {N L : ℕ} (hL : 0 < L) (v : Fin L → Fin N) (p : Fin L)
    {a b : ℕ} (hab : a < b) : (cycArc hL v p a b).Nonempty :=
  ⟨v (cycShift hL p a), a, le_rfl, hab, rfl⟩

private lemma cycArc_preconnected {N L : ℕ} (hL : 0 < L) {K : SimpleGraph (Fin N)}
    (v : Fin L → Fin N)
    (hcyc : ∀ i : Fin L, K.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩))
    (p : Fin L) {a b : ℕ} (hab : a < b) :
    (K.induce (cycArc hL v p a b)).Preconnected := by
  have hreach_base : ∀ (k : ℕ) (hk1 : a ≤ k) (hk2 : k < b),
      (K.induce (cycArc hL v p a b)).Reachable
        ⟨v (cycShift hL p a), a, le_rfl, hab, rfl⟩
        ⟨v (cycShift hL p k), k, hk1, hk2, rfl⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk1 hk2
      have ha0 : a = 0 := by omega
      subst ha0; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk1 hk2
      by_cases hka : a = k + 1
      · subst hka; exact SimpleGraph.Reachable.refl _
      · have hr := ih (by omega) (by omega)
        have hadj : K.Adj (v (cycShift hL p k)) (v (cycShift hL p (k + 1))) := by
          rw [cycShift_succ hL p k]; exact hcyc (cycShift hL p k)
        exact hr.trans (SimpleGraph.Adj.reachable hadj)
  intro ⟨u, ku, hku1, hku2, hu⟩ ⟨w, kw, hkw1, hkw2, hw⟩
  subst hu; subst hw
  exact (hreach_base ku hku1 hku2).symm.trans (hreach_base kw hkw1 hkw2)

private lemma cycArc_disjoint {N L : ℕ} (hL : 0 < L) {v : Fin L → Fin N} (hv : Function.Injective v)
    (p : Fin L) {a₁ b₁ a₂ b₂ : ℕ} (hord : b₁ ≤ a₂) (hb₂ : b₂ ≤ L) :
    Disjoint (cycArc hL v p a₁ b₁) (cycArc hL v p a₂ b₂) := by
  rw [Set.disjoint_left]
  rintro u ⟨k₁, _, hk₁b, rfl⟩ ⟨k₂, hk₂a, hk₂b, heq⟩
  have hsh := hv heq
  have hk := cycShift_inj_lt hL p (by omega) (by omega) hsh
  omega

private lemma cycArc_disjoint_singleton {N L : ℕ} (hL : 0 < L) {v : Fin L → Fin N} {w : Fin N}
    (hw : ∀ i : Fin L, v i ≠ w) (p : Fin L) (a b : ℕ) :
    Disjoint ({w} : Set (Fin N)) (cycArc hL v p a b) := by
  rw [Set.disjoint_left]
  rintro u hu ⟨k, _, _, rfl⟩
  exact hw (cycShift hL p k) hu

private lemma cycArc_adj_next {N L : ℕ} (hL : 0 < L) {K : SimpleGraph (Fin N)}
    (v : Fin L → Fin N)
    (hcyc : ∀ i : Fin L, K.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩))
    (p : Fin L) {a₁ b c : ℕ} (h1 : a₁ < b) (h2 : b < c) :
    ∃ u ∈ cycArc hL v p a₁ b, ∃ w ∈ cycArc hL v p b c, K.Adj u w := by
  refine ⟨v (cycShift hL p (b - 1)), ⟨b - 1, by omega, by omega, rfl⟩,
    v (cycShift hL p b), ⟨b, le_rfl, h2, rfl⟩, ?_⟩
  have hb : (b - 1) + 1 = b := by omega
  rw [← hb, cycShift_succ hL p (b - 1)]
  exact hcyc (cycShift hL p (b - 1))

private lemma cycArc_adj_wrap {N L : ℕ} (hL : 0 < L) {K : SimpleGraph (Fin N)}
    (v : Fin L → Fin N)
    (hcyc : ∀ i : Fin L, K.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩))
    (p : Fin L) {d₁ d₂ : ℕ} (h1 : 0 < d₁) (h2 : d₂ < L) :
    ∃ u ∈ cycArc hL v p d₂ L, ∃ w ∈ cycArc hL v p 0 d₁, K.Adj u w := by
  refine ⟨v (cycShift hL p (L - 1)), ⟨L - 1, by omega, by omega, rfl⟩,
    v (cycShift hL p 0), ⟨0, le_rfl, h1, rfl⟩, ?_⟩
  have hwrap : cycShift hL p 0 = ⟨((cycShift hL p (L - 1)).1 + 1) % L, Nat.mod_lt _ hL⟩ := by
    rw [← cycShift_succ hL p (L - 1), show L - 1 + 1 = L by omega, cycShift_L, cycShift_zero]
  rw [hwrap]
  exact hcyc (cycShift hL p (L - 1))

private theorem hasK5MinorSimple_of_three_common {N L : ℕ} (hL : 3 ≤ L) {K : SimpleGraph (Fin N)}
    {x₀ y₀ : Fin N} (hxy : K.Adj x₀ y₀)
    {v : Fin L → Fin N} (hv : Function.Injective v)
    (hav : ∀ i : Fin L, v i ≠ x₀ ∧ v i ≠ y₀)
    (hcyc : ∀ i : Fin L, K.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    {c₀ c₁ c₂ : Fin L} (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hx0 : K.Adj x₀ (v c₀)) (hx1 : K.Adj x₀ (v c₁)) (hx2 : K.Adj x₀ (v c₂))
    (hy0 : K.Adj y₀ (v c₀)) (hy1 : K.Adj y₀ (v c₁)) (hy2 : K.Adj y₀ (v c₂)) :
    HasK5MinorSimple K := by
  have hL0 : 0 < L := by omega
  wlog hord : cyclicDist L c₀ c₁ < cyclicDist L c₀ c₂ generalizing c₁ c₂
  · have hne : cyclicDist L c₀ c₁ ≠ cyclicDist L c₀ c₂ := fun h => h12 (cyclicDist_inj c₀ h)
    exact this h02 h01 h12.symm hx2 hx1 hy2 hy1 (by omega)
  let d₁ := cyclicDist L c₀ c₁
  let d₂ := cyclicDist L c₀ c₂
  have hd₁ : 0 < d₁ := (cyclicDist_pos_iff c₀ c₁).mpr h01
  have hd₂ : d₂ < L := cyclicDist_lt c₀ c₂
  let B : Fin 5 → Set (Fin N) := fun i =>
    match i.1 with
    | 0 => {x₀}
    | 1 => {y₀}
    | 2 => cycArc hL0 v c₀ 0 d₁
    | 3 => cycArc hL0 v c₀ d₁ d₂
    | _ => cycArc hL0 v c₀ d₂ L
  have hpre_sing : ∀ w : Fin N, (K.induce ({w} : Set (Fin N))).Preconnected := fun w => by
    rintro ⟨a, ha⟩ ⟨b, hb⟩; rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; rfl
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Set.singleton_nonempty x₀
    · exact Set.singleton_nonempty y₀
    · exact cycArc_nonempty hL0 v c₀ hd₁
    · exact cycArc_nonempty hL0 v c₀ hord
    · exact cycArc_nonempty hL0 v c₀ hd₂
  · intro i; fin_cases i
    · exact hpre_sing x₀
    · exact hpre_sing y₀
    · exact cycArc_preconnected hL0 v hcyc c₀ hd₁
    · exact cycArc_preconnected hL0 v hcyc c₀ hord
    · exact cycArc_preconnected hL0 v hcyc c₀ hd₂
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
    · exact Set.disjoint_singleton.mpr hxy.ne
    · exact cycArc_disjoint_singleton hL0 (fun k => (hav k).1) c₀ 0 d₁
    · exact cycArc_disjoint_singleton hL0 (fun k => (hav k).1) c₀ d₁ d₂
    · exact cycArc_disjoint_singleton hL0 (fun k => (hav k).1) c₀ d₂ L
    · exact Set.disjoint_singleton.mpr hxy.ne.symm
    · exact cycArc_disjoint_singleton hL0 (fun k => (hav k).2) c₀ 0 d₁
    · exact cycArc_disjoint_singleton hL0 (fun k => (hav k).2) c₀ d₁ d₂
    · exact cycArc_disjoint_singleton hL0 (fun k => (hav k).2) c₀ d₂ L
    · exact (cycArc_disjoint_singleton hL0 (fun k => (hav k).1) c₀ 0 d₁).symm
    · exact (cycArc_disjoint_singleton hL0 (fun k => (hav k).2) c₀ 0 d₁).symm
    · exact cycArc_disjoint hL0 hv c₀ le_rfl (le_of_lt hd₂)
    · exact cycArc_disjoint hL0 hv c₀ (le_of_lt hord) le_rfl
    · exact (cycArc_disjoint_singleton hL0 (fun k => (hav k).1) c₀ d₁ d₂).symm
    · exact (cycArc_disjoint_singleton hL0 (fun k => (hav k).2) c₀ d₁ d₂).symm
    · exact (cycArc_disjoint hL0 hv c₀ le_rfl (le_of_lt hd₂)).symm
    · exact cycArc_disjoint hL0 hv c₀ le_rfl le_rfl
    · exact (cycArc_disjoint_singleton hL0 (fun k => (hav k).1) c₀ d₂ L).symm
    · exact (cycArc_disjoint_singleton hL0 (fun k => (hav k).2) c₀ d₂ L).symm
    · exact (cycArc_disjoint hL0 hv c₀ (le_of_lt hord) le_rfl).symm
    · exact (cycArc_disjoint hL0 hv c₀ le_rfl le_rfl).symm
  · intro i j hij
    have hc0_in : v c₀ ∈ cycArc hL0 v c₀ 0 d₁ := ⟨0, le_rfl, hd₁, by rw [cycShift_zero]⟩
    have hc1_in : v c₁ ∈ cycArc hL0 v c₀ d₁ d₂ := ⟨d₁, le_rfl, hord, by rw [cycShift_cyclicDist]⟩
    have hc2_in : v c₂ ∈ cycArc hL0 v c₀ d₂ L := ⟨d₂, le_rfl, hd₂, by rw [cycShift_cyclicDist]⟩
    have h23 := cycArc_adj_next hL0 v hcyc c₀ hd₁ hord
    have h34 := cycArc_adj_next hL0 v hcyc c₀ hord hd₂
    have h42 := cycArc_adj_wrap hL0 v hcyc c₀ hd₁ hd₂
    fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
    · exact ⟨x₀, rfl, y₀, rfl, hxy⟩
    · exact ⟨x₀, rfl, v c₀, hc0_in, hx0⟩
    · exact ⟨x₀, rfl, v c₁, hc1_in, hx1⟩
    · exact ⟨x₀, rfl, v c₂, hc2_in, hx2⟩
    · exact ⟨y₀, rfl, x₀, rfl, hxy.symm⟩
    · exact ⟨y₀, rfl, v c₀, hc0_in, hy0⟩
    · exact ⟨y₀, rfl, v c₁, hc1_in, hy1⟩
    · exact ⟨y₀, rfl, v c₂, hc2_in, hy2⟩
    · exact ⟨v c₀, hc0_in, x₀, rfl, hx0.symm⟩
    · exact ⟨v c₀, hc0_in, y₀, rfl, hy0.symm⟩
    · exact h23
    · obtain ⟨u, hu, w, hw, hadj⟩ := h42; exact ⟨w, hw, u, hu, hadj.symm⟩
    · exact ⟨v c₁, hc1_in, x₀, rfl, hx1.symm⟩
    · exact ⟨v c₁, hc1_in, y₀, rfl, hy1.symm⟩
    · obtain ⟨u, hu, w, hw, hadj⟩ := h23; exact ⟨w, hw, u, hu, hadj.symm⟩
    · exact h34
    · exact ⟨v c₂, hc2_in, x₀, rfl, hx2.symm⟩
    · exact ⟨v c₂, hc2_in, y₀, rfl, hy2.symm⟩
    · exact h42
    · obtain ⟨u, hu, w, hw, hadj⟩ := h34; exact ⟨w, hw, u, hu, hadj.symm⟩

private theorem hasK33MinorSimple_of_strictCyclic4 {N L : ℕ} (hL : 3 ≤ L) {K : SimpleGraph (Fin N)}
    {x₀ y₀ : Fin N} (hxy : K.Adj x₀ y₀)
    {v : Fin L → Fin N} (hv : Function.Injective v)
    (hav : ∀ i : Fin L, v i ≠ x₀ ∧ v i ≠ y₀)
    (hcyc : ∀ i : Fin L, K.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    {a₁ a₂ b₁ b₂ : Fin L} (hord : StrictCyclic4 a₁ b₁ a₂ b₂)
    (hxa1 : K.Adj x₀ (v a₁)) (hxa2 : K.Adj x₀ (v a₂))
    (hyb1 : K.Adj y₀ (v b₁)) (hyb2 : K.Adj y₀ (v b₂)) :
    HasK33MinorSimple K := by
  have hL0 : 0 < L := by omega
  let d₁ := cyclicDist L a₁ b₁
  let d₂ := cyclicDist L a₁ a₂
  let d₃ := cyclicDist L a₁ b₂
  have hd₁ : 0 < d₁ := hord.1
  have hd₁₂ : d₁ < d₂ := hord.2.1
  have hd₂₃ : d₂ < d₃ := hord.2.2
  have hd₃ : d₃ < L := cyclicDist_lt a₁ b₂
  let A : Fin 3 → Set (Fin N) := fun i =>
    match i.1 with
    | 0 => {y₀}
    | 1 => cycArc hL0 v a₁ 0 d₁
    | _ => cycArc hL0 v a₁ d₂ d₃
  let B : Fin 3 → Set (Fin N) := fun j =>
    match j.1 with
    | 0 => {x₀}
    | 1 => cycArc hL0 v a₁ d₁ d₂
    | _ => cycArc hL0 v a₁ d₃ L
  have hpre_sing : ∀ w : Fin N, (K.induce ({w} : Set (Fin N))).Preconnected := fun w => by
    rintro ⟨a, ha⟩ ⟨b, hb⟩; rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; rfl
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Set.singleton_nonempty y₀
    · exact cycArc_nonempty hL0 v a₁ hd₁
    · exact cycArc_nonempty hL0 v a₁ hd₂₃
  · intro j; fin_cases j
    · exact Set.singleton_nonempty x₀
    · exact cycArc_nonempty hL0 v a₁ hd₁₂
    · exact cycArc_nonempty hL0 v a₁ hd₃
  · intro i; fin_cases i
    · exact hpre_sing y₀
    · exact cycArc_preconnected hL0 v hcyc a₁ hd₁
    · exact cycArc_preconnected hL0 v hcyc a₁ hd₂₃
  · intro j; fin_cases j
    · exact hpre_sing x₀
    · exact cycArc_preconnected hL0 v hcyc a₁ hd₁₂
    · exact cycArc_preconnected hL0 v hcyc a₁ hd₃
  · intro i₁ i₂ hij; fin_cases i₁ <;> fin_cases i₂ <;> try (exact absurd rfl hij)
    · exact cycArc_disjoint_singleton hL0 (fun k => (hav k).2) a₁ 0 d₁
    · exact cycArc_disjoint_singleton hL0 (fun k => (hav k).2) a₁ d₂ d₃
    · exact (cycArc_disjoint_singleton hL0 (fun k => (hav k).2) a₁ 0 d₁).symm
    · exact cycArc_disjoint hL0 hv a₁ (le_of_lt hd₁₂) (le_of_lt hd₃)
    · exact (cycArc_disjoint_singleton hL0 (fun k => (hav k).2) a₁ d₂ d₃).symm
    · exact (cycArc_disjoint hL0 hv a₁ (le_of_lt hd₁₂) (le_of_lt hd₃)).symm
  · intro j₁ j₂ hij; fin_cases j₁ <;> fin_cases j₂ <;> try (exact absurd rfl hij)
    · exact cycArc_disjoint_singleton hL0 (fun k => (hav k).1) a₁ d₁ d₂
    · exact cycArc_disjoint_singleton hL0 (fun k => (hav k).1) a₁ d₃ L
    · exact (cycArc_disjoint_singleton hL0 (fun k => (hav k).1) a₁ d₁ d₂).symm
    · exact cycArc_disjoint hL0 hv a₁ (le_of_lt hd₂₃) le_rfl
    · exact (cycArc_disjoint_singleton hL0 (fun k => (hav k).1) a₁ d₃ L).symm
    · exact (cycArc_disjoint hL0 hv a₁ (le_of_lt hd₂₃) le_rfl).symm
  · intro i j; fin_cases i <;> fin_cases j
    · exact Set.disjoint_singleton.mpr hxy.ne.symm
    · exact cycArc_disjoint_singleton hL0 (fun k => (hav k).2) a₁ d₁ d₂
    · exact cycArc_disjoint_singleton hL0 (fun k => (hav k).2) a₁ d₃ L
    · exact (cycArc_disjoint_singleton hL0 (fun k => (hav k).1) a₁ 0 d₁).symm
    · exact cycArc_disjoint hL0 hv a₁ le_rfl (by omega)
    · exact cycArc_disjoint hL0 hv a₁ (by omega) le_rfl
    · exact (cycArc_disjoint_singleton hL0 (fun k => (hav k).1) a₁ d₂ d₃).symm
    · exact (cycArc_disjoint hL0 hv a₁ le_rfl (le_of_lt hd₃)).symm
    · exact cycArc_disjoint hL0 hv a₁ le_rfl le_rfl
  · intro i j
    have ha1_in : v a₁ ∈ cycArc hL0 v a₁ 0 d₁ := ⟨0, le_rfl, hd₁, by rw [cycShift_zero]⟩
    have hb1_in : v b₁ ∈ cycArc hL0 v a₁ d₁ d₂ := ⟨d₁, le_rfl, hd₁₂, by rw [cycShift_cyclicDist]⟩
    have ha2_in : v a₂ ∈ cycArc hL0 v a₁ d₂ d₃ := ⟨d₂, le_rfl, hd₂₃, by rw [cycShift_cyclicDist]⟩
    have hb2_in : v b₂ ∈ cycArc hL0 v a₁ d₃ L := ⟨d₃, le_rfl, hd₃, by rw [cycShift_cyclicDist]⟩
    have h11 := cycArc_adj_next hL0 v hcyc a₁ hd₁ hd₁₂
    have h21 := cycArc_adj_next hL0 v hcyc a₁ hd₁₂ hd₂₃
    have h22 := cycArc_adj_next hL0 v hcyc a₁ hd₂₃ hd₃
    have hwrap := cycArc_adj_wrap hL0 v hcyc a₁ hd₁ hd₃
    fin_cases i <;> fin_cases j
    · exact ⟨y₀, rfl, x₀, rfl, hxy.symm⟩
    · exact ⟨y₀, rfl, v b₁, hb1_in, hyb1⟩
    · exact ⟨y₀, rfl, v b₂, hb2_in, hyb2⟩
    · exact ⟨v a₁, ha1_in, x₀, rfl, hxa1.symm⟩
    · exact h11
    · obtain ⟨u, hu, w, hw, hadj⟩ := hwrap; exact ⟨w, hw, u, hu, hadj.symm⟩
    · exact ⟨v a₂, ha2_in, x₀, rfl, hxa2.symm⟩
    · obtain ⟨u, hu, w, hw, hadj⟩ := h21; exact ⟨w, hw, u, hu, hadj.symm⟩
    · exact h22

/-! ## 3. 3-connected uncontraction step -/

private lemma faceStep_iterate_mod {M : Map} (hM : M.IsClosed) (f : Fin M.F) (n : ℕ) :
    M.faceStep^[n] f = M.faceStep^[n % M.faceLength f] f := by
  have hL : 0 < M.faceLength f := hM.faceLength_pos f
  have hdiv : n = M.faceLength f * (n / M.faceLength f) + n % M.faceLength f :=
    (Nat.div_add_mod n (M.faceLength f)).symm
  conv_lhs => rw [hdiv, Nat.add_comm, Function.iterate_add_apply]
  congr 1
  clear hdiv
  induction (n / M.faceLength f) with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, M.faceStep_iterate_faceLength f, ih]

private theorem embedsSphereFin_of_three_conn {M : ℕ} (hM : 4 ≤ M)
    (K : SimpleGraph (Fin (M + 1))) (h3 : Is3ConnectedFin K)
    (hK5 : ¬ HasK5MinorSimple K) (hK33 : ¬ HasK33MinorSimple K)
    (ih : ∀ K' : SimpleGraph (Fin M), ¬ HasK5MinorSimple K' → ¬ HasK33MinorSimple K' →
      EmbedsSphereFin K') :
    EmbedsSphereFin K := by
  classical
  obtain ⟨x₀, y₀, z, emb, K', hxy, hemb_z, hemb_inj, hemb_surj, hemb_ney, hK'_adj,
    h3', hK5_lift, hK33_lift⟩ := GraphMinor.Wagner.exists_contractible_edge hM K h3
  have hemb' : EmbedsSphereFin K' :=
    ih K' (fun h => hK5 (hK5_lift h)) (fun h => hK33 (hK33_lift h))
  obtain ⟨M_del, f_z, hM_del, hχ_del, hnoz, hnodes_del, hadj_del, hsimple_f, hL3,
    hcorner_ex, hcorner_adj, hnbr_f⟩ :=
    deleteVertex_to_simpleFace hM h3'.2 hemb' z
  let L := M_del.faceLength f_z
  have hL0 : 0 < L := by omega
  let u_c (i : Fin L) : Fin M := (hcorner_ex i.1).choose
  have hu_nez : ∀ i : Fin L, u_c i ≠ z := fun i => (hcorner_ex i.1).choose_spec.1
  have hu_lab : ∀ i : Fin L, M_del.lab (M_del.faceStep^[i.1] f_z) = some (u_c i).1 :=
    fun i => (hcorner_ex i.1).choose_spec.2
  let v (i : Fin L) : Fin (M + 1) := emb (u_c i)
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hu_eq : u_c i = u_c j := hemb_inj hij
    have hlab_eq : M_del.lab (M_del.faceStep^[i.1] f_z) = M_del.lab (M_del.faceStep^[j.1] f_z) := by
      rw [hu_lab i, hu_lab j, hu_eq]
    have hsv := hM_del.2.2 _ _ (u_c i).1 (hu_lab i) (hlab_eq.symm.trans (hu_lab i))
    exact hsimple_f.2 i j hsv
  have hv_avoid : ∀ i : Fin L, v i ≠ x₀ ∧ v i ≠ y₀ := fun i =>
    ⟨fun h => hu_nez i (hemb_inj (h.trans hemb_z.symm)), hemb_ney (u_c i)⟩
  have hv_cyc : ∀ i : Fin L, K.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ hL0⟩) := by
    intro i
    let j : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ hL0⟩
    have hj_lab : M_del.lab (M_del.faceStep^[i.1 + 1] f_z) = some (u_c j).1 := by
      rw [faceStep_iterate_mod hM_del.1 f_z (i.1 + 1)]
      exact hu_lab j
    have hadj' : K'.Adj (u_c i) (u_c j) := hcorner_adj i.1 (u_c i) (u_c j) (hu_lab i) hj_lab
    have hspec := (hK'_adj (u_c i) (u_c j)).mp hadj'
    rcases hspec.2 with ⟨_, _, h⟩ | ⟨hz, _⟩ | ⟨hz, _⟩
    · exact h
    · exact absurd hz (hu_nez i)
    · exact absurd hz (hu_nez j)
  -- Every neighbor `w ≠ y₀` of `x₀` (resp. `w ≠ x₀` of `y₀`) appears on the cycle `v`.
  have hnbr_on_v : ∀ w : Fin (M + 1), w ≠ x₀ → w ≠ y₀ →
      (K.Adj x₀ w ∨ K.Adj y₀ w) → ∃ i : Fin L, v i = w := by
    intro w hwx hwy hor
    obtain ⟨u, hu⟩ := hemb_surj w hwy
    have huz : u ≠ z := fun h => hwx (by rw [← hu, h, hemb_z])
    have hzu : K'.Adj z u := (hK'_adj z u).mpr ⟨huz.symm, Or.inr (Or.inl ⟨rfl, by rwa [hu]⟩)⟩
    obtain ⟨k, hk, hklab⟩ := hnbr_f u hzu
    refine ⟨⟨k, hk⟩, ?_⟩
    have hEq : u_c ⟨k, hk⟩ = u :=
      Fin.ext (Option.some.inj ((hu_lab ⟨k, hk⟩).symm.trans hklab))
    rw [show v ⟨k, hk⟩ = emb (u_c ⟨k, hk⟩) from rfl, hEq, hu]
  let X : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => K.Adj x₀ (v i))
  let Y : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => K.Adj y₀ (v i))
  have hX2 : 2 ≤ X.card := by
    obtain ⟨w₁, w₂, w₃, h12, h13, h23, ha1, ha2, ha3⟩ :=
      GraphMinor.Wagner.exists_three_neighbors_of_is3ConnectedFin h3 x₀
    have hpair : ∃ a b : Fin (M + 1), a ≠ b ∧ a ≠ x₀ ∧ b ≠ x₀ ∧ a ≠ y₀ ∧ b ≠ y₀ ∧
        K.Adj x₀ a ∧ K.Adj x₀ b := by
      by_cases h1 : w₁ = y₀
      · exact ⟨w₂, w₃, h23, ha2.ne.symm, ha3.ne.symm, fun h => h12 (h1.trans h.symm),
          fun h => h13 (h1.trans h.symm), ha2, ha3⟩
      · by_cases h2 : w₂ = y₀
        · exact ⟨w₁, w₃, h13, ha1.ne.symm, ha3.ne.symm, h1,
            fun h => h23 (h2.trans h.symm), ha1, ha3⟩
        · exact ⟨w₁, w₂, h12, ha1.ne.symm, ha2.ne.symm, h1, h2, ha1, ha2⟩
    obtain ⟨a, b, hab, hax, hbx, hay, hby, hxa, hxb⟩ := hpair
    obtain ⟨ia, hia⟩ := hnbr_on_v a hax hay (Or.inl hxa)
    obtain ⟨ib, hib⟩ := hnbr_on_v b hbx hby (Or.inl hxb)
    have hiab : ia ≠ ib := fun h => hab (by rw [← hia, ← hib, h])
    have hsub : ({ia, ib} : Finset (Fin L)) ⊆ X := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl <;> [rwa [hia]; rwa [hib]]
    calc 2 = ({ia, ib} : Finset (Fin L)).card := (Finset.card_pair hiab).symm
      _ ≤ X.card := Finset.card_le_card hsub
  have hY2 : 2 ≤ Y.card := by
    obtain ⟨w₁, w₂, w₃, h12, h13, h23, ha1, ha2, ha3⟩ :=
      GraphMinor.Wagner.exists_three_neighbors_of_is3ConnectedFin h3 y₀
    have hpair : ∃ a b : Fin (M + 1), a ≠ b ∧ a ≠ x₀ ∧ b ≠ x₀ ∧ a ≠ y₀ ∧ b ≠ y₀ ∧
        K.Adj y₀ a ∧ K.Adj y₀ b := by
      by_cases h1 : w₁ = x₀
      · exact ⟨w₂, w₃, h23, fun h => h12 (h1.trans h.symm), fun h => h13 (h1.trans h.symm),
          ha2.ne.symm, ha3.ne.symm, ha2, ha3⟩
      · by_cases h2 : w₂ = x₀
        · exact ⟨w₁, w₃, h13, h1, fun h => h23 (h2.trans h.symm),
            ha1.ne.symm, ha3.ne.symm, ha1, ha3⟩
        · exact ⟨w₁, w₂, h12, h1, h2, ha1.ne.symm, ha2.ne.symm, ha1, ha2⟩
    obtain ⟨a, b, hab, hax, hbx, hay, hby, hya, hyb⟩ := hpair
    obtain ⟨ia, hia⟩ := hnbr_on_v a hax hay (Or.inr hya)
    obtain ⟨ib, hib⟩ := hnbr_on_v b hbx hby (Or.inr hyb)
    have hiab : ia ≠ ib := fun h => hab (by rw [← hia, ← hib, h])
    have hsub : ({ia, ib} : Finset (Fin L)) ⊆ Y := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl <;> [rwa [hia]; rwa [hib]]
    calc 2 = ({ia, ib} : Finset (Fin L)).card := (Finset.card_pair hiab).symm
      _ ≤ Y.card := Finset.card_le_card hsub
  -- Apply the cycle separation dichotomy!
  rcases cycle_separation_dichotomy hL3 X Y hX2 hY2 with ⟨p, q, hpq, hXp, hYq⟩ | h3comm | h4alt
  · -- Separated case: relabel `M_del` via `emb`, rotate `f_z` to `faceStep^[p.1] f_z`, and call `insertEdgeInFace`.
    let labRel (fl : Fin M_del.F) : Option ℕ :=
      match M_del.lab fl with
      | some n => if h : n < M then some (emb ⟨n, h⟩).1 else none
      | none => none
    let R_del : NodeMap := ⟨M_del.toMap, labRel⟩
    have hR_del : R_del.IsValid := by
      refine ⟨hM_del.1, ?_, ?_⟩
      · intro fl
        have h1 := (hM_del.2.1 fl).1
        have h2 := (hM_del.2.1 fl).2
        exact ⟨by dsimp only [R_del, labRel]; rw [h1], by dsimp only [R_del, labRel]; rw [h2]⟩
      · intro a b w ha hb
        dsimp only [R_del, labRel] at ha hb
        cases hma : M_del.lab a with
        | none => rw [hma] at ha; cases ha
        | some na =>
          rw [hma] at ha
          cases hmb : M_del.lab b with
          | none => rw [hmb] at hb; cases hb
          | some nb =>
            rw [hmb] at hb
            dsimp only at ha hb
            split_ifs at ha with hna
            split_ifs at hb with hnb
            have heq : emb ⟨na, hna⟩ = emb ⟨nb, hnb⟩ :=
              Fin.ext ((Option.some.inj ha).trans (Option.some.inj hb).symm)
            have hnab : na = nb := congrArg Fin.val (hemb_inj heq)
            subst hnab
            exact hM_del.2.2 a b na hma hmb
    have hR_lab_of : ∀ fl : Fin M_del.F, ∀ u : Fin M,
        M_del.lab fl = some u.1 → R_del.lab fl = some (emb u).1 := by
      intro fl u hfl
      dsimp only [R_del, labRel]; rw [hfl]; simp [u.2]
    have hx₀_not : ¬ R_del.IsNode x₀.1 := by
      rintro ⟨fl, hfl⟩
      dsimp only [R_del, labRel] at hfl
      cases hm : M_del.lab fl with
      | none => rw [hm] at hfl; cases hfl
      | some n =>
        rw [hm] at hfl; dsimp only at hfl; split_ifs at hfl with hn
        have heq : (⟨n, hn⟩ : Fin M) = z := hemb_inj ((Fin.ext (Option.some.inj hfl)).trans hemb_z.symm)
        exact hnoz ⟨fl, by rw [hm, ← heq]⟩
    have hy₀_not : ¬ R_del.IsNode y₀.1 := by
      rintro ⟨fl, hfl⟩
      dsimp only [R_del, labRel] at hfl
      cases hm : M_del.lab fl with
      | none => rw [hm] at hfl; cases hfl
      | some n =>
        rw [hm] at hfl; dsimp only at hfl; split_ifs at hfl with hn
        exact hemb_ney ⟨n, hn⟩ (Fin.ext (Option.some.inj hfl))
    let f_p : Fin R_del.F := R_del.faceStep^[p.1] f_z
    have hfl_p : R_del.faceLength f_p = L :=
      hM_del.1.faceLength_eq_of_sameFace (M_del.sameFace_faceStep_iterate f_z p.1)
    let m := cyclicDist L p q
    have hm1 : 1 ≤ m := (cyclicDist_pos_iff p q).mpr hpq
    have hmL : m < R_del.faceLength f_p := by rw [hfl_p]; exact cyclicDist_lt p q
    obtain ⟨M_fin, hM_fin, hχ_fin, hnodes_fin, hx₀_in, hy₀_in, hadj_old, hxy_fin, hx_fan, hy_fan⟩ :=
      NodeMap.insertEdgeInFace hR_del hχ_del (f := f_p) (by omega) hm1 hmL
        (Fin.val_ne_of_ne hxy.ne) hx₀_not hy₀_not
    have hfp_step_lab : ∀ k : ℕ,
        R_del.lab (R_del.faceStep^[k] f_p) = some (v (cycShift hL0 p k)).1 := by
      intro k
      have hiter : R_del.faceStep^[k] f_p = M_del.faceStep^[(p.1 + k) % L] f_z := by
        change M_del.faceStep^[k] (M_del.faceStep^[p.1] f_z) = _
        rw [← Function.iterate_add_apply, Nat.add_comm]
        exact faceStep_iterate_mod hM_del.1 f_z (p.1 + k)
      rw [hiter]
      exact hR_lab_of _ _ (hu_lab (cycShift hL0 p k))
    refine ⟨M_fin, hM_fin, hχ_fin, ?_, ?_⟩
    · intro u
      by_cases huy : u = y₀
      · subst huy; exact hy₀_in
      · by_cases hux : u = x₀
        · subst hux; exact hx₀_in
        · obtain ⟨w, hw⟩ := hemb_surj u huy
          have hwz : w ≠ z := fun h => hux (by rw [← hw, h, hemb_z])
          obtain ⟨fl, hfl⟩ := hnodes_del w hwz
          exact hnodes_fin u.1 ⟨fl, by rw [← hw]; exact hR_lab_of fl w hfl⟩
    · intro a b hab
      have hswap : ∀ {u v : Fin (M + 1)},
          (∃ fl : Fin M_fin.F, M_fin.lab fl = some u.1 ∧ M_fin.lab (M_fin.t0 fl) = some v.1) →
          ∃ fl : Fin M_fin.F, M_fin.lab fl = some v.1 ∧ M_fin.lab (M_fin.t0 fl) = some u.1 := by
        rintro u v ⟨fl, h1, h2⟩
        exact ⟨M_fin.t0 fl, h2, by rw [hM_fin.1.t0_t0]; exact h1⟩
      have hx_edge : ∀ w : Fin (M + 1), K.Adj x₀ w →
          ∃ fl : Fin M_fin.F, M_fin.lab fl = some x₀.1 ∧ M_fin.lab (M_fin.t0 fl) = some w.1 := by
        intro w hxw
        by_cases hwy : w = y₀
        · subst hwy; exact hxy_fin
        · obtain ⟨i, rfl⟩ := hnbr_on_v w hxw.ne.symm hwy (Or.inl hxw)
          have hiX : i ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩
          have hk : cyclicDist L p i ≤ m := hXp i hiX
          have hlab := hfp_step_lab (cyclicDist L p i)
          rw [cycShift_cyclicDist] at hlab
          exact hx_fan (cyclicDist L p i) hk (v i).1 hlab
      have hy_edge : ∀ w : Fin (M + 1), K.Adj y₀ w →
          ∃ fl : Fin M_fin.F, M_fin.lab fl = some y₀.1 ∧ M_fin.lab (M_fin.t0 fl) = some w.1 := by
        intro w hyw
        by_cases hwx : w = x₀
        · subst hwx; exact hswap hxy_fin
        · obtain ⟨i, rfl⟩ := hnbr_on_v w hwx hyw.ne.symm (Or.inr hyw)
          have hiY : i ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw⟩
          have hiy : inClosedArc q p i := hYq i hiY
          by_cases hip : i = p
          · subst hip
            have hlab := hfp_step_lab L
            rw [cycShift_L] at hlab
            exact hy_fan L (by omega) (by rw [hfl_p]) (v i).1 hlab
          · have hbd := cyclicDist_of_inClosedArc_comp hpq hiy hip
            have hlab := hfp_step_lab (cyclicDist L p i)
            rw [cycShift_cyclicDist] at hlab
            exact hy_fan (cyclicDist L p i) hbd.1 (by rw [hfl_p]; exact le_of_lt hbd.2) (v i).1 hlab
      by_cases hax : a = x₀
      · subst hax; exact hx_edge b hab
      · by_cases hbx : b = x₀
        · subst hbx; exact hswap (hx_edge a hab.symm)
        · by_cases hay : a = y₀
          · subst hay; exact hy_edge b hab
          · by_cases hby : b = y₀
            · subst hby; exact hswap (hy_edge a hab.symm)
            · obtain ⟨wa, hwa⟩ := hemb_surj a hay
              obtain ⟨wb, hwb⟩ := hemb_surj b hby
              have hwaz : wa ≠ z := fun h => hax (by rw [← hwa, h, hemb_z])
              have hwbz : wb ≠ z := fun h => hbx (by rw [← hwb, h, hemb_z])
              have hwab : K'.Adj wa wb := (hK'_adj wa wb).mpr
                ⟨fun h => hab.ne (by rw [← hwa, ← hwb, h]),
                 Or.inl ⟨hwaz, hwbz, by rwa [hwa, hwb]⟩⟩
              obtain ⟨fl, hfl1, hfl2⟩ := hadj_del wa wb hwaz hwbz hwab
              exact hadj_old a.1 b.1 ⟨fl, by rw [← hwa]; exact hR_lab_of fl wa hfl1,
                by rw [← hwb]; exact hR_lab_of (M_del.t0 fl) wb hfl2⟩
  · -- `|X ∩ Y| ≥ 3` → `K_5` minor!
    exfalso; apply hK5
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < (X ∩ Y).card)
    have hc1_pos : 0 < ((X ∩ Y).erase c₀).card := by rw [Finset.card_erase_of_mem hc₀]; omega
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp hc1_pos
    have hc01 : c₀ ≠ c₁ := (Finset.mem_erase.mp hc₁).1.symm
    have hc₁' : c₁ ∈ X ∩ Y := (Finset.mem_erase.mp hc₁).2
    have hc2_pos : 0 < (((X ∩ Y).erase c₀).erase c₁).card := by
      rw [Finset.card_erase_of_mem hc₁, Finset.card_erase_of_mem hc₀]; omega
    obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp hc2_pos
    have hc12 : c₁ ≠ c₂ := (Finset.mem_erase.mp hc₂).1.symm
    have hc02 : c₀ ≠ c₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc₂).2).1.symm
    have hc₂' : c₂ ∈ X ∩ Y := (Finset.mem_erase.mp (Finset.mem_erase.mp hc₂).2).2
    have hmem : ∀ c ∈ X ∩ Y, K.Adj x₀ (v c) ∧ K.Adj y₀ (v c) := fun c hc =>
      ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hc).1).2,
       (Finset.mem_filter.mp (Finset.mem_inter.mp hc).2).2⟩
    exact hasK5MinorSimple_of_three_common hL3 hxy hv_inj hv_avoid hv_cyc hc01 hc02 hc12
      (hmem c₀ hc₀).1 (hmem c₁ hc₁').1 (hmem c₂ hc₂').1
      (hmem c₀ hc₀).2 (hmem c₁ hc₁').2 (hmem c₂ hc₂').2
  · -- Strict cyclic alternation `(a₁, b₁, a₂, b₂)` → `K_{3,3}` minor!
    exfalso; apply hK33
    obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hord⟩ := h4alt
    exact hasK33MinorSimple_of_strictCyclic4 hL3 hxy hv_inj hv_avoid hv_cyc hord
      (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
      (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2

/-! ## 4. `(≤ 2)`-cut reduction and strong induction on `N` -/

private lemma hasK5MinorSimple_comap {α β : Type*} {K : SimpleGraph β} {f : α → β}
    (hf : Function.Injective f) (h : HasK5MinorSimple (K.comap f)) :
    HasK5MinorSimple K := by
  obtain ⟨B, hne, hpre, hdisj, hadj⟩ := h
  refine ⟨fun i => f '' B i, fun i => (hne i).image f, ?_, ?_, ?_⟩
  · intro i
    rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
    obtain ⟨p⟩ := hpre i ⟨u, hu⟩ ⟨v, hv⟩
    let φ : (K.comap f).induce (B i) →g K.induce (f '' B i) :=
      ⟨fun x => ⟨f x.1, x.1, x.2, rfl⟩, fun h => h⟩
    exact ⟨p.map φ⟩
  · intro i j hij
    exact Set.disjoint_image_of_injective hf (hdisj hij)
  · intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := hadj hij
    exact ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, huv⟩

private lemma hasK33MinorSimple_comap {α β : Type*} {K : SimpleGraph β} {f : α → β}
    (hf : Function.Injective f) (h : HasK33MinorSimple (K.comap f)) :
    HasK33MinorSimple K := by
  obtain ⟨A, B, hAne, hBne, hApre, hBpre, hAdisj, hBdisj, hABdisj, hadj⟩ := h
  refine ⟨fun i => f '' A i, fun j => f '' B j,
    fun i => (hAne i).image f, fun j => (hBne j).image f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
    obtain ⟨p⟩ := hApre i ⟨u, hu⟩ ⟨v, hv⟩
    let φ : (K.comap f).induce (A i) →g K.induce (f '' A i) :=
      ⟨fun x => ⟨f x.1, x.1, x.2, rfl⟩, fun h => h⟩
    exact ⟨p.map φ⟩
  · intro j; rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
    obtain ⟨p⟩ := hBpre j ⟨u, hu⟩ ⟨v, hv⟩
    let φ : (K.comap f).induce (B j) →g K.induce (f '' B j) :=
      ⟨fun x => ⟨f x.1, x.1, x.2, rfl⟩, fun h => h⟩
    exact ⟨p.map φ⟩
  · intro i₁ i₂ h; exact Set.disjoint_image_of_injective hf (hAdisj h)
  · intro j₁ j₂ h; exact Set.disjoint_image_of_injective hf (hBdisj h)
  · intro i j; exact Set.disjoint_image_of_injective hf (hABdisj i j)
  · intro i j
    obtain ⟨u, hu, v, hv, huv⟩ := hadj i j
    exact ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, huv⟩

/-- Unified minor-lifting lemma across a `2`-cut `{a, b}`: given a torso `T` on `A` whose only
extra edge is `ab`, and a nonempty `K`-connected subset `D ⊆ V \ A` adjacent to both `a` and `b`,
every minor branch family in `T` lifts to a `K`-branch family preserving disjointness,
nonemptiness, preconnectedness, and all cross-adjacencies (by absorbing `D` into the unique branch
containing `a`, if any). -/
private lemma lift_branches_from_two_cut_torso {N : ℕ} {K : SimpleGraph (Fin N)}
    {A : Finset (Fin N)} {a b : Fin N}
    {e : Fin A.card ≃ {x : Fin N // x ∈ A}} {T : SimpleGraph (Fin A.card)}
    (hT : ∀ i j, T.Adj i j → K.Adj (e i).1 (e j).1 ∨
      ((e i).1 = a ∧ (e j).1 = b) ∨ ((e i).1 = b ∧ (e j).1 = a))
    {D : Set (Fin N)} (_hD_ne : D.Nonempty) (hD_pre : (K.induce D).Preconnected)
    (hD_out : ∀ d ∈ D, d ∉ A)
    (hDa : ∃ x ∈ D, K.Adj a x) (hDb : ∃ y ∈ D, K.Adj b y)
    {ι : Type*} (B : ι → Set (Fin A.card))
    (hne : ∀ i, (B i).Nonempty)
    (hpre : ∀ i, (T.induce (B i)).Preconnected)
    (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (B i) (B j)) :
    ∃ B' : ι → Set (Fin N),
      (∀ i, (B' i).Nonempty) ∧
      (∀ i, (K.induce (B' i)).Preconnected) ∧
      (∀ ⦃i j⦄, i ≠ j → Disjoint (B' i) (B' j)) ∧
      (∀ ⦃i j⦄, i ≠ j → (∃ u ∈ B i, ∃ v ∈ B j, T.Adj u v) →
        ∃ u ∈ B' i, ∃ v ∈ B' j, K.Adj u v) := by
  classical
  let f : Fin A.card → Fin N := fun k => (e k).1
  have hf_inj : Function.Injective f := fun i j h => e.injective (Subtype.ext h)
  have hf_mem : ∀ k, f k ∈ A := fun k => (e k).2
  obtain ⟨xa, hxaD, haxa⟩ := hDa
  obtain ⟨yb, hybD, hbyb⟩ := hDb
  let B' : ι → Set (Fin N) := fun i =>
    (f '' B i) ∪ (if a ∈ f '' B i then D else ∅)
  refine ⟨B', ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨u, hu⟩ := hne i
    exact ⟨f u, Or.inl ⟨u, hu, rfl⟩⟩
  · intro i
    by_cases ha : a ∈ f '' B i
    · have hB'_eq : B' i = (f '' B i) ∪ D := by simp only [B', ha, ↓reduceIte]
      have hD_reach : ∀ d₁ (hd₁ : d₁ ∈ D), ∀ d₂ (hd₂ : d₂ ∈ D),
          (K.induce (B' i)).Reachable ⟨d₁, hB'_eq ▸ Or.inr hd₁⟩ ⟨d₂, hB'_eq ▸ Or.inr hd₂⟩ := by
        intro d₁ hd₁ d₂ hd₂
        obtain ⟨p⟩ := hD_pre ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
        let φ : K.induce D →g K.induce (B' i) := ⟨fun x => ⟨x.1, hB'_eq ▸ Or.inr x.2⟩, fun h => h⟩
        exact ⟨p.map φ⟩
      have hlift_T : ∀ {u v : B i} (p : (T.induce (B i)).Walk u v),
          (K.induce (B' i)).Reachable ⟨f u.1, Or.inl ⟨u.1, u.2, rfl⟩⟩
            ⟨f v.1, Or.inl ⟨v.1, v.2, rfl⟩⟩ := by
        intro u v p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy rest ih =>
          have hstep : (K.induce (B' i)).Reachable ⟨f x.1, Or.inl ⟨x.1, x.2, rfl⟩⟩
              ⟨f y.1, Or.inl ⟨y.1, y.2, rfl⟩⟩ := by
            rcases hT x.1 y.1 hxy with hK | ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact SimpleGraph.Adj.reachable hK
            · have h1 : (K.induce (B' i)).Reachable ⟨f x.1, Or.inl ⟨x.1, x.2, rfl⟩⟩
                  ⟨xa, hB'_eq ▸ Or.inr hxaD⟩ :=
                SimpleGraph.Adj.reachable (by show K.Adj (f x.1) xa; dsimp only [f]; rw [hx]; exact haxa)
              have h2 := hD_reach xa hxaD yb hybD
              have h3 : (K.induce (B' i)).Reachable ⟨yb, hB'_eq ▸ Or.inr hybD⟩
                  ⟨f y.1, Or.inl ⟨y.1, y.2, rfl⟩⟩ :=
                SimpleGraph.Adj.reachable (by show K.Adj yb (f y.1); dsimp only [f]; rw [hy]; exact hbyb.symm)
              exact h1.trans (h2.trans h3)
            · have h1 : (K.induce (B' i)).Reachable ⟨f x.1, Or.inl ⟨x.1, x.2, rfl⟩⟩
                  ⟨yb, hB'_eq ▸ Or.inr hybD⟩ :=
                SimpleGraph.Adj.reachable (by show K.Adj (f x.1) yb; dsimp only [f]; rw [hx]; exact hbyb)
              have h2 := hD_reach yb hybD xa hxaD
              have h3 : (K.induce (B' i)).Reachable ⟨xa, hB'_eq ▸ Or.inr hxaD⟩
                  ⟨f y.1, Or.inl ⟨y.1, y.2, rfl⟩⟩ :=
                SimpleGraph.Adj.reachable (by show K.Adj xa (f y.1); dsimp only [f]; rw [hy]; exact haxa.symm)
              exact h1.trans (h2.trans h3)
          exact hstep.trans ih
      obtain ⟨ka, hkaB, hka_eq⟩ := ha
      have hto_a : ∀ z : B' i,
          (K.induce (B' i)).Reachable z ⟨a, Or.inl ⟨ka, hkaB, hka_eq⟩⟩ := by
        intro ⟨w, hw⟩
        have hw' : w ∈ (f '' B i) ∪ D := hB'_eq ▸ hw
        rcases hw' with ⟨u, huB, rfl⟩ | hwD
        · obtain ⟨p⟩ := hpre i ⟨u, huB⟩ ⟨ka, hkaB⟩
          have hr := hlift_T p
          convert hr using 2; exact Subtype.ext hka_eq.symm
        · have h1 := hD_reach w hwD xa hxaD
          have h2 : (K.induce (B' i)).Reachable ⟨xa, hB'_eq ▸ Or.inr hxaD⟩
              ⟨a, Or.inl ⟨ka, hkaB, hka_eq⟩⟩ :=
            SimpleGraph.Adj.reachable haxa.symm
          exact h1.trans h2
      intro z₁ z₂
      exact (hto_a z₁).trans (hto_a z₂).symm
    · have hB'_eq : B' i = f '' B i := by simp only [B', ha, ↓reduceIte, Set.union_empty]
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
      obtain ⟨u₁, hu₁, rfl⟩ : w₁ ∈ f '' B i := hB'_eq ▸ hw₁
      obtain ⟨u₂, hu₂, rfl⟩ : w₂ ∈ f '' B i := hB'_eq ▸ hw₂
      obtain ⟨p⟩ := hpre i ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
      have hwalk : ∀ {x y : B i} (q : (T.induce (B i)).Walk x y),
          (K.induce (B' i)).Reachable ⟨f x.1, Or.inl ⟨x.1, x.2, rfl⟩⟩
            ⟨f y.1, Or.inl ⟨y.1, y.2, rfl⟩⟩ := by
        intro x y q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy rest ih =>
          have hK : K.Adj (f x.1) (f y.1) := by
            rcases hT x.1 y.1 hxy with hK | ⟨hx, _⟩ | ⟨_, hy⟩
            · exact hK
            · exact absurd ⟨x.1, x.2, hx⟩ ha
            · exact absurd ⟨y.1, y.2, hy⟩ ha
          exact (SimpleGraph.Adj.reachable (G := K.induce (B' i))
            (u := ⟨f x.1, Or.inl ⟨x.1, x.2, rfl⟩⟩) (v := ⟨f y.1, Or.inl ⟨y.1, y.2, rfl⟩⟩) hK).trans ih
      exact hwalk p
  · intro i j hij
    rw [Set.disjoint_left]
    intro w hwi hwj
    have hD_disj : ∀ k, w ∈ f '' B k → w ∉ D := by
      rintro k ⟨u, _, rfl⟩ hwD; exact hD_out (f u) hwD (hf_mem u)
    rcases hwi with hwi | hwi <;> rcases hwj with hwj | hwj
    · exact Set.disjoint_left.mp (Set.disjoint_image_of_injective hf_inj (hdisj hij)) hwi hwj
    · split_ifs at hwj with haj
      · exact hD_disj i hwi hwj
      · exact hwj
    · split_ifs at hwi with hai
      · exact hD_disj j hwj hwi
      · exact hwi
    · split_ifs at hwi with hai
      · split_ifs at hwj with haj
        · exact Set.disjoint_left.mp (Set.disjoint_image_of_injective hf_inj (hdisj hij)) hai haj
        · exact hwj
      · exact hwi
  · intro i j _ ⟨u, hu, v, hv, huv⟩
    rcases hT u v huv with hK | ⟨hu_a, hv_b⟩ | ⟨hu_b, hv_a⟩
    · exact ⟨f u, Or.inl ⟨u, hu, rfl⟩, f v, Or.inl ⟨v, hv, rfl⟩, hK⟩
    · have hai : a ∈ f '' B i := ⟨u, hu, hu_a⟩
      exact ⟨yb, Or.inr (by simp [hai, hybD]), f v, Or.inl ⟨v, hv, rfl⟩,
        by dsimp only [f]; rw [hv_b]; exact hbyb.symm⟩
    · have haj : a ∈ f '' B j := ⟨v, hv, hv_a⟩
      exact ⟨f u, Or.inl ⟨u, hu, rfl⟩, yb, Or.inr (by simp [haj, hybD]),
        by dsimp only [f]; rw [hu_b]; exact hbyb⟩

private lemma hasK5MinorSimple_of_two_cut_torso {N : ℕ} {K : SimpleGraph (Fin N)}
    {A : Finset (Fin N)} {a b : Fin N}
    {e : Fin A.card ≃ {x : Fin N // x ∈ A}} {T : SimpleGraph (Fin A.card)}
    (hT : ∀ i j, T.Adj i j → K.Adj (e i).1 (e j).1 ∨
      ((e i).1 = a ∧ (e j).1 = b) ∨ ((e i).1 = b ∧ (e j).1 = a))
    {D : Set (Fin N)} (_hD_ne : D.Nonempty) (hD_pre : (K.induce D).Preconnected)
    (hD_out : ∀ d ∈ D, d ∉ A)
    (hDa : ∃ x ∈ D, K.Adj a x) (hDb : ∃ y ∈ D, K.Adj b y)
    (h : HasK5MinorSimple T) : HasK5MinorSimple K := by
  obtain ⟨B, hne, hpre, hdisj, hadj⟩ := h
  obtain ⟨B', hne', hpre', hdisj', hadj'⟩ :=
    lift_branches_from_two_cut_torso hT _hD_ne hD_pre hD_out hDa hDb B hne hpre hdisj
  exact ⟨B', hne', hpre', hdisj', fun _ _ hij => hadj' hij (hadj hij)⟩

private lemma hasK33MinorSimple_of_two_cut_torso {N : ℕ} {K : SimpleGraph (Fin N)}
    {A : Finset (Fin N)} {a b : Fin N}
    {e : Fin A.card ≃ {x : Fin N // x ∈ A}} {T : SimpleGraph (Fin A.card)}
    (hT : ∀ i j, T.Adj i j → K.Adj (e i).1 (e j).1 ∨
      ((e i).1 = a ∧ (e j).1 = b) ∨ ((e i).1 = b ∧ (e j).1 = a))
    {D : Set (Fin N)} (_hD_ne : D.Nonempty) (hD_pre : (K.induce D).Preconnected)
    (hD_out : ∀ d ∈ D, d ∉ A)
    (hDa : ∃ x ∈ D, K.Adj a x) (hDb : ∃ y ∈ D, K.Adj b y)
    (h : HasK33MinorSimple T) : HasK33MinorSimple K := by
  obtain ⟨A_br, B_br, hAne, hBne, hApre, hBpre, hAdisj, hBdisj, hABdisj, hadj⟩ := h
  let F : Fin 3 ⊕ Fin 3 → Set (Fin A.card) := Sum.elim A_br B_br
  have hFne : ∀ s, (F s).Nonempty := fun s => by cases s <;> [exact hAne _; exact hBne _]
  have hFpre : ∀ s, (T.induce (F s)).Preconnected := fun s => by
    cases s <;> [exact hApre _; exact hBpre _]
  have hFdisj : ∀ ⦃s₁ s₂⦄, s₁ ≠ s₂ → Disjoint (F s₁) (F s₂) := by
    intro s₁ s₂ hne
    cases s₁ <;> cases s₂
    · exact hAdisj (fun h => hne (congrArg Sum.inl h))
    · exact hABdisj _ _
    · exact (hABdisj _ _).symm
    · exact hBdisj (fun h => hne (congrArg Sum.inr h))
  obtain ⟨F', hF'ne, hF'pre, hF'disj, hF'adj⟩ :=
    lift_branches_from_two_cut_torso hT _hD_ne hD_pre hD_out hDa hDb F hFne hFpre hFdisj
  refine ⟨fun i => F' (Sum.inl i), fun j => F' (Sum.inr j),
    fun i => hF'ne (Sum.inl i), fun j => hF'ne (Sum.inr j),
    fun i => hF'pre (Sum.inl i), fun j => hF'pre (Sum.inr j),
    fun _ _ h => hF'disj (fun heq => h (Sum.inl.inj heq)),
    fun _ _ h => hF'disj (fun heq => h (Sum.inr.inj heq)),
    fun i j => hF'disj Sum.inl_ne_inr,
    fun i j => hF'adj Sum.inl_ne_inr (hadj i j)⟩

/-- Partition `Fin N` across a disconnecting set `S` into `C₁` (one connected component of `K - S`)
and `C₂ = (univ \ S) \ C₁`, both nonempty, with no `K`-edges between `C₁` and `C₂`. -/
private lemma split_of_not_connected {N : ℕ} {K : SimpleGraph (Fin N)}
    {S : Finset (Fin N)} (hSN : S.card < N)
    (hdisc : ¬ (K.induce {x : Fin N | x ∉ S}).Connected) :
    ∃ C₁ C₂ : Finset (Fin N),
      C₁.Nonempty ∧ C₂.Nonempty ∧
      Disjoint C₁ S ∧ Disjoint C₂ S ∧ Disjoint C₁ C₂ ∧
      C₁ ∪ C₂ ∪ S = Finset.univ ∧
      (K.induce (C₁ : Set (Fin N))).Preconnected ∧
      (∀ x ∈ C₁, ∀ y ∈ C₂, ¬ K.Adj x y) := by
  classical
  have hcomp_ne : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hsub : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨u₀, hu₀⟩ := hcomp_ne
  have hu₀S : u₀ ∉ S := (Finset.mem_sdiff.mp hu₀).2
  let C₁ : Finset (Fin N) :=
    Finset.univ.filter (fun x => ∃ hx : x ∉ S, (K.induce {v : Fin N | v ∉ S}).Reachable ⟨u₀, hu₀S⟩ ⟨x, hx⟩)
  let C₂ : Finset (Fin N) := (Finset.univ \ S) \ C₁
  have hu₀C₁ : u₀ ∈ C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀S, SimpleGraph.Reachable.refl _⟩
  have hC₁_out : ∀ x ∈ C₁, x ∉ S := fun x hx => (Finset.mem_filter.mp hx).2.choose
  have hC₂_ne : C₂.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hdisc
    refine { nonempty := ⟨⟨u₀, hu₀S⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    have hmem : ∀ z, z ∉ S → z ∈ C₁ := fun z hz => by
      by_contra hz1
      have : z ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩, hz1⟩
      rw [hne] at this; exact Finset.notMem_empty z this
    have hx1 := (Finset.mem_filter.mp (hmem x hx)).2.choose_spec
    have hy1 := (Finset.mem_filter.mp (hmem y hy)).2.choose_spec
    exact hx1.symm.trans hy1
  have hdisj1S : Disjoint C₁ S := Finset.disjoint_left.mpr fun x hx => hC₁_out x hx
  have hdisj2S : Disjoint C₂ S := Finset.disjoint_left.mpr fun x hx =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
  have hdisj12 : Disjoint C₁ C₂ := Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp hx).2
  have hU : C₁ ∪ C₂ ∪ S = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · by_cases hx1 : x ∈ C₁
      · exact Or.inl (Or.inl hx1)
      · exact Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩, hx1⟩))
  have hno_edge : ∀ x ∈ C₁, ∀ y ∈ C₂, ¬ K.Adj x y := by
    intro x hx y hy hxy
    have hx_r := (Finset.mem_filter.mp hx).2.choose_spec
    have hyS : y ∉ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
    have hy_r : (K.induce {v : Fin N | v ∉ S}).Reachable ⟨u₀, hu₀S⟩ ⟨y, hyS⟩ :=
      hx_r.trans (SimpleGraph.Adj.reachable hxy)
    have hy1 : y ∈ C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS, hy_r⟩
    exact (Finset.mem_sdiff.mp hy).2 hy1
  have hC₁_pre : (K.induce (C₁ : Set (Fin N))).Preconnected := by
    have hto_u₀ : ∀ x (hx : x ∈ C₁),
        (K.induce (C₁ : Set (Fin N))).Reachable ⟨u₀, hu₀C₁⟩ ⟨x, hx⟩ := by
      intro x hx
      have hxS : x ∉ S := hC₁_out x hx
      obtain ⟨p⟩ := (Finset.mem_filter.mp hx).2.choose_spec
      have hlift : ∀ {a b : {v : Fin N | v ∉ S}} (q : (K.induce {v : Fin N | v ∉ S}).Walk a b)
          (ha : a.1 ∈ C₁),
          ∃ hb : b.1 ∈ C₁, (K.induce (C₁ : Set (Fin N))).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
        | @cons a b c hab rest ih =>
          intro ha
          have hb : b.1 ∈ C₁ := by
            have har := (Finset.mem_filter.mp ha).2.choose_spec
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2, har.trans (SimpleGraph.Adj.reachable hab)⟩
          obtain ⟨hc, hr⟩ := ih hb
          exact ⟨hc, (SimpleGraph.Adj.reachable (G := K.induce (C₁ : Set (Fin N)))
            (u := ⟨a.1, ha⟩) (v := ⟨b.1, hb⟩) hab).trans hr⟩
      obtain ⟨_, hr⟩ := hlift p hu₀C₁
      exact hr
    intro ⟨x, hx⟩ ⟨y, hy⟩
    exact (hto_u₀ x hx).symm.trans (hto_u₀ y hy)
  exact ⟨C₁, C₂, ⟨u₀, hu₀C₁⟩, hC₂_ne, hdisj1S, hdisj2S, hdisj12, hU, hC₁_pre, hno_edge⟩

/-- In a `2`-connected graph `K` (no `0`-cut or `1`-cut), every nonempty connected component `D` of
`K - {a, b}` has an edge to `a` and an edge to `b`. -/
private lemma comp_attaches_to_both {N : ℕ} {K : SimpleGraph (Fin N)}
    (h2conn : ∀ S : Finset (Fin N), S.card ≤ 1 → (K.induce {x : Fin N | x ∉ S}).Connected)
    {a b : Fin N} (hab : a ≠ b) {D : Finset (Fin N)} (hD_ne : D.Nonempty)
    (hD_out : a ∉ D ∧ b ∉ D)
    (hD_closed : ∀ x ∈ D, ∀ y : Fin N, K.Adj x y → y ∈ D ∨ y = a ∨ y = b) :
    (∃ x ∈ D, K.Adj a x) ∧ (∃ y ∈ D, K.Adj b y) := by
  have hone : ∀ u v : Fin N, u ≠ v → u ∉ D → v ∉ D →
      (∀ x ∈ D, ∀ y : Fin N, K.Adj x y → y ∈ D ∨ y = u ∨ y = v) →
      ∃ x ∈ D, K.Adj u x := by
    intro u v huv huD hvD hcl
    obtain ⟨d₀, hd₀⟩ := hD_ne
    have hKv := h2conn {v} (by simp)
    have hd₀v : d₀ ∉ ({v} : Finset (Fin N)) := by simp; rintro rfl; exact hvD hd₀
    have huv' : u ∉ ({v} : Finset (Fin N)) := by simp [huv]
    obtain ⟨p⟩ := hKv.preconnected ⟨d₀, hd₀v⟩ ⟨u, huv'⟩
    have hex : ∀ {s t : {x : Fin N | x ∉ ({v} : Finset (Fin N))}}
        (q : (K.induce {x : Fin N | x ∉ ({v} : Finset (Fin N))}).Walk s t),
        s.1 ∈ D → t.1 = u → ∃ x ∈ D, K.Adj u x := by
      intro s t q
      induction q with
      | nil => intro hs ht; exact absurd (ht ▸ hs) huD
      | @cons x y z hxy rest ih =>
        intro hx hz
        have hy_ne_v : y.1 ≠ v := by simpa using y.2
        rcases hcl x.1 hx y.1 hxy with hyD | hyu | hyv
        · exact ih hyD hz
        · exact ⟨x.1, hx, hyu ▸ hxy.symm⟩
        · exact absurd hyv hy_ne_v
    exact hex p hd₀ rfl
  exact ⟨hone a b hab hD_out.1 hD_out.2 hD_closed,
    hone b a hab.symm hD_out.2 hD_out.1 (fun x hx y hxy => by
      rcases hD_closed x hx y hxy with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h))⟩

/-- **Wagner's theorem on `Fin N`:** every simple graph `K : SimpleGraph (Fin N)` with neither a
`K_5`-minor nor a `K_{3,3}`-minor embeds in the sphere (`EmbedsSphereFin K`). -/
private theorem embedsSphereFin_of_no_k5_k33 :
    ∀ N : ℕ, ∀ K : SimpleGraph (Fin N),
      ¬ HasK5MinorSimple K → ¬ HasK33MinorSimple K → EmbedsSphereFin K := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro K hK5 hK33
    classical
    by_cases hN4 : N ≤ 4
    · exact embedsSphereFin_of_le_four hN4 K
    · -- `5 ≤ N`. Check `0`-cut, `1`-cut, `2`-cut, else `3`-connected!
      by_cases h0 : (K.induce {x : Fin N | x ∉ (∅ : Finset (Fin N))}).Connected
      · by_cases h1 : ∀ c : Fin N, (K.induce {x : Fin N | x ∉ ({c} : Finset (Fin N))}).Connected
        · have h2conn : ∀ S : Finset (Fin N), S.card ≤ 1 →
              (K.induce {x : Fin N | x ∉ S}).Connected := by
            intro S hS
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with hS0 | hS1
            · rw [Finset.card_eq_zero.mp hS0]; exact h0
            · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hS1; exact h1 c
          by_cases h2 : ∀ S : Finset (Fin N), S.card ≤ 2 →
              (K.induce {x : Fin N | x ∉ S}).Connected
          · -- `K` is `3`-connected on `N ≥ 5` vertices!
            obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
            exact embedsSphereFin_of_three_conn (by omega) K ⟨by omega, h2⟩ hK5 hK33
              (fun K' h1' h2' => ih M (by omega) K' h1' h2')
          · -- Minimal `2`-cut `S = {a, b}` (`a ≠ b`)!
            push Not at h2
            obtain ⟨S, hS_le, hS_disc⟩ := h2
            have hS_eq2 : S.card = 2 := by
              by_contra hne
              exact hS_disc (h2conn S (by omega))
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS_eq2
            obtain ⟨C₁, C₂, hC₁_ne, hC₂_ne, h1S, h2S, h12, hU, hC₁_pre, hno12⟩ :=
              split_of_not_connected (S := {a, b}) (by rw [Finset.card_pair hab]; omega) hS_disc
            let A₁ : Finset (Fin N) := C₁ ∪ {a, b}
            let A₂ : Finset (Fin N) := C₂ ∪ {a, b}
            have hA_U : A₁ ∪ A₂ = Finset.univ := by
              ext x; simp only [A₁, A₂, Finset.mem_union, Finset.mem_univ, iff_true]
              have hx := Finset.mem_univ x; rw [← hU] at hx
              simp only [Finset.mem_union] at hx
              rcases hx with (h | h) | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl h)
              · exact Or.inl (Or.inr h)
            have hA_Int : A₁ ∩ A₂ = {a, b} := by
              ext x; simp only [A₁, A₂, Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨h1 | h1, h2 | h2⟩
                · exact absurd h2 (Finset.disjoint_left.mp h12 h1)
                · exact h2
                · exact h1
                · exact h1
              · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
            have hA_sep : ∀ x y : Fin N, K.Adj x y → (x ∈ A₁ ∧ y ∈ A₁) ∨ (x ∈ A₂ ∧ y ∈ A₂) := by
              intro x y hxy
              have hx := Finset.mem_univ x; rw [← hU] at hx
              have hy := Finset.mem_univ y; rw [← hU] at hy
              simp only [Finset.mem_union] at hx hy
              rcases hx with (hx1 | hx2) | hxs <;> rcases hy with (hy1 | hy2) | hys
              · exact Or.inl ⟨Finset.mem_union_left _ hx1, Finset.mem_union_left _ hy1⟩
              · exact absurd hxy (hno12 x hx1 y hy2)
              · exact Or.inl ⟨Finset.mem_union_left _ hx1, Finset.mem_union_right _ hys⟩
              · exact absurd hxy.symm (hno12 y hy1 x hx2)
              · exact Or.inr ⟨Finset.mem_union_left _ hx2, Finset.mem_union_left _ hy2⟩
              · exact Or.inr ⟨Finset.mem_union_left _ hx2, Finset.mem_union_right _ hys⟩
              · exact Or.inl ⟨Finset.mem_union_right _ hxs, Finset.mem_union_left _ hy1⟩
              · exact Or.inr ⟨Finset.mem_union_right _ hxs, Finset.mem_union_left _ hy2⟩
              · exact Or.inl ⟨Finset.mem_union_right _ hxs, Finset.mem_union_right _ hys⟩
            have hA₁_lt : A₁.card < N := by
              obtain ⟨v₂, hv₂⟩ := hC₂_ne
              have hv₂_not : v₂ ∉ A₁ := by
                simp only [A₁, Finset.mem_union, not_or]
                exact ⟨Finset.disjoint_right.mp h12 hv₂, Finset.disjoint_left.mp h2S hv₂⟩
              have hss : A₁ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hv₂_not (h ▸ Finset.mem_univ _))
              simpa [Fintype.card_fin] using Finset.card_lt_card hss
            have hA₂_lt : A₂.card < N := by
              obtain ⟨v₁, hv₁⟩ := hC₁_ne
              have hv₁_not : v₁ ∉ A₂ := by
                simp only [A₂, Finset.mem_union, not_or]
                exact ⟨Finset.disjoint_left.mp h12 hv₁, Finset.disjoint_left.mp h1S hv₁⟩
              have hss : A₂ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hv₁_not (h ▸ Finset.mem_univ _))
              simpa [Fintype.card_fin] using Finset.card_lt_card hss
            -- Pick a connected component `D₂ ⊆ C₂` of `K - {a, b}`.
            obtain ⟨v₂, hv₂⟩ := hC₂_ne
            have hv₂S : v₂ ∉ ({a, b} : Finset (Fin N)) := Finset.disjoint_left.mp h2S hv₂
            let D₂ : Finset (Fin N) :=
              Finset.univ.filter (fun x => ∃ hx : x ∉ ({a, b} : Finset (Fin N)),
                (K.induce {v : Fin N | v ∉ ({a, b} : Finset (Fin N))}).Reachable ⟨v₂, hv₂S⟩ ⟨x, hx⟩)
            have hv₂D₂ : v₂ ∈ D₂ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂S, SimpleGraph.Reachable.refl _⟩
            have hD₂_sub : D₂ ⊆ C₂ := by
              intro x hx
              obtain ⟨hxS, hr⟩ := (Finset.mem_filter.mp hx).2
              have hstep : ∀ {s t : {v : Fin N | v ∉ ({a, b} : Finset (Fin N))}}
                  (q : (K.induce {v : Fin N | v ∉ ({a, b} : Finset (Fin N))}).Walk s t),
                  s.1 ∈ C₂ → t.1 ∈ C₂ := by
                intro s t q
                induction q with
                | nil => exact id
                | @cons x y z hxy rest ih =>
                  intro hx2
                  have hy2 : y.1 ∈ C₂ := by
                    have hyU := Finset.mem_univ y.1; rw [← hU] at hyU
                    simp only [Finset.mem_union] at hyU
                    rcases hyU with (hy1 | hy2) | hys
                    · exact absurd hxy.symm (hno12 y.1 hy1 x.1 hx2)
                    · exact hy2
                    · exact absurd hys y.2
                  exact ih hy2
              obtain ⟨p⟩ := hr
              exact hstep p hv₂
            have hD₂_pre : (K.induce (D₂ : Set (Fin N))).Preconnected := by
              have hto : ∀ x (hx : x ∈ D₂),
                  (K.induce (D₂ : Set (Fin N))).Reachable ⟨v₂, hv₂D₂⟩ ⟨x, hx⟩ := by
                intro x hx
                obtain ⟨_, ⟨p⟩⟩ := (Finset.mem_filter.mp hx).2
                have hlift : ∀ {s t : {v : Fin N | v ∉ ({a, b} : Finset (Fin N))}}
                    (q : (K.induce {v : Fin N | v ∉ ({a, b} : Finset (Fin N))}).Walk s t)
                    (hs : s.1 ∈ D₂), ∃ ht : t.1 ∈ D₂,
                      (K.induce (D₂ : Set (Fin N))).Reachable ⟨s.1, hs⟩ ⟨t.1, ht⟩ := by
                  intro s t q
                  induction q with
                  | nil => intro hs; exact ⟨hs, SimpleGraph.Reachable.refl _⟩
                  | @cons x y z hxy rest ih =>
                    intro hx
                    have hy : y.1 ∈ D₂ := by
                      obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hx).2
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2,
                        hr.trans (SimpleGraph.Adj.reachable hxy)⟩
                    obtain ⟨hz, hr⟩ := ih hy
                    exact ⟨hz, (SimpleGraph.Adj.reachable (G := K.induce (D₂ : Set (Fin N)))
                      (u := ⟨x.1, hx⟩) (v := ⟨y.1, hy⟩) hxy).trans hr⟩
                exact (hlift p hv₂D₂).2
              intro ⟨x, hx⟩ ⟨y, hy⟩; exact (hto x hx).symm.trans (hto y hy)
            have hD₂_closed : ∀ x ∈ D₂, ∀ y : Fin N, K.Adj x y → y ∈ D₂ ∨ y = a ∨ y = b := by
              intro x hx y hxy
              by_cases hys : y ∈ ({a, b} : Finset (Fin N))
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hys
                exact Or.inr hys
              · obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hx).2
                exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hys,
                  hr.trans (SimpleGraph.Adj.reachable hxy)⟩)
            have hC₁_closed : ∀ x ∈ C₁, ∀ y : Fin N, K.Adj x y → y ∈ C₁ ∨ y = a ∨ y = b := by
              intro x hx y hxy
              have hyU := Finset.mem_univ y; rw [← hU] at hyU
              simp only [Finset.mem_union] at hyU
              rcases hyU with (hy1 | hy2) | hys
              · exact Or.inl hy1
              · exact absurd hxy (hno12 x hx y hy2)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hys; exact Or.inr hys
            have hC₁_att := comp_attaches_to_both h2conn hab hC₁_ne
              ⟨Finset.disjoint_right.mp h1S (by simp), Finset.disjoint_right.mp h1S (by simp)⟩ hC₁_closed
            have hD₂_att := comp_attaches_to_both h2conn hab ⟨v₂, hv₂D₂⟩
              ⟨fun h => Finset.disjoint_right.mp h2S (by simp) (hD₂_sub h),
               fun h => Finset.disjoint_right.mp h2S (by simp) (hD₂_sub h)⟩ hD₂_closed
            -- Build torsos `T₁` on `A₁` and `T₂` on `A₂` (adding virtual edge `ab`).
            let e₁ : Fin A₁.card ≃ {x : Fin N // x ∈ A₁} := (Fintype.equivFinOfCardEq (Fintype.card_coe A₁)).symm
            let e₂ : Fin A₂.card ≃ {x : Fin N // x ∈ A₂} := (Fintype.equivFinOfCardEq (Fintype.card_coe A₂)).symm
            let mkTorso {A : Finset (Fin N)} (e : Fin A.card ≃ {x : Fin N // x ∈ A}) :
                SimpleGraph (Fin A.card) :=
              { Adj := fun i j => K.Adj (e i).1 (e j).1 ∨
                  ((e i).1 = a ∧ (e j).1 = b) ∨ ((e i).1 = b ∧ (e j).1 = a)
                symm := ⟨fun _ _ h => by
                  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl h.symm
                  · exact Or.inr (Or.inr ⟨h2, h1⟩)
                  · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
                loopless := ⟨fun i h => by
                  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact h.ne rfl
                  · exact hab (h1.symm.trans h2)
                  · exact hab (h2.symm.trans h1)⟩ }
            let T₁ := mkTorso e₁
            let T₂ := mkTorso e₂
            have hD₂_out : ∀ d ∈ (D₂ : Set (Fin N)), d ∉ A₁ := fun d hd hd1 => by
              have hd2 : d ∈ C₂ := hD₂_sub hd
              rcases Finset.mem_union.mp hd1 with h1 | h2
              · exact Finset.disjoint_left.mp h12 h1 hd2
              · exact Finset.disjoint_left.mp h2S hd2 h2
            have hC₁_out : ∀ d ∈ (C₁ : Set (Fin N)), d ∉ A₂ := fun d hd hd2 => by
              rcases Finset.mem_union.mp hd2 with h1 | h2
              · exact Finset.disjoint_left.mp h12 hd h1
              · exact Finset.disjoint_left.mp h1S hd h2
            have hT₁_emb : EmbedsSphereFin T₁ :=
              ih A₁.card hA₁_lt T₁
                (fun h => hK5 (hasK5MinorSimple_of_two_cut_torso (fun _ _ => id)
                  ⟨v₂, hv₂D₂⟩ hD₂_pre hD₂_out hD₂_att.1 hD₂_att.2 h))
                (fun h => hK33 (hasK33MinorSimple_of_two_cut_torso (fun _ _ => id)
                  ⟨v₂, hv₂D₂⟩ hD₂_pre hD₂_out hD₂_att.1 hD₂_att.2 h))
            have hT₂_emb : EmbedsSphereFin T₂ :=
              ih A₂.card hA₂_lt T₂
                (fun h => hK5 (hasK5MinorSimple_of_two_cut_torso (fun _ _ => id)
                  hC₁_ne hC₁_pre hC₁_out hC₁_att.1 hC₁_att.2 h))
                (fun h => hK33 (hasK33MinorSimple_of_two_cut_torso (fun _ _ => id)
                  hC₁_ne hC₁_pre hC₁_out hC₁_att.1 hC₁_att.2 h))
            exact embedsSphereFin_glue_two hab hA_U hA_Int hA_sep
              (fun _ _ h => Or.inl h) (fun _ _ h => Or.inl h)
              (fun _ _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
              (fun _ _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
              hT₁_emb hT₂_emb
        · -- `1`-cut `{c}`!
          push Not at h1
          obtain ⟨c, hc_disc⟩ := h1
          obtain ⟨C₁, C₂, hC₁_ne, hC₂_ne, h1S, h2S, h12, hU, _, hno12⟩ :=
            split_of_not_connected (S := {c}) (by simp; omega) hc_disc
          let A₁ : Finset (Fin N) := C₁ ∪ {c}
          let A₂ : Finset (Fin N) := C₂ ∪ {c}
          have hA_U : A₁ ∪ A₂ = Finset.univ := by
            ext x; simp only [A₁, A₂, Finset.mem_union, Finset.mem_univ, iff_true]
            have hx := Finset.mem_univ x; rw [← hU] at hx
            simp only [Finset.mem_union] at hx
            rcases hx with (h | h) | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inr h)
          have hA_Int : A₁ ∩ A₂ = {c} := by
            ext x; simp only [A₁, A₂, Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h1, h2 | h2⟩
              · exact absurd h2 (Finset.disjoint_left.mp h12 h1)
              · exact h2
              · exact h1
              · exact h1
            · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
          have hA_sep : ∀ x y : Fin N, K.Adj x y → (x ∈ A₁ ∧ y ∈ A₁) ∨ (x ∈ A₂ ∧ y ∈ A₂) := by
            intro x y hxy
            have hx := Finset.mem_univ x; rw [← hU] at hx
            have hy := Finset.mem_univ y; rw [← hU] at hy
            simp only [Finset.mem_union] at hx hy
            rcases hx with (hx1 | hx2) | hxs <;> rcases hy with (hy1 | hy2) | hys
            · exact Or.inl ⟨Finset.mem_union_left _ hx1, Finset.mem_union_left _ hy1⟩
            · exact absurd hxy (hno12 x hx1 y hy2)
            · exact Or.inl ⟨Finset.mem_union_left _ hx1, Finset.mem_union_right _ hys⟩
            · exact absurd hxy.symm (hno12 y hy1 x hx2)
            · exact Or.inr ⟨Finset.mem_union_left _ hx2, Finset.mem_union_left _ hy2⟩
            · exact Or.inr ⟨Finset.mem_union_left _ hx2, Finset.mem_union_right _ hys⟩
            · exact Or.inl ⟨Finset.mem_union_right _ hxs, Finset.mem_union_left _ hy1⟩
            · exact Or.inr ⟨Finset.mem_union_right _ hxs, Finset.mem_union_left _ hy2⟩
            · exact Or.inl ⟨Finset.mem_union_right _ hxs, Finset.mem_union_right _ hys⟩
          have hA₁_lt : A₁.card < N := by
            obtain ⟨v₂, hv₂⟩ := hC₂_ne
            have hv₂_not : v₂ ∉ A₁ := by
              simp only [A₁, Finset.mem_union, not_or]
              exact ⟨Finset.disjoint_right.mp h12 hv₂, Finset.disjoint_left.mp h2S hv₂⟩
            have hss : A₁ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => hv₂_not (by rw [h]; exact Finset.mem_univ _)
            simpa [Fintype.card_fin] using Finset.card_lt_card hss
          have hA₂_lt : A₂.card < N := by
            obtain ⟨v₁, hv₁⟩ := hC₁_ne
            have hv₁_not : v₁ ∉ A₂ := by
              simp only [A₂, Finset.mem_union, not_or]
              exact ⟨Finset.disjoint_left.mp h12 hv₁, Finset.disjoint_left.mp h1S hv₁⟩
            have hss : A₂ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => hv₁_not (by rw [h]; exact Finset.mem_univ _)
            simpa [Fintype.card_fin] using Finset.card_lt_card hss
          let e₁ : Fin A₁.card ≃ {x : Fin N // x ∈ A₁} := (Fintype.equivFinOfCardEq (Fintype.card_coe A₁)).symm
          let e₂ : Fin A₂.card ≃ {x : Fin N // x ∈ A₂} := (Fintype.equivFinOfCardEq (Fintype.card_coe A₂)).symm
          have he₁_inj : Function.Injective (fun i => (e₁ i).1) := fun i j h => e₁.injective (Subtype.ext h)
          have he₂_inj : Function.Injective (fun i => (e₂ i).1) := fun i j h => e₂.injective (Subtype.ext h)
          exact embedsSphereFin_glue_one hA_U hA_Int hA_sep
            (ih A₁.card hA₁_lt _ (fun h => hK5 (hasK5MinorSimple_comap he₁_inj h))
              (fun h => hK33 (hasK33MinorSimple_comap he₁_inj h)))
            (ih A₂.card hA₂_lt _ (fun h => hK5 (hasK5MinorSimple_comap he₂_inj h))
              (fun h => hK33 (hasK33MinorSimple_comap he₂_inj h)))
      · -- `0`-cut (`K` disconnected)!
        obtain ⟨A₁, A₂, hA₁_ne, hA₂_ne, _, _, h12, hU, _, hno12⟩ :=
          split_of_not_connected (S := ∅) (by simp; omega) h0
        have hA_U : A₁ ∪ A₂ = Finset.univ := by simpa using hU
        have hA_sep : ∀ x y : Fin N, K.Adj x y → (x ∈ A₁ ∧ y ∈ A₁) ∨ (x ∈ A₂ ∧ y ∈ A₂) := by
          intro x y hxy
          have hx := Finset.mem_univ x; rw [← hA_U] at hx
          have hy := Finset.mem_univ y; rw [← hA_U] at hy
          rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
          · exact Or.inl ⟨hx1, hy1⟩
          · exact absurd hxy (hno12 x hx1 y hy2)
          · exact absurd hxy.symm (hno12 y hy1 x hx2)
          · exact Or.inr ⟨hx2, hy2⟩
        have hA₁_lt : A₁.card < N := by
          obtain ⟨v₂, hv₂⟩ := hA₂_ne
          have hv₂_not : v₂ ∉ A₁ := Finset.disjoint_right.mp h12 hv₂
          have hss : A₁ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => hv₂_not (by rw [h]; exact Finset.mem_univ _)
          simpa [Fintype.card_fin] using Finset.card_lt_card hss
        have hA₂_lt : A₂.card < N := by
          obtain ⟨v₁, hv₁⟩ := hA₁_ne
          have hv₁_not : v₁ ∉ A₂ := Finset.disjoint_left.mp h12 hv₁
          have hss : A₂ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => hv₁_not (by rw [h]; exact Finset.mem_univ _)
          simpa [Fintype.card_fin] using Finset.card_lt_card hss
        let e₁ : Fin A₁.card ≃ {x : Fin N // x ∈ A₁} := (Fintype.equivFinOfCardEq (Fintype.card_coe A₁)).symm
        let e₂ : Fin A₂.card ≃ {x : Fin N // x ∈ A₂} := (Fintype.equivFinOfCardEq (Fintype.card_coe A₂)).symm
        have he₁_inj : Function.Injective (fun i => (e₁ i).1) := fun i j h => e₁.injective (Subtype.ext h)
        have he₂_inj : Function.Injective (fun i => (e₂ i).1) := fun i j h => e₂.injective (Subtype.ext h)
        exact embedsSphereFin_glue_zero hA_U h12 hA_sep
          (ih A₁.card hA₁_lt _ (fun h => hK5 (hasK5MinorSimple_comap he₁_inj h))
            (fun h => hK33 (hasK33MinorSimple_comap he₁_inj h)))
          (ih A₂.card hA₂_lt _ (fun h => hK5 (hasK5MinorSimple_comap he₂_inj h))
            (fun h => hK33 (hasK33MinorSimple_comap he₂_inj h)))

/-! ## 5. Bridge to `MinorDecomp.WagnerStatement` -/

private def graphToFinSimple (G : Graph) : SimpleGraph (Fin G.n) where
  Adj u v := G.adj.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => G.adj.loopless.irrefl u.1 h⟩

private lemma finBranch_to_list_spec {G : Graph} (S : Set (Fin G.n)) :
    letI := Classical.propDecidable
    let L : List ℕ := (Finset.univ.filter (fun u : Fin G.n => u ∈ S)).toList.map Fin.val
    (∀ v : ℕ, v ∈ L ↔ ∃ u : Fin G.n, u ∈ S ∧ u.1 = v) := by
  classical
  intro L v
  simp only [L, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma finBranch_isConnectedSet {G : Graph} {S : Set (Fin G.n)}
    (hne : S.Nonempty) (hpre : ((graphToFinSimple G).induce S).Preconnected) :
    letI := Classical.propDecidable
    let L : List ℕ := (Finset.univ.filter (fun u : Fin G.n => u ∈ S)).toList.map Fin.val
    G.IsConnectedSet {v | v ∈ L} := by
  classical
  intro L
  have hmem := finBranch_to_list_spec (G := G) S
  obtain ⟨u₀, hu₀⟩ := hne
  refine { nonempty := ⟨⟨u₀.1, (hmem u₀.1).mpr ⟨u₀, hu₀, rfl⟩⟩⟩, preconnected := ?_ }
  rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
  obtain ⟨u₁, hu₁, rfl⟩ := (hmem v₁).mp hv₁
  obtain ⟨u₂, hu₂, rfl⟩ := (hmem v₂).mp hv₂
  obtain ⟨p⟩ := hpre ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  let φ : (graphToFinSimple G).induce S →g G.adj.induce {v | v ∈ L} :=
    ⟨fun x => ⟨x.1.1, (hmem x.1.1).mpr ⟨x.1, x.2, rfl⟩⟩, fun h => h⟩
  exact ⟨p.map φ⟩

private lemma hasMinor_K5_of_hasK5MinorSimple {G : Graph}
    (h : HasK5MinorSimple (graphToFinSimple G)) :
    (completeGraph 5).HasMinor G := by
  classical
  obtain ⟨B, hne, hpre, hdisj, hadj⟩ := h
  let BL : Fin (completeGraph 5).n → List ℕ := fun i =>
    (Finset.univ.filter (fun u : Fin G.n => u ∈ B i)).toList.map Fin.val
  have hmem : ∀ i v, v ∈ BL i ↔ ∃ u : Fin G.n, u ∈ B i ∧ u.1 = v := fun i =>
    finBranch_to_list_spec (G := G) (B i)
  obtain ⟨M, hM, _⟩ := exists_minorModel_of_branches (G := G) (completeGraph_isValid 5) BL
    (fun i v hv => by obtain ⟨u, _, rfl⟩ := (hmem i v).mp hv; exact u.2)
    (fun i => finBranch_isConnectedSet (hne i) (hpre i))
    (fun i j hij => by
      rw [Set.disjoint_left]
      intro v hvi hvj
      obtain ⟨u₁, hu₁, rfl⟩ := (hmem i v).mp hvi
      obtain ⟨u₂, hu₂, heq⟩ := (hmem j u₁.1).mp hvj
      have : u₁ = u₂ := Fin.ext heq.symm
      subst this
      exact Set.disjoint_left.mp (hdisj hij) hu₁ hu₂)
    (fun j => by
      have he : ((completeGraph 5).edge j).1 < ((completeGraph 5).edge j).2 ∧
          ((completeGraph 5).edge j).2 < 5 :=
        mem_completeGraph_edges_iff.mp (List.getElem_mem j.2)
      have h1 : ((completeGraph 5).edge j).1 < 5 := by omega
      have h2 : ((completeGraph 5).edge j).2 < 5 := he.2
      have hne_ij : (⟨((completeGraph 5).edge j).1, h1⟩ : Fin 5) ≠ ⟨((completeGraph 5).edge j).2, h2⟩ :=
        fun h => by have := congrArg Fin.val h; dsimp at this; omega
      obtain ⟨u, hu, v, hv, huv⟩ := hadj hne_ij
      exact ⟨h1, h2, u.1, (hmem _ u.1).mpr ⟨u, hu, rfl⟩, v.1, (hmem _ v.1).mpr ⟨v, hv, rfl⟩, huv⟩)
  exact ⟨M, hM⟩

private lemma hasMinor_K33_of_hasK33MinorSimple {G : Graph}
    (h : HasK33MinorSimple (graphToFinSimple G)) :
    (completeBipartite 3 3).HasMinor G := by
  classical
  obtain ⟨A, B, hAne, hBne, hApre, hBpre, hAdisj, hBdisj, hABdisj, hadj⟩ := h
  let S_br : Fin (completeBipartite 3 3).n → Set (Fin G.n) := fun i =>
    if hi : i.1 < 3 then A ⟨i.1, hi⟩ else B ⟨i.1 - 3, by have := i.2; change i.1 < 3 + 3 at this; omega⟩
  let BL : Fin (completeBipartite 3 3).n → List ℕ := fun i =>
    (Finset.univ.filter (fun u : Fin G.n => u ∈ S_br i)).toList.map Fin.val
  have hmem : ∀ i v, v ∈ BL i ↔ ∃ u : Fin G.n, u ∈ S_br i ∧ u.1 = v := fun i =>
    finBranch_to_list_spec (G := G) (S_br i)
  obtain ⟨M, hM, _⟩ := exists_minorModel_of_branches (G := G) (completeBipartite_isValid 3 3) BL
    (fun i v hv => by obtain ⟨u, _, rfl⟩ := (hmem i v).mp hv; exact u.2)
    (fun i => by
      dsimp only [BL, S_br]
      split_ifs with hi
      · exact finBranch_isConnectedSet (hAne ⟨i.1, hi⟩) (hApre ⟨i.1, hi⟩)
      · exact finBranch_isConnectedSet (hBne _) (hBpre _))
    (fun i j hij => by
      rw [Set.disjoint_left]
      intro v hvi hvj
      obtain ⟨u₁, hu₁, rfl⟩ := (hmem i v).mp hvi
      obtain ⟨u₂, hu₂, heq⟩ := (hmem j u₁.1).mp hvj
      have : u₁ = u₂ := Fin.ext heq.symm
      subst this
      dsimp only [S_br] at hu₁ hu₂
      split_ifs at hu₁ hu₂ with hi hj
      · exact Set.disjoint_left.mp (hAdisj (fun h => hij (Fin.ext (by
          have := congrArg Fin.val h; exact this)))) hu₁ hu₂
      · exact Set.disjoint_left.mp (hABdisj _ _) hu₁ hu₂
      · exact Set.disjoint_left.mp (hABdisj _ _) hu₂ hu₁
      · exact Set.disjoint_left.mp (hBdisj (fun h => hij (Fin.ext (by
          have hval : i.1 - 3 = j.1 - 3 := congrArg Fin.val h; omega)))) hu₁ hu₂)
    (fun j => by
      have he : ((completeBipartite 3 3).edge j).1 < 3 ∧
          3 ≤ ((completeBipartite 3 3).edge j).2 ∧ ((completeBipartite 3 3).edge j).2 < 3 + 3 :=
        mem_completeBipartite_edges_iff.mp (List.getElem_mem j.2)
      have h1 : ((completeBipartite 3 3).edge j).1 < (completeBipartite 3 3).n := by
        change _ < 3 + 3; omega
      have h2 : ((completeBipartite 3 3).edge j).2 < (completeBipartite 3 3).n := he.2.2
      obtain ⟨u, hu, v, hv, huv⟩ := hadj ⟨_, he.1⟩ ⟨((completeBipartite 3 3).edge j).2 - 3, by omega⟩
      refine ⟨h1, h2, u.1, (hmem _ u.1).mpr ⟨u, ?_, rfl⟩, v.1, (hmem _ v.1).mpr ⟨v, ?_, rfl⟩, huv⟩
      · simp only [S_br, he.1, ↓reduceDIte]; exact hu
      · have hnot : ¬ ((completeBipartite 3 3).edge j).2 < 3 := by omega
        simp only [S_br, hnot, ↓reduceDIte]; exact hv)
  exact ⟨M, hM⟩

public section

/-- **Wagner's theorem** (K. Wagner, 1937): every finite simple graph with neither a `K_5`-minor
nor a `K_{3,3}`-minor embeds in the sphere (`G.EmbedsIn 2 True`). -/
theorem wagnerStatement : WagnerStatement := by
  intro G hG hK5 hK33
  have hemb := embedsSphereFin_of_no_k5_k33 G.n (graphToFinSimple G)
    (fun h => hK5 (hasMinor_K5_of_hasK5MinorSimple h))
    (fun h => hK33 (hasMinor_K33_of_hasK33MinorSimple h))
  obtain ⟨M, hM, hχ, hnodes, hadj⟩ := hemb
  refine (embedsIn_sphere_iff_adj_nodeMap hG.1).mpr ⟨M, hM, hχ,
    fun u hu => hnodes ⟨u, hu⟩, fun u v huv => ?_⟩
  rcases huv with ⟨hne, e, he, hjoins⟩
  have he_val := hG.1 e he
  have huv_lt : u < G.n ∧ v < G.n := by
    rcases hjoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he_val
    · exact ⟨he_val.2, he_val.1⟩
  exact hadj ⟨u, huv_lt.1⟩ ⟨v, huv_lt.2⟩ ⟨hne, e, he, hjoins⟩

end

end MinorDecomp
