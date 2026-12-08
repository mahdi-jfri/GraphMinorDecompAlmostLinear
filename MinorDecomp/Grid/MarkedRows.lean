module

public import MinorDecomp.Grid.NestedSpans
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import MinorDecomp.Wram.FastArithHook

/-!
# Marked rows of a rectangle (Lemma 9.3)

This file formalizes and proves Lemma 9.3 (Marked rows of a rectangle, `lem:guard-strip`,
Section 9) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

> **Lemma 9.3 (Marked rows of a rectangle).** Let `p` be a positive integer. Suppose `p²` distinct
> rows of a grid each contain a mark in a common interval of columns, with `p` further columns
> available on either side. The grid contains a `p × p` minor model with the mark of a different
> row in each branch.

We follow the paper's proof directly:
1. Sort the `p²` marked rows in increasing row order and split them into `p` groups of `p`.
2. Start each branch with the horizontal segment of its marked row spanning the common column
   interval `[c₁, c₂]`, which contains that row's mark.
3. Join consecutive branches within each group by vertical segments along column `c₁`.
4. Join each group `g` to group `g + 1` in reverse order using `p` nested pairs routed through
   `p` spare columns via `nested_grid_spans`, alternating between the right spare columns
   `c₂ + 1, …, c₂ + p` (even `g`) and the left spare columns `c₁ - p, …, c₁ - 1` (odd `g`),
   reusing the same `p` spare columns across non-adjacent boundaries of the same parity.
5. Number alternate groups backwards to obtain a `MinorModel` of `grid p p` in `grid R C`.
-/

namespace MinorDecomp

/-! ## Alternating group numbering -/

private def posInGroup (p i j : ℕ) : ℕ :=
  if i % 2 = 0 then j else p - 1 - j

private lemma posInGroup_lt {p i j : ℕ} (hj : j < p) : posInGroup p i j < p := by
  unfold posInGroup
  split_ifs <;> omega

private lemma posInGroup_invol {p i j : ℕ} (hj : j < p) :
    posInGroup p i (posInGroup p i j) = j := by
  unfold posInGroup
  split_ifs <;> omega

private lemma posInGroup_succ {p i j : ℕ} (hj : j < p) :
    posInGroup p (i + 1) j = p - 1 - posInGroup p i j := by
  unfold posInGroup
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [h, h1]
    omega

private def altMap (p : ℕ) (x : Fin (p * p)) : Fin (p * p) :=
  ⟨(x.1 / p) * p + posInGroup p (x.1 / p) (x.1 % p), by
    have hp : 0 < p := by
      by_contra h0
      have hp0 : p = 0 := by omega
      subst hp0
      exact Fin.elim0 x
    have hi : x.1 / p < p := Nat.div_lt_of_lt_mul x.2
    have hj : x.1 % p < p := Nat.mod_lt x.1 hp
    exact gridVertex_lt hi (posInGroup_lt hj)⟩

private lemma altMap_invol (p : ℕ) (x : Fin (p * p)) : altMap p (altMap p x) = x := by
  have hp : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    subst hp0
    exact Fin.elim0 x
  apply Fin.ext
  unfold altMap
  dsimp only
  have hj : x.1 % p < p := Nat.mod_lt x.1 hp
  have hq : posInGroup p (x.1 / p) (x.1 % p) < p := posInGroup_lt hj
  have hdiv : ((x.1 / p) * p + posInGroup p (x.1 / p) (x.1 % p)) / p = x.1 / p := by
    rw [Nat.mul_comm (x.1 / p) p, Nat.mul_add_div hp, Nat.div_eq_of_lt hq, Nat.add_zero]
  have hmod : ((x.1 / p) * p + posInGroup p (x.1 / p) (x.1 % p)) % p =
      posInGroup p (x.1 / p) (x.1 % p) := by
    rw [Nat.mul_comm (x.1 / p) p, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  rw [hdiv, hmod, posInGroup_invol hj, Nat.mul_comm (x.1 / p) p, Nat.div_add_mod]

private def altEquiv (p : ℕ) : Fin (p * p) ≃ Fin (p * p) where
  toFun := altMap p
  invFun := altMap p
  left_inv := altMap_invol p
  right_inv := altMap_invol p

private lemma altEquiv_gridVertex {p i j : ℕ} (hi : i < p) (hj : j < p) :
    (altEquiv p ⟨gridVertex p i j, gridVertex_lt hi hj⟩).1 =
      i * p + posInGroup p i j := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  change (gridVertex p i j / p) * p + posInGroup p (gridVertex p i j / p) (gridVertex p i j % p) = _
  unfold gridVertex
  have hdiv : (i * p + j) / p = i := by
    rw [Nat.mul_comm i p, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * p + j) % p = j := by
    rw [Nat.mul_comm i p, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod]

/-! ## Side embedding of `grid (p + 1) R` into `grid R C` -/

private def sideCol (c₁ c₂ g : ℕ) : ℕ :=
  if g % 2 = 0 then c₂ else c₁

private def sideMap (c₁ c₂ g : ℕ) (u : ℕ × ℕ) : ℕ × ℕ :=
  if g % 2 = 0 then (u.2, c₂ + u.1) else (u.2, c₁ - u.1)

private lemma sideMap_bounds {R C p c₁ c₂ g : ℕ} (hleft : p ≤ c₁) (hc₁₂ : c₁ ≤ c₂)
    (hright : c₂ + p < C) {u : ℕ × ℕ} (hu1 : u.1 ≤ p) (hu2 : u.2 < R) :
    (sideMap c₁ c₂ g u).1 < R ∧ (sideMap c₁ c₂ g u).2 < C := by
  unfold sideMap
  split_ifs <;> exact ⟨hu2, by omega⟩

private lemma sideMap_inj {p c₁ c₂ g : ℕ} (hleft : p ≤ c₁) {u v : ℕ × ℕ}
    (hu1 : u.1 ≤ p) (hv1 : v.1 ≤ p) (heq : sideMap c₁ c₂ g u = sideMap c₁ c₂ g v) :
    u = v := by
  unfold sideMap at heq
  split_ifs at heq with h
  · have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    exact Prod.ext (by omega) h1
  · have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    exact Prod.ext (by omega) h1

private lemma sideMap_adj {R C p c₁ c₂ g : ℕ} (hleft : p ≤ c₁) (hc₁₂ : c₁ ≤ c₂)
    (hright : c₂ + p < C) {u v : ℕ × ℕ}
    (hu1 : u.1 ≤ p) (hu2 : u.2 < R) (hv1 : v.1 ≤ p) (hv2 : v.2 < R)
    (hadj : (grid (p + 1) R).adj.Adj (gridVertex R u.1 u.2) (gridVertex R v.1 v.2)) :
    (grid R C).adj.Adj
      (gridVertex C (sideMap c₁ c₂ g u).1 (sideMap c₁ c₂ g u).2)
      (gridVertex C (sideMap c₁ c₂ g v).1 (sideMap c₁ c₂ g v).2) := by
  rw [grid_adj_iff (by omega) hu2 (by omega) hv2] at hadj
  have hbu := sideMap_bounds (R := R) (C := C) (g := g) hleft hc₁₂ hright hu1 hu2
  have hbv := sideMap_bounds (R := R) (C := C) (g := g) hleft hc₁₂ hright hv1 hv2
  rw [grid_adj_iff hbu.1 hbu.2 hbv.1 hbv.2]
  unfold sideMap
  split_ifs with h
  · rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inr ⟨by omega, h2⟩
    · exact Or.inl ⟨h2, by omega⟩
  · rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inr ⟨by omega, h2⟩
    · exact Or.inl ⟨h2, by omega⟩

/-! ## Proof of Lemma 9.3 -/

private lemma lemma_9_3_pos {R C p c₁ c₂ : ℕ} (hp : 0 < p)
    (hleft : p ≤ c₁) (hright : c₂ + p < C)
    (rows : Fin (p * p) → Fin R) (hrows : Function.Injective rows)
    (marks : Fin (p * p) → Fin C)
    (hmarks : ∀ t : Fin (p * p), c₁ ≤ (marks t).1 ∧ (marks t).1 ≤ c₂) :
    ∃ M : MinorModel,
      M.IsModel (grid p p) (grid R C) ∧
      ∃ e : Fin (p * p) ≃ Fin (p * p),
        ∀ x : Fin (p * p),
          gridVertex C (rows (e x)).1 (marks (e x)).1 ∈ M.branchSet x.1 := by
  have hp2 : 0 < p * p := Nat.mul_pos hp hp
  have hc₁₂ : c₁ ≤ c₂ := by
    have hm := hmarks ⟨0, hp2⟩
    omega
  -- Step 1: Sort the `p²` marked rows in increasing row order.
  let rowSet : Finset (Fin R) := Finset.univ.image rows
  have hcard : rowSet.card = p * p := by
    rw [Finset.card_image_of_injective _ hrows, Finset.card_fin]
  let rowEmb : Fin (p * p) ↪o Fin R := rowSet.orderEmbOfFin hcard
  have hrow_in : ∀ k : Fin (p * p), ∃ t : Fin (p * p), rows t = rowEmb k := by
    intro k
    have hmem : rowEmb k ∈ rowSet := Finset.orderEmbOfFin_mem rowSet hcard k
    rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  choose σFun hσFun using hrow_in
  have hσ_inj : Function.Injective σFun := by
    intro a b hab
    have hEq : rowEmb a = rowEmb b := by rw [← hσFun a, ← hσFun b, hab]
    exact rowEmb.injective hEq
  let σ : Fin (p * p) ≃ Fin (p * p) :=
    Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ_rows : ∀ k : Fin (p * p), rows (σ k) = rowEmb k := hσFun
  -- Helper for reading the sorted row index of group `g`, position `q`.
  let rowAt : ∀ (g q : ℕ), g < p → q < p → ℕ :=
    fun g q hg hq => (rowEmb ⟨g * p + q, gridVertex_lt hg hq⟩).1
  have hrowAt_lt : ∀ g q (hg : g < p) (hq : q < p), rowAt g q hg hq < R :=
    fun g q hg hq => (rowEmb ⟨g * p + q, gridVertex_lt hg hq⟩).2
  have hrowAt_strict : ∀ {g₁ q₁ g₂ q₂ : ℕ} (hg₁ : g₁ < p) (hq₁ : q₁ < p)
      (hg₂ : g₂ < p) (hq₂ : q₂ < p),
      g₁ * p + q₁ < g₂ * p + q₂ → rowAt g₁ q₁ hg₁ hq₁ < rowAt g₂ q₂ hg₂ hq₂ := by
    intro g₁ q₁ g₂ q₂ hg₁ hq₁ hg₂ hq₂ hlt
    exact rowEmb.strictMono (show (⟨g₁ * p + q₁, gridVertex_lt hg₁ hq₁⟩ : Fin (p * p)) <
      ⟨g₂ * p + q₂, gridVertex_lt hg₂ hq₂⟩ from hlt)
  have hrowAt_mono : ∀ {g₁ q₁ g₂ q₂ : ℕ} (hg₁ : g₁ < p) (hq₁ : q₁ < p)
      (hg₂ : g₂ < p) (hq₂ : q₂ < p),
      g₁ * p + q₁ ≤ g₂ * p + q₂ → rowAt g₁ q₁ hg₁ hq₁ ≤ rowAt g₂ q₂ hg₂ hq₂ := by
    intro g₁ q₁ g₂ q₂ hg₁ hq₁ hg₂ hq₂ hle
    exact rowEmb.monotone (show (⟨g₁ * p + q₁, gridVertex_lt hg₁ hq₁⟩ : Fin (p * p)) ≤
      ⟨g₂ * p + q₂, gridVertex_lt hg₂ hq₂⟩ from hle)
  -- Step 2: Apply `nested_grid_spans` at each group boundary `g < p - 1`.
  let boundaryPairs : ∀ (g : ℕ), g + 1 < p → Fin p → ℕ × ℕ :=
    fun g hg q =>
      (rowAt g q.1 (by omega) q.2, rowAt (g + 1) (p - 1 - q.1) hg (by omega))
  have hboundary_paths : ∀ (g : ℕ) (hg : g + 1 < p),
      ∃ paths : Fin p → List (ℕ × ℕ),
        (∀ q : Fin p,
          paths q ≠ [] ∧
          IsGridPath (p + 1) R
            ((0, (boundaryPairs g hg q).1) :: paths q ++ [(0, (boundaryPairs g hg q).2)]) ∧
          ∀ u ∈ paths q, 1 ≤ u.1 ∧ u.1 ≤ p ∧
            (boundaryPairs g hg q).1 ≤ u.2 ∧ u.2 ≤ (boundaryPairs g hg q).2) ∧
        ∀ q₁ q₂ : Fin p, q₁ ≠ q₂ →
          List.Disjoint
            ((0, (boundaryPairs g hg q₁).1) :: paths q₁ ++ [(0, (boundaryPairs g hg q₁).2)])
            ((0, (boundaryPairs g hg q₂).1) :: paths q₂ ++ [(0, (boundaryPairs g hg q₂).2)]) := by
    intro g hg
    have hpairs : ∀ q : Fin p, (boundaryPairs g hg q).1 < (boundaryPairs g hg q).2 ∧
        (boundaryPairs g hg q).2 < R := by
      intro q
      refine ⟨hrowAt_strict (by omega) q.2 hg (by omega) ?_, hrowAt_lt (g + 1) (p - 1 - q.1) hg (by omega)⟩
      rw [Nat.succ_mul]; omega
    have hinj : Function.Injective (boundaryPairs g hg) := by
      intro q₁ q₂ heq
      have h1 : rowAt g q₁.1 (by omega) q₁.2 = rowAt g q₂.1 (by omega) q₂.2 := congrArg Prod.fst heq
      have hfin : (⟨g * p + q₁.1, gridVertex_lt (by omega) q₁.2⟩ : Fin (p * p)) =
          ⟨g * p + q₂.1, gridVertex_lt (by omega) q₂.2⟩ :=
        rowEmb.injective (Fin.ext h1)
      have hval : g * p + q₁.1 = g * p + q₂.1 := congrArg Fin.val hfin
      exact Fin.ext (by omega)
    have hcompat : ∀ q₁ q₂ : Fin p,
        IntervalsCompatible (boundaryPairs g hg q₁) (boundaryPairs g hg q₂) := by
      intro q₁ q₂
      unfold IntervalsCompatible
      by_cases hle : q₁.1 ≤ q₂.1
      · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
        · exact hrowAt_mono (by omega) q₁.2 (by omega) q₂.2 (by omega)
        · exact hrowAt_mono hg (by omega) hg (by omega) (by omega)
      · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
        · exact hrowAt_mono (by omega) q₂.2 (by omega) q₁.2 (by omega)
        · exact hrowAt_mono hg (by omega) hg (by omega) (by omega)
    have hmatch : IsMatching (boundaryPairs g hg) := by
      intro q₁ q₂ hne
      have hq : q₁.1 ≠ q₂.1 := fun h => hne (Fin.ext h)
      have hne1 : rowAt g q₁.1 (by omega) q₁.2 ≠ rowAt g q₂.1 (by omega) q₂.2 := by
        intro h
        have hfin := rowEmb.injective (Fin.ext h)
        have hval : g * p + q₁.1 = g * p + q₂.1 := congrArg Fin.val hfin
        omega
      have hne2 : rowAt g q₁.1 (by omega) q₁.2 ≠
          rowAt (g + 1) (p - 1 - q₂.1) hg (by omega) := by
        have := hrowAt_strict (g₁ := g) (q₁ := q₁.1) (g₂ := g + 1) (q₂ := p - 1 - q₂.1)
          (by omega) q₁.2 hg (by omega) (by rw [Nat.succ_mul]; omega)
        omega
      have hne3 : rowAt (g + 1) (p - 1 - q₁.1) hg (by omega) ≠
          rowAt g q₂.1 (by omega) q₂.2 := by
        have := hrowAt_strict (g₁ := g) (q₁ := q₂.1) (g₂ := g + 1) (q₂ := p - 1 - q₁.1)
          (by omega) q₂.2 hg (by omega) (by rw [Nat.succ_mul]; omega)
        omega
      have hne4 : rowAt (g + 1) (p - 1 - q₁.1) hg (by omega) ≠
          rowAt (g + 1) (p - 1 - q₂.1) hg (by omega) := by
        intro h
        have hfin := rowEmb.injective (Fin.ext h)
        have hval : (g + 1) * p + (p - 1 - q₁.1) = (g + 1) * p + (p - 1 - q₂.1) :=
          congrArg Fin.val hfin
        omega
      exact ⟨hne1, hne2, hne3, hne4⟩
    exact (nested_grid_spans (boundaryPairs g hg) hpairs hinj hcompat).2 hmatch
  choose rawPaths hrawPaths using hboundary_paths
  -- Step 3: Map each boundary's spare-layer paths to the right (even `g`) or left (odd `g`) side.
  let mappedPath : ∀ (g : ℕ), g + 1 < p → Fin p → List ℕ :=
    fun g hg q =>
      (rawPaths g hg q).map (fun u => gridVertex C (sideMap c₁ c₂ g u).1 (sideMap c₁ c₂ g u).2)
  have hmapped_props : ∀ (g : ℕ) (hg : g + 1 < p) (q : Fin p),
      (grid R C).IsConnectedSet {v | v ∈ mappedPath g hg q} ∧
      (∀ v ∈ mappedPath g hg q, ∃ row col, row < R ∧ col < C ∧ v = gridVertex C row col ∧
        rowAt g 0 (by omega) hp ≤ row ∧ row ≤ rowAt (g + 1) (p - 1) hg (by omega) ∧
        (if g % 2 = 0 then c₂ < col ∧ col ≤ c₂ + p else col < c₁)) ∧
      (∃ a ∈ mappedPath g hg q, (grid R C).adj.Adj
        (gridVertex C (rowAt g q.1 (by omega) q.2) (sideCol c₁ c₂ g)) a) ∧
      (∃ b ∈ mappedPath g hg q, (grid R C).adj.Adj b
        (gridVertex C (rowAt (g + 1) (p - 1 - q.1) hg (by omega)) (sideCol c₁ c₂ g))) := by
    intro g hg q
    rcases (hrawPaths g hg).1 q with ⟨hne, hgp, hubounds⟩
    rcases hgp.middle hne with ⟨hgp_mid, hhead_adj, hlast_adj⟩
    have hmid_bounds : ∀ u ∈ rawPaths g hg q, u.1 ≤ p ∧ u.2 < R := by
      intro u hu
      have hb := hubounds u hu
      have hr : (boundaryPairs g hg q).2 < R :=
        hrowAt_lt (g + 1) (p - 1 - q.1) hg (by omega)
      exact ⟨hb.2.1, lt_of_le_of_lt hb.2.2.2 hr⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Connectedness of `mappedPath g hg q`
      apply isConnectedSet_of_chain
      · simpa [mappedPath] using hne
      · intro i hi
        simp only [mappedPath, List.length_map] at hi
        simp only [mappedPath, List.getElem_map]
        have hu := hmid_bounds (rawPaths g hg q)[i] (List.getElem_mem (by omega))
        have hv := hmid_bounds (rawPaths g hg q)[i + 1] (List.getElem_mem hi)
        exact sideMap_adj hleft hc₁₂ hright hu.1 hu.2 hv.1 hv.2 (hgp_mid.2.2.2 i hi)
    · -- Row and column bounds of every vertex in `mappedPath g hg q`
      intro v hv
      simp only [mappedPath, List.mem_map] at hv
      rcases hv with ⟨u, hu, rfl⟩
      have hb := hubounds u hu
      have hm := hmid_bounds u hu
      have hsb := sideMap_bounds (R := R) (C := C) (g := g) hleft hc₁₂ hright hm.1 hm.2
      refine ⟨(sideMap c₁ c₂ g u).1, (sideMap c₁ c₂ g u).2, hsb.1, hsb.2, rfl, ?_, ?_, ?_⟩
      · have hlo : rowAt g 0 (by omega) hp ≤ (boundaryPairs g hg q).1 :=
          hrowAt_mono (by omega) hp (by omega) q.2 (by omega)
        unfold sideMap; split_ifs <;> exact le_trans hlo hb.2.2.1
      · have hhi : (boundaryPairs g hg q).2 ≤ rowAt (g + 1) (p - 1) hg (by omega) :=
          hrowAt_mono hg (by omega) hg (by omega) (by omega)
        unfold sideMap; split_ifs <;> exact le_trans hb.2.2.2 hhi
      · unfold sideMap
        split_ifs with hev
        · exact ⟨by omega, by omega⟩
        · omega
    · -- Head of `mappedPath` is adjacent to `(rowAt g q, sideCol g)`
      let u₀ := (rawPaths g hg q).head hne
      have hu₀_mem : u₀ ∈ rawPaths g hg q := List.head_mem hne
      have hu₀_b := hmid_bounds u₀ hu₀_mem
      refine ⟨gridVertex C (sideMap c₁ c₂ g u₀).1 (sideMap c₁ c₂ g u₀).2,
        List.mem_map.mpr ⟨u₀, hu₀_mem, rfl⟩, ?_⟩
      have hadj := sideMap_adj (R := R) (C := C) (g := g) hleft hc₁₂ hright
        (Nat.zero_le p) (hrowAt_lt g q.1 (by omega) q.2) hu₀_b.1 hu₀_b.2 hhead_adj
      have h0 : sideMap c₁ c₂ g (0, (boundaryPairs g hg q).1) =
          (rowAt g q.1 (by omega) q.2, sideCol c₁ c₂ g) := by
        unfold sideMap sideCol boundaryPairs
        split_ifs <;> simp
      rwa [h0] at hadj
    · -- Last of `mappedPath` is adjacent to `(rowAt (g+1) (p-1-q), sideCol g)`
      let u₁ := (rawPaths g hg q).getLast hne
      have hu₁_mem : u₁ ∈ rawPaths g hg q := List.getLast_mem hne
      have hu₁_b := hmid_bounds u₁ hu₁_mem
      refine ⟨gridVertex C (sideMap c₁ c₂ g u₁).1 (sideMap c₁ c₂ g u₁).2,
        List.mem_map.mpr ⟨u₁, hu₁_mem, rfl⟩, ?_⟩
      have hadj := sideMap_adj (R := R) (C := C) (g := g) hleft hc₁₂ hright
        hu₁_b.1 hu₁_b.2 (Nat.zero_le p) (hrowAt_lt (g + 1) (p - 1 - q.1) hg (by omega)) hlast_adj
      have h1 : sideMap c₁ c₂ g (0, (boundaryPairs g hg q).2) =
          (rowAt (g + 1) (p - 1 - q.1) hg (by omega), sideCol c₁ c₂ g) := by
        unfold sideMap sideCol boundaryPairs
        split_ifs <;> simp
      rwa [h1] at hadj
  have hmapped_disj : ∀ (g : ℕ) (hg : g + 1 < p) (q₁ q₂ : Fin p), q₁ ≠ q₂ →
      ∀ v, v ∈ mappedPath g hg q₁ → v ∈ mappedPath g hg q₂ → False := by
    intro g hg q₁ q₂ hne v hv₁ hv₂
    simp only [mappedPath, List.mem_map] at hv₁ hv₂
    rcases hv₁ with ⟨u₁, hu₁, rfl⟩
    rcases hv₂ with ⟨u₂, hu₂, heq⟩
    have hb₁ := (hrawPaths g hg).1 q₁ |>.2.2 u₁ hu₁
    have hb₂ := (hrawPaths g hg).1 q₂ |>.2.2 u₂ hu₂
    have hr₁ : u₁.2 < R := lt_of_le_of_lt hb₁.2.2.2 (hrowAt_lt (g + 1) (p - 1 - q₁.1) hg (by omega))
    have hr₂ : u₂.2 < R := lt_of_le_of_lt hb₂.2.2.2 (hrowAt_lt (g + 1) (p - 1 - q₂.1) hg (by omega))
    have hs₁ := sideMap_bounds (R := R) (C := C) (g := g) hleft hc₁₂ hright hb₁.2.1 hr₁
    have hs₂ := sideMap_bounds (R := R) (C := C) (g := g) hleft hc₁₂ hright hb₂.2.1 hr₂
    have ⟨hfst, hsnd⟩ := gridVertex_inj hs₁.2 hs₂.2 heq.symm
    have hu_eq : u₁ = u₂ :=
      sideMap_inj hleft hb₁.2.1 hb₂.2.1 (Prod.ext hfst hsnd)
    subst hu_eq
    have hdisj := (hrawPaths g hg).2 q₁ q₂ hne
    exact hdisj (List.mem_cons_of_mem _ (List.mem_append_left _ hu₁))
      (List.mem_cons_of_mem _ (List.mem_append_left _ hu₂))
  -- Step 4: Assemble the branch list for each sorted position `(g, q)`.
  let horizPart : ∀ (g q : ℕ), g < p → q < p → List ℕ :=
    fun g q hg hq => rowSeg C (rowAt g q hg hq) c₁ c₂
  let vertPart : ∀ (g q : ℕ), g < p → q < p → List ℕ :=
    fun g q hg hq =>
      if hq1 : q + 1 < p then
        if rowAt g q hg hq + 1 < rowAt g (q + 1) hg hq1 then
          colSeg C c₁ (rowAt g q hg hq + 1) (rowAt g (q + 1) hg hq1 - 1)
        else []
      else []
  let linkPart : ∀ (g q : ℕ), g < p → q < p → List ℕ :=
    fun g q _ hq =>
      if hg1 : g + 1 < p then
        mappedPath g hg1 ⟨q, hq⟩
      else []
  let branchGQ : ∀ (g q : ℕ), g < p → q < p → List ℕ :=
    fun g q hg hq => horizPart g q hg hq ++ vertPart g q hg hq ++ linkPart g q hg hq
  -- Helper: branch for a vertex `x` of `grid p p` via `altEquiv p`.
  let branchOf : Fin (p * p) → List ℕ := fun x =>
    let k := altEquiv p x
    branchGQ (k.1 / p) (k.1 % p) (Nat.div_lt_of_lt_mul k.2) (Nat.mod_lt k.1 hp)
  -- Membership characterization of `branchGQ`.
  have hbranchGQ_mem : ∀ {g q : ℕ} (hg : g < p) (hq : q < p) {v : ℕ},
      v ∈ branchGQ g q hg hq →
        (∃ col, c₁ ≤ col ∧ col ≤ c₂ ∧ v = gridVertex C (rowAt g q hg hq) col) ∨
        (∃ (hq1 : q + 1 < p) (row : ℕ),
          rowAt g q hg hq < row ∧ row < rowAt g (q + 1) hg hq1 ∧
          v = gridVertex C row c₁) ∨
        (∃ (hg1 : g + 1 < p), v ∈ mappedPath g hg1 ⟨q, hq⟩) := by
    intro g q hg hq v hv
    simp only [branchGQ, List.mem_append] at hv
    rcases hv with (hvH | hvV) | hvL
    · rw [mem_rowSeg_iff hc₁₂] at hvH
      exact Or.inl hvH
    · unfold vertPart at hvV
      split_ifs at hvV with hq1 hgap
      · rw [mem_colSeg_iff (by omega)] at hvV
        rcases hvV with ⟨row, hr1, hr2, rfl⟩
        exact Or.inr (Or.inl ⟨hq1, row, by omega, by omega, rfl⟩)
      · simp at hvV
      · simp at hvV
    · unfold linkPart at hvL
      split_ifs at hvL with hg1
      · exact Or.inr (Or.inr ⟨hg1, hvL⟩)
      · simp at hvL
  -- Connectivity of `branchGQ g q`.
  have hbranchGQ_conn : ∀ {g q : ℕ} (hg : g < p) (hq : q < p),
      (grid R C).IsConnectedSet {v | v ∈ branchGQ g q hg hq} := by
    intro g q hg hq
    have hH : (grid R C).IsConnectedSet {v | v ∈ horizPart g q hg hq} :=
      isConnectedSet_rowSeg (hrowAt_lt g q hg hq) hc₁₂ (by omega)
    have hHV : (grid R C).IsConnectedSet {v | v ∈ horizPart g q hg hq ++ vertPart g q hg hq} := by
      have hset : {v | v ∈ horizPart g q hg hq ++ vertPart g q hg hq} =
          {v | v ∈ horizPart g q hg hq} ∪ {v | v ∈ vertPart g q hg hq} := by
        ext v; simp [List.mem_append]
      rw [hset]
      unfold vertPart
      split_ifs with hq1 hgap
      · have hV : (grid R C).IsConnectedSet
            {v | v ∈ colSeg C c₁ (rowAt g q hg hq + 1) (rowAt g (q + 1) hg hq1 - 1)} :=
          isConnectedSet_colSeg (by omega)
            (lt_of_le_of_lt (by omega) (hrowAt_lt g (q + 1) hg hq1)) (by omega)
        refine isConnectedSet_union_of_adj hH hV
          (a := gridVertex C (rowAt g q hg hq) c₁)
          (b := gridVertex C (rowAt g q hg hq + 1) c₁) ?_ ?_ ?_
        · change gridVertex C (rowAt g q hg hq) c₁ ∈ rowSeg C (rowAt g q hg hq) c₁ c₂
          rw [mem_rowSeg_iff hc₁₂]
          exact ⟨c₁, Nat.le_refl _, hc₁₂, rfl⟩
        · change gridVertex C (rowAt g q hg hq + 1) c₁ ∈
            colSeg C c₁ (rowAt g q hg hq + 1) (rowAt g (q + 1) hg hq1 - 1)
          rw [mem_colSeg_iff (by omega)]
          exact ⟨rowAt g q hg hq + 1, Nat.le_refl _, by omega, rfl⟩
        · exact grid_adj_vert (lt_trans hgap (hrowAt_lt g (q + 1) hg hq1)) (by omega)
      · simpa using hH
      · simpa using hH
    have hset2 : {v | v ∈ branchGQ g q hg hq} =
        {v | v ∈ horizPart g q hg hq ++ vertPart g q hg hq} ∪ {v | v ∈ linkPart g q hg hq} := by
      ext v; simp [branchGQ, List.mem_append, or_assoc]
    rw [hset2]
    unfold linkPart
    split_ifs with hg1
    · rcases hmapped_props g hg1 ⟨q, hq⟩ with ⟨hLconn, _, ⟨a, ha_mem, ha_adj⟩, _⟩
      refine isConnectedSet_union_of_adj hHV hLconn
        (a := gridVertex C (rowAt g q hg hq) (sideCol c₁ c₂ g)) (b := a) ?_ ha_mem ha_adj
      change gridVertex C (rowAt g q hg hq) (sideCol c₁ c₂ g) ∈
        horizPart g q hg hq ++ vertPart g q hg hq
      rw [List.mem_append]
      left
      change gridVertex C (rowAt g q hg hq) (sideCol c₁ c₂ g) ∈ rowSeg C (rowAt g q hg hq) c₁ c₂
      rw [mem_rowSeg_iff hc₁₂]
      refine ⟨sideCol c₁ c₂ g, ?_, ?_, rfl⟩
      · unfold sideCol; split_ifs <;> omega
      · unfold sideCol; split_ifs <;> omega
    · simpa using hHV
  -- Disjointness of `branchGQ g₁ q₁` and `branchGQ g₂ q₂` when `(g₁, q₁) ≠ (g₂, q₂)`.
  have hbranchGQ_disj : ∀ {g₁ q₁ g₂ q₂ : ℕ} (hg₁ : g₁ < p) (hq₁ : q₁ < p)
      (hg₂ : g₂ < p) (hq₂ : q₂ < p),
      g₁ * p + q₁ ≠ g₂ * p + q₂ →
      Disjoint {v | v ∈ branchGQ g₁ q₁ hg₁ hq₁} {v | v ∈ branchGQ g₂ q₂ hg₂ hq₂} := by
    intro g₁ q₁ g₂ q₂ hg₁ hq₁ hg₂ hq₂ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    have h1 := hbranchGQ_mem hg₁ hq₁ hv₁
    have h2 := hbranchGQ_mem hg₂ hq₂ hv₂
    -- Split into the 9 cases.
    rcases h1 with ⟨col₁, hc1a, hc1b, rfl⟩ | ⟨hq1', row₁, hr1a, hr1b, rfl⟩ | ⟨hg1', hL1⟩
    · -- Case 1: `v ∈ horizPart g₁ q₁` (`c₁ ≤ col₁ ≤ c₂`, `row = rowAt g₁ q₁`)
      rcases h2 with ⟨col₂, hc2a, hc2b, heq⟩ | ⟨hq2', row₂, hr2a, hr2b, heq⟩ | ⟨hg2', hL2⟩
      · have ⟨hreq, _⟩ := gridVertex_inj (by omega) (by omega) heq
        have hfin := rowEmb.injective (Fin.ext hreq)
        exact hne (congrArg Fin.val hfin)
      · have ⟨hreq, _⟩ := gridVertex_inj (by omega) (by omega) heq
        -- `rowAt g₂ q₂ < rowAt g₁ q₁ < rowAt g₂ (q₂ + 1)` contradicts consecutive indices.
        by_cases hle : g₁ * p + q₁ ≤ g₂ * p + q₂
        · have := hrowAt_mono hg₁ hq₁ hg₂ hq₂ hle; omega
        · have := hrowAt_mono hg₂ hq2' hg₁ hq₁ (by omega); omega
      · rcases (hmapped_props g₂ hg2' ⟨q₂, hq₂⟩).2.1 _ hL2 with
          ⟨row₂, col₂, _, hcol₂, heq, _, _, hside₂⟩
        have ⟨_, hceq⟩ := gridVertex_inj (by omega) hcol₂ heq
        split_ifs at hside₂ <;> omega
    · -- Case 2: `v ∈ vertPart g₁ q₁` (`col = c₁`, `rowAt g₁ q₁ < row₁ < rowAt g₁ (q₁ + 1)`)
      rcases h2 with ⟨col₂, hc2a, hc2b, heq⟩ | ⟨hq2', row₂, hr2a, hr2b, heq⟩ | ⟨hg2', hL2⟩
      · have ⟨hreq, _⟩ := gridVertex_inj (by omega) (by omega) heq
        by_cases hle : g₂ * p + q₂ ≤ g₁ * p + q₁
        · have := hrowAt_mono hg₂ hq₂ hg₁ hq₁ hle; omega
        · have := hrowAt_mono hg₁ hq1' hg₂ hq₂ (by omega); omega
      · have ⟨hreq, _⟩ := gridVertex_inj (by omega) (by omega) heq
        by_cases hlt : g₁ * p + q₁ < g₂ * p + q₂
        · have := hrowAt_mono hg₁ hq1' hg₂ hq₂ (by omega); omega
        · have := hrowAt_mono hg₂ hq2' hg₁ hq₁ (by omega); omega
      · rcases (hmapped_props g₂ hg2' ⟨q₂, hq₂⟩).2.1 _ hL2 with
          ⟨row₂, col₂, _, hcol₂, heq, _, _, hside₂⟩
        have ⟨_, hceq⟩ := gridVertex_inj (by omega) hcol₂ heq
        split_ifs at hside₂ <;> omega
    · -- Case 3: `v ∈ mappedPath g₁ hg1' q₁`
      rcases (hmapped_props g₁ hg1' ⟨q₁, hq₁⟩).2.1 _ hL1 with
        ⟨row₁, col₁, hrow₁, hcol₁, hv_eq, hlo₁, hhi₁, hside₁⟩
      rcases h2 with ⟨col₂, hc2a, hc2b, heq⟩ | ⟨hq2', row₂, hr2a, hr2b, heq⟩ | ⟨hg2', hL2⟩
      · have ⟨_, hceq⟩ := gridVertex_inj hcol₁ (by omega) (hv_eq.symm.trans heq)
        split_ifs at hside₁ <;> omega
      · have ⟨_, hceq⟩ := gridVertex_inj hcol₁ (by omega) (hv_eq.symm.trans heq)
        split_ifs at hside₁ <;> omega
      · rcases (hmapped_props g₂ hg2' ⟨q₂, hq₂⟩).2.1 _ hL2 with
          ⟨row₂, col₂, hrow₂, hcol₂, hv_eq₂, hlo₂, hhi₂, hside₂⟩
        have ⟨hreq, hceq⟩ := gridVertex_inj hcol₁ hcol₂ (hv_eq.symm.trans hv_eq₂)
        by_cases hg_eq : g₁ = g₂
        · subst hg_eq
          have hq_ne : (⟨q₁, hq₁⟩ : Fin p) ≠ ⟨q₂, hq₂⟩ := by
            intro h
            have hval : q₁ = q₂ := congrArg Fin.val h
            exact hne (by rw [hval])
          exact hmapped_disj g₁ hg1' ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hq_ne v hL1 hL2
        · -- `g₁ ≠ g₂`: either opposite parities (disjoint columns) or same parity (`|g₁ - g₂| ≥ 2`,
          -- disjoint row ranges).
          have hsep_of_add_two : ∀ {a b : ℕ}, a + 2 ≤ b → (a + 1) * p + (p - 1) < b * p + 0 := by
            intro a b h2le
            have hmul := Nat.mul_le_mul_right p h2le
            rw [Nat.add_mul] at hmul
            rw [Nat.succ_mul]
            omega
          by_cases hp1 : g₁ % 2 = 0 <;> by_cases hp2 : g₂ % 2 = 0
          · -- Both even, `g₁ ≠ g₂` => `g₁ + 2 ≤ g₂ ∨ g₂ + 2 ≤ g₁`
            by_cases hlt : g₁ < g₂
            · have := hrowAt_strict hg1' (by omega) hg₂ hp (hsep_of_add_two (by omega))
              omega
            · have := hrowAt_strict hg2' (by omega) hg₁ hp (hsep_of_add_two (by omega))
              omega
          · simp only [hp1, hp2, ↓reduceIte] at hside₁ hside₂; omega
          · simp only [hp1, hp2, ↓reduceIte] at hside₁ hside₂; omega
          · -- Both odd, `g₁ ≠ g₂` => `g₁ + 2 ≤ g₂ ∨ g₂ + 2 ≤ g₁`
            by_cases hlt : g₁ < g₂
            · have := hrowAt_strict hg1' (by omega) hg₂ hp (hsep_of_add_two (by omega))
              omega
            · have := hrowAt_strict hg2' (by omega) hg₁ hp (hsep_of_add_two (by omega))
              omega
  -- Helper: within-group adjacency between `branchGQ g q` and `branchGQ g (q + 1)`.
  have hwithin_adj : ∀ {g q : ℕ} (hg : g < p) (hq1 : q + 1 < p),
      ∃ a ∈ branchGQ g q hg (by omega), ∃ b ∈ branchGQ g (q + 1) hg hq1,
        (grid R C).adj.Adj a b := by
    intro g q hg hq1
    have hlt_r : rowAt g q hg (by omega) < rowAt g (q + 1) hg hq1 :=
      hrowAt_strict hg (by omega) hg hq1 (by omega)
    refine ⟨gridVertex C (rowAt g (q + 1) hg hq1 - 1) c₁, ?_,
      gridVertex C (rowAt g (q + 1) hg hq1) c₁, ?_, ?_⟩
    · simp only [branchGQ, List.mem_append]
      left
      by_cases hgap : rowAt g q hg (by omega) + 1 < rowAt g (q + 1) hg hq1
      · right
        unfold vertPart
        simp only [hq1, hgap, ↓reduceDIte, ↓reduceIte]
        rw [mem_colSeg_iff (by omega)]
        exact ⟨rowAt g (q + 1) hg hq1 - 1, by omega, Nat.le_refl _, rfl⟩
      · left
        have heq : rowAt g (q + 1) hg hq1 - 1 = rowAt g q hg (by omega) := by omega
        rw [heq]
        change gridVertex C (rowAt g q hg (by omega)) c₁ ∈ rowSeg C (rowAt g q hg (by omega)) c₁ c₂
        rw [mem_rowSeg_iff hc₁₂]
        exact ⟨c₁, Nat.le_refl _, hc₁₂, rfl⟩
    · simp only [branchGQ, List.mem_append]
      left; left
      change gridVertex C (rowAt g (q + 1) hg hq1) c₁ ∈ rowSeg C (rowAt g (q + 1) hg hq1) c₁ c₂
      rw [mem_rowSeg_iff hc₁₂]
      exact ⟨c₁, Nat.le_refl _, hc₁₂, rfl⟩
    · have hsucc : (rowAt g (q + 1) hg hq1 - 1) + 1 = rowAt g (q + 1) hg hq1 := by omega
      have hadj := grid_adj_vert (r := R) (c := C) (i := rowAt g (q + 1) hg hq1 - 1) (j := c₁)
        (by have := hrowAt_lt g (q + 1) hg hq1; omega) (by omega)
      rwa [hsucc] at hadj
  -- Helper: inter-group adjacency between `branchGQ g q` and `branchGQ (g + 1) (p - 1 - q)`.
  have hbetween_adj : ∀ {g q : ℕ} (hg1 : g + 1 < p) (hq : q < p),
      ∃ a ∈ branchGQ g q (by omega) hq, ∃ b ∈ branchGQ (g + 1) (p - 1 - q) hg1 (by omega),
        (grid R C).adj.Adj a b := by
    intro g q hg1 hq
    rcases (hmapped_props g hg1 ⟨q, hq⟩).2.2.2 with ⟨a, ha_mem, ha_adj⟩
    refine ⟨a, ?_, gridVertex C (rowAt (g + 1) (p - 1 - q) hg1 (by omega)) (sideCol c₁ c₂ g),
      ?_, ha_adj⟩
    · simp only [branchGQ, List.mem_append]
      right
      unfold linkPart
      simp only [hg1, ↓reduceDIte]
      exact ha_mem
    · simp only [branchGQ, List.mem_append]
      left; left
      change gridVertex C (rowAt (g + 1) (p - 1 - q) hg1 (by omega)) (sideCol c₁ c₂ g) ∈
        rowSeg C (rowAt (g + 1) (p - 1 - q) hg1 (by omega)) c₁ c₂
      rw [mem_rowSeg_iff hc₁₂]
      refine ⟨sideCol c₁ c₂ g, ?_, ?_, rfl⟩
      · unfold sideCol; split_ifs <;> omega
      · unfold sideCol; split_ifs <;> omega
  -- Step 5: Build the `MinorModel` of `grid p p` in `grid R C`.
  have hmodel := exists_minorModel_of_branches (H := grid p p) (G := grid R C)
    (grid_isValid p p) branchOf ?_ ?_ ?_ ?_
  · rcases hmodel with ⟨M, hM, hB⟩
    refine ⟨M, hM, (altEquiv p).trans σ, ?_⟩
    intro x
    rw [hB x]
    change gridVertex C (rows (σ (altEquiv p x))).1 (marks (σ (altEquiv p x))).1 ∈ branchOf x
    dsimp only [branchOf]
    simp only [branchGQ, List.mem_append]
    left; left
    change gridVertex C (rows (σ (altEquiv p x))).1 (marks (σ (altEquiv p x))).1 ∈
      rowSeg C (rowAt ((altEquiv p x).1 / p) ((altEquiv p x).1 % p)
        (Nat.div_lt_of_lt_mul (altEquiv p x).2) (Nat.mod_lt (altEquiv p x).1 hp)) c₁ c₂
    have hrow_eq : (rows (σ (altEquiv p x))).1 =
        rowAt ((altEquiv p x).1 / p) ((altEquiv p x).1 % p)
          (Nat.div_lt_of_lt_mul (altEquiv p x).2) (Nat.mod_lt (altEquiv p x).1 hp) := by
      rw [hσ_rows]
      exact congrArg (fun k => (rowEmb k).1) (Fin.ext (by
        dsimp only
        rw [Nat.mul_comm ((altEquiv p x).1 / p) p, Nat.div_add_mod]))
    rw [hrow_eq, mem_rowSeg_iff hc₁₂]
    have hm := hmarks (σ (altEquiv p x))
    exact ⟨(marks (σ (altEquiv p x))).1, hm.1, hm.2, rfl⟩
  · -- Bounds
    intro x v hv
    dsimp only [branchOf] at hv
    rcases hbranchGQ_mem (Nat.div_lt_of_lt_mul (altEquiv p x).2)
        (Nat.mod_lt (altEquiv p x).1 hp) hv with
      ⟨col, _, hcol2, rfl⟩ | ⟨hq1, row, _, hrow2, rfl⟩ | ⟨hg1, hL⟩
    · exact gridVertex_lt (hrowAt_lt _ _ (Nat.div_lt_of_lt_mul (altEquiv p x).2)
        (Nat.mod_lt (altEquiv p x).1 hp)) (by omega)
    · exact gridVertex_lt (lt_trans hrow2 (hrowAt_lt _ _ (Nat.div_lt_of_lt_mul (altEquiv p x).2)
        hq1)) (by omega)
    · rcases (hmapped_props _ hg1 _).2.1 v hL with ⟨row, col, hrow, hcol, rfl, _⟩
      exact gridVertex_lt hrow hcol
  · -- Connectivity
    intro x
    exact hbranchGQ_conn (Nat.div_lt_of_lt_mul (altEquiv p x).2)
      (Nat.mod_lt (altEquiv p x).1 hp)
  · -- Disjointness
    intro x y hne
    refine hbranchGQ_disj (Nat.div_lt_of_lt_mul (altEquiv p x).2)
      (Nat.mod_lt (altEquiv p x).1 hp) (Nat.div_lt_of_lt_mul (altEquiv p y).2)
      (Nat.mod_lt (altEquiv p y).1 hp) ?_
    intro heq
    have hkx : (altEquiv p x).1 / p * p + (altEquiv p x).1 % p = (altEquiv p x).1 := by
      rw [Nat.mul_comm _ p, Nat.div_add_mod]
    have hky : (altEquiv p y).1 / p * p + (altEquiv p y).1 % p = (altEquiv p y).1 := by
      rw [Nat.mul_comm _ p, Nat.div_add_mod]
    rw [hkx, hky] at heq
    exact hne ((altEquiv p).injective (Fin.ext heq))
  · -- Joining edges of `grid p p`
    intro j
    have hj_mem : (grid p p).edge j ∈ (grid p p).edges := List.getElem_mem j.2
    rw [mem_grid_edges_iff] at hj_mem
    have hbranchGQ_congr : ∀ {g₁ q₁ g₂ q₂ : ℕ} (hg₁ : g₁ < p) (hq₁ : q₁ < p)
        (hg₂ : g₂ < p) (hq₂ : q₂ < p), g₁ = g₂ → q₁ = q₂ →
        branchGQ g₁ q₁ hg₁ hq₁ = branchGQ g₂ q₂ hg₂ hq₂ := by
      rintro g₁ q₁ _ _ _ _ _ _ rfl rfl; rfl
    have hbranch_eq : ∀ {i q' : ℕ} (hi : i < p) (hq' : q' < p),
        branchOf ⟨gridVertex p i q', gridVertex_lt hi hq'⟩ =
          branchGQ i (posInGroup p i q') hi (posInGroup_lt hq') := by
      intro i q' hi hq'
      dsimp only [branchOf]
      have hval := altEquiv_gridVertex hi hq'
      have hpos_lt := posInGroup_lt (i := i) hq'
      have hdiv : (altEquiv p ⟨gridVertex p i q', gridVertex_lt hi hq'⟩).1 / p = i := by
        rw [hval, Nat.mul_comm i p, Nat.mul_add_div hp, Nat.div_eq_of_lt hpos_lt, Nat.add_zero]
      have hmod : (altEquiv p ⟨gridVertex p i q', gridVertex_lt hi hq'⟩).1 % p =
          posInGroup p i q' := by
        rw [hval, Nat.mul_comm i p, Nat.mul_add_mod, Nat.mod_eq_of_lt hpos_lt]
      exact hbranchGQ_congr
        (Nat.div_lt_of_lt_mul (altEquiv p ⟨gridVertex p i q', gridVertex_lt hi hq'⟩).2)
        (Nat.mod_lt _ hp) hi hpos_lt hdiv hmod
    rcases hj_mem with ⟨i, hi, col, hcol, hedge⟩ | ⟨i, hi, col, hcol, hedge⟩
    · -- Horizontal edge `(i, col) - (i, col + 1)` in `grid p p`: consecutive within group `i`.
      rw [hedge]
      have h1 : gridVertex p i col < p * p := gridVertex_lt hi (by omega)
      have h2 : gridVertex p i (col + 1) < p * p := gridVertex_lt hi hcol
      refine ⟨h1, h2, ?_⟩
      change ∃ a ∈ branchOf ⟨gridVertex p i col, h1⟩,
        ∃ b ∈ branchOf ⟨gridVertex p i (col + 1), h2⟩, (grid R C).adj.Adj a b
      rw [hbranch_eq hi (by omega), hbranch_eq hi hcol]
      by_cases hev : i % 2 = 0
      · have hpos1 : posInGroup p i col = col := by simp [posInGroup, hev]
        have hpos2 : posInGroup p i (col + 1) = col + 1 := by simp [posInGroup, hev]
        rw [hbranchGQ_congr hi (posInGroup_lt (by omega)) hi (by omega) rfl hpos1,
            hbranchGQ_congr hi (posInGroup_lt hcol) hi hcol rfl hpos2]
        exact hwithin_adj hi hcol
      · have hpos1 : posInGroup p i col = (p - 1 - (col + 1)) + 1 := by
          simp [posInGroup, hev]; omega
        have hpos2 : posInGroup p i (col + 1) = p - 1 - (col + 1) := by
          simp [posInGroup, hev]
        rw [hbranchGQ_congr hi (posInGroup_lt (by omega)) hi
              (by omega : p - 1 - (col + 1) + 1 < p) rfl hpos1,
            hbranchGQ_congr hi (posInGroup_lt hcol) hi
              (by omega : p - 1 - (col + 1) < p) rfl hpos2]
        rcases hwithin_adj hi (by omega : p - 1 - (col + 1) + 1 < p) with ⟨a, ha, b, hb, hadj⟩
        exact ⟨b, hb, a, ha, hadj.symm⟩
    · -- Vertical edge `(i, col) - (i + 1, col)` in `grid p p`: reverse-order link across boundary `i`.
      rw [hedge]
      have h1 : gridVertex p i col < p * p := gridVertex_lt (by omega) hcol
      have h2 : gridVertex p (i + 1) col < p * p := gridVertex_lt hi hcol
      refine ⟨h1, h2, ?_⟩
      change ∃ a ∈ branchOf ⟨gridVertex p i col, h1⟩,
        ∃ b ∈ branchOf ⟨gridVertex p (i + 1) col, h2⟩, (grid R C).adj.Adj a b
      rw [hbranch_eq (by omega) hcol, hbranch_eq hi hcol]
      have hpos2 : posInGroup p (i + 1) col = p - 1 - posInGroup p i col :=
        posInGroup_succ hcol
      have hlt_sub : p - 1 - posInGroup p i col < p := by
        have := posInGroup_lt (i := i) hcol; omega
      rw [hbranchGQ_congr hi (posInGroup_lt hcol) hi hlt_sub rfl hpos2]
      exact hbetween_adj hi (posInGroup_lt hcol)

public section

/-- **Lemma 9.3 (Marked rows of a rectangle)** (`lem:guard-strip`, Section 9).

In `grid R C`, suppose `p²` distinct rows (`rows : Fin (p * p) → Fin R`, injective) each contain
a mark (`marks t`) in a common column interval `[c₁, c₂]` (`c₁ ≤ (marks t).1 ≤ c₂`), with `p`
further columns available on the left (`p ≤ c₁`) and on the right (`c₂ + p < C`). Then `grid R C`
contains a `p × p` minor model (`M.IsModel (grid p p) (grid R C)`) in which each branch contains
the mark of a different row.

No positivity hypothesis on `p` is needed: when `p = 0`, `grid 0 0` is empty and the empty minor
model satisfies the statement vacuously. When `p ≥ 1`, `c₁ ≤ c₂` and `p² ≤ R` follow automatically
from `hmarks` and `hrows`. -/
theorem lemma_9_3 {R C p c₁ c₂ : ℕ}
    (hleft : p ≤ c₁)
    (hright : c₂ + p < C)
    (rows : Fin (p * p) → Fin R)
    (hrows : Function.Injective rows)
    (marks : Fin (p * p) → Fin C)
    (hmarks : ∀ t : Fin (p * p), c₁ ≤ (marks t).1 ∧ (marks t).1 ≤ c₂) :
    ∃ M : MinorModel,
      M.IsModel (grid p p) (grid R C) ∧
      ∃ e : Fin (p * p) ≃ Fin (p * p),
        ∀ x : Fin (p * p),
          gridVertex C (rows (e x)).1 (marks (e x)).1 ∈ M.branchSet x.1 := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨⟨[], []⟩, ?_, Equiv.refl _, fun x => Fin.elim0 x⟩
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp [grid] at hx
    · intro x hx; simp [grid] at hx
    · intro x hx; simp [grid] at hx
    · intro j; exfalso; have := j.2; simp [Graph.m, grid] at this
  · exact lemma_9_3_pos (Nat.pos_of_ne_zero hp) hleft hright rows hrows marks hmarks

end

end MinorDecomp
