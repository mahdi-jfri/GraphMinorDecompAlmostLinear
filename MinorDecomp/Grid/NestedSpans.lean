module

public import MinorDecomp.Grid.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Nested intervals on a grid side

This file formalizes the paragraph "Nested intervals on a grid side" (`par:nested-grid-spans`,
Section 9) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

> On one side of a rectangular grid specify `k` distinct pairs of vertices. Suppose their intervals
> are disjoint, touch at an end, or are nested. In `k` spare layers draw one span between the
> columns of each pair, placing longer intervals on higher layers and breaking ties by input
> order. Extend each endpoint column from the side to its highest span. A column strictly inside
> another interval stops below its span, since every pair ending there lies in that interval.
> Thus each span meets only its own two column segments. Contracting the segments realizes the
> specified edges. For a matching the legs and spans are disjoint paths. Disjoint column ranges
> can reuse the layers.

We model the grid side with `s` society vertices as row `0` of `grid (k + 1) s`, and the `k` spare
layers as rows `1, …, k`. The main theorem `nested_grid_spans` proves both parts of the paragraph:

1. Contracting the column segments and spans yields a minor model of `pairGraph s pairs` in
   `grid (k + 1) s` with society vertex `(0, x)` in the branch of `x`, using spare-layer vertices
   only in columns covered by the specified intervals.
2. When the pairs form a matching (`IsMatching pairs`), the legs and spans form `k` pairwise
   vertex-disjoint simple paths in `grid (k + 1) s` joining `(0, (pairs t).1)` to
   `(0, (pairs t).2)` whose internal vertices are nonempty and lie in rows `1, …, k` and columns
   `[(pairs t).1, (pairs t).2]`.
-/

@[expose] public section

namespace MinorDecomp

/-- Two intervals `[p.1, p.2]` and `[q.1, q.2]` are compatible when they are disjoint, touch at
an end, or are nested (Section 9, "Nested intervals on a grid side"). -/
def IntervalsCompatible (p q : ℕ × ℕ) : Prop :=
  p.2 ≤ q.1 ∨ q.2 ≤ p.1 ∨ (p.1 ≤ q.1 ∧ q.2 ≤ p.2) ∨ (q.1 ≤ p.1 ∧ p.2 ≤ q.2)

/-- A family of endpoint pairs forms a matching when distinct pairs share no endpoint. -/
def IsMatching {k : ℕ} (pairs : Fin k → ℕ × ℕ) : Prop :=
  ∀ t u : Fin k, t ≠ u →
    (pairs t).1 ≠ (pairs u).1 ∧ (pairs t).1 ≠ (pairs u).2 ∧
    (pairs t).2 ≠ (pairs u).1 ∧ (pairs t).2 ≠ (pairs u).2

/-- The graph on `s` society vertices `0, …, s - 1` whose edges are the `k` specified pairs. -/
def pairGraph (s : ℕ) {k : ℕ} (pairs : Fin k → ℕ × ℕ) : Graph where
  n := s
  edges := List.ofFn pairs

/-! ## Layer assignment and column heights -/

private def pairLen (p : ℕ × ℕ) : ℕ :=
  p.2 - p.1

private def pairLt {k : ℕ} (pairs : Fin k → ℕ × ℕ) (u t : Fin k) : Prop :=
  pairLen (pairs u) < pairLen (pairs t) ∨
    (pairLen (pairs u) = pairLen (pairs t) ∧ u.1 < t.1)

private instance {k : ℕ} (pairs : Fin k → ℕ × ℕ) (u t : Fin k) :
    Decidable (pairLt pairs u t) :=
  inferInstanceAs (Decidable (_ ∨ _))

private lemma pairLt_irrefl {k : ℕ} (pairs : Fin k → ℕ × ℕ) (t : Fin k) :
    ¬ pairLt pairs t t := by
  unfold pairLt
  omega

private lemma pairLt_trans {k : ℕ} (pairs : Fin k → ℕ × ℕ) {a b c : Fin k}
    (hab : pairLt pairs a b) (hbc : pairLt pairs b c) : pairLt pairs a c := by
  unfold pairLt at hab hbc ⊢
  omega

private lemma pairLt_trichotomous {k : ℕ} (pairs : Fin k → ℕ × ℕ) {u t : Fin k} (hne : u ≠ t) :
    pairLt pairs u t ∨ pairLt pairs t u := by
  have hval : u.1 ≠ t.1 := fun h => hne (Fin.ext h)
  unfold pairLt
  omega

/-- The 1-indexed spare layer assigned to pair `t`: longer intervals get higher layers, breaking
ties by input index. -/
private def spanLayer {k : ℕ} (pairs : Fin k → ℕ × ℕ) (t : Fin k) : ℕ :=
  1 + (Finset.univ.filter (fun u => pairLt pairs u t)).card

private lemma spanLayer_pos {k : ℕ} (pairs : Fin k → ℕ × ℕ) (t : Fin k) :
    1 ≤ spanLayer pairs t := by
  unfold spanLayer
  omega

private lemma spanLayer_le {k : ℕ} (pairs : Fin k → ℕ × ℕ) (t : Fin k) :
    spanLayer pairs t ≤ k := by
  unfold spanLayer
  have hsub : Finset.univ.filter (fun u => pairLt pairs u t) ⊆ Finset.univ.erase t := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
    rintro rfl
    exact pairLt_irrefl pairs u hu
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_fin] at hcard
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
  omega

private lemma spanLayer_lt_of_pairLt {k : ℕ} (pairs : Fin k → ℕ × ℕ) {u t : Fin k}
    (h : pairLt pairs u t) : spanLayer pairs u < spanLayer pairs t := by
  unfold spanLayer
  have hssub : Finset.univ.filter (fun v => pairLt pairs v u) ⊂
      Finset.univ.filter (fun v => pairLt pairs v t) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, by simp [h], by simp [pairLt_irrefl]⟩
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact pairLt_trans pairs hv h
  have := Finset.card_lt_card hssub
  omega

private lemma spanLayer_injective {k : ℕ} (pairs : Fin k → ℕ × ℕ) :
    Function.Injective (spanLayer pairs) := by
  intro u t heq
  by_contra hne
  rcases pairLt_trichotomous pairs hne with h | h
  · exact Nat.ne_of_lt (spanLayer_lt_of_pairLt pairs h) heq
  · exact Nat.ne_of_gt (spanLayer_lt_of_pairLt pairs h) heq

/-- The set of pairs having an endpoint at column `x`. -/
private def incidentPairs {k : ℕ} (pairs : Fin k → ℕ × ℕ) (x : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun t => (pairs t).1 = x ∨ (pairs t).2 = x)

/-- The highest spare layer reached by column `x` (`0` if no pair ends at `x`). -/
private def colHeight {k : ℕ} (pairs : Fin k → ℕ × ℕ) (x : ℕ) : ℕ :=
  (incidentPairs pairs x).sup (spanLayer pairs)

private lemma colHeight_le {k : ℕ} (pairs : Fin k → ℕ × ℕ) (x : ℕ) :
    colHeight pairs x ≤ k := by
  unfold colHeight
  exact Finset.sup_le (fun t _ => spanLayer_le pairs t)

private lemma spanLayer_le_colHeight_fst {k : ℕ} (pairs : Fin k → ℕ × ℕ) (t : Fin k) :
    spanLayer pairs t ≤ colHeight pairs (pairs t).1 := by
  unfold colHeight
  exact Finset.le_sup (f := spanLayer pairs) (by simp [incidentPairs])

private lemma spanLayer_le_colHeight_snd {k : ℕ} (pairs : Fin k → ℕ × ℕ) (t : Fin k) :
    spanLayer pairs t ≤ colHeight pairs (pairs t).2 := by
  unfold colHeight
  exact Finset.le_sup (f := spanLayer pairs) (by simp [incidentPairs])

private lemma colHeight_pos_imp_mem {k : ℕ} (pairs : Fin k → ℕ × ℕ) {x : ℕ}
    (h : 1 ≤ colHeight pairs x) :
    ∃ t : Fin k, (pairs t).1 = x ∨ (pairs t).2 = x := by
  by_contra hnone
  push Not at hnone
  have hempty : incidentPairs pairs x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    simp only [incidentPairs, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with h1 | h2
    · exact (hnone t).1 h1
    · exact (hnone t).2 h2
  unfold colHeight at h
  rw [hempty, Finset.sup_empty] at h
  simp at h

/-- Any column strictly inside pair `t`'s interval stops strictly below pair `t`'s layer. -/
private lemma colHeight_lt_spanLayer_of_strict_between {s k : ℕ} {pairs : Fin k → ℕ × ℕ}
    (hpairs : ∀ t : Fin k, (pairs t).1 < (pairs t).2 ∧ (pairs t).2 < s)
    (hcompat : ∀ t u : Fin k, IntervalsCompatible (pairs t) (pairs u))
    {t : Fin k} {x : ℕ} (h1 : (pairs t).1 < x) (h2 : x < (pairs t).2) :
    colHeight pairs x < spanLayer pairs t := by
  unfold colHeight
  have hpos : 0 < spanLayer pairs t := Nat.lt_of_lt_of_le Nat.zero_lt_one (spanLayer_pos pairs t)
  rw [Finset.sup_lt_iff hpos]
  intro u hu
  simp only [incidentPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hu_lt := (hpairs u).1
  have ht_lt := (hpairs t).1
  have hcomp := hcompat u t
  unfold IntervalsCompatible at hcomp
  have hlen : pairLen (pairs u) < pairLen (pairs t) := by
    unfold pairLen
    rcases hu with hux | hux <;> omega
  exact spanLayer_lt_of_pairLt pairs (Or.inl hlen)

/-! ## Contraction branches -/

private def spanIntList (s : ℕ) {k : ℕ} (pairs : Fin k → ℕ × ℕ) (t : Fin k) : List ℕ :=
  if (pairs t).1 + 1 < (pairs t).2 then
    rowSeg s (spanLayer pairs t) ((pairs t).1 + 1) ((pairs t).2 - 1)
  else
    []

private lemma mem_spanIntList_iff {s k : ℕ} (pairs : Fin k → ℕ × ℕ) (t : Fin k) {v : ℕ} :
    v ∈ spanIntList s pairs t ↔
      ∃ c, (pairs t).1 < c ∧ c < (pairs t).2 ∧ v = gridVertex s (spanLayer pairs t) c := by
  unfold spanIntList
  split_ifs with h
  · rw [mem_rowSeg_iff (by omega)]
    constructor
    · rintro ⟨c, hc1, hc2, rfl⟩
      exact ⟨c, by omega, by omega, rfl⟩
    · rintro ⟨c, hc1, hc2, rfl⟩
      exact ⟨c, by omega, by omega, rfl⟩
  · simp only [List.not_mem_nil, false_iff, not_exists]
    rintro c ⟨hc1, hc2, _⟩
    omega

private def nestedBranch (s : ℕ) {k : ℕ} (pairs : Fin k → ℕ × ℕ) (x : ℕ) : List ℕ :=
  colSeg s x 0 (colHeight pairs x) ++
    ((List.finRange k).filter (fun t => decide ((pairs t).1 = x))).flatMap
      (fun t => spanIntList s pairs t)

private lemma mem_nestedBranch_iff {s k : ℕ} (pairs : Fin k → ℕ × ℕ) (x : ℕ) {v : ℕ} :
    v ∈ nestedBranch s pairs x ↔
      (∃ r ≤ colHeight pairs x, v = gridVertex s r x) ∨
      (∃ t : Fin k, (pairs t).1 = x ∧
        ∃ c, (pairs t).1 < c ∧ c < (pairs t).2 ∧ v = gridVertex s (spanLayer pairs t) c) := by
  unfold nestedBranch
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, mem_colSeg_iff (Nat.zero_le _), mem_spanIntList_iff]
  constructor
  · rintro (⟨r, _, hr, rfl⟩ | ⟨t, ht, c, hc1, hc2, rfl⟩)
    · exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr ⟨t, ht, c, hc1, hc2, rfl⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨t, ht, c, hc1, hc2, rfl⟩)
    · exact Or.inl ⟨r, Nat.zero_le _, hr, rfl⟩
    · exact Or.inr ⟨t, ht, c, hc1, hc2, rfl⟩

private lemma nested_grid_spans_model {s k : ℕ} (pairs : Fin k → ℕ × ℕ)
    (hpairs : ∀ t : Fin k, (pairs t).1 < (pairs t).2 ∧ (pairs t).2 < s)
    (hcompat : ∀ t u : Fin k, IntervalsCompatible (pairs t) (pairs u)) :
    ∃ M : MinorModel,
      M.IsModel (pairGraph s pairs) (grid (k + 1) s) ∧
      (∀ x < s, gridVertex s 0 x ∈ M.branchSet x) ∧
      (∀ x < s, ∀ r c, r ≤ k → c < s → gridVertex s r c ∈ M.branchSet x →
        (r = 0 ∧ c = x) ∨ ∃ t : Fin k, (pairs t).1 ≤ c ∧ c ≤ (pairs t).2) := by
  have hvalid : (pairGraph s pairs).IsValid := by
    intro e he
    simp only [pairGraph, List.mem_ofFn] at he
    rcases he with ⟨t, rfl⟩
    have := hpairs t
    simp only [pairGraph]
    exact ⟨by omega, this.2⟩
  have hmodel := exists_minorModel_of_branches (H := pairGraph s pairs) (G := grid (k + 1) s)
    hvalid (fun x => nestedBranch s pairs x.1) ?_ ?_ ?_ ?_
  · rcases hmodel with ⟨M, hM, hB⟩
    refine ⟨M, hM, ?_, ?_⟩
    · intro x hx
      rw [hB ⟨x, hx⟩]
      change gridVertex s 0 x ∈ nestedBranch s pairs x
      rw [mem_nestedBranch_iff]
      exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
    · intro x hx r c hr hc hmem
      rw [hB ⟨x, hx⟩] at hmem
      change gridVertex s r c ∈ nestedBranch s pairs x at hmem
      rw [mem_nestedBranch_iff] at hmem
      rcases hmem with ⟨r', hr', heq⟩ | ⟨t, _, c', hc1, hc2, heq⟩
      · have ⟨hr_eq, hc_eq⟩ := gridVertex_inj hc hx heq
        subst hr_eq; subst hc_eq
        by_cases hr0 : r = 0
        · exact Or.inl ⟨hr0, rfl⟩
        · have hpos : 1 ≤ colHeight pairs c := by omega
          rcases colHeight_pos_imp_mem pairs hpos with ⟨t, h1 | h2⟩
          · exact Or.inr ⟨t, by omega, by have := (hpairs t).1; omega⟩
          · exact Or.inr ⟨t, by have := (hpairs t).1; omega, by omega⟩
      · have hct : c' < s := lt_trans hc2 (hpairs t).2
        have ⟨_, hc_eq⟩ := gridVertex_inj hc hct heq
        subst hc_eq
        exact Or.inr ⟨t, by omega, by omega⟩
  · -- Bounds
    intro x v hv
    rw [mem_nestedBranch_iff] at hv
    rcases hv with ⟨r, hr, rfl⟩ | ⟨t, _, c, _, hc2, rfl⟩
    · have hle := colHeight_le pairs x.1
      exact gridVertex_lt (by omega) x.2
    · have hle := spanLayer_le pairs t
      exact gridVertex_lt (by omega) (lt_trans hc2 (hpairs t).2)
  · -- Connectivity
    intro x
    let active : List (Fin k) :=
      (List.finRange k).filter (fun t => decide ((pairs t).1 = x.1 ∧ (pairs t).1 + 1 < (pairs t).2))
    have hset : {v | v ∈ nestedBranch s pairs x.1} =
        {v | v ∈ colSeg s x.1 0 (colHeight pairs x.1)} ∪
          ⋃ T ∈ active.map (fun t => {v | v ∈ rowSeg s (spanLayer pairs t) ((pairs t).1 + 1) ((pairs t).2 - 1)}), T := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, List.mem_map, active,
        List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      rw [mem_nestedBranch_iff, mem_colSeg_iff (Nat.zero_le _)]
      constructor
      · rintro (⟨r, hr, rfl⟩ | ⟨t, ht, c, hc1, hc2, rfl⟩)
        · exact Or.inl ⟨r, Nat.zero_le _, hr, rfl⟩
        · refine Or.inr ⟨_, ⟨t, ⟨ht, by omega⟩, rfl⟩, ?_⟩
          change gridVertex s (spanLayer pairs t) c ∈
            rowSeg s (spanLayer pairs t) ((pairs t).1 + 1) ((pairs t).2 - 1)
          rw [mem_rowSeg_iff (by omega)]
          exact ⟨c, by omega, by omega, rfl⟩
      · rintro (⟨r, _, hr, rfl⟩ | ⟨_, ⟨t, ⟨ht, hlt⟩, rfl⟩, hv⟩)
        · exact Or.inl ⟨r, hr, rfl⟩
        · change v ∈ rowSeg s (spanLayer pairs t) ((pairs t).1 + 1) ((pairs t).2 - 1) at hv
          rw [mem_rowSeg_iff (by omega)] at hv
          rcases hv with ⟨c, hc1, hc2, rfl⟩
          exact Or.inr ⟨t, ht, c, by omega, by omega, rfl⟩
    rw [hset]
    have hbase : (grid (k + 1) s).IsConnectedSet {v | v ∈ colSeg s x.1 0 (colHeight pairs x.1)} :=
      isConnectedSet_colSeg (Nat.zero_le _) (by have := colHeight_le pairs x.1; omega) x.2
    refine isConnectedSet_union_list hbase _ ?_
    intro T hT
    simp only [List.mem_map, active, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hT
    rcases hT with ⟨t, ⟨ht, hlt⟩, rfl⟩
    have hℓ_le : spanLayer pairs t ≤ k := spanLayer_le pairs t
    have hℓ_col : spanLayer pairs t ≤ colHeight pairs x.1 := by
      rw [← ht]; exact spanLayer_le_colHeight_fst pairs t
    refine ⟨isConnectedSet_rowSeg (by omega) (by omega) (by have := (hpairs t).2; omega),
      gridVertex s (spanLayer pairs t) x.1, ?_,
      gridVertex s (spanLayer pairs t) (x.1 + 1), ?_, ?_⟩
    · change gridVertex s (spanLayer pairs t) x.1 ∈ colSeg s x.1 0 (colHeight pairs x.1)
      rw [mem_colSeg_iff (Nat.zero_le _)]
      exact ⟨spanLayer pairs t, Nat.zero_le _, hℓ_col, rfl⟩
    · change gridVertex s (spanLayer pairs t) (x.1 + 1) ∈
        rowSeg s (spanLayer pairs t) ((pairs t).1 + 1) ((pairs t).2 - 1)
      rw [mem_rowSeg_iff (by omega)]
      exact ⟨x.1 + 1, by omega, by omega, rfl⟩
    · exact grid_adj_horiz (by omega) (by have := (hpairs t).2; omega)
  · -- Pairwise disjointness
    intro x y hne
    rw [Set.disjoint_left]
    intro v hvx hvy
    change v ∈ nestedBranch s pairs x.1 at hvx
    change v ∈ nestedBranch s pairs y.1 at hvy
    rw [mem_nestedBranch_iff] at hvx hvy
    rcases hvx with ⟨rx, hrx, rfl⟩ | ⟨tx, htx, cx, hcx1, hcx2, rfl⟩
    · rcases hvy with ⟨ry, _, heq⟩ | ⟨ty, _, cy, hcy1, hcy2, heq⟩
      · have ⟨_, hxy⟩ := gridVertex_inj x.2 y.2 heq
        exact hne (Fin.ext hxy)
      · have ⟨hr_eq, hc_eq⟩ := gridVertex_inj x.2 (lt_trans hcy2 (hpairs ty).2) heq
        have hlt := colHeight_lt_spanLayer_of_strict_between hpairs hcompat
          (hc_eq ▸ hcy1) (hc_eq ▸ hcy2)
        omega
    · rcases hvy with ⟨ry, hry, heq⟩ | ⟨ty, hty, cy, hcy1, hcy2, heq⟩
      · have ⟨hr_eq, hc_eq⟩ := gridVertex_inj (lt_trans hcx2 (hpairs tx).2) y.2 heq
        have hlt := colHeight_lt_spanLayer_of_strict_between hpairs hcompat
          (hc_eq.symm ▸ hcx1) (hc_eq.symm ▸ hcx2)
        omega
      · have ⟨hr_eq, _⟩ := gridVertex_inj (lt_trans hcx2 (hpairs tx).2)
          (lt_trans hcy2 (hpairs ty).2) heq
        have htu : tx = ty := spanLayer_injective pairs hr_eq
        subst htu
        exact hne (Fin.ext (htx.symm.trans hty))
  · -- Joining edges
    intro j
    have hj : j.1 < k := by
      have := j.2
      simp only [Graph.m, pairGraph, List.length_ofFn] at this
      exact this
    let t : Fin k := ⟨j.1, hj⟩
    have hedge_eq : (pairGraph s pairs).edge j = pairs t := by
      simp [Graph.edge, pairGraph, t]
    rw [hedge_eq]
    have hpt := hpairs t
    have h1 : (pairs t).1 < s := by omega
    have h2 : (pairs t).2 < s := hpt.2
    refine ⟨h1, h2, gridVertex s (spanLayer pairs t) ((pairs t).2 - 1), ?_,
      gridVertex s (spanLayer pairs t) (pairs t).2, ?_, ?_⟩
    · rw [mem_nestedBranch_iff]
      dsimp only
      by_cases hstep : (pairs t).1 + 1 = (pairs t).2
      · refine Or.inl ⟨spanLayer pairs t, spanLayer_le_colHeight_fst pairs t, ?_⟩
        congr 1; omega
      · exact Or.inr ⟨t, rfl, (pairs t).2 - 1, by omega, by omega, rfl⟩
    · rw [mem_nestedBranch_iff]
      exact Or.inl ⟨spanLayer pairs t, spanLayer_le_colHeight_snd pairs t, rfl⟩
    · have hℓ := spanLayer_le pairs t
      have hsucc : ((pairs t).2 - 1) + 1 = (pairs t).2 := by omega
      have hadj := grid_adj_horiz (r := k + 1) (c := s) (i := spanLayer pairs t)
        (j := (pairs t).2 - 1) (by omega) (by omega)
      rwa [hsucc] at hadj

/-! ## Disjoint paths for a matching -/

private lemma chain_append {G : Graph} {L₁ L₂ : List (ℕ × ℕ)} {c : ℕ}
    (h1 : ∀ (i : ℕ) (h : i + 1 < L₁.length),
      G.adj.Adj (gridVertex c L₁[i].1 L₁[i].2) (gridVertex c L₁[i + 1].1 L₁[i + 1].2))
    (h2 : ∀ (i : ℕ) (h : i + 1 < L₂.length),
      G.adj.Adj (gridVertex c L₂[i].1 L₂[i].2) (gridVertex c L₂[i + 1].1 L₂[i + 1].2))
    (hbridge : ∀ (hne1 : L₁ ≠ []) (hne2 : L₂ ≠ []),
      G.adj.Adj (gridVertex c (L₁.getLast hne1).1 (L₁.getLast hne1).2)
        (gridVertex c (L₂.head hne2).1 (L₂.head hne2).2)) :
    ∀ (i : ℕ) (h : i + 1 < (L₁ ++ L₂).length),
      G.adj.Adj (gridVertex c (L₁ ++ L₂)[i].1 (L₁ ++ L₂)[i].2)
        (gridVertex c (L₁ ++ L₂)[i + 1].1 (L₁ ++ L₂)[i + 1].2) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < L₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h1 i hlt
  · by_cases heq : i + 1 = L₁.length
    · have hne1 : L₁ ≠ [] := by intro h; simp [h] at heq
      have hne2 : L₂ ≠ [] := by intro h; simp [h] at hi; omega
      have hi1 : i < L₁.length := by omega
      have hL1 : (L₁ ++ L₂)[i]'(by rw [List.length_append]; omega) = L₁.getLast hne1 := by
        rw [List.getElem_append_left hi1, List.getLast_eq_getElem]
        congr 1; omega
      have hL2 : (L₁ ++ L₂)[i + 1]'(by rw [List.length_append]; omega) = L₂.head hne2 := by
        rw [List.getElem_append_right (by omega), List.head_eq_getElem_zero]
        congr 1; omega
      rw [hL1, hL2]
      exact hbridge hne1 hne2
    · have hge : L₁.length ≤ i := by omega
      have hsub : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
      rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
      have h2' := h2 (i - L₁.length) (by omega)
      simpa [hsub] using h2'

/-- The spare-layer path connecting `(1, a)` up to `(ℓ, a)`, across row `ℓ` to `(ℓ, b)`, and down
to `(1, b)`. -/
private def sparePath {k : ℕ} (pairs : Fin k → ℕ × ℕ) (t : Fin k) : List (ℕ × ℕ) :=
  let a := (pairs t).1
  let b := (pairs t).2
  let ℓ := spanLayer pairs t
  (List.range ℓ).map (fun d => (1 + d, a)) ++
    (List.range (b - a - 1)).map (fun d => (ℓ, a + 1 + d)) ++
    (List.range ℓ).map (fun d => (ℓ - d, b))

private lemma sparePath_ne_nil {k : ℕ} (pairs : Fin k → ℕ × ℕ) (t : Fin k) :
    sparePath pairs t ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  have hpos := spanLayer_pos pairs t
  simp [sparePath] at hlen
  omega

private lemma mem_sparePath_bounds {k : ℕ} (pairs : Fin k → ℕ × ℕ) (t : Fin k)
    (hab : (pairs t).1 < (pairs t).2) {p : ℕ × ℕ} (hp : p ∈ sparePath pairs t) :
    1 ≤ p.1 ∧ p.1 ≤ spanLayer pairs t ∧ (pairs t).1 ≤ p.2 ∧ p.2 ≤ (pairs t).2 ∧
      ((p.2 = (pairs t).1 ∨ p.2 = (pairs t).2) ∨
        ((pairs t).1 < p.2 ∧ p.2 < (pairs t).2 ∧ p.1 = spanLayer pairs t)) := by
  simp only [sparePath, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
  · exact ⟨by omega, by omega, Nat.le_refl _, by omega, Or.inl (Or.inl rfl)⟩
  · have hpos := spanLayer_pos pairs t
    exact ⟨hpos, Nat.le_refl _, by omega, by omega, Or.inr ⟨by omega, by omega, rfl⟩⟩
  · exact ⟨by omega, by omega, by omega, Nat.le_refl _, Or.inl (Or.inr rfl)⟩

private lemma fullPath_isGridPath {s k : ℕ} (pairs : Fin k → ℕ × ℕ)
    (hpairs : ∀ t : Fin k, (pairs t).1 < (pairs t).2 ∧ (pairs t).2 < s) (t : Fin k) :
    IsGridPath (k + 1) s ((0, (pairs t).1) :: sparePath pairs t ++ [(0, (pairs t).2)]) := by
  set a := (pairs t).1
  set b := (pairs t).2
  set ℓ := spanLayer pairs t
  have hab : a < b := (hpairs t).1
  have hbs : b < s := (hpairs t).2
  have hℓ_pos : 1 ≤ ℓ := spanLayer_pos pairs t
  have hℓ_le : ℓ ≤ k := spanLayer_le pairs t
  let L₁ : List (ℕ × ℕ) := (List.range ℓ).map (fun d => (1 + d, a))
  let L₂ : List (ℕ × ℕ) := (List.range (b - a - 1)).map (fun d => (ℓ, a + 1 + d))
  let L₃ : List (ℕ × ℕ) := (List.range ℓ).map (fun d => (ℓ - d, b))
  have hfull : (0, a) :: sparePath pairs t ++ [(0, b)] =
      [(0, a)] ++ L₁ ++ L₂ ++ L₃ ++ [(0, b)] := by
    simp [sparePath, a, b, ℓ, L₁, L₂, L₃, List.append_assoc]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · -- Nodup
    rw [hfull]
    have hnod1 : L₁.Nodup :=
      List.nodup_range.map (fun d₁ d₂ h => by have := congrArg Prod.fst h; omega)
    have hnod2 : L₂.Nodup :=
      List.nodup_range.map (fun d₁ d₂ h => by have := congrArg Prod.snd h; omega)
    have hnod3 : L₃.Nodup :=
      List.nodup_range.map_on (fun d₁ hd₁ d₂ hd₂ h => by
        rw [List.mem_range] at hd₁ hd₂
        have := congrArg Prod.fst h; omega)
    have hmem1 : ∀ p ∈ L₁, 1 ≤ p.1 ∧ p.2 = a := by
      intro p hp; simp only [L₁, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨d, _, rfl⟩; exact ⟨by omega, rfl⟩
    have hmem2 : ∀ p ∈ L₂, a < p.2 ∧ p.2 < b := by
      intro p hp; simp only [L₂, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨d, hd, rfl⟩; exact ⟨by omega, by omega⟩
    have hmem3 : ∀ p ∈ L₃, 1 ≤ p.1 ∧ p.2 = b := by
      intro p hp; simp only [L₃, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨d, hd, rfl⟩; exact ⟨by omega, rfl⟩
    simp only [List.nodup_append, List.nodup_cons, List.nodup_nil, List.not_mem_nil,
      not_false_eq_true, hnod1, hnod2, hnod3, true_and, List.mem_append, List.mem_singleton]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro p hp q hq heq; subst heq; subst hp
      have := hmem1 _ hq; omega
    · intro p hp q hq heq; subst heq
      have h2 := hmem2 p hq
      rcases hp with rfl | hp1
      · omega
      · have := hmem1 p hp1; omega
    · intro p hp q hq heq; subst heq
      have h3 := hmem3 p hq
      rcases hp with (rfl | hp1) | hp2
      · omega
      · have := hmem1 p hp1; omega
      · have := hmem2 p hp2; omega
    · intro p hp q hq heq; subst heq; subst hq
      rcases hp with ((h | hp1) | hp2) | hp3
      · have := congrArg Prod.snd h; omega
      · have := hmem1 _ hp1; omega
      · have := hmem2 _ hp2; omega
      · have := hmem3 _ hp3; omega
  · -- Bounds
    intro p hp
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp | rfl
    · exact ⟨by omega, by omega⟩
    · have hb := mem_sparePath_bounds pairs t hab hp
      exact ⟨Nat.lt_succ_of_le (le_trans hb.2.1 hℓ_le), lt_of_le_of_lt hb.2.2.2.1 hbs⟩
    · exact ⟨by omega, hbs⟩
  · -- Consecutive adjacency
    rw [hfull]
    have hch0 : ∀ (i : ℕ) (h : i + 1 < ([(0, a)] : List (ℕ × ℕ)).length),
        (grid (k + 1) s).adj.Adj (gridVertex s ([(0, a)][i]).1 ([(0, a)][i]).2)
          (gridVertex s ([(0, a)][i + 1]).1 ([(0, a)][i + 1]).2) := by
      intro i hi; simp at hi
    have hch1 : ∀ (i : ℕ) (h : i + 1 < L₁.length),
        (grid (k + 1) s).adj.Adj (gridVertex s L₁[i].1 L₁[i].2)
          (gridVertex s L₁[i + 1].1 L₁[i + 1].2) := by
      intro i hi
      simp only [L₁, List.length_map, List.length_range] at hi
      simp only [L₁, List.getElem_map, List.getElem_range]
      have hstep : 1 + (i + 1) = (1 + i) + 1 := by omega
      rw [hstep]
      exact grid_adj_vert (by omega) (by omega)
    have hch2 : ∀ (i : ℕ) (h : i + 1 < L₂.length),
        (grid (k + 1) s).adj.Adj (gridVertex s L₂[i].1 L₂[i].2)
          (gridVertex s L₂[i + 1].1 L₂[i + 1].2) := by
      intro i hi
      simp only [L₂, List.length_map, List.length_range] at hi
      simp only [L₂, List.getElem_map, List.getElem_range]
      have hstep : a + 1 + (i + 1) = (a + 1 + i) + 1 := by omega
      rw [hstep]
      exact grid_adj_horiz (by omega) (by omega)
    have hch3 : ∀ (i : ℕ) (h : i + 1 < L₃.length),
        (grid (k + 1) s).adj.Adj (gridVertex s L₃[i].1 L₃[i].2)
          (gridVertex s L₃[i + 1].1 L₃[i + 1].2) := by
      intro i hi
      simp only [L₃, List.length_map, List.length_range] at hi
      simp only [L₃, List.getElem_map, List.getElem_range]
      have hstep : ℓ - i = (ℓ - (i + 1)) + 1 := by omega
      rw [hstep]
      exact (grid_adj_vert (by omega) hbs).symm
    have hch4 : ∀ (i : ℕ) (h : i + 1 < ([(0, b)] : List (ℕ × ℕ)).length),
        (grid (k + 1) s).adj.Adj (gridVertex s ([(0, b)][i]).1 ([(0, b)][i]).2)
          (gridVertex s ([(0, b)][i + 1]).1 ([(0, b)][i + 1]).2) := by
      intro i hi; simp at hi
    have hL1_ne : L₁ ≠ [] := by
      intro h; have := congrArg List.length h; simp [L₁] at this; omega
    have hL3_ne : L₃ ≠ [] := by
      intro h; have := congrArg List.length h; simp [L₃] at this; omega
    have hL1_head : L₁.head hL1_ne = (1, a) := by
      simp [L₁, List.head_eq_getElem_zero]
    have hL1_last : L₁.getLast hL1_ne = (ℓ, a) := by
      rw [List.getLast_eq_getElem]
      simp only [L₁, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      exact Prod.ext (by omega) rfl
    have hL3_head : L₃.head hL3_ne = (ℓ, b) := by
      simp [L₃, List.head_eq_getElem_zero]
    have hL3_last : L₃.getLast hL3_ne = (1, b) := by
      rw [List.getLast_eq_getElem]
      simp only [L₃, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      exact Prod.ext (by omega) rfl
    have h01 := chain_append hch0 hch1 (fun _ hne2 => by
      simp only [List.getLast_singleton]
      rw [show L₁.head hne2 = (1, a) from hL1_head]
      exact grid_adj_vert (by omega) (by omega))
    have h012 := chain_append h01 hch2 (fun hne1 hne2 => by
      rw [List.getLast_append_of_ne_nil _ hL1_ne, hL1_last]
      have hlen2 : 0 < b - a - 1 := by
        have := List.length_pos_of_ne_nil hne2
        simp [L₂] at this; omega
      have hL2_head : L₂.head hne2 = (ℓ, a + 1) := by
        simp [L₂, List.head_eq_getElem_zero]
      rw [hL2_head]
      exact grid_adj_horiz (by omega) (by omega))
    have h0123 := chain_append h012 hch3 (fun hne1 hne2 => by
      rw [show L₃.head hne2 = (ℓ, b) from hL3_head]
      by_cases hL2_empty : L₂ = []
      · have hba : b = a + 1 := by
          have := congrArg List.length hL2_empty
          simp [L₂] at this; omega
        have hlast : ([(0, a)] ++ L₁ ++ L₂).getLast hne1 = (ℓ, a) := by
          have h1 : ([(0, a)] ++ L₁ ++ L₂) = [(0, a)] ++ L₁ := by rw [hL2_empty, List.append_nil]
          have hne' : [(0, a)] ++ L₁ ≠ [] := by rw [← h1]; exact hne1
          calc
            ([(0, a)] ++ L₁ ++ L₂).getLast hne1 = ([(0, a)] ++ L₁).getLast hne' := by
              congr 1
            _ = L₁.getLast hL1_ne := List.getLast_append_of_ne_nil _ hL1_ne
            _ = (ℓ, a) := hL1_last
        rw [hlast, hba]
        exact grid_adj_horiz (by omega) (by omega)
      · have hlen2 : 0 < b - a - 1 := by
          have := List.length_pos_of_ne_nil hL2_empty
          simp [L₂] at this; omega
        have hL2_last : L₂.getLast hL2_empty = (ℓ, b - 1) := by
          rw [List.getLast_eq_getElem]
          simp only [L₂, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
          exact Prod.ext rfl (by omega)
        rw [List.getLast_append_of_ne_nil _ hL2_empty, hL2_last]
        have hsucc : (b - 1) + 1 = b := by omega
        have hadj := grid_adj_horiz (r := k + 1) (c := s) (i := ℓ) (j := b - 1)
          (by omega) (by omega)
        rwa [hsucc] at hadj)
    exact chain_append h0123 hch4 (fun hne1 _ => by
      rw [List.getLast_append_of_ne_nil _ hL3_ne, hL3_last, List.head_singleton]
      exact (grid_adj_vert (by omega) hbs).symm)

private lemma fullPath_disjoint_of_matching {s k : ℕ} (pairs : Fin k → ℕ × ℕ)
    (hpairs : ∀ t : Fin k, (pairs t).1 < (pairs t).2 ∧ (pairs t).2 < s)
    (hcompat : ∀ t u : Fin k, IntervalsCompatible (pairs t) (pairs u))
    (hmatch : IsMatching pairs) {t u : Fin k} (hne : t ≠ u) :
    List.Disjoint
      ((0, (pairs t).1) :: sparePath pairs t ++ [(0, (pairs t).2)])
      ((0, (pairs u).1) :: sparePath pairs u ++ [(0, (pairs u).2)]) := by
  intro p hpt hpu
  have hchar : ∀ (w : Fin k), p ∈ (0, (pairs w).1) :: sparePath pairs w ++ [(0, (pairs w).2)] →
      ((p.2 = (pairs w).1 ∨ p.2 = (pairs w).2) ∧ p.1 ≤ spanLayer pairs w) ∨
      ((pairs w).1 < p.2 ∧ p.2 < (pairs w).2 ∧ p.1 = spanLayer pairs w) := by
    intro w hpw
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hpw
    rcases hpw with rfl | hpw | rfl
    · exact Or.inl ⟨Or.inl rfl, Nat.zero_le _⟩
    · have hb := mem_sparePath_bounds pairs w (hpairs w).1 hpw
      rcases hb.2.2.2.2 with h | h
      · exact Or.inl ⟨h, hb.2.1⟩
      · exact Or.inr h
    · exact Or.inl ⟨Or.inr rfl, Nat.zero_le _⟩
  have hct := hchar t hpt
  have hcu := hchar u hpu
  have hm := hmatch t u hne
  rcases hct with ⟨ht_end, ht_r⟩ | ⟨ht1, ht2, ht_r⟩
  · rcases hcu with ⟨hu_end, _⟩ | ⟨hu1, hu2, hu_r⟩
    · rcases ht_end with h1 | h1 <;> rcases hu_end with h2 | h2
      · exact hm.1 (h1.symm.trans h2)
      · exact hm.2.1 (h1.symm.trans h2)
      · exact hm.2.2.1 (h1.symm.trans h2)
      · exact hm.2.2.2 (h1.symm.trans h2)
    · have hle : spanLayer pairs t ≤ colHeight pairs p.2 := by
        rcases ht_end with h1 | h1
        · rw [h1]; exact spanLayer_le_colHeight_fst pairs t
        · rw [h1]; exact spanLayer_le_colHeight_snd pairs t
      have hlt := colHeight_lt_spanLayer_of_strict_between hpairs hcompat hu1 hu2
      omega
  · rcases hcu with ⟨hu_end, hu_r⟩ | ⟨_, _, hu_r⟩
    · have hle : spanLayer pairs u ≤ colHeight pairs p.2 := by
        rcases hu_end with h2 | h2
        · rw [h2]; exact spanLayer_le_colHeight_fst pairs u
        · rw [h2]; exact spanLayer_le_colHeight_snd pairs u
      have hlt := colHeight_lt_spanLayer_of_strict_between hpairs hcompat ht1 ht2
      omega
    · exact hne (spanLayer_injective pairs (ht_r.symm.trans hu_r))

/-- **Nested intervals on a grid side** (Section 9, `par:nested-grid-spans`).

On row `0` (the grid side of `s` society vertices) of `grid (k + 1) s`, given `k` distinct pairs of
society vertices whose intervals are pairwise disjoint, touch at an end, or are nested
(`IntervalsCompatible`):

1. Extending each endpoint column to its highest span and contracting the column segments and
   spans realizes the specified edges as a `MinorModel` of `pairGraph s pairs` in `grid (k + 1) s`
   with society vertex `(0, x)` in branch `x`, using spare layers only in columns inside some pair's
   interval.
2. When the pairs form a matching (`IsMatching pairs`), the legs and spans give `k` pairwise
   vertex-disjoint simple paths in `grid (k + 1) s`, where path `t` connects `(0, (pairs t).1)` to
   `(0, (pairs t).2)` through a nonempty spare-layer subpath `paths t` lying in rows `1, …, k` and
   columns `[(pairs t).1, (pairs t).2]`. -/
theorem nested_grid_spans {s k : ℕ} (pairs : Fin k → ℕ × ℕ)
    (hpairs : ∀ t : Fin k, (pairs t).1 < (pairs t).2 ∧ (pairs t).2 < s)
    (hinj : Function.Injective pairs)
    (hcompat : ∀ t u : Fin k, IntervalsCompatible (pairs t) (pairs u)) :
    (∃ M : MinorModel,
      M.IsModel (pairGraph s pairs) (grid (k + 1) s) ∧
      (∀ x < s, gridVertex s 0 x ∈ M.branchSet x) ∧
      (∀ x < s, ∀ r c, r ≤ k → c < s → gridVertex s r c ∈ M.branchSet x →
        (r = 0 ∧ c = x) ∨ ∃ t : Fin k, (pairs t).1 ≤ c ∧ c ≤ (pairs t).2)) ∧
    (IsMatching pairs →
      ∃ paths : Fin k → List (ℕ × ℕ),
        (∀ t : Fin k,
          paths t ≠ [] ∧
          IsGridPath (k + 1) s ((0, (pairs t).1) :: paths t ++ [(0, (pairs t).2)]) ∧
          ∀ p ∈ paths t, 1 ≤ p.1 ∧ p.1 ≤ k ∧ (pairs t).1 ≤ p.2 ∧ p.2 ≤ (pairs t).2) ∧
        ∀ t u : Fin k, t ≠ u →
          List.Disjoint
            ((0, (pairs t).1) :: paths t ++ [(0, (pairs t).2)])
            ((0, (pairs u).1) :: paths u ++ [(0, (pairs u).2)])) := by
  have _ := hinj
  refine ⟨nested_grid_spans_model pairs hpairs hcompat, fun hmatch => ?_⟩
  refine ⟨sparePath pairs, fun t => ?_, fun t u hne =>
    fullPath_disjoint_of_matching pairs hpairs hcompat hmatch hne⟩
  refine ⟨sparePath_ne_nil pairs t, fullPath_isGridPath pairs hpairs t, fun p hp => ?_⟩
  have hb := mem_sparePath_bounds pairs t (hpairs t).1 hp
  have hle := spanLayer_le pairs t
  exact ⟨hb.1, le_trans hb.2.1 hle, hb.2.2.1, hb.2.2.2.1⟩

end MinorDecomp
