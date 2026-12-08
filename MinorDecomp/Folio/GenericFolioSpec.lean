module

public import MinorDecomp.Folio.GenericFolio
public import MinorDecomp.Flow.Corollaries
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import WordRAM.Module
public import Mathlib.Computability.Partrec
import MinorDecomp.Wram.FastArithHook

/-!
# Specification and combinatorial helpers for `[KPS, Lemma 8.1]` Word-RAM algorithm

This file provides the pure combinatorial machinery, canonical row enumeration, flat encodings,
and parameter-free Word-RAM specification `genericFolioSpec` for the deterministic linear-time
algorithm of `[KPS, Lemma 8.1]`
(`arXiv:2404.03958v1`, pp. 71–72), used in Lemma 14.1 of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026).

Main components:
* `subsetsOfSize n r`: all strictly increasing `r`-element lists from `{0, …, n - 1}`, with
  `exists_subset_toFinset_eq` and `contractOnBranches_eq_of_toFinset_eq`.
* `completeGraphEdgeIdx h u v`: exact edge index of `(u, v)` (`u < v < h`) in `completeGraph h`,
  computed by the overflow-free sum `∑_{i < u} (h - 1 - i) + (v - u - 1)`.
* `RowSpec k δ` and `allCanonicalRowSpecs k δ`: computable enumeration of all canonical rows on
  `k` names of detail at most `δ`, with `exists_iso_mem_allCanonicalRowSpecs` proving every row
  `R : Row X` of detail at most `δ` is name-fixing isomorphic (`RowIso`) to a canonical row.
* `isBranchTree_of_path_append_branch`: concatenating a `Flow.IsABPath` from `contractOnBranches`
  with a branch spanning tree yields an explicit `IsBranchTree` in `G`.
* `GenericFolioInput`, `IsGenericFolioOutput`, and `genericFolioSpec`:
  parameter-free Word-RAM specification for computing explicit `RowTreeModel`s
  (with original spanning branch trees and joining edges) for all canonical rows of detail at most
  `δ` in deterministic time and space `C (k, δ) * (G.size + 1)` with computable `C`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Fixed-size subsets and contraction invariance -/

/-- All strictly increasing lists of length `r` with entries in `{lo, …, n - 1}`. -/
def subsetsFrom (n lo : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | r + 1 =>
    if lo < n then
      (subsetsFrom n (lo + 1) r).map (lo :: ·) ++ subsetsFrom n (lo + 1) (r + 1)
    else []
termination_by r => (n - lo, r)

/-- All strictly increasing lists of length `r` with entries in `{0, …, n - 1}`. -/
def subsetsOfSize (n r : ℕ) : List (List ℕ) :=
  subsetsFrom n 0 r

private lemma mem_subsetsFrom_iff (n : ℕ) :
    ∀ (d lo r : ℕ), n - lo ≤ d →
      ∀ s : List ℕ, s ∈ subsetsFrom n lo r ↔
        s.length = r ∧ s.Pairwise (· < ·) ∧ ∀ x ∈ s, lo ≤ x ∧ x < n := by
  intro d
  induction d with
  | zero =>
    intro lo r hd s
    have hge : ¬ lo < n := by wr_omega
    cases r with
    | zero =>
      rw [subsetsFrom]; simp only [List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ r =>
      rw [subsetsFrom]; simp only [hge, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨hlen, _, hmem⟩
      cases s with
      | nil => simp at hlen
      | cons a t => have := hmem a (List.mem_cons_self ..); wr_omega
  | succ d ih =>
    intro lo r hd s
    cases r with
    | zero =>
      rw [subsetsFrom]; simp only [List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ r =>
      by_cases hlt : lo < n
      · rw [subsetsFrom]; simp only [hlt, ↓reduceIte, List.mem_append, List.mem_map]
        have hd' : n - (lo + 1) ≤ d := by wr_omega
        constructor
        · rintro (⟨t, ht, rfl⟩ | hs)
          · obtain ⟨hlen, hpw, hmem⟩ := (ih (lo + 1) r hd' t).mp ht
            refine ⟨by simp [hlen], List.pairwise_cons.mpr ⟨fun x hx => by have := hmem x hx; wr_omega, hpw⟩, ?_⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · wr_omega
            · have := hmem x hx; wr_omega
          · obtain ⟨hlen, hpw, hmem⟩ := (ih (lo + 1) (r + 1) hd' s).mp hs
            exact ⟨hlen, hpw, fun x hx => by have := hmem x hx; wr_omega⟩
        · rintro ⟨hlen, hpw, hmem⟩
          cases s with
          | nil => simp at hlen
          | cons a t =>
            have ha := hmem a (List.mem_cons_self ..)
            obtain ⟨hat, ht_pw⟩ := List.pairwise_cons.mp hpw
            by_cases halo : a = lo
            · subst a
              left
              refine ⟨t, (ih (lo + 1) r hd' t).mpr ⟨by simpa using hlen, ht_pw, ?_⟩, rfl⟩
              intro x hx
              have hx1 := hat x hx
              have hx2 := hmem x (List.mem_cons_of_mem _ hx)
              wr_omega
            · right
              refine (ih (lo + 1) (r + 1) hd' (a :: t)).mpr ⟨hlen, hpw, ?_⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · wr_omega
              · have hx1 := hat x hx
                have hx2 := hmem x (List.mem_cons_of_mem _ hx)
                wr_omega
      · rw [subsetsFrom]; simp only [hlt, ↓reduceIte, List.not_mem_nil, false_iff]
        rintro ⟨hlen, _, hmem⟩
        cases s with
        | nil => simp at hlen
        | cons a t => have := hmem a (List.mem_cons_self ..); wr_omega

theorem mem_subsetsOfSize_iff {n r : ℕ} {s : List ℕ} :
    s ∈ subsetsOfSize n r ↔ s.length = r ∧ s.Pairwise (· < ·) ∧ ∀ x ∈ s, x < n := by
  have h := mem_subsetsFrom_iff n n 0 r (by wr_omega) s
  simpa [subsetsOfSize] using h

theorem exists_mem_subsetsOfSize_toFinset_eq {n r : ℕ} {W : List ℕ}
    (hnd : W.Nodup) (hlen : W.length = r) (hlt : ∀ x ∈ W, x < n) :
    ∃ s ∈ subsetsOfSize n r, s.toFinset = W.toFinset := by
  let s : List ℕ := W.toFinset.sort (· ≤ ·)
  have hs_pw_le : s.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hs_nd : s.Nodup := Finset.sort_nodup _ _
  have hs_pw : s.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hs_pw_le ⊢
    intro i j hi hj hij
    have hle := hs_pw_le i j hi hj hij
    have hne : s[i] ≠ s[j] := fun heq => by
      have := (List.Nodup.getElem_inj_iff hs_nd).mp heq; wr_omega
    wr_omega
  have hs_fin : s.toFinset = W.toFinset := by
    ext x; simp [s]
  have hs_len : s.length = r := by
    rw [← List.toFinset_card_of_nodup hs_nd, hs_fin, List.toFinset_card_of_nodup hnd, hlen]
  refine ⟨s, mem_subsetsOfSize_iff.mpr ⟨hs_len, hs_pw, fun x hx => ?_⟩, hs_fin⟩
  have : x ∈ W.toFinset := hs_fin ▸ List.mem_toFinset.mpr hx
  exact hlt x (List.mem_toFinset.mp this)

/-- When two branch lists `W₁, W₂` represent the same set of pairwise disjoint branches of `M`,
`branchContractMap`, `contractOnBranches`, and `branchRepSet` are identical. -/
theorem branchContractMap_eq_of_toFinset_eq {M : MinorModel} {W₁ W₂ : List ℕ}
    (hfin : W₁.toFinset = W₂.toFinset)
    (hdisj : ∀ i ∈ W₁, ∀ j ∈ W₁, i ≠ j → Disjoint (M.branch.getD i []).toFinset (M.branch.getD j []).toFinset) :
    branchContractMap M W₁ = branchContractMap M W₂ := by
  funext v
  have hmem_iff : ∀ i, i ∈ W₁ ↔ i ∈ W₂ := fun i => by
    have := Finset.ext_iff.mp hfin i; simpa using this
  unfold branchContractMap
  cases h1 : W₁.find? (fun i => decide (v ∈ M.branch.getD i [])) with
  | none =>
    cases h2 : W₂.find? (fun i => decide (v ∈ M.branch.getD i [])) with
    | none => rfl
    | some j =>
      have hj2 := List.mem_of_find?_eq_some h2
      have hvj : decide (v ∈ M.branch.getD j []) = true := by simpa using List.find?_some h2
      exact absurd hvj (List.find?_eq_none.mp h1 j ((hmem_iff j).mpr hj2))
  | some i =>
    have hi1 := List.mem_of_find?_eq_some h1
    have hvi : v ∈ M.branch.getD i [] := of_decide_eq_true (by simpa using List.find?_some h1)
    cases h2 : W₂.find? (fun j => decide (v ∈ M.branch.getD j [])) with
    | none =>
      exact absurd (decide_eq_true hvi) (List.find?_eq_none.mp h2 i ((hmem_iff i).mp hi1))
    | some j =>
      have hj1 := (hmem_iff j).mpr (List.mem_of_find?_eq_some h2)
      have hvj : v ∈ M.branch.getD j [] := of_decide_eq_true (by simpa using List.find?_some h2)
      have hij : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj i hi1 j hj1 hne)
          (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)
      subst hij; rfl

theorem contractOnBranches_eq_of_toFinset_eq {G : Graph} {M : MinorModel} {W₁ W₂ : List ℕ}
    (hfin : W₁.toFinset = W₂.toFinset)
    (hdisj : ∀ i ∈ W₁, ∀ j ∈ W₁, i ≠ j → Disjoint (M.branch.getD i []).toFinset (M.branch.getD j []).toFinset) :
    contractOnBranches G M W₁ = contractOnBranches G M W₂ := by
  unfold contractOnBranches
  rw [branchContractMap_eq_of_toFinset_eq hfin hdisj]

theorem branchRepSet_eq_of_toFinset_eq {M : MinorModel} {W₁ W₂ : List ℕ}
    (hfin : W₁.toFinset = W₂.toFinset) :
    branchRepSet M W₁ = branchRepSet M W₂ := by
  ext v
  simp only [branchRepSet, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_toFinset.mp (hfin ▸ List.mem_toFinset.mpr hi), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_toFinset.mp (hfin.symm ▸ List.mem_toFinset.mpr hi), rfl⟩

/-! ## Section 2: Exact edge index in `completeGraph h` -/

/-- Exact index of edge `(u, v)` (`u < v < h`) in `(completeGraph h).edges`:
`∑_{i < u} (h - 1 - i) + (v - u - 1)`. -/
def completeGraphEdgeIdx (h u v : ℕ) : ℕ :=
  ((List.range u).map fun i => h - 1 - i).sum + (v - u - 1)

private lemma filterMap_lt_eq (h u : ℕ) :
    ((List.range h).filterMap fun v => if u < v then some (u, v) else none) =
      (List.range (h - (u + 1))).map fun d => (u, u + 1 + d) := by
  have hgo : ∀ m : ℕ, ((List.range m).filterMap fun v => if u < v then some (u, v) else none) =
      (List.range (m - (u + 1))).map fun d => (u, u + 1 + d) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filterMap_append, ih]
      simp only [List.filterMap_cons, List.filterMap_nil]
      by_cases hum : u < m
      · have hsub : m + 1 - (u + 1) = (m - (u + 1)) + 1 := by wr_omega
        have heq_m : u + 1 + (m - (u + 1)) = m := by wr_omega
        simp only [hum, ↓reduceIte, hsub, List.range_succ, List.map_append, List.map_cons,
          List.map_nil, heq_m]
      · have hsub1 : m + 1 - (u + 1) = 0 := by wr_omega
        have hsub2 : m - (u + 1) = 0 := by wr_omega
        simp only [hum, ↓reduceIte, hsub1, hsub2, List.range_zero, List.map_nil, List.append_nil]
  exact hgo h

private lemma list_range_split {h u : ℕ} (hu : u < h) :
    List.range h = List.range u ++ u :: ((List.range (h - (u + 1))).map (u + 1 + ·)) := by
  have h1 : List.range h = List.range (u + 1) ++ (List.range (h - (u + 1))).map (u + 1 + ·) := by
    have := List.range_add (n := u + 1) (m := h - (u + 1))
    rw [show u + 1 + (h - (u + 1)) = h by wr_omega] at this
    exact this
  rw [h1, List.range_succ, List.append_assoc, List.singleton_append]

private lemma completeGraph_edges_prefix_len (h : ℕ) :
    ∀ u ≤ h,
      (((List.range u).flatMap fun a =>
        (List.range h).filterMap fun v => if a < v then some (a, v) else none)).length =
      ((List.range u).map fun i => h - 1 - i).sum := by
  intro u
  induction u with
  | zero => intro _; simp
  | succ u ih =>
    intro hu
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by wr_omega),
      List.map_append, List.sum_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, filterMap_lt_eq, List.length_map, List.length_range]
    wr_omega

theorem completeGraphEdgeIdx_lt {h u v : ℕ} (huv : u < v) (hvh : v < h) :
    completeGraphEdgeIdx h u v < (completeGraph h).m := by
  have hsplit := list_range_split (h := h) (u := u) (by wr_omega)
  wr_set f : ℕ → List (ℕ × ℕ) := fun a =>
    (List.range h).filterMap fun b => if a < b then some (a, b) else none
  have hlen : (completeGraph h).edges.length =
      ((List.range u).map fun i => h - 1 - i).sum + (h - (u + 1)) +
      (((List.range (h - (u + 1))).map (u + 1 + ·)).flatMap f).length := by
    change ((List.range h).flatMap f).length = _
    rw [hsplit, List.flatMap_append, List.length_append, List.flatMap_cons, List.length_append]
    have h1 := completeGraph_edges_prefix_len h u (by wr_omega)
    have h2 : (f u).length = h - (u + 1) := by simp [f, filterMap_lt_eq]
    change ((List.range u).flatMap f).length = _ at h1
    wr_omega
  change completeGraphEdgeIdx h u v < (completeGraph h).edges.length
  unfold completeGraphEdgeIdx
  wr_omega

theorem completeGraph_edge_at_idx {h u v : ℕ} (huv : u < v) (hvh : v < h) :
    (completeGraph h).edges[completeGraphEdgeIdx h u v]'(completeGraphEdgeIdx_lt huv hvh) = (u, v) := by
  have hsplit := list_range_split (h := h) (u := u) (by wr_omega)
  wr_set f : ℕ → List (ℕ × ℕ) := fun a =>
    (List.range h).filterMap fun b => if a < b then some (a, b) else none
  have hpre_len : ((List.range u).flatMap f).length = ((List.range u).map fun i => h - 1 - i).sum :=
    completeGraph_edges_prefix_len h u (by wr_omega)
  have hfu : f u = (List.range (h - (u + 1))).map fun d => (u, u + 1 + d) := filterMap_lt_eq h u
  have heq : (completeGraph h).edges =
      ((List.range u).flatMap f) ++ (f u ++ ((List.range (h - (u + 1))).map (u + 1 + ·)).flatMap f) := by
    change (List.range h).flatMap f = _
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons]
  have hidx_eq : completeGraphEdgeIdx h u v = ((List.range u).flatMap f).length + (v - u - 1) := by
    rw [hpre_len]; rfl
  have hd_lt : v - u - 1 < (f u).length := by rw [hfu, List.length_map, List.length_range]; wr_omega
  have h1 : ((completeGraph h).edges.getD (completeGraphEdgeIdx h u v) (0, 0)) = (u, v) := by
    rw [heq, hidx_eq, List.getD_append_right _ _ _ _ (by wr_omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ hd_lt, hfu]
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega)]
    simp only [List.getElem_map, List.getElem_range]
    exact Prod.ext rfl (by wr_omega)
  rwa [List.getD_eq_getElem _ _ (completeGraphEdgeIdx_lt huv hvh)] at h1

/-! ## Section 3: Canonical row specifications of detail at most `δ` -/

/-- A combinatorial specification of a row on `k` ordered names of detail at most `δ`, already
assigned constituent indices in `{0, …, k + δ - 1}` of a `SinglyNamedClique`. -/
structure RowSpec (k δ : ℕ) where
  /-- Number of vertices of the row (`≤ k + δ`). -/
  rN : ℕ
  /-- For each vertex `u < rN`, a nonempty duplicate-free list of constituent clique indices
  `< k + δ`: either all `< k` (labeled vertex) or a singleton `[k + j]` (`j < δ`, unnamed). -/
  constituents : List (List ℕ)
  /-- Duplicate-free list of edges `(u, v)` with `u < v < rN`. -/
  rEdges : List (ℕ × ℕ)
  rN_le : rN ≤ k + δ
  constituents_len : constituents.length = rN
  constituents_ne : ∀ c ∈ constituents, c ≠ []
  constituents_nd : ∀ c ∈ constituents, c.Nodup
  constituents_lt : ∀ c ∈ constituents, ∀ i ∈ c, i < k + δ
  constituents_kind : ∀ c ∈ constituents,
    (∀ i ∈ c, i < k) ∨ (∃ j < δ, c = [k + j])
  constituents_disj : ∀ u v : Fin rN, u ≠ v →
    List.Disjoint (constituents.getD u.1 []) (constituents.getD v.1 [])
  rEdges_nd : rEdges.Nodup
  rEdges_lt : ∀ e ∈ rEdges, e.1 < e.2 ∧ e.2 < rN

/-- Flat word encoding of a `RowSpec k δ`:
`[rN] ++ constituents.flatMap encList ++ [rEdges.length] ++ rEdges.flatMap (fun e => [e.1, e.2])`. -/
def RowSpec.encodeFlat {k δ : ℕ} (spec : RowSpec k δ) : List ℕ :=
  encLists spec.constituents ++ spec.rEdges.length :: spec.rEdges.flatMap (fun e => [e.1, e.2])

/-- Convert a `RowSpec k δ` into a `Row X` given an ordered bijection `names : Fin k → ℕ` onto `X`. -/
def RowSpec.toRow {k δ : ℕ} (spec : RowSpec k δ) {X : Finset ℕ}
    (names : Fin k → ℕ) (hbij : ∀ i, names i ∈ X) (hinj : Function.Injective names) : Row X where
  n := spec.rN
  graph :=
    { Adj := fun u v => (min u.1 v.1, max u.1 v.1) ∈ spec.rEdges
      symm := ⟨fun u v h => by simpa [min_comm, max_comm] using h⟩
      loopless := ⟨fun u h => by
        have := spec.rEdges_lt _ h; simp at this⟩ }
  label u :=
    ((spec.constituents.getD u.1 []).filterMap fun i =>
      if h : i < k then some (names ⟨i, h⟩) else none).toFinset
  label_subset u x hx := by
    rw [List.mem_toFinset, List.mem_filterMap] at hx
    rcases hx with ⟨i, _, hi⟩
    by_cases hlt : i < k
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hi
      exact hi ▸ hbij ⟨i, hlt⟩
    · simp [hlt] at hi
  label_disjoint u v huv := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    rw [List.mem_toFinset, List.mem_filterMap] at hxu hxv
    rcases hxu with ⟨iu, hiu, hxu⟩
    rcases hxv with ⟨iv, hiv, hxv⟩
    by_cases h1 : iu < k
    · simp only [h1, ↓reduceDIte, Option.some.injEq] at hxu
      by_cases h2 : iv < k
      · simp only [h2, ↓reduceDIte, Option.some.injEq] at hxv
        have hfin : (⟨iu, h1⟩ : Fin k) = ⟨iv, h2⟩ := hinj (hxu.trans hxv.symm)
        have hval : iu = iv := congrArg Fin.val hfin
        exact spec.constituents_disj u v huv hiu (hval ▸ hiv)
      · simp [h2] at hxv
    · simp [h1] at hxu

theorem RowSpec.toRow_detail_le {k δ : ℕ} (spec : RowSpec k δ) {X : Finset ℕ}
    (names : Fin k → ℕ) (hbij : ∀ i, names i ∈ X) (hinj : Function.Injective names) :
    (spec.toRow names hbij hinj).detail ≤ δ := by
  classical
  let E := Finset.univ.filter fun u : Fin (spec.toRow names hbij hinj).n =>
    (spec.toRow names hbij hinj).label u = ∅
  have hpick : ∀ u : E, ∃ j : Fin δ, spec.constituents.getD u.1.1 [] = [k + j.1] := by
    intro ⟨u, hu⟩
    have hmem_c : spec.constituents.getD u.1 [] ∈ spec.constituents := by
      have hlt : u.1 < spec.constituents.length := by rw [spec.constituents_len]; exact u.2
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    rcases spec.constituents_kind _ hmem_c with hall | ⟨j, hj, heq⟩
    · exfalso
      have hne := spec.constituents_ne _ hmem_c
      cases hc : spec.constituents.getD u.1 [] with
      | nil => exact hne hc
      | cons i rest =>
        have hi : i < k := hall i (hc ▸ List.mem_cons_self ..)
        have hmem_l : names ⟨i, hi⟩ ∈ (spec.toRow names hbij hinj).label u := by
          simp only [RowSpec.toRow, List.mem_toFinset, List.mem_filterMap]
          exact ⟨i, hc ▸ List.mem_cons_self .., by simp [hi]⟩
        have hem : (spec.toRow names hbij hinj).label u = ∅ := (Finset.mem_filter.mp hu).2
        rw [hem] at hmem_l
        exact Finset.notMem_empty _ hmem_l
    · exact ⟨⟨j, hj⟩, heq⟩
  choose f hf using hpick
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    by_contra hne
    have hdisj := spec.constituents_disj u₁.1 u₂.1 (fun h => hne (Subtype.ext h))
    have h1 : k + (f u₁).1 ∈ spec.constituents.getD u₁.1.1 [] := by rw [hf u₁]; simp
    have h2 : k + (f u₁).1 ∈ spec.constituents.getD u₂.1.1 [] := by rw [hf u₂, heq]; simp
    exact hdisj h1 h2
  have hle := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_coe, Fintype.card_fin] at hle
  exact hle

/-- All lists of length `len` with entries in `{0, …, bound - 1}`. -/
def allLists (bound : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | len + 1 => (List.range bound).flatMap fun a => (allLists bound len).map (a :: ·)

private lemma mem_allLists_iff {bound : ℕ} :
    ∀ {len : ℕ} {l : List ℕ}, l ∈ allLists bound len ↔ l.length = len ∧ ∀ x ∈ l, x < bound := by
  intro len
  induction len with
  | zero =>
    intro l; simp only [allLists, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ len ih =>
    intro l; simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨hlen, hlt⟩ := ih.mp ht
      exact ⟨by simp [hlen], fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [ha, hlt x hx]⟩
    · rintro ⟨hlen, hlt⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        exact ⟨a, hlt a (List.mem_cons_self ..), t,
          ih.mpr ⟨by simpa using hlen, fun x hx => hlt x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

/-- All sublists of a list `l` (preserving order). -/
def allSublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: t => allSublists t ++ (allSublists t).map (a :: ·)

theorem mem_allSublists_iff {α : Type*} :
    ∀ {l s : List α}, s ∈ allSublists l ↔ s.Sublist l := by
  intro l
  induction l with
  | nil =>
    intro s; simp [allSublists]
  | cons a t ih =>
    intro s
    simp only [allSublists, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨s', hs', rfl⟩)
      · exact h.cons a
      · exact hs'.cons_cons a
    · intro h
      cases h with
      | cons _ h' => exact Or.inl h'
      | cons_cons _ h' => exact Or.inr ⟨_, h', rfl⟩

/-- All ordered pairs `(u, v)` with `u < v < n`. -/
def allPairs (n : ℕ) : List (ℕ × ℕ) :=
  (completeGraph n).edges

theorem allPairs_nodup (n : ℕ) : (allPairs n).Nodup := by
  unfold allPairs completeGraph
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro u _
    refine (List.nodup_range (n := n)).filterMap fun v₁ v₂ e h1 h2 => ?_
    by_cases c1 : u < v₁ <;> by_cases c2 : u < v₂ <;> simp [c1, c2] at h1 h2
    exact (Prod.mk.inj (h1.trans h2.symm)).2
  · refine (List.nodup_range (n := n)).pairwise_of_forall_ne fun u₁ _ u₂ _ hne => ?_
    intro e he1 he2
    simp only [List.mem_filterMap, List.mem_range] at he1 he2
    rcases he1 with ⟨v₁, _, h1⟩; rcases he2 with ⟨v₂, _, h2⟩
    by_cases c1 : u₁ < v₁ <;> by_cases c2 : u₂ < v₂ <;> simp [c1, c2] at h1 h2
    exact hne (Prod.mk.inj (h1.trans h2.symm)).1

theorem list_range_sublist_of_le {a b : ℕ} (h : a ≤ b) : (List.range a).Sublist (List.range b) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | step _ ih => rw [List.range_succ]; exact ih.trans (List.sublist_append_left _ _)

/-- Build a `RowSpec k δ` from `rN ≤ k + δ`, an assignment `assign : List ℕ` (length `k`, entries
`≤ rN`) whose empty-vertex count is `≤ δ`, and a sublist `es` of `allPairs rN`. -/
def mkRowSpec (k δ rN : ℕ) (hrN : rN ≤ k + δ) (assign : List ℕ) (es : List (ℕ × ℕ))
    (hdet : ((List.range rN).filter fun u =>
      ((List.range k).filter fun i => assign.getD i rN == u).isEmpty).length ≤ δ)
    (hes : es.Sublist (allPairs rN)) : RowSpec k δ :=
  let labelOf (u : ℕ) : List ℕ := (List.range k).filter fun i => assign.getD i rN == u
  let emptyRank (u : ℕ) : ℕ := ((List.range u).filter fun v => (labelOf v).isEmpty).length
  let consList : List (List ℕ) := (List.range rN).map fun u =>
    if (labelOf u).isEmpty then [k + emptyRank u] else labelOf u
  { rN := rN
    constituents := consList
    rEdges := es
    rN_le := hrN
    constituents_len := by simp [consList]
    constituents_ne := by
      intro c hc
      simp only [consList, List.mem_map, List.mem_range] at hc
      rcases hc with ⟨u, _, rfl⟩
      split_ifs with he
      · exact List.cons_ne_nil _ _
      · intro hnil; exact he (by simp [hnil])
    constituents_nd := by
      intro c hc
      simp only [consList, List.mem_map, List.mem_range] at hc
      rcases hc with ⟨u, _, rfl⟩
      split_ifs
      · exact List.nodup_singleton _
      · exact List.Nodup.filter _ List.nodup_range
    constituents_lt := by
      intro c hc i hi
      simp only [consList, List.mem_map, List.mem_range] at hc
      rcases hc with ⟨u, hu, rfl⟩
      split_ifs at hi with hem
      · simp only [List.mem_singleton] at hi; subst hi
        have hlt_rk : emptyRank u < δ := by
          have hsub : (List.range (u + 1)).Sublist (List.range rN) :=
            list_range_sublist_of_le (by wr_omega)
          have hle := (hsub.filter (fun v => (labelOf v).isEmpty)).length_le
          rw [List.range_succ, List.filter_append] at hle
          simp only [List.filter_cons, hem, ↓reduceIte, List.filter_nil, List.length_append,
            List.length_cons, List.length_nil] at hle
          dsimp only [emptyRank, labelOf] at hle ⊢
          wr_omega
        wr_omega
      · have := List.mem_range.mp (List.mem_filter.mp hi).1; wr_omega
    constituents_kind := by
      intro c hc
      simp only [consList, List.mem_map, List.mem_range] at hc
      rcases hc with ⟨u, hu, rfl⟩
      split_ifs with hem
      · right
        refine ⟨emptyRank u, ?_, rfl⟩
        have hsub : (List.range (u + 1)).Sublist (List.range rN) :=
          list_range_sublist_of_le (by wr_omega)
        have hle := (hsub.filter (fun v => (labelOf v).isEmpty)).length_le
        rw [List.range_succ, List.filter_append] at hle
        simp only [List.filter_cons, hem, ↓reduceIte, List.filter_nil, List.length_append,
          List.length_cons, List.length_nil] at hle
        dsimp only [emptyRank, labelOf] at hle ⊢
        wr_omega
      · left; intro i hi; exact List.mem_range.mp (List.mem_filter.mp hi).1
    constituents_disj := by
      intro u v huv x hxu hxv
      have hget : ∀ w : Fin rN, consList.getD w.1 [] =
          if (labelOf w.1).isEmpty then [k + emptyRank w.1] else labelOf w.1 := fun w => by
        rw [List.getD_eq_getElem _ _ (by simp [consList])]
        simp [consList]
      rw [hget u] at hxu; rw [hget v] at hxv
      have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
      split_ifs at hxu hxv with hu hv
      · simp only [List.mem_singleton] at hxu hxv
        have hreq : emptyRank u.1 = emptyRank v.1 := by wr_omega
        -- Strictly monotone on empty vertices: `a < b` with `empty a` implies `emptyRank a < emptyRank b`.
        have hlt_mono : ∀ {a b : ℕ}, a < b → (labelOf a).isEmpty = true → emptyRank a < emptyRank b := by
          intro a b hab ha
          have hsub : (List.range (a + 1)).Sublist (List.range b) :=
            list_range_sublist_of_le (by wr_omega)
          have hle := (hsub.filter (fun w => (labelOf w).isEmpty)).length_le
          rw [List.range_succ, List.filter_append] at hle
          simp only [List.filter_cons, ha, ↓reduceIte, List.filter_nil, List.length_append,
            List.length_cons, List.length_nil] at hle
          dsimp only [emptyRank]
          wr_omega
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have := hlt_mono hlt hu; wr_omega
        · have := hlt_mono hgt hv; wr_omega
      · simp only [List.mem_singleton] at hxu
        have := List.mem_range.mp (List.mem_filter.mp hxv).1; wr_omega
      · simp only [List.mem_singleton] at hxv
        have := List.mem_range.mp (List.mem_filter.mp hxu).1; wr_omega
      · have h1 : assign.getD x rN = u.1 := by simpa using (List.mem_filter.mp hxu).2
        have h2 : assign.getD x rN = v.1 := by simpa using (List.mem_filter.mp hxv).2
        exact hne (h1.symm.trans h2)
    rEdges_nd := (allPairs_nodup rN).sublist hes
    rEdges_lt := fun e he => mem_completeGraph_edges_iff.mp (hes.subset he) }

/-- Computable finite list of all canonical `RowSpec k δ` covering every row of detail `≤ δ`. -/
def allCanonicalRowSpecs (k δ : ℕ) : List (RowSpec k δ) :=
  (List.range (k + δ + 1)).attach.flatMap fun ⟨rN, hrN⟩ =>
    let hrN' : rN ≤ k + δ := Nat.lt_succ_iff.mp (List.mem_range.mp hrN)
    (allLists (rN + 1) k).flatMap fun assign =>
      if hdet : ((List.range rN).filter fun u =>
          ((List.range k).filter fun i => assign.getD i rN == u).isEmpty).length ≤ δ then
        (allSublists (allPairs rN)).attach.map fun ⟨es, hes⟩ =>
          mkRowSpec k δ rN hrN' assign es hdet (mem_allSublists_iff.mp hes)
      else []

/-- **Completeness of `allCanonicalRowSpecs`**: every row `R : Row X` of detail at most `δ` is
isomorphic fixing names (`RowIso`) to `spec.toRow names` for some `spec ∈ allCanonicalRowSpecs`. -/
theorem exists_iso_mem_allCanonicalRowSpecs {X : Finset ℕ} {δ : ℕ}
    (names : Fin X.card → ℕ) (hbij : ∀ i, names i ∈ X) (hinj : Function.Injective names)
    (R : Row X) (hdet : R.detail ≤ δ) :
    ∃ spec ∈ allCanonicalRowSpecs X.card δ,
      Nonempty (RowIso R (spec.toRow names hbij hinj)) := by
  classical
  have hsurj : ∀ x ∈ X, ∃ i : Fin X.card, names i = x := by
    have hcard : (Finset.univ.image names).card = X.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have heq : Finset.univ.image names = X :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hbij i) (by wr_omega)
    intro x hx; rw [← heq, Finset.mem_image] at hx; rcases hx with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  have hrN_le : R.n ≤ X.card + δ := Row.card_le_of_detail_le R hdet
  let assign : List ℕ := (List.range X.card).map fun i =>
    if hi : i < X.card then
      match (List.finRange R.n).find? (fun u => decide (names ⟨i, hi⟩ ∈ R.label u)) with
      | some u => u.1
      | none => R.n
    else R.n
  have hassign_mem : assign ∈ allLists (R.n + 1) X.card := by
    rw [mem_allLists_iff]
    refine ⟨by simp [assign], fun x hx => ?_⟩
    simp only [assign, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    simp only [hi, ↓reduceDIte]
    cases hf : (List.finRange R.n).find? (fun u => decide (names ⟨i, hi⟩ ∈ R.label u)) with
    | none => simp
    | some u => simp [Nat.lt_succ_of_lt u.2]
  have hassign_iff : ∀ (i : Fin X.card) (u : Fin R.n),
      assign.getD i.1 R.n = u.1 ↔ names i ∈ R.label u := by
    intro i u
    have hget : assign.getD i.1 R.n =
        match (List.finRange R.n).find? (fun v => decide (names i ∈ R.label v)) with
        | some v => v.1
        | none => R.n := by
      rw [List.getD_eq_getElem _ _ (by simp [assign])]
      simp [assign, i.2]
    rw [hget]
    cases hf : (List.finRange R.n).find? (fun v => decide (names i ∈ R.label v)) with
    | none =>
      dsimp only
      constructor
      · intro h; have := u.2; wr_omega
      · intro hmem
        exact absurd (decide_eq_true hmem) (List.find?_eq_none.mp hf u (List.mem_finRange u))
    | some v =>
      have hv_mem : names i ∈ R.label v := of_decide_eq_true (by simpa using List.find?_some hf)
      constructor
      · intro hvu; have : v = u := Fin.ext hvu; exact this ▸ hv_mem
      · intro hmem
        by_contra hne
        exact Finset.disjoint_left.mp (R.label_disjoint v u (fun h => hne (congrArg Fin.val h)))
          hv_mem hmem
  have hempty_iff : ∀ u : Fin R.n,
      ((List.range X.card).filter fun i => assign.getD i R.n == u.1).isEmpty = true ↔
        R.label u = ∅ := by
    intro u
    rw [List.isEmpty_iff]
    constructor
    · intro hnil
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx
      obtain ⟨i, hi⟩ := hsurj x (R.label_subset u hx)
      have hmem : i.1 ∈ (List.range X.card).filter fun j => assign.getD j R.n == u.1 := by
        rw [List.mem_filter]
        exact ⟨List.mem_range.mpr i.2, beq_iff_eq.mpr ((hassign_iff i u).mpr (hi ▸ hx))⟩
      rw [hnil] at hmem; exact List.not_mem_nil hmem
    · intro hem
      rw [List.eq_nil_iff_forall_not_mem]
      intro i hi
      rw [List.mem_filter, List.mem_range, beq_iff_eq] at hi
      have hmem := (hassign_iff ⟨i, hi.1⟩ u).mp hi.2
      rw [hem] at hmem; exact Finset.notMem_empty _ hmem
  have hdet_list : ((List.range R.n).filter fun u =>
      ((List.range X.card).filter fun i => assign.getD i R.n == u).isEmpty).length ≤ δ := by
    have hnd : ((List.range R.n).filter fun u =>
        ((List.range X.card).filter fun i => assign.getD i R.n == u).isEmpty).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnd]
    have hcard_eq : (((List.range R.n).filter fun u =>
        ((List.range X.card).filter fun i => assign.getD i R.n == u).isEmpty).toFinset).card =
        R.detail := by
      refine Finset.card_bij (fun u hu => ⟨u, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hu)).1⟩)
        ?_ ?_ ?_
      · intro u hu
        have hf := List.mem_filter.mp (List.mem_toFinset.mp hu)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hempty_iff ⟨u, List.mem_range.mp hf.1⟩).mp hf.2⟩
      · intro u₁ _ u₂ _ h; exact congrArg Fin.val h
      · intro u hu
        exact ⟨u.1, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_range.mpr u.2, (hempty_iff u).mpr (Finset.mem_filter.mp hu).2⟩), rfl⟩
    wr_omega
  let es : List (ℕ × ℕ) := (allPairs R.n).filter fun e =>
    if h : e.1 < R.n ∧ e.2 < R.n then decide (R.graph.Adj ⟨e.1, h.1⟩ ⟨e.2, h.2⟩) else false
  have hes : es.Sublist (allPairs R.n) := List.filter_sublist
  let spec := mkRowSpec X.card δ R.n hrN_le assign es hdet_list hes
  refine ⟨spec, ?_, ?_⟩
  · unfold allCanonicalRowSpecs
    rw [List.mem_flatMap]
    refine ⟨⟨R.n, List.mem_range.mpr (by wr_omega)⟩, List.mem_attach _ _, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨assign, hassign_mem, ?_⟩
    simp only [hdet_list, ↓reduceDIte, List.mem_map]
    exact ⟨⟨es, mem_allSublists_iff.mpr hes⟩, List.mem_attach _ _, rfl⟩
  · refine ⟨{ toGraphIso := { toEquiv := Equiv.refl (Fin R.n), map_rel_iff' := ?_ }, map_label := ?_ }⟩
    · intro u v
      change (min u.1 v.1, max u.1 v.1) ∈ es ↔ R.graph.Adj u v
      simp only [es, List.mem_filter]
      constructor
      · rintro ⟨hp, hdec⟩
        have hlt := mem_completeGraph_edges_iff.mp hp
        have hcond : min u.1 v.1 < R.n ∧ max u.1 v.1 < R.n := ⟨by wr_omega, by wr_omega⟩
        simp only [hcond.1, hcond.2, and_self, ↓reduceDIte] at hdec
        have hadj := of_decide_eq_true hdec
        by_cases huv : u.1 ≤ v.1
        · have h1 : (⟨min u.1 v.1, hcond.1⟩ : Fin R.n) = u := Fin.ext (min_eq_left huv)
          have h2 : (⟨max u.1 v.1, hcond.2⟩ : Fin R.n) = v := Fin.ext (max_eq_right huv)
          rwa [h1, h2] at hadj
        · have h1 : (⟨min u.1 v.1, hcond.1⟩ : Fin R.n) = v := Fin.ext (min_eq_right (by wr_omega))
          have h2 : (⟨max u.1 v.1, hcond.2⟩ : Fin R.n) = u := Fin.ext (max_eq_left (by wr_omega))
          rw [h1, h2] at hadj; exact hadj.symm
      · intro hadj
        have hne : u.1 ≠ v.1 := fun h => hadj.ne (Fin.ext h)
        have hp : (min u.1 v.1, max u.1 v.1) ∈ allPairs R.n :=
          mem_completeGraph_edges_iff.mpr ⟨by wr_omega, by wr_omega⟩
        refine ⟨hp, ?_⟩
        have hcond : min u.1 v.1 < R.n ∧ max u.1 v.1 < R.n := ⟨by wr_omega, by wr_omega⟩
        simp only [hcond.1, hcond.2, and_self, ↓reduceDIte, decide_eq_true_iff]
        by_cases huv : u.1 ≤ v.1
        · have h1 : (⟨min u.1 v.1, hcond.1⟩ : Fin R.n) = u := Fin.ext (min_eq_left huv)
          have h2 : (⟨max u.1 v.1, hcond.2⟩ : Fin R.n) = v := Fin.ext (max_eq_right huv)
          rwa [h1, h2]
        · have h1 : (⟨min u.1 v.1, hcond.1⟩ : Fin R.n) = v := Fin.ext (min_eq_right (by wr_omega))
          have h2 : (⟨max u.1 v.1, hcond.2⟩ : Fin R.n) = u := Fin.ext (max_eq_left (by wr_omega))
          rw [h1, h2]; exact hadj.symm
    · intro u
      ext x
      change x ∈ (spec.toRow names hbij hinj).label u ↔ x ∈ R.label u
      simp only [RowSpec.toRow, List.mem_toFinset, List.mem_filterMap]
      have hget : spec.constituents.getD u.1 [] =
          if ((List.range X.card).filter fun i => assign.getD i R.n == u.1).isEmpty
          then [X.card + ((List.range u.1).filter fun v =>
            ((List.range X.card).filter fun i => assign.getD i R.n == v).isEmpty).length]
          else (List.range X.card).filter fun i => assign.getD i R.n == u.1 := by
        rw [List.getD_eq_getElem _ _ (by simp [spec, mkRowSpec])]
        simp [spec, mkRowSpec]
      rw [hget]
      split_ifs with hem
      · have hlu : R.label u = ∅ := (hempty_iff u).mp hem
        rw [hlu]; simp only [Finset.notMem_empty, iff_false]
        rintro ⟨i, hi, hopt⟩
        simp only [List.mem_singleton] at hi
        have : ¬ i < X.card := by wr_omega
        simp [this] at hopt
      · constructor
        · rintro ⟨i, hi, hopt⟩
          rw [List.mem_filter, List.mem_range, beq_iff_eq] at hi
          simp only [hi.1, ↓reduceDIte, Option.some.injEq] at hopt
          exact hopt ▸ (hassign_iff ⟨i, hi.1⟩ u).mp hi.2
        · intro hx
          obtain ⟨i, hi⟩ := hsurj x (R.label_subset u hx)
          exact ⟨i.1, List.mem_filter.mpr ⟨List.mem_range.mpr i.2,
            beq_iff_eq.mpr ((hassign_iff i u).mpr (hi ▸ hx))⟩, by simp [i.2, hi]⟩

/-! ## Section 4: Concatenating a flow path onto a branch spanning tree -/

/-- A single-vertex set `{v}` with empty edge list is a branch tree in `G`. -/
theorem isBranchTree_singleton {G : Graph} {v : ℕ} (hv : v < G.n) :
    IsBranchTree G {v} [] := by
  refine ⟨Finset.singleton_nonempty v, fun u hu => by simpa using (Finset.mem_singleton.mp hu ▸ hv),
    List.nodup_nil, by simp, fun j hj => absurd hj List.not_mem_nil, ?_⟩
  refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨v, Finset.mem_singleton_self v⟩⟩ }
  have ha' : a = v := Finset.mem_singleton.mp ha
  have hb' : b = v := Finset.mem_singleton.mp hb
  subst ha'; subst hb'; exact SimpleGraph.Reachable.refl _

/-- Concatenating a `Flow.IsABPath` in `contractOnBranches G M W` (from `X` to `branchRepSet M W`,
ending at the representative of branch `i₀ ∈ W`) with a spanning tree `te` of branch `i₀` produces
an explicit `IsBranchTree` in `G` on `P.verts.dropLast.toFinset ∪ B_{i₀}`. -/
theorem isBranchTree_of_path_append_branch {G : Graph} (_hG : G.IsValid)
    {X : Finset ℕ} {h : ℕ} {M : MinorModel} (hMod : M.IsModel (completeGraph h) G)
    {W : List ℕ} (hW_lt : ∀ i ∈ W, i < h)
    (hW_disjX : ∀ i ∈ W, Disjoint (M.branch.getD i []).toFinset X)
    {i₀ : ℕ} (hi₀ : i₀ ∈ W) {te : List ℕ}
    (hte : IsBranchTree G (M.branch.getD i₀ []).toFinset te)
    {P : Path}
    (hP : Flow.IsABPath (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
      (X : Set ℕ) (branchRepSet M W : Set ℕ) P)
    (hlast : P.last = (M.branch.getD i₀ []).headD 0) :
    Disjoint P.verts.dropLast.toFinset (M.branch.getD i₀ []).toFinset ∧
    IsBranchTree G (P.verts.dropLast.toFinset ∪ (M.branch.getD i₀ []).toFinset) (P.edges ++ te) := by
  have hrep_mem : ∀ i ∈ W, (M.branch.getD i []).headD 0 ∈ (M.branch.getD i []).toFinset := by
    intro i hiW
    have hne : M.branch.getD i [] ≠ [] := by
      intro hnil
      rcases (hMod.2.2.2.1 i (hW_lt i hiW)).nonempty with ⟨⟨v, hv⟩⟩
      change v ∈ M.branch.getD i [] at hv; rw [hnil] at hv; exact List.not_mem_nil hv
    cases hl : M.branch.getD i [] with
    | nil => exact absurd hl hne
    | cons a t => simp
  have hrep_inj : ∀ i₁ ∈ W, ∀ i₂ ∈ W,
      (M.branch.getD i₁ []).headD 0 = (M.branch.getD i₂ []).headD 0 → i₁ = i₂ := by
    intro i₁ h1 i₂ h2 heq
    by_contra hne
    exact Set.disjoint_left.mp (hMod.2.2.2.2.1 i₁ (hW_lt i₁ h1) i₂ (hW_lt i₂ h2) hne)
      (List.mem_toFinset.mp (hrep_mem i₁ h1)) (heq ▸ List.mem_toFinset.mp (hrep_mem i₂ h2))
  -- No non-final vertex of `P` belongs to any branch `i ∈ W`.
  have hnotB : ∀ v ∈ P.verts.dropLast, ∀ i ∈ W, v ∉ (M.branch.getD i []).toFinset := by
    intro v hv i hiW hvB
    have hv_mem : v ∈ P.verts := List.mem_of_mem_dropLast hv
    have hv_nelast : v ≠ P.last := by
      rcases P with ⟨vs, es⟩
      rcases hP.1 with ⟨hne, hnd, _, _, _⟩
      have hsplit : vs = vs.dropLast ++ [vs.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hlast_eq : (Path.mk vs es).last = vs.getLast hne := by
        rw [Flow.path_last_eq_getElem hne, List.getLast_eq_getElem]
      rw [hlast_eq]
      intro heq
      rw [hsplit] at hnd
      exact (List.nodup_append.mp hnd).2.2 v hv _ (List.mem_singleton_self _) heq
    have hv_notZ : v ∉ branchRepSet M W := fun hZ => hv_nelast (hP.2.2.2.2 v hv_mem hZ)
    have hv_notX : v ∉ X := fun hX => Finset.disjoint_left.mp (hW_disjX i hiW) hvB hX
    have hv_nefirst : v ≠ P.first := fun h => hv_notX (h ▸ hP.2.1)
    -- Since `v ∈ P.verts` and `v ≠ P.first`, some edge of `P` in `contractOnBranches G M W` hits `v`.
    obtain ⟨idx, hidx, hveq⟩ := List.getElem_of_mem hv_mem
    have hidx_pos : 0 < idx := by
      by_contra h0; have : idx = 0 := by wr_omega
      subst this
      exact hv_nefirst (by rw [Flow.path_first_eq_getElem hP.1.1, hveq])
    have he_lt : idx - 1 < P.edges.length := by have := hP.1.2.2.1; wr_omega
    obtain ⟨hm, _, hjoin⟩ := hP.1.2.2.2.2 ⟨idx - 1, he_lt⟩
    have hmG : P.edges[idx - 1]'he_lt < G.m := by simpa [contractOnBranches, redirectGraph, Graph.m] using hm
    have hedge_eq : (contractOnBranches G M W).edge ⟨P.edges[idx - 1]'he_lt, hm⟩ =
        (branchContractMap M W (G.edge ⟨P.edges[idx - 1]'he_lt, hmG⟩).1,
         branchContractMap M W (G.edge ⟨P.edges[idx - 1]'he_lt, hmG⟩).2) := by
      simp [contractOnBranches, redirectGraph, Graph.edge]
      exact ⟨rfl, rfl⟩
    change Joins ((contractOnBranches G M W).edge ⟨P.edges[idx - 1]'he_lt, hm⟩)
      (P.verts.getD (idx - 1) 0) (P.verts.getD ((idx - 1) + 1) 0) at hjoin
    rw [hedge_eq] at hjoin
    have hv_get : P.verts.getD ((idx - 1) + 1) 0 = v := by
      rw [Nat.sub_add_cancel hidx_pos, List.getD_eq_getElem _ _ hidx, hveq]
    rw [hv_get] at hjoin
    have hφ_ne : ∀ u, branchContractMap M W u ≠ v := by
      intro u heq
      unfold branchContractMap at heq
      cases hf : W.find? (fun j => decide (u ∈ M.branch.getD j [])) with
      | none =>
        rw [hf] at heq; subst heq
        exact absurd (decide_eq_true (List.mem_toFinset.mp hvB)) (List.find?_eq_none.mp hf i hiW)
      | some j =>
        rw [hf] at heq
        have hjW := List.mem_of_find?_eq_some hf
        exact hv_notZ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hjW, heq⟩))
    rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hφ_ne _ h2
    · exact hφ_ne _ h1
  have hdisj_drop : Disjoint P.verts.dropLast.toFinset (M.branch.getD i₀ []).toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hnotB v (List.mem_toFinset.mp hv1) i₀ hi₀ hv2
  refine ⟨hdisj_drop, ?_⟩
  -- Helper to recover original `G`-endpoints from `contractOnBranches` edges.
  have hφ_eq_of_notB : ∀ u z, branchContractMap M W u = z →
      (∀ i ∈ W, z ∉ (M.branch.getD i []).toFinset) → u = z := by
    intro u z heq hnb
    unfold branchContractMap at heq
    cases hf : W.find? (fun i => decide (u ∈ M.branch.getD i [])) with
    | none => rw [hf] at heq; exact heq
    | some i =>
      rw [hf] at heq
      have hiW := List.mem_of_find?_eq_some hf
      exact absurd (heq ▸ hrep_mem i hiW) (hnb i hiW)
  have hφ_in_i₀ : ∀ u, branchContractMap M W u = (M.branch.getD i₀ []).headD 0 →
      u ∈ (M.branch.getD i₀ []).toFinset := by
    intro u heq
    unfold branchContractMap at heq
    cases hf : W.find? (fun i => decide (u ∈ M.branch.getD i [])) with
    | none =>
      rw [hf] at heq; subst heq
      exact absurd (decide_eq_true (List.mem_toFinset.mp (hrep_mem i₀ hi₀)))
        (List.find?_eq_none.mp hf i₀ hi₀)
    | some i =>
      rw [hf] at heq
      have hiW := List.mem_of_find?_eq_some hf
      have hiu : u ∈ M.branch.getD i [] := of_decide_eq_true (by simpa using List.find?_some hf)
      have hii : i = i₀ := hrep_inj i hiW i₀ hi₀ heq
      exact hii ▸ List.mem_toFinset.mpr hiu
  -- Induct on `(P.verts, P.edges)`.
  have hgo : ∀ (vs es : List ℕ),
      vs ≠ [] → vs.Nodup → es.length + 1 = vs.length →
      (∀ v ∈ vs, v < G.n) →
      (∀ v ∈ vs.dropLast, ∀ i ∈ W, v ∉ (M.branch.getD i []).toFinset) →
      vs.getLastD 0 = (M.branch.getD i₀ []).headD 0 →
      (∀ r : Fin es.length, ∃ hm : es[r] < (contractOnBranches G M W).m,
        Joins ((contractOnBranches G M W).edge ⟨es[r], hm⟩) (vs.getD r 0) (vs.getD (r + 1) 0)) →
      IsBranchTree G (vs.dropLast.toFinset ∪ (M.branch.getD i₀ []).toFinset) (es ++ te) := by
    intro vs
    induction vs with
    | nil => intro _ hne; exact absurd rfl hne
    | cons a rest ih =>
      intro es _ hnd hlen hlt hnb hlst hedges
      cases rest with
      | nil =>
        have hes0 : es = [] := by simpa using hlen
        subst hes0
        simpa using hte
      | cons b tail =>
        cases es with
        | nil => simp at hlen
        | cons e es' =>
          have hnd_cons := List.nodup_cons.mp hnd
          have ha_drop : a ∈ (a :: b :: tail).dropLast := by simp
          have ha_nb : ∀ i ∈ W, a ∉ (M.branch.getD i []).toFinset := hnb a ha_drop
          have hrest_nb : ∀ v ∈ (b :: tail).dropLast, ∀ i ∈ W, v ∉ (M.branch.getD i []).toFinset :=
            fun v hv => hnb v (by simp [hv])
          have hrest_lst : (b :: tail).getLastD 0 = (M.branch.getD i₀ []).headD 0 := by
            simpa using hlst
          have hrest_edges : ∀ r : Fin es'.length, ∃ hm : es'[r] < (contractOnBranches G M W).m,
              Joins ((contractOnBranches G M W).edge ⟨es'[r], hm⟩)
                ((b :: tail).getD r 0) ((b :: tail).getD (r + 1) 0) := by
            intro ⟨r, hr⟩
            obtain ⟨hm, hj⟩ := hedges ⟨r + 1, by simp [hr]⟩
            exact ⟨hm, by simpa using hj⟩
          have hT_rest : IsBranchTree G ((b :: tail).dropLast.toFinset ∪ (M.branch.getD i₀ []).toFinset)
              (es' ++ te) :=
            ih es' (List.cons_ne_nil _ _) hnd_cons.2 (by simp at hlen ⊢; wr_omega)
              (fun v hv => hlt v (List.mem_cons_of_mem _ hv)) hrest_nb hrest_lst hrest_edges
          -- Edge `e` joins `a` to some vertex in `(b :: tail).dropLast.toFinset ∪ B_{i₀}`.
          obtain ⟨hm0, hjoin0⟩ := hedges ⟨0, by simp⟩
          have hm0' : e < (contractOnBranches G M W).m := hm0
          have hmG0 : e < G.m := by simpa [contractOnBranches, redirectGraph, Graph.m] using hm0'
          have hedge_eq0 : (contractOnBranches G M W).edge ⟨e, hm0'⟩ =
              (branchContractMap M W (G.edge ⟨e, hmG0⟩).1,
               branchContractMap M W (G.edge ⟨e, hmG0⟩).2) := by
            simp [contractOnBranches, redirectGraph, Graph.edge]
            exact ⟨rfl, rfl⟩
          change Joins ((contractOnBranches G M W).edge ⟨e, hm0'⟩) a b at hjoin0
          rw [hedge_eq0] at hjoin0
          have ha_disj : Disjoint ({a} : Finset ℕ)
              ((b :: tail).dropLast.toFinset ∪ (M.branch.getD i₀ []).toFinset) := by
            rw [Finset.disjoint_singleton_left, Finset.mem_union, not_or]
            exact ⟨fun hm => hnd_cons.1 (List.mem_of_mem_dropLast (List.mem_toFinset.mp hm)),
              ha_nb i₀ hi₀⟩
          have hunion_eq : ({a} : Finset ℕ) ∪ ((b :: tail).dropLast.toFinset ∪ (M.branch.getD i₀ []).toFinset) =
              (a :: b :: tail).dropLast.toFinset ∪ (M.branch.getD i₀ []).toFinset := by
            ext v; simp [Finset.mem_union, List.mem_toFinset]
          have hconn_e : ∃ w ∈ (b :: tail).dropLast.toFinset ∪ (M.branch.getD i₀ []).toFinset,
              Joins (G.edge ⟨e, hmG0⟩) a w := by
            cases tail with
            | nil =>
              have hbeq : b = (M.branch.getD i₀ []).headD 0 := by simpa using hrest_lst
              rw [hbeq] at hjoin0
              rcases hjoin0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have he1 := hφ_eq_of_notB _ a h1 ha_nb
                have he2 := hφ_in_i₀ _ h2
                exact ⟨(G.edge ⟨e, hmG0⟩).2, Finset.mem_union_right _ he2, Or.inl ⟨he1, rfl⟩⟩
              · have he1 := hφ_in_i₀ _ h1
                have he2 := hφ_eq_of_notB _ a h2 ha_nb
                exact ⟨(G.edge ⟨e, hmG0⟩).1, Finset.mem_union_right _ he1, Or.inr ⟨rfl, he2⟩⟩
            | cons c cs =>
              have hb_drop : b ∈ (b :: c :: cs).dropLast := by simp
              have hb_nb := hrest_nb b hb_drop
              rcases hjoin0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have he1 := hφ_eq_of_notB _ a h1 ha_nb
                have he2 := hφ_eq_of_notB _ b h2 hb_nb
                exact ⟨b, Finset.mem_union_left _ (List.mem_toFinset.mpr hb_drop), Or.inl ⟨he1, he2⟩⟩
              · have he1 := hφ_eq_of_notB _ b h1 hb_nb
                have he2 := hφ_eq_of_notB _ a h2 ha_nb
                exact ⟨b, Finset.mem_union_left _ (List.mem_toFinset.mpr hb_drop), Or.inr ⟨he1, he2⟩⟩
          obtain ⟨w, hw, hjoinG⟩ := hconn_e
          have hmerged := (isBranchTree_singleton (hlt a (List.mem_cons_self ..))).union_of_edge
            hT_rest ha_disj (Finset.mem_singleton_self a) hw (j := ⟨e, hmG0⟩) hjoinG
          simpa [hunion_eq] using hmerged
  exact hgo P.verts P.edges hP.1.1 hP.1.2.1 hP.1.2.2.1
    (fun v hv => Finset.mem_range.mp (hP.1.2.2.2.1 v hv)) hnotB hlast
    (fun r => let ⟨hm, _, hj⟩ := hP.1.2.2.2.2 r; ⟨hm, hj⟩)

/-! ## Section 5: Output encoding and Word-RAM specification for `[KPS, Lemma 8.1]` -/

/-- Flat encoding of one `RowTreeModel G R` (for `R = spec.toRow names`):
`encLists brVerts ++ encLists brTrees ++ encList joinEdges`, where `brVerts[u]` is a nodup list
of vertices of branch `u`, `brTrees[u]` is its spanning tree edge list (`IsBranchTree`), and
`joinEdges[j]` is an original joining edge of `G` for `spec.rEdges[j]`. -/
theorem RowSpec.toRow_n {k δ : ℕ} (spec : RowSpec k δ) {X : Finset ℕ}
    (names : Fin k → ℕ) (hbij : ∀ i, names i ∈ X) (hinj : Function.Injective names) :
    (spec.toRow names hbij hinj).n = spec.rN := rfl

def IsEncodedRowTreeModel (G : Graph) {k δ : ℕ} (spec : RowSpec k δ)
    {X : Finset ℕ} (names : Fin k → ℕ) (hbij : ∀ i, names i ∈ X) (hinj : Function.Injective names)
    (words : List ℕ) : Prop :=
  ∃ (M : RowTreeModel G (spec.toRow names hbij hinj)) (brVerts : List (List ℕ)) (jEdges : List ℕ),
    brVerts.length = spec.rN ∧
    (∀ u : Fin (spec.toRow names hbij hinj).n,
      (brVerts.getD u.1 []).Nodup ∧ (brVerts.getD u.1 []).toFinset = M.branch u) ∧
    jEdges.length = spec.rEdges.length ∧
    (∀ idx : Fin spec.rEdges.length,
      let e := spec.rEdges[idx]
      ∃ hm : jEdges.getD idx.1 0 < G.m,
        ∃ a ∈ M.branch ⟨e.1, (RowSpec.toRow_n spec names hbij hinj).symm ▸
          Nat.lt_trans (spec.rEdges_lt e (List.getElem_mem idx.2)).1
            (spec.rEdges_lt e (List.getElem_mem idx.2)).2⟩,
        ∃ b ∈ M.branch ⟨e.2, (RowSpec.toRow_n spec names hbij hinj).symm ▸
          (spec.rEdges_lt e (List.getElem_mem idx.2)).2⟩,
          Joins (G.edge ⟨jEdges.getD idx.1 0, hm⟩) a b) ∧
    words = encLists brVerts ++ encLists (List.ofFn M.treeEdges) ++ encList jEdges

/-- `out` is a valid full generic-folio output for `(G, X, δ)`: there is an ordering
`names : Fin X.card → ℕ` of `X` and for every canonical row `spec ∈ allCanonicalRowSpecs X.card δ`
an explicit encoded `RowTreeModel` (with original spanning branch trees and joining edges) whose
word lists concatenate to `out` (hence covering every row on `X` of detail `≤ δ` up to `RowIso`). -/
def IsGenericFolioOutput (G : Graph) (X : Finset ℕ) (δ : ℕ) (out : List ℕ) : Prop :=
  ∃ (names : Fin X.card → ℕ) (hbij : ∀ i, names i ∈ X) (hinj : Function.Injective names)
    (chunks : List (List ℕ)),
    chunks.length = (allCanonicalRowSpecs X.card δ).length ∧
    (∀ i : Fin (allCanonicalRowSpecs X.card δ).length,
      IsEncodedRowTreeModel G ((allCanonicalRowSpecs X.card δ)[i]) names hbij hinj
        (chunks.getD i.1 [])) ∧
    out = chunks.flatten

/-- Upper bound on the output word length of one canonical row model. -/
def oneRowOutCap (k δ n : ℕ) : ℕ :=
  2 * n + 4 * (k + δ) + (k + δ) * (k + δ) + 10

/-- Upper bound on the total output word length for all canonical rows of detail `≤ δ`. -/
def genericFolioOutCap (k δ n : ℕ) : ℕ :=
  (allCanonicalRowSpecs k δ).length * oneRowOutCap k δ n + 1

/-- Flat-array input layout for a `K_h`-model `M`:
- `brOff` (`h + 1` offsets of `M.branch`),
- `brVerts` (`M.branch.flatten`),
- `clEdges` (`M.edge`). -/
def minorModelAssn (brOff brVerts clEdges : ℕ) (h : ℕ) (M : MinorModel) : Assn :=
  Assn.list brOff (offsets h fun i => M.branch.getD i []) *
  Assn.list brVerts (targets h fun i => M.branch.getD i []) *
  Assn.list clEdges M.edge

/-- Named input for the `[KPS, Lemma 8.1]` Word-RAM procedure (`k` and `δ` passed at run time). -/
structure GenericFolioInput where
  k : ℕ
  δ : ℕ
  G : Graph
  X : List ℕ
  h : ℕ
  M : MinorModel
  r : ℕ

/-- Word-RAM specification for `[KPS, Lemma 8.1]` at machine word size `w` with computable
linear-time/space factor `C : ℕ × ℕ → ℕ` (used as `C (k, δ) * (G.size + 1)`).

The parameters `(k, δ)` are passed at run time. Given valid `G`, duplicate-free `X` of length `k`,
a `K_h`-minor model `M` in `G` with `3 * k + δ ≤ h` and no separation of order `< k` separating
`X` from a branch of `M` (`IsWellLinkedClique G X.toFinset h M`), and a bump-allocator heap
pointer `hp`, the entry procedure writes a 2-word header `(outPtr, out.length)` at `hp, hp + 1`,
writes a valid `IsGenericFolioOutput G X.toFinset δ out` at `outPtr` inside `[hp + 2, v)`,
preserves `Assn.free v r`, and returns `v ≤ hp + C (k, δ) * (G.size + 1)`. -/
def genericFolioSpec (w : ℕ) (C : ℕ × ℕ → ℕ) : Spec GenericFolioInput where
  pre := fun inp args =>
    let bud := C (inp.k, inp.δ) * (inp.G.size + 1)
    ⨆ (gAddr : ℕ) (xAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ) (hp : ℕ),
    ⌜args = [inp.k, inp.δ, gAddr, xAddr, brOff, brVerts, clEdges, inp.h, hp] ∧
      inp.G.IsValid ∧ inp.X.length = inp.k ∧ inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
      3 * inp.k + inp.δ ≤ inp.h ∧ IsWellLinkedClique inp.G inp.X.toFinset inp.h inp.M ∧
      (∀ i < inp.h, (inp.M.branch.getD i []).Nodup) ∧
      gAddr + inp.G.encode.length < 2 ^ w ∧
      xAddr + inp.X.length < 2 ^ w ∧
      brOff + (inp.h + 1) < 2 ^ w ∧
      brVerts + inp.G.n + 1 < 2 ^ w ∧
      clEdges + inp.M.edge.length < 2 ^ w ∧
      hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list gAddr inp.G.encode *
    Assn.list xAddr inp.X *
    minorModelAssn brOff brVerts clEdges inp.h inp.M *
    Assn.free hp (bud + inp.r) * $ (bud : ℤ)
  post := fun inp args v =>
    let bud := C (inp.k, inp.δ) * (inp.G.size + 1)
    ⨆ (gAddr : ℕ) (xAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ) (hp : ℕ)
      (outPtr : ℕ) (out : List ℕ),
    ⌜args = [inp.k, inp.δ, gAddr, xAddr, brOff, brVerts, clEdges, inp.h, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + bud ∧
      IsGenericFolioOutput inp.G inp.X.toFinset inp.δ out⌝ *
    Assn.list gAddr inp.G.encode *
    Assn.list xAddr inp.X *
    minorModelAssn brOff brVerts clEdges inp.h inp.M *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v inp.r

end

end MinorDecomp
