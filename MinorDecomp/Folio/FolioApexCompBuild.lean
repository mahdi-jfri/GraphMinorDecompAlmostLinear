/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Wram.Incidence
public import MinorDecomp.Wram.SimpleShadow
public import MinorDecomp.Folio.FolioApexExitMath
public import WordRAM.Module
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Global Preprocessing and Per-Component Subgraph Builder for the apex-or-folio step of Lemma 14.1

This file implements and verifies the linear-time graph preprocessing and per-component induced
subgraph construction of **the apex-or-folio step of Lemma 14.1**:

1. **`folioApexPrepGlobal` (Global preprocessing in `O(G.n + G.m + |X| + 1)` time and words):**
   - Computes the simple shadow `G_simp` (`simpleShadow`) and its incidence arrays `(oSG, nbSG)`.
   - Marks `X` in `inX_G[0 .. G.n - 1]` and its inverse index table `xIdx[0 .. G.n - 1]`.
   - Scans `G_simp.edges` once to extract all edges inside `X` into `xEdges` (`mX ≤ min (|X|^2) G.m`).
   - Partitions `V(G) \ X` into its connected components `C_0, …, C_{r-1}` via a single `O(G.n + G.m)`
     BFS sweep (`compOff`, `compVerts`), certifying `FolioApexGlobalData G X`.
2. **`folioApexBuildCompGraph` (Per-component induced subgraph builder in
   `O(|X| + |C_i| + mX + ∑_{v ∈ C_i} deg(v))`):**
   - Builds the simple induced subgraph `H_i ≅ G_simp[X ∪ C_i]` with vertex `idx < a` representing
     `X[idx]` and vertex `a + j` representing `C_i[j]` (using a single reusable `locId[0 .. G.n - 1]`
     array and never scanning full `X`-adjacencies inside the component loop).
   - Allocates `H_i.encode` sized to `mCap = mX + ∑_{v ∈ C_i} deg_{G_simp}(v)` so total space and
     total time summed across all `r` components stay strictly linear `O((|X|^2 + 1) * (G.n + G.m))`.
   - Certifies `H_i.IsSimple`, `H_i.m ≤ G.m`, and `FolioApexCompEmbed G X ctx origV_i` after
     `folioApexPrepareSweep`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram
open MinorDecomp.FolioApexOrder MinorDecomp.FolioApexSweep MinorDecomp.FolioApexExit

@[expose] public section

namespace FolioApexCompBuild

/-! ## Section 1: Pure combinatorial definitions and global/component properties -/

/-- Sum of `G_simp`-degrees of vertices in a list `C`. -/
def compDegSum (G_simp : Graph) (C : List ℕ) : ℕ :=
  (C.map fun v => (incNbrList G_simp v).length).sum

/-- Global preprocessed data for `(G, X)`: simple shadow `G_simp`, membership/index arrays for `X`,
oriented simple edge list `xEdges` inside `X`, and connected-component partition `comps` of `G - X`. -/
structure FolioApexGlobalData (G : Graph) (X : List ℕ) where
  G_simp : Graph
  inX_G : List ℕ
  xIdx : List ℕ
  xEdges : List (ℕ × ℕ)
  comps : List (List ℕ)
  hValid : G.IsValid
  hX_nd : X.Nodup
  hX_lt : ∀ x ∈ X, x < G.n
  hSimp_n : G_simp.n = G.n
  hSimp_simple : G_simp.IsSimple
  hSimp_adj : G_simp.adj = G.adj
  hSimp_m : G_simp.m ≤ G.m
  hinX_len : inX_G.length = G.n
  hinX_iff : ∀ v < G.n, inX_G.getD v 0 = if v ∈ X then 1 else 0
  hxIdx_len : xIdx.length = G.n
  hxIdx_at : ∀ i < X.length, xIdx.getD (X.getD i 0) 0 = i
  hxEdges_ok : ∀ e ∈ xEdges, e.1 < X.length ∧ e.2 < X.length ∧ e.1 < e.2
  hxEdges_sym2_nd : (xEdges.map fun e => s(e.1, e.2)).Nodup
  hxEdges_adj : ∀ i < X.length, ∀ j < X.length, i ≠ j →
    (G.adj.Adj (X.getD i 0) (X.getD j 0) ↔ ∃ e ∈ xEdges, Joins e i j)
  hxEdges_le_m : xEdges.length ≤ G_simp.m
  hxEdges_le_aa : xEdges.length ≤ X.length * X.length
  hComps_r : comps.length ≤ G.n
  hComps_nonempty : ∀ i < comps.length, 0 < (comps.getD i []).length
  hComps_nd : ∀ i < comps.length, (comps.getD i []).Nodup
  hComps_mem : ∀ i < comps.length, ∀ v ∈ comps.getD i [], v < G.n ∧ v ∉ X
  hComps_disj : ∀ i < comps.length, ∀ j < comps.length, i ≠ j →
    Disjoint (comps.getD i []).toFinset (comps.getD j []).toFinset
  hComps_cover : ∀ v < G.n, v ∉ X → ∃ i < comps.length, v ∈ comps.getD i []
  hComps_closed : ∀ i < comps.length, ∀ u ∈ comps.getD i [], ∀ v < G.n, v ∉ X →
    G.adj.Adj u v → v ∈ comps.getD i []
  hComps_conn : ∀ i < comps.length, G.IsConnectedSet ((comps.getD i []).toFinset : Set ℕ)

/-- Flat list of all vertices across `comps`. -/
def compVertsList (comps : List (List ℕ)) : List ℕ := comps.flatten

/-- Offset table `0, |C_0|, |C_0| + |C_1|, …` of `comps` (length `comps.length + 1`). -/
def compOffList (comps : List (List ℕ)) : List ℕ :=
  offsets comps.length (fun i => comps.getD i [])

lemma compOffList_length (comps : List (List ℕ)) :
    (compOffList comps).length = comps.length + 1 :=
  length_offsets comps.length _

lemma compOffList_getD {comps : List (List ℕ)} {i : ℕ} (hi : i ≤ comps.length) :
    (compOffList comps).getD i 0 = start (fun k => comps.getD k []) i :=
  offsets_getD _ hi

lemma compVertsList_eq_targets (comps : List (List ℕ)) :
    compVertsList comps = targets comps.length (fun i => comps.getD i []) := by
  unfold compVertsList targets
  suffices h : ∀ k ≤ comps.length, (comps.take k).flatten =
      (List.range k).flatMap (fun i => comps.getD i []) by
    simpa [List.take_length] using h comps.length le_rfl
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [List.take_succ_eq_append_getElem (by wr_omega), List.flatten_append, List.flatten_singleton,
      List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by wr_omega),
      List.getD_eq_getElem _ _ (by wr_omega)]

lemma compVertsList_length (comps : List (List ℕ)) :
    (compVertsList comps).length = start (fun i => comps.getD i []) comps.length := by
  rw [compVertsList_eq_targets, length_targets]

lemma compVertsList_getD {comps : List (List ℕ)} {i j : ℕ}
    (hi : i < comps.length) (hj : j < (comps.getD i []).length) :
    (compVertsList comps).getD (start (fun k => comps.getD k []) i + j) 0 =
      (comps.getD i []).getD j 0 := by
  rw [compVertsList_eq_targets]
  exact targets_getD hi hj

lemma FolioApexGlobalData.flatten_nodup {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X) :
    (compVertsList gd.comps).Nodup := by
  rw [compVertsList_eq_targets]
  have h : ∀ k ≤ gd.comps.length, ((List.range k).flatMap fun i => gd.comps.getD i []).Nodup := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
      refine ⟨ih (by wr_omega), gd.hComps_nd k (by wr_omega), ?_⟩
      intro a ha b hb hab; subst hab
      simp only [List.mem_flatMap, List.mem_range] at ha
      obtain ⟨i, hi, hai⟩ := ha
      exact Finset.disjoint_left.mp (gd.hComps_disj i (by wr_omega) k (by wr_omega) (by wr_omega))
        (List.mem_toFinset.mpr hai) (List.mem_toFinset.mpr hb)
  exact h gd.comps.length le_rfl

lemma FolioApexGlobalData.flatten_lt {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X) :
    ∀ v ∈ compVertsList gd.comps, v < G.n := by
  intro v hv
  rw [compVertsList_eq_targets] at hv
  simp only [targets, List.mem_flatMap, List.mem_range] at hv
  obtain ⟨i, hi, hvi⟩ := hv
  exact (gd.hComps_mem i hi v hvi).1

lemma FolioApexGlobalData.sum_comp_len_le {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X) :
    (compVertsList gd.comps).length ≤ G.n :=
  length_le_of_nodup gd.flatten_nodup gd.flatten_lt

private lemma sum_map_le_sum_range_of_nodup {f : ℕ → ℕ} {n : ℕ} {L : List ℕ}
    (hnd : L.Nodup) (hlt : ∀ v ∈ L, v < n) :
    (L.map f).sum ≤ ((List.range n).map f).sum := by
  have h1 : (L.map f).sum = ∑ v ∈ L.toFinset, f v := by
    induction L with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simp [hnd.1]), ih hnd.2 (fun v hv => hlt v (List.mem_cons_of_mem a hv))]
  have h2 : ∀ m, ((List.range m).map f).sum = ∑ v ∈ Finset.range m, f v := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        Finset.sum_range_succ, ih]
  rw [h1, h2 n]
  exact Finset.sum_le_sum_of_subset fun v hv => Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))

private lemma sum_range_incNbrList (H : Graph) (hH : H.IsValid) :
    ((List.range H.n).map fun v => (incNbrList H v).length).sum = 2 * H.m := by
  have hstart : ∀ k, ((List.range k).map fun v => (incNbrList H v).length).sum =
      start (incNbrList H) k := by
    intro k
    induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        ih, start_succ]
  rw [hstart H.n, start_incNbrList_eq hH]; wr_omega

lemma FolioApexGlobalData.sum_compDegSum_le {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X) :
    ((List.range gd.comps.length).map fun i => compDegSum gd.G_simp (gd.comps.getD i [])).sum ≤
      2 * gd.G_simp.m := by
  have hflat : ((List.range gd.comps.length).map fun i =>
        compDegSum gd.G_simp (gd.comps.getD i [])).sum =
      ((compVertsList gd.comps).map fun v => (incNbrList gd.G_simp v).length).sum := by
    rw [compVertsList_eq_targets]
    unfold targets compDegSum
    have h : ∀ k, ((List.range k).map fun i =>
          ((gd.comps.getD i []).map fun v => (incNbrList gd.G_simp v).length).sum).sum =
        (((List.range k).flatMap fun i => gd.comps.getD i []).map fun v =>
          (incNbrList gd.G_simp v).length).sum := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          List.flatMap_append, List.flatMap_singleton, List.map_append, List.sum_append, ih]
    exact h gd.comps.length
  rw [hflat, ← sum_range_incNbrList gd.G_simp gd.hSimp_simple.1, gd.hSimp_n]
  exact sum_map_le_sum_range_of_nodup gd.flatten_nodup gd.flatten_lt

/-! ### Pure `inX` / `xIdx` / `xEdges` / component-graph constructors -/

/-- Set `inX[X[k]] := 1` for `k < t`. -/
def mkInXArr (n : ℕ) (X : List ℕ) (t : ℕ) : List ℕ :=
  (List.range t).foldl (fun acc k => acc.set (X.getD k 0) 1) (List.replicate n 0)

/-- Set `xIdx[X[k]] := k` for `k < t`. -/
def mkXIdxArr (n : ℕ) (X : List ℕ) (t : ℕ) : List ℕ :=
  (List.range t).foldl (fun acc k => acc.set (X.getD k 0) k) (List.replicate n 0)

lemma mkInXArr_length (n : ℕ) (X : List ℕ) (t : ℕ) : (mkInXArr n X t).length = n := by
  unfold mkInXArr
  induction t with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_set, ih]

lemma mkXIdxArr_length (n : ℕ) (X : List ℕ) (t : ℕ) : (mkXIdxArr n X t).length = n := by
  unfold mkXIdxArr
  induction t with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_set, ih]

lemma mkInXArr_succ (n : ℕ) (X : List ℕ) (t : ℕ) :
    mkInXArr n X (t + 1) = (mkInXArr n X t).set (X.getD t 0) 1 := by
  unfold mkInXArr; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma mkXIdxArr_succ (n : ℕ) (X : List ℕ) (t : ℕ) :
    mkXIdxArr n X (t + 1) = (mkXIdxArr n X t).set (X.getD t 0) t := by
  unfold mkXIdxArr; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma mkInXArr_getD {n : ℕ} {X : List ℕ} (hX_lt : ∀ x ∈ X, x < n) {t : ℕ} (ht : t ≤ X.length)
    {v : ℕ} (hv : v < n) :
    (mkInXArr n X t).getD v 0 = if v ∈ X.take t then 1 else 0 := by
  induction t with
  | zero =>
    simp only [mkInXArr, List.range_zero, List.foldl_nil, List.take_zero, List.not_mem_nil, ↓reduceIte]
    rw [List.getD_eq_getElem _ 0 (by simp [hv]), List.getElem_replicate]
  | succ k ih =>
    rw [mkInXArr_succ]
    have hk_lt : k < X.length := by wr_omega
    have hXk : X.getD k 0 = X[k]'hk_lt := List.getD_eq_getElem _ 0 hk_lt
    have hXk_n : X.getD k 0 < (mkInXArr n X k).length := by
      rw [mkInXArr_length, hXk]; exact hX_lt _ (List.getElem_mem hk_lt)
    have hmem_iff : ∀ u, u ∈ X.take (k + 1) ↔ u ∈ X.take k ∨ u = X[k]'hk_lt := fun u => by
      rw [List.take_succ_eq_append_getElem hk_lt]; simp only [List.mem_append, List.mem_singleton]
    by_cases hveq : v = X[k]'hk_lt
    · subst hveq
      rw [← hXk, getD_set_self hXk_n, hXk, ite_eq_left ((hmem_iff _).mpr (Or.inr rfl))]
    · rw [getD_set_ne (by wr_omega : v ≠ X.getD k 0), ih (by wr_omega)]
      exact if_congr (by rw [hmem_iff]; exact ⟨Or.inl, fun h => h.resolve_right hveq⟩) rfl rfl

lemma mkXIdxArr_getD {n : ℕ} {X : List ℕ} (hX_nd : X.Nodup) (hX_lt : ∀ x ∈ X, x < n)
    {t : ℕ} (ht : t ≤ X.length) {i : ℕ} (hi : i < t) :
    (mkXIdxArr n X t).getD (X.getD i 0) 0 = i := by
  induction t with
  | zero => wr_omega
  | succ k ih =>
    rw [mkXIdxArr_succ]
    have hk_lt : k < X.length := by wr_omega
    have hXk_n : X.getD k 0 < (mkXIdxArr n X k).length := by
      rw [mkXIdxArr_length, List.getD_eq_getElem _ 0 hk_lt]; exact hX_lt _ (List.getElem_mem hk_lt)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
    · have hne : X.getD i 0 ≠ X.getD k 0 := by
        rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 hk_lt]
        intro hEq; exact absurd ((List.Nodup.getElem_inj_iff hX_nd).mp hEq) (by wr_omega)
      rw [getD_set_ne hne]
      exact ih (by wr_omega) hik
    · exact getD_set_self hXk_n

/-- Extract oriented edges inside `X` (in `0 .. |X| - 1` indices) from `G_simp.edges`. -/
def extractXEdgeStep (inX_G xIdx : List ℕ) (e : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if inX_G.getD e.1 0 = 1 ∧ inX_G.getD e.2 0 = 1 then
    let iu := xIdx.getD e.1 0
    let iv := xIdx.getD e.2 0
    some (if iu < iv then (iu, iv) else (iv, iu))
  else none

def extractXEdgesList (G_simp : Graph) (inX_G xIdx : List ℕ) : List (ℕ × ℕ) :=
  G_simp.edges.filterMap (extractXEdgeStep inX_G xIdx)

private lemma xEdges_properties {G G_simp : Graph} {X inX_G xIdx : List ℕ}
    (hX_nd : X.Nodup) (hX_lt : ∀ x ∈ X, x < G.n)
    (hSn : G_simp.n = G.n) (hSs : G_simp.IsSimple) (hSadj : G_simp.adj = G.adj)
    (hinX : ∀ v < G.n, inX_G.getD v 0 = if v ∈ X then 1 else 0)
    (hxIdx : ∀ i < X.length, xIdx.getD (X.getD i 0) 0 = i) :
    let xe := extractXEdgesList G_simp inX_G xIdx
    (∀ e ∈ xe, e.1 < X.length ∧ e.2 < X.length ∧ e.1 < e.2) ∧
    (xe.map fun e => s(e.1, e.2)).Nodup ∧
    (∀ i < X.length, ∀ j < X.length, i ≠ j →
      (G.adj.Adj (X.getD i 0) (X.getD j 0) ↔ ∃ e ∈ xe, Joins e i j)) ∧
    xe.length ≤ G_simp.m ∧
    xe.length ≤ X.length * X.length := by
  intro xe
  have hX_inv : ∀ v ∈ X, xIdx.getD v 0 < X.length ∧ X.getD (xIdx.getD v 0) 0 = v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hgi : X.getD i 0 = X[i]'hi := List.getD_eq_getElem _ 0 hi
    have hx := hxIdx i hi
    rw [hgi] at hx
    exact ⟨by wr_omega, by rw [hx, hgi]⟩
  have hok : ∀ e ∈ xe, e.1 < X.length ∧ e.2 < X.length ∧ e.1 < e.2 := by
    intro e he
    simp only [xe, extractXEdgesList, List.mem_filterMap] at he
    obtain ⟨ed, hed, hstep⟩ := he
    unfold extractXEdgeStep at hstep
    split_ifs at hstep with h1
    simp only [Option.some.injEq] at hstep; subst hstep
    have h1lt : ed.1 < G.n := hSn ▸ (hSs.1 ed hed).1
    have h2lt : ed.2 < G.n := hSn ▸ (hSs.1 ed hed).2
    have hm1 : ed.1 ∈ X := by have := hinX ed.1 h1lt; rw [h1.1] at this; split_ifs at this <;> simp_all
    have hm2 : ed.2 ∈ X := by have := hinX ed.2 h2lt; rw [h1.2] at this; split_ifs at this <;> simp_all
    by_cases h2 : xIdx.getD ed.1 0 < xIdx.getD ed.2 0
    · rw [ite_eq_left h2]; exact ⟨(hX_inv _ hm1).1, (hX_inv _ hm2).1, h2⟩
    · rw [ite_eq_right h2]
      have hne_ed : ed.1 ≠ ed.2 := hSs.2.1 ed hed
      have hne_idx : xIdx.getD ed.1 0 ≠ xIdx.getD ed.2 0 := by
        intro hEq
        have := (hX_inv _ hm1).2.symm.trans ((congrArg (fun k => X.getD k 0) hEq).trans (hX_inv _ hm2).2)
        exact hne_ed this
      exact ⟨(hX_inv _ hm2).1, (hX_inv _ hm1).1, by wr_omega⟩
  have hnd_sym : (xe.map fun e => s(e.1, e.2)).Nodup := by
    have hmap : ∀ (es : List (ℕ × ℕ)),
        (∀ ed ∈ es, ed.1 < G.n ∧ ed.2 < G.n ∧ ed.1 ≠ ed.2) →
        (es.map fun ed => s(ed.1, ed.2)).Nodup →
        ((es.filterMap (extractXEdgeStep inX_G xIdx)).map fun e => s(e.1, e.2)).Nodup := by
      intro es
      induction es with
      | nil => intro _ _; simp
      | cons ed tl ih =>
        intro hval hnd
        simp only [List.map_cons, List.nodup_cons] at hnd
        have htl := ih (fun e he => hval e (List.mem_cons_of_mem _ he)) hnd.2
        simp only [List.filterMap_cons]
        cases hst : extractXEdgeStep inX_G xIdx ed with
        | none => exact htl
        | some e =>
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, htl⟩
          intro hmem
          simp only [List.mem_map, List.mem_filterMap] at hmem
          obtain ⟨e', ⟨ed', hed', hst'⟩, hsym⟩ := hmem
          have hs_eq : ∀ {a b : ℕ × ℕ}, a.1 < G.n → a.2 < G.n →
              extractXEdgeStep inX_G xIdx a = some b →
              s(X.getD b.1 0, X.getD b.2 0) = s(a.1, a.2) := by
            intro a b ha1 ha2 hs
            unfold extractXEdgeStep at hs
            split_ifs at hs with h1
            simp only [Option.some.injEq] at hs; subst hs
            have hm1 : a.1 ∈ X := by have := hinX a.1 ha1; rw [h1.1] at this; split_ifs at this <;> simp_all
            have hm2 : a.2 ∈ X := by have := hinX a.2 ha2; rw [h1.2] at this; split_ifs at this <;> simp_all
            by_cases h2 : xIdx.getD a.1 0 < xIdx.getD a.2 0
            · rw [ite_eq_left h2, (hX_inv _ hm1).2, (hX_inv _ hm2).2]
            · rw [ite_eq_right h2, (hX_inv _ hm2).2, (hX_inv _ hm1).2, Sym2.eq_swap]
          have h1 := hs_eq (hval ed (List.mem_cons_self ..)).1 (hval ed (List.mem_cons_self ..)).2.1 hst
          have h2 := hs_eq (hval ed' (List.mem_cons_of_mem _ hed')).1 (hval ed' (List.mem_cons_of_mem _ hed')).2.1 hst'
          have h3 : s(X.getD e'.1 0, X.getD e'.2 0) = s(X.getD e.1 0, X.getD e.2 0) := by
            rw [Sym2.eq_iff] at hsym ⊢
            rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl ⟨by rw [ha], by rw [hb]⟩
            · exact Or.inr ⟨by rw [ha], by rw [hb]⟩
          have h4 : s(ed.1, ed.2) = s(ed'.1, ed'.2) := h1.symm.trans (h3.symm.trans h2)
          exact hnd.1 (List.mem_map.mpr ⟨ed', hed', h4.symm⟩)
    exact hmap G_simp.edges (fun ed hed => ⟨hSn ▸ (hSs.1 ed hed).1, hSn ▸ (hSs.1 ed hed).2, hSs.2.1 ed hed⟩) hSs.2.2
  have hadj : ∀ i < X.length, ∀ j < X.length, i ≠ j →
      (G.adj.Adj (X.getD i 0) (X.getD j 0) ↔ ∃ e ∈ xe, Joins e i j) := by
    intro i hi j hj hij
    rw [← hSadj]
    constructor
    · rintro ⟨_, ed, hed, hJ⟩
      have hmi : X.getD i 0 ∈ X := by rw [List.getD_eq_getElem _ 0 hi]; exact List.getElem_mem hi
      have hmj : X.getD j 0 ∈ X := by rw [List.getD_eq_getElem _ 0 hj]; exact List.getElem_mem hj
      have h1lt : ed.1 < G.n := hSn ▸ (hSs.1 ed hed).1
      have h2lt : ed.2 < G.n := hSn ▸ (hSs.1 ed hed).2
      have hstep_some : ∃ e, extractXEdgeStep inX_G xIdx ed = some e ∧ Joins e i j := by
        rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hf1 : inX_G.getD ed.1 0 = 1 := by rw [hinX ed.1 h1lt, h1, ite_eq_left hmi]
          have hf2 : inX_G.getD ed.2 0 = 1 := by rw [hinX ed.2 h2lt, h2, ite_eq_left hmj]
          have hstep_val : extractXEdgeStep inX_G xIdx ed = some (if i < j then (i, j) else (j, i)) := by
            unfold extractXEdgeStep
            rw [ite_eq_left ⟨hf1, hf2⟩, h1, h2, hxIdx i hi, hxIdx j hj]
          by_cases hlt : i < j
          · exact ⟨(i, j), by rw [hstep_val, ite_eq_left hlt], Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨(j, i), by rw [hstep_val, ite_eq_right hlt], Or.inr ⟨rfl, rfl⟩⟩
        · have hf1 : inX_G.getD ed.1 0 = 1 := by rw [hinX ed.1 h1lt, h1, ite_eq_left hmj]
          have hf2 : inX_G.getD ed.2 0 = 1 := by rw [hinX ed.2 h2lt, h2, ite_eq_left hmi]
          have hstep_val : extractXEdgeStep inX_G xIdx ed = some (if j < i then (j, i) else (i, j)) := by
            unfold extractXEdgeStep
            rw [ite_eq_left ⟨hf1, hf2⟩, h1, h2, hxIdx i hi, hxIdx j hj]
          by_cases hlt : j < i
          · exact ⟨(j, i), by rw [hstep_val, ite_eq_left hlt], Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨(i, j), by rw [hstep_val, ite_eq_right hlt], Or.inl ⟨rfl, rfl⟩⟩
      obtain ⟨e, he, hJe⟩ := hstep_some
      exact ⟨e, List.mem_filterMap.mpr ⟨ed, hed, he⟩, hJe⟩
    · rintro ⟨e, he, hJe⟩
      simp only [xe, extractXEdgesList, List.mem_filterMap] at he
      obtain ⟨ed, hed, hst⟩ := he
      have h1lt : ed.1 < G.n := hSn ▸ (hSs.1 ed hed).1
      have h2lt : ed.2 < G.n := hSn ▸ (hSs.1 ed hed).2
      have hneX : X.getD i 0 ≠ X.getD j 0 := by
        rw [List.getD_eq_getElem _ 0 hi, List.getD_eq_getElem _ 0 hj]
        intro hEq; exact hij ((List.Nodup.getElem_inj_iff hX_nd).mp hEq)
      unfold extractXEdgeStep at hst
      split_ifs at hst with h1
      simp only [Option.some.injEq] at hst; subst hst
      have hm1 : ed.1 ∈ X := by have := hinX ed.1 h1lt; rw [h1.1] at this; split_ifs at this <;> simp_all
      have hm2 : ed.2 ∈ X := by have := hinX ed.2 h2lt; rw [h1.2] at this; split_ifs at this <;> simp_all
      refine ⟨hneX, ed, hed, ?_⟩
      by_cases h2 : xIdx.getD ed.1 0 < xIdx.getD ed.2 0
      · rw [ite_eq_left h2] at hJe
        rcases hJe with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> dsimp only at ha hb
        · exact Or.inl ⟨by rw [← (hX_inv _ hm1).2, ha], by rw [← (hX_inv _ hm2).2, hb]⟩
        · exact Or.inr ⟨by rw [← (hX_inv _ hm1).2, ha], by rw [← (hX_inv _ hm2).2, hb]⟩
      · rw [ite_eq_right h2] at hJe
        rcases hJe with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> dsimp only at ha hb
        · exact Or.inr ⟨by rw [← (hX_inv _ hm1).2, hb], by rw [← (hX_inv _ hm2).2, ha]⟩
        · exact Or.inl ⟨by rw [← (hX_inv _ hm1).2, hb], by rw [← (hX_inv _ hm2).2, ha]⟩
  have hle_m : xe.length ≤ G_simp.m := List.length_filterMap_le _ _
  have hle_aa : xe.length ≤ X.length * X.length := by
    let code (e : ℕ × ℕ) : ℕ := e.1 * X.length + e.2
    have hnd_c : (xe.map code).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hEq
      have ha : a.1 < xe.length := by simpa using a.2
      have hb : b.1 < xe.length := by simpa using b.2
      simp only [List.getElem_map, code] at hEq
      have oka := hok _ (List.getElem_mem ha)
      have okb := hok _ (List.getElem_mem hb)
      have he1 : (xe[a.1]'ha).1 = (xe[b.1]'hb).1 := by wr_nlinarith
      have he2 : (xe[a.1]'ha).2 = (xe[b.1]'hb).2 := by wr_nlinarith
      have hsym : (xe.map fun e => s(e.1, e.2))[a.1]'(by simp [ha]) =
          (xe.map fun e => s(e.1, e.2))[b.1]'(by simp [hb]) := by
        simp only [List.getElem_map, he1, he2]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_sym).mp hsym)
    have hlt_c : ∀ z ∈ xe.map code, z < X.length * X.length := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
      have oke := hok e he
      dsimp only [code]
      have h1 : e.1 + 1 ≤ X.length := oke.1
      have h2 : (e.1 + 1) * X.length ≤ X.length * X.length := Nat.mul_le_mul_right _ h1
      wr_nlinarith
    have := length_le_of_nodup hnd_c hlt_c
    simpa using this
  exact ⟨hok, hnd_sym, hadj, hle_m, hle_aa⟩

/-! ### Pure per-component induced subgraph `folioApexCompGraph` and `FolioApexCompEmbed` -/

/-- Local vertex index assignment `locId[C_i[j]] := a + j` starting from an arbitrary length-`n` array. -/
def setLocIds (a : ℕ) (C : List ℕ) (loc0 : List ℕ) (t : ℕ) : List ℕ :=
  (List.range t).foldl (fun acc j => acc.set (C.getD j 0) (a + j)) loc0

lemma setLocIds_length (a : ℕ) (C loc0 : List ℕ) (t : ℕ) :
    (setLocIds a C loc0 t).length = loc0.length := by
  unfold setLocIds
  induction t with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_set, ih]

lemma setLocIds_succ (a : ℕ) (C loc0 : List ℕ) (t : ℕ) :
    setLocIds a C loc0 (t + 1) = (setLocIds a C loc0 t).set (C.getD t 0) (a + t) := by
  unfold setLocIds; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma setLocIds_getD {a n : ℕ} {C loc0 : List ℕ} (hloc : loc0.length = n)
    (hC_nd : C.Nodup) (hC_lt : ∀ v ∈ C, v < n) {t : ℕ} (ht : t ≤ C.length)
    {j : ℕ} (hj : j < t) :
    (setLocIds a C loc0 t).getD (C.getD j 0) 0 = a + j := by
  induction t with
  | zero => wr_omega
  | succ k ih =>
    rw [setLocIds_succ]
    have hk_lt : k < C.length := by wr_omega
    have hCk_n : C.getD k 0 < (setLocIds a C loc0 k).length := by
      rw [setLocIds_length, hloc, List.getD_eq_getElem _ 0 hk_lt]; exact hC_lt _ (List.getElem_mem hk_lt)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
    · have hne : C.getD j 0 ≠ C.getD k 0 := by
        rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 hk_lt]
        intro hEq; exact absurd ((List.Nodup.getElem_inj_iff hC_nd).mp hEq) (by wr_omega)
      rw [getD_set_ne hne]
      exact ih (by wr_omega) hjk
    · exact getD_set_self hCk_n

/-- Edges emitted when scanning vertex `v = C[j]` (with local ID `lv = a + j`). -/
def compVertEdgeStep (inX_G xIdx locId : List ℕ) (v lv w : ℕ) : Option (ℕ × ℕ) :=
  if inX_G.getD w 0 = 1 then some (lv, xIdx.getD w 0)
  else if v < w then some (lv, locId.getD w 0)
  else none

def compVertEdges (G_simp : Graph) (inX_G xIdx locId : List ℕ) (v lv : ℕ) : List (ℕ × ℕ) :=
  (incNbrList G_simp v).filterMap (compVertEdgeStep inX_G xIdx locId v lv)

lemma compVertEdges_length_le (G_simp : Graph) (inX_G xIdx locId : List ℕ) (v lv : ℕ) :
    (compVertEdges G_simp inX_G xIdx locId v lv).length ≤ (incNbrList G_simp v).length :=
  List.length_filterMap_le _ _

/-- Canonical local induced subgraph `H_i` on `X ∪ C_i` (`n_i = |X| + |C_i|`). -/
def folioApexCompEdges (G_simp : Graph) (a : ℕ) (inX_G xIdx locId : List ℕ)
    (xEdges : List (ℕ × ℕ)) (C : List ℕ) : List (ℕ × ℕ) :=
  xEdges ++ (List.range C.length).flatMap fun j =>
    compVertEdges G_simp inX_G xIdx locId (C.getD j 0) (a + j)

def folioApexCompGraph (G_simp : Graph) (a : ℕ) (inX_G xIdx locId : List ℕ)
    (xEdges : List (ℕ × ℕ)) (C : List ℕ) : Graph :=
  ⟨a + C.length, folioApexCompEdges G_simp a inX_G xIdx locId xEdges C⟩

lemma folioApexCompEdges_length_le (G_simp : Graph) (a : ℕ) (inX_G xIdx locId : List ℕ)
    (xEdges : List (ℕ × ℕ)) (C : List ℕ) :
    (folioApexCompEdges G_simp a inX_G xIdx locId xEdges C).length ≤
      xEdges.length + compDegSum G_simp C := by
  unfold folioApexCompEdges compDegSum
  rw [List.length_append]
  apply Nat.add_le_add_left
  have h : ∀ k ≤ C.length,
      ((List.range k).flatMap fun j =>
        compVertEdges G_simp inX_G xIdx locId (C.getD j 0) (a + j)).length ≤
      ((C.take k).map fun v => (incNbrList G_simp v).length).sum := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        List.take_succ_eq_append_getElem (by wr_omega), List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, List.getD_eq_getElem _ 0 (by wr_omega)]
      exact Nat.add_le_add (ih (by wr_omega)) (compVertEdges_length_le ..)
  simpa [List.take_length] using h C.length le_rfl

/-- All structural properties of the built component graph `H_i` (simplicity, exact edge-count
bound `H_i.m ≤ G.m`, and exact isomorphism with `G[X ∪ C_i]`). -/
theorem folioApexCompGraph_props {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X)
    {i : ℕ} (hi : i < gd.comps.length) {loc0 : List ℕ} (hloc0 : loc0.length = G.n) :
    let C := gd.comps.getD i []
    let loc := setLocIds X.length C loc0 C.length
    let H := folioApexCompGraph gd.G_simp X.length gd.inX_G gd.xIdx loc gd.xEdges C
    let origV := X ++ C
    H.IsSimple ∧
    H.m ≤ gd.xEdges.length + compDegSum gd.G_simp C ∧
    H.m ≤ G.m ∧
    origV.length = H.n ∧
    origV.Nodup ∧
    (∀ q < H.n, origV.getD q 0 < G.n) ∧
    (∀ q < H.n, origV.getD q 0 ∈ X ↔ q < X.length) ∧
    (∀ x ∈ X, ∃ q < H.n, origV.getD q 0 = x) ∧
    (∀ q₁ < H.n, ∀ q₂ < H.n, H.adj.Adj q₁ q₂ ↔ G.adj.Adj (origV.getD q₁ 0) (origV.getD q₂ 0)) := by
  intro C loc H origV
  have hC_nd : C.Nodup := gd.hComps_nd i hi
  have hC_lt : ∀ v ∈ C, v < G.n := fun v hv => (gd.hComps_mem i hi v hv).1
  have hC_notX : ∀ v ∈ C, v ∉ X := fun v hv => (gd.hComps_mem i hi v hv).2
  have hloc_at : ∀ j < C.length, loc.getD (C.getD j 0) 0 = X.length + j := fun j hj =>
    setLocIds_getD hloc0 hC_nd hC_lt le_rfl hj
  have hC_inv : ∀ v ∈ C, X.length ≤ loc.getD v 0 ∧ loc.getD v 0 < X.length + C.length ∧
      origV.getD (loc.getD v 0) 0 = v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hgj : C.getD j 0 = C[j]'hj := List.getD_eq_getElem _ 0 hj
    have hl := hloc_at j hj
    rw [hgj] at hl
    refine ⟨by wr_omega, by wr_omega, ?_⟩
    rw [hl, List.getD_append_right _ _ _ _ (by wr_omega), Nat.add_sub_cancel_left, hgj]
  have hX_inv : ∀ v ∈ X, gd.xIdx.getD v 0 < X.length ∧ origV.getD (gd.xIdx.getD v 0) 0 = v := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hgk : X.getD k 0 = X[k]'hk := List.getD_eq_getElem _ 0 hk
    have hx := gd.hxIdx_at k hk
    rw [hgk] at hx
    refine ⟨by wr_omega, ?_⟩
    rw [hx, List.getD_append _ _ _ _ hk, hgk]
  have horig_len : origV.length = H.n := by simp [origV, H, folioApexCompGraph]
  have horig_nd : origV.Nodup := by
    rw [List.nodup_append]
    refine ⟨gd.hX_nd, hC_nd, fun a ha b hb hab => hC_notX b hb (hab ▸ ha)⟩
  have horig_lt : ∀ q < H.n, origV.getD q 0 < G.n := by
    intro q hq
    have hq' : q < origV.length := horig_len ▸ hq
    rw [List.getD_eq_getElem _ 0 hq']
    rcases List.mem_append.mp (List.getElem_mem hq') with h | h
    · exact gd.hX_lt _ h
    · exact hC_lt _ h
  have horig_X : ∀ q < H.n, origV.getD q 0 ∈ X ↔ q < X.length := by
    intro q hq
    by_cases hqa : q < X.length
    · rw [List.getD_append _ _ _ _ hqa, List.getD_eq_getElem _ 0 hqa]
      exact ⟨fun _ => hqa, fun _ => List.getElem_mem hqa⟩
    · have hqC : q - X.length < C.length := by change q < X.length + C.length at hq; wr_omega
      rw [List.getD_append_right _ _ _ _ (by wr_omega), List.getD_eq_getElem _ 0 hqC]
      exact ⟨fun hm => absurd hm (hC_notX _ (List.getElem_mem hqC)), fun h => by wr_omega⟩
  have horig_X_surj : ∀ x ∈ X, ∃ q < H.n, origV.getD q 0 = x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨k, by change k < X.length + C.length; wr_omega,
      by rw [List.getD_append _ _ _ _ hk, List.getD_eq_getElem _ 0 hk]⟩
  -- Every edge in `H.edges` is valid, non-loop, and maps under `origV` to a `G_simp`-edge.
  have hEdge_prop : ∀ e ∈ H.edges, e.1 < H.n ∧ e.2 < H.n ∧ e.1 ≠ e.2 ∧
      G.adj.Adj (origV.getD e.1 0) (origV.getD e.2 0) := by
    intro e he
    simp only [H, folioApexCompGraph, folioApexCompEdges, List.mem_append, List.mem_flatMap, List.mem_range] at he
    rcases he with heX | ⟨j, hj, heC⟩
    · have oke := gd.hxEdges_ok e heX
      have h1 : e.1 < H.n := by change e.1 < X.length + C.length; wr_omega
      have h2 : e.2 < H.n := by change e.2 < X.length + C.length; wr_omega
      have hadj := (gd.hxEdges_adj e.1 oke.1 e.2 oke.2.1 (by wr_omega)).mpr ⟨e, heX, Or.inl ⟨rfl, rfl⟩⟩
      rw [List.getD_append _ _ _ _ oke.1, List.getD_append _ _ _ _ oke.2.1]
      exact ⟨h1, h2, by wr_omega, hadj⟩
    · simp only [compVertEdges, List.mem_filterMap] at heC
      obtain ⟨w, hw, hst⟩ := heC
      have hv_mem : C.getD j 0 ∈ C := by rw [List.getD_eq_getElem _ 0 hj]; exact List.getElem_mem hj
      have hw_lt : w < G.n := gd.hSimp_n ▸ incNbrList_lt gd.hSimp_simple.1 hw
      have hvw_ne : C.getD j 0 ≠ w := by
        obtain ⟨ed, hed, hJ⟩ := mem_incNbrList_iff.mp hw
        have hne := gd.hSimp_simple.2.1 ed hed
        rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> wr_omega
      have hvw_adj : G.adj.Adj (C.getD j 0) w := by
        rw [← gd.hSimp_adj]; exact adj_iff_mem_incNbrList.mpr ⟨hvw_ne, hw⟩
      unfold compVertEdgeStep at hst
      split_ifs at hst with h1 h2
      · simp only [Option.some.injEq] at hst; subst hst
        have hwX : w ∈ X := by have := gd.hinX_iff w hw_lt; rw [h1] at this; split_ifs at this <;> simp_all
        have hxi := hX_inv w hwX
        refine ⟨by change X.length + j < X.length + C.length; wr_omega,
          by change gd.xIdx.getD w 0 < X.length + C.length; wr_omega, by wr_omega, ?_⟩
        rw [List.getD_append_right _ _ _ _ (by wr_omega), Nat.add_sub_cancel_left, hxi.2]
        exact hvw_adj
      · simp only [Option.some.injEq] at hst; subst hst
        have hw_notX : w ∉ X := by
          intro hm; have := gd.hinX_iff w hw_lt; rw [if_pos hm] at this; wr_omega
        have hwC : w ∈ C := gd.hComps_closed i hi _ hv_mem w hw_lt hw_notX hvw_adj
        have hli := hC_inv w hwC
        have hne_loc : X.length + j ≠ loc.getD w 0 := by
          intro hEq
          have h1 := hli.2.2; rw [← hEq, List.getD_append_right _ _ _ _ (by wr_omega), Nat.add_sub_cancel_left] at h1
          wr_omega
        refine ⟨by change X.length + j < X.length + C.length; wr_omega,
          by change loc.getD w 0 < X.length + C.length; wr_omega, hne_loc, ?_⟩
        rw [List.getD_append_right _ _ _ _ (by wr_omega), Nat.add_sub_cancel_left, hli.2.2]
        exact hvw_adj
  -- Unordered-pair nodup of `H.edges`:
  have hSym2_nd : (H.edges.map fun e => s(e.1, e.2)).Nodup := by
    change ((gd.xEdges ++ (List.range C.length).flatMap fun j =>
      compVertEdges gd.G_simp gd.inX_G gd.xIdx loc (C.getD j 0) (X.length + j)).map fun e => s(e.1, e.2)).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨gd.hxEdges_sym2_nd, ?_, ?_⟩
    · have hflat : ∀ k ≤ C.length,
          (((List.range k).flatMap fun j =>
            compVertEdges gd.G_simp gd.inX_G gd.xIdx loc (C.getD j 0) (X.length + j)).map
            fun e => s(e.1, e.2)).Nodup := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append, List.nodup_append]
          have hnd_nbr := incNbrList_nodup_of_isSimple gd.hSimp_simple (C.getD k 0)
          have hcur_nd : ((compVertEdges gd.G_simp gd.inX_G gd.xIdx loc (C.getD k 0) (X.length + k)).map
              fun e => s(e.1, e.2)).Nodup := by
            have hfm : ∀ (ws : List ℕ), ws.Nodup → (∀ w ∈ ws, w ∈ incNbrList gd.G_simp (C.getD k 0)) →
                ((ws.filterMap (compVertEdgeStep gd.inX_G gd.xIdx loc (C.getD k 0) (X.length + k))).map
                  fun e => s(e.1, e.2)).Nodup := by
              intro ws
              induction ws with
              | nil => intro _ _; simp
              | cons w tl ihw =>
                intro hndw hsubw
                rw [List.nodup_cons] at hndw
                have htl := ihw hndw.2 (fun z hz => hsubw z (List.mem_cons_of_mem _ hz))
                simp only [List.filterMap_cons]
                cases hst : compVertEdgeStep gd.inX_G gd.xIdx loc (C.getD k 0) (X.length + k) w with
                | none => exact htl
                | some e =>
                  simp only [List.map_cons, List.nodup_cons]
                  refine ⟨?_, htl⟩
                  intro hm
                  simp only [List.mem_map, List.mem_filterMap] at hm
                  obtain ⟨e', ⟨w', hw', hst'⟩, hsym⟩ := hm
                  have hrec : ∀ {z : ℕ} {ez : ℕ × ℕ}, z ∈ incNbrList gd.G_simp (C.getD k 0) →
                      compVertEdgeStep gd.inX_G gd.xIdx loc (C.getD k 0) (X.length + k) z = some ez →
                      ez.1 = X.length + k ∧ origV.getD ez.2 0 = z := by
                    intro z ez hz hs
                    have hz_lt : z < G.n := gd.hSimp_n ▸ incNbrList_lt gd.hSimp_simple.1 hz
                    unfold compVertEdgeStep at hs
                    split_ifs at hs with h1 h2
                    · simp only [Option.some.injEq] at hs; subst hs
                      have hzX : z ∈ X := by have := gd.hinX_iff z hz_lt; rw [h1] at this; split_ifs at this <;> simp_all
                      exact ⟨rfl, (hX_inv z hzX).2⟩
                    · simp only [Option.some.injEq] at hs; subst hs
                      have hz_notX : z ∉ X := by intro hm; have := gd.hinX_iff z hz_lt; rw [if_pos hm] at this; wr_omega
                      have hvk_mem : C.getD k 0 ∈ C := by rw [List.getD_eq_getElem _ 0 (by wr_omega)]; exact List.getElem_mem _
                      have hz_adj : G.adj.Adj (C.getD k 0) z := by
                        rw [← gd.hSimp_adj]; exact adj_iff_mem_incNbrList.mpr ⟨by wr_omega, hz⟩
                      have hzC : z ∈ C := gd.hComps_closed i hi _ hvk_mem z hz_lt hz_notX hz_adj
                      exact ⟨rfl, (hC_inv z hzC).2.2⟩
                  obtain ⟨h1a, h1b⟩ := hrec (hsubw w (List.mem_cons_self ..)) hst
                  obtain ⟨h2a, h2b⟩ := hrec (hsubw w' (List.mem_cons_of_mem _ hw')) hst'
                  rw [Sym2.eq_iff] at hsym
                  rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · have hww : w = w' := by rw [← h1b, ← h2b, hb]
                    exact hndw.1 (hww ▸ hw')
                  · have hww : origV.getD (X.length + k) 0 = w := by rw [← h1b, ← ha, h2a]
                    rw [List.getD_append_right _ _ _ _ (by wr_omega), Nat.add_sub_cancel_left] at hww
                    obtain ⟨ed, hed, hJ⟩ := mem_incNbrList_iff.mp (hsubw w (List.mem_cons_self ..))
                    have hne := gd.hSimp_simple.2.1 ed hed
                    rcases hJ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> wr_omega
            exact hfm _ hnd_nbr fun _ hw => hw
          refine ⟨ih (by wr_omega), hcur_nd, ?_⟩
          intro x hx y hy hxy; subst hxy
          simp only [List.mem_map, List.mem_flatMap, List.mem_range, compVertEdges, List.mem_filterMap] at hx hy
          obtain ⟨e1, ⟨j1, hj1, w1, hw1, hst1⟩, rfl⟩ := hx
          obtain ⟨e2, ⟨w2, hw2, hst2⟩, hsym⟩ := hy
          -- Inspect endpoints of `e1` (from `j1 < k`) and `e2` (from `k`):
          have hstep_info : ∀ {j w : ℕ} {e : ℕ × ℕ}, j < C.length → w ∈ incNbrList gd.G_simp (C.getD j 0) →
              compVertEdgeStep gd.inX_G gd.xIdx loc (C.getD j 0) (X.length + j) w = some e →
              e.1 = X.length + j ∧ (e.2 < X.length ∨ (X.length ≤ e.2 ∧ C.getD j 0 < origV.getD e.2 0 ∧ origV.getD e.2 0 = w)) := by
            intro j w e hj hw hs
            have hw_lt : w < G.n := gd.hSimp_n ▸ incNbrList_lt gd.hSimp_simple.1 hw
            unfold compVertEdgeStep at hs
            split_ifs at hs with h1 h2
            · simp only [Option.some.injEq] at hs; subst hs
              have hwX : w ∈ X := by have := gd.hinX_iff w hw_lt; rw [h1] at this; split_ifs at this <;> simp_all
              exact ⟨rfl, Or.inl (hX_inv w hwX).1⟩
            · simp only [Option.some.injEq] at hs; subst hs
              have hw_notX : w ∉ X := by intro hm; have := gd.hinX_iff w hw_lt; rw [if_pos hm] at this; wr_omega
              have hv_mem : C.getD j 0 ∈ C := by rw [List.getD_eq_getElem _ 0 hj]; exact List.getElem_mem hj
              have hw_adj : G.adj.Adj (C.getD j 0) w := by
                rw [← gd.hSimp_adj]; exact adj_iff_mem_incNbrList.mpr ⟨by wr_omega, hw⟩
              have hwC : w ∈ C := gd.hComps_closed i hi _ hv_mem w hw_lt hw_notX hw_adj
              have hli := hC_inv w hwC
              exact ⟨rfl, Or.inr ⟨hli.1, by rw [hli.2.2]; exact h2, hli.2.2⟩⟩
          obtain ⟨ha1, hb1⟩ := hstep_info (by wr_omega) hw1 hst1
          obtain ⟨ha2, hb2⟩ := hstep_info (by wr_omega) hw2 hst2
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · wr_omega
          · rcases hb1 with hlt1 | ⟨_, hcmp1, _⟩
            · wr_omega
            · rcases hb2 with hlt2 | ⟨_, hcmp2, _⟩
              · wr_omega
              · have heq1 : origV.getD e1.2 0 = C.getD k 0 := by
                  rw [← h1, ha2, List.getD_append_right _ _ _ _ (by wr_omega), Nat.add_sub_cancel_left]
                have heq2 : origV.getD e2.2 0 = C.getD j1 0 := by
                  rw [h2, ha1, List.getD_append_right _ _ _ _ (by wr_omega), Nat.add_sub_cancel_left]
                wr_omega
      exact hflat C.length le_rfl
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_map, List.mem_flatMap, List.mem_range, compVertEdges, List.mem_filterMap] at hx hy
      obtain ⟨e1, he1, rfl⟩ := hx
      obtain ⟨e2, ⟨j, hj, w, hw, hst⟩, hsym⟩ := hy
      have oke1 := gd.hxEdges_ok e1 he1
      have he2_1 : e2.1 = X.length + j := by
        unfold compVertEdgeStep at hst; split_ifs at hst <;> (simp at hst; subst hst; rfl)
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> wr_omega
  have hSimple : H.IsSimple :=
    ⟨fun e he => ⟨(hEdge_prop e he).1, (hEdge_prop e he).2.1⟩,
     fun e he => (hEdge_prop e he).2.2.1,
     hSym2_nd⟩
  -- Exact adjacency equivalence:
  have horig_adj : ∀ q₁ < H.n, ∀ q₂ < H.n,
      H.adj.Adj q₁ q₂ ↔ G.adj.Adj (origV.getD q₁ 0) (origV.getD q₂ 0) := by
    intro q₁ hq₁ q₂ hq₂
    constructor
    · rintro ⟨_, e, he, hJ⟩
      have hadj := (hEdge_prop e he).2.2.2
      rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · intro hadj
      have hne : q₁ ≠ q₂ := by intro hEq; subst hEq; exact hadj.ne rfl
      refine ⟨hne, ?_⟩
      by_cases h1 : q₁ < X.length <;> by_cases h2 : q₂ < X.length
      · rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ h2] at hadj
        obtain ⟨e, he, hJe⟩ := (gd.hxEdges_adj q₁ h1 q₂ h2 hne).mp hadj
        exact ⟨e, List.mem_append_left _ he, hJe⟩
      · -- `q₁ < a`, `q₂ = a + j`
        have hj : q₂ - X.length < C.length := by change q₂ < X.length + C.length at hq₂; wr_omega
        wr_set j := q₂ - X.length
        have hq2_eq : q₂ = X.length + j := by wr_omega
        rw [List.getD_append _ _ _ _ h1, List.getD_append_right _ _ _ _ (by wr_omega)] at hadj
        have hmem_nbr : X.getD q₁ 0 ∈ incNbrList gd.G_simp (C.getD j 0) :=
          (adj_iff_mem_incNbrList.mp (gd.hSimp_adj.symm ▸ hadj.symm)).2
        have hx_in : gd.inX_G.getD (X.getD q₁ 0) 0 = 1 := by
          have hm : X.getD q₁ 0 ∈ X := by rw [List.getD_eq_getElem _ 0 h1]; exact List.getElem_mem h1
          rw [gd.hinX_iff _ (gd.hX_lt _ hm), if_pos hm]
        have hstep : compVertEdgeStep gd.inX_G gd.xIdx loc (C.getD j 0) (X.length + j) (X.getD q₁ 0) =
            some (q₂, q₁) := by
          unfold compVertEdgeStep; simp only [hx_in, ↓reduceIte, gd.hxIdx_at q₁ h1, hq2_eq]
        refine ⟨(q₂, q₁), List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_range.mpr hj, List.mem_filterMap.mpr ⟨X.getD q₁ 0, hmem_nbr, hstep⟩⟩),
          Or.inr ⟨rfl, rfl⟩⟩
      · -- `q₁ = a + j`, `q₂ < a`
        have hj : q₁ - X.length < C.length := by change q₁ < X.length + C.length at hq₁; wr_omega
        wr_set j := q₁ - X.length
        have hq1_eq : q₁ = X.length + j := by wr_omega
        rw [List.getD_append_right _ _ _ _ (by wr_omega), List.getD_append _ _ _ _ h2] at hadj
        have hmem_nbr : X.getD q₂ 0 ∈ incNbrList gd.G_simp (C.getD j 0) :=
          (adj_iff_mem_incNbrList.mp (gd.hSimp_adj.symm ▸ hadj)).2
        have hx_in : gd.inX_G.getD (X.getD q₂ 0) 0 = 1 := by
          have hm : X.getD q₂ 0 ∈ X := by rw [List.getD_eq_getElem _ 0 h2]; exact List.getElem_mem h2
          rw [gd.hinX_iff _ (gd.hX_lt _ hm), if_pos hm]
        have hstep : compVertEdgeStep gd.inX_G gd.xIdx loc (C.getD j 0) (X.length + j) (X.getD q₂ 0) =
            some (q₁, q₂) := by
          unfold compVertEdgeStep; simp only [hx_in, ↓reduceIte, gd.hxIdx_at q₂ h2, hq1_eq]
        refine ⟨(q₁, q₂), List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_range.mpr hj, List.mem_filterMap.mpr ⟨X.getD q₂ 0, hmem_nbr, hstep⟩⟩),
          Or.inl ⟨rfl, rfl⟩⟩
      · -- both in `C`
        have hj1 : q₁ - X.length < C.length := by change q₁ < X.length + C.length at hq₁; wr_omega
        have hj2 : q₂ - X.length < C.length := by change q₂ < X.length + C.length at hq₂; wr_omega
        wr_set j1 := q₁ - X.length
        wr_set j2 := q₂ - X.length
        have hq1_eq : q₁ = X.length + j1 := by wr_omega
        have hq2_eq : q₂ = X.length + j2 := by wr_omega
        rw [List.getD_append_right _ _ _ _ (by wr_omega), List.getD_append_right _ _ _ _ (by wr_omega)] at hadj
        have hv1_ne : C.getD j1 0 ≠ C.getD j2 0 := hadj.ne
        rcases Nat.lt_or_gt_of_ne hv1_ne with hlt | hgt
        · have hmem_nbr : C.getD j2 0 ∈ incNbrList gd.G_simp (C.getD j1 0) :=
            (adj_iff_mem_incNbrList.mp (gd.hSimp_adj.symm ▸ hadj)).2
          have hv2_mem : C.getD j2 0 ∈ C := by rw [List.getD_eq_getElem _ 0 hj2]; exact List.getElem_mem hj2
          have hnotX : gd.inX_G.getD (C.getD j2 0) 0 = 0 := by
            rw [gd.hinX_iff _ (hC_lt _ hv2_mem), if_neg (hC_notX _ hv2_mem)]
          have hstep : compVertEdgeStep gd.inX_G gd.xIdx loc (C.getD j1 0) (X.length + j1) (C.getD j2 0) =
              some (q₁, q₂) := by
            unfold compVertEdgeStep
            simp only [hnotX, show ¬ (0 = 1) by wr_omega, ↓reduceIte, hlt, hloc_at j2 hj2, hq1_eq, hq2_eq]
          refine ⟨(q₁, q₂), List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨j1, List.mem_range.mpr hj1, List.mem_filterMap.mpr ⟨C.getD j2 0, hmem_nbr, hstep⟩⟩),
            Or.inl ⟨rfl, rfl⟩⟩
        · have hmem_nbr : C.getD j1 0 ∈ incNbrList gd.G_simp (C.getD j2 0) :=
            (adj_iff_mem_incNbrList.mp (gd.hSimp_adj.symm ▸ hadj.symm)).2
          have hv1_mem : C.getD j1 0 ∈ C := by rw [List.getD_eq_getElem _ 0 hj1]; exact List.getElem_mem hj1
          have hnotX : gd.inX_G.getD (C.getD j1 0) 0 = 0 := by
            rw [gd.hinX_iff _ (hC_lt _ hv1_mem), if_neg (hC_notX _ hv1_mem)]
          have hstep : compVertEdgeStep gd.inX_G gd.xIdx loc (C.getD j2 0) (X.length + j2) (C.getD j1 0) =
              some (q₂, q₁) := by
            unfold compVertEdgeStep
            simp only [hnotX, show ¬ (0 = 1) by wr_omega, ↓reduceIte, hgt, hloc_at j1 hj1, hq1_eq, hq2_eq]
          refine ⟨(q₂, q₁), List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨j2, List.mem_range.mpr hj2, List.mem_filterMap.mpr ⟨C.getD j1 0, hmem_nbr, hstep⟩⟩),
            Or.inr ⟨rfl, rfl⟩⟩
  -- `H.m ≤ G.m` by injecting `H.edges` into `G_simp.edges` via `origV`
  have hm_le_G : H.m ≤ G.m := by
    let S_H : Finset (Sym2 ℕ) := (H.edges.map fun e => s(origV.getD e.1 0, origV.getD e.2 0)).toFinset
    let S_G : Finset (Sym2 ℕ) := (gd.G_simp.edges.map fun e => s(e.1, e.2)).toFinset
    have hnd_map : (H.edges.map fun e => s(origV.getD e.1 0, origV.getD e.2 0)).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hEq
      have ha : a.1 < H.edges.length := by simpa using a.2
      have hb : b.1 < H.edges.length := by simpa using b.2
      simp only [List.getElem_map] at hEq
      have ea := hEdge_prop _ (List.getElem_mem ha)
      have eb := hEdge_prop _ (List.getElem_mem hb)
      have hinj : ∀ p q, p < H.n → q < H.n → origV.getD p 0 = origV.getD q 0 → p = q := by
        intro p q hp hq heq
        rw [List.getD_eq_getElem _ 0 (horig_len.symm ▸ hp),
            List.getD_eq_getElem _ 0 (horig_len.symm ▸ hq)] at heq
        exact (List.Nodup.getElem_inj_iff horig_nd).mp heq
      rw [Sym2.eq_iff] at hEq
      have hsym : (H.edges.map fun e => s(e.1, e.2))[a.1]'(by simp [ha]) =
          (H.edges.map fun e => s(e.1, e.2))[b.1]'(by simp [hb]) := by
        simp only [List.getElem_map, Sym2.eq_iff]
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hinj _ _ ea.1 eb.1 h1, hinj _ _ ea.2.1 eb.2.1 h2⟩
        · exact Or.inr ⟨hinj _ _ ea.1 eb.2.1 h1, hinj _ _ ea.2.1 eb.1 h2⟩
      exact Fin.ext ((List.Nodup.getElem_inj_iff hSym2_nd).mp hsym)
    have hsub : S_H ⊆ S_G := by
      intro x hx
      simp only [S_H, S_G, List.mem_toFinset, List.mem_map] at hx ⊢
      obtain ⟨e, he, rfl⟩ := hx
      have hadj := (hEdge_prop e he).2.2.2
      rw [← gd.hSimp_adj] at hadj
      obtain ⟨_, ed, hed, hJ⟩ := hadj
      refine ⟨ed, hed, ?_⟩
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd_map, List.toFinset_card_of_nodup gd.hSimp_simple.2.2,
      List.length_map, List.length_map] at hcard
    exact hcard.trans gd.hSimp_m
  exact ⟨hSimple, folioApexCompEdges_length_le .., hm_le_G, horig_len, horig_nd, horig_lt, horig_X,
    horig_X_surj, horig_adj⟩

/-- Construct `FolioApexCompCtx` and `FolioApexCompEmbed` for component `i` after
`folioApexPrepareSweep` completes. -/
theorem folioApexCompCtx_of_prepare {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X)
    {i : ℕ} (hi : i < gd.comps.length) {loc0 : List ℕ} (hloc0 : loc0.length = G.n)
    {p d : ℕ} (hp : 2 ≤ p)
    {disc expPos : List ℕ}
    (hBfs : IsBfsDiscovery
      (folioApexCompGraph gd.G_simp X.length gd.inX_G gd.xIdx (setLocIds X.length (gd.comps.getD i []) loc0 (gd.comps.getD i []).length) gd.xEdges (gd.comps.getD i []))
      (inXSet (List.replicate X.length 1 ++ List.replicate (gd.comps.getD i []).length 0))
      X.length disc)
    (hExpPos : IsExpPos (X.length + (gd.comps.getD i []).length) (mkExpOrd disc) expPos) :
    let C := gd.comps.getD i []
    let loc := setLocIds X.length C loc0 C.length
    let H := folioApexCompGraph gd.G_simp X.length gd.inX_G gd.xIdx loc gd.xEdges C
    let origV := X ++ C
    let inX_i := List.replicate X.length 1 ++ List.replicate C.length 0
    let xLoc_i := List.range X.length
    ∃ ctx : FolioApexCompCtx,
      ctx.H = H ∧ ctx.inX = inX_i ∧ ctx.xLocal = xLoc_i ∧
      ctx.disc = disc ∧ ctx.expPos = expPos ∧
      ctx.p = p ∧ ctx.d = d ∧ ctx.y_seed = X.length ∧
      ctx.a = X.length ∧ ctx.c = C.length ∧
      FolioApexCompEmbed G X ctx origV ∧
      (ctx.disc.map fun v => origV.getD v 0).toFinset = C.toFinset := by
  intro C loc H origV inX_i xLoc_i
  obtain ⟨hSimple, _, _, horig_len, horig_nd, horig_lt, horig_X, horig_X_surj, horig_adj⟩ :=
    folioApexCompGraph_props gd hi hloc0
  have hinX_len : inX_i.length = H.n := by simp [inX_i, H, folioApexCompGraph]
  have hinX_get : ∀ v < H.n, inX_i.getD v 0 = if v < X.length then 1 else 0 := by
    intro v hv
    by_cases hva : v < X.length
    · rw [if_pos hva, List.getD_append _ _ _ _ (by simp [hva]),
        List.getD_eq_getElem _ 0 (by simp [hva]), List.getElem_replicate]
    · have hvC : v - X.length < C.length := by change v < X.length + C.length at hv; wr_omega
      rw [if_neg hva, List.getD_append_right _ _ _ _ (by simp; wr_omega),
        List.length_replicate, List.getD_eq_getElem _ 0 (by simp [hvC]), List.getElem_replicate]
  have hinX_set : ∀ v, v ∈ inXSet inX_i ↔ v < X.length := by
    intro v
    rw [mem_inXSet, hinX_len]
    constructor
    · rintro ⟨hv, hne⟩; rw [hinX_get v hv] at hne; split_ifs at hne with h; exact h; wr_omega
    · intro hv; have hlt : v < H.n := by change v < X.length + C.length; wr_omega
      exact ⟨hlt, by rw [hinX_get v hlt, if_pos hv]; wr_omega⟩
  -- Because `C` is connected in `G`, BFS from `X.length` covers all of `{X.length, …, X.length + C.length - 1}`.
  have hCovers : disc.toFinset = (Finset.range H.n).filter fun v => v ∉ inXSet inX_i := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range, hinX_set]
    constructor
    · intro hv
      have hm := hBfs.mem_valid v hv
      exact ⟨hm.1, fun h => hm.2 ((hinX_set v).mpr h)⟩
    · rintro ⟨hv, hnot⟩
      have hCpos : 0 < C.length := gd.hComps_nonempty i hi
      have hy_mem : X.length ∈ disc := by
        rw [← hBfs.head_eq, List.getD_eq_getElem _ 0 hBfs.nonempty]; exact List.getElem_mem _
      have hv_orig : origV.getD v 0 ∈ C.toFinset := by
        rw [List.getD_append_right _ _ _ _ (by wr_omega), List.mem_toFinset,
          List.getD_eq_getElem _ 0 (by change v < X.length + C.length at hv; wr_omega)]
        exact List.getElem_mem _
      have hy_orig : origV.getD X.length 0 ∈ C.toFinset := by
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.mem_toFinset,
          List.getD_eq_getElem _ 0 hCpos]
        exact List.getElem_mem _
      obtain ⟨w⟩ := (gd.hComps_conn i hi).preconnected ⟨origV.getD X.length 0, hy_orig⟩ ⟨origV.getD v 0, hv_orig⟩
      suffices hreach : ∀ (a b : (C.toFinset : Set ℕ)),
          (G.adj.induce (C.toFinset : Set ℕ)).Walk a b →
          ∀ (qa qb : ℕ), qa < H.n → qb < H.n → ¬ qa < X.length → ¬ qb < X.length →
          origV.getD qa 0 = a.1 → origV.getD qb 0 = b.1 → qa ∈ disc → qb ∈ disc by
        exact hreach _ _ w X.length v (by change X.length < X.length + C.length; wr_omega) hv (by wr_omega) hnot rfl rfl hy_mem
      intro a b walk
      induction walk with
      | nil =>
        intro qa qb hqa hqb _ _ heq1 heq2 hqa_d
        have hEq : qa = qb := by
          have := heq1.trans heq2.symm
          rw [List.getD_eq_getElem _ 0 (horig_len.symm ▸ hqa),
              List.getD_eq_getElem _ 0 (horig_len.symm ▸ hqb)] at this
          exact (List.Nodup.getElem_inj_iff horig_nd).mp this
        exact hEq ▸ hqa_d
      | @cons u1 u2 u3 hadj rest ih =>
        intro qa qb hqa hqb hna hnb heq1 heq2 hqa_d
        obtain ⟨j2, hj2, hu2eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp u2.2)
        wr_set q2 := X.length + j2
        have hq2_lt : q2 < H.n := by change X.length + j2 < X.length + C.length; wr_omega
        have hq2_orig : origV.getD q2 0 = u2.1 := by
          rw [List.getD_append_right _ _ _ _ (by wr_omega), Nat.add_sub_cancel_left,
            List.getD_eq_getElem _ 0 hj2, hu2eq]
        have hH_adj : H.adj.Adj qa q2 := (horig_adj qa hqa q2 hq2_lt).mpr (by rw [heq1, hq2_orig]; exact hadj)
        have hq2_d : q2 ∈ disc := hBfs.closed qa hqa_d q2 hq2_lt (fun h => by have := (hinX_set q2).mp h; wr_omega) hH_adj
        exact ih q2 qb hq2_lt hqb (by wr_omega) hnb hq2_orig heq2 hq2_d
  let ctx : FolioApexCompCtx := {
    H := H
    inX := inX_i
    xLocal := xLoc_i
    disc := disc
    expPos := expPos
    p := p
    d := d
    y_seed := X.length
    hp := hp
    hSimple := hSimple
    hInX_len := hinX_len
    hInX_bin := fun v hv => by rw [hinX_get v hv]; split_ifs <;> simp
    hXLoc_nd := List.nodup_range
    hXLoc_iff := fun v => by
      simp only [xLoc_i, List.mem_range]
      constructor
      · intro hv; have hlt : v < H.n := by change v < X.length + C.length; wr_omega
        exact ⟨hlt, by rw [hinX_get v hlt, ite_eq_left hv]⟩
      · rintro ⟨hv, h1⟩; rw [hinX_get v hv] at h1
        by_cases hlt : v < X.length
        · exact hlt
        · rw [ite_eq_right hlt] at h1; wr_omega
    hBfs := hBfs
    hExpPos := hExpPos
    hCovers := hCovers
  }
  have hc_eq : ctx.c = C.length := by
    have hcard : ctx.disc.toFinset.card = C.length := by
      rw [hCovers]
      have hbi : ((Finset.range H.n).filter fun v => v ∉ inXSet inX_i) =
          (Finset.range C.length).image (fun j => X.length + j) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hinX_set]
        constructor
        · rintro ⟨hv, hnot⟩; exact ⟨v - X.length, by change v < X.length + C.length at hv; wr_omega, by wr_omega⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨by change X.length + j < X.length + C.length; wr_omega, by wr_omega⟩
      rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => by wr_omega), Finset.card_range]
    rw [List.toFinset_card_of_nodup hBfs.nodup] at hcard; exact hcard
  have hEmb : FolioApexCompEmbed G X ctx origV := {
    hG := gd.hValid
    hX_nd := gd.hX_nd
    hX_sub := gd.hX_lt
    horig_len := horig_len
    horig_lt := horig_lt
    horig_nd := horig_nd
    horig_X := fun q hq => by rw [horig_X q hq]; exact (hinX_set q).symm
    horig_X_surj := horig_X_surj
    horig_adj := horig_adj
  }
  have hmap_C : (ctx.disc.map fun v => origV.getD v 0).toFinset = C.toFinset := by
    ext u
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvf : v ∈ ctx.disc.toFinset := List.mem_toFinset.mpr hv
      rw [hCovers, Finset.mem_filter, Finset.mem_range, hinX_set] at hvf
      have hvf1 : v < X.length + C.length := hvf.1
      rw [List.getD_append_right _ _ _ _ (by wr_omega),
        List.getD_eq_getElem _ 0 (by wr_omega)]
      exact List.getElem_mem _
    · intro hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      refine ⟨X.length + j, ?_, ?_⟩
      · have hvf : X.length + j ∈ ctx.disc.toFinset := by
          rw [hCovers, Finset.mem_filter, Finset.mem_range, hinX_set]
          exact ⟨by change X.length + j < X.length + C.length; wr_omega, by wr_omega⟩
        exact List.mem_toFinset.mp hvf
      · rw [List.getD_append_right _ _ _ _ (by wr_omega), Nat.add_sub_cancel_left,
          List.getD_eq_getElem _ 0 hj]
  exact ⟨ctx, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [ctx, FolioApexCompCtx.a, xLoc_i], hc_eq, hEmb, hmap_C⟩

/-! ## Section 2: Component-BFS pure invariants (`folioApexCompBfsRun`, `folioApexFindComps`) -/

/-- State invariant during a single component BFS started at `y` appending onto `compV` from `base`. -/
structure CompBfsRunInv (G : Graph) (X : Finset ℕ) (base y : ℕ)
    (vis compV : List ℕ) (hd : ℕ) : Prop where
  vis_len : vis.length = G.n
  compV_nd : compV.Nodup
  compV_lt : ∀ v ∈ compV, v < G.n
  base_lt : base < compV.length
  hd_ge : base ≤ hd
  hd_le : hd ≤ compV.length
  head_eq : compV.getD base 0 = y
  cur_valid : ∀ k, base ≤ k → k < compV.length → compV.getD k 0 < G.n ∧ compV.getD k 0 ∉ X
  vis_cur : ∀ k, base ≤ k → k < compV.length → vis.getD (compV.getD k 0) 0 ≠ 0
  vis_prev : ∀ v < G.n, (v ∈ X ∨ v ∈ compV.take base) → vis.getD v 0 ≠ 0
  vis_only : ∀ v < G.n, vis.getD v 0 ≠ 0 → v ∈ X ∨ v ∈ compV
  prev_closed : ∀ u ∈ compV.take base, ∀ v < G.n, v ∉ X → G.adj.Adj u v → v ∈ compV.take base
  done_closed : ∀ k, base ≤ k → k < hd → ∀ v < G.n, v ∉ X → G.adj.Adj (compV.getD k 0) v →
    v ∈ compV.drop base
  parent_earlier : ∀ k, base < k → k < compV.length →
    ∃ j, base ≤ j ∧ j < k ∧ G.adj.Adj (compV.getD j 0) (compV.getD k 0)

private lemma compBfsRun_scan_step {G : Graph} (hG : G.IsValid) {X : Finset ℕ}
    {base y hd : ℕ} {vis compV : List ℕ} (hinv : CompBfsRunInv G X base y vis compV hd)
    (hhd : hd < compV.length) {ws : List ℕ}
    (hws : ∀ w ∈ ws, w ∈ incNbrList G (compV.getD hd 0)) :
    let st := bfsScanList (vis, compV) ws
    CompBfsRunInv G X base y st.1 st.2 hd ∧
    (∃ ext : List ℕ, st.2 = compV ++ ext) ∧
    (∀ w ∈ ws, w < G.n → w ∉ X → w ∈ st.2.drop base) := by
  induction ws generalizing vis compV with
  | nil => exact ⟨hinv, ⟨[], by simp [bfsScanList]⟩, by simp⟩
  | cons w rest ih =>
    have hw_mem : w ∈ incNbrList G (compV.getD hd 0) := hws w (List.mem_cons_self ..)
    have hw_lt : w < G.n := incNbrList_lt hG hw_mem
    have hrest : ∀ z ∈ rest, z ∈ incNbrList G (compV.getD hd 0) :=
      fun z hz => hws z (List.mem_cons_of_mem _ hz)
    have hu_val := hinv.cur_valid hd hinv.hd_ge hhd
    have hbl := hinv.base_lt
    have hvl := hinv.vis_len
    have hhg := hinv.hd_ge
    have hhl := hinv.hd_le
    have hstep_inv : CompBfsRunInv G X base y (bfsRelax (vis, compV) w).1
        (bfsRelax (vis, compV) w).2 hd ∧
        (∃ ext, (bfsRelax (vis, compV) w).2 = compV ++ ext) ∧
        (w ∉ X → w ∈ (bfsRelax (vis, compV) w).2.drop base) := by
      unfold bfsRelax
      split_ifs with h0
      · dsimp only at h0 ⊢
        have hw_notX : w ∉ X := fun hm => hinv.vis_prev w hw_lt (Or.inl hm) h0
        have hw_notM : w ∉ compV := by
          intro hm
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
          by_cases hkb : k < base
          · exact hinv.vis_prev _ hw_lt (Or.inr (List.mem_iff_getElem.mpr
              ⟨k, by simp [Nat.min_eq_left (by wr_omega : base ≤ compV.length), hkb], by simp⟩)) h0
          · have hcur := hinv.vis_cur k (by wr_omega) hk
            rw [List.getD_eq_getElem _ 0 hk] at hcur
            exact hcur h0
        have hne_uw : compV.getD hd 0 ≠ w := by
          intro hEq; rw [← hEq] at hw_notM
          exact hw_notM (by rw [List.getD_eq_getElem _ 0 hhd]; exact List.getElem_mem hhd)
        have hadj_uw : G.adj.Adj (compV.getD hd 0) w := adj_iff_mem_incNbrList.mpr ⟨hne_uw, hw_mem⟩
        have htake_eq : (compV ++ [w]).take base = compV.take base :=
          List.take_append_of_le_length (by wr_omega)
        refine ⟨{
          vis_len := by simp [hinv.vis_len]
          compV_nd := by rw [List.nodup_append]; exact ⟨hinv.compV_nd, List.nodup_singleton _, fun a ha b hb hab => by simp at hb; subst hb; subst hab; exact hw_notM ha⟩
          compV_lt := fun v hv => by
            rcases List.mem_append.mp hv with h | h
            · exact hinv.compV_lt v h
            · simp at h; subst h; exact hw_lt
          base_lt := by simp; wr_omega
          hd_ge := hinv.hd_ge
          hd_le := by simp; wr_omega
          head_eq := by rw [List.getD_append _ _ _ _ hinv.base_lt]; exact hinv.head_eq
          cur_valid := fun k hkb hk => by
            simp only [List.length_append, List.length_singleton] at hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · rw [List.getD_append _ _ _ _ hlt]; exact hinv.cur_valid k hkb hlt
            · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
              exact ⟨hw_lt, hw_notX⟩
          vis_cur := fun k hkb hk => by
            simp only [List.length_append, List.length_singleton] at hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · rw [List.getD_append _ _ _ _ hlt]
              by_cases hEq : compV.getD k 0 = w
              · rw [hEq, getD_set_self (by wr_omega)]; wr_omega
              · rw [getD_set_ne hEq]; exact hinv.vis_cur k hkb hlt
            · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
                getD_set_self (by wr_omega)]; wr_omega
          vis_prev := fun v hv hvp => by
            rw [htake_eq] at hvp
            by_cases hEq : v = w
            · rw [hEq, getD_set_self (by wr_omega)]; wr_omega
            · rw [getD_set_ne hEq]; exact hinv.vis_prev v hv hvp
          vis_only := fun v hv hvis => by
            by_cases hEq : v = w
            · right; subst hEq; simp
            · rw [getD_set_ne hEq] at hvis
              rcases hinv.vis_only v hv hvis with h | h
              · exact Or.inl h
              · exact Or.inr (List.mem_append_left _ h)
          prev_closed := fun u hu v hv hvX huv => by
            rw [htake_eq] at hu ⊢; exact hinv.prev_closed u hu v hv hvX huv
          done_closed := fun k hkb hkhd v hv hvX huv => by
            rw [List.getD_append _ _ _ _ (by wr_omega)] at huv
            have hm := hinv.done_closed k hkb hkhd v hv hvX huv
            rw [List.drop_append_of_le_length (by wr_omega)]; exact List.mem_append_left _ hm
          parent_earlier := fun k hkb hk => by
            simp only [List.length_append, List.length_singleton] at hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · obtain ⟨j, hjb, hjk, hadj⟩ := hinv.parent_earlier k hkb hlt
              exact ⟨j, hjb, hjk, by rw [List.getD_append _ _ _ _ (by wr_omega), List.getD_append _ _ _ _ hlt]; exact hadj⟩
            · exact ⟨hd, hinv.hd_ge, hhd, by rw [List.getD_append _ _ _ _ hhd, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]; exact hadj_uw⟩
        }, ⟨[w], rfl⟩, fun _ => by rw [List.drop_append_of_le_length (by wr_omega)]; simp⟩
      · refine ⟨hinv, ⟨[], by simp⟩, fun hwX => ?_⟩
        rcases hinv.vis_only w hw_lt h0 with h | hm
        · exact absurd h hwX
        · have hw_not_prev : w ∉ compV.take base := by
            intro hpre
            have hne_uw : w ≠ compV.getD hd 0 := by
              intro hEq
              have hu_m : compV.getD hd 0 ∈ compV.take base := hEq ▸ hpre
              obtain ⟨k1, hk1, hk1eq⟩ := List.mem_iff_getElem.mp hu_m
              simp only [List.length_take, Nat.min_eq_left (by wr_omega : base ≤ compV.length)] at hk1
              rw [List.getElem_take] at hk1eq
              have hEq2 : compV[k1]'(by wr_omega) = compV[hd]'hhd := hk1eq.trans (List.getD_eq_getElem _ 0 hhd)
              exact absurd ((List.Nodup.getElem_inj_iff hinv.compV_nd).mp hEq2) (by wr_omega)
            have hadj_wu : G.adj.Adj w (compV.getD hd 0) :=
              (adj_iff_mem_incNbrList.mpr ⟨hne_uw.symm, hw_mem⟩).symm
            have hu_pre := hinv.prev_closed w hpre (compV.getD hd 0) hu_val.1 hu_val.2 hadj_wu
            obtain ⟨k1, hk1, hk1eq⟩ := List.mem_iff_getElem.mp hu_pre
            simp only [List.length_take, Nat.min_eq_left (by wr_omega : base ≤ compV.length)] at hk1
            rw [List.getElem_take] at hk1eq
            have hEq2 : compV[k1]'(by wr_omega) = compV[hd]'hhd := hk1eq.trans (List.getD_eq_getElem _ 0 hhd)
            exact absurd ((List.Nodup.getElem_inj_iff hinv.compV_nd).mp hEq2) (by wr_omega)
          have hsp := List.take_append_drop base compV
          rw [← hsp, List.mem_append] at hm
          exact hm.resolve_left hw_not_prev
    obtain ⟨hinv1, ⟨ext1, hext1⟩, hw1⟩ := hstep_inv
    have hhd1 : hd < (bfsRelax (vis, compV) w).2.length := by rw [hext1, List.length_append]; wr_omega
    have hu1_eq : (bfsRelax (vis, compV) w).2.getD hd 0 = compV.getD hd 0 := by
      rw [hext1, List.getD_append _ _ _ _ hhd]
    have hrest1 : ∀ z ∈ rest, z ∈ incNbrList G ((bfsRelax (vis, compV) w).2.getD hd 0) :=
      hu1_eq.symm ▸ hrest
    obtain ⟨hinv2, ⟨ext2, hext2⟩, hall2⟩ := ih hinv1 hhd1 hrest1
    have hfold : bfsScanList (vis, compV) (w :: rest) =
        bfsScanList (bfsRelax (vis, compV) w) rest := rfl
    rw [hfold]
    refine ⟨hinv2, ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩, ?_⟩
    intro z hz hz_lt hzX
    rcases List.mem_cons.mp hz with rfl | hz_r
    · have hm1 := hw1 hzX
      rw [hext2, List.drop_append_of_le_length (by rw [hext1, List.length_append]; wr_omega)]
      exact List.mem_append_left _ hm1
    · exact hall2 z hz_r hz_lt hzX

/-- Outer loop invariant of `folioApexFindComps` at vertex `s ≤ G.n`. -/
structure FindCompsInv (G : Graph) (X : List ℕ) (s : ℕ)
    (vis : List ℕ) (comps : List (List ℕ)) : Prop where
  s_le : s ≤ G.n
  vis_len : vis.length = G.n
  comps_r : comps.length ≤ G.n
  comps_nonempty : ∀ i < comps.length, 0 < (comps.getD i []).length
  comps_nd : ∀ i < comps.length, (comps.getD i []).Nodup
  comps_mem : ∀ i < comps.length, ∀ v ∈ comps.getD i [], v < G.n ∧ v ∉ X
  comps_disj : ∀ i < comps.length, ∀ j < comps.length, i ≠ j →
    Disjoint (comps.getD i []).toFinset (comps.getD j []).toFinset
  comps_closed : ∀ i < comps.length, ∀ u ∈ comps.getD i [], ∀ v < G.n, v ∉ X →
    G.adj.Adj u v → v ∈ comps.getD i []
  comps_conn : ∀ i < comps.length, G.IsConnectedSet ((comps.getD i []).toFinset : Set ℕ)
  covered : ∀ v < s, v ∉ X → ∃ i < comps.length, v ∈ comps.getD i []
  vis_iff : ∀ v < G.n, vis.getD v 0 ≠ 0 ↔ (v ∈ X ∨ v ∈ compVertsList comps)

private lemma findCompsInv_flatten_nodup {G : Graph} {X : List ℕ} {s : ℕ} {vis : List ℕ}
    {comps : List (List ℕ)} (h : FindCompsInv G X s vis comps) :
    (compVertsList comps).Nodup := by
  rw [compVertsList_eq_targets]
  have h1 : ∀ k ≤ comps.length, ((List.range k).flatMap fun i => comps.getD i []).Nodup := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
      refine ⟨ih (by wr_omega), h.comps_nd k (by wr_omega), fun a ha b hb hab => ?_⟩
      subst hab; simp only [List.mem_flatMap, List.mem_range] at ha
      obtain ⟨i, hi, hai⟩ := ha
      exact Finset.disjoint_left.mp (h.comps_disj i (by wr_omega) k (by wr_omega) (by wr_omega))
        (List.mem_toFinset.mpr hai) (List.mem_toFinset.mpr hb)
  exact h1 comps.length le_rfl

private lemma findCompsInv_flatten_len {G : Graph} {X : List ℕ} {s : ℕ} {vis : List ℕ}
    {comps : List (List ℕ)} (h : FindCompsInv G X s vis comps) :
    (compVertsList comps).length ≤ G.n := by
  refine length_le_of_nodup (findCompsInv_flatten_nodup h) fun v hv => ?_
  rw [compVertsList_eq_targets] at hv
  simp only [targets, List.mem_flatMap, List.mem_range] at hv
  obtain ⟨i, hi, hvi⟩ := hv
  exact (h.comps_mem i hi v hvi).1

private lemma findCompsInv_comps_len_le_flatten {G : Graph} {X : List ℕ} {s : ℕ} {vis : List ℕ}
    {comps : List (List ℕ)} (h : FindCompsInv G X s vis comps) :
    comps.length ≤ (compVertsList comps).length := by
  rw [compVertsList_length]
  have h1 : ∀ k ≤ comps.length, k ≤ start (fun i => comps.getD i []) k := by
    intro k; induction k with
    | zero => intro _; simp [start]
    | succ k ih =>
      intro hk; rw [start_succ]
      have := h.comps_nonempty k (by wr_omega)
      have := ih (by wr_omega); wr_omega
  exact h1 comps.length le_rfl

private lemma connected_of_parent_earlier {G : Graph} {C : List ℕ}
    (hpos : 0 < C.length) (hnd : C.Nodup)
    (hpar : ∀ k, 0 < k → k < C.length → ∃ j < k, G.adj.Adj (C.getD j 0) (C.getD k 0)) :
    G.IsConnectedSet (C.toFinset : Set ℕ) := by
  have hy : C.getD 0 0 ∈ C.toFinset := by
    rw [List.mem_toFinset, List.getD_eq_getElem _ 0 hpos]; exact List.getElem_mem hpos
  have hreach : ∀ k (hk : k < C.length),
      (G.adj.induce (C.toFinset : Set ℕ)).Reachable
        ⟨C.getD 0 0, hy⟩
        ⟨C.getD k 0, Finset.mem_coe.mpr (by rw [List.mem_toFinset, List.getD_eq_getElem _ 0 hk]; exact List.getElem_mem hk)⟩ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact SimpleGraph.Reachable.refl _
      · obtain ⟨j, hjk, hadj⟩ := hpar k hkpos hk
        exact (ih j hjk (by wr_omega)).trans (SimpleGraph.Adj.reachable hadj)
  refine { nonempty := ⟨⟨C.getD 0 0, hy⟩⟩, preconnected := fun a b => ?_ }
  obtain ⟨ka, hka, haeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp a.2)
  obtain ⟨kb, hkb, hbeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp b.2)
  have ha' : a = ⟨C.getD ka 0, Finset.mem_coe.mpr (by rw [List.mem_toFinset, List.getD_eq_getElem _ 0 hka]; exact List.getElem_mem hka)⟩ :=
    Subtype.ext (by dsimp; rw [List.getD_eq_getElem _ 0 hka, haeq])
  have hb' : b = ⟨C.getD kb 0, Finset.mem_coe.mpr (by rw [List.mem_toFinset, List.getD_eq_getElem _ 0 hkb]; exact List.getElem_mem hkb)⟩ :=
    Subtype.ext (by dsimp; rw [List.getD_eq_getElem _ 0 hkb, hbeq])
  rw [ha', hb']
  exact (hreach ka hka).symm.trans (hreach kb hkb)

/-! ## Section 3: Helper procedures, specifications, and verifications -/

private lemma edgeCells_getD_even {es : List (ℕ × ℕ)} {k : ℕ} (hk : k < es.length) :
    (edgeCells es).getD (k + k) 0 = (es.getD k (0, 0)).1 := by
  induction es generalizing k with
  | nil => simp at hk
  | cons e tl ih =>
    cases k with
    | zero => simp [edgeCells]
    | succ k =>
      have h1 : edgeCells (e :: tl) = e.1 :: e.2 :: edgeCells tl := by simp [edgeCells]
      rw [h1, show k + 1 + (k + 1) = (k + k) + 2 by wr_omega]
      exact ih (by simp at hk; wr_omega)

private lemma edgeCells_getD_odd {es : List (ℕ × ℕ)} {k : ℕ} (hk : k < es.length) :
    (edgeCells es).getD (k + k + 1) 0 = (es.getD k (0, 0)).2 := by
  induction es generalizing k with
  | nil => simp at hk
  | cons e tl ih =>
    cases k with
    | zero => simp [edgeCells]
    | succ k =>
      have h1 : edgeCells (e :: tl) = e.1 :: e.2 :: edgeCells tl := by simp [edgeCells]
      rw [h1, show k + 1 + (k + 1) + 1 = (k + k + 1) + 2 by wr_omega]
      exact ih (by simp at hk; wr_omega)

private lemma padList_set_two' {cap : ℕ} {es : List (ℕ × ℕ)} (hlt : es.length < cap) (u v : ℕ) :
    ((edgeCells es ++ List.replicate (2 * cap - 2 * es.length) 0).set (es.length + es.length) u).set
        (es.length + es.length + 1) v =
      edgeCells (es ++ [(u, v)]) ++ List.replicate (2 * cap - 2 * (es.length + 1)) 0 := by
  have hlen : (edgeCells es).length = 2 * es.length := by rw [length_edgeCells]; wr_omega
  have h1 : 2 * cap - 2 * es.length = 1 + (1 + (2 * cap - 2 * (es.length + 1))) := by wr_omega
  rw [h1, List.replicate_add, List.replicate_add, List.replicate_one]
  have ha : edgeCells es ++ ([0] ++ ([0] ++ List.replicate (2 * cap - 2 * (es.length + 1)) 0)) =
      edgeCells es ++ 0 :: 0 :: List.replicate (2 * cap - 2 * (es.length + 1)) 0 := by simp
  rw [ha, show es.length + es.length = (edgeCells es).length by wr_omega]
  conv_lhs => arg 1; rw [List.set_append, ite_eq_right (Nat.not_lt.mpr le_rfl), Nat.sub_self, List.set_cons_zero]
  have hb : edgeCells es ++ u :: 0 :: List.replicate (2 * cap - 2 * (es.length + 1)) 0 =
      (edgeCells es ++ [u]) ++ 0 :: List.replicate (2 * cap - 2 * (es.length + 1)) 0 := by simp
  rw [hb, show (edgeCells es).length + 1 = (edgeCells es ++ [u]).length by simp,
    List.set_append, ite_eq_right (Nat.not_lt.mpr le_rfl), Nat.sub_self, List.set_cons_zero]
  simp [edgeCells, List.append_assoc]

private lemma list_set_pad_one' (xs : List ℕ) (pad v : ℕ) (hpad : 0 < pad) :
    (xs ++ List.replicate pad 0).set xs.length v =
      (xs ++ [v]) ++ List.replicate (pad - 1) 0 := by
  have hp : pad = 1 + (pad - 1) := by wr_omega
  conv_lhs => rw [hp, List.replicate_add, List.replicate_one, List.singleton_append]
  simp only [List.set_append, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
  simp [List.append_assoc]

private class PullFreeCB (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) where
  perm : Hs.Perm (Assn.free a n :: Hs')

private instance (a n : ℕ) (Hs : List Assn) : PullFreeCB a n (Assn.free a n :: Hs) Hs where
  perm := List.Perm.refl _

private instance (a n : ℕ) (x : Assn) (Hs Hs' : List Assn) [h : PullFreeCB a n Hs Hs'] :
    PullFreeCB a n (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

private lemma se_pull_free_to_tank_cb {w : ℕ} {P : Program} {ns : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : PullFreeCB a n Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w P ns l (c - (n : ℤ)) (Assn.tank a (n + 0) :: Hs') s Q) :
    SE w P ns l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a (n + 0) :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Nat.add_zero, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

private lemma tank_zero_eq_one_cb {a : ℕ} : Assn.tank a 0 = 1 := by
  simp [Assn.tank, Assn.free]

private lemma block_unfold_cb (a n : ℕ) :
    Assn.block a n = ⨆ (loc0 : List ℕ), ⌜loc0.length = n⌝ * Assn.list a loc0 := rfl

private lemma simpleShadowAssn_unfold_cb (h : ℕ) (G : Graph) :
    simpleShadowAssn h G =
      ⨆ (G_simp : Graph) (origE : List ℕ),
        ⌜IsSimpleShadow G G_simp origE ∧ G_simp.m ≤ G.m⌝ *
        Assn.list h G_simp.encode *
        Assn.block (h + 1 + 1 + (G_simp.m + G_simp.m)) (G.m + G.m - (G_simp.m + G_simp.m)) *
        Assn.list (h + 1 + 1 + (G.m + G.m)) origE *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G_simp.m) (G.m - G_simp.m) *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.m) G.n := rfl

private lemma free_le_block_cb (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block (List.length_replicate ..)

/-! ### Procedure 1: `folioApexBuildInX` -/

/-- Fill `inX[X[i]] := 1` and `xIdx[X[i]] := i` for `i = 0 .. a - 1`. -/
wram_def folioApexBuildInX (xPtr, a, inXP, xIdxP) {
  for i in 0 .. a {
    v := mem[xPtr + i]
    mem[inXP + v] := 1
    mem[xIdxP + v] := i
  }
  return 0
}

def folioApexBuildInXSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, X) args => ⨆ (xPtr : ℕ) (inXP : ℕ) (xIdxP : ℕ),
    ⌜args = [xPtr, X.length, inXP, xIdxP] ∧
      10 < 2 ^ w ∧ (∀ x ∈ X, x < n) ∧
      xPtr + X.length < 2 ^ w ∧ inXP + n < 2 ^ w ∧ xIdxP + n < 2 ^ w⌝ *
    Assn.list xPtr X *
    Assn.free inXP n *
    Assn.free xIdxP n *
    $ ((50 * X.length + 30 : ℕ) : ℤ)
  post := fun (n, X) args _ => ⨆ (xPtr : ℕ) (inXP : ℕ) (xIdxP : ℕ),
    ⌜args = [xPtr, X.length, inXP, xIdxP]⌝ *
    Assn.list xPtr X *
    Assn.list inXP (mkInXArr n X X.length) *
    Assn.list xIdxP (mkXIdxArr n X X.length)

theorem folioApexBuildInX_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexBuildInX) :
    Meets w prog f (folioApexBuildInXSpec w) := by
  sep_enter ⟨n, X⟩ with h10 hX_lt hxF hinF hxiF
  have h0_in : Assn.free inXP n = Assn.list inXP (mkInXArr n X 0) := by simp [Assn.free, mkInXArr]
  have h0_xi : Assn.free xIdxP n = Assn.list xIdxP (mkXIdxArr n X 0) := by simp [Assn.free, mkXIdxArr]
  rw [h0_in, h0_xi]
  sep_for (fun i (vt : ℕ) =>
    ⟨[xPtr, X.length, inXP, xIdxP, i, vt], i ≤ X.length,
     35 * (X.length - i) + 10,
     [Assn.list xPtr X, Assn.list inXP (mkInXArr n X i), Assn.list xIdxP (mkXIdxArr n X i)]⟩)
    with vt
  · have hlin := mkInXArr_length n X i
    have hlxi := mkXIdxArr_length n X i
    have hvi : X[i]'hhi < n := hX_lt _ (List.getElem_mem hhi)
    have hget : X[i]'hhi = X.getD i 0 := (List.getD_eq_getElem _ 0 hhi).symm
    sep_step -- v := mem[xPtr + i]
    sep_step -- mem[inXP + v] := 1
    rw [hget, ← mkInXArr_succ]
    sep_step -- mem[xIdxP + v] := i
    rw [← mkXIdxArr_succ]
  · sep_run

/-! ### Procedure 2: `folioApexExtractXEdges` -/

/-- Scan `G_simp.edges` once and write oriented `X`-`X` edges into `xEdgesP`, returning `mX`. -/
wram_def folioApexExtractXEdges (gSimpPtr, inXP, xIdxP, xEdgesP) {
  mS := mem[gSimpPtr + 1]
  ePtr := gSimpPtr + 2
  cnt := 0
  for k in 0 .. mS {
    u := mem[ePtr + k + k]
    v := mem[ePtr + k + k + 1]
    fu := mem[inXP + u]
    if fu == 1 {
      fv := mem[inXP + v]
      if fv == 1 {
        iu := mem[xIdxP + u]
        iv := mem[xIdxP + v]
        if iu < iv {
          mem[xEdgesP + cnt + cnt] := iu
          mem[xEdgesP + cnt + cnt + 1] := iv
        } else {
          mem[xEdgesP + cnt + cnt] := iv
          mem[xEdgesP + cnt + cnt + 1] := iu
        }
        cnt := cnt + 1
      }
    }
    skip
  }
  return cnt
}

def folioApexExtractXEdgesSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × ℕ) where
  pre := fun (G_simp, inX_G, xIdx, capE) args =>
    ⨆ (gSimpPtr : ℕ) (inXP : ℕ) (xIdxP : ℕ) (xEdgesP : ℕ),
    ⌜args = [gSimpPtr, inXP, xIdxP, xEdgesP] ∧
      10 < 2 ^ w ∧ G_simp.IsValid ∧ inX_G.length = G_simp.n ∧ xIdx.length = G_simp.n ∧
      G_simp.m ≤ capE ∧
      gSimpPtr + G_simp.encode.length < 2 ^ w ∧
      inXP + G_simp.n < 2 ^ w ∧ xIdxP + G_simp.n < 2 ^ w ∧
      xEdgesP + 2 * capE < 2 ^ w⌝ *
    Assn.list gSimpPtr G_simp.encode *
    Assn.list inXP inX_G *
    Assn.list xIdxP xIdx *
    Assn.free xEdgesP (2 * capE) *
    $ ((120 * G_simp.m + 60 : ℕ) : ℤ)
  post := fun (G_simp, inX_G, xIdx, capE) args ret =>
    ⨆ (gSimpPtr : ℕ) (inXP : ℕ) (xIdxP : ℕ) (xEdgesP : ℕ),
    let xe := extractXEdgesList G_simp inX_G xIdx
    ⌜args = [gSimpPtr, inXP, xIdxP, xEdgesP] ∧ ret = xe.length⌝ *
    Assn.list gSimpPtr G_simp.encode *
    Assn.list inXP inX_G *
    Assn.list xIdxP xIdx *
    Assn.list xEdgesP (edgeCells xe) *
    Assn.block (xEdgesP + 2 * xe.length) (2 * capE - 2 * xe.length)

theorem folioApexExtractXEdges_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexExtractXEdges) :
    Meets w prog f (folioApexExtractXEdgesSpec w) := by
  sep_enter ⟨G_simp, inX_G, xIdx, capE⟩ with h10 hVal hinL hxiL hcap hgF hinF hxiF hxeF
  sep_apply list_encode_eq gSimpPtr G_simp
  have hEnc_len : G_simp.encode.length = 2 + 2 * G_simp.m := graph_encode_length G_simp
  sep_step; sep_step; sep_step -- mS, ePtr, cnt
  let pref (k : ℕ) := (G_simp.edges.take k).filterMap (extractXEdgeStep inX_G xIdx)
  have hpref_le : ∀ k ≤ G_simp.m, (pref k).length ≤ k := fun k hk => by
    calc (pref k).length ≤ (G_simp.edges.take k).length := List.length_filterMap_le _ _
      _ ≤ k := List.length_take_le k _
  have h0_xe : Assn.free xEdgesP (2 * capE) =
      Assn.list xEdgesP (edgeCells (pref 0) ++ List.replicate (2 * capE - 2 * (pref 0).length) 0) := by
    simp [Assn.free, pref, edgeCells]
  rw [h0_xe]
  sep_for (fun k (tmp : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[gSimpPtr, inXP, xIdxP, xEdgesP, G_simp.m, gSimpPtr + 2, (pref k).length, k,
      tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2.1, tmp.2.2.2.2.2],
     k ≤ G_simp.m,
     110 * (G_simp.m - k) + 25,
     [gSimpPtr ↦ G_simp.n, gSimpPtr + 1 ↦ G_simp.m,
      Assn.list (gSimpPtr + 2) (edgeCells G_simp.edges),
      Assn.list inXP inX_G, Assn.list xIdxP xIdx,
      Assn.list xEdgesP (edgeCells (pref k) ++ List.replicate (2 * capE - 2 * (pref k).length) 0)]⟩)
    with ⟨ut, vt, fut, fvt, iut, ivt⟩
  · have hpl := hpref_le k (by wr_omega)
    have hEL : (edgeCells G_simp.edges).length = G_simp.m + G_simp.m := length_edgeCells G_simp.edges
    have hk_lt : k < G_simp.edges.length := hhi
    wr_set ek := G_simp.edges[k]'hk_lt
    have he1 : ek.1 < G_simp.n := (hVal ek (List.getElem_mem hk_lt)).1
    have he2 : ek.2 < G_simp.n := (hVal ek (List.getElem_mem hk_lt)).2
    have hgu : (edgeCells G_simp.edges)[k + k]'(by wr_omega) = ek.1 := by
      rw [← List.getD_eq_getElem _ 0, edgeCells_getD_even hk_lt, List.getD_eq_getElem _ (0, 0) hk_lt]
    have hgv : (edgeCells G_simp.edges)[k + k + 1]'(by wr_omega) = ek.2 := by
      rw [← List.getD_eq_getElem _ 0, edgeCells_getD_odd hk_lt, List.getD_eq_getElem _ (0, 0) hk_lt]
    have hxeL : (edgeCells (pref k) ++ List.replicate (2 * capE - 2 * (pref k).length) 0).length = 2 * capE := by
      rw [List.length_append, length_edgeCells, List.length_replicate]; wr_omega
    have hpref_succ : pref (k + 1) = pref k ++ ([ek].filterMap (extractXEdgeStep inX_G xIdx)) := by
      unfold pref; rw [List.take_succ_eq_append_getElem hk_lt, List.filterMap_append]
    sep_step -- u := mem[ePtr + k + k]
    rw [hgu] at hu; subst hu
    sep_step -- v := mem[ePtr + k + k + 1]
    rw [hgv] at hv; subst hv
    sep_step -- fu := mem[inXP + u]
    have hfu_g : inX_G[ek.1]'(by wr_omega) = inX_G.getD ek.1 0 := (List.getD_eq_getElem _ 0 _).symm
    rw [hfu_g] at hfu; subst hfu
    sep_step -- seq_assoc
    sep_step -- if fu == 1
    · sep_step -- fv := mem[inXP + v]
      have hfv_g : inX_G[ek.2]'(by wr_omega) = inX_G.getD ek.2 0 := (List.getD_eq_getElem _ 0 _).symm
      rw [hfv_g] at hfv; subst hfv
      sep_step -- if fv == 1
      · sep_step -- seq_assoc
        sep_step -- iu
        have hiu_g : xIdx[ek.1]'(by wr_omega) = xIdx.getD ek.1 0 := (List.getD_eq_getElem _ 0 _).symm
        rw [hiu_g] at hiu; subst hiu
        sep_step -- seq_assoc
        sep_step -- iv
        have hiv_g : xIdx[ek.2]'(by wr_omega) = xIdx.getD ek.2 0 := (List.getD_eq_getElem _ 0 _).symm
        rw [hiv_g] at hiv; subst hiv
        sep_step -- seq_assoc
        sep_step -- if iu < iv
        · have hpl_lt : (pref k).length < capE := by wr_omega
          sep_step; sep_step; sep_step -- store (iu, iv)
          rw [padList_set_two' hpl_lt]
          have hps : pref (k + 1) = pref k ++ [(xIdx.getD ek.1 0, xIdx.getD ek.2 0)] := by
            rw [hpref_succ, List.filterMap_cons]; unfold extractXEdgeStep
            rw [ite_eq_left ⟨hcond, hcond_1⟩]; dsimp only
            rw [ite_eq_left hcond_2]; rfl
          have hps_len : (pref (k + 1)).length = (pref k).length + 1 := by
            rw [hps, List.length_append]; simp
          rw [← hps, ← hps_len]
          sep_step -- cnt := cnt + 1
          subst hcnt; rw [← hps_len]
          sep_step -- skip
        · have hpl_lt : (pref k).length < capE := by wr_omega
          sep_step; sep_step; sep_step -- store (iv, iu)
          rw [padList_set_two' hpl_lt]
          have hps : pref (k + 1) = pref k ++ [(xIdx.getD ek.2 0, xIdx.getD ek.1 0)] := by
            rw [hpref_succ, List.filterMap_cons]; unfold extractXEdgeStep
            rw [ite_eq_left ⟨hcond, hcond_1⟩]; dsimp only
            rw [ite_eq_right (by wr_omega : ¬ xIdx.getD ek.1 0 < xIdx.getD ek.2 0)]; rfl
          have hps_len : (pref (k + 1)).length = (pref k).length + 1 := by
            rw [hps, List.length_append]; simp
          rw [← hps, ← hps_len]
          sep_step -- cnt := cnt + 1
          subst hcnt; rw [← hps_len]
          sep_step -- skip
      · have hps : pref (k + 1) = pref k := by
          rw [hpref_succ]; unfold extractXEdgeStep
          rw [List.filterMap_cons, ite_eq_right (fun h => hcond_1 h.2)]; simp
        rw [← hps]; sep_step; sep_step
    · have hps : pref (k + 1) = pref k := by
        rw [hpref_succ]; unfold extractXEdgeStep
        rw [List.filterMap_cons, ite_eq_right (fun h => hcond h.1)]; simp
      rw [← hps]; sep_step; sep_step
  · have hfin : pref G_simp.m = extractXEdgesList G_simp inX_G xIdx := by
      unfold pref extractXEdgesList Graph.m; rw [List.take_length]
    rw [hfin]
    have hsplit : Assn.list xEdgesP (edgeCells (extractXEdgesList G_simp inX_G xIdx) ++
          List.replicate (2 * capE - 2 * (extractXEdgesList G_simp inX_G xIdx).length) 0) ≤
        Assn.list xEdgesP (edgeCells (extractXEdgesList G_simp inX_G xIdx)) *
        Assn.block (xEdgesP + 2 * (extractXEdgesList G_simp inX_G xIdx).length)
          (2 * capE - 2 * (extractXEdgesList G_simp inX_G xIdx).length) := by
      rw [Assn.list_append, length_edgeCells, show (extractXEdgesList G_simp inX_G xIdx).length +
        (extractXEdgesList G_simp inX_G xIdx).length = 2 * (extractXEdgesList G_simp inX_G xIdx).length by wr_omega]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (List.length_replicate ..))
    sep_apply hsplit
    sep_run
    rw [list_encode_eq gSimpPtr G_simp]
    sep_entail

/-! ### Procedure 3 & 4: `folioApexCompBfsScan` and `folioApexCompBfsRun` -/

/-- Scan neighbours of `u` during component BFS: mark unvisited neighbours and append to `compVP`. -/
wram_def folioApexCompBfsScan (oS, nbS, visP, compVP, u, tl) {
  lo := mem[oS + u]
  hi := mem[oS + u + 1]
  for idx in lo .. hi {
    v := mem[nbS + idx]
    vv := mem[visP + v]
    if vv == 0 {
      mem[visP + v] := 1
      mem[compVP + tl] := v
      tl := tl + 1
    }
    skip
  }
  return tl
}

def folioApexCompBfsScanSpec (w : ℕ) : Spec (Graph × Finset ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (G, X, base, y, vis, compV, hd) args =>
    ⨆ (oS : ℕ) (nbS : ℕ) (visP : ℕ) (compVP : ℕ),
    ⌜args = [oS, nbS, visP, compVP, compV.getD hd 0, compV.length] ∧
      10 < 2 ^ w ∧ G.IsValid ∧ CompBfsRunInv G X base y vis compV hd ∧ hd < compV.length ∧
      oS + G.n + 1 < 2 ^ w ∧ nbS + start (incNbrList G) G.n < 2 ^ w ∧
      visP + G.n < 2 ^ w ∧ compVP + G.n < 2 ^ w⌝ *
    Assn.adj oS nbS G.n (incNbrList G) *
    Assn.list visP vis *
    Assn.list compVP (padList G.n compV) *
    $ ((65 * (incNbrList G (compV.getD hd 0)).length + 45 : ℕ) : ℤ)
  post := fun (G, _X, _base, _y, vis, compV, hd) args ret =>
    ⨆ (oS : ℕ) (nbS : ℕ) (visP : ℕ) (compVP : ℕ),
    let st := bfsScanList (vis, compV) (incNbrList G (compV.getD hd 0))
    ⌜args = [oS, nbS, visP, compVP, compV.getD hd 0, compV.length] ∧ ret = st.2.length⌝ *
    Assn.adj oS nbS G.n (incNbrList G) *
    Assn.list visP st.1 *
    Assn.list compVP (padList G.n st.2)

theorem folioApexCompBfsScan_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexCompBfsScan) :
    Meets w prog f (folioApexCompBfsScanSpec w) := by
  sep_enter ⟨G, X, base, y, vis, compV, hd⟩ with h10 hG hinv hhd hoF hnbF hvisF hcvF
  wr_set u := compV.getD hd 0
  wr_set nbrs := incNbrList G u
  wr_set lo0 := start (incNbrList G) u
  have hu_lt : u < G.n := (hinv.cur_valid hd hinv.hd_ge hhd).1
  sep_apply (adj_eq oS nbS G.n (incNbrList G)).symm
  have hlo_len := length_offsets G.n (incNbrList G)
  have hnb_len := length_targets G.n (incNbrList G)
  have hO0 : (offsets G.n (incNbrList G))[u]'(by wr_omega) = lo0 := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets G.n (incNbrList G))[u + 1]'(by wr_omega) = lo0 + nbrs.length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
  sep_step; sep_step -- lo, hi
  rw [hO0] at hlo; rw [hO1] at hhi; subst hlo hhi
  have hS0 : bfsScanList (vis, compV) (nbrs.take (lo0 - lo0)) = (vis, compV) := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (fun S => Assn.list visP S.1) hS0).symm
  sep_apply (congrArg (fun S => Assn.list compVP (padList G.n S.2)) hS0).symm
  have hS0' : compV.length = (bfsScanList (vis, compV) (nbrs.take (lo0 - lo0))).2.length := by rw [hS0]
  rw [hS0']
  sep_for (fun idx (tmp : ℕ × ℕ) =>
    let S := bfsScanList (vis, compV) (nbrs.take (idx - lo0))
    ⟨[oS, nbS, visP, compVP, u, S.2.length, lo0, lo0 + nbrs.length, idx, tmp.1, tmp.2],
     lo0 ≤ idx ∧ idx ≤ lo0 + nbrs.length,
     55 * (lo0 + nbrs.length - idx) + 15,
     [Assn.list oS (offsets G.n (incNbrList G)),
      Assn.list nbS (targets G.n (incNbrList G)),
      Assn.list visP S.1,
      Assn.list compVP (padList G.n S.2)]⟩)
    with ⟨vt, vvt⟩
  · obtain ⟨r, rfl⟩ : ∃ r, idx = lo0 + r := ⟨idx - lo0, by wr_omega⟩
    have hr : r < nbrs.length := by wr_omega
    rw [Nat.add_sub_cancel_left, show lo0 + r + 1 - lo0 = r + 1 by wr_omega, bfsScanList_take_succ (vis, compV) hr]
    obtain ⟨hinvS, ⟨ext, hext⟩, _⟩ :=
      compBfsRun_scan_step hG hinv hhd (ws := nbrs.take r) (fun z hz => List.mem_of_mem_take hz)
    generalize bfsScanList (vis, compV) (nbrs.take r) = S at hinvS hext ⊢
    obtain ⟨vis', compV'⟩ := S; simp only at hinvS hext ⊢
    have hsu := start_succ (incNbrList G) u
    have hsn := start_mono (incNbrList G) (show u + 1 ≤ G.n by wr_omega)
    have hlo_r_lt : lo0 + r < (targets G.n (incNbrList G)).length := by
      dsimp only [lo0, nbrs] at *; wr_omega
    have hNB : (targets G.n (incNbrList G))[lo0 + r]'hlo_r_lt = nbrs.getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu_lt hr]
    have hv_lt : nbrs.getD r 0 < G.n :=
      incNbrList_lt hG (by rw [List.getD_eq_getElem _ 0 hr]; exact List.getElem_mem hr)
    have hvis_len := hinvS.vis_len
    have hcv_le : compV'.length ≤ G.n := length_le_of_nodup hinvS.compV_nd hinvS.compV_lt
    have hpad_len : (padList G.n compV').length = G.n := length_padList hcv_le
    sep_step -- v := mem[nbS + idx]
    rw [hNB] at hv; subst hv
    sep_step -- vv := mem[visP + v]
    have hvv_g : vis'[nbrs.getD r 0]'(by wr_omega) = vis'.getD (nbrs.getD r 0) 0 := (List.getD_eq_getElem _ 0 _).symm
    rw [hvv_g] at hvv; subst hvv
    sep_step -- seq_assoc
    sep_step -- if vv == 0
    · have hnotM : nbrs.getD r 0 ∉ compV' := by
        intro hm
        have hbl := hinvS.base_lt
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hm
        by_cases hkb : k < base
        · have htake : nbrs.getD r 0 ∈ compV'.take base :=
            List.mem_iff_getElem.mpr ⟨k, by simp [Nat.min_eq_left (by wr_omega : base ≤ compV'.length), hkb], by simp [hkeq]⟩
          exact hinvS.vis_prev _ hv_lt (Or.inr htake) hcond
        · have := hinvS.vis_cur k (by wr_omega) hk
          rw [List.getD_eq_getElem _ 0 hk, hkeq] at this
          exact this hcond
      have hcv_lt_n : compV'.length < G.n := by
        have hnd' : (nbrs.getD r 0 :: compV').Nodup := List.nodup_cons.mpr ⟨hnotM, hinvS.compV_nd⟩
        have hlt' : ∀ x ∈ nbrs.getD r 0 :: compV', x < G.n := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx; exact hv_lt; exact hinvS.compV_lt x hx
        have := length_le_of_nodup hnd' hlt'
        simp only [List.length_cons] at this; wr_omega
      unfold bfsRelax
      rw [ite_eq_left hcond]
      sep_step -- mem[visP + v] := 1
      sep_step -- seq_assoc
      sep_step -- mem[compVP + tl] := v
      rw [padList_set_append hcv_lt_n]
      sep_step; sep_step
    · unfold bfsRelax
      rw [ite_eq_right hcond]
      sep_step; sep_step
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    rw [adj_eq]
    sep_entail

/-- Run a complete component BFS from unvisited seed `y` starting at queue offset `tl0`.
Returns the new queue tail `tl1`. -/
wram_def folioApexCompBfsRun (pScan : ℕ) (oS, nbS, visP, compVP, y, tl) {
  hd := tl
  mem[visP + y] := 1
  mem[compVP + tl] := y
  tl := tl + 1
  while hd < tl {
    u := mem[compVP + hd]
    tl := pScan(oS, nbS, visP, compVP, u, tl)
    hd := hd + 1
  }
  return tl
}

def folioApexCompBfsRunSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (G, X, vis, compV, y) args =>
    ⨆ (oS : ℕ) (nbS : ℕ) (visP : ℕ) (compVP : ℕ),
    ⌜args = [oS, nbS, visP, compVP, y, compV.length] ∧
      10 < 2 ^ w ∧ G.IsValid ∧ vis.length = G.n ∧
      compV.Nodup ∧ (∀ v ∈ compV, v < G.n ∧ v ∉ X) ∧
      (∀ v < G.n, vis.getD v 0 ≠ 0 ↔ (v ∈ X ∨ v ∈ compV)) ∧
      (∀ u ∈ compV, ∀ v < G.n, v ∉ X → G.adj.Adj u v → v ∈ compV) ∧
      y < G.n ∧ vis.getD y 0 = 0 ∧
      oS + G.n + 1 < 2 ^ w ∧ nbS + start (incNbrList G) G.n < 2 ^ w ∧
      visP + G.n < 2 ^ w ∧ compVP + G.n < 2 ^ w⌝ *
    Assn.adj oS nbS G.n (incNbrList G) *
    Assn.list visP vis *
    Assn.list compVP (padList G.n compV) *
    $ ((65 * (((List.range G.n).filter fun v => vis.getD v 0 = 0).map fun v => (incNbrList G v).length).sum +
        110 * ((List.range G.n).filter fun v => vis.getD v 0 = 0).length + 80 : ℕ) : ℤ)
  post := fun (G, X, vis, compV, y) args ret =>
    ⨆ (oS : ℕ) (nbS : ℕ) (visP : ℕ) (compVP : ℕ) (vis' : List ℕ) (C : List ℕ),
    ⌜args = [oS, nbS, visP, compVP, y, compV.length] ∧ ret = compV.length + C.length ∧
      vis'.length = G.n ∧ 0 < C.length ∧ C.Nodup ∧ y ∈ C ∧
      (∀ v ∈ C, v < G.n ∧ v ∉ X ∧ v ∉ compV) ∧
      (∀ v < G.n, vis'.getD v 0 ≠ 0 ↔ (v ∈ X ∨ v ∈ compV ++ C)) ∧
      (∀ u ∈ C, ∀ v < G.n, v ∉ X → G.adj.Adj u v → v ∈ C) ∧
      G.IsConnectedSet (C.toFinset : Set ℕ) ∧
      ((List.range G.n).filter fun v => vis.getD v 0 = 0).length =
        C.length + ((List.range G.n).filter fun v => vis'.getD v 0 = 0).length ∧
      (((List.range G.n).filter fun v => vis.getD v 0 = 0).map fun v => (incNbrList G v).length).sum =
        compDegSum G C + (((List.range G.n).filter fun v => vis'.getD v 0 = 0).map fun v => (incNbrList G v).length).sum⌝ *
    Assn.adj oS nbS G.n (incNbrList G) *
    Assn.list visP vis' *
    Assn.list compVP (padList G.n (compV ++ C)) *
    $ ((65 * (((List.range G.n).filter fun v => vis'.getD v 0 = 0).map fun v => (incNbrList G v).length).sum +
        110 * ((List.range G.n).filter fun v => vis'.getD v 0 = 0).length : ℕ) : ℤ)

private lemma filter_range_zero_split {n : ℕ} {vis : List ℕ} {S : List ℕ}
    (hS_nd : S.Nodup) (hS_lt : ∀ v ∈ S, v < n)
    (hS_zero : ∀ v ∈ S, vis.getD v 0 = 0)
    (f : ℕ → ℕ) :
    (((List.range n).filter fun v => vis.getD v 0 = 0).map f).sum =
      (S.map f).sum +
      (((List.range n).filter fun v => vis.getD v 0 = 0 ∧ v ∉ S).map f).sum := by
  have hL : ∀ (L : List ℕ), L.Nodup → (L.map f).sum = ∑ v ∈ L.toFinset, f v := by
    intro L hnd; induction L with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
  rw [hL _ (List.nodup_range.filter _), hL _ hS_nd, hL _ (List.nodup_range.filter _)]
  have hdisj : Disjoint S.toFinset (((List.range n).filter fun v => vis.getD v 0 = 0 ∧ v ∉ S).toFinset) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hv1 hv2
    exact hv2.2.2 hv1
  rw [← Finset.sum_union hdisj]
  congr 1; ext v
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hz⟩
    by_cases hm : v ∈ S
    · exact Or.inl hm
    · exact Or.inr ⟨hv, hz, hm⟩
  · rintro (hm | ⟨hv, hz, _⟩)
    · exact ⟨hS_lt v hm, hS_zero v hm⟩
    · exact ⟨hv, hz⟩

private lemma filter_range_zero_count_split {n : ℕ} {vis : List ℕ} {S : List ℕ}
    (hS_nd : S.Nodup) (hS_lt : ∀ v ∈ S, v < n)
    (hS_zero : ∀ v ∈ S, vis.getD v 0 = 0) :
    ((List.range n).filter fun v => vis.getD v 0 = 0).length =
      S.length + ((List.range n).filter fun v => vis.getD v 0 = 0 ∧ v ∉ S).length := by
  have h := filter_range_zero_split hS_nd hS_lt hS_zero (fun _ => 1)
  simpa using h

theorem folioApexCompBfsRun_meets {w : ℕ} {prog : Program} {f pScan : ℕ}
    (hp : prog.procs[f]? = some (folioApexCompBfsRun pScan))
    (hScan : Meets w prog pScan (folioApexCompBfsScanSpec w)) :
    Meets w prog f (folioApexCompBfsRunSpec w) := by
  sep_enter ⟨G, X, vis, compV, y⟩ with h10 hG hvisL hcv_nd hcv_mem hvis_iff hcv_cl hy_lt hy_vis hoF hnbF hvisF hcvF
  have hy_notX : y ∉ X := fun hm => ((hvis_iff y hy_lt).mpr (Or.inl hm)) hy_vis
  have hy_notC : y ∉ compV := fun hm => ((hvis_iff y hy_lt).mpr (Or.inr hm)) hy_vis
  have hcv_lt_n : compV.length < G.n := by
    have hnd' : (y :: compV).Nodup := List.nodup_cons.mpr ⟨hy_notC, hcv_nd⟩
    have hlt' : ∀ x ∈ y :: compV, x < G.n := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx; exact hy_lt; exact (hcv_mem x hx).1
    have := length_le_of_nodup hnd' hlt'; simp at this; wr_omega
  have hpad_len : (padList G.n compV).length = G.n := length_padList (by wr_omega)
  sep_step -- hd := tl
  sep_step -- mem[visP + y] := 1
  sep_step -- mem[compVP + tl] := y
  rw [padList_set_append hcv_lt_n]
  sep_step -- tl := tl + 1
  wr_set base := compV.length
  let unproc (cv : List ℕ) (hd : ℕ) (v : ℕ) : Prop :=
    vis.getD v 0 = 0 ∧ v ∉ (cv.drop base).take (hd - base)
  -- Initial `CompBfsRunInv`:
  have hinv0 : CompBfsRunInv G X.toFinset base y (vis.set y 1) (compV ++ [y]) base := {
    vis_len := by simp [hvisL]
    compV_nd := by rw [List.nodup_append]; exact ⟨hcv_nd, List.nodup_singleton _, fun a ha b hb hab => by simp at hb; subst hb; subst hab; exact hy_notC ha⟩
    compV_lt := fun v hv => by rcases List.mem_append.mp hv with h | h; exact (hcv_mem v h).1; simp at h; subst h; exact hy_lt
    base_lt := by simp [base]
    hd_ge := le_rfl
    hd_le := by simp [base]
    head_eq := by rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
    cur_valid := fun k hkb hk => by
      simp only [List.length_append, List.length_singleton] at hk
      have hkeq : k = base := by wr_omega
      subst hkeq; rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
      exact ⟨hy_lt, by simpa using hy_notX⟩
    vis_cur := fun k hkb hk => by
      simp only [List.length_append, List.length_singleton] at hk
      have hkeq : k = base := by wr_omega
      subst hkeq; rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
        getD_set_self (by wr_omega)]; wr_omega
    vis_prev := fun v hv hvp => by
      have htk : (compV ++ [y]).take base = compV := List.take_left
      rw [htk] at hvp
      by_cases hEq : v = y
      · rw [hEq, getD_set_self (by wr_omega)]; wr_omega
      · rw [getD_set_ne hEq]; exact (hvis_iff v hv).mpr (by simpa using hvp)
    vis_only := fun v hv hvis' => by
      by_cases hEq : v = y
      · right; subst hEq; simp
      · rw [getD_set_ne hEq] at hvis'
        rcases (hvis_iff v hv).mp hvis' with h | h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (List.mem_append_left _ h)
    prev_closed := fun u hu v hv hvX huv => by
      have htk : (compV ++ [y]).take base = compV := List.take_left
      rw [htk] at hu ⊢; exact hcv_cl u hu v hv (by simpa using hvX) huv
    done_closed := fun k hkb hkhd => by wr_omega
    parent_earlier := fun k hkb hk => by simp [base] at hk; wr_omega
  }
  -- Potential helper: unvisited + queued-not-yet-popped vertices form a subset of `{v < G.n | vis[v] = 0}`!
  let remVerts (cv : List ℕ) (hd : ℕ) : List ℕ :=
    (List.range G.n).filter fun v => vis.getD v 0 = 0 ∧ v ∉ (cv.drop base).take (hd - base)
  have hrem0 : remVerts (compV ++ [y]) base = (List.range G.n).filter fun v => vis.getD v 0 = 0 := by
    simp [remVerts]
  sep_while (fun (st : ℕ × List ℕ × List ℕ × ℕ) =>
    let hd := st.1; let vis' := st.2.1; let cv := st.2.2.1; let u_t := st.2.2.2
    (⟨[oS, nbS, visP, compVP, y, cv.length, hd, u_t],
      CompBfsRunInv G X.toFinset base y vis' cv hd ∧ cv.take base = compV,
      65 * ((remVerts cv hd).map fun v => (incNbrList G v).length).sum +
        110 * (remVerts cv hd).length + 30,
      [Assn.adj oS nbS G.n (incNbrList G),
       Assn.list visP vis',
       Assn.list compVP (padList G.n cv)]⟩ : SInv))
    (fun st => G.n - st.1) from (base, vis.set y 1, compV ++ [y], 0) with ⟨hd, vis', cv, u_t⟩
  · -- Loop body (`hd < cv.length`):
    have hinvS : CompBfsRunInv G X.toFinset base y vis' cv hd := hinv
    have htake_eq : cv.take base = compV := hinv_1
    have hcv_le : cv.length ≤ G.n := length_le_of_nodup hinvS.compV_nd hinvS.compV_lt
    have hpadL : (padList G.n cv).length = G.n := length_padList hcv_le
    wr_set u := cv.getD hd 0
    have hu_lt : u < G.n := (hinvS.cur_valid hd hinvS.hd_ge hcond).1
    have hu_notX : u ∉ X := by
      have h := (hinvS.cur_valid hd hinvS.hd_ge hcond).2
      simpa [u] using h
    have hu_get : (padList G.n cv)[hd]'(by wr_omega) = u := by
      unfold padList; rw [List.getElem_append_left hcond, ← List.getD_eq_getElem _ 0 hcond]
    sep_step -- u := mem[compVP + hd]
    rw [hu_get] at hu_1; subst hu_1
    sep_step -- tl := pScan(...)
    obtain ⟨hinv1, ⟨ext, hext⟩, hall1⟩ :=
      compBfsRun_scan_step hG hinvS hcond (ws := incNbrList G u) (fun _ hz => hz)
    wr_set st1 := bfsScanList (vis', cv) (incNbrList G u)
    have htake1 : st1.2.take base = compV := by
      rw [hext, List.take_append_of_le_length (by have := hinvS.base_lt; wr_omega), htake_eq]
    have hinv_next : CompBfsRunInv G X.toFinset base y st1.1 st1.2 (hd + 1) := {
      vis_len := hinv1.vis_len
      compV_nd := hinv1.compV_nd
      compV_lt := hinv1.compV_lt
      base_lt := hinv1.base_lt
      hd_ge := by have := hinvS.hd_ge; wr_omega
      hd_le := by rw [hext, List.length_append]; wr_omega
      head_eq := hinv1.head_eq
      cur_valid := hinv1.cur_valid
      vis_cur := hinv1.vis_cur
      vis_prev := hinv1.vis_prev
      vis_only := hinv1.vis_only
      prev_closed := hinv1.prev_closed
      done_closed := fun k hkb hkhd v hv hvX huv => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkhd with hlt | rfl
        · exact hinv1.done_closed k hkb hlt v hv hvX huv
        · have hu1 : st1.2.getD k 0 = u := by rw [hext, List.getD_append _ _ _ _ hcond]
          rw [hu1] at huv
          exact hall1 v (adj_iff_mem_incNbrList.mp huv).2 hv hvX
      parent_earlier := hinv1.parent_earlier
    }
    -- Show `remVerts st1.2 (hd + 1)` drops `u` from `remVerts cv hd`:
    have hu_vis0 : vis.getD u 0 = 0 := by
      by_contra hne
      rcases (hvis_iff u hu_lt).mp hne with h | h
      · exact hu_notX h
      · rw [← htake_eq] at h
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp h
        simp only [List.length_take, Nat.min_eq_left (by have := hinvS.base_lt; wr_omega : base ≤ cv.length)] at hk
        rw [List.getElem_take] at hkeq
        have hEq := hkeq.trans (List.getD_eq_getElem _ 0 hcond)
        exact absurd ((List.Nodup.getElem_inj_iff hinvS.compV_nd).mp hEq) (by have := hinvS.hd_ge; wr_omega)
    have hdrop_take : (st1.2.drop base).take (hd + 1 - base) =
        (cv.drop base).take (hd - base) ++ [u] := by
      have hge := hinvS.hd_ge
      have hbl := hinvS.base_lt
      have hhd_eq : base + (hd - base) = hd := by wr_omega
      rw [hext, List.drop_append_of_le_length (by wr_omega),
        show hd + 1 - base = (hd - base) + 1 by wr_omega,
        List.take_append_of_le_length (by simp; wr_omega),
        List.take_succ_eq_append_getElem (by simp; wr_omega),
        List.getElem_drop]
      simp only [hhd_eq]
      rw [← List.getD_eq_getElem _ 0 hcond]
    have hu_not_taken : u ∉ (cv.drop base).take (hd - base) := by
      intro hm
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hm
      have hge := hinvS.hd_ge
      simp only [List.length_take, List.length_drop, Nat.min_eq_left (by wr_omega : hd - base ≤ cv.length - base)] at hk
      rw [List.getElem_take, List.getElem_drop] at hkeq
      have hEq := hkeq.trans (List.getD_eq_getElem _ 0 hcond)
      exact absurd ((List.Nodup.getElem_inj_iff hinvS.compV_nd).mp hEq) (by wr_omega)
    have hrem_split : ∀ (f : ℕ → ℕ),
        ((remVerts cv hd).map f).sum = f u + ((remVerts st1.2 (hd + 1)).map f).sum := by
      intro f
      have hL : ∀ (L : List ℕ), L.Nodup → (L.map f).sum = ∑ v ∈ L.toFinset, f v := by
        intro L hnd; induction L with
        | nil => simp
        | cons a tl ih =>
          rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
          rw [Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
      rw [hL _ (List.nodup_range.filter _), hL _ (List.nodup_range.filter _)]
      have hset : (remVerts cv hd).toFinset = insert u (remVerts st1.2 (hd + 1)).toFinset := by
        ext v; simp only [Finset.mem_insert, List.mem_toFinset, remVerts, List.mem_filter,
          List.mem_range, decide_eq_true_eq, hdrop_take, List.mem_append, List.mem_singleton, not_or]
        constructor
        · rintro ⟨hv, hz, hnt⟩; by_cases hveq : v = u; exact Or.inl hveq; exact Or.inr ⟨hv, hz, hnt, hveq⟩
        · rintro (rfl | ⟨hv, hz, hnt, _⟩); exact ⟨hu_lt, hu_vis0, hu_not_taken⟩; exact ⟨hv, hz, hnt⟩
      have hunot : u ∉ (remVerts st1.2 (hd + 1)).toFinset := by
        simp [remVerts, hdrop_take]
      rw [hset, Finset.sum_insert hunot]
    have hrem_deg : (((remVerts cv hd).map fun v => (incNbrList G v).length).sum) =
        (incNbrList G (cv.getD hd 0)).length +
        (((remVerts st1.2 (hd + 1)).map fun v => (incNbrList G v).length).sum) :=
      hrem_split (fun v => (incNbrList G v).length)
    have hrem_cnt : (remVerts cv hd).length = 1 + (remVerts st1.2 (hd + 1)).length := by
      simpa using hrem_split (fun _ => 1)
    sep_step -- hd := hd + 1
  · -- Loop exit (`hd = cv.length`):
    have hinvS : CompBfsRunInv G X.toFinset base y vis' cv hd := hinv
    have htake_eq : cv.take base = compV := hinv_1
    have hhd_eq : hd = cv.length := by have := hinvS.hd_le; wr_omega
    wr_set C := cv.drop base
    have hcv_eq : cv = compV ++ C := by rw [← htake_eq, List.take_append_drop]
    have hC_pos : 0 < C.length := by simp only [C, List.length_drop]; have := hinvS.base_lt; wr_omega
    have hC_nd : C.Nodup := hinvS.compV_nd.sublist (List.drop_sublist base cv)
    have hC_sub : ∀ v ∈ C, v < G.n ∧ v ∉ X ∧ v ∉ compV := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      simp only [C, List.length_drop] at hk
      rw [List.getElem_drop]
      have hval := hinvS.cur_valid (base + k) (by wr_omega) (by wr_omega)
      rw [List.getD_eq_getElem _ 0 (by wr_omega)] at hval
      refine ⟨hval.1, by simpa using hval.2, ?_⟩
      intro hm; rw [← htake_eq] at hm
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
      simp only [List.length_take, Nat.min_eq_left (by have := hinvS.base_lt; wr_omega : base ≤ cv.length)] at hj
      rw [List.getElem_take] at hjeq
      exact absurd ((List.Nodup.getElem_inj_iff hinvS.compV_nd).mp hjeq) (by wr_omega)
    have hy_in_C : y ∈ C := by
      have h0 : C.getD 0 0 = y := by
        rw [List.getD_eq_getElem _ 0 hC_pos, List.getElem_drop]
        simpa [← List.getD_eq_getElem _ 0 hinvS.base_lt] using hinvS.head_eq
      rw [← h0, List.getD_eq_getElem _ 0 hC_pos]; exact List.getElem_mem hC_pos
    have hvis'_iff : ∀ v < G.n, vis'.getD v 0 ≠ 0 ↔ (v ∈ X ∨ v ∈ compV ++ C) := by
      intro v hv; rw [← hcv_eq]
      constructor
      · intro h; simpa using hinvS.vis_only v hv h
      · rintro (hX | hcv)
        · exact hinvS.vis_prev v hv (Or.inl (by simpa using hX))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcv
          by_cases hkb : k < base
          · exact hinvS.vis_prev _ hv (Or.inr (List.mem_iff_getElem.mpr
              ⟨k, by simp [Nat.min_eq_left (by have := hinvS.base_lt; wr_omega : base ≤ cv.length), hkb], by simp⟩))
          · rw [← List.getD_eq_getElem _ 0 hk]; exact hinvS.vis_cur k (by wr_omega) hk
    have hC_closed : ∀ u ∈ C, ∀ v < G.n, v ∉ X → G.adj.Adj u v → v ∈ C := by
      intro u hu v hv hvX huv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      simp only [C, List.length_drop] at hk
      rw [List.getElem_drop] at huv
      exact hinvS.done_closed (base + k) (by wr_omega) (by wr_omega) v hv (by simpa using hvX)
        (by rw [List.getD_eq_getElem _ 0 (by wr_omega)]; exact huv)
    have hC_conn : G.IsConnectedSet (C.toFinset : Set ℕ) := by
      refine connected_of_parent_earlier hC_pos hC_nd fun k hk0 hk => ?_
      simp only [C, List.length_drop] at hk
      obtain ⟨j, hjb, hjk, hadj⟩ := hinvS.parent_earlier (base + k) (by wr_omega) (by wr_omega)
      refine ⟨j - base, by wr_omega, ?_⟩
      rw [List.getD_eq_getElem _ 0 (by simp [C]; wr_omega), List.getD_eq_getElem _ 0 (by simp [C]; wr_omega),
        List.getElem_drop, List.getElem_drop]
      have hj_eq : base + (j - base) = j := by wr_omega
      simp only [hj_eq]
      rw [← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]
      exact hadj
    have hC_zero : ∀ v ∈ C, vis.getD v 0 = 0 := fun v hv => by
      by_contra hne
      rcases (hvis_iff v (hC_sub v hv).1).mp hne with h | h
      · exact (hC_sub v hv).2.1 h
      · exact (hC_sub v hv).2.2 h
    have hrem_eq : remVerts cv hd = (List.range G.n).filter fun v => vis'.getD v 0 = 0 := by
      have htk : (cv.drop base).take (hd - base) = C := by
        rw [hhd_eq]; exact List.take_of_length_le (by simp [C])
      simp only [remVerts, htk]
      refine List.filter_congr fun v hv => ?_
      have hv_lt : v < G.n := List.mem_range.mp hv
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨hz, hnotC⟩
        by_contra hne
        rcases (hvis'_iff v hv_lt).mp hne with hX | hcv
        · exact ((hvis_iff v hv_lt).mpr (Or.inl hX)) hz
        · rcases List.mem_append.mp hcv with hc | hc
          · exact ((hvis_iff v hv_lt).mpr (Or.inr hc)) hz
          · exact hnotC hc
      · intro hz'
        refine ⟨?_, fun hm => ((hvis'_iff v hv_lt).mpr (Or.inr (List.mem_append_right _ hm))) hz'⟩
        by_contra hne
        rcases (hvis_iff v hv_lt).mp hne with hX | hc
        · exact ((hvis'_iff v hv_lt).mpr (Or.inl hX)) hz'
        · exact ((hvis'_iff v hv_lt).mpr (Or.inr (List.mem_append_left _ hc))) hz'
    have hcnt_sp : ((List.range G.n).filter fun v => vis.getD v 0 = 0).length =
        C.length + ((List.range G.n).filter fun v => vis'.getD v 0 = 0).length := by
      have h1 := filter_range_zero_count_split hC_nd (fun v hv => (hC_sub v hv).1) hC_zero
      have h2 : ((List.range G.n).filter fun v => vis.getD v 0 = 0 ∧ v ∉ C) =
          (List.range G.n).filter fun v => vis'.getD v 0 = 0 := by
        rw [← hrem_eq]; simp only [remVerts, hhd_eq, List.take_of_length_le (by simp [C] : (cv.drop base).length ≤ cv.length - base)]; rfl
      rw [h2] at h1; exact h1
    have hdeg_sp : (((List.range G.n).filter fun v => vis.getD v 0 = 0).map fun v => (incNbrList G v).length).sum =
        compDegSum G C + (((List.range G.n).filter fun v => vis'.getD v 0 = 0).map fun v => (incNbrList G v).length).sum := by
      have h1 := filter_range_zero_split hC_nd (fun v hv => (hC_sub v hv).1) hC_zero (fun v => (incNbrList G v).length)
      have h2 : ((List.range G.n).filter fun v => vis.getD v 0 = 0 ∧ v ∉ C) =
          (List.range G.n).filter fun v => vis'.getD v 0 = 0 := by
        rw [← hrem_eq]; simp only [remVerts, hhd_eq, List.take_of_length_le (by simp : (cv.drop base).length ≤ cv.length - base)]; rfl
      rw [h2] at h1; exact h1
    have hvis'_len : vis'.length = G.n := hinvS.vis_len
    have hlen_app : (compV ++ C).length = compV.length + C.length := List.length_append
    rw [hrem_eq, hcv_eq]
    sep_run
  · rw [hrem0]
    wr_omega
  · exact List.take_left

/-! ### Procedure 5: `folioApexFindComps` -/

/-- Partition `V(G) \ X` into connected components via `folioApexCompBfsRun`. Writes CSR
`(compOffP, compVP)` and returns the component count `r`. -/
wram_def folioApexFindComps (pRun : ℕ) (oS, nbS, inXP, n, visP, compOffP, compVP) {
  for i in 0 .. n {
    x := mem[inXP + i]
    mem[visP + i] := x
  }
  r := 0
  tl := 0
  mem[compOffP] := 0
  for y in 0 .. n {
    vy := mem[visP + y]
    if vy == 0 {
      tl := pRun(oS, nbS, visP, compVP, y, tl)
      r := r + 1
      mem[compOffP + r] := tl
    }
    skip
  }
  return r
}

def folioApexFindCompsSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (G, X, inX_G) args =>
    ⨆ (oS : ℕ) (nbS : ℕ) (inXP : ℕ) (visP : ℕ) (compOffP : ℕ) (compVP : ℕ),
    ⌜args = [oS, nbS, inXP, G.n, visP, compOffP, compVP] ∧
      10 < 2 ^ w ∧ G.IsValid ∧ inX_G.length = G.n ∧
      (∀ v < G.n, inX_G.getD v 0 = if v ∈ X then 1 else 0) ∧
      oS + G.n + 1 < 2 ^ w ∧ nbS + start (incNbrList G) G.n < 2 ^ w ∧
      inXP + G.n < 2 ^ w ∧ visP + G.n < 2 ^ w ∧
      compOffP + G.n + 1 < 2 ^ w ∧ compVP + G.n < 2 ^ w⌝ *
    Assn.adj oS nbS G.n (incNbrList G) *
    Assn.list inXP inX_G *
    Assn.free visP G.n *
    Assn.free compOffP (G.n + 1) *
    Assn.free compVP G.n *
    $ ((130 * G.m + 340 * G.n + 160 : ℕ) : ℤ)
  post := fun (G, X, inX_G) args ret =>
    ⨆ (oS : ℕ) (nbS : ℕ) (inXP : ℕ) (visP : ℕ) (compOffP : ℕ) (compVP : ℕ) (comps : List (List ℕ)),
    ⌜args = [oS, nbS, inXP, G.n, visP, compOffP, compVP] ∧ ret = comps.length ∧
      comps.length ≤ G.n ∧
      (∀ i < comps.length, 0 < (comps.getD i []).length) ∧
      (∀ i < comps.length, (comps.getD i []).Nodup) ∧
      (∀ i < comps.length, ∀ v ∈ comps.getD i [], v < G.n ∧ v ∉ X) ∧
      (∀ i < comps.length, ∀ j < comps.length, i ≠ j →
        Disjoint (comps.getD i []).toFinset (comps.getD j []).toFinset) ∧
      (∀ v < G.n, v ∉ X → ∃ i < comps.length, v ∈ comps.getD i []) ∧
      (∀ i < comps.length, ∀ u ∈ comps.getD i [], ∀ v < G.n, v ∉ X → G.adj.Adj u v → v ∈ comps.getD i []) ∧
      (∀ i < comps.length, G.IsConnectedSet ((comps.getD i []).toFinset : Set ℕ))⌝ *
    Assn.adj oS nbS G.n (incNbrList G) *
    Assn.list inXP inX_G *
    Assn.block visP G.n *
    Assn.list compOffP (padList (G.n + 1) (compOffList comps)) *
    Assn.list compVP (padList G.n (compVertsList comps))

theorem folioApexFindComps_meets {w : ℕ} {prog : Program} {f pRun : ℕ}
    (hp : prog.procs[f]? = some (folioApexFindComps pRun))
    (hRun : Meets w prog pRun (folioApexCompBfsRunSpec w)) :
    Meets w prog f (folioApexFindCompsSpec w) := by
  sep_enter ⟨G, X, inX_G⟩ with h10 hG hinL hinIff hoF hnbF hinF hvisF hcoF hcvF
  -- Loop 1: copy `inX_G` into `visP`
  let visInit (i : ℕ) := inX_G.take i ++ List.replicate (G.n - i) 0
  have hv0 : Assn.free visP G.n = Assn.list visP (visInit 0) := by simp [Assn.free, visInit]
  rw [hv0]
  sep_for (fun i (xt : ℕ) =>
    ⟨[oS, nbS, inXP, G.n, visP, compOffP, compVP, i, xt, 0, 0, 0, 0],
     i ≤ G.n,
     35 * (G.n - i) + (130 * G.m + 270 * G.n + 120),
     [Assn.adj oS nbS G.n (incNbrList G), Assn.list inXP inX_G,
      Assn.list visP (visInit i), Assn.free compOffP (G.n + 1), Assn.free compVP G.n]⟩)
    with xt
  · have hvl : (visInit i).length = G.n := by
      simp only [visInit, List.length_append, List.length_take_of_le (by wr_omega : i ≤ inX_G.length),
        List.length_replicate]; wr_omega
    sep_step -- x := mem[inXP + i]
    sep_step -- mem[visP + i] := x
    have hset := list_set_pad_one' (inX_G.take i) (G.n - i) (inX_G[i]'(by wr_omega)) (by wr_omega)
    rw [List.length_take_of_le (by wr_omega : i ≤ inX_G.length)] at hset
    unfold visInit; rw [hset, ← List.take_succ_eq_append_getElem (by wr_omega),
      show G.n - i - 1 = G.n - (i + 1) by wr_omega]
  · clear hinv
    have hvfin : visInit G.n = inX_G := by unfold visInit; rw [← hinL, List.take_length]; simp
    rw [hvfin]
    sep_step; sep_step -- r := 0, tl := 0
    have hco0 : Assn.free compOffP (G.n + 1) = Assn.list compOffP (List.replicate (G.n + 1) 0) := rfl
    rw [hco0]
    sep_step -- mem[compOffP] := 0
    have hco_init : (List.replicate (G.n + 1) 0).set 0 0 = padList (G.n + 1) (compOffList []) := by
      simp [padList, compOffList, offsets, start, List.replicate_succ]
    rw [hco_init]
    have hcv_init : Assn.free compVP G.n = Assn.list compVP (padList G.n (compVertsList [])) := by
      simp [Assn.free, padList, compVertsList]
    rw [hcv_init]
    -- Initial `FindCompsInv` at `s = 0`, `vis = inX_G`, `comps = []`:
    have hinv0 : FindCompsInv G X 0 inX_G [] := {
      s_le := Nat.zero_le _
      vis_len := hinL
      comps_r := Nat.zero_le _
      comps_nonempty := by simp
      comps_nd := by simp
      comps_mem := by simp
      comps_disj := by simp
      comps_closed := by simp
      comps_conn := by simp
      covered := by simp
      vis_iff := fun v hv => by rw [hinIff v hv]; split_ifs with hm <;> simp [compVertsList, hm]
    }
    -- Bound initial zero-vertices degree sum and count:
    have hdeg_init : (((List.range G.n).filter fun v => inX_G.getD v 0 = 0).map fun v => (incNbrList G v).length).sum ≤ 2 * G.m := by
      rw [← sum_range_incNbrList G hG]
      exact sum_map_le_sum_range_of_nodup (List.nodup_range.filter _) (fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1)
    have hcnt_init : ((List.range G.n).filter fun v => inX_G.getD v 0 = 0).length ≤ G.n := by
      calc _ ≤ (List.range G.n).length := List.length_filter_le _ _
        _ = G.n := List.length_range
    -- Loop 2: `for y in 0 .. n`
    sep_for (fun y (st : List ℕ × List (List ℕ) × ℕ) =>
      let visC := st.1; let compsC := st.2.1; let vy_t := st.2.2
      ⟨[oS, nbS, inXP, G.n, visP, compOffP, compVP, G.n, xt, compsC.length,
        (compVertsList compsC).length, y, vy_t],
       FindCompsInv G X y visC compsC,
       65 * (((List.range G.n).filter fun v => visC.getD v 0 = 0).map fun v => (incNbrList G v).length).sum +
         110 * ((List.range G.n).filter fun v => visC.getD v 0 = 0).length +
         150 * (G.n - y) + 25,
       [Assn.adj oS nbS G.n (incNbrList G),
        Assn.list inXP inX_G,
        Assn.list visP visC,
        Assn.list compOffP (padList (G.n + 1) (compOffList compsC)),
        Assn.list compVP (padList G.n (compVertsList compsC))]⟩)
      with ⟨visC, compsC, vy_t⟩
    · have hvisL' := hinv.vis_len
      have hfl_nd := findCompsInv_flatten_nodup hinv
      have hfl_le := findCompsInv_flatten_len hinv
      have hcl_le := findCompsInv_comps_len_le_flatten hinv
      have hco_len : (padList (G.n + 1) (compOffList compsC)).length = G.n + 1 :=
        length_padList (by rw [compOffList_length]; have := hinv.comps_r; wr_omega)
      sep_step -- vy := mem[visP + y]
      have hvy_g : visC[y]'(by wr_omega) = visC.getD y 0 := (List.getD_eq_getElem _ 0 _).symm
      rw [hvy_g]
      sep_step -- seq_assoc
      sep_step -- if vy == 0
      · -- Unvisited `y`: run `folioApexCompBfsRun`!
        have hcv_mem : ∀ v ∈ compVertsList compsC, v < G.n ∧ v ∉ X := by
          intro v hv; rw [compVertsList_eq_targets] at hv
          simp only [targets, List.mem_flatMap, List.mem_range] at hv
          obtain ⟨i, hi, hvi⟩ := hv; exact hinv.comps_mem i hi v hvi
        have hcv_cl : ∀ u ∈ compVertsList compsC, ∀ v < G.n, v ∉ X → G.adj.Adj u v → v ∈ compVertsList compsC := by
          intro u hu v hv hvX huv; rw [compVertsList_eq_targets] at hu ⊢
          simp only [targets, List.mem_flatMap, List.mem_range] at hu ⊢
          obtain ⟨i, hi, hui⟩ := hu
          exact ⟨i, hi, hinv.comps_closed i hi u hui v hv hvX huv⟩
        have hvis_iffC := hinv.vis_iff
        sep_step from (G, X, visC, compVertsList compsC, y) -- tl := pRun(...)
        -- Now we have `vis'`, `C` from `folioApexCompBfsRunSpec`!
        wr_set comps' := compsC ++ [C]
        have hfl_eq : compVertsList comps' = compVertsList compsC ++ C := by
          simp [comps', compVertsList]
        have hfl_le' : (compVertsList comps').length ≤ G.n := by
          rw [hfl_eq]
          refine length_le_of_nodup (List.nodup_append.mpr ⟨hfl_nd, h_3, fun a ha b hb hab => ?_⟩) fun v hv => ?_
          · subst hab; exact (h_5 a hb).2.2 ha
          · rcases List.mem_append.mp hv with h | h
            · exact (hcv_mem v h).1
            · exact (h_5 v h).1
        have hr_lt : compsC.length < G.n := by
          have : compsC.length < (compVertsList compsC).length + C.length := by wr_omega
          rw [hfl_eq, List.length_append] at hfl_le'; wr_omega
        have hco_step : (padList (G.n + 1) (compOffList compsC)).set (compsC.length + 1)
            ((compVertsList compsC).length + C.length) = padList (G.n + 1) (compOffList comps') := by
          have h1 := padList_set_append (cap := G.n + 1) (xs := compOffList compsC)
            (v := (compVertsList compsC).length + C.length) (by rw [compOffList_length]; wr_omega)
          rw [compOffList_length] at h1; rw [h1]; congr 1
          refine List.ext_getElem (by simp [compOffList_length, comps']) fun k hk _ => ?_
          simp only [List.length_append, List.length_singleton, compOffList_length] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · rw [List.getElem_append_left (by rw [compOffList_length]; exact hlt)]
            rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
              compOffList_getD (by wr_omega), compOffList_getD (by simp [comps']; wr_omega)]
            have hst : ∀ m ≤ compsC.length, start (fun j => compsC.getD j []) m =
                start (fun j => comps'.getD j []) m := by
              intro m; induction m with
              | zero => intro _; simp [start]
              | succ m ih =>
                intro hm; rw [start_succ, start_succ, ih (by wr_omega)]
                dsimp only [comps']; rw [List.getD_append _ _ _ _ (by wr_omega)]
            exact hst k (by wr_omega)
          · rw [List.getElem_append_right (by rw [compOffList_length])]
            simp only [compOffList_length, Nat.sub_self, List.getElem_singleton]
            rw [← List.getD_eq_getElem _ 0, compOffList_getD (by simp [comps'])]
            simp only [comps', List.length_append, List.length_singleton]
            rw [start_succ, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
            have hst : start (fun j => (compsC ++ [C]).getD j []) compsC.length = (compVertsList compsC).length := by
              rw [compVertsList_length]
              have h : ∀ m ≤ compsC.length, start (fun j => (compsC ++ [C]).getD j []) m =
                  start (fun j => compsC.getD j []) m := by
                intro m; induction m with
                | zero => intro _; simp [start]
                | succ m ih =>
                  intro hm; rw [start_succ, start_succ, ih (by wr_omega), List.getD_append _ _ _ _ (by wr_omega)]
              exact h compsC.length le_rfl
            rw [hst]
        sep_step -- seq_assoc
        sep_step -- r := r + 1
        subst hr htl
        sep_step -- mem[compOffP + r] := tl
        rw [hco_step, ← hfl_eq]
        have hinv_next : FindCompsInv G X (y + 1) vis' comps' := {
          s_le := by wr_omega
          vis_len := h_1
          comps_r := by simp [comps']; wr_omega
          comps_nonempty := fun i hi => by
            simp only [comps', List.length_append, List.length_singleton] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getD_append _ _ _ _ hlt]; exact hinv.comps_nonempty i hlt
            · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]; exact h_2
          comps_nd := fun i hi => by
            simp only [comps', List.length_append, List.length_singleton] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getD_append _ _ _ _ hlt]; exact hinv.comps_nd i hlt
            · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]; exact h_3
          comps_mem := fun i hi v hv => by
            simp only [comps', List.length_append, List.length_singleton] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getD_append _ _ _ _ hlt] at hv; exact hinv.comps_mem i hlt v hv
            · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hv
              exact ⟨(h_5 v hv).1, (h_5 v hv).2.1⟩
          comps_disj := fun i hi j hj hij => by
            simp only [comps', List.length_append, List.length_singleton] at hi hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
            · rw [List.getD_append _ _ _ _ hi', List.getD_append _ _ _ _ hj']; exact hinv.comps_disj i hi' j hj' hij
            · rw [List.getD_append _ _ _ _ hi', List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
              rw [Finset.disjoint_left]; intro v hv1 hv2
              have h1 : v ∈ compVertsList compsC := by
                rw [compVertsList_eq_targets]; exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi', List.mem_toFinset.mp hv1⟩
              exact (h_5 v (List.mem_toFinset.mp hv2)).2.2 h1
            · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero, List.getD_append _ _ _ _ hj']
              rw [Finset.disjoint_left]; intro v hv1 hv2
              have h2 : v ∈ compVertsList compsC := by
                rw [compVertsList_eq_targets]; exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj', List.mem_toFinset.mp hv2⟩
              exact (h_5 v (List.mem_toFinset.mp hv1)).2.2 h2
            · exact absurd rfl hij
          comps_closed := fun i hi u hu v hv hvX huv => by
            simp only [comps', List.length_append, List.length_singleton] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getD_append _ _ _ _ hlt] at hu ⊢; exact hinv.comps_closed i hlt u hu v hv hvX huv
            · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hu ⊢
              exact h_7 u hu v hv hvX huv
          comps_conn := fun i hi => by
            simp only [comps', List.length_append, List.length_singleton] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getD_append _ _ _ _ hlt]; exact hinv.comps_conn i hlt
            · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]; exact h_8
          covered := fun v hv hvX => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
            · obtain ⟨i, hi, hvi⟩ := hinv.covered v hlt hvX
              exact ⟨i, by simp [comps']; wr_omega, by rw [List.getD_append _ _ _ _ hi]; exact hvi⟩
            · exact ⟨compsC.length, by simp [comps'], by rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]; exact h_4⟩
          vis_iff := fun v hv => by rw [hfl_eq]; exact h_6 v hv
        }
        have hcl_next : compsC.length + 1 = comps'.length := by simp [comps']
        have hfl_next : (compVertsList compsC).length + C.length = (compVertsList comps').length := by
          rw [hfl_eq, List.length_append]
        rw [hcl_next, hfl_next]
        sep_step
      · -- Already visited `y`: skip!
        have hinv_next : FindCompsInv G X (y + 1) visC compsC := {
          s_le := by wr_omega
          vis_len := hinv.vis_len
          comps_r := hinv.comps_r
          comps_nonempty := hinv.comps_nonempty
          comps_nd := hinv.comps_nd
          comps_mem := hinv.comps_mem
          comps_disj := hinv.comps_disj
          comps_closed := hinv.comps_closed
          comps_conn := hinv.comps_conn
          covered := fun v hv hvX => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
            · exact hinv.covered v hlt hvX
            · rcases (hinv.vis_iff v hhi).mp hcond with hX | hfl
              · exact absurd hX hvX
              · rw [compVertsList_eq_targets] at hfl
                simp only [targets, List.mem_flatMap, List.mem_range] at hfl
                exact hfl
          vis_iff := hinv.vis_iff
        }
        sep_step
        sep_step
    · -- Loop 2 finished (`y = G.n`):
      have hc1 := hinv.comps_r
      have hc2 := hinv.comps_nonempty
      have hc3 := hinv.comps_nd
      have hc4 := hinv.comps_mem
      have hc5 := hinv.comps_disj
      have hc6 := hinv.covered
      have hc7 := hinv.comps_closed
      have hc8 := hinv.comps_conn
      sep_apply Assn.list_le_block hinv.vis_len
      sep_run

/-! ### Procedure 6: `folioApexPrepGlobal` -/

/-- Workspace (in words) of `folioApexPrepGlobal`. -/
def folioApexPrepGlobalSpace (n m : ℕ) : ℕ :=
  9 * n + 13 * m + 16

/-- Time-credit budget of `folioApexPrepGlobal`. -/
def folioApexPrepGlobalCost (n m a : ℕ) : ℕ :=
  800 * n + 950 * m + 80 * a + 1600

/-- Global preprocessing of the apex-or-folio step of Lemma 14.1: builds simple shadow `G_simp`,
incidence arrays `(oSG, nbSG)`, `inX_G`, `xIdx`, oriented `xEdges` (`mX ≤ min (a^2) m`),
connected-component partition `(compOffP, compVP, r)`, and allocates reusable `locIdP[0 .. n - 1]`.
Writes 10 header fields at `h .. h + 9` and returns `endPtr`. -/
wram_def folioApexPrepGlobal (pInc pShadow pBuildInX pExtX pFindComps : ℕ) (gPtr, xPtr, a, h) {
  n := mem[gPtr]
  m := mem[gPtr + 1]
  hp1 := pInc(gPtr, h + 10)
  hp2 := pShadow(h + 10, h + 10 + n + 1, h + 10 + n + 1 + m + m, n, m, hp1)
  hp3 := pInc(hp1, hp2)
  inXP := hp3
  xIdxP := inXP + n
  xEdgesP := xIdxP + n
  visP := xEdgesP + m + m
  compOffP := visP + n
  compVP := compOffP + n + 1
  locIdP := compVP + n
  _z1 := pBuildInX(xPtr, a, inXP, xIdxP)
  mX := pExtX(hp1, inXP, xIdxP, xEdgesP)
  r := pFindComps(hp2, hp2 + n + 1, inXP, n, visP, compOffP, compVP)
  mem[h] := inXP
  mem[h + 1] := xIdxP
  mem[h + 2] := hp2
  mem[h + 3] := hp2 + n + 1
  mem[h + 4] := xEdgesP
  mem[h + 5] := mX
  mem[h + 6] := compOffP
  mem[h + 7] := compVP
  mem[h + 8] := r
  mem[h + 9] := locIdP
  return locIdP + n
}

private lemma incAssn_le_block_cb {h : ℕ} {G : Graph} (hG : G.IsValid) :
    incAssn h (h + G.n + 1) (h + G.n + 1 + (G.m + G.m)) G ≤
    Assn.block h (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  rw [incAssn_eq_lists]
  have h1 : (offsets G.n (incNbrList G)).length = G.n + 1 := length_offsets ..
  have h2 : (targets G.n (incNbrList G)).length = G.m + G.m := by
    rw [length_targets, start_incNbrList_eq hG]
  have h3 : (targets G.n (incEidList G)).length = G.m + G.m := by
    rw [length_targets, start_incEidList_eq, start_incNbrList_eq hG]
  calc Assn.list h (offsets G.n (incNbrList G)) *
        Assn.list (h + G.n + 1) (targets G.n (incNbrList G)) *
        Assn.list (h + G.n + 1 + (G.m + G.m)) (targets G.n (incEidList G))
      ≤ Assn.block h (G.n + 1) * Assn.block (h + G.n + 1) (G.m + G.m) *
        Assn.block (h + G.n + 1 + (G.m + G.m)) (G.m + G.m) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block h1) (Assn.list_le_block h2))
          (Assn.list_le_block h3)
    _ = Assn.block h (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
        rw [show h + G.n + 1 = h + (G.n + 1) by wr_omega, ← Assn.block_add,
          show h + (G.n + 1) + (G.m + G.m) = h + (G.n + 1 + (G.m + G.m)) by wr_omega, ← Assn.block_add]

private lemma simpleShadow_parts_le_block_cb {h : ℕ} {G G' : Graph} {origE : List ℕ}
    (hm : G'.m ≤ G.m) (horig : origE.length = G'.m) :
    Assn.list h G'.encode *
      Assn.block (h + 1 + 1 + (G'.m + G'.m)) (G.m + G.m - (G'.m + G'.m)) *
      Assn.list (h + 1 + 1 + (G.m + G.m)) origE *
      Assn.block (h + 1 + 1 + (G.m + G.m) + G'.m) (G.m - G'.m) *
      Assn.block (h + 1 + 1 + (G.m + G.m) + G.m) G.n ≤
    Assn.block h (1 + 1 + (G.m + G.m) + G.m + G.n) := by
  have henc : G'.encode.length = 1 + 1 + (G'.m + G'.m) := by
    have := graph_encode_length G'; wr_omega
  calc Assn.list h G'.encode *
        Assn.block (h + 1 + 1 + (G'.m + G'.m)) (G.m + G.m - (G'.m + G'.m)) *
        Assn.list (h + 1 + 1 + (G.m + G.m)) origE *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G'.m) (G.m - G'.m) *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.m) G.n
      ≤ Assn.block h (1 + 1 + (G'.m + G'.m)) *
        Assn.block (h + 1 + 1 + (G'.m + G'.m)) (G.m + G.m - (G'.m + G'.m)) *
        Assn.block (h + 1 + 1 + (G.m + G.m)) G'.m *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G'.m) (G.m - G'.m) *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.m) G.n :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.list_le_block henc) le_rfl) (Assn.list_le_block horig)) le_rfl) le_rfl
    _ = Assn.block h (1 + 1 + (G.m + G.m) + G.m + G.n) := by
        rw [show h + 1 + 1 + (G'.m + G'.m) = h + (1 + 1 + (G'.m + G'.m)) by wr_omega, ← Assn.block_add,
          show 1 + 1 + (G'.m + G'.m) + (G.m + G.m - (G'.m + G'.m)) = 1 + 1 + (G.m + G.m) by wr_omega,
          show h + 1 + 1 + (G.m + G.m) = h + (1 + 1 + (G.m + G.m)) by wr_omega, ← Assn.block_add,
          show h + (1 + 1 + (G.m + G.m)) + G'.m = h + (1 + 1 + (G.m + G.m) + G'.m) by wr_omega, ← Assn.block_add,
          show 1 + 1 + (G.m + G.m) + G'.m + (G.m - G'.m) = 1 + 1 + (G.m + G.m) + G.m by wr_omega,
          show h + (1 + 1 + (G.m + G.m)) + G.m = h + (1 + 1 + (G.m + G.m) + G.m) by wr_omega, ← Assn.block_add]

/-- Specification of `folioApexPrepGlobal`. -/
public def folioApexPrepGlobalSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, X, rem) args => ⨆ (gPtr : ℕ) (xPtr : ℕ) (h : ℕ),
    ⌜args = [gPtr, xPtr, X.length, h] ∧
      10 < 2 ^ w ∧ G.IsValid ∧ X.Nodup ∧ (∀ x ∈ X, x < G.n) ∧
      gPtr + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧
      h + folioApexPrepGlobalSpace G.n G.m + rem < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.list xPtr X *
    Assn.free h (folioApexPrepGlobalSpace G.n G.m + rem) *
    $ (folioApexPrepGlobalCost G.n G.m X.length : ℤ)
  post := fun (G, X, rem) args ret =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (h : ℕ) (gd : FolioApexGlobalData G X)
      (inXP : ℕ) (xIdxP : ℕ) (oSG : ℕ) (nbSG : ℕ) (xEdgesP : ℕ)
      (compOffP : ℕ) (compVP : ℕ) (locIdP : ℕ),
    ⌜args = [gPtr, xPtr, X.length, h] ∧
      h + 10 ≤ oSG ∧ nbSG = oSG + G.n + 1 ∧
      nbSG + start (incNbrList gd.G_simp) G.n ≤ inXP ∧
      xIdxP = inXP + G.n ∧ xEdgesP = xIdxP + G.n ∧
      xEdgesP + 2 * gd.xEdges.length ≤ compOffP ∧
      compVP = compOffP + G.n + 1 ∧ locIdP = compVP + G.n ∧
      ret = locIdP + G.n ∧ ret ≤ h + folioApexPrepGlobalSpace G.n G.m⌝ *
    Assn.list gPtr G.encode *
    Assn.list xPtr X *
    (h ↦ inXP) * (h + 1 ↦ xIdxP) * (h + 2 ↦ oSG) * (h + 3 ↦ nbSG) *
    (h + 4 ↦ xEdgesP) * (h + 5 ↦ gd.xEdges.length) *
    (h + 6 ↦ compOffP) * (h + 7 ↦ compVP) * (h + 8 ↦ gd.comps.length) * (h + 9 ↦ locIdP) *
    Assn.block (h + 10) (oSG - (h + 10)) *
    Assn.adj oSG nbSG G.n (incNbrList gd.G_simp) *
    Assn.block (nbSG + start (incNbrList gd.G_simp) G.n) (inXP - (nbSG + start (incNbrList gd.G_simp) G.n)) *
    Assn.list inXP gd.inX_G *
    Assn.list xIdxP gd.xIdx *
    Assn.list xEdgesP (edgeCells gd.xEdges) *
    Assn.block (xEdgesP + 2 * gd.xEdges.length) (compOffP - (xEdgesP + 2 * gd.xEdges.length)) *
    Assn.list compOffP (padList (G.n + 1) (compOffList gd.comps)) *
    Assn.list compVP (padList G.n (compVertsList gd.comps)) *
    Assn.block locIdP G.n *
    Assn.free ret rem

/-- Fold all live arrays and gap blocks produced by `folioApexPrepGlobal` into one contiguous
`Assn.block`. -/
public lemma folioApexPrepGlobal_post_le_block {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X)
    {h inXP xIdxP oSG nbSG xEdgesP compOffP compVP locIdP ret : ℕ}
    (ho : h + 10 ≤ oSG) (hnb : nbSG = oSG + G.n + 1)
    (hin : nbSG + start (incNbrList gd.G_simp) G.n ≤ inXP)
    (hxi : xIdxP = inXP + G.n) (hxe : xEdgesP = xIdxP + G.n)
    (hco : xEdgesP + 2 * gd.xEdges.length ≤ compOffP)
    (hcv : compVP = compOffP + G.n + 1) (hloc : locIdP = compVP + G.n)
    (hret : ret = locIdP + G.n) :
    (h ↦ inXP) * (h + 1 ↦ xIdxP) * (h + 2 ↦ oSG) * (h + 3 ↦ nbSG) *
    (h + 4 ↦ xEdgesP) * (h + 5 ↦ gd.xEdges.length) *
    (h + 6 ↦ compOffP) * (h + 7 ↦ compVP) * (h + 8 ↦ gd.comps.length) * (h + 9 ↦ locIdP) *
    Assn.block (h + 10) (oSG - (h + 10)) *
    Assn.adj oSG nbSG G.n (incNbrList gd.G_simp) *
    Assn.block (nbSG + start (incNbrList gd.G_simp) G.n) (inXP - (nbSG + start (incNbrList gd.G_simp) G.n)) *
    Assn.list inXP gd.inX_G *
    Assn.list xIdxP gd.xIdx *
    Assn.list xEdgesP (edgeCells gd.xEdges) *
    Assn.block (xEdgesP + 2 * gd.xEdges.length) (compOffP - (xEdgesP + 2 * gd.xEdges.length)) *
    Assn.list compOffP (padList (G.n + 1) (compOffList gd.comps)) *
    Assn.list compVP (padList G.n (compVertsList gd.comps)) *
    Assn.block locIdP G.n ≤
    Assn.block h (ret - h) := by
  have h10 : (h ↦ inXP) * (h + 1 ↦ xIdxP) * (h + 2 ↦ oSG) * (h + 3 ↦ nbSG) *
      (h + 4 ↦ xEdgesP) * (h + 5 ↦ gd.xEdges.length) *
      (h + 6 ↦ compOffP) * (h + 7 ↦ compVP) * (h + 8 ↦ gd.comps.length) * (h + 9 ↦ locIdP) ≤
      Assn.block h 10 := by
    have hL : Assn.list h [inXP, xIdxP, oSG, nbSG, xEdgesP, gd.xEdges.length,
        compOffP, compVP, gd.comps.length, locIdP] =
        (h ↦ inXP) * (h + 1 ↦ xIdxP) * (h + 2 ↦ oSG) * (h + 3 ↦ nbSG) *
        (h + 4 ↦ xEdgesP) * (h + 5 ↦ gd.xEdges.length) *
        (h + 6 ↦ compOffP) * (h + 7 ↦ compVP) * (h + 8 ↦ gd.comps.length) * (h + 9 ↦ locIdP) := by
      simp [Assn.list, mul_assoc]
    rw [← hL]; exact Assn.list_le_block rfl
  have hadj : Assn.adj oSG nbSG G.n (incNbrList gd.G_simp) ≤
      Assn.block oSG (G.n + 1 + start (incNbrList gd.G_simp) G.n) := by
    rw [← adj_eq]
    calc Assn.list oSG (offsets G.n (incNbrList gd.G_simp)) *
          Assn.list nbSG (targets G.n (incNbrList gd.G_simp))
        ≤ Assn.block oSG (G.n + 1) * Assn.block nbSG (start (incNbrList gd.G_simp) G.n) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets ..))
            (Assn.list_le_block (length_targets ..))
      _ = Assn.block oSG (G.n + 1 + start (incNbrList gd.G_simp) G.n) := by
          rw [hnb, show oSG + G.n + 1 = oSG + (G.n + 1) by wr_omega, ← Assn.block_add]
  have hco_len : (padList (G.n + 1) (compOffList gd.comps)).length = G.n + 1 :=
    length_padList (by rw [compOffList_length]; have := gd.hComps_r; wr_omega)
  have hcv_len : (padList G.n (compVertsList gd.comps)).length = G.n :=
    length_padList gd.sum_comp_len_le
  have hxe_len : (edgeCells gd.xEdges).length = 2 * gd.xEdges.length := by
    rw [length_edgeCells]; wr_omega
  have hstep :
      (h ↦ inXP) * (h + 1 ↦ xIdxP) * (h + 2 ↦ oSG) * (h + 3 ↦ nbSG) *
      (h + 4 ↦ xEdgesP) * (h + 5 ↦ gd.xEdges.length) *
      (h + 6 ↦ compOffP) * (h + 7 ↦ compVP) * (h + 8 ↦ gd.comps.length) * (h + 9 ↦ locIdP) *
      Assn.block (h + 10) (oSG - (h + 10)) *
      Assn.adj oSG nbSG G.n (incNbrList gd.G_simp) *
      Assn.block (nbSG + start (incNbrList gd.G_simp) G.n) (inXP - (nbSG + start (incNbrList gd.G_simp) G.n)) *
      Assn.list inXP gd.inX_G *
      Assn.list xIdxP gd.xIdx *
      Assn.list xEdgesP (edgeCells gd.xEdges) *
      Assn.block (xEdgesP + 2 * gd.xEdges.length) (compOffP - (xEdgesP + 2 * gd.xEdges.length)) *
      Assn.list compOffP (padList (G.n + 1) (compOffList gd.comps)) *
      Assn.list compVP (padList G.n (compVertsList gd.comps)) *
      Assn.block locIdP G.n ≤
      Assn.block h 10 *
      Assn.block (h + 10) (oSG - (h + 10)) *
      Assn.block oSG (G.n + 1 + start (incNbrList gd.G_simp) G.n) *
      Assn.block (nbSG + start (incNbrList gd.G_simp) G.n) (inXP - (nbSG + start (incNbrList gd.G_simp) G.n)) *
      Assn.block inXP G.n *
      Assn.block xIdxP G.n *
      Assn.block xEdgesP (2 * gd.xEdges.length) *
      Assn.block (xEdgesP + 2 * gd.xEdges.length) (compOffP - (xEdgesP + 2 * gd.xEdges.length)) *
      Assn.block compOffP (G.n + 1) *
      Assn.block compVP G.n *
      Assn.block locIdP G.n :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le h10 le_rfl) hadj) le_rfl)
          (Assn.list_le_block gd.hinX_len)) (Assn.list_le_block gd.hxIdx_len))
        (Assn.list_le_block hxe_len)) le_rfl) (Assn.list_le_block hco_len))
      (Assn.list_le_block hcv_len)) le_rfl
  refine hstep.trans (le_of_eq ?_)
  have blk_m : ∀ {a b k : ℕ}, a ≤ b → Assn.block a (b - a) * Assn.block b k = Assn.block a (b + k - a) := by
    intro a b k hab
    have h := Assn.block_add a (b - a) k
    rw [Nat.add_sub_of_le hab] at h
    rw [← h]; congr 1; wr_omega
  have m1 : Assn.block h 10 * Assn.block (h + 10) (oSG - (h + 10)) = Assn.block h (oSG - h) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  have m2 : Assn.block h (oSG - h) * Assn.block oSG (G.n + 1 + start (incNbrList gd.G_simp) G.n) =
      Assn.block h (nbSG + start (incNbrList gd.G_simp) G.n - h) := by
    rw [blk_m (by wr_omega)]; congr 1; wr_omega
  have m3 : Assn.block h (nbSG + start (incNbrList gd.G_simp) G.n - h) *
      Assn.block (nbSG + start (incNbrList gd.G_simp) G.n) (inXP - (nbSG + start (incNbrList gd.G_simp) G.n)) =
      Assn.block h (inXP - h) := by
    rw [blk_m (by wr_omega)]; congr 1; wr_omega
  have m4 : Assn.block h (inXP - h) * Assn.block inXP G.n = Assn.block h (xIdxP - h) := by
    rw [blk_m (by wr_omega)]; congr 1; wr_omega
  have m5 : Assn.block h (xIdxP - h) * Assn.block xIdxP G.n = Assn.block h (xEdgesP - h) := by
    rw [blk_m (by wr_omega)]; congr 1; wr_omega
  have m6 : Assn.block h (xEdgesP - h) * Assn.block xEdgesP (2 * gd.xEdges.length) =
      Assn.block h (xEdgesP + 2 * gd.xEdges.length - h) := by
    rw [blk_m (by wr_omega)]
  have m7 : Assn.block h (xEdgesP + 2 * gd.xEdges.length - h) *
      Assn.block (xEdgesP + 2 * gd.xEdges.length) (compOffP - (xEdgesP + 2 * gd.xEdges.length)) =
      Assn.block h (compOffP - h) := by
    rw [blk_m (by wr_omega)]; congr 1; wr_omega
  have m8 : Assn.block h (compOffP - h) * Assn.block compOffP (G.n + 1) = Assn.block h (compVP - h) := by
    rw [blk_m (by wr_omega)]; congr 1; wr_omega
  have m9 : Assn.block h (compVP - h) * Assn.block compVP G.n = Assn.block h (locIdP - h) := by
    rw [blk_m (by wr_omega)]; congr 1; wr_omega
  have m10 : Assn.block h (locIdP - h) * Assn.block locIdP G.n = Assn.block h (ret - h) := by
    rw [blk_m (by wr_omega)]; congr 1; wr_omega
  rw [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]

set_option maxHeartbeats 1200000 in
theorem folioApexPrepGlobal_meets {w : ℕ} {prog : Program} {f pInc pShadow pBuildInX pExtX pFindComps : ℕ}
    (hp : prog.procs[f]? = some (folioApexPrepGlobal pInc pShadow pBuildInX pExtX pFindComps))
    (hInc : Meets w prog pInc ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hShadow : Meets w prog pShadow ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m))
    (hBuildInX : Meets w prog pBuildInX (folioApexBuildInXSpec w))
    (hExtX : Meets w prog pExtX (folioApexExtractXEdgesSpec w))
    (hFindComps : Meets w prog pFindComps (folioApexFindCompsSpec w)) :
    Meets w prog f (folioApexPrepGlobalSpec w) := by
  sep_enter ⟨G, X, rem⟩ with h10 hG hX_nd hX_lt hgF hxF hhF
  have hEnc_len : G.encode.length = 2 + 2 * G.m := graph_encode_length G
  have hhF_exp : h + (9 * G.n + 13 * G.m + 16) + rem < 2 ^ w := hhF
  wr_set s1 := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  wr_set s2 := 1 + 1 + (G.m + G.m) + G.m + G.n
  sep_apply list_encode_eq gPtr G
  sep_step; sep_step -- n, m
  sep_apply (list_encode_eq gPtr G).symm
  -- Split `10 + s1 + s2` from `folioApexPrepGlobalSpace G.n G.m + rem`:
  have hsp_eq : folioApexPrepGlobalSpace G.n G.m + rem =
      10 + (s1 + (s2 + (7 * G.n + 6 * G.m + 3 + rem))) := by
    unfold folioApexPrepGlobalSpace; dsimp only [s1, s2]; wr_omega
  rw [hsp_eq]
  sep_apply Assn.free_add' h 10 (s1 + (s2 + (7 * G.n + 6 * G.m + 3 + rem)))
  sep_apply Assn.free_add' (h + 10) s1 (s2 + (7 * G.n + 6 * G.m + 3 + rem))
  sep_apply Assn.free_add' (h + 10 + s1) s2 (7 * G.n + 6 * G.m + 3 + rem)
  apply se_pull_free_to_tank_cb (a := h + 10) (n := s1)
  sep_step from (G, 0) -- hp1 := pInc(gPtr, h + 10)
  subst hhp1
  sep_apply tank_zero_eq_one_cb
  apply se_pull_free_to_tank_cb (a := h + 10 + s1) (n := s2)
  sep_step from (G, 0) -- hp2 := pShadow(...)
  subst hhp2
  sep_apply tank_zero_eq_one_cb
  -- Unpack `simpleShadowAssn (h + 10 + s1) G`:
  sep_apply simpleShadowAssn_unfold_cb (h + 10 + s1) G
  have hSh : IsSimpleShadow G G_simp origE := by assumption
  have hSm_le : G_simp.m ≤ G.m := by assumption
  obtain ⟨hSn, hSsimple, hSadj, horigE_len, _, _⟩ := hSh
  have hSval : G_simp.IsValid := hSsimple.1
  have hX_lt_S : ∀ x ∈ X, x < G_simp.n := fun x hx => hSn.symm ▸ hX_lt x hx
  -- Now call `incBuild` on `G_simp`:
  wr_set s3 := G.n + 1 + (G_simp.m + G_simp.m) + (G_simp.m + G_simp.m)
  have hs3_le : s3 ≤ G.n + 1 + 4 * G.m := by dsimp only [s3]; wr_omega
  have hstartS_simp : start (incNbrList G_simp) G_simp.n = 2 * G_simp.m := by
    rw [start_incNbrList_eq hSsimple.1]; wr_omega
  have hstartS : start (incNbrList G_simp) G.n = 2 * G_simp.m := by
    rw [← hSn, hstartS_simp]
  have hs123_lt : h + 10 + s1 + s2 + s3 + 6 * G.n + 2 * G.m + 1 + rem < 2 ^ w := by
    dsimp only [s1, s2, s3]; wr_omega
  have hnbS_lt : h + 10 + s1 + s2 + G_simp.n + 1 + start (incNbrList G_simp) G_simp.n < 2 ^ w := by
    rw [hstartS_simp]; dsimp only [s1, s2]; wr_omega
  have hrem3 : 7 * G.n + 6 * G.m + 3 + rem =
      s3 + (G.n + (G.n + (2 * G.m + (G.n + ((G.n + 1) + (G.n + (G.n + (4 * G.m - 4 * G_simp.m + 1 + rem)))))))) := by
    dsimp only [s3]; wr_omega
  rw [hrem3]
  sep_apply Assn.free_add' (h + 10 + s1 + s2) s3 (G.n + (G.n + (2 * G.m + (G.n + ((G.n + 1) + (G.n + (G.n + (4 * G.m - 4 * G_simp.m + 1 + rem))))))))
  apply se_pull_free_to_tank_cb (a := h + 10 + s1 + s2) (n := s3)
  rw [show s3 = G_simp.n + 1 + (G_simp.m + G_simp.m) + (G_simp.m + G_simp.m) by dsimp only [s3]; rw [hSn]]
  have hinc2_lt : h + 10 + s1 + s2 + G_simp.n + 1 + (G_simp.m + G_simp.m) + (G_simp.m + G_simp.m) < 2 ^ w := by
    dsimp only [s1, s2]; wr_omega
  sep_step from (G_simp, 0) -- hp3 := pInc(hp1, hp2)
  subst hhp3
  sep_apply tank_zero_eq_one_cb
  rw [show G_simp.n + 1 + (G_simp.m + G_simp.m) + (G_simp.m + G_simp.m) = s3 by dsimp only [s3]; rw [hSn]]
  -- Split remaining arrays from `hp3`:
  wr_set hp3_0 := h + 10 + s1 + s2 + s3
  sep_apply Assn.free_add' hp3_0 G.n (G.n + (2 * G.m + (G.n + ((G.n + 1) + (G.n + (G.n + (4 * G.m - 4 * G_simp.m + 1 + rem)))))))
  sep_apply Assn.free_add' (hp3_0 + G.n) G.n (2 * G.m + (G.n + ((G.n + 1) + (G.n + (G.n + (4 * G.m - 4 * G_simp.m + 1 + rem))))))
  sep_apply Assn.free_add' (hp3_0 + G.n + G.n) (2 * G.m) (G.n + ((G.n + 1) + (G.n + (G.n + (4 * G.m - 4 * G_simp.m + 1 + rem)))))
  sep_apply Assn.free_add' (hp3_0 + G.n + G.n + 2 * G.m) G.n ((G.n + 1) + (G.n + (G.n + (4 * G.m - 4 * G_simp.m + 1 + rem))))
  sep_apply Assn.free_add' (hp3_0 + G.n + G.n + 2 * G.m + G.n) (G.n + 1) (G.n + (G.n + (4 * G.m - 4 * G_simp.m + 1 + rem)))
  sep_apply Assn.free_add' (hp3_0 + G.n + G.n + 2 * G.m + G.n + (G.n + 1)) G.n (G.n + (4 * G.m - 4 * G_simp.m + 1 + rem))
  sep_apply Assn.free_add' (hp3_0 + G.n + G.n + 2 * G.m + G.n + (G.n + 1) + G.n) G.n (4 * G.m - 4 * G_simp.m + 1 + rem)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- pointers
  have hinXP_eq : inXP = hp3_0 := by dsimp only [hp3_0, s1, s2, s3]; wr_omega
  rw [hinXP_eq] at hxIdxP ⊢
  subst hinXP_eq hxIdxP hxEdgesP hvisP hcompOffP hcompVP hlocIdP
  clear hinXP
  -- Call `folioApexBuildInX`:
  sep_step from (G.n, X)
  wr_set inX_G := mkInXArr G.n X X.length
  wr_set xIdx := mkXIdxArr G.n X X.length
  have hinL : inX_G.length = G.n := mkInXArr_length ..
  have hxiL : xIdx.length = G.n := mkXIdxArr_length ..
  have hinLS : inX_G.length = G_simp.n := hSn.symm ▸ hinL
  have hxiLS : xIdx.length = G_simp.n := hSn.symm ▸ hxiL
  have hinIff : ∀ v < G.n, inX_G.getD v 0 = if v ∈ X then 1 else 0 := fun v hv => by
    simpa [List.take_length] using mkInXArr_getD hX_lt le_rfl hv
  have hxiAt : ∀ i < X.length, xIdx.getD (X.getD i 0) 0 = i := fun i hi =>
    mkXIdxArr_getD hX_nd hX_lt le_rfl hi
  -- Call `folioApexExtractXEdges`:
  have hSenc_len : G_simp.encode.length = 2 + 2 * G_simp.m := graph_encode_length G_simp
  sep_step from (G_simp, inX_G, xIdx, G.m)
  subst hmX
  wr_set xEdges := extractXEdgesList G_simp inX_G xIdx
  obtain ⟨hxe_ok, hxe_nd, hxe_adj, hxe_m, hxe_aa⟩ :=
    xEdges_properties hX_nd hX_lt hSn hSsimple hSadj hinIff hxiAt
  -- Unpack `incAssn` of `G_simp` into `Assn.adj` + edge-id list:
  sep_apply incAssn_eq_lists (h + 10 + s1 + s2) (h + 10 + s1 + s2 + G_simp.n + 1)
    (h + 10 + s1 + s2 + G_simp.n + 1 + (G_simp.m + G_simp.m)) G_simp
  sep_apply adj_eq (h + 10 + s1 + s2) (h + 10 + s1 + s2 + G_simp.n + 1) G_simp.n (incNbrList G_simp)
  -- Call `folioApexFindComps` on `G_simp`:
  have hinIffS : ∀ v < G_simp.n, inX_G.getD v 0 = if v ∈ X then 1 else 0 := fun v hv => hinIff v (hSn ▸ hv)
  sep_step from (G_simp, X, inX_G)
  -- Assemble `FolioApexGlobalData G X`:
  let gd : FolioApexGlobalData G X := {
    G_simp := G_simp
    inX_G := inX_G
    xIdx := xIdx
    xEdges := xEdges
    comps := comps
    hValid := hG
    hX_nd := hX_nd
    hX_lt := hX_lt
    hSimp_n := hSn
    hSimp_simple := hSsimple
    hSimp_adj := hSadj
    hSimp_m := hSm_le
    hinX_len := hinL
    hinX_iff := hinIff
    hxIdx_len := hxiL
    hxIdx_at := hxiAt
    hxEdges_ok := hxe_ok
    hxEdges_sym2_nd := hxe_nd
    hxEdges_adj := hxe_adj
    hxEdges_le_m := hxe_m
    hxEdges_le_aa := hxe_aa
    hComps_r := by wr_omega
    hComps_nonempty := h_5
    hComps_nd := h_7
    hComps_mem := fun i hi v hv => ⟨hSn ▸ (h_8 i hi v hv).1, (h_8 i hi v hv).2⟩
    hComps_disj := h_9
    hComps_cover := fun v hv hvX => h_10 v (hSn.symm ▸ hv) hvX
    hComps_closed := fun i hi u hu v hv hvX huv =>
      h_11 i hi u hu v (hSn.symm ▸ hv) hvX (hSadj.symm ▸ huv)
    hComps_conn := fun i hi => by
      have hconn := h_12 i hi
      unfold Graph.IsConnectedSet at hconn ⊢; rwa [← hSadj]
  }
  -- Write the 10 header cells at `h .. h + 9`:
  have h10_sp : Assn.free h 10 =
      (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) *
      (h + 5 ↦ 0) * (h + 6 ↦ 0) * (h + 7 ↦ 0) * (h + 8 ↦ 0) * (h + 9 ↦ 0) := by
    simp [Assn.free, Assn.list, mul_assoc]
  sep_apply h10_sp
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- Split trailing free space into `rem` + leftover (absorbed into `gc`):
  wr_set endP := hp3_0 + G.n + G.n + 2 * G.m + G.n + (G.n + 1) + G.n + G.n
  rw [show 4 * G.m - 4 * G_simp.m + 1 + rem = rem + (4 * G.m - 4 * G_simp.m + 1) by wr_omega]
  sep_apply Assn.free_add' endP rem (4 * G.m - 4 * G_simp.m + 1)
  sep_apply free_le_block_cb (hp3_0 + G.n + G.n + 2 * G.m + G.n + (G.n + 1) + G.n) G.n
  have hxe_le_m : xEdges.length ≤ G.m := hxe_m.trans hSm_le
  -- Fold the 3 gap regions into contiguous `Assn.block`s:
  sep_apply incAssn_le_block_cb (h := h + 10) hG
  sep_apply simpleShadow_parts_le_block_cb (h := h + 10 + s1) hSm_le horigE_len
  have hgap1 : Assn.block (h + 10) s1 * Assn.block (h + 10 + s1) s2 =
      Assn.block (h + 10) (h + 10 + s1 + s2 - (h + 10)) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  sep_apply hgap1
  have heid_len : (targets G_simp.n (incEidList G_simp)).length = G_simp.m + G_simp.m := by
    rw [length_targets, start_incEidList_eq, start_incNbrList_eq hSsimple.1]
  have hgap2 : Assn.list (h + 10 + s1 + s2 + G_simp.n + 1 + (G_simp.m + G_simp.m))
      (targets G_simp.n (incEidList G_simp)) ≤
      Assn.block (h + 10 + s1 + s2 + G.n + 1 + start (incNbrList G_simp) G.n)
        (hp3_0 - (h + 10 + s1 + s2 + G.n + 1 + start (incNbrList G_simp) G.n)) := by
    have ha : h + 10 + s1 + s2 + G_simp.n + 1 + (G_simp.m + G_simp.m) =
        h + 10 + s1 + s2 + G.n + 1 + start (incNbrList G_simp) G.n := by wr_omega
    rw [← ha]
    have hb : hp3_0 - (h + 10 + s1 + s2 + G_simp.n + 1 + (G_simp.m + G_simp.m)) = G_simp.m + G_simp.m := by
      dsimp only [hp3_0, s3]; wr_omega
    rw [hb]; exact Assn.list_le_block heid_len
  sep_apply hgap2
  have hgap3 : Assn.block (hp3_0 + G.n + G.n + 2 * xEdges.length) (2 * G.m - 2 * xEdges.length) *
      Assn.block (hp3_0 + G.n + G.n + 2 * G.m) G.n =
      Assn.block (hp3_0 + G.n + G.n + 2 * xEdges.length)
        (hp3_0 + G.n + G.n + 2 * G.m + G.n - (hp3_0 + G.n + G.n + 2 * xEdges.length)) := by
    rw [show hp3_0 + G.n + G.n + 2 * G.m =
        hp3_0 + G.n + G.n + 2 * xEdges.length + (2 * G.m - 2 * xEdges.length) by wr_omega,
      ← Assn.block_add]
    congr 1; wr_omega
  sep_apply hgap3
  rw [hSn]
  sep_step -- return locIdP + n
  sep_exists gPtr, xPtr, h, gd, hp3_0, hp3_0 + G.n, h + 10 + s1 + s2, h + 10 + s1 + s2 + G.n + 1,
    hp3_0 + G.n + G.n, hp3_0 + G.n + G.n + 2 * G.m + G.n,
    hp3_0 + G.n + G.n + 2 * G.m + G.n + (G.n + 1),
    hp3_0 + G.n + G.n + 2 * G.m + G.n + (G.n + 1) + G.n
  all_goals
    try assumption
    try dsimp only [gd] at *
    try dsimp only [endP] at *
    try dsimp only [hp3_0] at *
    try dsimp only [s1, s2, s3, folioApexPrepGlobalSpace, folioApexPrepGlobalCost,
      incBuildCost, simpleShadowCost] at *
    try rw [hstartS]
    wr_omega

/-! ### Procedure 7: `folioApexCompDegSum` -/

/-- Compute `compDegSum G_simp C_i` in `O(|C_i| + 1)` time from `(oSG, compVP, ciStart, ciLen)`. -/
wram_def folioApexCompDegSum (oSG, compVP, ciStart, ciLen) {
  acc := 0
  for j in 0 .. ciLen {
    v := mem[compVP + ciStart + j]
    lo := mem[oSG + v]
    hi := mem[oSG + v + 1]
    acc := acc + (hi - lo)
  }
  return acc
}

def folioApexCompDegSumSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (G_simp, compV, ciStart, ciLen) args =>
    ⨆ (oSG : ℕ) (compVP : ℕ),
    ⌜args = [oSG, compVP, ciStart, ciLen] ∧
      10 < 2 ^ w ∧ G_simp.IsValid ∧
      ciStart + ciLen ≤ compV.length ∧
      (∀ j < ciLen, compV.getD (ciStart + j) 0 < G_simp.n) ∧
      oSG + G_simp.n + 1 < 2 ^ w ∧ compVP + compV.length < 2 ^ w ∧
      compDegSum G_simp ((compV.drop ciStart).take ciLen) < 2 ^ w⌝ *
    Assn.list oSG (offsets G_simp.n (incNbrList G_simp)) *
    Assn.list compVP compV *
    $ ((65 * ciLen + 35 : ℕ) : ℤ)
  post := fun (G_simp, compV, ciStart, ciLen) args ret =>
    ⨆ (oSG : ℕ) (compVP : ℕ),
    let C := (compV.drop ciStart).take ciLen
    ⌜args = [oSG, compVP, ciStart, ciLen] ∧ ret = compDegSum G_simp C⌝ *
    Assn.list oSG (offsets G_simp.n (incNbrList G_simp)) *
    Assn.list compVP compV

theorem folioApexCompDegSum_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexCompDegSum) :
    Meets w prog f (folioApexCompDegSumSpec w) := by
  sep_enter ⟨G_simp, compV, ciStart, ciLen⟩ with h10 hG hci hlt hoF hcvF hmF
  wr_set C := (compV.drop ciStart).take ciLen
  have hC_len : C.length = ciLen := by simp [C]; wr_omega
  have hlo_len := length_offsets G_simp.n (incNbrList G_simp)
  sep_step -- acc := 0
  sep_for (fun j (tmp : ℕ × ℕ × ℕ) =>
    ⟨[oSG, compVP, ciStart, ciLen, compDegSum G_simp (C.take j), j, tmp.1, tmp.2.1, tmp.2.2],
     j ≤ ciLen,
     50 * (ciLen - j) + 15,
     [Assn.list oSG (offsets G_simp.n (incNbrList G_simp)), Assn.list compVP compV]⟩)
    with ⟨vt, lot, hit⟩
  · have hv_lt : compV[ciStart + j]'(by wr_omega) < G_simp.n := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hlt j hhi
    wr_set v := compV[ciStart + j]'(by wr_omega)
    have hO0 : (offsets G_simp.n (incNbrList G_simp))[v]'(by wr_omega) = start (incNbrList G_simp) v := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hO1 : (offsets G_simp.n (incNbrList G_simp))[v + 1]'(by wr_omega) =
        start (incNbrList G_simp) v + (incNbrList G_simp v).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
    have hC_j : C[j]'(by wr_omega) = v := by simp [C, v]
    have hstep : compDegSum G_simp (C.take (j + 1)) =
        compDegSum G_simp (C.take j) + (incNbrList G_simp v).length := by
      unfold compDegSum
      rw [List.take_succ_eq_append_getElem (by wr_omega), List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, hC_j]
    have hdeg_le : compDegSum G_simp (C.take (j + 1)) ≤ compDegSum G_simp C := by
      have hsp := congrArg (compDegSum G_simp) (List.take_append_drop (j + 1) C)
      unfold compDegSum at hsp ⊢
      rw [List.map_append, List.sum_append] at hsp; wr_omega
    sep_step -- v := mem[compVP + ciStart + j]
    subst hv_1
    sep_step -- lo := mem[oSG + v]
    sep_step -- hi := mem[oSG + v + 1]
    rw [hO0] at hlo_1; rw [hO1] at hhi_1; subst hlo_1 hhi_1
    sep_step -- acc := acc + (hi - lo)
  · have hfin : C.take ciLen = C := by rw [← hC_len, List.take_length]
    rw [hfin]; sep_run

/-! ### Procedure 8: `folioApexCompAddVertEdges` -/

/-- Scan `incNbrList G_simp v` for vertex `v = C_i[j]` (local ID `lv = a + j`), appending
`compVertEdges G_simp inX_G xIdx locId v lv` into `hEdgesP`. -/
wram_def folioApexCompAddVertEdges (oSG, nbSG, inXG, xIdxP, locIdP, hEdgesP, v, lv, cnt) {
  lo := mem[oSG + v]
  hi := mem[oSG + v + 1]
  for idx in lo .. hi {
    w := mem[nbSG + idx]
    fw := mem[inXG + w]
    if fw == 1 {
      iw := mem[xIdxP + w]
      mem[hEdgesP + cnt + cnt] := lv
      mem[hEdgesP + cnt + cnt + 1] := iw
      cnt := cnt + 1
    } else {
      if v < w {
        lw := mem[locIdP + w]
        mem[hEdgesP + cnt + cnt] := lv
        mem[hEdgesP + cnt + cnt + 1] := lw
        cnt := cnt + 1
      }
    }
    skip
  }
  return cnt
}

structure FolioApexCompAddVArg where
  G_simp : Graph
  inX_G : List ℕ
  xIdx : List ℕ
  locId : List ℕ
  v : ℕ
  lv : ℕ
  pre : List (ℕ × ℕ)
  capE : ℕ

def folioApexCompAddVertEdgesSpec (w : ℕ) : Spec FolioApexCompAddVArg where
  pre := fun arg args =>
    ⨆ (oSG : ℕ) (nbSG : ℕ) (inXG : ℕ) (xIdxP : ℕ) (locIdP : ℕ) (hEdgesP : ℕ),
    let added := compVertEdges arg.G_simp arg.inX_G arg.xIdx arg.locId arg.v arg.lv
    ⌜args = [oSG, nbSG, inXG, xIdxP, locIdP, hEdgesP, arg.v, arg.lv, arg.pre.length] ∧
      10 < 2 ^ w ∧ arg.G_simp.IsValid ∧ arg.v < arg.G_simp.n ∧
      arg.inX_G.length = arg.G_simp.n ∧ arg.xIdx.length = arg.G_simp.n ∧
      arg.locId.length = arg.G_simp.n ∧
      arg.pre.length + added.length ≤ arg.capE ∧
      oSG + arg.G_simp.n + 1 < 2 ^ w ∧ nbSG + start (incNbrList arg.G_simp) arg.G_simp.n < 2 ^ w ∧
      inXG + arg.G_simp.n < 2 ^ w ∧ xIdxP + arg.G_simp.n < 2 ^ w ∧
      locIdP + arg.G_simp.n < 2 ^ w ∧ hEdgesP + 2 * arg.capE < 2 ^ w⌝ *
    Assn.adj oSG nbSG arg.G_simp.n (incNbrList arg.G_simp) *
    Assn.list inXG arg.inX_G *
    Assn.list xIdxP arg.xIdx *
    Assn.list locIdP arg.locId *
    Assn.list hEdgesP (edgeCells arg.pre ++ List.replicate (2 * arg.capE - 2 * arg.pre.length) 0) *
    $ ((95 * (incNbrList arg.G_simp arg.v).length + 60 : ℕ) : ℤ)
  post := fun arg args ret =>
    ⨆ (oSG : ℕ) (nbSG : ℕ) (inXG : ℕ) (xIdxP : ℕ) (locIdP : ℕ) (hEdgesP : ℕ),
    let added := compVertEdges arg.G_simp arg.inX_G arg.xIdx arg.locId arg.v arg.lv
    let postE := arg.pre ++ added
    ⌜args = [oSG, nbSG, inXG, xIdxP, locIdP, hEdgesP, arg.v, arg.lv, arg.pre.length] ∧
      ret = postE.length⌝ *
    Assn.adj oSG nbSG arg.G_simp.n (incNbrList arg.G_simp) *
    Assn.list inXG arg.inX_G *
    Assn.list xIdxP arg.xIdx *
    Assn.list locIdP arg.locId *
    Assn.list hEdgesP (edgeCells postE ++ List.replicate (2 * arg.capE - 2 * postE.length) 0)

set_option maxHeartbeats 600000 in
theorem folioApexCompAddVertEdges_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexCompAddVertEdges) :
    Meets w prog f (folioApexCompAddVertEdgesSpec w) := by
  sep_enter arg with h10 hG hv hinL hxiL hlocL hcap hoF hnbF hinF hxiF hlocF hheF
  wr_set nbrs := incNbrList arg.G_simp arg.v
  wr_set lo0 := start (incNbrList arg.G_simp) arg.v
  let stepFn := compVertEdgeStep arg.inX_G arg.xIdx arg.locId arg.v arg.lv
  sep_apply (adj_eq oSG nbSG arg.G_simp.n (incNbrList arg.G_simp)).symm
  have hlo_len := length_offsets arg.G_simp.n (incNbrList arg.G_simp)
  have hnb_len := length_targets arg.G_simp.n (incNbrList arg.G_simp)
  have hO0 : (offsets arg.G_simp.n (incNbrList arg.G_simp))[arg.v]'(by wr_omega) = lo0 := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets arg.G_simp.n (incNbrList arg.G_simp))[arg.v + 1]'(by wr_omega) = lo0 + nbrs.length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
  sep_step; sep_step -- lo, hi
  rw [hO0] at hlo; rw [hO1] at hhi; subst hlo hhi
  have hfm_mono : ∀ k ≤ nbrs.length, ((nbrs.take k).filterMap stepFn).length ≤ (nbrs.filterMap stepFn).length := by
    intro k hk
    have hsp := congrArg (fun l => (l.filterMap stepFn).length) (List.take_append_drop k nbrs)
    rw [List.filterMap_append, List.length_append] at hsp; wr_omega
  sep_for (fun idx (tmp : ℕ × ℕ × ℕ × ℕ) =>
    let cur := arg.pre ++ (nbrs.take (idx - lo0)).filterMap stepFn
    ⟨[oSG, nbSG, inXG, xIdxP, locIdP, hEdgesP, arg.v, arg.lv, cur.length, lo0, lo0 + nbrs.length,
      idx, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2],
     lo0 ≤ idx ∧ idx ≤ lo0 + nbrs.length,
     85 * (lo0 + nbrs.length - idx) + 25,
     [Assn.list oSG (offsets arg.G_simp.n (incNbrList arg.G_simp)),
      Assn.list nbSG (targets arg.G_simp.n (incNbrList arg.G_simp)),
      Assn.list inXG arg.inX_G, Assn.list xIdxP arg.xIdx, Assn.list locIdP arg.locId,
      Assn.list hEdgesP (edgeCells cur ++ List.replicate (2 * arg.capE - 2 * cur.length) 0)]⟩)
    with ⟨wt, fwt, iwt, lwt⟩
  · obtain ⟨r, rfl⟩ : ∃ r, idx = lo0 + r := ⟨idx - lo0, by wr_omega⟩
    have hr : r < nbrs.length := by wr_omega
    rw [Nat.add_sub_cancel_left, show lo0 + r + 1 - lo0 = r + 1 by wr_omega]
    wr_set w0 := nbrs.getD r 0
    have hsu := start_succ (incNbrList arg.G_simp) arg.v
    have hsn := start_mono (incNbrList arg.G_simp) (show arg.v + 1 ≤ arg.G_simp.n by wr_omega)
    have hNB : (targets arg.G_simp.n (incNbrList arg.G_simp))[lo0 + r]'(by dsimp only [lo0, nbrs] at *; wr_omega) = w0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hv hr]
    have hw_lt : w0 < arg.G_simp.n :=
      incNbrList_lt hG (by dsimp only [w0, nbrs]; rw [List.getD_eq_getElem _ 0 hr]; exact List.getElem_mem hr)
    wr_set cur := arg.pre ++ (nbrs.take r).filterMap stepFn
    have hstep_eq : arg.pre ++ (nbrs.take (r + 1)).filterMap stepFn =
        cur ++ ([w0].filterMap stepFn) := by
      simp only [cur, List.take_succ_eq_append_getElem hr, List.filterMap_append, List.append_assoc,
        w0, List.getD_eq_getElem _ 0 hr]
    have hcur_le : cur.length ≤ arg.capE := by
      have h1 := hfm_mono r (by wr_omega)
      have hcap' : arg.pre.length + (nbrs.filterMap stepFn).length ≤ arg.capE := hcap
      simp only [cur, List.length_append]; wr_omega
    have hhe_len : (edgeCells cur ++ List.replicate (2 * arg.capE - 2 * cur.length) 0).length = 2 * arg.capE := by
      rw [List.length_append, length_edgeCells, List.length_replicate]; wr_omega
    have hlo_r_lt : lo0 + r < (targets arg.G_simp.n (incNbrList arg.G_simp)).length := by
      dsimp only [lo0, nbrs] at *; wr_omega
    sep_step -- w := mem[nbSG + idx]
    rw [hNB] at hw_1; subst hw_1
    sep_step -- fw := mem[inXG + w]
    have hfw_g : arg.inX_G[w0]'(by wr_omega) = arg.inX_G.getD w0 0 := (List.getD_eq_getElem _ 0 _).symm
    rw [hfw_g] at hfw; subst hfw
    sep_step -- seq_assoc
    sep_step -- if fw == 1
    · have hsf_eq : [w0].filterMap stepFn = [(arg.lv, arg.xIdx.getD w0 0)] := by
        rw [List.filterMap_cons]; unfold stepFn compVertEdgeStep; rw [ite_eq_left hcond]; rfl
      have hcur_lt : cur.length < arg.capE := by
        have h1 := hfm_mono (r + 1) (by wr_omega)
        have hcap' : arg.pre.length + (nbrs.filterMap stepFn).length ≤ arg.capE := hcap
        have h2 : ((nbrs.take (r + 1)).filterMap stepFn).length =
            ((nbrs.take r).filterMap stepFn).length + 1 := by
          rw [List.take_succ_eq_append_getElem hr, List.filterMap_append, List.length_append,
            ← List.getD_eq_getElem _ 0 hr]
          change _ = _ + 1; rw [show [nbrs.getD r 0].filterMap stepFn = [(arg.lv, arg.xIdx.getD w0 0)] from hsf_eq]
          simp
        simp only [cur, List.length_append]; wr_omega
      sep_step -- iw := mem[xIdxP + w]
      have hiw_g : arg.xIdx[w0]'(by wr_omega) = arg.xIdx.getD w0 0 := (List.getD_eq_getElem _ 0 _).symm
      rw [hiw_g] at hiw; subst hiw
      sep_step -- seq_assoc
      sep_step -- store lv
      sep_step -- seq_assoc
      sep_step -- store iw
      rw [padList_set_two' hcur_lt]
      have hnext : arg.pre ++ (nbrs.take (r + 1)).filterMap stepFn = cur ++ [(arg.lv, arg.xIdx.getD w0 0)] := by
        rw [hstep_eq, hsf_eq]
      have hnext_len : (arg.pre ++ (nbrs.take (r + 1)).filterMap stepFn).length = cur.length + 1 := by
        rw [hnext, List.length_append]; simp
      rw [← hnext, ← hnext_len]
      sep_step -- cnt := cnt + 1
      subst hcnt; rw [← hnext_len]
      sep_step -- skip
    · sep_step -- if v < w
      · have hsf_eq : [w0].filterMap stepFn = [(arg.lv, arg.locId.getD w0 0)] := by
          rw [List.filterMap_cons]; unfold stepFn compVertEdgeStep
          rw [ite_eq_right hcond, ite_eq_left hcond_1]; rfl
        have hcur_lt : cur.length < arg.capE := by
          have h1 := hfm_mono (r + 1) (by wr_omega)
          have hcap' : arg.pre.length + (nbrs.filterMap stepFn).length ≤ arg.capE := hcap
          have h2 : ((nbrs.take (r + 1)).filterMap stepFn).length =
              ((nbrs.take r).filterMap stepFn).length + 1 := by
            rw [List.take_succ_eq_append_getElem hr, List.filterMap_append, List.length_append,
              ← List.getD_eq_getElem _ 0 hr]
            change _ = _ + 1; rw [show [nbrs.getD r 0].filterMap stepFn = [(arg.lv, arg.locId.getD w0 0)] from hsf_eq]
            simp
          simp only [cur, List.length_append]; wr_omega
        sep_step -- seq_assoc
        sep_step -- lw := mem[locIdP + w]
        have hlw_g : arg.locId[w0]'(by wr_omega) = arg.locId.getD w0 0 := (List.getD_eq_getElem _ 0 _).symm
        rw [hlw_g] at hlw; subst hlw
        sep_step -- seq_assoc
        sep_step -- store lv
        sep_step -- seq_assoc
        sep_step -- store lw
        rw [padList_set_two' hcur_lt]
        have hnext : arg.pre ++ (nbrs.take (r + 1)).filterMap stepFn = cur ++ [(arg.lv, arg.locId.getD w0 0)] := by
          rw [hstep_eq, hsf_eq]
        have hnext_len : (arg.pre ++ (nbrs.take (r + 1)).filterMap stepFn).length = cur.length + 1 := by
          rw [hnext, List.length_append]; simp
        rw [← hnext, ← hnext_len]
        sep_step -- cnt := cnt + 1
        subst hcnt; rw [← hnext_len]
        sep_step -- skip
      · have hsf_eq : [w0].filterMap stepFn = [] := by
          rw [List.filterMap_cons]; unfold stepFn compVertEdgeStep
          rw [ite_eq_right hcond, ite_eq_right (by wr_omega : ¬ arg.v < w0)]; rfl
        have hnext : arg.pre ++ (nbrs.take (r + 1)).filterMap stepFn = cur := by
          rw [hstep_eq, hsf_eq, List.append_nil]
        rw [← hnext]; sep_step; sep_step
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    rw [adj_eq]
    sep_entail

/-! ### Procedure 9: `folioApexBuildCompGraph` -/

/-- Workspace (in words) of `folioApexBuildCompGraph`. -/
def folioApexBuildCompSpace (a ciLen mX degSum : ℕ) : ℕ :=
  8 + 3 * a + 2 * ciLen + 2 * mX + 2 * degSum

/-- Time-credit budget of `folioApexBuildCompGraph`. -/
def folioApexBuildCompCost (a ciLen mX degSum : ℕ) : ℕ :=
  100 * a + 270 * ciLen + 80 * mX + 120 * degSum + 500

/-- Build the simple component induced subgraph `H_i ≅ G_simp[X ∪ C_i]` together with
`origV = X ++ C_i`, `inX_i`, and `xLocal_i = 0 .. a - 1`.
Writes `(n_i, m_i, origVP, inXiP, xLocP, hAddr)` at `h .. h + 5` and returns `endPtr`. -/
wram_def folioApexBuildCompGraph (pDeg pAddV : ℕ)
    (xPtr, a, oSG, nbSG, inXG, xIdxP, xEdgesP, mX, compVP, ciStart, ciLen, locIdP, h) {
  degSum := pDeg(oSG, compVP, ciStart, ciLen)
  mCap := mX + degSum
  nI := a + ciLen
  origVP := h + 6
  inXiP := origVP + nI
  xLocP := inXiP + nI
  hAddr := xLocP + a
  hEdgesP := hAddr + 2
  for idx in 0 .. a {
    xv := mem[xPtr + idx]
    mem[origVP + idx] := xv
    mem[inXiP + idx] := 1
    mem[xLocP + idx] := idx
  }
  for j in 0 .. ciLen {
    v := mem[compVP + ciStart + j]
    lv := a + j
    mem[origVP + lv] := v
    mem[inXiP + lv] := 0
    mem[locIdP + v] := lv
  }
  for k in 0 .. mX {
    eu := mem[xEdgesP + k + k]
    ev := mem[xEdgesP + k + k + 1]
    mem[hEdgesP + k + k] := eu
    mem[hEdgesP + k + k + 1] := ev
  }
  cnt := mX
  for j in 0 .. ciLen {
    v := mem[compVP + ciStart + j]
    cnt := pAddV(oSG, nbSG, inXG, xIdxP, locIdP, hEdgesP, v, a + j, cnt)
  }
  mem[hAddr] := nI
  mem[hAddr + 1] := cnt
  mem[h] := nI
  mem[h + 1] := cnt
  mem[h + 2] := origVP
  mem[h + 3] := inXiP
  mem[h + 4] := xLocP
  mem[h + 5] := hAddr
  return hEdgesP + mCap + mCap
}

/-- Argument bundle for `folioApexBuildCompGraph`. -/
public structure FolioApexBuildCompArg where
  G : Graph
  X : List ℕ
  gd : FolioApexGlobalData G X
  i : ℕ
  hi : i < gd.comps.length
  rem : ℕ

/-- Specification of `folioApexBuildCompGraph`. -/
public def folioApexBuildCompGraphSpec (w : ℕ) : Spec FolioApexBuildCompArg where
  pre := fun arg args =>
    ⨆ (xPtr : ℕ) (oSG : ℕ) (nbSG : ℕ) (inXG : ℕ) (xIdxP : ℕ) (xEdgesP : ℕ)
      (compVP : ℕ) (locIdP : ℕ) (h : ℕ),
    let C := arg.gd.comps.getD arg.i []
    let ciStart := start (fun k => arg.gd.comps.getD k []) arg.i
    let degSum := compDegSum arg.gd.G_simp C
    let sp := folioApexBuildCompSpace arg.X.length C.length arg.gd.xEdges.length degSum
    let cost := folioApexBuildCompCost arg.X.length C.length arg.gd.xEdges.length degSum
    ⌜args = [xPtr, arg.X.length, oSG, nbSG, inXG, xIdxP, xEdgesP, arg.gd.xEdges.length,
        compVP, ciStart, C.length, locIdP, h] ∧
      10 < 2 ^ w ∧
      2 * arg.G.m + 1 < 2 ^ w ∧
      xPtr + arg.X.length < 2 ^ w ∧
      oSG + arg.G.n + 1 < 2 ^ w ∧ nbSG + start (incNbrList arg.gd.G_simp) arg.G.n < 2 ^ w ∧
      inXG + arg.G.n < 2 ^ w ∧ xIdxP + arg.G.n < 2 ^ w ∧
      xEdgesP + 2 * arg.gd.xEdges.length < 2 ^ w ∧
      compVP + arg.G.n < 2 ^ w ∧ locIdP + arg.G.n < 2 ^ w ∧
      h + sp + arg.rem < 2 ^ w⌝ *
    Assn.list xPtr arg.X *
    Assn.adj oSG nbSG arg.G.n (incNbrList arg.gd.G_simp) *
    Assn.list inXG arg.gd.inX_G *
    Assn.list xIdxP arg.gd.xIdx *
    Assn.list xEdgesP (edgeCells arg.gd.xEdges) *
    Assn.list compVP (padList arg.G.n (compVertsList arg.gd.comps)) *
    Assn.block locIdP arg.G.n *
    Assn.free h (sp + arg.rem) *
    $ (cost : ℤ)
  post := fun arg args ret =>
    ⨆ (xPtr : ℕ) (oSG : ℕ) (nbSG : ℕ) (inXG : ℕ) (xIdxP : ℕ) (xEdgesP : ℕ)
      (compVP : ℕ) (locIdP : ℕ) (h : ℕ) (loc0 : List ℕ),
    let C := arg.gd.comps.getD arg.i []
    let ciStart := start (fun k => arg.gd.comps.getD k []) arg.i
    let degSum := compDegSum arg.gd.G_simp C
    let sp := folioApexBuildCompSpace arg.X.length C.length arg.gd.xEdges.length degSum
    let loc := setLocIds arg.X.length C loc0 C.length
    let H := folioApexCompGraph arg.gd.G_simp arg.X.length arg.gd.inX_G arg.gd.xIdx loc arg.gd.xEdges C
    let origV := arg.X ++ C
    let inX_i := List.replicate arg.X.length 1 ++ List.replicate C.length 0
    let xLoc_i := List.range arg.X.length
    let origVP := h + 6
    let inXiP := origVP + H.n
    let xLocP := inXiP + H.n
    let hAddr := xLocP + arg.X.length
    ⌜args = [xPtr, arg.X.length, oSG, nbSG, inXG, xIdxP, xEdgesP, arg.gd.xEdges.length,
        compVP, ciStart, C.length, locIdP, h] ∧
      ret = h + sp ∧ loc0.length = arg.G.n ∧
      H.n = arg.X.length + C.length ∧ H.m ≤ arg.gd.xEdges.length + degSum ∧ H.m ≤ arg.G.m ∧
      H.IsSimple⌝ *
    Assn.list xPtr arg.X *
    Assn.adj oSG nbSG arg.G.n (incNbrList arg.gd.G_simp) *
    Assn.list inXG arg.gd.inX_G *
    Assn.list xIdxP arg.gd.xIdx *
    Assn.list xEdgesP (edgeCells arg.gd.xEdges) *
    Assn.list compVP (padList arg.G.n (compVertsList arg.gd.comps)) *
    Assn.block locIdP arg.G.n *
    (h ↦ H.n) * (h + 1 ↦ H.m) * (h + 2 ↦ origVP) * (h + 3 ↦ inXiP) * (h + 4 ↦ xLocP) * (h + 5 ↦ hAddr) *
    Assn.list origVP origV *
    Assn.list inXiP inX_i *
    Assn.list xLocP xLoc_i *
    Assn.list hAddr H.encode *
    Assn.block (hAddr + H.encode.length) (2 + 2 * (arg.gd.xEdges.length + degSum) - H.encode.length) *
    Assn.free ret arg.rem

set_option maxHeartbeats 1200000 in
theorem folioApexBuildCompGraph_meets {w : ℕ} {prog : Program} {f pDeg pAddV : ℕ}
    (hp : prog.procs[f]? = some (folioApexBuildCompGraph pDeg pAddV))
    (hDeg : Meets w prog pDeg (folioApexCompDegSumSpec w))
    (hAddV : Meets w prog pAddV (folioApexCompAddVertEdgesSpec w)) :
    Meets w prog f (folioApexBuildCompGraphSpec w) := by
  sep_enter arg with h10 hmF hxF hoF hnbF hinF hxiF hxeF hcvF hlocF hhF
  wr_set G := arg.G
  wr_set X := arg.X
  wr_set gd := arg.gd
  wr_set C := gd.comps.getD arg.i []
  wr_set ciStart := start (fun k => gd.comps.getD k []) arg.i
  wr_set degSum := compDegSum gd.G_simp C
  wr_set mCap := gd.xEdges.length + degSum
  wr_set nI := X.length + C.length
  wr_set sp := folioApexBuildCompSpace X.length C.length gd.xEdges.length degSum
  have hi_gd : arg.i < gd.comps.length := arg.hi
  have hSval : gd.G_simp.IsValid := gd.hSimp_simple.1
  have hSn : gd.G_simp.n = G.n := gd.hSimp_n
  have hSm : gd.G_simp.m ≤ G.m := gd.hSimp_m
  have hcv_pad_len : (padList G.n (compVertsList gd.comps)).length = G.n :=
    length_padList gd.sum_comp_len_le
  have hci_le : ciStart + C.length ≤ G.n := by
    have h1 := start_succ (fun k => gd.comps.getD k []) arg.i
    have h2 := start_mono (fun k => gd.comps.getD k []) (show arg.i + 1 ≤ gd.comps.length by wr_omega)
    have h3 := gd.sum_comp_len_le
    rw [compVertsList_length] at h3; dsimp only [G, ciStart, C] at *; wr_omega
  have hslice_eq : ((padList G.n (compVertsList gd.comps)).drop ciStart).take C.length = C := by
    refine List.ext_getElem (by simp [hcv_pad_len]; wr_omega) fun j hj _ => ?_
    simp only [List.length_take, List.length_drop, hcv_pad_len, Nat.min_eq_left (by wr_omega : C.length ≤ G.n - ciStart)] at hj
    have hlt_fl : ciStart + j < (compVertsList gd.comps).length := by
      rw [compVertsList_length]
      have h1 := start_succ (fun k => gd.comps.getD k []) arg.i
      have h2 := start_mono (fun k => gd.comps.getD k []) (show arg.i + 1 ≤ gd.comps.length by wr_omega)
      dsimp only [ciStart, C] at *; wr_omega
    rw [List.getElem_take, List.getElem_drop]
    unfold padList
    rw [List.getElem_append_left hlt_fl, ← List.getD_eq_getElem _ 0, compVertsList_getD arg.hi hj,
      List.getD_eq_getElem _ 0 hj]
  have hci_get : ∀ j < C.length, (padList G.n (compVertsList gd.comps)).getD (ciStart + j) 0 = C.getD j 0 := by
    intro j hj
    have hlt_fl : ciStart + j < (compVertsList gd.comps).length := by
      rw [compVertsList_length]
      have h1 := start_succ (fun k => gd.comps.getD k []) arg.i
      have h2 := start_mono (fun k => gd.comps.getD k []) (show arg.i + 1 ≤ gd.comps.length by wr_omega)
      dsimp only [ciStart, C] at *; wr_omega
    rw [List.getD_eq_getElem _ 0 (by wr_omega)]
    unfold padList
    rw [List.getElem_append_left hlt_fl, ← List.getD_eq_getElem _ 0 hlt_fl,
      compVertsList_getD arg.hi hj]
  have hci_lt_n : ∀ j < C.length, (padList G.n (compVertsList gd.comps)).getD (ciStart + j) 0 < gd.G_simp.n := by
    intro j hj; rw [hci_get j hj, hSn]
    exact (gd.hComps_mem arg.i arg.hi _ (by rw [List.getD_eq_getElem _ 0 hj]; exact List.getElem_mem hj)).1
  have hdeg_le_2m : degSum ≤ 2 * gd.G_simp.m := by
    unfold degSum compDegSum
    rw [← sum_range_incNbrList gd.G_simp gd.hSimp_simple.1, gd.hSimp_n]
    exact sum_map_le_sum_range_of_nodup (gd.hComps_nd arg.i arg.hi) fun v hv => (gd.hComps_mem arg.i arg.hi v hv).1
  -- Unpack `Assn.block locIdP G.n`:
  sep_apply block_unfold_cb locIdP G.n
  have hloc0_len : loc0.length = G.n := by assumption
  -- Split `Assn.adj` briefly for `folioApexCompDegSum`:
  sep_apply (adj_eq oSG nbSG G.n (incNbrList gd.G_simp)).symm
  rw [← hSn]
  have hdeg_w : compDegSum gd.G_simp (((padList G.n (compVertsList gd.comps)).drop ciStart).take C.length) < 2 ^ w := by
    rw [hslice_eq]; dsimp only [degSum] at hdeg_le_2m; wr_omega
  sep_step from (gd.G_simp, padList G.n (compVertsList gd.comps), ciStart, C.length) -- degSum
  rw [hslice_eq] at hdegSum_1; subst hdegSum_1
  rw [hSn]
  sep_apply adj_eq oSG nbSG G.n (incNbrList gd.G_simp)
  -- Split free buffer `[h, h + sp)` into 6 header + `origVP` + `inXiP` + `xLocP` + 2 + `hEdgesP`:
  have hsp_split : sp + arg.rem = 6 + (nI + (nI + (X.length + (2 + (2 * mCap + arg.rem))))) := by
    unfold sp folioApexBuildCompSpace; dsimp only [nI, mCap]; wr_omega
  rw [hsp_split]
  sep_apply Assn.free_add' h 6 (nI + (nI + (X.length + (2 + (2 * mCap + arg.rem)))))
  sep_apply Assn.free_add' (h + 6) nI (nI + (X.length + (2 + (2 * mCap + arg.rem))))
  sep_apply Assn.free_add' (h + 6 + nI) nI (X.length + (2 + (2 * mCap + arg.rem)))
  sep_apply Assn.free_add' (h + 6 + nI + nI) X.length (2 + (2 * mCap + arg.rem))
  sep_apply Assn.free_add' (h + 6 + nI + nI + X.length) 2 (2 * mCap + arg.rem)
  sep_apply Assn.free_add' (h + 6 + nI + nI + X.length + 2) (2 * mCap) arg.rem
  wr_set origVP := h + 6
  wr_set inXiP := origVP + nI
  wr_set xLocP := inXiP + nI
  wr_set hAddr := xLocP + X.length
  wr_set hEdgesP := hAddr + 2
  have hEdgesP_lt :
      h + 6 + (arg.X.length + C.length) + (arg.X.length + C.length) + arg.X.length + 2 < 2 ^ w := by
    dsimp only [sp, folioApexBuildCompSpace, X] at hhF; wr_omega
  sep_step; try subst hmCap_1
  sep_step; try subst hnI_1
  sep_step
  sep_step; try subst hinXiP_1
  sep_step; try subst hxLocP_1
  sep_step; try subst hhAddr_1
  sep_step; try subst hhEdgesP_1
  -- Loop 1 (`for idx in 0 .. a`): fill `origV[0..a-1]`, `inX_i[0..a-1]`, `xLoc[0..a-1]`
  let orig1 (k : ℕ) := X.take k ++ List.replicate (nI - k) 0
  let inX1 (k : ℕ) := List.replicate k 1 ++ List.replicate (nI - k) 0
  let xLoc1 (k : ℕ) := List.range k ++ List.replicate (X.length - k) 0
  have ho1_0 : Assn.free origVP nI = Assn.list origVP (orig1 0) := by simp [Assn.free, orig1]
  have hi1_0 : Assn.free inXiP nI = Assn.list inXiP (inX1 0) := by simp [Assn.free, inX1]
  have hx1_0 : Assn.free xLocP X.length = Assn.list xLocP (xLoc1 0) := by simp [Assn.free, xLoc1]
  rw [ho1_0, hi1_0, hx1_0]
  sep_for (fun idx (xvt : ℕ) =>
    ⟨[xPtr, X.length, oSG, nbSG, inXG, xIdxP, xEdgesP, gd.xEdges.length, compVP, ciStart, C.length,
      locIdP, h, degSum, mCap, nI, origVP, inXiP, xLocP, hAddr, hEdgesP, idx, xvt,
      0, 0, 0, 0, 0, 0, 0],
     idx ≤ X.length,
     50 * (X.length - idx) + (190 * C.length + 70 * gd.xEdges.length + 110 * degSum + 360),
     [Assn.list xPtr X, Assn.adj oSG nbSG G.n (incNbrList gd.G_simp),
      Assn.list inXG gd.inX_G, Assn.list xIdxP gd.xIdx, Assn.list xEdgesP (edgeCells gd.xEdges),
      Assn.list compVP (padList G.n (compVertsList gd.comps)), Assn.list locIdP loc0,
      Assn.free h 6, Assn.list origVP (orig1 idx), Assn.list inXiP (inX1 idx),
      Assn.list xLocP (xLoc1 idx), Assn.free hAddr 2, Assn.free hEdgesP (2 * mCap),
      Assn.free (hEdgesP + 2 * mCap) arg.rem]⟩)
    with xvt
  · have hidx_lt_X : idx < X.length := hhi
    have hidx_lt_nI : idx < nI := by dsimp only [nI, X] at *; wr_omega
    have ho1_l : (orig1 idx).length = nI := by
      simp only [orig1, List.length_append, List.length_take_of_le (by wr_omega : idx ≤ X.length), List.length_replicate]; dsimp [nI]; wr_omega
    have hi1_l : (inX1 idx).length = nI := by simp [inX1]; dsimp [nI]; wr_omega
    have hx1_l : (xLoc1 idx).length = X.length := by simp [xLoc1]; wr_omega
    sep_step -- xv
    sep_step -- origVP
    have hs1 := list_set_pad_one' (X.take idx) (nI - idx) (X[idx]'hhi) (by dsimp [nI]; wr_omega)
    rw [List.length_take_of_le (by wr_omega : idx ≤ X.length)] at hs1
    have ho1_s : (orig1 idx).set idx (X[idx]'hhi) = orig1 (idx + 1) := by
      unfold orig1; rw [hs1, ← List.take_succ_eq_append_getElem hhi, show nI - idx - 1 = nI - (idx + 1) by wr_omega]
    rw [ho1_s]
    sep_step -- inXiP
    have hs2 := list_set_pad_one' (List.replicate idx 1) (nI - idx) 1 (by dsimp [nI]; wr_omega)
    rw [List.length_replicate] at hs2
    have hi1_s : (inX1 idx).set idx 1 = inX1 (idx + 1) := by
      unfold inX1; rw [hs2, ← List.replicate_succ', show nI - idx - 1 = nI - (idx + 1) by wr_omega]
    rw [hi1_s]
    sep_step -- xLocP
    have hs3 := list_set_pad_one' (List.range idx) (X.length - idx) idx (by wr_omega)
    rw [List.length_range] at hs3
    have hx1_s : (xLoc1 idx).set idx idx = xLoc1 (idx + 1) := by
      unfold xLoc1; rw [hs3, ← List.range_succ, show X.length - idx - 1 = X.length - (idx + 1) by wr_omega]
    rw [hx1_s]
  · -- After Loop 1:
    have ho1_fin : orig1 X.length = X ++ List.replicate C.length 0 := by
      simp [orig1, nI, List.take_length]
    have hi1_fin : inX1 X.length = List.replicate X.length 1 ++ List.replicate C.length 0 := by
      simp [inX1, nI]
    have hx1_fin : xLoc1 X.length = List.range X.length := by simp [xLoc1]
    rw [ho1_fin, hi1_fin, hx1_fin]
    -- Loop 2 (`for j in 0 .. ciLen`): fill `origV[a..a+ciLen-1]` and `locId[C[j]] := a + j`
    let orig2 (j : ℕ) := X ++ C.take j ++ List.replicate (C.length - j) 0
    have ho2_0 : X ++ List.replicate C.length 0 = orig2 0 := by simp [orig2]
    rw [ho2_0]
    sep_for (fun j (tmp : ℕ × ℕ) =>
      ⟨[xPtr, X.length, oSG, nbSG, inXG, xIdxP, xEdgesP, gd.xEdges.length, compVP, ciStart, C.length,
        locIdP, h, degSum, mCap, nI, origVP, inXiP, xLocP, hAddr, hEdgesP, X.length, xvt,
        j, tmp.1, tmp.2, 0, 0, 0, 0],
       j ≤ C.length,
       55 * (C.length - j) + (120 * C.length + 70 * gd.xEdges.length + 110 * degSum + 300),
       [Assn.list xPtr X, Assn.adj oSG nbSG G.n (incNbrList gd.G_simp),
        Assn.list inXG gd.inX_G, Assn.list xIdxP gd.xIdx, Assn.list xEdgesP (edgeCells gd.xEdges),
        Assn.list compVP (padList G.n (compVertsList gd.comps)),
        Assn.list locIdP (setLocIds X.length C loc0 j),
        Assn.free h 6, Assn.list origVP (orig2 j),
        Assn.list inXiP (List.replicate X.length 1 ++ List.replicate C.length 0),
        Assn.list xLocP (List.range X.length), Assn.free hAddr 2, Assn.free hEdgesP (2 * mCap),
        Assn.free (hEdgesP + 2 * mCap) arg.rem]⟩)
      with ⟨vt, lvt⟩
    · have ho2_l : (orig2 j).length = nI := by
        simp only [orig2, List.length_append, List.length_take_of_le (by wr_omega : j ≤ C.length), List.length_replicate]; dsimp [nI]; wr_omega
      have hloc_l : (setLocIds X.length C loc0 j).length = G.n := by rw [setLocIds_length, hloc0_len]
      have hinX_l : (List.replicate X.length 1 ++ List.replicate C.length 0).length = nI := by simp [nI]
      have hcv_get : (padList G.n (compVertsList gd.comps))[ciStart + j]'(by wr_omega) = C.getD j 0 := by
        rw [← List.getD_eq_getElem _ 0, hci_get j hhi]
      have hv_lt : C.getD j 0 < G.n :=
        (gd.hComps_mem arg.i arg.hi _ (by rw [List.getD_eq_getElem _ 0 hhi]; exact List.getElem_mem hhi)).1
      sep_step -- v := mem[compVP + ciStart + j]
      rw [hcv_get] at hv; subst hv
      sep_step -- lv := a + j
      subst hlv
      sep_step -- mem[origVP + lv] := v
      have hs := list_set_pad_one' (X ++ C.take j) (C.length - j) (C.getD j 0) (by wr_omega)
      rw [List.length_append, List.length_take_of_le (by wr_omega : j ≤ C.length)] at hs
      have ho2_s : (orig2 j).set (X.length + j) (C.getD j 0) = orig2 (j + 1) := by
        unfold orig2
        rw [hs, List.getD_eq_getElem _ 0 hhi, List.append_assoc X (C.take j),
          ← List.take_succ_eq_append_getElem hhi, show C.length - j - 1 = C.length - (j + 1) by wr_omega]
      rw [ho2_s]
      sep_step -- mem[inXiP + lv] := 0
      have hinX_stay : (List.replicate X.length 1 ++ List.replicate C.length 0).set (X.length + j) 0 =
          List.replicate X.length 1 ++ List.replicate C.length 0 := by
        rw [List.set_append, ite_eq_right (by simp), List.length_replicate, Nat.add_sub_cancel_left]
        congr 1
        refine List.ext_getElem (by simp) fun t ht _ => ?_
        by_cases htj : t = j
        · subst htj; simp
        · simp [List.getElem_set_ne (Ne.symm htj)]
      rw [hinX_stay]
      sep_step -- mem[locIdP + v] := lv
      rw [← setLocIds_succ]
    · -- After Loop 2:
      have ho2_fin : orig2 C.length = X ++ C := by simp [orig2, List.take_length]
      rw [ho2_fin]
      wr_set loc := setLocIds X.length C loc0 C.length
      have hloc_len : loc.length = G.n := by rw [setLocIds_length, hloc0_len]
      -- Loop 3 (`for k in 0 .. mX`): copy `xEdges` into `hEdgesP`
      let xePref (k : ℕ) := edgeCells (gd.xEdges.take k) ++ List.replicate (2 * mCap - 2 * k) 0
      have hxe0 : Assn.free hEdgesP (2 * mCap) = Assn.list hEdgesP (xePref 0) := by
        simp [Assn.free, xePref, edgeCells]
      rw [hxe0]
      sep_for (fun k (tmp : ℕ × ℕ) =>
        ⟨[xPtr, X.length, oSG, nbSG, inXG, xIdxP, xEdgesP, gd.xEdges.length, compVP, ciStart, C.length,
          locIdP, h, degSum, mCap, nI, origVP, inXiP, xLocP, hAddr, hEdgesP, X.length, xvt,
          C.length, vt, lvt, k, tmp.1, tmp.2, 0],
         k ≤ gd.xEdges.length,
         50 * (gd.xEdges.length - k) + (120 * C.length + 110 * degSum + 240),
         [Assn.list xPtr X, Assn.adj oSG nbSG G.n (incNbrList gd.G_simp),
          Assn.list inXG gd.inX_G, Assn.list xIdxP gd.xIdx, Assn.list xEdgesP (edgeCells gd.xEdges),
          Assn.list compVP (padList G.n (compVertsList gd.comps)), Assn.list locIdP loc,
          Assn.free h 6, Assn.list origVP (X ++ C),
          Assn.list inXiP (List.replicate X.length 1 ++ List.replicate C.length 0),
          Assn.list xLocP (List.range X.length), Assn.free hAddr 2, Assn.list hEdgesP (xePref k),
          Assn.free (hEdgesP + 2 * mCap) arg.rem]⟩)
        with ⟨eut, evt⟩
      · have hxeL : (edgeCells gd.xEdges).length = gd.xEdges.length + gd.xEdges.length := length_edgeCells _
        have hheL : (xePref k).length = 2 * mCap := by
          simp only [xePref, List.length_append, length_edgeCells, List.length_take_of_le (by wr_omega : k ≤ gd.xEdges.length),
            List.length_replicate]; dsimp [mCap]; wr_omega
        wr_set ek := gd.xEdges[k]'hhi
        have hgu : (edgeCells gd.xEdges)[k + k]'(by wr_omega) = ek.1 := by
          rw [← List.getD_eq_getElem _ 0, edgeCells_getD_even hhi, List.getD_eq_getElem _ (0, 0) hhi]
        have hgv : (edgeCells gd.xEdges)[k + k + 1]'(by wr_omega) = ek.2 := by
          rw [← List.getD_eq_getElem _ 0, edgeCells_getD_odd hhi, List.getD_eq_getElem _ (0, 0) hhi]
        sep_step -- eu
        rw [hgu] at heu; subst heu
        sep_step -- ev
        rw [hgv] at hev; subst hev
        sep_step; sep_step -- store (eu, ev)
        have htk_len : (gd.xEdges.take k).length = k := List.length_take_of_le (by wr_omega)
        have hset2 := padList_set_two' (cap := mCap) (es := gd.xEdges.take k) (by rw [htk_len]; dsimp [mCap]; wr_omega) ek.1 ek.2
        rw [htk_len] at hset2
        unfold xePref
        rw [hset2, ← List.take_succ_eq_append_getElem hhi]
      · -- After Loop 3:
        have hxe_fin : xePref gd.xEdges.length =
            edgeCells gd.xEdges ++ List.replicate (2 * mCap - 2 * gd.xEdges.length) 0 := by
          simp [xePref, List.take_length]
        rw [hxe_fin]
        sep_step -- cnt := mX
        -- Loop 4 (`for j in 0 .. ciLen`): call `folioApexCompAddVertEdges` for each `v = C[j]`
        let prefE (j : ℕ) : List (ℕ × ℕ) :=
          gd.xEdges ++ (List.range j).flatMap fun k =>
            compVertEdges gd.G_simp gd.inX_G gd.xIdx loc (C.getD k 0) (X.length + k)
        have hprefE_len : ∀ j ≤ C.length,
            (prefE j).length ≤ gd.xEdges.length + compDegSum gd.G_simp (C.take j) := by
          intro j hj; unfold prefE compDegSum; rw [List.length_append]; apply Nat.add_le_add_left
          induction j with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
              List.take_succ_eq_append_getElem (by wr_omega), List.map_append, List.map_singleton,
              List.sum_append, List.sum_singleton, List.getD_eq_getElem _ 0 (by wr_omega)]
            exact Nat.add_le_add (ih (by wr_omega)) (compVertEdges_length_le ..)
        have hdeg_split : ∀ j ≤ C.length,
            compDegSum gd.G_simp (C.take j) + compDegSum gd.G_simp (C.drop j) = degSum := by
          intro j _
          unfold degSum compDegSum
          rw [← List.sum_append, ← List.map_append, List.take_append_drop]
        have hprefE0 : prefE 0 = gd.xEdges := by simp [prefE]
        have hprefE0_len : (prefE 0).length = gd.xEdges.length := by rw [hprefE0]
        sep_apply (show Assn.list hEdgesP (edgeCells gd.xEdges ++ List.replicate (2 * mCap - 2 * gd.xEdges.length) 0) =
            Assn.list hEdgesP (edgeCells (prefE 0) ++ List.replicate (2 * mCap - 2 * (prefE 0).length) 0) by
          rw [hprefE0])
        subst hcnt
        sep_for (fun j (v_t : ℕ) =>
          ⟨[xPtr, X.length, oSG, nbSG, inXG, xIdxP, xEdgesP, gd.xEdges.length, compVP, ciStart, C.length,
            locIdP, h, degSum, mCap, nI, origVP, inXiP, xLocP, hAddr, hEdgesP, X.length, xvt,
            j, v_t, lvt, gd.xEdges.length, eut, evt, (prefE j).length],
           j ≤ C.length,
           95 * compDegSum gd.G_simp (C.drop j) + 95 * (C.length - j) + 210,
           [Assn.list xPtr X, Assn.adj oSG nbSG G.n (incNbrList gd.G_simp),
            Assn.list inXG gd.inX_G, Assn.list xIdxP gd.xIdx, Assn.list xEdgesP (edgeCells gd.xEdges),
            Assn.list compVP (padList G.n (compVertsList gd.comps)), Assn.list locIdP loc,
            Assn.free h 6, Assn.list origVP (X ++ C),
            Assn.list inXiP (List.replicate X.length 1 ++ List.replicate C.length 0),
            Assn.list xLocP (List.range X.length), Assn.free hAddr 2,
            Assn.list hEdgesP (edgeCells (prefE j) ++ List.replicate (2 * mCap - 2 * (prefE j).length) 0),
            Assn.free (hEdgesP + 2 * mCap) arg.rem]⟩)
          with v_t
        · have hcv_get : (padList G.n (compVertsList gd.comps))[ciStart + j]'(by wr_omega) = C.getD j 0 := by
            rw [← List.getD_eq_getElem _ 0, hci_get j hhi]
          have hv_lt : C.getD j 0 < gd.G_simp.n := by rw [← hci_get j hhi]; exact hci_lt_n j hhi
          have hpref_next : prefE (j + 1) =
              prefE j ++ compVertEdges gd.G_simp gd.inX_G gd.xIdx loc (C.getD j 0) (X.length + j) := by
            unfold prefE; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
          have hdeg_step : compDegSum gd.G_simp (C.drop j) =
              (incNbrList gd.G_simp (C.getD j 0)).length + compDegSum gd.G_simp (C.drop (j + 1)) := by
            unfold compDegSum
            rw [List.drop_eq_getElem_cons hhi, List.map_cons, List.sum_cons, List.getD_eq_getElem _ 0 hhi]
          have hcap_j : (prefE j).length + (compVertEdges gd.G_simp gd.inX_G gd.xIdx loc (C.getD j 0) (X.length + j)).length ≤ mCap := by
            have h1 := hprefE_len (j + 1) (by wr_omega)
            have h2 := hdeg_split (j + 1) (by wr_omega)
            rw [hpref_next, List.length_append] at h1; dsimp [mCap]; wr_omega
          sep_step -- v := mem[compVP + ciStart + j]
          rw [hcv_get] at hv; subst hv
          have hinXL : gd.inX_G.length = gd.G_simp.n := by rw [hSn]; exact gd.hinX_len
          have hxiXL : gd.xIdx.length = gd.G_simp.n := by rw [hSn]; exact gd.hxIdx_len
          have hlocXL : loc.length = gd.G_simp.n := by rw [hSn]; exact hloc_len
          have hnbF_S : nbSG + start (incNbrList gd.G_simp) gd.G_simp.n < 2 ^ w := by
            rw [hSn]; exact hnbF
          rw [← hSn]
          sep_step from ⟨gd.G_simp, gd.inX_G, gd.xIdx, loc, C.getD j 0, X.length + j, prefE j, mCap⟩
        · -- After Loop 4: write headers and return `hEdgesP + mCap + mCap`!
          wr_set H := folioApexCompGraph gd.G_simp X.length gd.inX_G gd.xIdx loc gd.xEdges C
          have hE_fin : prefE C.length = H.edges := rfl
          rw [hE_fin]
          have hEm : H.edges.length = H.m := rfl
          obtain ⟨hSimple, hHm_cap, hHm_G, _, _, _, _, _, _⟩ := folioApexCompGraph_props gd arg.hi hloc0_len
          have hH_enc : H.encode.length = 2 + 2 * H.m := graph_encode_length H
          have h6_sp : Assn.free h 6 =
              (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) * (h + 5 ↦ 0) := by
            simp [Assn.free, Assn.list, mul_assoc]
          have h2_sp : Assn.free hAddr 2 = (hAddr ↦ 0) * (hAddr + 1 ↦ 0) := by
            simp [Assn.free, Assn.list]
          sep_apply h6_sp
          sep_apply h2_sp
          sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
          have hsplit_e :
              Assn.list hEdgesP (edgeCells H.edges ++ List.replicate (2 * mCap - 2 * H.m) 0) ≤
              Assn.list hEdgesP (edgeCells H.edges) *
              Assn.block (hAddr + H.encode.length) (2 + 2 * mCap - H.encode.length) := by
            rw [Assn.list_append, length_edgeCells]
            have ha : hEdgesP + (H.edges.length + H.edges.length) = hAddr + H.encode.length := by
              change hEdgesP + (H.m + H.m) = _; dsimp [hEdgesP]; wr_omega
            have hb : 2 * mCap - 2 * H.m = 2 + 2 * mCap - H.encode.length := by wr_omega
            rw [ha, hb]
            exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (List.length_replicate ..))
          have hnI_eq : nI = H.n := rfl
          rw [hnI_eq, hEm]
          sep_apply hsplit_e
          sep_apply (list_encode_eq hAddr H).symm
          sep_apply Assn.list_le_block hloc_len
          sep_run
          sep_entail
          all_goals
            dsimp only [H, hEdgesP, hAddr, xLocP, inXiP, origVP, nI, mCap, sp,
              folioApexBuildCompSpace, X, C, loc, degSum, G, gd, folioApexCompGraph] at *
            try assumption
            try wr_omega
            try (rw [mul_comm]; exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega)))
        · simp only [List.drop_zero]; dsimp only [degSum]; wr_omega
  · unfold folioApexBuildCompCost; dsimp only [X]; wr_omega

/-! ## Section 4: Deterministic linkable module `folioApexCompBuildMod` -/

/-- Deterministic linkable module exporting `"folioApexPrepGlobal"` and `"folioApexBuildCompGraph"`,
parameterized by the `incBuild` and `simpleShadow` procedure names. -/
public def folioApexCompBuildMod (incName shadowName : String) : Module String :=
  ⟨[("folioApexBuildInX", fun _ => folioApexBuildInX),
    ("folioApexExtractXEdges", fun _ => folioApexExtractXEdges),
    ("folioApexCompBfsScan", fun _ => folioApexCompBfsScan),
    ("folioApexCompBfsRun", fun idx => folioApexCompBfsRun (idx "folioApexCompBfsScan")),
    ("folioApexFindComps", fun idx => folioApexFindComps (idx "folioApexCompBfsRun")),
    ("folioApexPrepGlobal", fun idx =>
      folioApexPrepGlobal (idx incName) (idx shadowName)
        (idx "folioApexBuildInX") (idx "folioApexExtractXEdges") (idx "folioApexFindComps")),
    ("folioApexCompDegSum", fun _ => folioApexCompDegSum),
    ("folioApexCompAddVertEdges", fun _ => folioApexCompAddVertEdges),
    ("folioApexBuildCompGraph", fun idx =>
      folioApexBuildCompGraph (idx "folioApexCompDegSum") (idx "folioApexCompAddVertEdges"))]⟩

public theorem folioApexCompBuildMod_noRand (incName shadowName : String) :
    (folioApexCompBuildMod incName shadowName).NoRand := by
  unfold folioApexCompBuildMod; wram_no_rand

public theorem folioApexCompBuildMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    {incName shadowName : String}
    (h : (folioApexCompBuildMod incName shadowName).Placed prog idx)
    (hInc : Meets w prog (idx incName) ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hShadow : Meets w prog (idx shadowName) ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m)) :
    Meets w prog (idx "folioApexPrepGlobal") (folioApexPrepGlobalSpec w) ∧
    Meets w prog (idx "folioApexBuildCompGraph") (folioApexBuildCompGraphSpec w) := by
  have hBX := folioApexBuildInX_meets (w := w)
    (h "folioApexBuildInX" (fun _ => folioApexBuildInX) (by first | mem_step | simp [folioApexCompBuildMod]))
  have hEX := folioApexExtractXEdges_meets (w := w)
    (h "folioApexExtractXEdges" (fun _ => folioApexExtractXEdges) (by first | mem_step | simp [folioApexCompBuildMod]))
  have hBS := folioApexCompBfsScan_meets (w := w)
    (h "folioApexCompBfsScan" (fun _ => folioApexCompBfsScan) (by first | mem_step | simp [folioApexCompBuildMod]))
  have hBR := folioApexCompBfsRun_meets (w := w)
    (h "folioApexCompBfsRun" (fun i => folioApexCompBfsRun (i "folioApexCompBfsScan")) (by first | mem_step | simp [folioApexCompBuildMod])) hBS
  have hFC := folioApexFindComps_meets (w := w)
    (h "folioApexFindComps" (fun i => folioApexFindComps (i "folioApexCompBfsRun")) (by first | mem_step | simp [folioApexCompBuildMod])) hBR
  have hPG := folioApexPrepGlobal_meets (w := w)
    (h "folioApexPrepGlobal" (fun i =>
      folioApexPrepGlobal (i incName) (i shadowName) (i "folioApexBuildInX") (i "folioApexExtractXEdges") (i "folioApexFindComps"))
      (by first | mem_step | simp [folioApexCompBuildMod])) hInc hShadow hBX hEX hFC
  have hDS := folioApexCompDegSum_meets (w := w)
    (h "folioApexCompDegSum" (fun _ => folioApexCompDegSum) (by first | mem_step | simp [folioApexCompBuildMod]))
  have hAV := folioApexCompAddVertEdges_meets (w := w)
    (h "folioApexCompAddVertEdges" (fun _ => folioApexCompAddVertEdges) (by first | mem_step | simp [folioApexCompBuildMod]))
  have hBC := folioApexBuildCompGraph_meets (w := w)
    (h "folioApexBuildCompGraph" (fun i =>
      folioApexBuildCompGraph (i "folioApexCompDegSum") (i "folioApexCompAddVertEdges"))
      (by first | mem_step | simp [folioApexCompBuildMod])) hDS hAV
  exact ⟨hPG, hBC⟩

end FolioApexCompBuild

end

end MinorDecomp
