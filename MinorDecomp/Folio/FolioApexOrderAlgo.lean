/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Wram.Incidence
public import MinorDecomp.Wram.SimpleShadow
public import WordRAM.Std.Bfs
public import WordRAM.Module
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Spec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Suffix-Quotient BFS Exposure Order and `lastNbr` Precomputation (Lemma 11.4 / the apex-or-folio
step of Lemma 14.1)

This file implements and verifies the linear-time preprocessing phase of **Lemma 11.4**
(`par:suffix-quotient`), used by **the apex-or-folio step of Lemma 14.1**:

1. **Pure BFS exposure order & suffix connectivity (`IsBfsDiscovery`, `suffix_connected_of_bfsQueue`):**
   Given a valid graph `H`, a set `X ⊆ V(H)`, and a root `y ∈ V(H) \ X`, a BFS of `H - X` from `y`
   produces a duplicate-free discovery list `disc` of length `c` starting at `y` in which every
   vertex `disc[i]` (`i > 0`) is adjacent in `H` to an earlier vertex `disc[j]` (`j < i`).
   Reversing `disc` yields the exposure order `expOrd` (`expOrd[c - 1] = y`) with inverse map
   `expPos`, so every suffix `U_t = {expOrd[k] | t ≤ k < c}` (`t < c`) contains `y` and induces
   a connected subgraph of `H - X`.
2. **Exact marker-edge characterization (`lastNbr1Val`, `marker_edge_iff_lastNbr1`):**
   Precomputing `lastNbr1[u] = max { expPos[v] + 1 | v ∈ N_H(u) \ X }` (or `0` if `N_H(u) \ X = ∅`)
   gives an exact `O(1)` test for marker edges in the suffix quotient `F / U_t`: for any exposed
   vertex `u` with `expPos[u] < t < c`, `u` has a neighbour in `U_t` if and only if
   `t < lastNbr1[u]`.
3. **Verified parameter-free Word-RAM module (`folioApexOrderMod`):**
   Computes `disc`, `expOrd`, `expPos`, and `lastNbr1` in deterministic `O(H.n + H.m + 1)` time
   with zero baked-in parameters (`folioApexOrderMod_noRand`, `folioApexOrderMod_names_nodup`,
   `folioApexOrderMod_meets`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

namespace FolioApexOrder

/-! ## Section 1: Pure combinatorial definitions and theorems for Lemma 11.4 -/

/-- The marked vertex set `{v < inX.length | inX[v] ≠ 0}`. -/
def inXSet (inX : List ℕ) : Finset ℕ :=
  (Finset.range inX.length).filter fun v => inX.getD v 0 ≠ 0

lemma mem_inXSet {inX : List ℕ} {v : ℕ} :
    v ∈ inXSet inX ↔ v < inX.length ∧ inX.getD v 0 ≠ 0 := by
  simp [inXSet]

/-- `disc` is a valid BFS discovery order of the component of `y` in `H - X`:
1. `disc.Nodup`, `disc` is nonempty with `disc[0] = y`,
2. every vertex of `disc` lies in `V(H) \ X`,
3. every vertex `disc[i]` (`i > 0`) has a neighbour `disc[j]` with `j < i` in `H`,
4. `disc` is closed under edges of `H - X` (hence contains the entire component of `y` in `H - X`). -/
structure IsBfsDiscovery (H : Graph) (X : Finset ℕ) (y : ℕ) (disc : List ℕ) : Prop where
  nodup : disc.Nodup
  nonempty : 0 < disc.length
  head_eq : disc.getD 0 0 = y
  mem_valid : ∀ v ∈ disc, v < H.n ∧ v ∉ X
  parent_earlier : ∀ i, 0 < i → i < disc.length →
    ∃ j < i, H.adj.Adj (disc.getD j 0) (disc.getD i 0)
  closed : ∀ u ∈ disc, ∀ v < H.n, v ∉ X → H.adj.Adj u v → v ∈ disc

/-- Every nonempty prefix `disc.take k` (`1 ≤ k ≤ disc.length`) of a BFS discovery order induces
a connected subgraph of `H` containing `y`. -/
public theorem prefix_connected_of_bfsDiscovery {H : Graph} {X : Finset ℕ} {y : ℕ} {disc : List ℕ}
    (hD : IsBfsDiscovery H X y disc) {k : ℕ} (hk1 : 1 ≤ k) (hkle : k ≤ disc.length) :
    y ∈ (disc.take k).toFinset ∧ H.IsConnectedSet ((disc.take k).toFinset : Set ℕ) := by
  induction k with
  | zero => wr_omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have htake : disc.take 1 = [y] := by
        cases hdisc : disc with
        | nil => have := hD.nonempty; simp [hdisc] at this
        | cons a tl =>
          have ha : a = y := by have := hD.head_eq; simpa [hdisc] using this
          simp [ha]
      rw [htake]
      refine ⟨by simp, ?_⟩
      refine { nonempty := ⟨⟨y, by simp⟩⟩, preconnected := fun a b => ?_ }
      have ha : a.1 = y := by simpa using a.2
      have hb : b.1 = y := by simpa using b.2
      have hab : a = b := Subtype.ext (ha.trans hb.symm)
      subst hab; exact SimpleGraph.Reachable.refl _
    · obtain ⟨hy, hconn⟩ := ih hm (by wr_omega)
      have hmlt : m < disc.length := by wr_omega
      have htake_eq : disc.take (m + 1) = disc.take m ++ [disc[m]'hmlt] :=
        List.take_add_one ▸ by simp [List.getElem?_eq_getElem hmlt]
      have hsub : ((disc.take m).toFinset : Set ℕ) ⊆ ((disc.take (m + 1)).toFinset : Set ℕ) := by
        intro v hv
        simp only [Finset.mem_coe, List.mem_toFinset, htake_eq, List.mem_append] at hv ⊢
        exact Or.inl hv
      have hy' : y ∈ (disc.take (m + 1)).toFinset := hsub hy
      refine ⟨hy', ?_⟩
      obtain ⟨j, hjlt, hadj⟩ := hD.parent_earlier m hm hmlt
      have hj_in : disc.getD j 0 ∈ (disc.take m).toFinset := by
        rw [List.mem_toFinset, List.getD_eq_getElem _ _ (by wr_omega)]
        exact List.mem_iff_getElem.mpr ⟨j, by simp [Nat.min_eq_left (by wr_omega : m ≤ disc.length), hjlt],
          by simp⟩
      have hm_in : disc[m]'hmlt ∈ (disc.take (m + 1)).toFinset := by
        rw [List.mem_toFinset, htake_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
      have hadj_m : H.adj.Adj (disc.getD j 0) (disc[m]'hmlt) := by
        rwa [List.getD_eq_getElem _ _ hmlt] at hadj
      have hreach_sub : ∀ (a b : ((disc.take m).toFinset : Set ℕ)),
          (H.adj.induce ((disc.take (m + 1)).toFinset : Set ℕ)).Reachable
            ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩ := by
        intro a b
        obtain ⟨w⟩ := hconn.preconnected a b
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u v _ huv _ ihw =>
          exact SimpleGraph.Reachable.trans
            (SimpleGraph.Adj.reachable (show (H.adj.induce _).Adj ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ from huv))
            ihw
      have hreach_jm : (H.adj.induce ((disc.take (m + 1)).toFinset : Set ℕ)).Reachable
          ⟨disc.getD j 0, hsub hj_in⟩ ⟨disc[m]'hmlt, hm_in⟩ :=
        SimpleGraph.Adj.reachable hadj_m
      have hmem_cases : ∀ a : ((disc.take (m + 1)).toFinset : Set ℕ),
          (H.adj.induce ((disc.take (m + 1)).toFinset : Set ℕ)).Reachable
            ⟨disc.getD j 0, hsub hj_in⟩ a := by
        intro ⟨v, hv⟩
        simp only [Finset.mem_coe, List.mem_toFinset, htake_eq, List.mem_append,
          List.mem_singleton] at hv
        rcases hv with hv_old | rfl
        · exact hreach_sub ⟨disc.getD j 0, hj_in⟩ ⟨v, List.mem_toFinset.mpr hv_old⟩
        · exact hreach_jm
      refine { nonempty := ⟨⟨y, hy'⟩⟩, preconnected := fun a b => ?_ }
      exact (hmem_cases a).symm.trans (hmem_cases b)

/-- Exposure order `expOrd` and inverse position table `expPos` derived from `disc`. -/
def mkExpOrd (disc : List ℕ) : List ℕ := disc.reverse

/-- Suffix `U_t = {expOrd[k] | t ≤ k < c}`. -/
def suffixSet (expOrd : List ℕ) (t : ℕ) : Finset ℕ :=
  (expOrd.drop t).toFinset

/-- For any `t < disc.length`, the suffix `U_t` of `expOrd = disc.reverse` equals the prefix
`disc.take (disc.length - t)`, contains `y`, lies in `V(H) \ X`, and induces a connected subgraph
of `H` (Lemma 11.4). -/
public theorem suffix_connected_of_bfsDiscovery {H : Graph} {X : Finset ℕ} {y : ℕ} {disc : List ℕ}
    (hD : IsBfsDiscovery H X y disc) {t : ℕ} (ht : t < disc.length) :
    y ∈ suffixSet (mkExpOrd disc) t ∧
    (∀ v ∈ suffixSet (mkExpOrd disc) t, v < H.n ∧ v ∉ X) ∧
    H.IsConnectedSet (suffixSet (mkExpOrd disc) t : Set ℕ) := by
  have heq : suffixSet (mkExpOrd disc) t = (disc.take (disc.length - t)).toFinset := by
    unfold suffixSet mkExpOrd
    rw [List.drop_reverse, List.toFinset_reverse]
  rw [heq]
  obtain ⟨hy, hconn⟩ :=
    prefix_connected_of_bfsDiscovery hD (k := disc.length - t) (by wr_omega) (Nat.sub_le _ _)
  refine ⟨hy, fun v hv => hD.mem_valid v (List.mem_of_mem_take (List.mem_toFinset.mp hv)), hconn⟩

/-- Exact `expPos` table invariant: `expPos.length = n`, `expPos[expOrd[t]] = t` for `t < c`,
and `expPos[v] = c` for `v < n` not in `expOrd`. -/
def IsExpPos (n : ℕ) (expOrd expPos : List ℕ) : Prop :=
  expPos.length = n ∧
  expOrd.Nodup ∧
  (∀ v ∈ expOrd, v < n) ∧
  (∀ t (ht : t < expOrd.length), expPos.getD (expOrd[t]'ht) 0 = t) ∧
  (∀ v < n, v ∉ expOrd → expPos.getD v 0 = expOrd.length)

lemma expPos_lt_iff_mem {n : ℕ} {expOrd expPos : List ℕ} (hP : IsExpPos n expOrd expPos)
    {v : ℕ} (hv : v < n) :
    expPos.getD v 0 < expOrd.length ↔ v ∈ expOrd := by
  by_cases hmem : v ∈ expOrd
  · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [hP.2.2.2.1 t ht]
    exact ⟨fun _ => List.getElem_mem ht, fun _ => ht⟩
  · rw [hP.2.2.2.2 v hv hmem]
    exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h hmem⟩

lemma mem_suffixSet_iff_expPos {n : ℕ} {expOrd expPos : List ℕ} (hP : IsExpPos n expOrd expPos)
    {t v : ℕ} (hv : v < n) :
    v ∈ suffixSet expOrd t ↔ t ≤ expPos.getD v 0 ∧ expPos.getD v 0 < expOrd.length := by
  unfold suffixSet
  rw [List.mem_toFinset]
  constructor
  · intro hdrop
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hdrop
    simp only [List.length_drop, List.getElem_drop] at hk heq
    have hlt : t + k < expOrd.length := by wr_omega
    have hpos := hP.2.2.2.1 (t + k) hlt
    rw [heq] at hpos
    wr_omega
  · rintro ⟨hge, hlt⟩
    have hmem : v ∈ expOrd := (expPos_lt_iff_mem hP hv).mp hlt
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hpos := hP.2.2.2.1 idx hidx
    rw [hpos] at hge
    refine List.mem_iff_getElem.mpr ⟨idx - t, by simp; wr_omega, ?_⟩
    simp only [List.getElem_drop]
    congr 1; wr_omega

/-- Pure computation of `lastNbr1[u] = max { expPos[v] + 1 | v ∈ N_H(u) \ X }` (0 if none),
matching Lemma 11.4. -/
def lastNbr1Step (expPos : List ℕ) (c u : ℕ) (mx v : ℕ) : ℕ :=
  if v ≠ u ∧ expPos.getD v 0 < c then max mx (expPos.getD v 0 + 1) else mx

def lastNbr1OfList (expPos : List ℕ) (c u : ℕ) (nbrs : List ℕ) : ℕ :=
  nbrs.foldl (lastNbr1Step expPos c u) 0

def lastNbr1Table (H : Graph) (expPos : List ℕ) (c : ℕ) : List ℕ :=
  (List.range H.n).map fun u => lastNbr1OfList expPos c u (incNbrList H u)

private lemma lastNbr1OfList_gt_iff (expPos : List ℕ) (c u : ℕ) (nbrs : List ℕ) (t : ℕ) :
    t < lastNbr1OfList expPos c u nbrs ↔
      ∃ v ∈ nbrs, v ≠ u ∧ expPos.getD v 0 < c ∧ t ≤ expPos.getD v 0 := by
  have hgen : ∀ (acc : ℕ) (l : List ℕ),
      t < l.foldl (lastNbr1Step expPos c u) acc ↔
        t < acc ∨ ∃ v ∈ l, v ≠ u ∧ expPos.getD v 0 < c ∧ t ≤ expPos.getD v 0 := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons v tl ih =>
      simp only [List.foldl_cons, ih, lastNbr1Step]
      split_ifs with h
      · simp only [lt_max_iff, List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro ((h1 | h2) | h3)
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨h.1, h.2, by wr_omega⟩)
          · exact Or.inr (Or.inr h3)
        · rintro (h1 | ⟨_, _, h2⟩ | h3)
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr (by wr_omega))
          · exact Or.inr h3
      · constructor
        · rintro (h1 | h2)
          · exact Or.inl h1
          · exact Or.inr (by obtain ⟨w, hw, hrest⟩ := h2; exact ⟨w, List.mem_cons_of_mem _ hw, hrest⟩)
        · rintro (h1 | ⟨w, hw, hw1, hw2, hw3⟩)
          · exact Or.inl h1
          · rcases List.mem_cons.mp hw with rfl | hwtl
            · exact absurd ⟨hw1, hw2⟩ h
            · exact Or.inr ⟨w, hwtl, hw1, hw2, hw3⟩
  simpa [lastNbr1OfList] using hgen 0 nbrs

/-- **Marker-edge characterization (Lemma 11.4):**
For any valid graph `H`, valid `IsExpPos H.n expOrd expPos`, vertex `u < H.n`, and threshold `t`,
`u` has an adjacent vertex in the hidden suffix `U_t = suffixSet expOrd t` iff
`t < (lastNbr1Table H expPos expOrd.length).getD u 0`. -/
public theorem marker_edge_iff_lastNbr1 {H : Graph} {expOrd expPos : List ℕ}
    (hH : H.IsValid) (hP : IsExpPos H.n expOrd expPos) {u t : ℕ} (hu : u < H.n) :
    (∃ v ∈ suffixSet expOrd t, H.adj.Adj u v) ↔
      t < (lastNbr1Table H expPos expOrd.length).getD u 0 := by
  have hget : (lastNbr1Table H expPos expOrd.length).getD u 0 =
      lastNbr1OfList expPos expOrd.length u (incNbrList H u) := by
    rw [List.getD_eq_getElem _ _ (by simp [lastNbr1Table, hu])]
    simp [lastNbr1Table]
  rw [hget, lastNbr1OfList_gt_iff]
  constructor
  · rintro ⟨v, hvS, hadj⟩
    have hv : v < H.n := hP.2.2.1 v (List.mem_of_mem_drop (List.mem_toFinset.mp hvS))
    obtain ⟨hge, hlt⟩ := (mem_suffixSet_iff_expPos hP hv).mp hvS
    obtain ⟨hne, hmem⟩ := (adj_iff_mem_incNbrList (G := H)).mp hadj
    exact ⟨v, hmem, Ne.symm hne, hlt, hge⟩
  · rintro ⟨v, hmem, hne, hlt, hge⟩
    have hv : v < H.n := incNbrList_lt hH hmem
    have hadj : H.adj.Adj u v := (adj_iff_mem_incNbrList (G := H)).mpr ⟨Ne.symm hne, hmem⟩
    exact ⟨v, (mem_suffixSet_iff_expPos hP hv).mpr ⟨hge, hlt⟩, hadj⟩

/-! ## Section 2: Pure step functions for the Word-RAM BFS & `lastNbr1` procedures -/

/-- One relaxation step of the BFS on `H - X`: if `vis[v] = 0`, mark `vis[v] := 1` and append
`v` to `disc`. -/
def bfsRelax (st : List ℕ × List ℕ) (v : ℕ) : List ℕ × List ℕ :=
  if st.1.getD v 0 = 0 then (st.1.set v 1, st.2 ++ [v]) else st

/-- Scan a list of neighbours with `bfsRelax`. -/
def bfsScanList (st : List ℕ × List ℕ) (vs : List ℕ) : List ℕ × List ℕ :=
  vs.foldl bfsRelax st

lemma bfsScanList_take_succ (st : List ℕ × List ℕ) {vs : List ℕ} {r : ℕ} (hr : r < vs.length) :
    bfsScanList st (vs.take (r + 1)) =
      bfsRelax (bfsScanList st (vs.take r)) (vs.getD r 0) := by
  simp only [bfsScanList, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hr]

/-- Invariant maintained during BFS on `H - X` from root `y`:
`vis` has length `H.n`, is `1` on `X ∪ disc` and `0` elsewhere; `disc` is duplicate-free,
starts at `y`, every `disc[i]` (`i > 0`) has an earlier neighbour in `H`, and every vertex in
`disc[0..hd-1]` has all its `H - X` neighbours already in `disc`. -/
structure FolioApexBfsInv (H : Graph) (X : Finset ℕ) (y : ℕ) (vis disc : List ℕ) (hd : ℕ) : Prop where
  vis_len : vis.length = H.n
  nodup : disc.Nodup
  nonempty : 0 < disc.length
  hd_le : hd ≤ disc.length
  head_eq : disc.getD 0 0 = y
  mem_valid : ∀ v ∈ disc, v < H.n ∧ v ∉ X
  vis_zero_iff : ∀ v < H.n, vis.getD v 0 = 0 ↔ v ∉ X ∧ v ∉ disc
  parent_earlier : ∀ i, 0 < i → i < disc.length →
    ∃ j < i, H.adj.Adj (disc.getD j 0) (disc.getD i 0)
  done_closed : ∀ i < hd, ∀ v < H.n, v ∉ X → H.adj.Adj (disc.getD i 0) v → v ∈ disc

lemma FolioApexBfsInv.disc_length_le {H : Graph} {X : Finset ℕ} {y : ℕ} {vis disc : List ℕ} {hd : ℕ}
    (hI : FolioApexBfsInv H X y vis disc hd) : disc.length ≤ H.n :=
  length_le_of_nodup hI.nodup (fun x hx => (hI.mem_valid x hx).1)

lemma FolioApexBfsInv.toDiscovery {H : Graph} {X : Finset ℕ} {y : ℕ} {vis disc : List ℕ}
    (hI : FolioApexBfsInv H X y vis disc disc.length) : IsBfsDiscovery H X y disc where
  nodup := hI.nodup
  nonempty := hI.nonempty
  head_eq := hI.head_eq
  mem_valid := hI.mem_valid
  parent_earlier := hI.parent_earlier
  closed := fun u hu v hv hvX hadj => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    exact hI.done_closed i hi v hv hvX (by rwa [List.getD_eq_getElem _ _ hi])

/-- Invariant during a single vertex scan `u = disc[hd]` after scanning `prefix` of `incNbrList H u`. -/
lemma bfsRelax_preserves {H : Graph} {X : Finset ℕ} {y : ℕ} {vis disc : List ℕ} {hd : ℕ}
    (hH : H.IsValid) (hI : FolioApexBfsInv H X y vis disc hd) (hhd : hd < disc.length)
    {v : ℕ} (hv_mem : v ∈ incNbrList H (disc.getD hd 0)) :
    let st' := bfsRelax (vis, disc) v
    FolioApexBfsInv H X y st'.1 st'.2 hd ∧
    (∀ w ∈ disc, w ∈ st'.2) ∧
    (∀ i < disc.length, st'.2.getD i 0 = disc.getD i 0) ∧
    (v ∉ X → v ∈ st'.2) := by
  have hv_lt : v < H.n := incNbrList_lt hH hv_mem
  have hu_mem : disc.getD hd 0 ∈ disc := by
    rw [List.getD_eq_getElem _ _ hhd]; exact List.getElem_mem hhd
  unfold bfsRelax
  dsimp only
  split_ifs with hvis
  · have ⟨hvX, hvD⟩ := (hI.vis_zero_iff v hv_lt).mp hvis
    have hne : disc.getD hd 0 ≠ v := fun h => hvD (h ▸ hu_mem)
    have hadj : H.adj.Adj (disc.getD hd 0) v := (adj_iff_mem_incNbrList (G := H)).mpr ⟨hne, hv_mem⟩
    have hnodup' : (disc ++ [v]).Nodup :=
      List.nodup_append.mpr ⟨hI.nodup, List.nodup_singleton v, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hvD (h ▸ ha)⟩
    have hpre : ∀ i (hi : i < disc.length), (disc ++ [v]).getD i 0 = disc.getD i 0 := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hi,
        ← List.getD_eq_getElem _ _ hi]
    refine ⟨?_, fun w hw => List.mem_append_left _ hw, hpre, fun _ => by simp⟩
    refine
      { vis_len := by simp [hI.vis_len]
        nodup := hnodup'
        nonempty := by simp
        hd_le := by simp; wr_omega
        head_eq := by rw [hpre 0 hI.nonempty, hI.head_eq]
        mem_valid := fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact hI.mem_valid w hw
          · simp only [List.mem_singleton] at hw; subst hw; exact ⟨hv_lt, hvX⟩
        vis_zero_iff := fun w hw => by
          by_cases hwv : w = v
          · subst hwv
            rw [getD_set_self (hI.vis_len ▸ hw)]
            simp
          · rw [getD_set_ne hwv, hI.vis_zero_iff w hw]
            simp [hwv]
        parent_earlier := fun i hi hlt => by
          simp only [List.length_append, List.length_singleton] at hlt
          by_cases hil : i < disc.length
          · obtain ⟨j, hj, hadj'⟩ := hI.parent_earlier i hi hil
            exact ⟨j, hj, by rw [hpre j (by wr_omega), hpre i hil]; exact hadj'⟩
          · have hieq : i = disc.length := by wr_omega
            subst hieq
            refine ⟨hd, hhd, ?_⟩
            have hget_last : (disc ++ [v]).getD disc.length 0 = v := by
              rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
              simp
            rw [hpre hd hhd, hget_last]
            exact hadj
        done_closed := fun i hi w hw hwX hadj' => by
          have hi' : i < disc.length := by wr_omega
          rw [hpre i hi'] at hadj'
          exact List.mem_append_left _ (hI.done_closed i hi w hw hwX hadj') }
  · refine ⟨hI, fun _ h => h, fun _ _ => rfl, fun hvX => ?_⟩
    by_contra hvD
    exact hvis ((hI.vis_zero_iff v hv_lt).mpr ⟨hvX, hvD⟩)

lemma bfsScanList_preserves {H : Graph} {X : Finset ℕ} {y : ℕ} {hd : ℕ}
    (hH : H.IsValid) {vs : List ℕ} {vis disc : List ℕ}
    (hsub : ∀ v ∈ vs, v ∈ incNbrList H (disc.getD hd 0))
    (hI : FolioApexBfsInv H X y vis disc hd) (hhd : hd < disc.length) :
    let st' := bfsScanList (vis, disc) vs
    FolioApexBfsInv H X y st'.1 st'.2 hd ∧
    (∀ w ∈ disc, w ∈ st'.2) ∧
    (∀ i < disc.length, st'.2.getD i 0 = disc.getD i 0) ∧
    (∀ v ∈ vs, v ∉ X → v ∈ st'.2) := by
  induction vs generalizing vis disc with
  | nil => exact ⟨hI, fun _ h => h, fun _ _ => rfl, fun _ h => by simp at h⟩
  | cons v tl ih =>
    have hv_mem : v ∈ incNbrList H (disc.getD hd 0) := hsub v List.mem_cons_self
    obtain ⟨hI1, hmon1, hpre1, hv_in1⟩ := bfsRelax_preserves hH hI hhd hv_mem
    have hhd1 : hd < (bfsRelax (vis, disc) v).2.length := by
      unfold bfsRelax; split_ifs <;> simp <;> wr_omega
    have hsub1 : ∀ w ∈ tl, w ∈ incNbrList H ((bfsRelax (vis, disc) v).2.getD hd 0) := by
      intro w hw
      rw [hpre1 hd hhd]
      exact hsub w (List.mem_cons_of_mem _ hw)
    have hsc : bfsScanList (vis, disc) (v :: tl) =
        bfsScanList ((bfsRelax (vis, disc) v).1, (bfsRelax (vis, disc) v).2) tl := rfl
    obtain ⟨hI2, hmon2, hpre2, hall2⟩ := ih hsub1 hI1 hhd1
    rw [hsc]
    refine ⟨hI2, fun w hw => hmon2 w (hmon1 w hw),
      fun i hi => by
        have hi1 : i < (bfsRelax (vis, disc) v).2.length := by
          unfold bfsRelax; split_ifs <;> simp <;> wr_omega
        rw [hpre2 i hi1, hpre1 i hi],
      fun w hw hwX => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hwtl
    · exact hmon2 w (hv_in1 hwX)
    · exact hall2 w hwtl hwX

lemma bfsScanList_length_ge (vis disc vs : List ℕ) :
    disc.length ≤ (bfsScanList (vis, disc) vs).2.length := by
  induction vs generalizing vis disc with
  | nil => exact le_rfl
  | cons v tl ih =>
    refine le_trans ?_ (ih (bfsRelax (vis, disc) v).1 (bfsRelax (vis, disc) v).2)
    unfold bfsRelax; split_ifs <;> simp

lemma bfsScanList_advance_hd {H : Graph} {X : Finset ℕ} {y : ℕ} {vis disc : List ℕ} {hd : ℕ}
    (hH : H.IsValid) (hI : FolioApexBfsInv H X y vis disc hd) (hhd : hd < disc.length) :
    let st' := bfsScanList (vis, disc) (incNbrList H (disc.getD hd 0))
    FolioApexBfsInv H X y st'.1 st'.2 (hd + 1) := by
  obtain ⟨hI', _, hpre, hall⟩ := bfsScanList_preserves hH (fun _ h => h) hI hhd
  refine
    { vis_len := hI'.vis_len
      nodup := hI'.nodup
      nonempty := hI'.nonempty
      hd_le := by
        have := bfsScanList_length_ge vis disc (incNbrList H (disc.getD hd 0))
        wr_omega
      head_eq := hI'.head_eq
      mem_valid := hI'.mem_valid
      vis_zero_iff := hI'.vis_zero_iff
      parent_earlier := hI'.parent_earlier
      done_closed := fun i hi v hv hvX hadj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hI'.done_closed i hlt v hv hvX hadj
        · rw [hpre i hhd] at hadj
          exact hall v (adj_iff_mem_incNbrList.mp hadj).2 hvX }

/-! ## Section 3: Verified parameter-free Word-RAM procedures and module `folioApexOrderMod` -/

/-- Initialize `vis[0..n-1]`: `vis[v] = 0` iff `inX[v] = 0`, else `1`. -/
wram_def folioApexBfsInit (inX, n, vis) {
  for v in 0 .. n {
    if mem[inX + v] == 0 {
      mem[vis + v] := 0
    } else {
      mem[vis + v] := 1
    }
  }
  return 0
}

/-- Scan the adjacency list of `u` during BFS on `H - X`, appending newly discovered vertices
to `disc` starting at `tl`, and returning the new tail `tl`. -/
wram_def folioApexBfsScan (o, nb, vis, disc, u, tl) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  for j in lo .. hi {
    v := mem[nb + j]
    if mem[vis + v] == 0 {
      mem[vis + v] := 1
      mem[disc + tl] := v
      tl := tl + 1
    } else {
      skip
    }
  }
  return tl
}

/-- Run BFS on `H - X` from root `y` (`vis` initialized by `folioApexBfsInit`), filling
`disc[0..c-1]` and returning `c`. -/
wram_def folioApexBfsLoop (scanP : ℕ) (o, nb, vis, disc, y) {
  mem[vis + y] := 1
  mem[disc] := y
  hd := 0
  tl := 1
  while hd < tl {
    u := mem[disc + hd]
    tl := scanP(o, nb, vis, disc, u, tl)
    hd := hd + 1
  }
  return tl
}

/-- Reverse `disc[0..c-1]` into `expOrd[0..c-1]` and build `expPos[0..n-1]`
(`expPos[expOrd[t]] = t` for `t < c`, `expPos[v] = c` otherwise). -/
wram_def folioApexReverseOrder (disc, n, c, expOrd, expPos) {
  for v in 0 .. n {
    mem[expPos + v] := c
  }
  for t in 0 .. c {
    v := mem[disc + (c - 1 - t)]
    mem[expOrd + t] := v
    mem[expPos + v] := t
  }
  return 0
}

/-- Compute `lastNbr1[u] = max { expPos[v] + 1 | v ∈ N_H(u) \ X }` (0 if none) for one vertex `u`. -/
wram_def folioApexLastNbrVert (o, nb, expPos, c, u) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  mx := 0
  for j in lo .. hi {
    v := mem[nb + j]
    if v == u {
      skip
    } else {
      pos := mem[expPos + v]
      if pos < c {
        cand := pos + 1
        if mx < cand {
          mx := cand
        } else {
          skip
        }
      } else {
        skip
      }
    }
  }
  return mx
}

/-- Fill `lastNbr1[0..n-1]` by calling `folioApexLastNbrVert` for each vertex `u < n`. -/
wram_def folioApexLastNbrAll (lnVertP : ℕ) (o, nb, expPos, n, c, lastNbr1) {
  for u in 0 .. n {
    mx := lnVertP(o, nb, expPos, c, u)
    mem[lastNbr1 + u] := mx
  }
  return 0
}

/-- Complete Lemma 11.4 preprocessing on a component graph `H` with marked set `inX` and root
`y ∈ V(H) \ X`: allocates `vis, disc, expOrd, expPos, lastNbr1` (all `n`-word arrays, using
`5 * n` cells from `hp` — or writes into caller-supplied buffers at `hp + 0*n, ..., hp + 4*n`),
and returns `c = |C_y|`. -/
wram_def folioApexPrepareSweep (initP loopP revP lnAllP : ℕ) (o, nb, inX, n, y, hp) {
  visBuf := hp
  discBuf := visBuf + n
  expOrdBuf := discBuf + n
  expPosBuf := expOrdBuf + n
  lnBuf := expPosBuf + n
  _z1 := initP(inX, n, visBuf)
  c := loopP(o, nb, visBuf, discBuf, y)
  _z2 := revP(discBuf, n, c, expOrdBuf, expPosBuf)
  _z3 := lnAllP(o, nb, expPosBuf, n, c, lnBuf)
  return c
}

/-! ### Specifications -/

/-- Specification of `folioApexBfsInit`. -/
def folioApexBfsInitSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (inX, vis) args => ⨆ inXPtr : ℕ,
    ⌜args = [inXPtr, inX.length, vis] ∧ 10 < 2 ^ w ∧
      inXPtr + inX.length < 2 ^ w ∧ vis + inX.length < 2 ^ w⌝ *
    Assn.list inXPtr inX * Assn.free vis inX.length * $ ((40 * inX.length + 30 : ℕ) : ℤ)
  post := fun (inX, vis) args _ => ⨆ inXPtr : ℕ,
    ⌜args = [inXPtr, inX.length, vis]⌝ *
    Assn.list inXPtr inX *
    Assn.list vis (inX.map fun x => if x = 0 then 0 else 1)

/-- Specification of `folioApexBfsScan`. -/
def folioApexBfsScanSpec (w : ℕ) : Spec (Graph × Finset ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (H, X, y, vis, disc, hd) args => ⨆ (o : ℕ) (nb : ℕ) (visP : ℕ) (discP : ℕ),
    ⌜args = [o, nb, visP, discP, disc.getD hd 0, disc.length] ∧
      10 < 2 ^ w ∧ H.IsValid ∧ FolioApexBfsInv H X y vis disc hd ∧ hd < disc.length ∧
      o + H.n + 1 < 2 ^ w ∧ nb + start (incNbrList H) H.n < 2 ^ w ∧
      visP + H.n < 2 ^ w ∧ discP + H.n < 2 ^ w⌝ *
    Assn.adj o nb H.n (incNbrList H) *
    Assn.list visP vis *
    Assn.list discP (padList H.n disc) *
    $ ((60 * (incNbrList H (disc.getD hd 0)).length + 40 : ℕ) : ℤ)
  post := fun (H, _X, _y, vis, disc, hd) args v => ⨆ (o : ℕ) (nb : ℕ) (visP : ℕ) (discP : ℕ),
    let st' := bfsScanList (vis, disc) (incNbrList H (disc.getD hd 0))
    ⌜args = [o, nb, visP, discP, disc.getD hd 0, disc.length] ∧ v = st'.2.length⌝ *
    Assn.adj o nb H.n (incNbrList H) *
    Assn.list visP st'.1 *
    Assn.list discP (padList H.n st'.2)

/-- Specification of `folioApexBfsLoop`. -/
def folioApexBfsLoopSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (H, inX, y) args => ⨆ (o : ℕ) (nb : ℕ) (visP : ℕ) (discP : ℕ),
    ⌜args = [o, nb, visP, discP, y] ∧
      10 < 2 ^ w ∧ H.IsValid ∧ inX.length = H.n ∧ y < H.n ∧ inX.getD y 0 = 0 ∧
      o + H.n + 1 < 2 ^ w ∧ nb + start (incNbrList H) H.n < 2 ^ w ∧
      visP + H.n < 2 ^ w ∧ discP + H.n < 2 ^ w⌝ *
    Assn.adj o nb H.n (incNbrList H) *
    Assn.list visP (inX.map fun x => if x = 0 then 0 else 1) *
    Assn.free discP H.n *
    $ ((60 * start (incNbrList H) H.n + 100 * H.n + 60 : ℕ) : ℤ)
  post := fun (H, inX, y) args c => ⨆ (o : ℕ) (nb : ℕ) (visP : ℕ) (discP : ℕ) (vis : List ℕ) (disc : List ℕ),
    ⌜args = [o, nb, visP, discP, y] ∧ c = disc.length ∧
      IsBfsDiscovery H (inXSet inX) y disc ∧ vis.length = H.n⌝ *
    Assn.adj o nb H.n (incNbrList H) *
    Assn.list visP vis *
    Assn.list discP (padList H.n disc)

/-- Specification of `folioApexReverseOrder`. -/
def folioApexReverseOrderSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, disc) args => ⨆ (discP : ℕ) (expOrdP : ℕ) (expPosP : ℕ),
    ⌜args = [discP, n, disc.length, expOrdP, expPosP] ∧
      10 < 2 ^ w ∧ disc.Nodup ∧ (∀ v ∈ disc, v < n) ∧
      discP + n < 2 ^ w ∧ expOrdP + n < 2 ^ w ∧ expPosP + n < 2 ^ w⌝ *
    Assn.list discP (padList n disc) *
    Assn.free expOrdP n * Assn.free expPosP n *
    $ ((80 * n + 60 : ℕ) : ℤ)
  post := fun (n, disc) args _ => ⨆ (discP : ℕ) (expOrdP : ℕ) (expPosP : ℕ) (expPos : List ℕ),
    ⌜args = [discP, n, disc.length, expOrdP, expPosP] ∧
      IsExpPos n (mkExpOrd disc) expPos⌝ *
    Assn.list discP (padList n disc) *
    Assn.list expOrdP (padList n (mkExpOrd disc)) *
    Assn.list expPosP expPos

/-- Specification of `folioApexLastNbrVert`. -/
def folioApexLastNbrVertSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (H, expPos, c, u) args => ⨆ (o : ℕ) (nb : ℕ) (expPosP : ℕ),
    ⌜args = [o, nb, expPosP, c, u] ∧
      10 < 2 ^ w ∧ H.IsValid ∧ expPos.length = H.n ∧ c ≤ H.n ∧ u < H.n ∧
      o + H.n + 1 < 2 ^ w ∧ nb + start (incNbrList H) H.n < 2 ^ w ∧
      expPosP + H.n < 2 ^ w⌝ *
    Assn.adj o nb H.n (incNbrList H) *
    Assn.list expPosP expPos *
    $ ((70 * (incNbrList H u).length + 40 : ℕ) : ℤ)
  post := fun (H, expPos, c, u) args mx => ⨆ (o : ℕ) (nb : ℕ) (expPosP : ℕ),
    ⌜args = [o, nb, expPosP, c, u] ∧ mx = lastNbr1OfList expPos c u (incNbrList H u)⌝ *
    Assn.adj o nb H.n (incNbrList H) *
    Assn.list expPosP expPos

/-- Specification of `folioApexLastNbrAll`. -/
def folioApexLastNbrAllSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (H, expPos, c) args => ⨆ (o : ℕ) (nb : ℕ) (expPosP : ℕ) (lnP : ℕ),
    ⌜args = [o, nb, expPosP, H.n, c, lnP] ∧
      10 < 2 ^ w ∧ H.IsValid ∧ expPos.length = H.n ∧ c ≤ H.n ∧
      o + H.n + 1 < 2 ^ w ∧ nb + start (incNbrList H) H.n < 2 ^ w ∧
      expPosP + H.n < 2 ^ w ∧ lnP + H.n < 2 ^ w⌝ *
    Assn.adj o nb H.n (incNbrList H) *
    Assn.list expPosP expPos *
    Assn.free lnP H.n *
    $ ((70 * start (incNbrList H) H.n + 95 * H.n + 40 : ℕ) : ℤ)
  post := fun (H, expPos, c) args _ => ⨆ (o : ℕ) (nb : ℕ) (expPosP : ℕ) (lnP : ℕ),
    ⌜args = [o, nb, expPosP, H.n, c, lnP]⌝ *
    Assn.adj o nb H.n (incNbrList H) *
    Assn.list expPosP expPos *
    Assn.list lnP (lastNbr1Table H expPos c)

/-- Complete preprocessing specification of `folioApexPrepareSweep` (Lemma 11.4):
from `Assn.adj o nb H.n (incNbrList H)`, `inX`, root `y ∈ V(H) \ X`, and `5 * H.n + r` free words
at `hp`, fills:
* `hp + 0 * H.n`: scratch `vis` (`H.n` words),
* `hp + 1 * H.n`: BFS discovery queue `disc` padded to `H.n`,
* `hp + 2 * H.n`: exposure order `expOrd = disc.reverse` padded to `H.n`,
* `hp + 3 * H.n`: inverse position table `expPos` (`H.n` words, satisfying `IsExpPos`),
* `hp + 4 * H.n`: `lastNbr1Table H expPos c` (`H.n` words),
preserving trailing free memory `Assn.free (hp + 5 * H.n) r`, and returns `c = disc.length`. -/
public def folioApexPrepareSweepSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (H, inX, y, r) args => ⨆ (o : ℕ) (nb : ℕ) (inXPtr : ℕ) (hp : ℕ),
    ⌜args = [o, nb, inXPtr, H.n, y, hp] ∧
      10 < 2 ^ w ∧ H.IsValid ∧ inX.length = H.n ∧ y < H.n ∧ inX.getD y 0 = 0 ∧
      o + H.n + 1 < 2 ^ w ∧ nb + start (incNbrList H) H.n < 2 ^ w ∧
      inXPtr + H.n < 2 ^ w ∧ hp + 5 * H.n + r < 2 ^ w⌝ *
    Assn.adj o nb H.n (incNbrList H) *
    Assn.list inXPtr inX *
    Assn.free hp (5 * H.n + r) *
    $ ((150 * start (incNbrList H) H.n + 420 * H.n + 340 : ℕ) : ℤ)
  post := fun (H, inX, y, r) args c => ⨆ (o : ℕ) (nb : ℕ) (inXPtr : ℕ) (hp : ℕ) (disc : List ℕ) (expPos : List ℕ),
    ⌜args = [o, nb, inXPtr, H.n, y, hp] ∧ c = disc.length ∧
      IsBfsDiscovery H (inXSet inX) y disc ∧
      IsExpPos H.n (mkExpOrd disc) expPos⌝ *
    Assn.adj o nb H.n (incNbrList H) *
    Assn.list inXPtr inX *
    Assn.block hp H.n *
    Assn.list (hp + H.n) (padList H.n disc) *
    Assn.list (hp + 2 * H.n) (padList H.n (mkExpOrd disc)) *
    Assn.list (hp + 3 * H.n) expPos *
    Assn.list (hp + 4 * H.n) (lastNbr1Table H expPos c) *
    Assn.free (hp + 5 * H.n) r

/-! ### Verification of every procedure -/

theorem folioApexBfsInit_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexBfsInit) :
    Meets w prog f (folioApexBfsInitSpec w) := by
  sep_enter ⟨inX, vis⟩ with h10 hinX hvis
  let fval (k : ℕ) : List ℕ :=
    (inX.take k).map (fun x => if x = 0 then 0 else 1) ++ List.replicate (inX.length - k) 0
  have hfval_len : ∀ k ≤ inX.length, (fval k).length = inX.length := fun k hk => by
    simp [fval, Nat.min_eq_left hk]; wr_omega
  sep_apply (show Assn.free vis inX.length = Assn.list vis (fval 0) by simp [fval, Assn.free])
  sep_for fun v =>
    ⟨[inXPtr, inX.length, vis, v], v ≤ inX.length, 25 * (inX.length - v) + 10,
      [Assn.list inXPtr inX, Assn.list vis (fval v)]⟩
  · have hlen := hfval_len v (by wr_omega)
    have hset : ∀ val, (fval v).set v val =
        (inX.take v).map (fun x => if x = 0 then 0 else 1) ++ val :: List.replicate (inX.length - (v + 1)) 0 := by
      intro val
      unfold fval
      have hlp : ((inX.take v).map (fun x => if x = 0 then 0 else 1)).length = v := by
        simp [Nat.min_eq_left (by wr_omega : v ≤ inX.length)]
      rw [List.set_append, hlp]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self,
        show inX.length - v = (inX.length - (v + 1)) + 1 by wr_omega,
        List.replicate_succ, List.set_cons_zero]
    have hstep : ∀ val, (val = if inX[v]'hhi = 0 then 0 else 1) →
        (fval v).set v val = fval (v + 1) := by
      intro val hval
      rw [hset val, hval]
      unfold fval
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.map_append]
      simp [List.append_assoc]
    sep_step -- if mem[inX + v] == 0
    · sep_run
      exact hstep 0 (by simp [hcond])
    · sep_run
      exact hstep 1 (by simp [hcond])
  · have hfin : fval inX.length = inX.map (fun x => if x = 0 then 0 else 1) := by
      simp [fval]
    rw [hfin]
    sep_run

theorem folioApexBfsScan_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexBfsScan) :
    Meets w prog f (folioApexBfsScanSpec w) := by
  sep_enter ⟨H, X, y, vis, disc, hd⟩ with h10 hH hI hhd ho hnb hvisP hdiscP
  sep_apply (adj_eq o nb H.n (incNbrList H)).symm
  have hu_lt : disc.getD hd 0 < H.n :=
    (hI.mem_valid _ (by rw [List.getD_eq_getElem _ _ hhd]; exact List.getElem_mem hhd)).1
  have hlo := length_offsets H.n (incNbrList H)
  have hO0 : (offsets H.n (incNbrList H))[disc.getD hd 0]'(by wr_omega) =
      start (incNbrList H) (disc.getD hd 0) := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets H.n (incNbrList H))[disc.getD hd 0 + 1]'(by wr_omega) =
      start (incNbrList H) (disc.getD hd 0) + (incNbrList H (disc.getD hd 0)).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
  sep_step -- lo := mem[o + u]
  sep_step -- hi := mem[o + u + 1]
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hS0 : bfsScanList (vis, disc) ((incNbrList H (disc.getD hd 0)).take
      (start (incNbrList H) (disc.getD hd 0) - start (incNbrList H) (disc.getD hd 0))) =
      (vis, disc) := by simp [bfsScanList]
  sep_apply (congrArg (fun st => Assn.list visP st.1) hS0).symm
  sep_apply (congrArg (fun st => Assn.list discP (padList H.n st.2)) hS0).symm
  have hS0len : disc.length = (bfsScanList (vis, disc) ((incNbrList H (disc.getD hd 0)).take
      (start (incNbrList H) (disc.getD hd 0) - start (incNbrList H) (disc.getD hd 0)))).2.length := by
    rw [hS0]
  rw [hS0len]
  sep_for (fun j (v_t : ℕ) =>
    let st := bfsScanList (vis, disc) ((incNbrList H (disc.getD hd 0)).take
      (j - start (incNbrList H) (disc.getD hd 0)))
    ⟨[o, nb, visP, discP, disc.getD hd 0, st.2.length,
      start (incNbrList H) (disc.getD hd 0),
      start (incNbrList H) (disc.getD hd 0) + (incNbrList H (disc.getD hd 0)).length, j, v_t],
      start (incNbrList H) (disc.getD hd 0) ≤ j,
      50 * (start (incNbrList H) (disc.getD hd 0) + (incNbrList H (disc.getD hd 0)).length - j) + 10,
      [Assn.list o (offsets H.n (incNbrList H)),
       Assn.list nb (targets H.n (incNbrList H)),
       Assn.list visP st.1,
       Assn.list discP (padList H.n st.2)]⟩)
    with v_t
  · obtain ⟨r, rfl⟩ : ∃ r, j = start (incNbrList H) (disc.getD hd 0) + r :=
      ⟨j - start (incNbrList H) (disc.getD hd 0), by wr_omega⟩
    have hr : r < (incNbrList H (disc.getD hd 0)).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start (incNbrList H) (disc.getD hd 0) + r + 1 - start (incNbrList H) (disc.getD hd 0) =
        r + 1 by wr_omega, bfsScanList_take_succ _ hr]
    have hsub : ∀ x ∈ (incNbrList H (disc.getD hd 0)).take r, x ∈ incNbrList H (disc.getD hd 0) :=
      fun x hx => List.mem_of_mem_take hx
    have hIr := (bfsScanList_preserves hH hsub hI hhd).1
    generalize bfsScanList (vis, disc) ((incNbrList H (disc.getD hd 0)).take r) = S at hIr ⊢
    obtain ⟨vis', disc'⟩ := S
    simp only at hIr ⊢
    have hlnb : (targets H.n (incNbrList H)).length = start (incNbrList H) H.n := length_targets _ _
    have hsu := start_succ (incNbrList H) (disc.getD hd 0)
    have hsn := start_mono (incNbrList H) (show disc.getD hd 0 + 1 ≤ H.n by wr_omega)
    have hNB : (targets H.n (incNbrList H))[start (incNbrList H) (disc.getD hd 0) + r]'(by wr_omega) =
        (incNbrList H (disc.getD hd 0)).getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu_lt hr]
    have hv_mem : (incNbrList H (disc.getD hd 0)).getD r 0 ∈ incNbrList H (disc.getD hd 0) := by
      rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    have hv_lt : (incNbrList H (disc.getD hd 0)).getD r 0 < H.n := incNbrList_lt hH hv_mem
    have hvis_len := hIr.vis_len
    have hdisc_le := hIr.disc_length_le
    have hpad_len : (padList H.n disc').length = H.n := length_padList hdisc_le
    sep_step -- v := mem[nb + j]
    rw [hNB] at hv; subst hv
    have hgetV : vis'[(incNbrList H (disc.getD hd 0)).getD r 0]'(by wr_omega) =
        vis'.getD ((incNbrList H (disc.getD hd 0)).getD r 0) 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[vis + v] == 0
    · have hv0 : vis'.getD ((incNbrList H (disc.getD hd 0)).getD r 0) 0 = 0 := hgetV ▸ hcond
      have hnot_in : (incNbrList H (disc.getD hd 0)).getD r 0 ∉ disc' :=
        ((hIr.vis_zero_iff _ hv_lt).mp hv0).2
      have hdisc_lt : disc'.length < H.n := by
        have := length_le_of_nodup (List.nodup_cons.mpr ⟨hnot_in, hIr.nodup⟩) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hv_lt
          · exact (hIr.mem_valid x hx).1)
        simpa using this
      unfold bfsRelax
      simp only [hv0, ↓reduceIte]
      sep_step -- mem[vis + v] := 1
      sep_step -- mem[disc + tl] := v
      rw [padList_set_append hdisc_lt]
      sep_run
    · have hvne : vis'.getD ((incNbrList H (disc.getD hd 0)).getD r 0) 0 ≠ 0 := hgetV ▸ hcond
      unfold bfsRelax
      simp only [hvne, ↓reduceIte]
      sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    rw [adj_eq o nb H.n (incNbrList H)]
    sep_entail

/-- Sum of degrees over a duplicate-free list of vertices `< H.n` is at most `start (incNbrList H) H.n`. -/
private lemma sum_deg_le_start {H : Graph} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ u ∈ l, u < H.n) :
    (l.map fun u => (incNbrList H u).length).sum ≤ start (incNbrList H) H.n := by
  have hsum : (l.map fun u => (incNbrList H u).length).sum =
      ∑ u ∈ l.toFinset, (incNbrList H u).length := by
    rw [List.sum_toFinset _ hnd]
  rw [hsum]
  have hsub : l.toFinset ⊆ Finset.range H.n := fun u hu =>
    Finset.mem_range.mpr (hlt u (List.mem_toFinset.mp hu))
  have hle : ∑ u ∈ l.toFinset, (incNbrList H u).length ≤
      ∑ u ∈ Finset.range H.n, (incNbrList H u).length :=
    Finset.sum_le_sum_of_subset hsub
  have hstart : ∀ k, ∑ u ∈ Finset.range k, (incNbrList H u).length = start (incNbrList H) k := by
    intro k
    induction k with
    | zero => simp [start]
    | succ k ih => rw [Finset.sum_range_succ, ih, start_succ]
  rw [hstart H.n] at hle
  exact hle

theorem folioApexBfsLoop_meets {w : ℕ} {prog : Program} {f fScan : ℕ}
    (hp : prog.procs[f]? = some (folioApexBfsLoop fScan))
    (hScan : Meets w prog fScan (folioApexBfsScanSpec w)) :
    Meets w prog f (folioApexBfsLoopSpec w) := by
  sep_enter ⟨H, inX, y⟩ with h10 hH hinXlen hy hy0 ho hnb hvisP hdiscP
  let vis0 := inX.map fun x => if x = 0 then 0 else 1
  have hvis0_len : vis0.length = H.n := by simp [vis0, hinXlen]
  have hdisc0_len : (List.replicate H.n 0).length = H.n := by simp
  sep_apply (show Assn.free discP H.n = Assn.list discP (List.replicate H.n 0) from rfl)
  sep_step -- mem[vis + y] := 1
  sep_step -- mem[disc] := y
  sep_step -- hd := 0
  sep_step -- tl := 1
  have hdisc_init : (List.replicate H.n 0).set 0 y = padList H.n [y] := by
    unfold padList
    have hpos : 0 < H.n := by wr_omega
    rw [show H.n = (H.n - 1) + 1 by wr_omega, List.replicate_succ, List.set_cons_zero]
    simp
  rw [hdisc_init]
  have hI0 : FolioApexBfsInv H (inXSet inX) y (vis0.set y 1) [y] 0 := by
    refine
      { vis_len := by simp [hvis0_len]
        nodup := List.nodup_singleton y
        nonempty := by simp
        hd_le := by simp
        head_eq := rfl
        mem_valid := fun v hv => by
          simp only [List.mem_singleton] at hv; subst hv
          exact ⟨hy, fun h => (mem_inXSet.mp h).2 hy0⟩
        vis_zero_iff := fun v hv => by
          by_cases hvy : v = y
          · subst hvy
            rw [getD_set_self (hvis0_len ▸ hv)]
            simp
          · rw [getD_set_ne hvy]
            have hget : vis0.getD v 0 = if inX.getD v 0 = 0 then 0 else 1 := by
              rw [List.getD_eq_getElem _ _ (by simp [vis0, hinXlen, hv]),
                List.getElem_map, ← List.getD_eq_getElem _ 0 (by wr_omega)]
            rw [hget, mem_inXSet]
            simp only [hinXlen, hv, true_and, List.mem_singleton, hvy, not_false_eq_true, and_true]
            split_ifs with h <;> simp only [eq_self, true_iff, false_iff, ne_eq, not_not] <;> exact h
        parent_earlier := fun i hi hlt => by simp at hlt; wr_omega
        done_closed := fun i hi => by wr_omega }
  let doneDeg (disc : List ℕ) (hd : ℕ) : ℕ :=
    ((disc.take hd).map fun u => (incNbrList H u).length).sum
  have hdone_le : ∀ vis disc hd, FolioApexBfsInv H (inXSet inX) y vis disc hd →
      doneDeg disc hd ≤ start (incNbrList H) H.n := fun vis disc hd hI =>
    sum_deg_le_start (hI.nodup.sublist (List.take_sublist hd disc))
      (fun u hu => (hI.mem_valid u (List.mem_of_mem_take hu)).1)
  have hdone0 : doneDeg [y] 0 = 0 := by simp [doneDeg]
  sep_while (fun (st : List ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[o, nb, visP, discP, y, st.2.2.1, st.2.1.length, st.2.2.2],
      FolioApexBfsInv H (inXSet inX) y st.1 st.2.1 st.2.2.1,
      60 * (start (incNbrList H) H.n - doneDeg st.2.1 st.2.2.1) + 90 * (H.n - st.2.2.1) + 20,
      [Assn.adj o nb H.n (incNbrList H),
       Assn.list visP st.1,
       Assn.list discP (padList H.n st.2.1)]⟩ : SInv))
    (fun st => H.n - st.2.2.1) from (vis0.set y 1, [y], 0, 0) with ⟨vis, disc, hd, u_t⟩
  · -- Loop body: `hd < disc.length`
    have hI := hinv
    have hdisc_le := hI.disc_length_le
    have hpad_len : (padList H.n disc).length = H.n := length_padList hdisc_le
    have hgetU : (padList H.n disc)[hd]'(by wr_omega) = disc.getD hd 0 := by
      unfold padList
      rw [List.getElem_append_left hcond, ← List.getD_eq_getElem _ _ hcond]
    sep_step -- u := mem[disc + hd]
    rw [hgetU] at hu; subst hu
    sep_step -- tl := scanP(o, nb, vis, disc, u, tl)
    let st' := bfsScanList (vis, disc) (incNbrList H (disc.getD hd 0))
    have hI' : FolioApexBfsInv H (inXSet inX) y st'.1 st'.2 (hd + 1) :=
      bfsScanList_advance_hd hH hI hcond
    have hpre := (bfsScanList_preserves hH (fun _ h => h) hI hcond).2.2.1
    have htake_eq : st'.2.take (hd + 1) = disc.take hd ++ [disc.getD hd 0] := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hI'.hd_le, Nat.min_eq_left hI.hd_le]
      · intro i hi1 hi2
        have hlt_hd : hd < disc.length := hcond
        have hi_le : i ≤ hd := by simp [Nat.min_eq_left hI'.hd_le] at hi1; wr_omega
        rw [List.getElem_take]
        have hi_disc : i < disc.length := by wr_omega
        have hst_len := hI'.hd_le
        have hi_st : i < st'.2.length := by wr_omega
        have hgi := hpre i hi_disc
        rw [List.getD_eq_getElem _ _ hi_st, List.getD_eq_getElem _ _ hi_disc] at hgi
        rw [hgi]
        rcases Nat.lt_or_eq_of_le hi_le with hlt | rfl
        · rw [List.getElem_append_left (by simp [Nat.min_eq_left hI.hd_le]; wr_omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp [Nat.min_eq_left hI.hd_le])]
          simp only [List.length_take, Nat.min_eq_left hI.hd_le, Nat.sub_self, List.getElem_singleton]
          exact (List.getD_eq_getElem _ _ hi_disc).symm
    have hdone' : doneDeg st'.2 (hd + 1) = doneDeg disc hd + (incNbrList H (disc.getD hd 0)).length := by
      unfold doneDeg
      rw [htake_eq, List.map_append, List.sum_append]
      simp
    have hdone'_le := hdone_le st'.1 st'.2 (hd + 1) hI'
    have hdone_cur := hdone_le vis disc hd hI
    have hhd_lt_n : hd < H.n := by wr_omega
    dsimp only [st'] at hI' hdone' hdone'_le
    sep_step -- hd := hd + 1
  · -- Loop exit: `hd = disc.length`
    have hI := hinv
    have hhd_le := hI.hd_le
    have hhd_eq : hd = disc.length := by wr_omega
    subst hhd_eq
    have hD : IsBfsDiscovery H (inXSet inX) y disc := hI.toDiscovery
    have hvis_len := hI.vis_len
    have hdone_fin := hdone_le vis disc disc.length hI
    have hdisc_fin := hI.disc_length_le
    sep_run

theorem folioApexReverseOrder_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexReverseOrder) :
    Meets w prog f (folioApexReverseOrderSpec w) := by
  sep_enter ⟨n, disc⟩ with h10 hnd hlt hdiscP hexpOrdP hexpPosP
  have hcle : disc.length ≤ n := length_le_of_nodup hnd hlt
  let posInit (k : ℕ) : List ℕ := List.replicate k disc.length ++ List.replicate (n - k) 0
  sep_apply (show Assn.free expPosP n = Assn.list expPosP (posInit 0) by simp [posInit, Assn.free])
  sep_for fun v =>
    ⟨[discP, n, disc.length, expOrdP, expPosP, v, 0], v ≤ n, 20 * (n - v) + 45 * n + 30,
      [Assn.list discP (padList n disc),
       Assn.free expOrdP n,
       Assn.list expPosP (posInit v)]⟩
  · have hplen : (posInit v).length = n := by simp [posInit]; wr_omega
    sep_step -- mem[expPos + v] := c
    unfold posInit
    rw [List.set_append, List.length_replicate,
      show n - v = (n - (v + 1)) + 1 by wr_omega,
      List.replicate_succ (n := n - (v + 1)),
      List.replicate_succ' (n := v)]
    simp
  · have hpos0 : posInit n = List.replicate n disc.length := by simp [posInit]
    rw [hpos0]
    let revPref (k : ℕ) : List ℕ := (mkExpOrd disc).take k
    let posAt (k : ℕ) : List ℕ :=
      (List.range k).foldl (fun p t => p.set ((mkExpOrd disc).getD t 0) t) (List.replicate n disc.length)
    have hposAt_len : ∀ k, (posAt k).length = n := fun k => by
      induction k with
      | zero => simp [posAt]
      | succ k ih =>
        simp only [posAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_set]
        exact ih
    have hrev_len : (mkExpOrd disc).length = disc.length := by simp [mkExpOrd]
    have hrev_nd : (mkExpOrd disc).Nodup := List.nodup_reverse.mpr hnd
    have hrev_lt : ∀ v ∈ mkExpOrd disc, v < n := fun v hv => hlt v (List.mem_reverse.mp hv)
    have hposAt_spec : ∀ k (hk : k ≤ disc.length),
        (∀ t (ht : t < k), (posAt k).getD ((mkExpOrd disc)[t]'(by wr_omega)) 0 = t) ∧
        (∀ v < n, v ∉ revPref k → (posAt k).getD v 0 = disc.length) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun t ht => by wr_omega, fun v hv _ => ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [posAt, hv])]
        simp [posAt]
      | succ k ih =>
        intro hk
        obtain ⟨ih1, ih2⟩ := ih (by wr_omega)
        have hstep : posAt (k + 1) = (posAt k).set ((mkExpOrd disc).getD k 0) k := by
          simp [posAt, List.range_succ]
        have hklt : k < (mkExpOrd disc).length := by wr_omega
        have hvk_lt : (mkExpOrd disc)[k]'hklt < n := hrev_lt _ (List.getElem_mem hklt)
        have hgetk : (mkExpOrd disc).getD k 0 = (mkExpOrd disc)[k]'hklt :=
          List.getD_eq_getElem _ _ hklt
        rw [hstep, hgetk]
        refine ⟨fun t ht => ?_, fun v hv hvnot => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt_t | rfl
          · have hne : (mkExpOrd disc)[t]'(by wr_omega) ≠ (mkExpOrd disc)[k]'hklt := fun heq => by
              have := (List.Nodup.getElem_inj_iff hrev_nd).mp heq; wr_omega
            rw [getD_set_ne hne]
            exact ih1 t hlt_t
          · rw [getD_set_self (by rw [hposAt_len]; exact hvk_lt)]
        · have hne : v ≠ (mkExpOrd disc)[k]'hklt := fun heq => hvnot (by
            subst heq
            unfold revPref
            refine List.mem_iff_getElem.mpr ⟨k, by simp [Nat.min_eq_left (by wr_omega : k + 1 ≤ (mkExpOrd disc).length)], by simp⟩)
          rw [getD_set_ne hne]
          refine ih2 v hv fun hmem => hvnot ?_
          unfold revPref at hmem ⊢
          have hsub_take : (mkExpOrd disc).take k = ((mkExpOrd disc).take (k + 1)).take k := by
            rw [List.take_take, Nat.min_eq_left (by wr_omega)]
          rw [hsub_take] at hmem
          exact List.mem_of_mem_take hmem
    sep_apply (show Assn.free expOrdP n = Assn.list expOrdP (padList n (revPref 0)) by
      simp [revPref, padList, Assn.free])
    sep_apply (show Assn.list expPosP (List.replicate n disc.length) = Assn.list expPosP (posAt 0) by
      simp [posAt])
    sep_for (fun t (v_t : ℕ) =>
      ⟨[discP, n, disc.length, expOrdP, expPosP, v_t, t], t ≤ disc.length,
        25 * (disc.length - t) + 10,
        [Assn.list discP (padList n disc),
         Assn.list expOrdP (padList n (revPref t)),
         Assn.list expPosP (posAt t)]⟩)
      with v_t
    · have hidx : disc.length - 1 - t < disc.length := by wr_omega
      have hpadD : (padList n disc).length = n := length_padList hcle
      have hgetD : (padList n disc)[disc.length - 1 - t]'(by wr_omega) =
          (mkExpOrd disc)[t]'(by wr_omega) := by
        unfold padList mkExpOrd
        rw [List.getElem_append_left hidx, List.getElem_reverse]
      have hpadO : (padList n (revPref t)).length = n :=
        length_padList (by simp [revPref, hrev_len]; wr_omega)
      have hrev_t_len : (revPref t).length = t := by
        simp [revPref, hrev_len, Nat.min_eq_left (by wr_omega : t ≤ disc.length)]
      have hvt_lt : (mkExpOrd disc)[t]'(by wr_omega) < n := hrev_lt _ (List.getElem_mem (by wr_omega))
      have hposlen := hposAt_len t
      sep_step -- v := mem[disc + (c - 1 - t)]
      rw [hgetD] at hv; subst hv
      sep_step -- mem[expOrd + t] := v
      have hsetO : (padList n (revPref t)).set t ((mkExpOrd disc)[t]'(by wr_omega)) =
          padList n (revPref (t + 1)) := by
        have h1 := padList_set_append (cap := n) (xs := revPref t)
          (v := (mkExpOrd disc)[t]'(by wr_omega)) (by wr_omega)
        rw [hrev_t_len] at h1
        rw [h1]
        congr 1
        unfold revPref
        rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega : t < (mkExpOrd disc).length),
          Option.toList_some]
      rw [hsetO]
      sep_step -- mem[expPos + v] := t
      simp only [posAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      congr 1
      exact (List.getD_eq_getElem _ _ (by wr_omega : t < (mkExpOrd disc).length)).symm
    · have hrev_fin : revPref disc.length = mkExpOrd disc := by
        simp [revPref, hrev_len]
      rw [hrev_fin]
      obtain ⟨hp1, hp2⟩ := hposAt_spec disc.length le_rfl
      have hIsP : IsExpPos n (mkExpOrd disc) (posAt disc.length) :=
        ⟨hposAt_len disc.length, hrev_nd, hrev_lt,
          fun t ht => hp1 t (by wr_omega),
          fun v hv hnot => by
            have := hp2 v hv (by rwa [hrev_fin])
            rwa [hrev_len]⟩
      sep_run

theorem folioApexLastNbrVert_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexLastNbrVert) :
    Meets w prog f (folioApexLastNbrVertSpec w) := by
  sep_enter ⟨H, expPos, c, u⟩ with h10 hH hlen hc hu ho hnb hexpPosP
  sep_apply (adj_eq o nb H.n (incNbrList H)).symm
  have hlo := length_offsets H.n (incNbrList H)
  have hO0 : (offsets H.n (incNbrList H))[u]'(by wr_omega) = start (incNbrList H) u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets H.n (incNbrList H))[u + 1]'(by wr_omega) =
      start (incNbrList H) u + (incNbrList H u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
  sep_step -- lo := mem[o + u]
  sep_step -- hi := mem[o + u + 1]
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  sep_step -- mx := 0
  have hmx0 : (0 : ℕ) = lastNbr1OfList expPos c u
      ((incNbrList H u).take (start (incNbrList H) u - start (incNbrList H) u)) := by
    simp [lastNbr1OfList]
  sep_for (fun j (t : ℕ × ℕ × ℕ) =>
    let mx := lastNbr1OfList expPos c u ((incNbrList H u).take (j - start (incNbrList H) u))
    ⟨[o, nb, expPosP, c, u, start (incNbrList H) u,
      start (incNbrList H) u + (incNbrList H u).length, mx, j, t.1, t.2.1, t.2.2],
      start (incNbrList H) u ≤ j,
      60 * (start (incNbrList H) u + (incNbrList H u).length - j) + 10,
      [Assn.list o (offsets H.n (incNbrList H)),
       Assn.list nb (targets H.n (incNbrList H)),
       Assn.list expPosP expPos]⟩)
    with ⟨v_t, pos_t, cand_t⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start (incNbrList H) u + r :=
      ⟨j - start (incNbrList H) u, by wr_omega⟩
    have hr : r < (incNbrList H u).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start (incNbrList H) u + r + 1 - start (incNbrList H) u = r + 1 by wr_omega]
    have htake : lastNbr1OfList expPos c u ((incNbrList H u).take (r + 1)) =
        lastNbr1Step expPos c u (lastNbr1OfList expPos c u ((incNbrList H u).take r))
          ((incNbrList H u).getD r 0) := by
      simp only [lastNbr1OfList, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hr]
    rw [htake]
    have hlnb : (targets H.n (incNbrList H)).length = start (incNbrList H) H.n := length_targets _ _
    have hsu := start_succ (incNbrList H) u
    have hsn := start_mono (incNbrList H) (show u + 1 ≤ H.n by wr_omega)
    have hNB : (targets H.n (incNbrList H))[start (incNbrList H) u + r]'(by wr_omega) =
        (incNbrList H u).getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu hr]
    have hv_lt : (incNbrList H u).getD r 0 < H.n :=
      incNbrList_lt hH (by rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr)
    sep_step -- v := mem[nb + j]
    rw [hNB] at hv; subst hv
    sep_step -- if v == u
    · unfold lastNbr1Step
      simp only [show ¬ ((incNbrList H u).getD r 0 ≠ u ∧ expPos.getD ((incNbrList H u).getD r 0) 0 < c) by wr_omega,
        ↓reduceIte]
      sep_run
    · sep_step -- pos := mem[expPos + v]
      have hgetP : expPos[(incNbrList H u).getD r 0]'(by wr_omega) =
          expPos.getD ((incNbrList H u).getD r 0) 0 := (List.getD_eq_getElem _ _ _).symm
      rw [hgetP] at hpos; subst hpos
      sep_step -- if pos < c
      · sep_step -- cand := pos + 1
        have hstep_if :
            lastNbr1Step expPos c u (lastNbr1OfList expPos c u ((incNbrList H u).take r))
              ((incNbrList H u).getD r 0) =
            max (lastNbr1OfList expPos c u ((incNbrList H u).take r))
              (expPos.getD ((incNbrList H u).getD r 0) 0 + 1) := by
          unfold lastNbr1Step
          exact ite_eq_left ⟨hcond, hcond_1⟩
        rw [hstep_if]
        sep_step -- if mx < cand
        · rw [max_eq_right (by wr_omega)]
          sep_run
        · rw [max_eq_left (by wr_omega)]
          sep_run
      · unfold lastNbr1Step
        simp only [show ¬ ((incNbrList H u).getD r 0 ≠ u ∧ expPos.getD ((incNbrList H u).getD r 0) 0 < c) by wr_omega,
          ↓reduceIte]
        sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    rw [adj_eq o nb H.n (incNbrList H)]
    sep_entail

theorem folioApexLastNbrAll_meets {w : ℕ} {prog : Program} {f fVert : ℕ}
    (hp : prog.procs[f]? = some (folioApexLastNbrAll fVert))
    (hVert : Meets w prog fVert (folioApexLastNbrVertSpec w)) :
    Meets w prog f (folioApexLastNbrAllSpec w) := by
  sep_enter ⟨H, expPos, c⟩ with h10 hH hlen hc ho hnb hexpPosP hlnP
  let pref (k : ℕ) : List ℕ :=
    (List.range k).map fun u => lastNbr1OfList expPos c u (incNbrList H u)
  sep_apply (show Assn.free lnP H.n = Assn.list lnP (padList H.n (pref 0)) by
    simp [pref, padList, Assn.free])
  sep_for (fun u (mx_t : ℕ) =>
    ⟨[o, nb, expPosP, H.n, c, lnP, u, mx_t], u ≤ H.n,
      70 * (start (incNbrList H) H.n - start (incNbrList H) u) + 80 * (H.n - u) + 10,
      [Assn.adj o nb H.n (incNbrList H),
       Assn.list expPosP expPos,
       Assn.list lnP (padList H.n (pref u))]⟩)
    with mx_t
  · have hpref_len : (pref u).length = u := by simp [pref]
    have hpad_len : (padList H.n (pref u)).length = H.n := length_padList (by wr_omega)
    have hsu := start_succ (incNbrList H) u
    have hsn := start_mono (incNbrList H) (show u + 1 ≤ H.n by wr_omega)
    sep_step -- mx := lnVertP(o, nb, expPos, c, u)
    subst hmx
    sep_step -- mem[lastNbr1 + u] := mx
    have h1 := padList_set_append (cap := H.n) (xs := pref u)
      (v := lastNbr1OfList expPos c u (incNbrList H u)) (by wr_omega)
    rw [hpref_len] at h1
    rw [h1]
    congr 1; simp [pref, List.range_succ]
  · have hfin : padList H.n (pref H.n) = lastNbr1Table H expPos c := by
      unfold padList lastNbr1Table pref
      simp
    rw [hfin]
    sep_run

theorem folioApexPrepareSweep_meets {w : ℕ} {prog : Program} {f fInit fLoop fRev fLnAll : ℕ}
    (hproc : prog.procs[f]? = some (folioApexPrepareSweep fInit fLoop fRev fLnAll))
    (hInit : Meets w prog fInit (folioApexBfsInitSpec w))
    (hLoop : Meets w prog fLoop (folioApexBfsLoopSpec w))
    (hRev : Meets w prog fRev (folioApexReverseOrderSpec w))
    (hLnAll : Meets w prog fLnAll (folioApexLastNbrAllSpec w)) :
    Meets w prog f (folioApexPrepareSweepSpec w) := by
  sep_enter ⟨H, inX, y, r⟩ with h10 hH hinXlen hy hy0 ho hnb hinXPtr hhp
  have hsplit : 5 * H.n + r = H.n + (H.n + (H.n + (H.n + (H.n + r)))) := by wr_omega
  rw [hsplit]
  sep_apply (Assn.free_add' hp H.n _)
  sep_apply (Assn.free_add' (hp + H.n) H.n _)
  sep_apply (Assn.free_add' (hp + H.n + H.n) H.n _)
  sep_apply (Assn.free_add' (hp + H.n + H.n + H.n) H.n _)
  sep_apply (Assn.free_add' (hp + H.n + H.n + H.n + H.n) H.n r)
  sep_step -- vis := hp
  sep_step -- disc := vis + n
  sep_step -- expOrd := disc + n
  sep_step -- expPos := expOrd + n
  sep_step -- lastNbr1 := expPos + n
  sep_step -- _z1 := initP(inX, n, vis)
  sep_step -- c := loopP(o, nb, visBuf, discBuf, y)
  have hdisc_nd : disc.Nodup := h_2.nodup
  have hdisc_lt : ∀ v ∈ disc, v < H.n := fun v hv => (h_2.mem_valid v hv).1
  sep_step -- _z2 := revP(discBuf, n, c, expOrdBuf, expPosBuf)
  have hc_le : disc.length ≤ H.n := length_le_of_nodup hdisc_nd hdisc_lt
  have hexp_len : expPos.length = H.n := h.1
  sep_step -- _z3 := lnAllP(o, nb, expPosBuf, n, c, lnBuf)
  sep_run
  sep_apply (Assn.list_le_block h_3)
  sep_entail

/-- Deterministic linkable module exporting the Lemma 11.4 suffix-quotient preprocessing
(`folioApexPrepareSweep`: BFS exposure order `expOrd`, inverse table `expPos`, and `lastNbr1`). -/
public def folioApexOrderMod : Module String :=
  ⟨[("folioApexBfsInit", fun _ => folioApexBfsInit),
    ("folioApexBfsScan", fun _ => folioApexBfsScan),
    ("folioApexBfsLoop", fun idx => folioApexBfsLoop (idx "folioApexBfsScan")),
    ("folioApexReverseOrder", fun _ => folioApexReverseOrder),
    ("folioApexLastNbrVert", fun _ => folioApexLastNbrVert),
    ("folioApexLastNbrAll", fun idx => folioApexLastNbrAll (idx "folioApexLastNbrVert")),
    ("folioApexPrepareSweep", fun idx =>
      folioApexPrepareSweep (idx "folioApexBfsInit") (idx "folioApexBfsLoop")
        (idx "folioApexReverseOrder") (idx "folioApexLastNbrAll"))]⟩

public theorem folioApexOrderMod_noRand : folioApexOrderMod.NoRand := by
  unfold folioApexOrderMod; wram_no_rand

public theorem folioApexOrderMod_names_nodup : folioApexOrderMod.names.Nodup := by
  fast_names_nodup

/-- Every program linking `folioApexOrderMod` meets `folioApexPrepareSweepSpec` at
`"folioApexPrepareSweep"`. -/
public theorem folioApexOrderMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (h : folioApexOrderMod.Placed prog idx) :
    Meets w prog (idx "folioApexPrepareSweep") (folioApexPrepareSweepSpec w) := by
  have hInit := folioApexBfsInit_meets (w := w) (h "folioApexBfsInit" (fun _ => folioApexBfsInit) (by first | mem_step | simp [folioApexOrderMod]))
  have hScan := folioApexBfsScan_meets (w := w) (h "folioApexBfsScan" (fun _ => folioApexBfsScan) (by first | mem_step | simp [folioApexOrderMod]))
  have hLoop := folioApexBfsLoop_meets (w := w) (h "folioApexBfsLoop" (fun i => folioApexBfsLoop (i "folioApexBfsScan")) (by first | mem_step | simp [folioApexOrderMod])) hScan
  have hRev := folioApexReverseOrder_meets (w := w) (h "folioApexReverseOrder" (fun _ => folioApexReverseOrder) (by first | mem_step | simp [folioApexOrderMod]))
  have hVert := folioApexLastNbrVert_meets (w := w) (h "folioApexLastNbrVert" (fun _ => folioApexLastNbrVert) (by first | mem_step | simp [folioApexOrderMod]))
  have hLnAll := folioApexLastNbrAll_meets (w := w) (h "folioApexLastNbrAll" (fun i => folioApexLastNbrAll (i "folioApexLastNbrVert")) (by first | mem_step | simp [folioApexOrderMod])) hVert
  exact folioApexPrepareSweep_meets (w := w) (h "folioApexPrepareSweep" (fun i =>
    folioApexPrepareSweep (i "folioApexBfsInit") (i "folioApexBfsLoop") (i "folioApexReverseOrder") (i "folioApexLastNbrAll"))
    (by first | mem_step | simp [folioApexOrderMod])) hInit hLoop hRev hLnAll

end FolioApexOrder

end

end MinorDecomp
