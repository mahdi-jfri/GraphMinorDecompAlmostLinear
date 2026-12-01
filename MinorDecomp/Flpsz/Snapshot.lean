/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.SnapshotDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Ring

/-!
# Section 12 (Part 2) of `[FLPSZ]`: Subdivision, Apex-Addition, Extension, Restriction, and Lemma 12.1

This file completes Section 12 of `[FLPSZ]` (Fomin, Lokshtanov, Panolan, Saurabh, and Zehavi,
*Hitting Topological Minors is FPT*, `arXiv:1904.02944v2`, pp. 68–72):

* **Part 1 (Generic Topological-Minor Subdivision & Contraction)**:
  - `subdivideTopoMinor`: subdividing a witness `M : RootedTopoMinor H I.G` along any finite set
    `K ⊆ M.realization.verts \ M.terminals` of internal cut vertices, preserving `realization`
    identically and bounding `|E(H_sub)| ≤ |E(H)| + |K|`.
  - `contractSubdivided`: contracting any witness `N : RootedTopoMinor (subGraph M K) I.G` back
    into a witness `RootedTopoMinor H I.G` preserving `phi` on `V(H)` and `realization ≤ N.realization`
    (used in Lemma 13.4 to collapse `Ĥ → H* → H`).
* **Part 2 (Apex-Addition, Definition 12.6)**:
  - `FlpszInstance.apexCutSet`, `apexGraph`, `apexWitness`,
  - Exact size bounds `|E(H*)| + is(H*) ≤ 3 * (δ⋆ + t)` and `|V(G₀*)| + |E(G₀*)| ≤ 3 * (δ⋆ + t)`
    (via `WalkDecomp.ofWalk` from `Section9Folio.lean`),
  - Length-1 apex edges and `(ℓ, 3)`-terminal-free preservation.
* **Part 3 (Extension, Restriction, Claims 12.1–12.3, and Lemma 12.1)**:
  - `FlpszInstance.extCutSet`, `extendGraph`, `extendWitness` (Definition 12.7),
  - `FlpszInstance.restrictGraph`, `restrictOut`, `restrictPartial` (Definition 12.8, with
    `out'(v) = I.A ∩ N_{G'}(φ*(v))` and the exterior-arch edges dropped from `E(H')`),
  - `FlpszInstance.lemma_12_1_restrict_is_partial` (**Lemma 12.1**): for any `(ℓ, η)`-untangled
    witness `M` (`1 ≤ ℓ`, `ℓ < q`, `|E(H)| + is(H) ≤ δ⋆`), `restrict` produces a valid
    `PartialSolution I W ℓ η`, together with the exact inside/outside edge dichotomy of `Ĥ`
    required by Lemma 13.4.
-/

namespace MinorDecomp

/-! ## Part 1: Generic Topological-Minor Subdivision and Contraction -/

section Subdivide

private theorem mem_tail_dropLast_of_getElem_u {G : FinSimpleGraph} {u v : ℕ}
    (w : G.adj.Walk u v) {k : ℕ} (hk0 : 0 < k) (hkL : k < w.length) :
    w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ w.support.tail.dropLast := by
  have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
  have hk_lt : k - 1 < w.support.tail.dropLast.length := by
    rw [List.length_dropLast, List.length_tail, hlen]; omega
  have heq : w.support.tail.dropLast[k - 1]'hk_lt = w.support[k]'(by omega) := by
    rw [List.getElem_dropLast, List.getElem_tail]
    congr 1; omega
  rw [← heq]
  exact List.getElem_mem hk_lt

private theorem walk_mem_tail_dropLast_ne {G : FinSimpleGraph} {u v : ℕ}
    (w : G.adj.Walk u v) (hw : w.IsPath) {x : ℕ} (hx : x ∈ w.support.tail.dropLast) :
    x ≠ u ∧ x ≠ v := by
  have hnd := hw.support_nodup
  have hne : w.support ≠ [] := w.support_ne_nil
  cases hs : w.support with
  | nil => exact absurd hs hne
  | cons a tl =>
    rw [hs] at hnd hx
    simp only [List.tail_cons] at hx
    have ha : a = u := by
      have := SimpleGraph.Walk.head_support w
      simp only [hs, List.head_cons] at this
      exact this
    subst ha
    have hnd' := List.nodup_cons.mp hnd
    have hxu : x ≠ a := fun h => hnd'.1 (h ▸ List.dropLast_subset _ hx)
    have hxv : x ≠ v := by
      intro h; subst h
      cases htl : tl.reverse with
      | nil => simp [List.reverse_eq_nil_iff.mp htl] at hx
      | cons b rest =>
        have htl_eq : tl = rest.reverse ++ [b] := by
          have := congrArg List.reverse htl
          simpa using this
        have hlast_eq : b = x := by
          have := SimpleGraph.Walk.getLast_support w
          simp only [hs, htl_eq] at this
          simpa [List.getLast_cons (show rest.reverse ++ [b] ≠ [] by simp)] using this
        subst hlast_eq
        rw [htl_eq, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
            List.append_nil] at hx
        rw [htl_eq, List.nodup_append] at hnd'
        exact hnd'.2.2.2 _ hx _ List.mem_cons_self rfl
    exact ⟨hxu, hxv⟩

private theorem walk_edges_getElem_eq {G : FinSimpleGraph} {u v : ℕ}
    (w : G.adj.Walk u v) {i : ℕ} (hi : i < w.length) :
    w.edges[i]'(by rw [SimpleGraph.Walk.length_edges]; exact hi) =
      s(w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega),
        w.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  rw [SimpleGraph.Walk.getElem_edges (by rw [SimpleGraph.Walk.length_edges]; exact hi),
      w.getVert_eq_support_getElem (le_of_lt hi), w.getVert_eq_support_getElem hi]

private theorem walk_step_mem_edges {G : FinSimpleGraph} {u v : ℕ}
    (w : G.adj.Walk u v) {i : ℕ} (hi : i < w.length) :
    s(w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega),
      w.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ w.edges := by
  rw [← walk_edges_getElem_eq w hi]
  exact List.getElem_mem _

private theorem walk_length_eq_one_of_no_intern {G : FinSimpleGraph} {u v : ℕ}
    (P : G.adj.Walk u v) (hne : u ≠ v) (hno : ∀ x, x ∉ P.support.tail.dropLast) :
    P.length = 1 ∧ G.adj.Adj u v := by
  cases P with
  | nil => exact absurd rfl hne
  | @cons _ c _ huc rest =>
    cases rest with
    | nil => exact ⟨rfl, huc⟩
    | cons _ p' =>
      exact absurd (by
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.tail_cons,
            List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
        exact List.mem_cons_self) (hno c)

/-- Helper: strict indices `i ∈ [0 .. w.length]` where `i = 0`, `i = w.length`, or `w[i] ∈ K`. -/
@[expose] public noncomputable def walkCutIdxs {G : FinSimpleGraph} {a b : ℕ}
    (w : G.adj.Walk a b) (K : Finset ℕ) : List ℕ :=
  (List.range (w.length + 1)).filter fun i =>
    i = 0 ∨ i = w.length ∨ ∃ hi : i < w.support.length, w.support[i]'hi ∈ K

/-- Helper: vertex ID in the subdivided graph `H_sub` for index `i` on `w = M.varphi u v`. -/
@[expose] public noncomputable def subVertOf {G : FinSimpleGraph} {a b : ℕ}
    (u v base : ℕ) (w : G.adj.Walk a b) (i : ℕ) : ℕ :=
  if i = 0 then u
  else if i = w.length then v
  else if hi : i < w.support.length then base + w.support[i]'hi
  else 0

public theorem walkCutIdxs_pairwise {G : FinSimpleGraph} {a b : ℕ}
    (w : G.adj.Walk a b) (K : Finset ℕ) : (walkCutIdxs w K).Pairwise (· < ·) := by
  classical
  exact List.pairwise_lt_range.filter _

private theorem walkCutIdxs_nodup {G : FinSimpleGraph} {a b : ℕ}
    (w : G.adj.Walk a b) (K : Finset ℕ) : (walkCutIdxs w K).Nodup :=
  (walkCutIdxs_pairwise w K).imp (fun h => Nat.ne_of_lt h)

public theorem mem_walkCutIdxs_iff {G : FinSimpleGraph} {a b : ℕ}
    (w : G.adj.Walk a b) (K : Finset ℕ) (i : ℕ) :
    i ∈ walkCutIdxs w K ↔
      i ≤ w.length ∧ (i = 0 ∨ i = w.length ∨ ∃ hi : i < w.support.length, w.support[i]'hi ∈ K) := by
  classical
  simp only [walkCutIdxs, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]

private theorem walkCutIdxs_zero_mem {G : FinSimpleGraph} {a b : ℕ}
    (w : G.adj.Walk a b) (K : Finset ℕ) : 0 ∈ walkCutIdxs w K :=
  (mem_walkCutIdxs_iff w K 0).mpr ⟨Nat.zero_le _, Or.inl rfl⟩

private theorem walkCutIdxs_len_mem {G : FinSimpleGraph} {a b : ℕ}
    (w : G.adj.Walk a b) (K : Finset ℕ) : w.length ∈ walkCutIdxs w K :=
  (mem_walkCutIdxs_iff w K w.length).mpr ⟨le_rfl, Or.inr (Or.inl rfl)⟩

public theorem walkCutIdxs_length_ge_two {G : FinSimpleGraph} {a b : ℕ}
    (w : G.adj.Walk a b) (K : Finset ℕ) (hne : a ≠ b) : 2 ≤ (walkCutIdxs w K).length := by
  have hpos : 0 < w.length := by
    cases w with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have h0 := walkCutIdxs_zero_mem w K
  have hL := walkCutIdxs_len_mem w K
  obtain ⟨r0, hr0, heq0⟩ := List.mem_iff_getElem.mp h0
  obtain ⟨rL, hrL, heqL⟩ := List.mem_iff_getElem.mp hL
  have hrne : r0 ≠ rL := fun h => by
    subst h; have := heq0.symm.trans heqL; omega
  omega

public theorem walkCutIdxs_getElem_zero {G : FinSimpleGraph} {a b : ℕ}
    (w : G.adj.Walk a b) (K : Finset ℕ) (hne : a ≠ b) :
    (walkCutIdxs w K)[0]'(by have := walkCutIdxs_length_ge_two w K hne; omega) = 0 := by
  have h0 := walkCutIdxs_zero_mem w K
  obtain ⟨r, hr, heq⟩ := List.mem_iff_getElem.mp h0
  by_cases hr0 : r = 0
  · subst hr0; exact heq
  · have hlt := List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w K) 0 r (by omega) hr (by omega)
    omega

public theorem walkCutIdxs_getElem_last {G : FinSimpleGraph} {a b : ℕ}
    (w : G.adj.Walk a b) (K : Finset ℕ) (hne : a ≠ b) :
    (walkCutIdxs w K)[(walkCutIdxs w K).length - 1]'(by
      have := walkCutIdxs_length_ge_two w K hne; omega) = w.length := by
  have hL := walkCutIdxs_len_mem w K
  obtain ⟨r, hr, heq⟩ := List.mem_iff_getElem.mp hL
  have hlast_le : (walkCutIdxs w K)[(walkCutIdxs w K).length - 1]'(by
      have := walkCutIdxs_length_ge_two w K hne; omega) ≤ w.length :=
    ((mem_walkCutIdxs_iff w K _).mp (List.getElem_mem _)).1
  by_cases hrl : r = (walkCutIdxs w K).length - 1
  · subst hrl; exact heq
  · have hlt := List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w K) r
      ((walkCutIdxs w K).length - 1) hr (by omega) (by omega)
    omega

private theorem walkCutIdxs_no_mem_between {G : FinSimpleGraph} {a b : ℕ}
    (w : G.adj.Walk a b) (K : Finset ℕ) {r : ℕ} (hr : r + 1 < (walkCutIdxs w K).length)
    {k : ℕ} (hk1 : (walkCutIdxs w K)[r]'(by omega) < k)
    (hk2 : k < (walkCutIdxs w K)[r + 1]'hr) :
    k ∉ walkCutIdxs w K := by
  intro hmem
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
  have hpw := List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w K)
  by_cases hjr : j ≤ r
  · rcases Nat.eq_or_lt_of_le hjr with rfl | hlt
    · omega
    · have := hpw j r hj (by omega) hlt; omega
  · by_cases hjr1 : r + 1 ≤ j
    · rcases Nat.eq_or_lt_of_le hjr1 with rfl | hlt
      · omega
      · have := hpw (r + 1) j hr hj hlt; omega
    · omega

/-- Base offset above `V(H)` used to assign fresh vertex IDs to cut vertices `z ∈ K`. -/
@[expose] public def subBase (H : RootedGraph) : ℕ :=
  H.graph.verts.sup id + 1

private theorem lt_subBase_of_mem {H : RootedGraph} {v : ℕ} (hv : v ∈ H.graph.verts) :
    v < subBase H := by
  unfold subBase
  have : v ≤ H.graph.verts.sup id := Finset.le_sup (f := id) hv
  omega

private theorem subBase_add_not_mem {H : RootedGraph} (z : ℕ) :
    subBase H + z ∉ H.graph.verts := fun h => by
  have := lt_subBase_of_mem h; omega

/-- Helper adjacency relation for `subGraph`. -/
@[expose] public def subGraphAdj {H G : RootedGraph} (M : RootedTopoMinor H G)
    (K : Finset ℕ) (a b : ℕ) : Prop :=
  ∃ (u v : ℕ) (hlt : u < v) (hadj : H.graph.adj.Adj u v) (r : ℕ)
    (hr : r + 1 < (walkCutIdxs (M.varphi u v hlt hadj) K).length),
    let w := M.varphi u v hlt hadj
    let c := walkCutIdxs w K
    let x := subVertOf u v (subBase H) w (c[r]'(Nat.lt_of_succ_lt hr))
    let y := subVertOf u v (subBase H) w (c[r + 1]'hr)
    (a = x ∧ b = y) ∨ (a = y ∧ b = x)

public theorem subGraphAdj_loopless {H G : RootedGraph} (M : RootedTopoMinor H G)
    (K : Finset ℕ) (a : ℕ) : ¬ subGraphAdj M K a a := by
  rintro ⟨u, v, hlt, hadj, r, hr, h⟩
  let w := M.varphi u v hlt hadj
  let c := walkCutIdxs w K
  have hr_lt : r < c.length := Nat.lt_of_succ_lt hr
  have hxy_eq : subVertOf u v (subBase H) w (c[r]'hr_lt) =
      subVertOf u v (subBase H) w (c[r + 1]'hr) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.symm.trans h2
    · exact h2.symm.trans h1
  have hlt_c : c[r]'hr_lt < c[r + 1]'hr :=
    List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w K) r (r + 1) hr_lt hr (by omega)
  have hc1_le : c[r]'hr_lt ≤ w.length :=
    ((mem_walkCutIdxs_iff w K _).mp (List.getElem_mem _)).1
  have hc2_le : c[r + 1]'hr ≤ w.length :=
    ((mem_walkCutIdxs_iff w K _).mp (List.getElem_mem _)).1
  have hlen_s : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
  have huV := (H.graph.adj_verts u v hadj).1
  have hvV := (H.graph.adj_verts u v hadj).2
  unfold subVertOf at hxy_eq
  by_cases h10 : c[r]'hr_lt = 0
  · have h20 : c[r + 1]'hr ≠ 0 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h10), ite_eq_right_of_eq_false _ _ (eq_false h20)] at hxy_eq
    by_cases h2L : c[r + 1]'hr = w.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2L)] at hxy_eq; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2L), dite_eq_left_of_eq_true (eq_true (show c[r + 1]'hr < w.support.length by omega))] at hxy_eq
      have := lt_subBase_of_mem huV; omega
  · have h1L : c[r]'hr_lt ≠ w.length := by omega
    have h20 : c[r + 1]'hr ≠ 0 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h10), ite_eq_right_of_eq_false _ _ (eq_false h1L),
        dite_eq_left_of_eq_true (eq_true (show c[r]'hr_lt < w.support.length by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false h20)] at hxy_eq
    by_cases h2L : c[r + 1]'hr = w.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2L)] at hxy_eq
      have := lt_subBase_of_mem hvV; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2L),
          dite_eq_left_of_eq_true (eq_true (show c[r + 1]'hr < w.support.length by omega))] at hxy_eq
      have hw_eq : w.support[c[r]'hr_lt]'(by omega) = w.support[c[r + 1]'hr]'(by omega) := by omega
      have hidx := (List.Nodup.getElem_inj_iff (M.varphi_isPath u v hlt hadj).support_nodup).mp hw_eq
      omega

/-- The subdivided rooted graph `H_sub` obtained by inserting cut vertices `K` along the edge
paths of `M : RootedTopoMinor H G`. -/
@[expose] public noncomputable def subGraph {H G : RootedGraph} (M : RootedTopoMinor H G)
    (K : Finset ℕ) : RootedGraph :=
  let base := subBase H
  { graph :=
      { verts := H.graph.verts ∪ K.image (fun z => base + z)
        adj :=
          { Adj := subGraphAdj M K
            symm := ⟨fun _ _ ⟨u, v, hlt, hadj, r, hr, h⟩ =>
              ⟨u, v, hlt, hadj, r, hr,
                h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
            loopless := ⟨subGraphAdj_loopless M K⟩ }
        adj_verts := fun a b ⟨u, v, hlt, hadj, r, hr, h⟩ => by
          let w := M.varphi u v hlt hadj
          let c := walkCutIdxs w K
          have hr_lt : r < c.length := Nat.lt_of_succ_lt hr
          have hmem : ∀ (j : ℕ) (hj : j < c.length),
              subVertOf u v base w (c[j]'hj) ∈ H.graph.verts ∪ K.image (fun z => base + z) := by
            intro j hj
            have hcj := (mem_walkCutIdxs_iff w K (c[j]'hj)).mp (List.getElem_mem hj)
            unfold subVertOf
            by_cases h0 : c[j]'hj = 0
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]; exact Finset.mem_union_left _ (H.graph.adj_verts u v hadj).1
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
              by_cases hL : c[j]'hj = w.length
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hL)]; exact Finset.mem_union_left _ (H.graph.adj_verts u v hadj).2
              · rcases hcj.2 with h0' | hL' | ⟨hi, hK⟩
                · exact absurd h0' h0
                · exact absurd hL' hL
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hL), dite_eq_left_of_eq_true (eq_true hi)]
                  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hK, rfl⟩)
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact ⟨hmem r hr_lt, hmem (r + 1) hr⟩
          · rw [h1, h2]; exact ⟨hmem (r + 1) hr, hmem r hr_lt⟩ }
    roots := H.roots
    roots_sub := fun v hv => Finset.mem_union_left _ (H.roots_sub hv)
    label := H.label
    label_inj := H.label_inj }

/-- Branch-vertex map `φ_sub` of `subGraph M K` into `G`. -/
@[expose] public noncomputable def subPhi {H G : RootedGraph} (M : RootedTopoMinor H G) : ℕ → ℕ :=
  fun x => if x ∈ H.graph.verts then M.phi x else x - subBase H

private theorem subPhi_subVertOf {H G : RootedGraph} (M : RootedTopoMinor H G)
    {u v : ℕ} (hlt : u < v) (hadj : H.graph.adj.Adj u v) (K : Finset ℕ)
    {j : ℕ} (hj : j < (walkCutIdxs (M.varphi u v hlt hadj) K).length) :
    subPhi M (subVertOf u v (subBase H) (M.varphi u v hlt hadj)
      ((walkCutIdxs (M.varphi u v hlt hadj) K)[j]'hj)) =
      (M.varphi u v hlt hadj).support[(walkCutIdxs (M.varphi u v hlt hadj) K)[j]'hj]'(by
        have hle := ((mem_walkCutIdxs_iff _ K _).mp (List.getElem_mem hj)).1
        rw [SimpleGraph.Walk.length_support]; omega) := by
  classical
  let w := M.varphi u v hlt hadj
  let i := (walkCutIdxs w K)[j]'hj
  have hle : i ≤ w.length := ((mem_walkCutIdxs_iff w K i).mp (List.getElem_mem hj)).1
  have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
  have huV := (H.graph.adj_verts u v hadj).1
  have hvV := (H.graph.adj_verts u v hadj).2
  unfold subPhi subVertOf
  by_cases h0 : i = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_left_of_eq_true _ _ (eq_true huV)]
    have h0' : w.support[i]'(by omega) = w.support[0]'(by omega) := by congr 1
    rw [h0', walk_support_zero w]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    by_cases hL : i = w.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hL), ite_eq_left_of_eq_true _ _ (eq_true hvV)]
      have hL' : w.support[i]'(by omega) = w.support[w.length]'(by omega) := by congr 1
      rw [hL', walk_support_last w]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hL), dite_eq_left_of_eq_true (eq_true (show i < w.support.length by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (subBase_add_not_mem _))]
      exact Nat.add_sub_cancel_left _ _

private theorem subVert_edge_unique {H G : RootedGraph} (M : RootedTopoMinor H G)
    {K : Finset ℕ} (_hK_disj : ∀ z ∈ K, z ∉ M.terminals)
    {u₁ v₁ u₂ v₂ : ℕ} (h1 : u₁ < v₁) (ha1 : H.graph.adj.Adj u₁ v₁)
    (h2 : u₂ < v₂) (ha2 : H.graph.adj.Adj u₂ v₂)
    {r₁ r₂ : ℕ}
    (hr1 : r₁ + 1 < (walkCutIdxs (M.varphi u₁ v₁ h1 ha1) K).length)
    (hr2 : r₂ + 1 < (walkCutIdxs (M.varphi u₂ v₂ h2 ha2) K).length)
    (heq : ({subVertOf u₁ v₁ (subBase H) (M.varphi u₁ v₁ h1 ha1)
               ((walkCutIdxs (M.varphi u₁ v₁ h1 ha1) K)[r₁]'(by omega)),
             subVertOf u₁ v₁ (subBase H) (M.varphi u₁ v₁ h1 ha1)
               ((walkCutIdxs (M.varphi u₁ v₁ h1 ha1) K)[r₁ + 1]'hr1)} : Finset ℕ) =
            {subVertOf u₂ v₂ (subBase H) (M.varphi u₂ v₂ h2 ha2)
               ((walkCutIdxs (M.varphi u₂ v₂ h2 ha2) K)[r₂]'(by omega)),
             subVertOf u₂ v₂ (subBase H) (M.varphi u₂ v₂ h2 ha2)
               ((walkCutIdxs (M.varphi u₂ v₂ h2 ha2) K)[r₂ + 1]'hr2)}) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ r₁ = r₂ := by
  classical
  let w₁ := M.varphi u₁ v₁ h1 ha1
  let w₂ := M.varphi u₂ v₂ h2 ha2
  let c₁ := walkCutIdxs w₁ K
  let c₂ := walkCutIdxs w₂ K
  have hr1_lt : r₁ < c₁.length := Nat.lt_of_succ_lt hr1
  have hr2_lt : r₂ < c₂.length := Nat.lt_of_succ_lt hr2
  let x₁ := subVertOf u₁ v₁ (subBase H) w₁ (c₁[r₁]'hr1_lt)
  let y₁ := subVertOf u₁ v₁ (subBase H) w₁ (c₁[r₁ + 1]'hr1)
  let x₂ := subVertOf u₂ v₂ (subBase H) w₂ (c₂[r₂]'hr2_lt)
  let y₂ := subVertOf u₂ v₂ (subBase H) w₂ (c₂[r₂ + 1]'hr2)
  have h1_lt : c₁[r₁]'hr1_lt < c₁[r₁ + 1]'hr1 :=
    List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w₁ K) r₁ (r₁ + 1) hr1_lt hr1 (by omega)
  have h2_lt : c₂[r₂]'hr2_lt < c₂[r₂ + 1]'hr2 :=
    List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w₂ K) r₂ (r₂ + 1) hr2_lt hr2 (by omega)
  have h1_le1 : c₁[r₁]'hr1_lt ≤ w₁.length := ((mem_walkCutIdxs_iff w₁ K _).mp (List.getElem_mem _)).1
  have h1_le2 : c₁[r₁ + 1]'hr1 ≤ w₁.length := ((mem_walkCutIdxs_iff w₁ K _).mp (List.getElem_mem _)).1
  have h2_le1 : c₂[r₂]'hr2_lt ≤ w₂.length := ((mem_walkCutIdxs_iff w₂ K _).mp (List.getElem_mem _)).1
  have h2_le2 : c₂[r₂ + 1]'hr2 ≤ w₂.length := ((mem_walkCutIdxs_iff w₂ K _).mp (List.getElem_mem _)).1
  have hlen1 : w₁.support.length = w₁.length + 1 := SimpleGraph.Walk.length_support w₁
  have hlen2 : w₂.support.length = w₂.length + 1 := SimpleGraph.Walk.length_support w₂
  have hmem_pair : ∀ {p q a b : ℕ}, ({p, q} : Finset ℕ) = {a, b} →
      (p = a ∧ q = b) ∨ (p = b ∧ q = a) ∨ (p = q) := by
    intro p q a b h
    have hp : p ∈ ({a, b} : Finset ℕ) := h ▸ Finset.mem_insert_self p {q}
    have hq : q ∈ ({a, b} : Finset ℕ) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have ha : a ∈ ({p, q} : Finset ℕ) := h.symm ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({p, q} : Finset ℕ) := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq ha hb
    omega
  have hxy1_ne : x₁ ≠ y₁ := by
    intro h
    have hp1 := subPhi_subVertOf M h1 ha1 K hr1_lt
    have hp2 := subPhi_subVertOf M h1 ha1 K hr1
    have hweq : w₁.support[c₁[r₁]'hr1_lt]'(by omega) = w₁.support[c₁[r₁ + 1]'hr1]'(by omega) := by
      dsimp only [w₁, c₁]
      rw [← hp1, ← hp2]
      exact congrArg (subPhi M) h
    have := (List.Nodup.getElem_inj_iff (M.varphi_isPath u₁ v₁ h1 ha1).support_nodup).mp hweq
    omega
  have hcases : (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
    rcases hmem_pair heq with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hxy1_ne
  -- Helper: if `subVertOf` equals `subBase H + z`, then `z` is strictly internal on `w`.
  have hintern_of_not_H : ∀ {u v : ℕ} (hlt : u < v) (ha : H.graph.adj.Adj u v)
      {j : ℕ} (hj : j < (walkCutIdxs (M.varphi u v hlt ha) K).length),
      subVertOf u v (subBase H) (M.varphi u v hlt ha) ((walkCutIdxs (M.varphi u v hlt ha) K)[j]'hj) ∉ H.graph.verts →
      subPhi M (subVertOf u v (subBase H) (M.varphi u v hlt ha) ((walkCutIdxs (M.varphi u v hlt ha) K)[j]'hj)) ∈
        (M.varphi u v hlt ha).support.tail.dropLast := by
    intro u v hlt ha j hj hnotH
    let w := M.varphi u v hlt ha
    let idx := (walkCutIdxs w K)[j]'hj
    have hle : idx ≤ w.length := ((mem_walkCutIdxs_iff w K idx).mp (List.getElem_mem hj)).1
    have h0 : idx ≠ 0 := fun h => hnotH (by unfold subVertOf; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact (H.graph.adj_verts u v ha).1)
    have hL : idx ≠ w.length := fun h => hnotH (by unfold subVertOf; rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_left_of_eq_true _ _ (eq_true h)]; exact (H.graph.adj_verts u v ha).2)
    have hpos : 0 < idx := Nat.pos_of_ne_zero h0
    have hlt_L : idx < w.length := Nat.lt_of_le_of_ne hle hL
    rw [subPhi_subVertOf M hlt ha K hj]
    exact mem_tail_dropLast_of_getElem_u w hpos hlt_L
  have huv_eq : u₁ = u₂ ∧ v₁ = v₂ := by
    by_cases hx1H : x₁ ∈ H.graph.verts
    · by_cases hy1H : y₁ ∈ H.graph.verts
      · -- Both `x₁, y₁ ∈ H.graph.verts`, so `c₁[r₁] = 0` and `c₁[r₁+1] = w₁.length`, hence `{x₁, y₁} = {u₁, v₁}`.
        have h1_0 : c₁[r₁]'(by omega) = 0 := by
          by_contra hne0
          have hneL : c₁[r₁]'(by omega) ≠ w₁.length := by omega
          have : x₁ = subBase H + w₁.support[c₁[r₁]'(by omega)]'(by omega) := by
            unfold x₁ subVertOf; rw [ite_eq_right_of_eq_false _ _ (eq_false hne0), ite_eq_right_of_eq_false _ _ (eq_false hneL), dite_eq_left_of_eq_true (eq_true (by omega))]
          exact subBase_add_not_mem _ (this ▸ hx1H)
        have h1_L : c₁[r₁ + 1]'hr1 = w₁.length := by
          by_contra hneL
          have hne0 : c₁[r₁ + 1]'hr1 ≠ 0 := by omega
          have : y₁ = subBase H + w₁.support[c₁[r₁ + 1]'hr1]'(by omega) := by
            unfold y₁ subVertOf; rw [ite_eq_right_of_eq_false _ _ (eq_false hne0), ite_eq_right_of_eq_false _ _ (eq_false hneL), dite_eq_left_of_eq_true (eq_true (by omega))]
          exact subBase_add_not_mem _ (this ▸ hy1H)
        have hx1_eq : x₁ = u₁ := by unfold x₁ subVertOf; rw [ite_eq_left_of_eq_true _ _ (eq_true h1_0)]
        have hy1_eq : y₁ = v₁ := by unfold y₁ subVertOf; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true h1_L)]
        have hx2H : x₂ ∈ H.graph.verts := by rcases hcases with ⟨h, _⟩ | ⟨_, h⟩ <;> exact h ▸ (by assumption)
        have hy2H : y₂ ∈ H.graph.verts := by rcases hcases with ⟨_, h⟩ | ⟨h, _⟩ <;> exact h ▸ (by assumption)
        have h2_0 : c₂[r₂]'(by omega) = 0 := by
          by_contra hne0
          have hneL : c₂[r₂]'(by omega) ≠ w₂.length := by omega
          have : x₂ = subBase H + w₂.support[c₂[r₂]'(by omega)]'(by omega) := by
            unfold x₂ subVertOf; rw [ite_eq_right_of_eq_false _ _ (eq_false hne0), ite_eq_right_of_eq_false _ _ (eq_false hneL), dite_eq_left_of_eq_true (eq_true (by omega))]
          exact subBase_add_not_mem _ (this ▸ hx2H)
        have h2_L : c₂[r₂ + 1]'hr2 = w₂.length := by
          by_contra hneL
          have hne0 : c₂[r₂ + 1]'hr2 ≠ 0 := by omega
          have : y₂ = subBase H + w₂.support[c₂[r₂ + 1]'hr2]'(by omega) := by
            unfold y₂ subVertOf; rw [ite_eq_right_of_eq_false _ _ (eq_false hne0), ite_eq_right_of_eq_false _ _ (eq_false hneL), dite_eq_left_of_eq_true (eq_true (by omega))]
          exact subBase_add_not_mem _ (this ▸ hy2H)
        have hx2_eq : x₂ = u₂ := by unfold x₂ subVertOf; rw [ite_eq_left_of_eq_true _ _ (eq_true h2_0)]
        have hy2_eq : y₂ = v₂ := by unfold y₂ subVertOf; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true h2_L)]
        rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · exact ⟨by omega, by omega⟩
        · omega
      · -- `y₁ ∉ H.graph.verts`: `subPhi M y₁` is internal to BOTH `w₁` and `w₂`!
        have hi1 := hintern_of_not_H h1 ha1 hr1 hy1H
        have hi2 : subPhi M y₁ ∈ w₂.support.tail.dropLast := by
          rcases hcases with ⟨_, h⟩ | ⟨_, h⟩
          · rw [h]; exact hintern_of_not_H h2 ha2 hr2 (fun hh => hy1H (h.symm ▸ hh))
          · rw [h]; exact hintern_of_not_H h2 ha2 hr2_lt (fun hh => hy1H (h.symm ▸ hh))
        by_contra hne
        have hne' : (u₁, v₁) ≠ (u₂, v₂) := fun h => hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        exact M.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne' _ hi1 hi2
    · -- `x₁ ∉ H.graph.verts`: `subPhi M x₁` is internal to BOTH `w₁` and `w₂`!
      have hi1 := hintern_of_not_H h1 ha1 hr1_lt hx1H
      have hi2 : subPhi M x₁ ∈ w₂.support.tail.dropLast := by
        rcases hcases with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; exact hintern_of_not_H h2 ha2 hr2_lt (fun hh => hx1H (h.symm ▸ hh))
        · rw [h]; exact hintern_of_not_H h2 ha2 hr2 (fun hh => hx1H (h.symm ▸ hh))
      by_contra hne
      have hne' : (u₁, v₁) ≠ (u₂, v₂) := fun h => hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      exact M.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne' _ hi1 hi2
  rcases huv_eq with ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, ?_⟩
  -- Now `w₁ = w₂`, `c₁ = c₂`, and `subPhi M` maps `c[j]` injectively into `w.support`!
  have hinj_c : ∀ {j₁ j₂ : ℕ} (hj1 : j₁ < c₁.length) (hj2 : j₂ < c₁.length),
      subVertOf u₁ v₁ (subBase H) w₁ (c₁[j₁]'hj1) = subVertOf u₁ v₁ (subBase H) w₁ (c₁[j₂]'hj2) →
      j₁ = j₂ := by
    intro j₁ j₂ hj1 hj2 heqv
    have hp1 := subPhi_subVertOf M h1 ha1 K hj1
    have hp2 := subPhi_subVertOf M h1 ha1 K hj2
    have hweq : w₁.support[c₁[j₁]'hj1]'(by
        have := ((mem_walkCutIdxs_iff w₁ K _).mp (List.getElem_mem hj1)).1; omega) =
        w₁.support[c₁[j₂]'hj2]'(by
        have := ((mem_walkCutIdxs_iff w₁ K _).mp (List.getElem_mem hj2)).1; omega) := by
      rw [← hp1, ← hp2, heqv]
    have hceq := (List.Nodup.getElem_inj_iff (M.varphi_isPath u₁ v₁ h1 ha1).support_nodup).mp hweq
    exact (List.Nodup.getElem_inj_iff (walkCutIdxs_nodup w₁ K)).mp hceq
  rcases hcases with ⟨hA, _⟩ | ⟨hA, hB⟩
  · exact hinj_c (by omega) (by omega) hA
  · have h1' := hinj_c (by omega) hr2 hA
    have h2' := hinj_c hr1 (by omega) hB
    omega

/-- Existence of the sliced simple edge walk for every edge `(a, b)` of `subGraph M K`. -/
private theorem subWitness_walk_exists {H G : RootedGraph} (M : RootedTopoMinor H G)
    (K : Finset ℕ) (a b : ℕ) (hadj : (subGraph M K).graph.adj.Adj a b) :
    ∃ (P : G.graph.adj.Walk (subPhi M a) (subPhi M b)),
      P.IsPath ∧
      ∃ (u v : ℕ) (hlt : u < v) (haH : H.graph.adj.Adj u v) (r : ℕ)
        (hr : r + 1 < (walkCutIdxs (M.varphi u v hlt haH) K).length),
        let w := M.varphi u v hlt haH
        let c := walkCutIdxs w K
        let i₁ := c[r]'(Nat.lt_of_succ_lt hr)
        let i₂ := c[r + 1]'hr
        ((a = subVertOf u v (subBase H) w i₁ ∧ b = subVertOf u v (subBase H) w i₂) ∨
         (a = subVertOf u v (subBase H) w i₂ ∧ b = subVertOf u v (subBase H) w i₁)) ∧
        (∀ x ∈ P.support, ∃ (k : ℕ) (hk : k ≤ w.length), i₁ ≤ k ∧ k ≤ i₂ ∧
          w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∧
        (∀ x ∈ P.support.tail.dropLast, ∃ (k : ℕ) (hk : k ≤ w.length), i₁ < k ∧ k < i₂ ∧
          w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∧
        (∀ e ∈ P.edges, e ∈ w.edges) := by
  classical
  let base := subBase H
  obtain ⟨u, v, hlt, haH, r, hr, hpair⟩ := hadj
  let w := M.varphi u v hlt haH
  let c := walkCutIdxs w K
  have hr_lt : r < c.length := Nat.lt_of_succ_lt hr
  let i₁ := c[r]'hr_lt
  let i₂ := c[r + 1]'hr
  have hi12 : i₁ < i₂ :=
    List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w K) r (r + 1) hr_lt hr (by omega)
  have hi2_le : i₂ ≤ w.length := ((mem_walkCutIdxs_iff w K i₂).mp (List.getElem_mem hr)).1
  let sl := walkSlice w i₁ i₂ (by omega) hi2_le
  have hsl_path : sl.2.2.IsPath := walkSlice_isPath w i₁ i₂ (by omega) hi2_le (M.varphi_isPath u v hlt haH)
  have hphi1 : subPhi M (subVertOf u v base w i₁) = sl.1 :=
    (subPhi_subVertOf M hlt haH K hr_lt).trans (walkSlice_fst w i₁ i₂ (by omega) hi2_le).symm
  have hphi2 : subPhi M (subVertOf u v base w i₂) = sl.2.1 :=
    (subPhi_subVertOf M hlt haH K hr).trans (walkSlice_snd w i₁ i₂ (by omega) hi2_le).symm
  have hintern_sl : ∀ x ∈ sl.2.2.support.tail.dropLast,
      ∃ (k : ℕ) (hk : k ≤ w.length), i₁ < k ∧ k < i₂ ∧
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x := by
    intro x hx
    have hx_s : x ∈ sl.2.2.support := List.tail_subset _ (List.dropLast_subset _ hx)
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff w i₁ i₂ (by omega) hi2_le x).mp hx_s
    have hne := walk_mem_tail_dropLast_ne sl.2.2 hsl_path hx
    have hne1 : k ≠ i₁ := fun h => hne.1 (by
      subst h; exact (walkSlice_fst w i₁ i₂ (by omega) hi2_le).symm)
    have hne2 : k ≠ i₂ := fun h => hne.2 (by
      subst h; exact (walkSlice_snd w i₁ i₂ (by omega) hi2_le).symm)
    exact ⟨k, hk, by omega, by omega, rfl⟩
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨sl.2.2.copy hphi1.symm hphi2.symm,
      SimpleGraph.Walk.IsPath.mk' (by rw [SimpleGraph.Walk.support_copy]; exact hsl_path.support_nodup),
      u, v, hlt, haH, r, hr, Or.inl ⟨rfl, rfl⟩,
      fun x hx => by
        rw [SimpleGraph.Walk.support_copy] at hx
        exact (mem_walkSlice_support_iff w i₁ i₂ (by omega) hi2_le x).mp hx,
      fun x hx => by
        rw [SimpleGraph.Walk.support_copy] at hx
        exact hintern_sl x hx,
      fun e he => by
        rw [SimpleGraph.Walk.edges_copy] at he
        exact walkSlice_edges_subset w i₁ i₂ (by omega) hi2_le e he⟩
  · refine ⟨sl.2.2.reverse.copy hphi2.symm hphi1.symm,
      SimpleGraph.Walk.IsPath.mk' (by
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse]
        exact List.nodup_reverse.mpr hsl_path.support_nodup),
      u, v, hlt, haH, r, hr, Or.inr ⟨rfl, rfl⟩,
      fun x hx => by
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
        exact (mem_walkSlice_support_iff w i₁ i₂ (by omega) hi2_le x).mp hx,
      fun x hx => by
        rw [SimpleGraph.Walk.support_copy] at hx
        have hx_rev : x ∈ sl.2.2.reverse.support := List.tail_subset _ (List.dropLast_subset _ hx)
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx_rev
        have hne := walk_mem_tail_dropLast_ne sl.2.2.reverse (hsl_path.reverse) hx
        obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff w i₁ i₂ (by omega) hi2_le x).mp hx_rev
        have hne1 : k ≠ i₁ := fun h => hne.2 (by
          subst h; exact (walkSlice_fst w i₁ i₂ (by omega) hi2_le).symm)
        have hne2 : k ≠ i₂ := fun h => hne.1 (by
          subst h; exact (walkSlice_snd w i₁ i₂ (by omega) hi2_le).symm)
        have hk1' : i₁ < k := Nat.lt_of_le_of_ne hk1 (Ne.symm hne1)
        have hk2' : k < i₂ := Nat.lt_of_le_of_ne hk2 hne2
        exact ⟨k, hk, hk1', hk2', rfl⟩,
      fun e he => by
        rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
        exact walkSlice_edges_subset w i₁ i₂ (by omega) hi2_le e he⟩

/-- The subdivided rooted topological minor witness `subWitness M K : RootedTopoMinor (subGraph M K) G`. -/
public noncomputable def subWitness {H G : RootedGraph} (M : RootedTopoMinor H G)
    (K : Finset ℕ) (hK_disj : ∀ z ∈ K, z ∉ M.terminals)
    (hK_sub : ∀ z ∈ K, z ∈ M.realization.verts) :
    RootedTopoMinor (subGraph M K) G := by
  classical
  have hphi_maps : ∀ x ∈ (subGraph M K).graph.verts, subPhi M x ∈ G.graph.verts := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxH | hxK
    · unfold subPhi; rw [ite_eq_left_of_eq_true _ _ (eq_true hxH)]; exact M.phi_maps x hxH
    · obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hxK
      unfold subPhi; rw [ite_eq_right_of_eq_false _ _ (eq_false (subBase_add_not_mem z)), Nat.add_sub_cancel_left]
      exact M.realization_le.1 (hK_sub z hzK)
  have hphi_inj : ∀ x₁ ∈ (subGraph M K).graph.verts, ∀ x₂ ∈ (subGraph M K).graph.verts,
      subPhi M x₁ = subPhi M x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ heq
    rcases Finset.mem_union.mp hx₁ with h1H | h1K <;>
      rcases Finset.mem_union.mp hx₂ with h2H | h2K
    · unfold subPhi at heq; rw [ite_eq_left_of_eq_true _ _ (eq_true h1H), ite_eq_left_of_eq_true _ _ (eq_true h2H)] at heq
      exact M.phi_inj x₁ h1H x₂ h2H heq
    · obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp h2K
      unfold subPhi at heq; rw [ite_eq_left_of_eq_true _ _ (eq_true h1H), ite_eq_right_of_eq_false _ _ (eq_false (subBase_add_not_mem z)), Nat.add_sub_cancel_left] at heq
      exact absurd (heq ▸ Finset.mem_image.mpr ⟨x₁, h1H, rfl⟩) (hK_disj z hzK)
    · obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp h1K
      unfold subPhi at heq; rw [ite_eq_right_of_eq_false _ _ (eq_false (subBase_add_not_mem z)), Nat.add_sub_cancel_left, ite_eq_left_of_eq_true _ _ (eq_true h2H)] at heq
      exact absurd (heq.symm ▸ Finset.mem_image.mpr ⟨x₂, h2H, rfl⟩) (hK_disj z hzK)
    · obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp h1K
      obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp h2K
      unfold subPhi at heq
      rw [ite_eq_right_of_eq_false _ _ (eq_false (subBase_add_not_mem z₁)), ite_eq_right_of_eq_false _ _ (eq_false (subBase_add_not_mem z₂)),
          Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at heq
      rw [heq]
  refine
    { phi := subPhi M
      phi_maps := hphi_maps
      phi_inj := hphi_inj
      phi_roots := fun h hh => by
        unfold subPhi; rw [ite_eq_left_of_eq_true _ _ (eq_true (H.roots_sub hh))]; exact M.phi_roots h hh
      varphi := fun a b _ hadj => (subWitness_walk_exists M K a b hadj).choose
      varphi_isPath := fun a b _ hadj => (subWitness_walk_exists M K a b hadj).choose_spec.1
      intern_avoid_branch := fun a b _ hadj h hh hx => by
        obtain ⟨_, u, v, hu, haH, r, hr, _, _, hint, _⟩ := (subWitness_walk_exists M K a b hadj).choose_spec
        obtain ⟨k, hk, hk1, hk2, heqx⟩ := hint _ hx
        let w := M.varphi u v hu haH
        have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
        have hle2 : (walkCutIdxs w K)[r + 1]'hr ≤ w.length :=
          ((mem_walkCutIdxs_iff w K _).mp (List.getElem_mem hr)).1
        have h0_lt : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hk1
        have hk_lt : k < w.length := Nat.lt_of_lt_of_le hk2 hle2
        rcases Finset.mem_union.mp hh with hhH | hhK
        · unfold subPhi at heqx; rw [ite_eq_left_of_eq_true _ _ (eq_true hhH)] at heqx
          exact M.intern_avoid_branch u v hu haH h hhH
            (heqx ▸ mem_tail_dropLast_of_getElem_u w h0_lt hk_lt)
        · obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hhK
          unfold subPhi at heqx; rw [ite_eq_right_of_eq_false _ _ (eq_false (subBase_add_not_mem z)), Nat.add_sub_cancel_left] at heqx
          exact walkCutIdxs_no_mem_between w K hr hk1 hk2
            ((mem_walkCutIdxs_iff w K k).mpr ⟨hk, Or.inr (Or.inr ⟨by omega, heqx.symm ▸ hzK⟩)⟩)
      intern_disjoint := fun a₁ b₁ h1 ha1 a₂ b₂ h2 ha2 hne x hx1 hx2 => by
        obtain ⟨_, u₁, v₁, hu1, haH1, r₁, hr1, hp1, _, hint1, _⟩ := (subWitness_walk_exists M K a₁ b₁ ha1).choose_spec
        obtain ⟨_, u₂, v₂, hu2, haH2, r₂, hr2, hp2, _, hint2, _⟩ := (subWitness_walk_exists M K a₂ b₂ ha2).choose_spec
        obtain ⟨k₁, hk1, h1a, h1b, heq1⟩ := hint1 x hx1
        obtain ⟨k₂, hk2, h2a, h2b, heq2⟩ := hint2 x hx2
        let w₁ := M.varphi u₁ v₁ hu1 haH1
        let w₂ := M.varphi u₂ v₂ hu2 haH2
        have hr1_lt : r₁ < (walkCutIdxs w₁ K).length := Nat.lt_of_succ_lt hr1
        have hr2_lt : r₂ < (walkCutIdxs w₂ K).length := Nat.lt_of_succ_lt hr2
        have h1_le : (walkCutIdxs w₁ K)[r₁ + 1]'hr1 ≤ w₁.length :=
          ((mem_walkCutIdxs_iff w₁ K _).mp (List.getElem_mem hr1)).1
        have h2_le : (walkCutIdxs w₂ K)[r₂ + 1]'hr2 ≤ w₂.length :=
          ((mem_walkCutIdxs_iff w₂ K _).mp (List.getElem_mem hr2)).1
        have h1_lt : k₁ < w₁.length := Nat.lt_of_lt_of_le h1b h1_le
        have h2_lt : k₂ < w₂.length := Nat.lt_of_lt_of_le h2b h2_le
        have h1_pos : 0 < k₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) h1a
        have h2_pos : 0 < k₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) h2a
        by_cases huv : (u₁, v₁) = (u₂, v₂)
        · rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
          have hk_eq : k₁ = k₂ :=
            (List.Nodup.getElem_inj_iff (M.varphi_isPath u₁ v₁ hu1 haH1).support_nodup).mp
              (heq1.trans heq2.symm)
          have hr_eq : r₁ = r₂ := by
            by_contra hrne
            have hpw := List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w₁ K)
            rcases lt_or_gt_of_ne hrne with hlt | hgt
            · have hle : (walkCutIdxs w₁ K)[r₁ + 1]'hr1 ≤ (walkCutIdxs w₁ K)[r₂]'hr2_lt := by
                rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
                · subst heq; exact le_rfl
                · exact Nat.le_of_lt (hpw (r₁ + 1) r₂ hr1 hr2_lt hlt')
              have h1b' : k₁ < (walkCutIdxs w₁ K)[r₁ + 1]'hr1 := h1b
              have h2a' : (walkCutIdxs w₁ K)[r₂]'hr2_lt < k₂ := h2a
              omega
            · have hle : (walkCutIdxs w₁ K)[r₂ + 1]'hr2 ≤ (walkCutIdxs w₁ K)[r₁]'hr1_lt := by
                rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
                · subst heq; exact le_rfl
                · exact Nat.le_of_lt (hpw (r₂ + 1) r₁ hr2 hr1_lt hlt')
              have h2b' : k₂ < (walkCutIdxs w₁ K)[r₂ + 1]'hr2 := h2b
              have h1a' : (walkCutIdxs w₁ K)[r₁]'hr1_lt < k₁ := h1a
              omega
          subst hr_eq
          rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp2 with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · exact hne (Prod.ext hA.symm hB.symm)
          · omega
          · omega
          · exact hne (Prod.ext hA.symm hB.symm)
        · exact M.intern_disjoint u₁ v₁ hu1 haH1 u₂ v₂ hu2 haH2 huv x
            (heq1 ▸ mem_tail_dropLast_of_getElem_u w₁ h1_pos h1_lt)
            (heq2 ▸ mem_tail_dropLast_of_getElem_u w₂ h2_pos h2_lt) }

public theorem subWitness_phi {H G : RootedGraph} (M : RootedTopoMinor H G)
    (K : Finset ℕ) (hK_disj : ∀ z ∈ K, z ∉ M.terminals)
    (hK_sub : ∀ z ∈ K, z ∈ M.realization.verts) :
    (subWitness M K hK_disj hK_sub).phi = subPhi M := by
  unfold subWitness; rfl

/-- Characterization of each edge path of `subWitness M K`: it corresponds to a unique consecutive
cut interval `[c[r], c[r+1]]` on a unique original edge `(u, v)` of `H`, with the exact same
vertex set and edge set as `walkSlice (M.varphi u v) c[r] c[r+1]`. -/
public theorem subWitness_edge_spec {H G : RootedGraph} (M : RootedTopoMinor H G)
    {K : Finset ℕ} (hK_disj : ∀ z ∈ K, z ∉ M.terminals)
    (hK_sub : ∀ z ∈ K, z ∈ M.realization.verts)
    {a b : ℕ} (hab : a < b) (hadj : (subGraph M K).graph.adj.Adj a b) :
    ∃ (u v : ℕ) (hlt : u < v) (haH : H.graph.adj.Adj u v) (r : ℕ)
      (hr : r + 1 < (walkCutIdxs (M.varphi u v hlt haH) K).length),
      let w := M.varphi u v hlt haH
      let c := walkCutIdxs w K
      let i₁ := c[r]'(Nat.lt_of_succ_lt hr)
      let i₂ := c[r + 1]'hr
      let P := (subWitness M K hK_disj hK_sub).varphi a b hab hadj
      ((a = subVertOf u v (subBase H) w i₁ ∧ b = subVertOf u v (subBase H) w i₂) ∨
       (a = subVertOf u v (subBase H) w i₂ ∧ b = subVertOf u v (subBase H) w i₁)) ∧
      (∀ x ∈ P.support, ∃ (k : ℕ) (hk : k ≤ w.length), i₁ ≤ k ∧ k ≤ i₂ ∧
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∧
      (∀ (k : ℕ) (hk : k ≤ w.length), i₁ ≤ k → k ≤ i₂ →
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ P.support) ∧
      (∀ x ∈ P.support.tail.dropLast, ∃ (k : ℕ) (hk : k ≤ w.length), i₁ < k ∧ k < i₂ ∧
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∧
      (∀ e ∈ P.edges, e ∈ w.edges) ∧
      (∀ (k : ℕ) (hk : k < w.length), i₁ ≤ k → k < i₂ →
        s(w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
          w.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ P.edges) := by
  classical
  have hadj_copy := hadj
  obtain ⟨u, v, hlt, haH, r, hr, hpair⟩ := hadj_copy
  let w := M.varphi u v hlt haH
  let c := walkCutIdxs w K
  have hr_lt : r < c.length := Nat.lt_of_succ_lt hr
  let i₁ := c[r]'hr_lt
  let i₂ := c[r + 1]'hr
  have hi12 : i₁ < i₂ :=
    List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w K) r (r + 1) hr_lt hr (by omega)
  have hi2_le : i₂ ≤ w.length := ((mem_walkCutIdxs_iff w K i₂).mp (List.getElem_mem hr)).1
  have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
  obtain ⟨_, u', v', hlt', haH', r', hr', hpair', hP_sub, hP_int, hP_edges⟩ :=
    (subWitness_walk_exists M K a b hadj).choose_spec
  let P := (subWitness_walk_exists M K a b hadj).choose
  have hset_eq : ({subVertOf u v (subBase H) w i₁, subVertOf u v (subBase H) w i₂} : Finset ℕ) =
      {subVertOf u' v' (subBase H) (M.varphi u' v' hlt' haH') ((walkCutIdxs (M.varphi u' v' hlt' haH') K)[r']'(Nat.lt_of_succ_lt hr')),
       subVertOf u' v' (subBase H) (M.varphi u' v' hlt' haH') ((walkCutIdxs (M.varphi u' v' hlt' haH') K)[r' + 1]'hr')} := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpair' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Finset.pair_comm]
    · rw [h1, h2, Finset.pair_comm]
    · rw [h1, h2]
  obtain ⟨rfl, rfl, rfl⟩ := subVert_edge_unique M hK_disj hlt haH hlt' haH' hr hr' hset_eq
  have hP_start_end : (subPhi M a = w.support[i₁]'(by omega) ∧ subPhi M b = w.support[i₂]'(by omega)) ∨
      (subPhi M a = w.support[i₂]'(by omega) ∧ subPhi M b = w.support[i₁]'(by omega)) := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨subPhi_subVertOf M hlt haH K hr_lt, subPhi_subVertOf M hlt haH K hr⟩
    · exact Or.inr ⟨subPhi_subVertOf M hlt haH K hr, subPhi_subVertOf M hlt haH K hr_lt⟩
  have hstep_adj : ∀ {x y : ℕ}, s(x, y) ∈ P.edges →
      ∃ (j : ℕ) (hj : j < w.length), i₁ ≤ j ∧ j < i₂ ∧
        s(x, y) = s(w.support[j]'(by omega), w.support[j + 1]'(by omega)) := by
    intro x y hxy
    have hxy_w := hP_edges _ hxy
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hxy_w
    have hj_lt : j < w.length := by rwa [SimpleGraph.Walk.length_edges] at hj
    have hget_e : w.edges[j]'hj = s(w.support[j]'(by omega), w.support[j + 1]'(by omega)) := by
      rw [SimpleGraph.Walk.getElem_edges hj, w.getVert_eq_support_getElem (le_of_lt hj_lt),
          w.getVert_eq_support_getElem hj_lt]
    rw [hget_e] at hj_eq
    have hxP : x ∈ P.support := P.fst_mem_support_of_mem_edges hxy
    have hyP : y ∈ P.support := P.snd_mem_support_of_mem_edges hxy
    obtain ⟨kx, hkx, hkx1, hkx2, hkx_eq⟩ := hP_sub x hxP
    obtain ⟨ky, hky, hky1, hky2, hky_eq⟩ := hP_sub y hyP
    have hkx1' : i₁ ≤ kx := hkx1
    have hkx2' : kx ≤ i₂ := hkx2
    have hky1' : i₁ ≤ ky := hky1
    have hky2' : ky ≤ i₂ := hky2
    have hnd := (M.varphi_isPath u v hlt haH).support_nodup
    rcases Sym2.eq_iff.mp hj_eq.symm with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have hkx_j : kx = j := (List.Nodup.getElem_inj_iff hnd).mp (hkx_eq.trans hA)
      have hky_j : ky = j + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hky_eq.trans hB)
      exact ⟨j, hj_lt, by omega, by omega, hj_eq.symm⟩
    · have hkx_j : kx = j + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hkx_eq.trans hA)
      have hky_j : ky = j := (List.Nodup.getElem_inj_iff hnd).mp (hky_eq.trans hB)
      exact ⟨j, hj_lt, by omega, by omega, hj_eq.symm⟩
  have hP_hits_edge : ∀ (k : ℕ) (hk : k < w.length), i₁ ≤ k → k < i₂ →
      s(w.support[k]'(by omega), w.support[k + 1]'(by omega)) ∈ P.edges := by
    intro k hk hk1 hk2
    have hidx_uniq : ∀ {m₁ m₂ : ℕ} (h1 : m₁ ≤ w.length) (h2 : m₂ ≤ w.length),
        w.support[m₁]'(by omega) = w.support[m₂]'(by omega) → m₁ = m₂ := fun h1 h2 he =>
      (List.Nodup.getElem_inj_iff (M.varphi_isPath u v hlt haH).support_nodup).mp he
    have hcross : ∀ {p q : ℕ} (Q : G.graph.adj.Walk p q),
        (∀ e ∈ Q.edges, ∃ (j : ℕ) (hj : j < w.length), i₁ ≤ j ∧ j < i₂ ∧
          e = s(w.support[j]'(by omega), w.support[j + 1]'(by omega))) →
        ∀ mp mq (hmp : mp ≤ w.length) (hmq : mq ≤ w.length),
          w.support[mp]'(by omega) = p → w.support[mq]'(by omega) = q →
          ((mp ≤ k ∧ k < mq) ∨ (mq ≤ k ∧ k < mp)) →
          s(w.support[k]'(by omega), w.support[k + 1]'(by omega)) ∈ Q.edges := by
      intro p q Q
      induction Q with
      | nil =>
        intro _ mp mq hmp hmq hp hq hside
        have := hidx_uniq hmp hmq (hp.trans hq.symm); omega
      | @cons p' c' q' hpc rest ih =>
        intro hQ mp mq hmp hmq hp hq hside
        obtain ⟨j, hj, _, _, heq_e⟩ := hQ s(p', c') (by simp)
        rcases Sym2.eq_iff.mp heq_e with ⟨hp_j, hc_j⟩ | ⟨hp_j, hc_j⟩
        · have hmp_eq : mp = j := hidx_uniq hmp (by omega) (hp.trans hp_j)
          by_cases hjk : j = k
          · subst hjk
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
            exact Or.inl heq_e.symm
          · rw [SimpleGraph.Walk.edges_cons]
            exact List.mem_cons_of_mem _ (ih (fun e he => hQ e (List.mem_cons_of_mem _ he))
              (j + 1) mq (by omega) hmq hc_j.symm hq (by omega))
        · have hmp_eq : mp = j + 1 := hidx_uniq hmp (by omega) (hp.trans hp_j)
          by_cases hjk : j = k
          · subst hjk
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
            exact Or.inl (by rw [heq_e, Sym2.eq_swap])
          · rw [SimpleGraph.Walk.edges_cons]
            exact List.mem_cons_of_mem _ (ih (fun e he => hQ e (List.mem_cons_of_mem _ he))
              j mq (by omega) hmq hc_j.symm hq (by omega))
    rcases hP_start_end with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact hcross P (fun e he => by
        induction e using Sym2.ind with | _ x y => exact hstep_adj he)
        i₁ i₂ (by omega) hi2_le hA.symm hB.symm (Or.inl ⟨hk1, hk2⟩)
    · exact hcross P (fun e he => by
        induction e using Sym2.ind with | _ x y => exact hstep_adj he)
        i₂ i₁ hi2_le (by omega) hA.symm hB.symm (Or.inr ⟨hk1, hk2⟩)
  have hP_hits_vert : ∀ (k : ℕ) (hk : k ≤ w.length), i₁ ≤ k → k ≤ i₂ →
      w.support[k]'(by omega) ∈ P.support := by
    intro k hk hk1 hk2
    by_cases hkl : k < i₂
    · exact P.fst_mem_support_of_mem_edges (hP_hits_edge k (by omega) hk1 hkl)
    · have hkeq : k = i₂ := by omega
      subst hkeq
      rcases hP_start_end with ⟨_, hB⟩ | ⟨hA, _⟩
      · exact hB ▸ P.end_mem_support
      · exact hA ▸ P.start_mem_support
  exact ⟨u, v, hlt, haH, r, hr, hpair, hP_sub, hP_hits_vert, hP_int, hP_edges, hP_hits_edge⟩

/-- `subWitness M K` has the exact same realization vertices and edges as `M`. -/
public theorem subWitness_realization_eq {H G : RootedGraph} (M : RootedTopoMinor H G)
    {K : Finset ℕ} (hK_disj : ∀ z ∈ K, z ∉ M.terminals)
    (hK_sub : ∀ z ∈ K, z ∈ M.realization.verts) :
    (subWitness M K hK_disj hK_sub).realization.verts = M.realization.verts ∧
    (subWitness M K hK_disj hK_sub).realization.adj = M.realization.adj := by
  classical
  let M_s := subWitness M K hK_disj hK_sub
  constructor
  · ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxT | hxbi
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxT
        rcases Finset.mem_union.mp hv with hvH | hvK
        · rw [subWitness_phi]; unfold subPhi; rw [ite_eq_left_of_eq_true _ _ (eq_true hvH)]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvH, rfl⟩)
        · obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hvK
          rw [subWitness_phi]; unfold subPhi
          rw [ite_eq_right_of_eq_false _ _ (eq_false (subBase_add_not_mem z)), Nat.add_sub_cancel_left]
          exact hK_sub z hzK
      · obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hxbi
        split_ifs at hxp with hp
        · obtain ⟨u, v, hlt, haH, r, hr, _, hsub, _, _, _, _⟩ :=
            subWitness_edge_spec M hK_disj hK_sub hp.1 hp.2
          obtain ⟨k, hk, _, _, rfl⟩ := hsub x (List.mem_toFinset.mp hxp)
          have hp_mem : (u, v) ∈ H.graph.edgePairs := by
            simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨(H.graph.adj_verts u v haH).1, (H.graph.adj_verts u v haH).2⟩, hlt, haH⟩
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v), hp_mem, ?_⟩)
          rw [dite_eq_left_of_eq_true (eq_true (show u < v ∧ H.graph.adj.Adj u v from ⟨hlt, haH⟩)),
              List.mem_toFinset]
          exact List.getElem_mem _
        · simp at hxp
    · intro hx
      rcases Finset.mem_union.mp hx with hxT | hxbi
      · obtain ⟨v, hvH, rfl⟩ := Finset.mem_image.mp hxT
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hvH, ?_⟩)
        rw [subWitness_phi]; unfold subPhi; rw [ite_eq_left_of_eq_true _ _ (eq_true hvH)]
      · obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hxbi
        split_ifs at hxp with hp
        · let w := M.varphi p.1 p.2 hp.1 hp.2
          have hmem : x ∈ w.support := List.mem_toFinset.mp hxp
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
          have hlen := SimpleGraph.Walk.length_support w
          have hk_le : k ≤ w.length := by omega
          have hne : M.phi p.1 ≠ M.phi p.2 := fun h => by
            have := M.phi_inj _ (H.graph.adj_verts _ _ hp.2).1 _ (H.graph.adj_verts _ _ hp.2).2 h
            omega
          let c := walkCutIdxs w K
          have hc2 : 2 ≤ c.length := walkCutIdxs_length_ge_two w K hne
          have hex_r : ∃ (r : ℕ) (hr : r + 1 < c.length), c[r]'(Nat.lt_of_succ_lt hr) ≤ k ∧ k ≤ c[r + 1]'hr := by
            let S := (Finset.range c.length).filter fun j => ∃ hj : j < c.length, c[j]'hj ≤ k
            have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), by omega, by rw [walkCutIdxs_getElem_zero w K hne]; omega⟩⟩
            let r0 := S.max' hS_ne
            have hr0_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
            obtain ⟨hr0_lt, hr0_le⟩ := hr0_mem.2
            by_cases hlast : r0 = c.length - 1
            · refine ⟨c.length - 2, by omega, ?_, ?_⟩
              · have hc_len : (walkCutIdxs w K).length = c.length := rfl
                have h1 : c[c.length - 2]'(by omega) < c[c.length - 1]'(by omega) :=
                  List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w K)
                    (c.length - 2) (c.length - 1) (by omega) (by omega) (by omega)
                have hcr : c[c.length - 1]'(by omega) = c[r0]'hr0_lt := by congr 1; omega
                have hlt_k : c[c.length - 2]'(by omega) < c[r0]'hr0_lt := hcr ▸ h1
                exact le_trans (le_of_lt hlt_k) hr0_le
              · have hL : c[c.length - 1]'(by omega) = w.length := walkCutIdxs_getElem_last w K hne
                have hcr : c[c.length - 2 + 1]'(by omega) = c[c.length - 1]'(by omega) := by congr 1; omega
                rw [hcr, hL]; exact hk_le
            · refine ⟨r0, by omega, hr0_le, ?_⟩
              by_contra hgt
              have hmemS : r0 + 1 ∈ S := Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
              have := Finset.le_max' S (r0 + 1) hmemS; omega
          obtain ⟨r, hr, hcr1, hcr2⟩ := hex_r
          have hr_lt : r < c.length := Nat.lt_of_succ_lt hr
          let a := subVertOf p.1 p.2 (subBase H) w (c[r]'hr_lt)
          let b := subVertOf p.1 p.2 (subBase H) w (c[r + 1]'hr)
          have hab_adj : (subGraph M K).graph.adj.Adj a b :=
            ⟨p.1, p.2, hp.1, hp.2, r, hr, Or.inl ⟨rfl, rfl⟩⟩
          have hab_ne : a ≠ b := (subGraph M K).graph.adj.ne_of_adj hab_adj
          have hget_in : ∀ {x₁ x₂ : ℕ} (hx12 : x₁ < x₂) (ha12 : (subGraph M K).graph.adj.Adj x₁ x₂),
              ({x₁, x₂} : Finset ℕ) = {a, b} → w.support[k]'hk ∈ M_s.realization.verts := by
            intro x₁ x₂ hx12 ha12 hset
            obtain ⟨u', v', hu', haH', r', hr', hpair', _, hhits, _, _, _⟩ :=
              subWitness_edge_spec M hK_disj hK_sub hx12 ha12
            have hset2 : ({a, b} : Finset ℕ) =
                {subVertOf u' v' (subBase H) (M.varphi u' v' hu' haH') ((walkCutIdxs (M.varphi u' v' hu' haH') K)[r']'(Nat.lt_of_succ_lt hr')),
                 subVertOf u' v' (subBase H) (M.varphi u' v' hu' haH') ((walkCutIdxs (M.varphi u' v' hu' haH') K)[r' + 1]'hr')} := by
              rw [← hset]
              rcases hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Finset.pair_comm _ _
            obtain ⟨hu_eq, hv_eq, hr_eq⟩ := subVert_edge_unique M hK_disj hp.1 hp.2 hu' haH' hr hr' hset2
            subst hu_eq; subst hv_eq; subst hr_eq
            have hx12_mem : (x₁, x₂) ∈ (subGraph M K).graph.edgePairs := by
              simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
              exact ⟨⟨((subGraph M K).graph.adj_verts x₁ x₂ ha12).1,
                ((subGraph M K).graph.adj_verts x₁ x₂ ha12).2⟩, hx12, ha12⟩
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(x₁, x₂), hx12_mem, ?_⟩)
            rw [dite_eq_left_of_eq_true (eq_true (show x₁ < x₂ ∧ (subGraph M K).graph.adj.Adj x₁ x₂ from ⟨hx12, ha12⟩)),
                List.mem_toFinset]
            exact hhits k hk_le hcr1 hcr2
          rcases lt_or_gt_of_ne hab_ne with hlt | hgt
          · exact hget_in hlt hab_adj rfl
          · exact hget_in hgt hab_adj.symm (Finset.pair_comm _ _)
        · simp at hxp
  · ext x y
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨u, v, hlt, haH, _, _, _, _, _, _, hedges, _⟩ :=
        subWitness_edge_spec M hK_disj hK_sub hp.1 hp.2
      exact ⟨(u, v), ⟨hlt, haH⟩, hedges _ he⟩
    · rintro ⟨p, hp, he⟩
      let w := M.varphi p.1 p.2 hp.1 hp.2
      obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp he
      have hk_lt : k < w.length := by rwa [SimpleGraph.Walk.length_edges] at hk
      have hlen := SimpleGraph.Walk.length_support w
      have hget_e : w.edges[k]'hk = s(w.support[k]'(by omega), w.support[k + 1]'(by omega)) := by
        rw [SimpleGraph.Walk.getElem_edges hk, w.getVert_eq_support_getElem (le_of_lt hk_lt),
            w.getVert_eq_support_getElem hk_lt]
      rw [hget_e] at hk_eq
      have hne : M.phi p.1 ≠ M.phi p.2 := fun h => by
        have := M.phi_inj _ (H.graph.adj_verts _ _ hp.2).1 _ (H.graph.adj_verts _ _ hp.2).2 h
        omega
      let c := walkCutIdxs w K
      have hc2 : 2 ≤ c.length := walkCutIdxs_length_ge_two w K hne
      have hex_r : ∃ (r : ℕ) (hr : r + 1 < c.length), c[r]'(Nat.lt_of_succ_lt hr) ≤ k ∧ k < c[r + 1]'hr := by
        let S := (Finset.range c.length).filter fun j => ∃ hj : j < c.length, c[j]'hj ≤ k
        have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, by rw [walkCutIdxs_getElem_zero w K hne]; omega⟩⟩
        let r0 := S.max' hS_ne
        have hr0_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
        obtain ⟨hr0_lt, hr0_le⟩ := hr0_mem.2
        have hnot_last : r0 < c.length - 1 := by
          by_contra hge
          have heql : r0 = c.length - 1 := by omega
          have hL : c[c.length - 1]'(by omega) = w.length := walkCutIdxs_getElem_last w K hne
          have hcr : c[r0]'hr0_lt = c[c.length - 1]'(by omega) := by congr 1
          have hwl : k < w.length := hk_lt
          have hle_w : w.length ≤ k := by rw [← hL, ← hcr]; exact hr0_le
          omega
        refine ⟨r0, by omega, hr0_le, ?_⟩
        by_contra hge
        have hmemS : r0 + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
        have := Finset.le_max' S (r0 + 1) hmemS; omega
      obtain ⟨r, hr, hcr1, hcr2⟩ := hex_r
      have hr_lt : r < c.length := Nat.lt_of_succ_lt hr
      let a := subVertOf p.1 p.2 (subBase H) w (c[r]'hr_lt)
      let b := subVertOf p.1 p.2 (subBase H) w (c[r + 1]'hr)
      have hab_adj : (subGraph M K).graph.adj.Adj a b :=
        ⟨p.1, p.2, hp.1, hp.2, r, hr, Or.inl ⟨rfl, rfl⟩⟩
      have hab_ne : a ≠ b := (subGraph M K).graph.adj.ne_of_adj hab_adj
      have hedge_in : ∀ {x₁ x₂ : ℕ} (hx12 : x₁ < x₂) (ha12 : (subGraph M K).graph.adj.Adj x₁ x₂),
          ({x₁, x₂} : Finset ℕ) = {a, b} → M_s.realization.adj.Adj x y := by
        intro x₁ x₂ hx12 ha12 hset
        obtain ⟨u', v', hu', haH', r', hr', hpair', _, _, _, _, hhits_e⟩ :=
          subWitness_edge_spec M hK_disj hK_sub hx12 ha12
        have hset2 : ({a, b} : Finset ℕ) =
            {subVertOf u' v' (subBase H) (M.varphi u' v' hu' haH') ((walkCutIdxs (M.varphi u' v' hu' haH') K)[r']'(Nat.lt_of_succ_lt hr')),
             subVertOf u' v' (subBase H) (M.varphi u' v' hu' haH') ((walkCutIdxs (M.varphi u' v' hu' haH') K)[r' + 1]'hr')} := by
          rw [← hset]
          rcases hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Finset.pair_comm _ _
        obtain ⟨hu_eq, hv_eq, hr_eq⟩ := subVert_edge_unique M hK_disj hp.1 hp.2 hu' haH' hr hr' hset2
        subst hu_eq; subst hv_eq; subst hr_eq
        exact ⟨(x₁, x₂), ⟨hx12, ha12⟩, hk_eq ▸ hhits_e k hk_lt hcr1 hcr2⟩
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · exact hedge_in hlt hab_adj rfl
      · exact hedge_in hgt hab_adj.symm (Finset.pair_comm _ _)

/-- Isolated vertices are unchanged under subdivision (`K` adds only degree-2 vertices). -/
public theorem subGraph_isolatedVerts_eq {H G : RootedGraph} (M : RootedTopoMinor H G)
    {K : Finset ℕ} (hK_disj : ∀ z ∈ K, z ∉ M.terminals)
    (hK_sub : ∀ z ∈ K, z ∈ M.realization.verts) :
    (subGraph M K).graph.isolatedVerts = H.graph.isolatedVerts := by
  classical
  ext v
  simp only [FinSimpleGraph.isolatedVerts, Finset.mem_filter]
  constructor
  · rintro ⟨hv, hiso⟩
    rcases Finset.mem_union.mp hv with hvH | hvK
    · refine ⟨hvH, fun w hw hadj => ?_⟩
      -- If `v` has neighbor `w` in `H`, `v` is adjacent in `subGraph M K` to the first/last cut point!
      have hne : v ≠ w := H.graph.adj.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let path := M.varphi v w hlt hadj
        have hne_phi : M.phi v ≠ M.phi w := fun h => hne (M.phi_inj _ hvH _ hw h)
        have hc2 : 2 ≤ (walkCutIdxs path K).length := walkCutIdxs_length_ge_two path K hne_phi
        have h0 := walkCutIdxs_getElem_zero path K hne_phi
        have hv_eq : subVertOf v w (subBase H) path ((walkCutIdxs path K)[0]'(by omega)) = v := by
          unfold subVertOf; rw [h0]; simp
        have hc2' : 0 + 1 < (walkCutIdxs (M.varphi v w hlt hadj) K).length := by exact Nat.lt_of_lt_of_le (by omega) hc2
        have hadj_sub : (subGraph M K).graph.adj.Adj v
            (subVertOf v w (subBase H) path ((walkCutIdxs path K)[1]'hc2')) :=
          ⟨v, w, hlt, hadj, 0, hc2', Or.inl ⟨hv_eq.symm, rfl⟩⟩
        exact hiso _ ((subGraph M K).graph.adj_verts _ _ hadj_sub).2 hadj_sub
      · let path := M.varphi w v hgt hadj.symm
        have hne_phi : M.phi w ≠ M.phi v := fun h => hne (M.phi_inj _ hw _ hvH h).symm
        have hc2 : 2 ≤ (walkCutIdxs path K).length := walkCutIdxs_length_ge_two path K hne_phi
        have hL := walkCutIdxs_getElem_last path K hne_phi
        have hpos : 0 < path.length := by
          have : 0 < (M.varphi w v hgt hadj.symm).length := by
            have hwalk_pos : ∀ {a b : ℕ} (q : G.graph.adj.Walk a b), a ≠ b → 0 < q.length := by
              intro a b q hne'; cases q with | nil => exact absurd rfl hne' | cons _ _ => simp
            exact hwalk_pos (M.varphi w v hgt hadj.symm) hne_phi
          exact this
        have hv_eq : subVertOf w v (subBase H) path
            ((walkCutIdxs path K)[(walkCutIdxs path K).length - 1]'(by omega)) = v := by
          unfold subVertOf; rw [hL, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have hidx_lt : (walkCutIdxs path K).length - 2 + 1 < (walkCutIdxs (M.varphi w v hgt hadj.symm) K).length := by
          change (walkCutIdxs path K).length - 2 + 1 < (walkCutIdxs path K).length; omega
        have hidx_eq : (walkCutIdxs path K).length - 2 + 1 = (walkCutIdxs path K).length - 1 := by omega
        have hv_eq2 : subVertOf w v (subBase H) path
            ((walkCutIdxs path K)[(walkCutIdxs path K).length - 2 + 1]'hidx_lt) = v := by
          have : (walkCutIdxs path K)[(walkCutIdxs path K).length - 2 + 1]'hidx_lt =
              (walkCutIdxs path K)[(walkCutIdxs path K).length - 1]'(by omega) := by congr 1
          rw [this]; exact hv_eq
        have hadj_sub : (subGraph M K).graph.adj.Adj v
            (subVertOf w v (subBase H) path ((walkCutIdxs path K)[(walkCutIdxs path K).length - 2]'(Nat.lt_of_succ_lt hidx_lt))) :=
          ⟨w, v, hgt, hadj.symm, (walkCutIdxs path K).length - 2, hidx_lt,
            Or.inr ⟨hv_eq2.symm, rfl⟩⟩
        exact hiso _ ((subGraph M K).graph.adj_verts _ _ hadj_sub).2 hadj_sub
    · exfalso
      obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hvK
      have hz_real := hK_sub z hzK
      rcases Finset.mem_union.mp hz_real with hzT | hzbi
      · exact hK_disj z hzK hzT
      · obtain ⟨p, _, hzp⟩ := Finset.mem_biUnion.mp hzbi
        split_ifs at hzp with hp
        · let path := M.varphi p.1 p.2 hp.1 hp.2
          obtain ⟨k, hk, heqz⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hzp)
          have hlen : path.support.length = path.length + 1 := SimpleGraph.Walk.length_support path
          have hk0 : k ≠ 0 := fun h => hK_disj z hzK (by
            have hz1 : z = M.phi p.1 := by rw [← heqz]; subst h; exact walk_support_zero path
            rw [hz1]; exact Finset.mem_image.mpr ⟨p.1, (H.graph.adj_verts _ _ hp.2).1, rfl⟩)
          have hkL : k ≠ path.length := fun h => hK_disj z hzK (by
            have hz2 : z = M.phi p.2 := by rw [← heqz]; subst h; exact walk_support_last path
            rw [hz2]; exact Finset.mem_image.mpr ⟨p.2, (H.graph.adj_verts _ _ hp.2).2, rfl⟩)
          have hk_le : k ≤ path.length := by have : k < path.support.length := hk; omega
          have hk_mem : k ∈ walkCutIdxs path K :=
            (mem_walkCutIdxs_iff path K k).mpr ⟨hk_le, Or.inr (Or.inr ⟨hk, heqz.symm ▸ hzK⟩)⟩
          obtain ⟨r, hr, hcr⟩ := List.mem_iff_getElem.mp hk_mem
          have hne_phi : M.phi p.1 ≠ M.phi p.2 := fun h => by
            have := M.phi_inj _ (H.graph.adj_verts _ _ hp.2).1 _ (H.graph.adj_verts _ _ hp.2).2 h; omega
          have hr_pos : 0 < r := by
            by_contra h0; have : r = 0 := by omega
            subst this; rw [walkCutIdxs_getElem_zero path K hne_phi] at hcr; exact hk0 hcr.symm
          have hsub_eq : subVertOf p.1 p.2 (subBase H) path ((walkCutIdxs path K)[r]'hr) = subBase H + z := by
            unfold subVertOf; rw [hcr, ite_eq_right_of_eq_false _ _ (eq_false hk0), ite_eq_right_of_eq_false _ _ (eq_false hkL), dite_eq_left_of_eq_true (eq_true hk), heqz]
          have hr' : r - 1 + 1 < (walkCutIdxs (M.varphi p.1 p.2 hp.1 hp.2) K).length := by
            change r - 1 + 1 < (walkCutIdxs path K).length; omega
          have hidx_eq : r - 1 + 1 = r := by omega
          have hsub_eq2 : subVertOf p.1 p.2 (subBase H) path ((walkCutIdxs path K)[r - 1 + 1]'hr') = subBase H + z := by
            have : (walkCutIdxs path K)[r - 1 + 1]'hr' = (walkCutIdxs path K)[r]'hr := by congr 1
            rw [this]; exact hsub_eq
          have hadj_sub : (subGraph M K).graph.adj.Adj (subBase H + z)
              (subVertOf p.1 p.2 (subBase H) path ((walkCutIdxs path K)[r - 1]'(Nat.lt_of_succ_lt hr'))) :=
            ⟨p.1, p.2, hp.1, hp.2, r - 1, hr',
              Or.inr ⟨hsub_eq2.symm, rfl⟩⟩
          exact hiso _ ((subGraph M K).graph.adj_verts _ _ hadj_sub).2 hadj_sub
        · simp at hzp
  · rintro ⟨hvH, hiso⟩
    refine ⟨Finset.mem_union_left _ hvH, fun w _ hadj => ?_⟩
    obtain ⟨u, v', hlt, haH, r, hr, hpair⟩ := hadj
    let path := M.varphi u v' hlt haH
    let c := walkCutIdxs path K
    have hr_lt : r < c.length := Nat.lt_of_succ_lt hr
    have hcheck : ∀ {j : ℕ} (hj : j < c.length),
        subVertOf u v' (subBase H) path (c[j]'hj) = v → False := by
      intro j hj heq
      unfold subVertOf at heq
      by_cases h0 : c[j]'hj = 0
      · simp only [h0, ↓reduceIte] at heq
        subst heq; exact hiso v' (H.graph.adj_verts _ _ haH).2 haH
      · simp only [h0, ↓reduceIte] at heq
        by_cases hL : c[j]'hj = path.length
        · simp only [hL, ↓reduceIte] at heq
          subst heq; exact hiso u (H.graph.adj_verts _ _ haH).1 haH.symm
        · simp only [hL, ↓reduceIte] at heq
          have hle := ((mem_walkCutIdxs_iff path K _).mp (List.getElem_mem hj)).1
          have hlt_s : c[j]'hj < path.support.length := by rw [SimpleGraph.Walk.length_support]; omega
          simp only [hlt_s, ↓reduceDIte] at heq
          exact subBase_add_not_mem _ (heq ▸ hvH)
    rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hcheck hr_lt h1.symm
    · exact hcheck hr h1.symm

/-- Edge count under subdivision: `|E(subGraph M K)| ≤ |E(H)| + |K|`. -/
public theorem subGraph_edgePairs_card_le {H G : RootedGraph} (M : RootedTopoMinor H G)
    {K : Finset ℕ} (_hK_disj : ∀ z ∈ K, z ∉ M.terminals) :
    (subGraph M K).graph.edgePairs.card ≤ H.graph.edgePairs.card + K.card := by
  classical
  let E_sub := (subGraph M K).graph.edgePairs
  have htag : ∀ p ∈ E_sub, ∃ t ∈ (H.graph.edgePairs.image Sum.inl) ∪ (K.image Sum.inr),
      ∃ (u v : ℕ) (hlt : u < v) (haH : H.graph.adj.Adj u v) (r : ℕ)
        (hr : r + 1 < (walkCutIdxs (M.varphi u v hlt haH) K).length),
        let w := M.varphi u v hlt haH
        let c := walkCutIdxs w K
        ((p.1 = subVertOf u v (subBase H) w (c[r]'(Nat.lt_of_succ_lt hr)) ∧
          p.2 = subVertOf u v (subBase H) w (c[r + 1]'hr)) ∨
         (p.1 = subVertOf u v (subBase H) w (c[r + 1]'hr) ∧
          p.2 = subVertOf u v (subBase H) w (c[r]'(Nat.lt_of_succ_lt hr)))) ∧
        ((r = 0 ∧ t = Sum.inl (u, v)) ∨
         (0 < r ∧ ∃ (hle : c[r]'(Nat.lt_of_succ_lt hr) ≤ w.length),
           t = Sum.inr (w.support[c[r]'(Nat.lt_of_succ_lt hr)]'(by rw [SimpleGraph.Walk.length_support]; omega)))) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    obtain ⟨u, v, hlt, haH, r, hr, hpair⟩ := hp'.2
    by_cases hr0 : r = 0
    · refine ⟨Sum.inl (u, v), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩),
        u, v, hlt, haH, r, hr, hpair, Or.inl ⟨hr0, rfl⟩⟩
      simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(H.graph.adj_verts u v haH).1, (H.graph.adj_verts u v haH).2⟩, hlt, haH⟩
    · let w := M.varphi u v hlt haH
      let c := walkCutIdxs w K
      have hr_lt : r < c.length := Nat.lt_of_succ_lt hr
      have hne_phi : M.phi u ≠ M.phi v := fun h => by
        have := M.phi_inj _ (H.graph.adj_verts _ _ haH).1 _ (H.graph.adj_verts _ _ haH).2 h; omega
      have hpw := List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w K)
      have hc0_lt : 0 < c.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hr_lt
      have h0 : c[0]'hc0_lt = 0 := walkCutIdxs_getElem_zero w K hne_phi
      have hlt0 : 0 < c[r]'hr_lt := by
        have hlt_r := hpw 0 r hc0_lt hr_lt (Nat.pos_of_ne_zero hr0)
        rw [h0] at hlt_r; exact hlt_r
      have hltL : c[r]'hr_lt < w.length := by
        have h1 : c[r]'hr_lt < c[r + 1]'hr := hpw r (r + 1) hr_lt hr (by omega)
        have h2 : c[r + 1]'hr ≤ w.length := ((mem_walkCutIdxs_iff w K _).mp (List.getElem_mem hr)).1
        exact Nat.lt_of_lt_of_le h1 h2
      have hmem := (mem_walkCutIdxs_iff w K (c[r]'hr_lt)).mp (List.getElem_mem hr_lt)
      rcases hmem.2 with hA | hB | ⟨hi, hK⟩
      · exact absurd hA (Nat.ne_of_gt hlt0)
      · exact absurd hB (Nat.ne_of_lt hltL)
      · exact ⟨Sum.inr (w.support[c[r]'hr_lt]'hi),
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hK, rfl⟩),
          u, v, hlt, haH, r, hr, hpair, Or.inr ⟨Nat.pos_of_ne_zero hr0, Nat.le_of_lt hltL, rfl⟩⟩
  let f : ℕ × ℕ → (ℕ × ℕ) ⊕ ℕ := fun p =>
    if h : p ∈ E_sub then (htag p h).choose else Sum.inl (0, 0)
  have hmaps : ∀ p ∈ E_sub, f p ∈ (H.graph.edgePairs.image Sum.inl) ∪ (K.image Sum.inr) := fun p hp => by
    dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hp)]; exact (htag p hp).choose_spec.1
  have hinj : Set.InjOn f E_sub := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp1 : p₁ ∈ E_sub := Finset.mem_coe.mp hp₁
    have hp2 : p₂ ∈ E_sub := Finset.mem_coe.mp hp₂
    dsimp only [f] at heq
    rw [dite_eq_left_of_eq_true (eq_true hp1), dite_eq_left_of_eq_true (eq_true hp2)] at heq
    obtain ⟨_, u₁, v₁, hlt₁, haH₁, r₁, hr₁, hpair₁, hcase₁⟩ := (htag p₁ hp1).choose_spec
    obtain ⟨_, u₂, v₂, hlt₂, haH₂, r₂, hr₂, hpair₂, hcase₂⟩ := (htag p₂ hp2).choose_spec
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have hfin : u₁ = u₂ ∧ v₁ = v₂ ∧ r₁ = r₂ := by
      rcases hcase₁ with ⟨hr1_0, ht1⟩ | ⟨hr1_pos, hle1, ht1⟩ <;>
        rcases hcase₂ with ⟨hr2_0, ht2⟩ | ⟨hr2_pos, hle2, ht2⟩
      · rw [ht1, ht2] at heq
        injection heq with hpair_eq
        rcases Prod.mk.inj hpair_eq with ⟨hu, hv⟩
        exact ⟨hu, hv, by omega⟩
      · rw [ht1, ht2] at heq; cases heq
      · rw [ht1, ht2] at heq; cases heq
      · rw [ht1, ht2] at heq
        injection heq with hw_eq
        let w₁ := M.varphi u₁ v₁ hlt₁ haH₁
        let w₂ := M.varphi u₂ v₂ hlt₂ haH₂
        have hpw1 := List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w₁ K)
        have hpw2 := List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w₂ K)
        have hne1 : M.phi u₁ ≠ M.phi v₁ := fun h => by
          have := M.phi_inj _ (H.graph.adj_verts _ _ haH₁).1 _ (H.graph.adj_verts _ _ haH₁).2 h; omega
        have hne2 : M.phi u₂ ≠ M.phi v₂ := fun h => by
          have := M.phi_inj _ (H.graph.adj_verts _ _ haH₂).1 _ (H.graph.adj_verts _ _ haH₂).2 h; omega
        have hr1_lt : r₁ < (walkCutIdxs w₁ K).length := Nat.lt_of_succ_lt hr₁
        have hr2_lt : r₂ < (walkCutIdxs w₂ K).length := Nat.lt_of_succ_lt hr₂
        have h1_pos : 0 < (walkCutIdxs w₁ K)[r₁]'hr1_lt := by
          have h0 := walkCutIdxs_getElem_zero w₁ K hne1
          have hlt := hpw1 0 r₁ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr1_lt) hr1_lt hr1_pos
          rw [h0] at hlt; exact hlt
        have h1_lt : (walkCutIdxs w₁ K)[r₁]'hr1_lt < w₁.length := by
          have h1 := hpw1 r₁ (r₁ + 1) hr1_lt hr₁ (by omega)
          have h2 := ((mem_walkCutIdxs_iff w₁ K _).mp (List.getElem_mem hr₁)).1
          exact Nat.lt_of_lt_of_le h1 h2
        have h2_pos : 0 < (walkCutIdxs w₂ K)[r₂]'hr2_lt := by
          have h0 := walkCutIdxs_getElem_zero w₂ K hne2
          have hlt := hpw2 0 r₂ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr2_lt) hr2_lt hr2_pos
          rw [h0] at hlt; exact hlt
        have h2_lt : (walkCutIdxs w₂ K)[r₂]'hr2_lt < w₂.length := by
          have h1 := hpw2 r₂ (r₂ + 1) hr2_lt hr₂ (by omega)
          have h2 := ((mem_walkCutIdxs_iff w₂ K _).mp (List.getElem_mem hr₂)).1
          exact Nat.lt_of_lt_of_le h1 h2
        have huv : (u₁, v₁) = (u₂, v₂) := by
          by_contra hne
          exact M.intern_disjoint u₁ v₁ hlt₁ haH₁ u₂ v₂ hlt₂ haH₂ hne _
            (mem_tail_dropLast_of_getElem_u w₁ h1_pos h1_lt)
            (hw_eq ▸ mem_tail_dropLast_of_getElem_u w₂ h2_pos h2_lt)
        rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
        have hceq := (List.Nodup.getElem_inj_iff (M.varphi_isPath u₁ v₁ hlt₁ haH₁).support_nodup).mp hw_eq
        have hr_eq := (List.Nodup.getElem_inj_iff (walkCutIdxs_nodup w₁ K)).mp hceq
        exact ⟨rfl, rfl, hr_eq⟩
    rcases hfin with ⟨rfl, rfl, rfl⟩
    rcases hpair₁ with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hpair₂ with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact Prod.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
    · have := h1.1; have := h2.1; omega
    · have := h1.1; have := h2.1; omega
    · exact Prod.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
  calc E_sub.card
      ≤ ((H.graph.edgePairs.image Sum.inl) ∪ (K.image Sum.inr)).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ (H.graph.edgePairs.image Sum.inl).card + (K.image Sum.inr).card := Finset.card_union_le _ _
    _ ≤ H.graph.edgePairs.card + K.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- Degree of every original vertex `v ∈ V(H)` does not increase under subdivision. -/
public theorem subGraph_deg_le {H G : RootedGraph} (M : RootedTopoMinor H G)
    {K : Finset ℕ} (_hK_disj : ∀ z ∈ K, z ∉ M.terminals) {v : ℕ} (hv : v ∈ H.graph.verts) :
    (subGraph M K).graph.deg v ≤ H.graph.deg v := by
  classical
  let nbrS := (subGraph M K).graph.verts.filter fun w => (subGraph M K).graph.adj.Adj v w
  let nbrH := H.graph.verts.filter fun w => H.graph.adj.Adj v w
  have hdeg_tag : ∀ w ∈ nbrS, ∃ z ∈ nbrH,
      (∃ (hlt : v < z) (haH : H.graph.adj.Adj v z),
        w = subVertOf v z (subBase H) (M.varphi v z hlt haH)
          ((walkCutIdxs (M.varphi v z hlt haH) K)[1]'(by
            have hne : M.phi v ≠ M.phi z := fun h => by
              have := M.phi_inj _ hv _ (H.graph.adj_verts _ _ haH).2 h; omega
            have := walkCutIdxs_length_ge_two (M.varphi v z hlt haH) K hne; omega))) ∨
      (∃ (hlt : z < v) (haH : H.graph.adj.Adj z v),
        w = subVertOf z v (subBase H) (M.varphi z v hlt haH)
          ((walkCutIdxs (M.varphi z v hlt haH) K)[(walkCutIdxs (M.varphi z v hlt haH) K).length - 2]'(by
            have hne : M.phi z ≠ M.phi v := fun h => by
              have := M.phi_inj _ (H.graph.adj_verts _ _ haH).1 _ hv h; omega
            have := walkCutIdxs_length_ge_two (M.varphi z v hlt haH) K hne; omega))) := by
    intro w hw
    obtain ⟨u, v', hlt, haH, r, hr, hpair⟩ := (Finset.mem_filter.mp hw).2
    let path := M.varphi u v' hlt haH
    let c := walkCutIdxs path K
    have hr_lt : r < c.length := Nat.lt_of_succ_lt hr
    have hne_phi : M.phi u ≠ M.phi v' := fun h => by
      have := M.phi_inj _ (H.graph.adj_verts _ _ haH).1 _ (H.graph.adj_verts _ _ haH).2 h; omega
    have hc2 : 2 ≤ c.length := walkCutIdxs_length_ge_two path K hne_phi
    have hpw := List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise path K)
    have h0 := walkCutIdxs_getElem_zero path K hne_phi
    have hL := walkCutIdxs_getElem_last path K hne_phi
    have hchk : ∀ {j : ℕ} (hj : j < c.length),
        v = subVertOf u v' (subBase H) path (c[j]'hj) → (j = 0 ∧ v = u) ∨ (j = c.length - 1 ∧ v = v') := by
      intro j hj heq'
      have hc_len : (walkCutIdxs path K).length = c.length := rfl
      unfold subVertOf at heq'
      by_cases hc0 : c[j]'hj = 0
      · simp only [hc0, ↓reduceIte] at heq'
        left; refine ⟨?_, heq'⟩
        by_contra hj0
        have hlt_j : c[0]'(by omega) < c[j]'hj := hpw 0 j (by omega) hj (Nat.pos_of_ne_zero hj0)
        rw [h0, hc0] at hlt_j; exact Nat.not_lt_zero 0 hlt_j
      · simp only [hc0, ↓reduceIte] at heq'
        by_cases hcL : c[j]'hj = path.length
        · simp only [hcL, ↓reduceIte] at heq'
          right; refine ⟨?_, heq'⟩
          by_contra hjL
          have hj_lt : j < c.length - 1 := by have : j < c.length := hj; omega
          have hlt_j : c[j]'hj < c[c.length - 1]'(by omega) := hpw j (c.length - 1) hj (by omega) hj_lt
          rw [hcL, hL] at hlt_j; exact Nat.lt_irrefl _ hlt_j
        · simp only [hcL, ↓reduceIte] at heq'
          have hle : c[j]'hj ≤ path.length := ((mem_walkCutIdxs_iff path K _).mp (List.getElem_mem hj)).1
          have hlt_s : c[j]'hj < path.support.length := by rw [SimpleGraph.Walk.length_support]; omega
          simp only [hlt_s, ↓reduceDIte] at heq'
          exact absurd (heq' ▸ hv) (subBase_add_not_mem _)
    rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rcases hchk hr_lt hA with ⟨hr0, rfl⟩ | ⟨hrL, _⟩
      · refine ⟨v', Finset.mem_filter.mpr ⟨(H.graph.adj_verts _ _ haH).2, haH⟩,
          Or.inl ⟨hlt, haH, ?_⟩⟩
        subst hr0; exact hB
      · have hr' : r + 1 < c.length := hr; omega
    · rcases hchk hr hA with ⟨hr0, _⟩ | ⟨hrL, rfl⟩
      · omega
      · refine ⟨u, Finset.mem_filter.mpr ⟨(H.graph.adj_verts _ _ haH).1, haH.symm⟩,
          Or.inr ⟨hlt, haH, ?_⟩⟩
        have hr_eq : r = c.length - 2 := by omega
        simpa only [hr_eq] using hB
  let g : ℕ → ℕ := fun w => if h : w ∈ nbrS then (hdeg_tag w h).choose else 0
  have hmaps : ∀ w ∈ nbrS, g w ∈ nbrH := fun w hw => by
    dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hw)]; exact (hdeg_tag w hw).choose_spec.1
  have hinj : Set.InjOn g nbrS := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : w₁ ∈ nbrS := Finset.mem_coe.mp hw₁
    have h2 : w₂ ∈ nbrS := Finset.mem_coe.mp hw₂
    dsimp only [g] at heq
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
    obtain ⟨_, hcase1⟩ := (hdeg_tag w₁ h1).choose_spec
    obtain ⟨_, hcase2⟩ := (hdeg_tag w₂ h2).choose_spec
    rw [heq] at hcase1
    rcases hcase1 with ⟨hlt1, ha1, hw1e⟩ | ⟨hlt1, ha1, hw1e⟩ <;>
      rcases hcase2 with ⟨hlt2, ha2, hw2e⟩ | ⟨hlt2, ha2, hw2e⟩
    · exact hw1e.trans hw2e.symm
    · omega
    · omega
    · exact hw1e.trans hw2e.symm
  exact Finset.card_le_card_of_injOn g hmaps hinj

/-- Helper: concatenate a witness `N : RootedTopoMinor (subGraph M K) G'` along a chain of
consecutive cut vertices `c[i] - c[i+1] - ... - c[len-1]`. -/
private noncomputable def chainWalk {H G G' : RootedGraph} (M : RootedTopoMinor H G)
    (K : Finset ℕ) (N : RootedTopoMinor (subGraph M K) G')
    {u v : ℕ} (hlt : u < v) (haH : H.graph.adj.Adj u v) :
    ∀ (r : ℕ) (hr : r < (walkCutIdxs (M.varphi u v hlt haH) K).length),
      G'.graph.adj.Walk
        (N.phi (subVertOf u v (subBase H) (M.varphi u v hlt haH)
          ((walkCutIdxs (M.varphi u v hlt haH) K)[r]'hr)))
        (N.phi (subVertOf u v (subBase H) (M.varphi u v hlt haH)
          ((walkCutIdxs (M.varphi u v hlt haH) K)[(walkCutIdxs (M.varphi u v hlt haH) K).length - 1]'(by omega))))
  | r, hr =>
    let w := M.varphi u v hlt haH
    let c := walkCutIdxs w K
    if hlast : r = c.length - 1 then
      SimpleGraph.Walk.copy .nil rfl (by congr 3)
    else
      have hr1 : r + 1 < c.length := by have : r < c.length := hr; omega
      let a := subVertOf u v (subBase H) w (c[r]'hr)
      let b := subVertOf u v (subBase H) w (c[r + 1]'hr1)
      have hab_adj : (subGraph M K).graph.adj.Adj a b :=
        ⟨u, v, hlt, haH, r, hr1, Or.inl ⟨rfl, rfl⟩⟩
      have hab_ne : a ≠ b := (subGraph M K).graph.adj.ne_of_adj hab_adj
      let step : G'.graph.adj.Walk (N.phi a) (N.phi b) :=
        if h : a < b then N.varphi a b h hab_adj
        else (N.varphi b a (by omega) hab_adj.symm).reverse
      step.append (chainWalk M K N hlt haH (r + 1) hr1)
termination_by r => (walkCutIdxs (M.varphi u v hlt haH) K).length - r

private theorem chainWalk_props {H G G' : RootedGraph} (M : RootedTopoMinor H G)
    {K : Finset ℕ} (hK_disj : ∀ z ∈ K, z ∉ M.terminals)
    (N : RootedTopoMinor (subGraph M K) G')
    {u v : ℕ} (hlt : u < v) (haH : H.graph.adj.Adj u v) :
    ∀ (d : ℕ) (r : ℕ) (hr : r < (walkCutIdxs (M.varphi u v hlt haH) K).length),
      (walkCutIdxs (M.varphi u v hlt haH) K).length - 1 - r = d →
      let w := M.varphi u v hlt haH
      let c := walkCutIdxs w K
      let P := chainWalk M K N hlt haH r hr
      P.IsPath ∧
      (∀ x ∈ P.support,
        (∃ (j : ℕ) (hj : j < c.length), r ≤ j ∧ x = N.phi (subVertOf u v (subBase H) w (c[j]'hj))) ∨
        (∃ (j : ℕ) (hj : j + 1 < c.length), r ≤ j ∧
          let a := subVertOf u v (subBase H) w (c[j]'(Nat.lt_of_succ_lt hj))
          let b := subVertOf u v (subBase H) w (c[j + 1]'hj)
          (∃ (hab : a < b) (hadj : (subGraph M K).graph.adj.Adj a b),
            x ∈ (N.varphi a b hab hadj).support.tail.dropLast) ∨
          (∃ (hba : b < a) (hadj : (subGraph M K).graph.adj.Adj b a),
            x ∈ (N.varphi b a hba hadj).support.tail.dropLast))) ∧
      (∀ e ∈ P.edges, ∃ x y, e = s(x, y) ∧ N.realization.adj.Adj x y) := by
  intro d
  induction d with
  | zero =>
    intro r hr hd
    let w := M.varphi u v hlt haH
    let c := walkCutIdxs w K
    have hr' : r < c.length := hr
    have hd' : c.length - 1 - r = 0 := hd
    have hlast : r = c.length - 1 := by omega
    have hP : chainWalk M K N hlt haH r hr = SimpleGraph.Walk.copy .nil rfl (by congr 3) := by
      rw [chainWalk]; exact dite_eq_left_of_eq_true (eq_true hlast)
    rw [hP]
    refine ⟨SimpleGraph.Walk.IsPath.mk' (by simp), fun x hx => ?_, fun e he => by simp at he⟩
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact Or.inl ⟨r, hr, le_rfl, hx⟩
  | succ d ih =>
    intro r hr hd
    let w := M.varphi u v hlt haH
    let c := walkCutIdxs w K
    have hr' : r < c.length := hr
    have hd' : c.length - 1 - r = d + 1 := hd
    have hnot : r ≠ c.length - 1 := by omega
    have hr1 : r + 1 < c.length := by omega
    let a := subVertOf u v (subBase H) w (c[r]'hr)
    let b := subVertOf u v (subBase H) w (c[r + 1]'hr1)
    have hab_adj : (subGraph M K).graph.adj.Adj a b :=
      ⟨u, v, hlt, haH, r, hr1, Or.inl ⟨rfl, rfl⟩⟩
    have hab_ne : a ≠ b := (subGraph M K).graph.adj.ne_of_adj hab_adj
    let step : G'.graph.adj.Walk (N.phi a) (N.phi b) :=
      if h : a < b then N.varphi a b h hab_adj
      else (N.varphi b a (by omega) hab_adj.symm).reverse
    have hP_eq : chainWalk M K N hlt haH r hr = step.append (chainWalk M K N hlt haH (r + 1) hr1) := by
      rw [chainWalk]; exact dite_eq_right_of_eq_false (eq_false hnot)
    obtain ⟨hrest_path, hrest_supp, hrest_edges⟩ := ih (r + 1) hr1 (by omega)
    have hstep_path : step.IsPath := by
      dsimp only [step]; split_ifs with h
      · exact N.varphi_isPath a b h hab_adj
      · exact (N.varphi_isPath b a (by omega) hab_adj.symm).reverse
    have hstep_int : ∀ x ∈ step.support.tail.dropLast,
        (∃ (hab : a < b) (hadj : (subGraph M K).graph.adj.Adj a b),
          x ∈ (N.varphi a b hab hadj).support.tail.dropLast) ∨
        (∃ (hba : b < a) (hadj : (subGraph M K).graph.adj.Adj b a),
          x ∈ (N.varphi b a hba hadj).support.tail.dropLast) := by
      intro x hx
      dsimp only [step] at hx
      split_ifs at hx with h
      · exact Or.inl ⟨h, hab_adj, hx⟩
      · right
        refine ⟨by omega, hab_adj.symm, ?_⟩
        have hrev_eq : ∀ (l : List ℕ), l.reverse.tail.dropLast = l.tail.dropLast.reverse := by
          intro l
          refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
          · simp
          · simp only [List.getElem_dropLast, List.getElem_tail, List.getElem_reverse,
              List.length_dropLast, List.length_tail, List.length_reverse] at hi1 hi2 ⊢
            congr 1; omega
        rw [SimpleGraph.Walk.support_reverse, hrev_eq, List.mem_reverse] at hx
        exact hx
    have hstep_edges : ∀ e ∈ step.edges, ∃ x y, e = s(x, y) ∧ N.realization.adj.Adj x y := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        refine ⟨x, y, rfl, ?_⟩
        dsimp only [step] at he
        split_ifs at he with h
        · exact ⟨(a, b), ⟨h, hab_adj⟩, he⟩
        · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
          exact ⟨(b, a), ⟨by omega, hab_adj.symm⟩, he⟩
    have hsubV_mem : ∀ {j : ℕ} (hj : j < c.length),
        subVertOf u v (subBase H) w (c[j]'hj) ∈ (subGraph M K).graph.verts := by
      intro j hj
      by_cases h0 : j = 0
      · have hne_phi : M.phi u ≠ M.phi v := fun h => by
          have := M.phi_inj _ (H.graph.adj_verts _ _ haH).1 _ (H.graph.adj_verts _ _ haH).2 h; omega
        have heq0 : c[j]'hj = 0 := by subst h0; exact walkCutIdxs_getElem_zero w K hne_phi
        unfold subVertOf; rw [ite_eq_left_iff.mpr (fun h => absurd heq0 h)]
        exact Finset.mem_union_left _ (H.graph.adj_verts u v haH).1
      · have hj' : j - 1 + 1 < c.length := by omega
        have hj_eq : j - 1 + 1 = j := by omega
        have hsub_eq_j : c[j - 1 + 1]'hj' = c[j]'hj := by congr 1
        have hadj' : (subGraph M K).graph.adj.Adj
            (subVertOf u v (subBase H) w (c[j - 1]'(Nat.lt_of_succ_lt hj')))
            (subVertOf u v (subBase H) w (c[j]'hj)) :=
          ⟨u, v, hlt, haH, j - 1, hj', Or.inl ⟨rfl, congrArg (subVertOf u v (subBase H) w) hsub_eq_j.symm⟩⟩
        exact ((subGraph M K).graph.adj_verts _ _ hadj').2
    have hsubV_inj : ∀ {j₁ j₂ : ℕ} (hj1 : j₁ < c.length) (hj2 : j₂ < c.length),
        subVertOf u v (subBase H) w (c[j₁]'hj1) = subVertOf u v (subBase H) w (c[j₂]'hj2) →
        j₁ = j₂ := by
      intro j₁ j₂ hj1 hj2 heqv
      have hp1 := subPhi_subVertOf M hlt haH K hj1
      have hp2 := subPhi_subVertOf M hlt haH K hj2
      have hweq : w.support[c[j₁]'hj1]'(by
          have := ((mem_walkCutIdxs_iff w K _).mp (List.getElem_mem hj1)).1
          rw [SimpleGraph.Walk.length_support]; omega) =
          w.support[c[j₂]'hj2]'(by
          have := ((mem_walkCutIdxs_iff w K _).mp (List.getElem_mem hj2)).1
          rw [SimpleGraph.Walk.length_support]; omega) := by
        rw [← hp1, ← hp2, heqv]
      have hceq := (List.Nodup.getElem_inj_iff (M.varphi_isPath u v hlt haH).support_nodup).mp hweq
      exact (List.Nodup.getElem_inj_iff (walkCutIdxs_nodup w K)).mp hceq
    have hinter : ∀ x, x ∈ step.support → x ∈ (chainWalk M K N hlt haH (r + 1) hr1).support →
        x = N.phi b := by
      intro x hx1 hx2
      by_cases hxb : x = N.phi b
      · exact hxb
      · exfalso
        by_cases hxa : x = N.phi a
        · subst hxa
          rcases hrest_supp (N.phi a) hx2 with ⟨j, hj, hrj, hphi_eq⟩ | ⟨j, hj, hrj, hcase⟩
          · have heqv := N.phi_inj _ (hsubV_mem hr) _ (hsubV_mem hj) hphi_eq
            have := hsubV_inj hr hj heqv; omega
          · rcases hcase with ⟨h1, h2, hint⟩ | ⟨h1, h2, hint⟩
            · exact N.intern_avoid_branch _ _ h1 h2 a (hsubV_mem hr) hint
            · exact N.intern_avoid_branch _ _ h1 h2 a (hsubV_mem hr) hint
        · have hx1_i := mem_intern_of_mem_support step hstep_path hx1 hxa hxb
          rcases hrest_supp x hx2 with ⟨j, hj, _, rfl⟩ | ⟨j, hj, hrj, hcase2⟩
          · rcases hstep_int _ hx1_i with ⟨h1, h2, hi1⟩ | ⟨h1, h2, hi1⟩
            · exact N.intern_avoid_branch _ _ h1 h2 _ (hsubV_mem hj) hi1
            · exact N.intern_avoid_branch _ _ h1 h2 _ (hsubV_mem hj) hi1
          · have hpair_ne : ∀ (p₁ p₂ : ℕ × ℕ),
                ({p₁.1, p₁.2} : Finset ℕ) = {a, b} →
                ({p₂.1, p₂.2} : Finset ℕ) =
                  {subVertOf u v (subBase H) w (c[j]'(Nat.lt_of_succ_lt hj)),
                   subVertOf u v (subBase H) w (c[j + 1]'hj)} →
                p₁ ≠ p₂ := by
              intro p₁ p₂ hs1 hs2 heqp
              subst heqp
              have hfin := subVert_edge_unique M hK_disj hlt haH hlt haH hr1 hj (hs1.symm.trans hs2)
              omega
            rcases hstep_int x hx1_i with ⟨h1, ha1, hi1⟩ | ⟨h1, ha1, hi1⟩ <;>
              rcases hcase2 with ⟨h2, ha2, hi2⟩ | ⟨h2, ha2, hi2⟩
            · exact N.intern_disjoint _ _ h1 ha1 _ _ h2 ha2 (hpair_ne _ _ rfl rfl) x hi1 hi2
            · exact N.intern_disjoint _ _ h1 ha1 _ _ h2 ha2 (hpair_ne _ _ rfl (Finset.pair_comm _ _)) x hi1 hi2
            · exact N.intern_disjoint _ _ h1 ha1 _ _ h2 ha2 (hpair_ne _ _ (Finset.pair_comm _ _) rfl) x hi1 hi2
            · exact N.intern_disjoint _ _ h1 ha1 _ _ h2 ha2 (hpair_ne _ _ (Finset.pair_comm _ _) (Finset.pair_comm _ _)) x hi1 hi2
    rw [hP_eq]
    refine ⟨isPath_append_of_inter_eq step _ hstep_path hrest_path hinter, ?_, ?_⟩
    · intro x hx
      rcases (SimpleGraph.Walk.mem_support_append_iff step _).mp hx with hx1 | hx2
      · by_cases hxa : x = N.phi a
        · exact Or.inl ⟨r, hr, le_rfl, hxa⟩
        · by_cases hxb : x = N.phi b
          · exact Or.inl ⟨r + 1, hr1, by omega, hxb⟩
          · exact Or.inr ⟨r, hr1, le_rfl, hstep_int x (mem_intern_of_mem_support step hstep_path hx1 hxa hxb)⟩
      · rcases hrest_supp x hx2 with ⟨j, hj, hrj, heq⟩ | ⟨j, hj, hrj, hcase⟩
        · exact Or.inl ⟨j, hj, by omega, heq⟩
        · exact Or.inr ⟨j, hj, by omega, hcase⟩
    · intro e he
      rw [SimpleGraph.Walk.edges_append, List.mem_append] at he
      rcases he with h1 | h2
      · exact hstep_edges e h1
      · exact hrest_edges e h2

/-- Contracting any witness `N : RootedTopoMinor (subGraph M K) G'` of a subdivided graph back into
a witness `RootedTopoMinor H G'` preserving `phi` on `V(H)` and `realization ≤ N.realization`. -/
public noncomputable def contractSubdivided {H G G' : RootedGraph} (M : RootedTopoMinor H G)
    {K : Finset ℕ} (hK_disj : ∀ z ∈ K, z ∉ M.terminals)
    (N : RootedTopoMinor (subGraph M K) G') :
    RootedTopoMinor H G' := by
  classical
  have hne_phi : ∀ {u v : ℕ} (hlt : u < v) (haH : H.graph.adj.Adj u v), M.phi u ≠ M.phi v := by
    intro u v hlt haH h
    have := M.phi_inj _ (H.graph.adj_verts _ _ haH).1 _ (H.graph.adj_verts _ _ haH).2 h; omega
  have hstart : ∀ {u v : ℕ} (hlt : u < v) (haH : H.graph.adj.Adj u v),
      subVertOf u v (subBase H) (M.varphi u v hlt haH)
        ((walkCutIdxs (M.varphi u v hlt haH) K)[0]'(by
          have := walkCutIdxs_length_ge_two (M.varphi u v hlt haH) K (hne_phi hlt haH); omega)) = u := by
    intro u v hlt haH
    unfold subVertOf; rw [walkCutIdxs_getElem_zero _ K (hne_phi hlt haH)]; simp
  have hend : ∀ {u v : ℕ} (hlt : u < v) (haH : H.graph.adj.Adj u v),
      subVertOf u v (subBase H) (M.varphi u v hlt haH)
        ((walkCutIdxs (M.varphi u v hlt haH) K)[(walkCutIdxs (M.varphi u v hlt haH) K).length - 1]'(by
          have := walkCutIdxs_length_ge_two (M.varphi u v hlt haH) K (hne_phi hlt haH); omega)) = v := by
    intro u v hlt haH
    have hpos : 0 < (M.varphi u v hlt haH).length := by
      have hwp : ∀ {a b : ℕ} (q : G.graph.adj.Walk a b), a ≠ b → 0 < q.length := by
        intro a b q h'; cases q with | nil => exact absurd rfl h' | cons _ _ => simp
      exact hwp (M.varphi u v hlt haH) (hne_phi hlt haH)
    unfold subVertOf
    rw [walkCutIdxs_getElem_last _ K (hne_phi hlt haH)]
    simp [Nat.ne_of_gt hpos]
  let mkWalk (u v : ℕ) (hlt : u < v) (haH : H.graph.adj.Adj u v) :
      G'.graph.adj.Walk (N.phi u) (N.phi v) :=
    (chainWalk M K N hlt haH 0 (by
      have := walkCutIdxs_length_ge_two (M.varphi u v hlt haH) K (hne_phi hlt haH); omega)).copy
      (congrArg N.phi (hstart hlt haH)) (congrArg N.phi (hend hlt haH))
  have hmk_path : ∀ u v (hlt : u < v) (haH : H.graph.adj.Adj u v), (mkWalk u v hlt haH).IsPath := by
    intro u v hlt haH
    have hr0 : 0 < (walkCutIdxs (M.varphi u v hlt haH) K).length := by
      have := walkCutIdxs_length_ge_two (M.varphi u v hlt haH) K (hne_phi hlt haH); omega
    have hp := (chainWalk_props M hK_disj N hlt haH _ 0 hr0 rfl).1
    exact SimpleGraph.Walk.IsPath.mk' (by
      simp only [mkWalk, SimpleGraph.Walk.support_copy]; exact hp.support_nodup)
  -- Helper: any internal vertex of `mkWalk u v` is either `N.phi (base + z)` with `z` strictly
  -- internal on `M.varphi u v`, or strictly internal on some `N.varphi` of a sub-edge of `(u, v)`.
  have hmk_int : ∀ u v (hlt : u < v) (haH : H.graph.adj.Adj u v) (x : ℕ),
      x ∈ (mkWalk u v hlt haH).support.tail.dropLast →
      (∃ (j : ℕ) (hj : j < (walkCutIdxs (M.varphi u v hlt haH) K).length),
        0 < j ∧ j < (walkCutIdxs (M.varphi u v hlt haH) K).length - 1 ∧
        x = N.phi (subVertOf u v (subBase H) (M.varphi u v hlt haH)
          ((walkCutIdxs (M.varphi u v hlt haH) K)[j]'hj))) ∨
      (∃ (j : ℕ) (hj : j + 1 < (walkCutIdxs (M.varphi u v hlt haH) K).length),
        let a := subVertOf u v (subBase H) (M.varphi u v hlt haH)
          ((walkCutIdxs (M.varphi u v hlt haH) K)[j]'(by omega))
        let b := subVertOf u v (subBase H) (M.varphi u v hlt haH)
          ((walkCutIdxs (M.varphi u v hlt haH) K)[j + 1]'hj)
        (∃ (hab : a < b) (hadj : (subGraph M K).graph.adj.Adj a b),
          x ∈ (N.varphi a b hab hadj).support.tail.dropLast) ∨
        (∃ (hba : b < a) (hadj : (subGraph M K).graph.adj.Adj b a),
          x ∈ (N.varphi b a hba hadj).support.tail.dropLast)) := by
    intro u v hlt haH x hx
    have hr0 : 0 < (walkCutIdxs (M.varphi u v hlt haH) K).length := by
      have := walkCutIdxs_length_ge_two (M.varphi u v hlt haH) K (hne_phi hlt haH); omega
    have hx_ne := walk_mem_tail_dropLast_ne (mkWalk u v hlt haH) (hmk_path u v hlt haH) hx
    have hx_supp : x ∈ (chainWalk M K N hlt haH 0 hr0).support := by
      have := List.tail_subset _ (List.dropLast_subset _ hx)
      simpa only [mkWalk, SimpleGraph.Walk.support_copy] using this
    rcases (chainWalk_props M hK_disj N hlt haH _ 0 hr0 rfl).2.1 x hx_supp with
      ⟨j, hj, _, heq⟩ | ⟨j, hj, _, hcase⟩
    · left
      have hj0 : 0 < j := by
        by_contra h0; have : j = 0 := by omega
        subst this; exact hx_ne.1 (heq.trans (congrArg N.phi (hstart hlt haH)))
      have hjL : j < (walkCutIdxs (M.varphi u v hlt haH) K).length - 1 := by
        by_contra hL; have : j = (walkCutIdxs (M.varphi u v hlt haH) K).length - 1 := by omega
        subst this; exact hx_ne.2 (heq.trans (congrArg N.phi (hend hlt haH)))
      exact ⟨j, hj, hj0, hjL, heq⟩
    · exact Or.inr ⟨j, hj, hcase⟩
  have hmid_in_K : ∀ {u v : ℕ} (hlt : u < v) (haH : H.graph.adj.Adj u v)
      {j : ℕ} (hj : j < (walkCutIdxs (M.varphi u v hlt haH) K).length),
      0 < j → j < (walkCutIdxs (M.varphi u v hlt haH) K).length - 1 →
      let w := M.varphi u v hlt haH
      let idx := (walkCutIdxs w K)[j]'hj
      have hle : idx ≤ w.length := ((mem_walkCutIdxs_iff w K idx).mp (List.getElem_mem hj)).1
      subVertOf u v (subBase H) w idx = subBase H + w.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
      w.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ w.support.tail.dropLast ∧
      subVertOf u v (subBase H) w idx ∈ (subGraph M K).graph.verts := by
    intro u v hlt haH j hj hj0 hjL
    let w := M.varphi u v hlt haH
    let c := walkCutIdxs w K
    have hj' : j < c.length := hj
    have hjL' : j < c.length - 1 := hjL
    have hpw := List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w K)
    have h0 := walkCutIdxs_getElem_zero w K (hne_phi hlt haH)
    have hL := walkCutIdxs_getElem_last w K (hne_phi hlt haH)
    have hgt0 : 0 < c[j]'hj' := by
      have h0lt : 0 < c.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hj'
      have hlt := hpw 0 j h0lt hj' hj0
      rw [h0] at hlt; exact hlt
    have hltL : c[j]'hj' < w.length := by
      have hLlt : c.length - 1 < c.length := by omega
      have hlt := hpw j (c.length - 1) hj' hLlt hjL'
      rw [hL] at hlt; exact hlt
    have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
    have hsub_eq : subVertOf u v (subBase H) w (c[j]'hj') = subBase H + w.support[c[j]'hj']'(by omega) := by
      unfold subVertOf
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_gt hgt0)),
          ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt hltL)),
          dite_eq_left_of_eq_true (eq_true (show c[j]'hj' < w.support.length by omega))]
    have hmem_v : subVertOf u v (subBase H) w (c[j]'hj') ∈ (subGraph M K).graph.verts := by
      have hj1 : j - 1 + 1 < c.length := by omega
      have hj_eq : j - 1 + 1 = j := by omega
      have hsub_eq_j : c[j - 1 + 1]'hj1 = c[j]'hj' := by congr 1
      have hadj' : (subGraph M K).graph.adj.Adj
          (subVertOf u v (subBase H) w (c[j - 1]'(Nat.lt_of_succ_lt hj1)))
          (subVertOf u v (subBase H) w (c[j]'hj')) :=
        ⟨u, v, hlt, haH, j - 1, hj1, Or.inl ⟨rfl, congrArg (subVertOf u v (subBase H) w) hsub_eq_j.symm⟩⟩
      exact ((subGraph M K).graph.adj_verts _ _ hadj').2
    exact ⟨hsub_eq, mem_tail_dropLast_of_getElem_u w hgt0 hltL, hmem_v⟩
  refine
    { phi := N.phi
      phi_maps := fun h hh => N.phi_maps h (Finset.mem_union_left _ hh)
      phi_inj := fun h₁ h1 h₂ h2 => N.phi_inj h₁ (Finset.mem_union_left _ h1) h₂ (Finset.mem_union_left _ h2)
      phi_roots := fun h hh => N.phi_roots h hh
      varphi := mkWalk
      varphi_isPath := hmk_path
      intern_avoid_branch := fun u v hlt haH h hh hx => by
        rcases hmk_int u v hlt haH _ hx with ⟨j, hj, hj0, hjL, heq⟩ | ⟨j, hj, hcase⟩
        · obtain ⟨hsub_eq, _, hmem_v⟩ := hmid_in_K hlt haH hj hj0 hjL
          have hveq := N.phi_inj h (Finset.mem_union_left _ hh) _ hmem_v heq
          exact subBase_add_not_mem _ (hsub_eq ▸ hveq ▸ hh)
        · rcases hcase with ⟨h1, h2, hi⟩ | ⟨h1, h2, hi⟩
          · exact N.intern_avoid_branch _ _ h1 h2 h (Finset.mem_union_left _ hh) hi
          · exact N.intern_avoid_branch _ _ h1 h2 h (Finset.mem_union_left _ hh) hi
      intern_disjoint := fun u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x hx1 hx2 => by
        rcases hmk_int u₁ v₁ h1 ha1 x hx1 with ⟨j₁, hj1, h10, h1L, heq1⟩ | ⟨j₁, hj1, hc1⟩ <;>
          rcases hmk_int u₂ v₂ h2 ha2 x hx2 with ⟨j₂, hj2, h20, h2L, heq2⟩ | ⟨j₂, hj2, hc2⟩
        · obtain ⟨hs1, hi1, hv1⟩ := hmid_in_K h1 ha1 hj1 h10 h1L
          obtain ⟨hs2, hi2, hv2⟩ := hmid_in_K h2 ha2 hj2 h20 h2L
          have hveq := N.phi_inj _ hv1 _ hv2 (heq1.symm.trans heq2)
          rw [hs1, hs2] at hveq
          have hz_eq : (M.varphi u₁ v₁ h1 ha1).support[(walkCutIdxs (M.varphi u₁ v₁ h1 ha1) K)[j₁]'hj1]'(by
              have := ((mem_walkCutIdxs_iff _ K _).mp (List.getElem_mem hj1)).1
              rw [SimpleGraph.Walk.length_support]; omega) =
              (M.varphi u₂ v₂ h2 ha2).support[(walkCutIdxs (M.varphi u₂ v₂ h2 ha2) K)[j₂]'hj2]'(by
              have := ((mem_walkCutIdxs_iff _ K _).mp (List.getElem_mem hj2)).1
              rw [SimpleGraph.Walk.length_support]; omega) := by omega
          exact M.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne _ hi1 (hz_eq ▸ hi2)
        · obtain ⟨_, _, hv1⟩ := hmid_in_K h1 ha1 hj1 h10 h1L
          subst heq1
          rcases hc2 with ⟨h2', ha2', hi2⟩ | ⟨h2', ha2', hi2⟩
          · exact N.intern_avoid_branch _ _ h2' ha2' _ hv1 hi2
          · exact N.intern_avoid_branch _ _ h2' ha2' _ hv1 hi2
        · obtain ⟨_, _, hv2⟩ := hmid_in_K h2 ha2 hj2 h20 h2L
          subst heq2
          rcases hc1 with ⟨h1', ha1', hi1⟩ | ⟨h1', ha1', hi1⟩
          · exact N.intern_avoid_branch _ _ h1' ha1' _ hv2 hi1
          · exact N.intern_avoid_branch _ _ h1' ha1' _ hv2 hi1
        · have hp_ne : ∀ (p₁ p₂ : ℕ × ℕ),
              ({p₁.1, p₁.2} : Finset ℕ) =
                {subVertOf u₁ v₁ (subBase H) (M.varphi u₁ v₁ h1 ha1) ((walkCutIdxs (M.varphi u₁ v₁ h1 ha1) K)[j₁]'(by omega)),
                 subVertOf u₁ v₁ (subBase H) (M.varphi u₁ v₁ h1 ha1) ((walkCutIdxs (M.varphi u₁ v₁ h1 ha1) K)[j₁ + 1]'hj1)} →
              ({p₂.1, p₂.2} : Finset ℕ) =
                {subVertOf u₂ v₂ (subBase H) (M.varphi u₂ v₂ h2 ha2) ((walkCutIdxs (M.varphi u₂ v₂ h2 ha2) K)[j₂]'(by omega)),
                 subVertOf u₂ v₂ (subBase H) (M.varphi u₂ v₂ h2 ha2) ((walkCutIdxs (M.varphi u₂ v₂ h2 ha2) K)[j₂ + 1]'hj2)} →
              p₁ ≠ p₂ := by
            intro p₁ p₂ hs1 hs2 heqp
            subst heqp
            obtain ⟨hu, hv, _⟩ := subVert_edge_unique M hK_disj h1 ha1 h2 ha2 hj1 hj2 (hs1.symm.trans hs2)
            exact hne (Prod.ext hu hv)
          rcases hc1 with ⟨h1', ha1', hi1⟩ | ⟨h1', ha1', hi1⟩ <;>
            rcases hc2 with ⟨h2', ha2', hi2⟩ | ⟨h2', ha2', hi2⟩
          · exact N.intern_disjoint _ _ h1' ha1' _ _ h2' ha2' (hp_ne _ _ rfl rfl) x hi1 hi2
          · exact N.intern_disjoint _ _ h1' ha1' _ _ h2' ha2' (hp_ne _ _ rfl (Finset.pair_comm _ _)) x hi1 hi2
          · exact N.intern_disjoint _ _ h1' ha1' _ _ h2' ha2' (hp_ne _ _ (Finset.pair_comm _ _) rfl) x hi1 hi2
          · exact N.intern_disjoint _ _ h1' ha1' _ _ h2' ha2' (hp_ne _ _ (Finset.pair_comm _ _) (Finset.pair_comm _ _)) x hi1 hi2 }

public theorem contractSubdivided_phi {H G G' : RootedGraph} (M : RootedTopoMinor H G)
    {K : Finset ℕ} (hK_disj : ∀ z ∈ K, z ∉ M.terminals)
    (N : RootedTopoMinor (subGraph M K) G') :
    (contractSubdivided M hK_disj N).phi = N.phi := by
  unfold contractSubdivided; rfl

public theorem contractSubdivided_realization_le {H G G' : RootedGraph} (M : RootedTopoMinor H G)
    {K : Finset ℕ} (hK_disj : ∀ z ∈ K, z ∉ M.terminals)
    (N : RootedTopoMinor (subGraph M K) G') :
    (contractSubdivided M hK_disj N).realization.IsSubgraph N.realization := by
  classical
  have hne_phi : ∀ {u v : ℕ} (hlt : u < v) (haH : H.graph.adj.Adj u v), M.phi u ≠ M.phi v := fun hlt haH h => by
    have := M.phi_inj _ (H.graph.adj_verts _ _ haH).1 _ (H.graph.adj_verts _ _ haH).2 h; omega
  have hedge : ∀ x y, (contractSubdivided M hK_disj N).realization.adj.Adj x y →
      N.realization.adj.Adj x y := by
    rintro x y ⟨p, hp, he⟩
    have hr0 : 0 < (walkCutIdxs (M.varphi p.1 p.2 hp.1 hp.2) K).length := by
      have := walkCutIdxs_length_ge_two (M.varphi p.1 p.2 hp.1 hp.2) K (hne_phi hp.1 hp.2); omega
    have he' : s(x, y) ∈ (chainWalk M K N hp.1 hp.2 0 hr0).edges := by
      simpa only [contractSubdivided, SimpleGraph.Walk.edges_copy] using he
    obtain ⟨a, b, hab, hNadj⟩ := (chainWalk_props M hK_disj N hp.1 hp.2 _ 0 hr0 rfl).2.2 _ he'
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hNadj
    · exact hNadj.symm
  refine ⟨fun x hx => ?_, hedge⟩
  rcases Finset.mem_union.mp hx with hxT | hxbi
  · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hxT
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h, Finset.mem_union_left _ hh, (contractSubdivided_phi M hK_disj N ▸ rfl)⟩)
  · obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hxbi
    split_ifs at hxp with hp
    · have hr0 : 0 < (walkCutIdxs (M.varphi p.1 p.2 hp.1 hp.2) K).length := by
        have := walkCutIdxs_length_ge_two (M.varphi p.1 p.2 hp.1 hp.2) K (hne_phi hp.1 hp.2); omega
      have hx_s : x ∈ (chainWalk M K N hp.1 hp.2 0 hr0).support := by
        simpa only [contractSubdivided, SimpleGraph.Walk.support_copy] using List.mem_toFinset.mp hxp
      rcases (chainWalk_props M hK_disj N hp.1 hp.2 _ 0 hr0 rfl).2.1 x hx_s with
        ⟨j, hj, _, rfl⟩ | ⟨j, hj, _, hcase⟩
      · have hmem : subVertOf p.1 p.2 (subBase H) (M.varphi p.1 p.2 hp.1 hp.2)
            ((walkCutIdxs (M.varphi p.1 p.2 hp.1 hp.2) K)[j]'hj) ∈ (subGraph M K).graph.verts := by
          by_cases hj0 : j = 0
          · have heq0 : (walkCutIdxs (M.varphi p.1 p.2 hp.1 hp.2) K)[j]'hj = 0 := by
              subst hj0; exact walkCutIdxs_getElem_zero _ K (hne_phi hp.1 hp.2)
            unfold subVertOf; simp [heq0]
            exact Finset.mem_union_left _ (H.graph.adj_verts _ _ hp.2).1
          · have hj1 : j - 1 + 1 < (walkCutIdxs (M.varphi p.1 p.2 hp.1 hp.2) K).length := by
              have : j < (walkCutIdxs (M.varphi p.1 p.2 hp.1 hp.2) K).length := hj; omega
            have hj_eq : j - 1 + 1 = j := by omega
            have hadj' : (subGraph M K).graph.adj.Adj
                (subVertOf p.1 p.2 (subBase H) (M.varphi p.1 p.2 hp.1 hp.2) ((walkCutIdxs (M.varphi p.1 p.2 hp.1 hp.2) K)[j - 1]'(Nat.lt_of_succ_lt hj1)))
                (subVertOf p.1 p.2 (subBase H) (M.varphi p.1 p.2 hp.1 hp.2) ((walkCutIdxs (M.varphi p.1 p.2 hp.1 hp.2) K)[j]'hj)) :=
              ⟨p.1, p.2, hp.1, hp.2, j - 1, hj1, Or.inl ⟨rfl, by congr 1; simp only [hj_eq]⟩⟩
            exact ((subGraph M K).graph.adj_verts _ _ hadj').2
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)
      · let a := subVertOf p.1 p.2 (subBase H) (M.varphi p.1 p.2 hp.1 hp.2)
          ((walkCutIdxs (M.varphi p.1 p.2 hp.1 hp.2) K)[j]'(Nat.lt_of_succ_lt hj))
        let b := subVertOf p.1 p.2 (subBase H) (M.varphi p.1 p.2 hp.1 hp.2)
          ((walkCutIdxs (M.varphi p.1 p.2 hp.1 hp.2) K)[j + 1]'hj)
        rcases hcase with ⟨h1, ha1, hi⟩ | ⟨h1, ha1, hi⟩
        · have hmem_e : (a, b) ∈ (subGraph M K).graph.edgePairs := by
            simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨((subGraph M K).graph.adj_verts _ _ ha1).1, ((subGraph M K).graph.adj_verts _ _ ha1).2⟩, h1, ha1⟩
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(a, b), hmem_e, ?_⟩)
          rw [dite_eq_left_of_eq_true (eq_true (show a < b ∧ (subGraph M K).graph.adj.Adj a b from ⟨h1, ha1⟩)),
              List.mem_toFinset]
          exact List.tail_subset _ (List.dropLast_subset _ hi)
        · have hmem_e : (b, a) ∈ (subGraph M K).graph.edgePairs := by
            simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨((subGraph M K).graph.adj_verts _ _ ha1).1, ((subGraph M K).graph.adj_verts _ _ ha1).2⟩, h1, ha1⟩
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(b, a), hmem_e, ?_⟩)
          rw [dite_eq_left_of_eq_true (eq_true (show b < a ∧ (subGraph M K).graph.adj.Adj b a from ⟨h1, ha1⟩)),
              List.mem_toFinset]
          exact List.tail_subset _ (List.dropLast_subset _ hi)
    · simp at hxp

end Subdivide

/-! ## Part 2: Apex-Addition (`[FLPSZ, Definition 12.6]`) -/

namespace FlpszInstance

open Classical in
/-- Cut set `Z = N_{G'}[A ∩ V(G')] \ φ(V(H))` for apex-addition. -/
@[expose] public noncomputable def apexCutSet (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) : Finset ℕ :=
  M.realization.verts.filter fun z =>
    z ∉ M.terminals ∧ (z ∈ I.A ∨ ∃ a ∈ I.A, M.realization.adj.Adj a z)

public theorem apexCutSet_disj (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) : ∀ z ∈ I.apexCutSet M, z ∉ M.terminals := by
  classical
  exact fun _ hz => (Finset.mem_filter.mp hz).2.1

public theorem apexCutSet_sub (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) : ∀ z ∈ I.apexCutSet M, z ∈ M.realization.verts := by
  classical
  exact fun _ hz => (Finset.mem_filter.mp hz).1

/-- The apex-addition rooted graph `H*` (`[FLPSZ, Definition 12.6]`). -/
@[expose] public noncomputable def apexGraph (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) : RootedGraph :=
  subGraph M (I.apexCutSet M)

/-- The apex-addition witness `M* : RootedTopoMinor (I.apexGraph M) I.G`. -/
@[expose] public noncomputable def apexWitness (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) : RootedTopoMinor (I.apexGraph M) I.G :=
  subWitness M (I.apexCutSet M) (I.apexCutSet_disj M) (I.apexCutSet_sub M)

/-- Cardinality bound `|Z| ≤ 2|E(H)| + 3t` for the apex-addition cut set. -/
public theorem apexCutSet_card_le (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) :
    (I.apexCutSet M).card ≤ 2 * H.graph.edgePairs.card + 3 * I.t := by
  classical
  let K := I.apexCutSet M
  let KA := K.filter (· ∈ I.A)
  let KN := K.filter (· ∉ I.A)
  have hKA_le : KA.card ≤ I.t :=
    le_trans (Finset.card_le_card fun z hz => (Finset.mem_filter.mp hz).2) I.A_card
  let codomain :=
    ((H.graph.edgePairs ×ˢ (Finset.univ : Finset Bool)).image Sum.inl) ∪
    ((I.A ×ˢ (Finset.univ : Finset Bool)).image Sum.inr)
  have hapex_tag : ∀ z ∈ KN, ∃ t ∈ codomain,
      ∃ (p : ℕ × ℕ) (hp : p.1 < p.2 ∧ H.graph.adj.Adj p.1 p.2) (k : ℕ)
        (hk : k < (M.varphi p.1 p.2 hp.1 hp.2).length),
        have hlen : (M.varphi p.1 p.2 hp.1 hp.2).support.length = (M.varphi p.1 p.2 hp.1 hp.2).length + 1 :=
          SimpleGraph.Walk.length_support _
        (t = Sum.inl (p, false) ∧ k = 0 ∧ z = (M.varphi p.1 p.2 hp.1 hp.2).support[1]'(by omega)) ∨
        (t = Sum.inl (p, true) ∧ k + 1 = (M.varphi p.1 p.2 hp.1 hp.2).length ∧ z = (M.varphi p.1 p.2 hp.1 hp.2).support[k]'(by omega)) ∨
        (∃ a ∈ I.A, a ∈ (M.varphi p.1 p.2 hp.1 hp.2).support.tail.dropLast ∧
          ((t = Sum.inr (a, true) ∧ a = (M.varphi p.1 p.2 hp.1 hp.2).support[k]'(by omega) ∧ z = (M.varphi p.1 p.2 hp.1 hp.2).support[k + 1]'(by omega)) ∨
           (t = Sum.inr (a, false) ∧ a = (M.varphi p.1 p.2 hp.1 hp.2).support[k + 1]'(by omega) ∧ z = (M.varphi p.1 p.2 hp.1 hp.2).support[k]'(by omega)))) := by
    intro z hz
    have hzK := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
    have hzA : ∃ a ∈ I.A, M.realization.adj.Adj a z :=
      hzK.2.2.resolve_left (Finset.mem_filter.mp hz).2
    obtain ⟨a, haA, p, hp, he⟩ := hzA
    let w := M.varphi p.1 p.2 hp.1 hp.2
    obtain ⟨k, hk_e, hkeq⟩ := List.mem_iff_getElem.mp he
    have hk : k < w.length := by rwa [SimpleGraph.Walk.length_edges] at hk_e
    have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
    have hnd := (M.varphi_isPath p.1 p.2 hp.1 hp.2).support_nodup
    have hge : w.edges[k]'hk_e = s(w.support[k]'(by omega), w.support[k + 1]'(by omega)) := by
      rw [SimpleGraph.Walk.getElem_edges hk_e, w.getVert_eq_support_getElem (le_of_lt hk),
          w.getVert_eq_support_getElem hk]
    rw [hge] at hkeq
    have hp_mem : p ∈ H.graph.edgePairs := by
      simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(H.graph.adj_verts _ _ hp.2).1, (H.graph.adj_verts _ _ hp.2).2⟩, hp⟩
    by_cases ha1 : a = M.phi p.1
    · rcases Sym2.eq_iff.mp hkeq.symm with ⟨hA, hZ⟩ | ⟨hA, _⟩
      · have hk0 : k = 0 := ((List.Nodup.getElem_inj_iff hnd).mp ((walk_support_zero w).trans (ha1.symm.trans hA))).symm
        refine ⟨Sum.inl (p, false), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, false), Finset.mem_product.mpr ⟨hp_mem, Finset.mem_univ _⟩, rfl⟩),
          p, hp, k, hk, Or.inl ⟨rfl, hk0, by rw [hZ]; congr 1; omega⟩⟩
      · have := (List.Nodup.getElem_inj_iff hnd).mp ((walk_support_zero w).trans (ha1.symm.trans hA)); omega
    · by_cases ha2 : a = M.phi p.2
      · rcases Sym2.eq_iff.mp hkeq.symm with ⟨hA, _⟩ | ⟨hA, hZ⟩
        · have := (List.Nodup.getElem_inj_iff hnd).mp ((walk_support_last w).trans (ha2.symm.trans hA)); omega
        · have hkL : k + 1 = w.length := ((List.Nodup.getElem_inj_iff hnd).mp ((walk_support_last w).trans (ha2.symm.trans hA))).symm
          refine ⟨Sum.inl (p, true), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, true), Finset.mem_product.mpr ⟨hp_mem, Finset.mem_univ _⟩, rfl⟩),
            p, hp, k, hk, Or.inr (Or.inl ⟨rfl, hkL, hZ⟩)⟩
      · have ha_int : a ∈ w.support.tail.dropLast :=
          mem_intern_of_mem_support w (M.varphi_isPath _ _ hp.1 hp.2) (w.fst_mem_support_of_mem_edges he) ha1 ha2
        rcases Sym2.eq_iff.mp hkeq.symm with ⟨hA, hZ⟩ | ⟨hA, hZ⟩
        · exact ⟨Sum.inr (a, true), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, true), Finset.mem_product.mpr ⟨haA, Finset.mem_univ _⟩, rfl⟩),
            p, hp, k, hk, Or.inr (Or.inr ⟨a, haA, ha_int, Or.inl ⟨rfl, hA, hZ⟩⟩)⟩
        · exact ⟨Sum.inr (a, false), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, false), Finset.mem_product.mpr ⟨haA, Finset.mem_univ _⟩, rfl⟩),
            p, hp, k, hk, Or.inr (Or.inr ⟨a, haA, ha_int, Or.inr ⟨rfl, hA, hZ⟩⟩)⟩
  let f : ℕ → ((ℕ × ℕ) × Bool) ⊕ (ℕ × Bool) := fun z =>
    if h : z ∈ KN then (hapex_tag z h).choose else Sum.inr (0, false)
  have hmaps : ∀ z ∈ KN, f z ∈ codomain := fun z hz => by
    dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hz)]; exact (hapex_tag z hz).choose_spec.1
  have hinj : Set.InjOn f KN := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : z₁ ∈ KN := Finset.mem_coe.mp hz₁
    have h2 : z₂ ∈ KN := Finset.mem_coe.mp hz₂
    dsimp only [f] at heq
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
    obtain ⟨_, p₁, hp₁, k₁, hk₁, hc₁⟩ := (hapex_tag z₁ h1).choose_spec
    obtain ⟨_, p₂, hp₂, k₂, hk₂, hc₂⟩ := (hapex_tag z₂ h2).choose_spec
    rw [heq] at hc₁
    rcases hc₁ with ⟨ht1, hk1_0, hz1_e⟩ | ⟨ht1, hk1_L, hz1_e⟩ | ⟨a₁, _, ha1_i, ⟨ht1, ha1_e, hz1_e⟩ | ⟨ht1, ha1_e, hz1_e⟩⟩ <;>
      rcases hc₂ with ⟨ht2, hk2_0, hz2_e⟩ | ⟨ht2, hk2_L, hz2_e⟩ | ⟨a₂, _, ha2_i, ⟨ht2, ha2_e, hz2_e⟩ | ⟨ht2, ha2_e, hz2_e⟩⟩
    all_goals try (have hcon := ht1.symm.trans ht2; simp at hcon)
    · have hpeq : p₁ = p₂ := by
        have hcon := ht1.symm.trans ht2; simp only [Sum.inl.injEq, Prod.mk.injEq] at hcon; exact hcon.1
      subst hpeq; exact hz1_e.trans hz2_e.symm
    · have hpeq : p₁ = p₂ := by
        have hcon := ht1.symm.trans ht2; simp only [Sum.inl.injEq, Prod.mk.injEq] at hcon; exact hcon.1
      subst hpeq; rw [hz1_e, hz2_e]; congr 1; omega
    · have haeq : a₁ = a₂ := by
        have hcon := ht1.symm.trans ht2; simp only [Sum.inr.injEq, Prod.mk.injEq] at hcon; exact hcon.1
      have hpeq : p₁ = p₂ := by
        by_contra hne
        exact M.intern_disjoint _ _ hp₁.1 hp₁.2 _ _ hp₂.1 hp₂.2 hne a₁ ha1_i (haeq ▸ ha2_i)
      subst hpeq
      have hkeq : k₁ = k₂ :=
        (List.Nodup.getElem_inj_iff (M.varphi_isPath _ _ hp₁.1 hp₁.2).support_nodup).mp (ha1_e.symm.trans (haeq.trans ha2_e))
      rw [hz1_e, hz2_e]; congr 1; omega
    · have haeq : a₁ = a₂ := by
        have hcon := ht1.symm.trans ht2; simp only [Sum.inr.injEq, Prod.mk.injEq] at hcon; exact hcon.1
      have hpeq : p₁ = p₂ := by
        by_contra hne
        exact M.intern_disjoint _ _ hp₁.1 hp₁.2 _ _ hp₂.1 hp₂.2 hne a₁ ha1_i (haeq ▸ ha2_i)
      subst hpeq
      have hkeq : k₁ + 1 = k₂ + 1 :=
        (List.Nodup.getElem_inj_iff (M.varphi_isPath _ _ hp₁.1 hp₁.2).support_nodup).mp (ha1_e.symm.trans (haeq.trans ha2_e))
      rw [hz1_e, hz2_e]; congr 1; omega
  have hKN_le : KN.card ≤ 2 * H.graph.edgePairs.card + 2 * I.t := by
    calc KN.card
        ≤ codomain.card := Finset.card_le_card_of_injOn f hmaps hinj
      _ ≤ ((H.graph.edgePairs ×ˢ (Finset.univ : Finset Bool)).image Sum.inl).card +
          ((I.A ×ˢ (Finset.univ : Finset Bool)).image Sum.inr).card := Finset.card_union_le _ _
      _ ≤ (H.graph.edgePairs ×ˢ (Finset.univ : Finset Bool)).card +
          (I.A ×ˢ (Finset.univ : Finset Bool)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * H.graph.edgePairs.card + 2 * I.A.card := by
          simp [Finset.card_product]; ring
      _ ≤ 2 * H.graph.edgePairs.card + 2 * I.t := by have := I.A_card; omega
  have hK_split : (I.apexCutSet M).card = KA.card + KN.card := by
    change K.card = KA.card + KN.card
    rw [← Finset.card_filter_add_card_filter_not (p := (· ∈ I.A)) (s := K)]
  omega

/-- Size bound for `apexGraph M`: `|E(H*)| + is(H*) ≤ 3 * (δ⋆ + t)`. -/
public theorem apexGraph_size_le (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G)
    (hH : H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ I.δ_star) :
    (I.apexGraph M).graph.edgePairs.card + (I.apexGraph M).graph.isolatedVerts.card ≤ I.snapBound := by
  have hE := subGraph_edgePairs_card_le M (I.apexCutSet_disj M)
  have hI := subGraph_isolatedVerts_eq M (I.apexCutSet_disj M) (I.apexCutSet_sub M)
  have hK := I.apexCutSet_card_le M
  unfold apexGraph snapBound
  rw [hI]
  omega

/-- Domain size bound for `G₀* = H* - {v | φ*(v) ∈ A}`:
`|V(G₀*)| + |E(G₀*)| ≤ 3 * (δ⋆ + t) = I.snapBound` (`[FLPSZ, Definition 12.1]`). -/
public theorem apexGraph_nonA_size_le (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G)
    (hH : H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ I.δ_star) :
    let Hstar := I.apexGraph M
    let Mstar := I.apexWitness M
    let V0 := Hstar.graph.verts.filter fun v => Mstar.phi v ∉ I.A
    let E0 := Hstar.graph.edgePairs.filter fun p => p.1 ∈ V0 ∧ p.2 ∈ V0
    V0.card + E0.card ≤ I.snapBound := by
  classical
  set Hstar := I.apexGraph M
  set Mstar := I.apexWitness M
  set V0 := Hstar.graph.verts.filter fun v => Mstar.phi v ∉ I.A
  set E0 := Hstar.graph.edgePairs.filter fun p => p.1 ∈ V0 ∧ p.2 ∈ V0
  have hreal_nbr_intern : ∀ {u v : ℕ} (hlt : u < v) (haH : H.graph.adj.Adj u v)
      {k : ℕ} (hk0 : 0 < k) (hkL : k < (M.varphi u v hlt haH).length) {x : ℕ},
      M.realization.adj.Adj x ((M.varphi u v hlt haH).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      x = (M.varphi u v hlt haH).support[k - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∨
      x = (M.varphi u v hlt haH).support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    intro u v hlt haH k hk0 hkL x ⟨q, hq, heq⟩
    have hlen : (M.varphi u v hlt haH).support.length = (M.varphi u v hlt haH).length + 1 :=
      SimpleGraph.Walk.length_support _
    have hk_int := mem_tail_dropLast_of_getElem_u (M.varphi u v hlt haH) hk0 hkL
    have hq_eq : q = (u, v) := by
      by_contra hne
      have hmem_q := (M.varphi q.1 q.2 hq.1 hq.2).snd_mem_support_of_mem_edges heq
      by_cases hend : (M.varphi u v hlt haH).support[k]'(by omega) = M.phi q.1 ∨
          (M.varphi u v hlt haH).support[k]'(by omega) = M.phi q.2
      · rcases hend with hE | hE
        · exact M.intern_avoid_branch u v hlt haH q.1 (H.graph.adj_verts _ _ hq.2).1 (hE ▸ hk_int)
        · exact M.intern_avoid_branch u v hlt haH q.2 (H.graph.adj_verts _ _ hq.2).2 (hE ▸ hk_int)
      · rw [not_or] at hend
        exact M.intern_disjoint u v hlt haH q.1 q.2 hq.1 hq.2 (Ne.symm hne) _ hk_int
          (mem_intern_of_mem_support _ (M.varphi_isPath _ _ hq.1 hq.2) hmem_q hend.1 hend.2)
    subst hq_eq
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp heq
    have hj_lt : j < (M.varphi u v hlt haH).length := by rwa [SimpleGraph.Walk.length_edges] at hj
    have hge : (M.varphi u v hlt haH).edges[j]'hj =
        s((M.varphi u v hlt haH).support[j]'(by omega), (M.varphi u v hlt haH).support[j + 1]'(by omega)) := by
      rw [SimpleGraph.Walk.getElem_edges hj,
          (M.varphi u v hlt haH).getVert_eq_support_getElem (le_of_lt hj_lt),
          (M.varphi u v hlt haH).getVert_eq_support_getElem hj_lt]
    rw [hge] at hje
    have hnd := (M.varphi_isPath u v hlt haH).support_nodup
    rcases Sym2.eq_iff.mp hje.symm with ⟨hxj, hkj⟩ | ⟨hxj, hkj⟩
    · have hk_eq : k = j + 1 := (List.Nodup.getElem_inj_iff hnd).mp hkj
      left; rw [hxj]; congr 1; omega
    · have hk_eq : k = j := (List.Nodup.getElem_inj_iff hnd).mp hkj
      right; rw [hxj]; congr 1; omega
  have hV0_card : V0.card ≤ H.graph.isolatedVerts.card + 2 * H.graph.edgePairs.card + 2 * I.t := by
    let V0_iso := V0.filter (· ∈ H.graph.isolatedVerts)
    let V0_non := V0.filter (· ∉ H.graph.isolatedVerts)
    have hV0_split : V0.card = V0_iso.card + V0_non.card := by
      rw [← Finset.card_filter_add_card_filter_not (p := (· ∈ H.graph.isolatedVerts)) (s := V0)]
    have hiso_le : V0_iso.card ≤ H.graph.isolatedVerts.card :=
      Finset.card_le_card fun v hv => (Finset.mem_filter.mp hv).2
    let codV :=
      ((H.graph.edgePairs ×ˢ (Finset.univ : Finset Bool)).image Sum.inl) ∪
      ((I.A ×ˢ (Finset.univ : Finset Bool)).image Sum.inr)
    have htagV : ∀ v ∈ V0_non, ∃ t ∈ codV,
        ∃ (p : ℕ × ℕ) (hp : p.1 < p.2 ∧ H.graph.adj.Adj p.1 p.2) (k : ℕ)
          (hk : k ≤ (M.varphi p.1 p.2 hp.1 hp.2).length),
          have hlen : (M.varphi p.1 p.2 hp.1 hp.2).support.length = (M.varphi p.1 p.2 hp.1 hp.2).length + 1 :=
            SimpleGraph.Walk.length_support _
          Mstar.phi v = (M.varphi p.1 p.2 hp.1 hp.2).support[k]'(by omega) ∧
          ((t = Sum.inl (p, false) ∧ ((k = 0 ∧ (M.varphi p.1 p.2 hp.1 hp.2).support[0]'(by omega) ∉ I.A) ∨
              (k = 1 ∧ (M.varphi p.1 p.2 hp.1 hp.2).support[0]'(by omega) ∈ I.A))) ∨
           (t = Sum.inl (p, true) ∧ ((k = (M.varphi p.1 p.2 hp.1 hp.2).length ∧ (M.varphi p.1 p.2 hp.1 hp.2).support[(M.varphi p.1 p.2 hp.1 hp.2).length]'(by omega) ∉ I.A) ∨
              (k + 1 = (M.varphi p.1 p.2 hp.1 hp.2).length ∧ (M.varphi p.1 p.2 hp.1 hp.2).support[(M.varphi p.1 p.2 hp.1 hp.2).length]'(by omega) ∈ I.A))) ∨
           (∃ a ∈ I.A, a ∈ (M.varphi p.1 p.2 hp.1 hp.2).support.tail.dropLast ∧
             ((t = Sum.inr (a, true) ∧ 0 < k ∧ a = (M.varphi p.1 p.2 hp.1 hp.2).support[k - 1]'(by omega)) ∨
              (t = Sum.inr (a, false) ∧ ∃ (hkL : k < (M.varphi p.1 p.2 hp.1 hp.2).length), a = (M.varphi p.1 p.2 hp.1 hp.2).support[k + 1]'(by omega))))) := by
      intro v hv
      have hv0 := Finset.mem_filter.mp (Finset.mem_filter.mp hv).1
      have hv_not_iso := (Finset.mem_filter.mp hv).2
      have hv_not_A : Mstar.phi v ∉ I.A := hv0.2
      rcases Finset.mem_union.mp hv0.1 with hvH | hvK
      · have hex_nb : ∃ w' ∈ H.graph.verts, H.graph.adj.Adj v w' := by
          by_contra hno; push Not at hno
          exact hv_not_iso (Finset.mem_filter.mpr ⟨hvH, hno⟩)
        obtain ⟨w', hw', hadj⟩ := hex_nb
        have hne : v ≠ w' := H.graph.adj.ne_of_adj hadj
        have hphi_v : Mstar.phi v = M.phi v := by
          dsimp only [Mstar, apexWitness]; rw [subWitness_phi]; unfold subPhi
          rw [ite_eq_left_of_eq_true _ _ (eq_true hvH)]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hp_mem : (v, w') ∈ H.graph.edgePairs := by
            simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hvH, hw'⟩, hlt, hadj⟩
          refine ⟨Sum.inl ((v, w'), false),
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((v, w'), false), Finset.mem_product.mpr ⟨hp_mem, Finset.mem_univ _⟩, rfl⟩),
            (v, w'), ⟨hlt, hadj⟩, 0, Nat.zero_le _, ?_, Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
          · rw [hphi_v, walk_support_zero]
          · rw [walk_support_zero]; exact hphi_v ▸ hv_not_A
        · have hp_mem : (w', v) ∈ H.graph.edgePairs := by
            simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hw', hvH⟩, hgt, hadj.symm⟩
          refine ⟨Sum.inl ((w', v), true),
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((w', v), true), Finset.mem_product.mpr ⟨hp_mem, Finset.mem_univ _⟩, rfl⟩),
            (w', v), ⟨hgt, hadj.symm⟩, (M.varphi w' v hgt hadj.symm).length, le_rfl, ?_, Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩)⟩
          · rw [hphi_v, walk_support_last]
          · rw [walk_support_last]; exact hphi_v ▸ hv_not_A
      · obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hvK
        have hphi_z : Mstar.phi (subBase H + z) = z := by
          dsimp only [Mstar, apexWitness]; rw [subWitness_phi]; unfold subPhi
          rw [ite_eq_right_of_eq_false _ _ (eq_false (subBase_add_not_mem z)), Nat.add_sub_cancel_left]
        have hzA : z ∉ I.A := hphi_z ▸ hv_not_A
        have hzKf := Finset.mem_filter.mp hzK
        obtain ⟨a, haA, ha_adj⟩ := hzKf.2.2.resolve_left hzA
        have ha_adj' := ha_adj
        obtain ⟨p, hp, he⟩ := ha_adj'
        let w := M.varphi p.1 p.2 hp.1 hp.2
        have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
        have hz_supp : z ∈ w.support := w.snd_mem_support_of_mem_edges he
        obtain ⟨k, hk_s, hk_eq⟩ := List.mem_iff_getElem.mp hz_supp
        have hk0 : 0 < k := by
          by_contra h0; have : k = 0 := by omega
          subst this; rw [walk_support_zero] at hk_eq
          exact hzKf.2.1 (hk_eq ▸ Finset.mem_image.mpr ⟨p.1, (H.graph.adj_verts _ _ hp.2).1, rfl⟩)
        have hkL : k < w.length := by
          by_contra hL; have : k = w.length := by omega
          subst this; rw [walk_support_last] at hk_eq
          exact hzKf.2.1 (hk_eq ▸ Finset.mem_image.mpr ⟨p.2, (H.graph.adj_verts _ _ hp.2).2, rfl⟩)
        have hk_le : k ≤ (M.varphi p.1 p.2 hp.1 hp.2).length := Nat.le_of_lt hkL
        have hp_mem : p ∈ H.graph.edgePairs := by
          simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(H.graph.adj_verts _ _ hp.2).1, (H.graph.adj_verts _ _ hp.2).2⟩, hp⟩
        rcases hreal_nbr_intern hp.1 hp.2 hk0 hkL (hk_eq.symm ▸ ha_adj) with hleft | hright
        · by_cases hk1 : k = 1
          · refine ⟨Sum.inl (p, false),
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, false), Finset.mem_product.mpr ⟨hp_mem, Finset.mem_univ _⟩, rfl⟩),
              p, hp, k, hk_le, hphi_z.trans hk_eq.symm, Or.inl ⟨rfl, Or.inr ⟨hk1, ?_⟩⟩⟩
            have h0eq : w.support[0]'(by omega) = w.support[k - 1]'(by omega) := by congr 1; omega
            rw [h0eq, ← hleft]; exact haA
          · have ha_int : a ∈ w.support.tail.dropLast :=
              hleft.symm ▸ mem_tail_dropLast_of_getElem_u w (by omega) (by omega)
            exact ⟨Sum.inr (a, true),
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, true), Finset.mem_product.mpr ⟨haA, Finset.mem_univ _⟩, rfl⟩),
              p, hp, k, hk_le, hphi_z.trans hk_eq.symm, Or.inr (Or.inr ⟨a, haA, ha_int, Or.inl ⟨rfl, hk0, hleft⟩⟩)⟩
        · by_cases hkL1 : k + 1 = w.length
          · refine ⟨Sum.inl (p, true),
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, true), Finset.mem_product.mpr ⟨hp_mem, Finset.mem_univ _⟩, rfl⟩),
              p, hp, k, hk_le, hphi_z.trans hk_eq.symm, Or.inr (Or.inl ⟨rfl, Or.inr ⟨hkL1, ?_⟩⟩)⟩
            have hLeq : w.support[w.length]'(by omega) = w.support[k + 1]'(by omega) := by congr 1; omega
            rw [hLeq, ← hright]; exact haA
          · have ha_int : a ∈ w.support.tail.dropLast :=
              hright.symm ▸ mem_tail_dropLast_of_getElem_u w (by omega) (by omega)
            exact ⟨Sum.inr (a, false),
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, false), Finset.mem_product.mpr ⟨haA, Finset.mem_univ _⟩, rfl⟩),
              p, hp, k, hk_le, hphi_z.trans hk_eq.symm, Or.inr (Or.inr ⟨a, haA, ha_int, Or.inr ⟨rfl, hkL, hright⟩⟩)⟩
    let gV : ℕ → ((ℕ × ℕ) × Bool) ⊕ (ℕ × Bool) := fun v =>
      if h : v ∈ V0_non then (htagV v h).choose else Sum.inr (0, false)
    have hgV_maps : ∀ v ∈ V0_non, gV v ∈ codV := fun v hv => by
      dsimp only [gV]; rw [dite_eq_left_of_eq_true (eq_true hv)]; exact (htagV v hv).choose_spec.1
    have hgV_inj : Set.InjOn gV V0_non := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1 : v₁ ∈ V0_non := Finset.mem_coe.mp hv₁
      have h2 : v₂ ∈ V0_non := Finset.mem_coe.mp hv₂
      dsimp only [gV] at heq
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
      obtain ⟨_, p₁, hp₁, k₁, hk₁, hphi1, hc₁⟩ := (htagV v₁ h1).choose_spec
      obtain ⟨_, p₂, hp₂, k₂, hk₂, hphi2, hc₂⟩ := (htagV v₂ h2).choose_spec
      rw [heq] at hc₁
      have hphi_eq : Mstar.phi v₁ = Mstar.phi v₂ := by
        rcases hc₁ with ⟨ht1, h1s⟩ | ⟨ht1, h1s⟩ | ⟨a₁, _, ha1_i, ⟨ht1, hk1p, ha1_e⟩ | ⟨ht1, hk1L, ha1_e⟩⟩ <;>
          rcases hc₂ with ⟨ht2, h2s⟩ | ⟨ht2, h2s⟩ | ⟨a₂, _, ha2_i, ⟨ht2, hk2p, ha2_e⟩ | ⟨ht2, hk2L, ha2_e⟩⟩
        all_goals try (have hcon := ht1.symm.trans ht2; simp at hcon)
        · have hpeq : p₁ = p₂ := by have hcon := ht1.symm.trans ht2; simp only [Sum.inl.injEq, Prod.mk.injEq] at hcon; exact hcon.1
          subst hpeq
          rcases h1s with ⟨rfl, hA1⟩ | ⟨rfl, hA1⟩ <;> rcases h2s with ⟨rfl, hA2⟩ | ⟨rfl, hA2⟩
          · exact hphi1.trans hphi2.symm
          · exact absurd hA2 hA1
          · exact absurd hA1 hA2
          · exact hphi1.trans hphi2.symm
        · have hpeq : p₁ = p₂ := by have hcon := ht1.symm.trans ht2; simp only [Sum.inl.injEq, Prod.mk.injEq] at hcon; exact hcon.1
          subst hpeq
          rcases h1s with ⟨rfl, hA1⟩ | ⟨hL1, hA1⟩ <;> rcases h2s with ⟨rfl, hA2⟩ | ⟨hL2, hA2⟩
          · exact hphi1.trans hphi2.symm
          · exact absurd hA2 hA1
          · exact absurd hA1 hA2
          · rw [hphi1, hphi2]; congr 1; omega
        · have haeq : a₁ = a₂ := by have hcon := ht1.symm.trans ht2; simp only [Sum.inr.injEq, Prod.mk.injEq] at hcon; exact hcon.1
          have hpeq : p₁ = p₂ := by
            by_contra hne; exact M.intern_disjoint _ _ hp₁.1 hp₁.2 _ _ hp₂.1 hp₂.2 hne a₁ ha1_i (haeq ▸ ha2_i)
          subst hpeq
          have hkeq : k₁ - 1 = k₂ - 1 :=
            (List.Nodup.getElem_inj_iff (M.varphi_isPath _ _ hp₁.1 hp₁.2).support_nodup).mp (ha1_e.symm.trans (haeq.trans ha2_e))
          rw [hphi1, hphi2]; congr 1; omega
        · have haeq : a₁ = a₂ := by have hcon := ht1.symm.trans ht2; simp only [Sum.inr.injEq, Prod.mk.injEq] at hcon; exact hcon.1
          have hpeq : p₁ = p₂ := by
            by_contra hne; exact M.intern_disjoint _ _ hp₁.1 hp₁.2 _ _ hp₂.1 hp₂.2 hne a₁ ha1_i (haeq ▸ ha2_i)
          subst hpeq
          have hkeq : k₁ + 1 = k₂ + 1 :=
            (List.Nodup.getElem_inj_iff (M.varphi_isPath _ _ hp₁.1 hp₁.2).support_nodup).mp (ha1_e.symm.trans (haeq.trans ha2_e))
          rw [hphi1, hphi2]; congr 1; omega
      exact Mstar.phi_inj _ (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1 _
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1 hphi_eq
    have hnon_le : V0_non.card ≤ 2 * H.graph.edgePairs.card + 2 * I.t := by
      calc V0_non.card ≤ codV.card := Finset.card_le_card_of_injOn gV hgV_maps hgV_inj
        _ ≤ ((H.graph.edgePairs ×ˢ (Finset.univ : Finset Bool)).image Sum.inl).card +
            ((I.A ×ˢ (Finset.univ : Finset Bool)).image Sum.inr).card := Finset.card_union_le _ _
        _ ≤ (H.graph.edgePairs ×ˢ (Finset.univ : Finset Bool)).card +
            (I.A ×ˢ (Finset.univ : Finset Bool)).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * H.graph.edgePairs.card + 2 * I.A.card := by simp [Finset.card_product]; ring
        _ ≤ 2 * H.graph.edgePairs.card + 2 * I.t := by have := I.A_card; omega
    omega
  have hE0_card : E0.card ≤ H.graph.edgePairs.card + I.t := by
    let codE := (H.graph.edgePairs.image Sum.inl) ∪ (I.A.image Sum.inr)
    have htagE : ∀ e ∈ E0, ∃ t ∈ codE,
        ∃ (u v : ℕ) (hlt : u < v) (haH : H.graph.adj.Adj u v) (r : ℕ)
          (hr : r + 1 < (walkCutIdxs (M.varphi u v hlt haH) (I.apexCutSet M)).length),
          let w := M.varphi u v hlt haH
          let c := walkCutIdxs w (I.apexCutSet M)
          let i₁ := c[r]'(Nat.lt_of_succ_lt hr)
          let i₂ := c[r + 1]'hr
          have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
          have hi1_le : i₁ ≤ w.length := ((mem_walkCutIdxs_iff w _ i₁).mp (List.getElem_mem (Nat.lt_of_succ_lt hr))).1
          ((e.1 = subVertOf u v (subBase H) w i₁ ∧ e.2 = subVertOf u v (subBase H) w i₂) ∨
           (e.1 = subVertOf u v (subBase H) w i₂ ∧ e.2 = subVertOf u v (subBase H) w i₁)) ∧
          ((t = Sum.inl (u, v) ∧ ((i₁ = 0 ∧ w.support[0]'(by omega) ∉ I.A) ∨ (i₁ = 1 ∧ w.support[0]'(by omega) ∈ I.A))) ∨
           (∃ a ∈ I.A, a ∈ w.support.tail.dropLast ∧ t = Sum.inr a ∧ 0 < i₁ ∧ a = w.support[i₁ - 1]'(by omega))) := by
      intro e he
      have he_ef := Finset.mem_filter.mp he
      have he_ep := (Finset.mem_filter.mp he_ef.1).2
      have h1_notA : Mstar.phi e.1 ∉ I.A := (Finset.mem_filter.mp he_ef.2.1).2
      have h2_notA : Mstar.phi e.2 ∉ I.A := (Finset.mem_filter.mp he_ef.2.2).2
      obtain ⟨u, v, hlt, haH, r, hr, hpair⟩ := he_ep.2
      let w := M.varphi u v hlt haH
      let c := walkCutIdxs w (I.apexCutSet M)
      have hr_lt : r < c.length := Nat.lt_of_succ_lt hr
      let i₁ := c[r]'hr_lt
      let i₂ := c[r + 1]'hr
      have hi12 : i₁ < i₂ :=
        List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w _) r (r + 1) hr_lt hr (by omega)
      have hi2_le : i₂ ≤ w.length := ((mem_walkCutIdxs_iff w _ i₂).mp (List.getElem_mem hr)).1
      have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
      have hphi1 := subPhi_subVertOf M hlt haH (I.apexCutSet M) hr_lt
      have hphi2 := subPhi_subVertOf M hlt haH (I.apexCutSet M) hr
      have hi1_notA : w.support[i₁]'(by omega) ∉ I.A := by
        rw [← hphi1]
        rcases hpair with ⟨hA, _⟩ | ⟨_, hB⟩
        · rw [← hA]; exact h1_notA
        · rw [← hB]; exact h2_notA
      have hi2_notA : w.support[i₂]'(by omega) ∉ I.A := by
        rw [← hphi2]
        rcases hpair with ⟨_, hB⟩ | ⟨hA, _⟩
        · rw [← hB]; exact h2_notA
        · rw [← hA]; exact h1_notA
      have hnoA_mid : ∀ (k : ℕ) (hk : k ≤ w.length), i₁ ≤ k → k ≤ i₂ →
          w.support[k]'(by omega) ∉ I.A := by
        intro k hk hk1 hk2 hA
        rcases Nat.eq_or_lt_of_le hk1 with rfl | hk1'
        · exact hi1_notA hA
        · rcases Nat.eq_or_lt_of_le hk2 with rfl | hk2'
          · exact hi2_notA hA
          · have hkK : w.support[k]'(by omega) ∈ I.apexCutSet M := by
              refine Finset.mem_filter.mpr ⟨?_, fun hT => ?_, Or.inl hA⟩
              · have hp_mem : (u, v) ∈ H.graph.edgePairs := by
                  simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
                  exact ⟨⟨(H.graph.adj_verts u v haH).1, (H.graph.adj_verts u v haH).2⟩, hlt, haH⟩
                refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v), hp_mem, ?_⟩)
                rw [dite_eq_left_of_eq_true (eq_true (show u < v ∧ H.graph.adj.Adj u v from ⟨hlt, haH⟩)), List.mem_toFinset]
                exact List.getElem_mem _
              · obtain ⟨h, hh, heqh⟩ := Finset.mem_image.mp hT
                exact M.intern_avoid_branch u v hlt haH h hh (heqh.symm ▸ mem_tail_dropLast_of_getElem_u w (by omega) (by omega))
            exact walkCutIdxs_no_mem_between w (I.apexCutSet M) hr hk1' hk2'
              ((mem_walkCutIdxs_iff w _ k).mpr ⟨hk, Or.inr (Or.inr ⟨by omega, hkK⟩)⟩)
      have hp_mem : (u, v) ∈ H.graph.edgePairs := by
        simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(H.graph.adj_verts u v haH).1, (H.graph.adj_verts u v haH).2⟩, hlt, haH⟩
      by_cases hi1_0 : i₁ = 0
      · refine ⟨Sum.inl (u, v), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v), hp_mem, rfl⟩),
          u, v, hlt, haH, r, hr, hpair, Or.inl ⟨rfl, Or.inl ⟨hi1_0, ?_⟩⟩⟩
        have h0eq : w.support[0]'(by omega) = w.support[i₁]'(by omega) := by congr 1; omega
        rw [h0eq]; exact hi1_notA
      · have hi1_K : w.support[i₁]'(by omega) ∈ I.apexCutSet M := by
          rcases ((mem_walkCutIdxs_iff w _ i₁).mp (List.getElem_mem hr_lt)).2 with h0 | hL | ⟨_, hK⟩
          · exact absurd h0 hi1_0
          · omega
          · exact hK
        obtain ⟨a, haA, ha_adj⟩ := (Finset.mem_filter.mp hi1_K).2.2.resolve_left hi1_notA
        have hi1_pos : 0 < i₁ := Nat.pos_of_ne_zero hi1_0
        have hi1_lt : i₁ < (M.varphi u v hlt haH).length := Nat.lt_of_lt_of_le hi12 hi2_le
        have hleft_eq : a = w.support[i₁ - 1]'(by omega) := by
          rcases hreal_nbr_intern hlt haH hi1_pos hi1_lt ha_adj with hl | hr_e
          · exact hl
          · exact absurd (hr_e ▸ haA) (hnoA_mid (i₁ + 1) (by omega) (by omega) (by omega))
        by_cases hi1_1 : i₁ = 1
        · refine ⟨Sum.inl (u, v), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v), hp_mem, rfl⟩),
            u, v, hlt, haH, r, hr, hpair, Or.inl ⟨rfl, Or.inr ⟨hi1_1, ?_⟩⟩⟩
          have h0eq : w.support[0]'(by omega) = w.support[i₁ - 1]'(by omega) := by congr 1; omega
          rw [h0eq, ← hleft_eq]; exact haA
        · have ha_int : a ∈ w.support.tail.dropLast :=
            hleft_eq.symm ▸ mem_tail_dropLast_of_getElem_u w (by omega) (by omega)
          exact ⟨Sum.inr a, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haA, rfl⟩),
            u, v, hlt, haH, r, hr, hpair, Or.inr ⟨a, haA, ha_int, rfl, hi1_pos, hleft_eq⟩⟩
    let gE : ℕ × ℕ → (ℕ × ℕ) ⊕ ℕ := fun e => if h : e ∈ E0 then (htagE e h).choose else Sum.inr 0
    have hgE_maps : ∀ e ∈ E0, gE e ∈ codE := fun e he => by
      dsimp only [gE]; rw [dite_eq_left_of_eq_true (eq_true he)]; exact (htagE e he).choose_spec.1
    have hgE_inj : Set.InjOn gE E0 := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 : e₁ ∈ E0 := Finset.mem_coe.mp he₁
      have h2 : e₂ ∈ E0 := Finset.mem_coe.mp he₂
      dsimp only [gE] at heq
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
      obtain ⟨_, u₁, v₁, hlt₁, haH₁, r₁, hr₁, hpair₁, hc₁⟩ := (htagE e₁ h1).choose_spec
      obtain ⟨_, u₂, v₂, hlt₂, haH₂, r₂, hr₂, hpair₂, hc₂⟩ := (htagE e₂ h2).choose_spec
      rw [heq] at hc₁
      have h1lt := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
      have h2lt := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
      have hfin : u₁ = u₂ ∧ v₁ = v₂ ∧ r₁ = r₂ := by
        rcases hc₁ with ⟨ht1, h1s⟩ | ⟨a₁, _, ha1_i, ht1, hi1p, ha1_e⟩ <;>
          rcases hc₂ with ⟨ht2, h2s⟩ | ⟨a₂, _, ha2_i, ht2, hi2p, ha2_e⟩
        all_goals try (have hcon := ht1.symm.trans ht2; simp at hcon)
        · have huv : (u₁, v₁) = (u₂, v₂) := by have hcon := ht1.symm.trans ht2; injection hcon
          rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
          have hic_eq : (walkCutIdxs (M.varphi u₁ v₁ hlt₁ haH₁) (I.apexCutSet M))[r₁]'(Nat.lt_of_succ_lt hr₁) =
              (walkCutIdxs (M.varphi u₁ v₁ hlt₁ haH₁) (I.apexCutSet M))[r₂]'(Nat.lt_of_succ_lt hr₂) := by
            rcases h1s with ⟨h10, hA1⟩ | ⟨h11, hA1⟩ <;> rcases h2s with ⟨h20, hA2⟩ | ⟨h21, hA2⟩
            · omega
            · exact absurd hA2 hA1
            · exact absurd hA1 hA2
            · omega
          exact ⟨rfl, rfl, (List.Nodup.getElem_inj_iff (walkCutIdxs_nodup _ _)).mp hic_eq⟩
        · have haeq : a₁ = a₂ := by have hcon := ht1.symm.trans ht2; injection hcon
          have huv : (u₁, v₁) = (u₂, v₂) := by
            by_contra hne; exact M.intern_disjoint _ _ hlt₁ haH₁ _ _ hlt₂ haH₂ hne a₁ ha1_i (haeq ▸ ha2_i)
          rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
          have hkeq : (walkCutIdxs (M.varphi u₁ v₁ hlt₁ haH₁) (I.apexCutSet M))[r₁]'(Nat.lt_of_succ_lt hr₁) - 1 =
              (walkCutIdxs (M.varphi u₁ v₁ hlt₁ haH₁) (I.apexCutSet M))[r₂]'(Nat.lt_of_succ_lt hr₂) - 1 :=
            (List.Nodup.getElem_inj_iff (M.varphi_isPath _ _ hlt₁ haH₁).support_nodup).mp (ha1_e.symm.trans (haeq.trans ha2_e))
          have hic_eq : (walkCutIdxs (M.varphi u₁ v₁ hlt₁ haH₁) (I.apexCutSet M))[r₁]'(Nat.lt_of_succ_lt hr₁) =
              (walkCutIdxs (M.varphi u₁ v₁ hlt₁ haH₁) (I.apexCutSet M))[r₂]'(Nat.lt_of_succ_lt hr₂) := by omega
          exact ⟨rfl, rfl, (List.Nodup.getElem_inj_iff (walkCutIdxs_nodup _ _)).mp hic_eq⟩
      rcases hfin with ⟨rfl, rfl, rfl⟩
      rcases hpair₁ with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hpair₂ with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · exact Prod.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
      · omega
      · omega
      · exact Prod.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
    calc E0.card ≤ codE.card := Finset.card_le_card_of_injOn gE hgE_maps hgE_inj
      _ ≤ (H.graph.edgePairs.image Sum.inl).card + (I.A.image Sum.inr).card := Finset.card_union_le _ _
      _ ≤ H.graph.edgePairs.card + I.A.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ H.graph.edgePairs.card + I.t := Nat.add_le_add_left I.A_card _
  change V0.card + E0.card ≤ 3 * (I.δ_star + I.t)
  omega

/-- Every edge of `apexWitness M` incident to `I.A` has length 1 (`I.G.graph.adj.Adj`). -/
public theorem apexWitness_apex_edge_len_one (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) {a b : ℕ} (hab : a < b)
    (hadj : (I.apexGraph M).graph.adj.Adj a b)
    (hA : (I.apexWitness M).phi a ∈ I.A ∨ (I.apexWitness M).phi b ∈ I.A) :
    ((I.apexWitness M).varphi a b hab hadj).length = 1 ∧
    I.G.graph.adj.Adj ((I.apexWitness M).phi a) ((I.apexWitness M).phi b) := by
  classical
  obtain ⟨u, v, hlt, haH, r, hr, hpair, hPsub, hPhits, hPint, _, _⟩ :=
    subWitness_edge_spec M (I.apexCutSet_disj M) (I.apexCutSet_sub M) hab hadj
  let w := M.varphi u v hlt haH
  let c := walkCutIdxs w (I.apexCutSet M)
  have hr_lt : r < c.length := Nat.lt_of_succ_lt hr
  let i₁ := c[r]'hr_lt; let i₂ := c[r + 1]'hr
  have hi12 : i₁ < i₂ :=
    List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w _) r (r + 1) hr_lt hr (by omega)
  have hi2_le : i₂ ≤ w.length := ((mem_walkCutIdxs_iff w _ i₂).mp (List.getElem_mem hr)).1
  have hlen := SimpleGraph.Walk.length_support w
  have hphi1 := subPhi_subVertOf M hlt haH (I.apexCutSet M) hr_lt
  have hphi2 := subPhi_subVertOf M hlt haH (I.apexCutSet M) hr
  have hAi : w.support[i₁]'(by omega) ∈ I.A ∨ w.support[i₂]'(by omega) ∈ I.A := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hA with h | h
      · exact Or.inl (by unfold apexWitness at h; rw [subWitness_phi, hphi1] at h; exact h)
      · exact Or.inr (by unfold apexWitness at h; rw [subWitness_phi, hphi2] at h; exact h)
    · rcases hA with h | h
      · exact Or.inr (by unfold apexWitness at h; rw [subWitness_phi, hphi2] at h; exact h)
      · exact Or.inl (by unfold apexWitness at h; rw [subWitness_phi, hphi1] at h; exact h)
  have hstep1 : i₂ = i₁ + 1 := by
    by_contra hgt
    have hlt2 : i₁ + 1 < i₂ := by omega
    -- Either `w[i₁ + 1]` (if `w[i₁] ∈ A`) or `w[i₂ - 1]` (if `w[i₂] ∈ A`) lies in `I.apexCutSet M`!
    have hcontra : ∀ (k : ℕ) (hk : k ≤ w.length), i₁ < k → k < i₂ →
        (∃ a0 ∈ I.A, M.realization.adj.Adj a0 (w.support[k]'(by omega))) → False := by
      intro k hk hk1 hk2 hnbr
      have hnotT : w.support[k]'(by omega) ∉ M.terminals := fun hT => by
        obtain ⟨h', hh', heq'⟩ := Finset.mem_image.mp hT
        exact M.intern_avoid_branch u v hlt haH h' hh'
          (heq'.symm ▸ mem_tail_dropLast_of_getElem_u w (by omega) (by omega))
      have hp_mem : (u, v) ∈ H.graph.edgePairs := by
        simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(H.graph.adj_verts u v haH).1, (H.graph.adj_verts u v haH).2⟩, hlt, haH⟩
      have hmemR : w.support[k]'(by omega) ∈ M.realization.verts :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v), hp_mem, by
          rw [dite_eq_left_of_eq_true (eq_true (show u < v ∧ H.graph.adj.Adj u v from ⟨hlt, haH⟩)),
              List.mem_toFinset]; exact List.getElem_mem _⟩)
      have hmemK : w.support[k]'(by omega) ∈ I.apexCutSet M :=
        Finset.mem_filter.mpr ⟨hmemR, hnotT, Or.inr hnbr⟩
      exact walkCutIdxs_no_mem_between w (I.apexCutSet M) hr hk1 hk2
        ((mem_walkCutIdxs_iff w _ k).mpr ⟨hk, Or.inr (Or.inr ⟨by omega, hmemK⟩)⟩)
    rcases hAi with hA1 | hA2
    · exact hcontra (i₁ + 1) (by omega) (by omega) hlt2 ⟨w.support[i₁]'(by omega), hA1, (u, v), ⟨hlt, haH⟩,
        walk_step_mem_edges w (by omega)⟩
    · refine hcontra (i₂ - 1) (by omega) (by omega) (by omega) ⟨w.support[i₂]'(by omega), hA2, (u, v), ⟨hlt, haH⟩, ?_⟩
      have heq2 : i₂ - 1 + 1 = i₂ := by omega
      have hmem_e' : s(w.support[i₂ - 1]'(by omega), w.support[i₂]'(by omega)) ∈ w.edges := by
        simpa only [heq2] using walk_step_mem_edges w (i := i₂ - 1) (by omega)
      rwa [Sym2.eq_swap]
  -- Since `i₂ = i₁ + 1`, `P` has no internal vertices, so `P.length = 1`!
  let P := (I.apexWitness M).varphi a b hab hadj
  have hP_ne : (I.apexWitness M).phi a ≠ (I.apexWitness M).phi b := fun h => by
    have := (I.apexWitness M).phi_inj a ((I.apexGraph M).graph.adj_verts a b hadj).1
      b ((I.apexGraph M).graph.adj_verts a b hadj).2 h; omega
  exact walk_length_eq_one_of_no_intern P hP_ne fun c' hc'_int => by
    obtain ⟨k, _, hk1, hk2, _⟩ := hPint c' hc'_int
    dsimp only [i₁, i₂, c, w] at hstep1; omega

/-- Every edge of `apexWitness M` with neither endpoint in `I.A` avoids `I.A` completely. -/
public theorem apexWitness_nonA_edge_avoid_A (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) {a b : ℕ} (hab : a < b)
    (hadj : (I.apexGraph M).graph.adj.Adj a b)
    (haA : (I.apexWitness M).phi a ∉ I.A) (hbA : (I.apexWitness M).phi b ∉ I.A) :
    ∀ x ∈ ((I.apexWitness M).varphi a b hab hadj).support, x ∉ I.A := by
  classical
  intro x hx hxA
  by_cases hxa : x = (I.apexWitness M).phi a
  · exact haA (hxa ▸ hxA)
  · by_cases hxb : x = (I.apexWitness M).phi b
    · exact hbA (hxb ▸ hxA)
    · have hint := mem_intern_of_mem_support _ ((I.apexWitness M).varphi_isPath a b hab hadj) hx hxa hxb
      obtain ⟨u, v, hlt, haH, r, hr, _, _, _, hPint, _, _⟩ :=
        subWitness_edge_spec M (I.apexCutSet_disj M) (I.apexCutSet_sub M) hab hadj
      obtain ⟨k, hk, hk1, hk2, heqx⟩ := hPint x hint
      have hlen := SimpleGraph.Walk.length_support (M.varphi u v hlt haH)
      have hi2_le := ((mem_walkCutIdxs_iff (M.varphi u v hlt haH) _ _).mp (List.getElem_mem hr)).1
      have hnotT : x ∉ M.terminals := fun hT => by
        obtain ⟨h', hh', heq'⟩ := Finset.mem_image.mp hT
        exact M.intern_avoid_branch u v hlt haH h' hh'
          (heq'.symm ▸ heqx ▸ mem_tail_dropLast_of_getElem_u (M.varphi u v hlt haH) (by omega) (by omega))
      have hmemR : x ∈ M.realization.verts :=
        (subWitness_realization_eq M (I.apexCutSet_disj M) (I.apexCutSet_sub M)).1 ▸
          (by
            have hp_mem : (a, b) ∈ (I.apexGraph M).graph.edgePairs := by
              simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
              exact ⟨⟨((I.apexGraph M).graph.adj_verts a b hadj).1, ((I.apexGraph M).graph.adj_verts a b hadj).2⟩, hab, hadj⟩
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(a, b), hp_mem, ?_⟩)
            rw [dite_eq_left_of_eq_true (eq_true (show (a, b).1 < (a, b).2 ∧ (subGraph M (I.apexCutSet M)).graph.adj.Adj (a, b).1 (a, b).2 from ⟨hab, hadj⟩)),
                List.mem_toFinset]; exact hx)
      have hmemK : x ∈ I.apexCutSet M := Finset.mem_filter.mpr ⟨hmemR, hnotT, Or.inl hxA⟩
      exact walkCutIdxs_no_mem_between (M.varphi u v hlt haH) (I.apexCutSet M) hr hk1 hk2
        ((mem_walkCutIdxs_iff _ _ k).mpr ⟨hk, Or.inr (Or.inr ⟨by omega, heqx.symm ▸ hmemK⟩)⟩)

/-- If `M` is `(ℓ, d)`-terminal-free, then `apexWitness M` has no branch vertex in
`I.extRegion (W.frameBandVerts ℓ d)`. -/
public theorem apexWitness_termFree (I : FlpszInstance) {q ℓ d : ℕ}
    (W : Workspace I.D.plane (2 * q)) {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d M) :
    I.IsWitnessTermFree W ℓ d (I.apexWitness M) := by
  classical
  have hreal := subWitness_realization_eq M (I.apexCutSet_disj M) (I.apexCutSet_sub M)
  refine ⟨fun x hx hxU => ?_, fun a ha x hx => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hv with hvH | hvK
    · have hphi : (I.apexWitness M).phi v = M.phi v := by
        unfold apexWitness; rw [subWitness_phi]; unfold subPhi; rw [ite_eq_left_of_eq_true _ _ (eq_true hvH)]
      rw [hphi] at hxU
      exact htf.1 _ (Finset.mem_image.mpr ⟨v, hvH, rfl⟩) hxU
    · obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hvK
      have hphi : (I.apexWitness M).phi (subBase H + z) = z := by
        unfold apexWitness; rw [subWitness_phi]; unfold subPhi
        rw [ite_eq_right_of_eq_false _ _ (eq_false (subBase_add_not_mem z)), Nat.add_sub_cancel_left]
      rw [hphi] at hxU
      rcases (Finset.mem_filter.mp hzK).2.2 with hzA | ⟨a, haA, hadjA⟩
      · -- `z ∈ I.A` cannot lie in `I.extRegion (W.frameBandVerts ℓ d)`!
        rcases (I.mem_extRegion_iff (W.frameBandVerts ℓ d) z).mp hxU with hzW | ⟨F, hF, _, hzF⟩
        · exact (I.plane_verts_sub_G (W.verts_sub (W.frameBandVerts_sub_verts ℓ d hzW))).2 hzA
        · exact (I.flap_verts_sub_G hF hzF).2 hzA
      · exact htf.2 a haA z hxU hadjA
  · rw [show (I.apexWitness M).realization.adj = M.realization.adj from hreal.2]
    exact htf.2 a ha x hx

end FlpszInstance

/-! ## Part 3: Extension, Restriction, Claims 12.1–12.3, and Lemma 12.1 -/

namespace FlpszInstance

open Classical in
/-- Cut set `K_ext ⊆ W.frameVerts ℓ` for `extend` (`[FLPSZ, Definition 12.7]`):
vertices `z ∈ W.frameVerts ℓ` adjacent along some edge path of `I.repWitness M` to a vertex in
`I.diskExtVerts W (ℓ - 1)`. -/
@[expose] public noncomputable def extCutSet (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ : ℕ) {H : RootedGraph} (M : RootedTopoMinor H I.G) :
    Finset ℕ :=
  let M' := I.repWitness M
  (W.frameVerts ℓ).filter fun z =>
    ∃ (u v : ℕ) (hlt : u < v) (haH : H.graph.adj.Adj u v),
      let w := M'.varphi u v hlt haH
      ∃ (i : ℕ) (hi : i ≤ w.length),
        w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) = z ∧
        ((∃ h0 : 0 < i, w.support[i - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.diskExtVerts W (ℓ - 1)) ∨
         (∃ hL : i < w.length, w.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.diskExtVerts W (ℓ - 1)))

public theorem extCutSet_sub_real (I : FlpszInstance) {q ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) {H : RootedGraph} (M : RootedTopoMinor H I.G) :
    ∀ z ∈ I.extCutSet W ℓ M, z ∈ (I.apexWitness M).realization.verts := by
  classical
  intro z hz
  obtain ⟨_, u, v, hlt, haH, i, hi, rfl, _⟩ := Finset.mem_filter.mp hz
  have hz_rep : ((I.repWitness M).varphi u v hlt haH).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
      (M.varphi u v hlt haH).support :=
    (I.repWalk_props (M.varphi u v hlt haH)).1 _ (List.getElem_mem _)
  change ((I.repWitness M).varphi u v hlt haH).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
      (subWitness M (I.apexCutSet M) (I.apexCutSet_disj M) (I.apexCutSet_sub M)).realization.verts
  rw [(subWitness_realization_eq M (I.apexCutSet_disj M) (I.apexCutSet_sub M)).1]
  have hp_mem : (u, v) ∈ H.graph.edgePairs := by
    simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨(H.graph.adj_verts u v haH).1, (H.graph.adj_verts u v haH).2⟩, hlt, haH⟩
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v), hp_mem, ?_⟩)
  rw [dite_eq_left_of_eq_true (eq_true (show u < v ∧ H.graph.adj.Adj u v from ⟨hlt, haH⟩)),
      List.mem_toFinset]
  exact hz_rep

public theorem extCutSet_disj_term (I : FlpszInstance) {q ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ 3 M) :
    ∀ z ∈ I.extCutSet W ℓ M, z ∉ (I.apexWitness M).terminals := by
  classical
  intro z hz hT
  have hzF : z ∈ W.frameVerts ℓ := (Finset.mem_filter.mp hz).1
  have hzU : z ∈ I.extRegion (W.frameBandVerts ℓ 3) :=
    (I.mem_extRegion_iff _ z).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 z).mpr ⟨ℓ, by omega, by omega, hzF⟩))
  exact (I.apexWitness_termFree W M htf).1 z hT hzU

/-- The `(ℓ, η)`-extension rooted graph `Ĥ` (`[FLPSZ, Definition 12.7]`). -/
@[expose] public noncomputable def extendGraph (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ : ℕ) {H : RootedGraph} (M : RootedTopoMinor H I.G) :
    RootedGraph :=
  subGraph (I.apexWitness M) (I.extCutSet W ℓ M)

/-- The `(ℓ, η)`-extension witness `M_hat : RootedTopoMinor (I.extendGraph W ℓ M) I.G`. -/
@[expose] public noncomputable def extendWitness (I : FlpszInstance) {q ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ 3 M) :
    RootedTopoMinor (I.extendGraph W ℓ M) I.G :=
  subWitness (I.apexWitness M) (I.extCutSet W ℓ M) (I.extCutSet_disj_term W M htf)
    (I.extCutSet_sub_real W M)

/- Note: Any flap `F ∈ I.D.flaps` with a port in `W.diskVerts (ℓ - 1)` has ALL its ports in
`W.diskVerts ℓ`, because any two ports of `F` are adjacent in `I.D.plane` and by
`Workspace.frame_step_le_one` their frame indices differ by at most 1. -/

/-- Any flap `F ∈ I.D.flaps` having at least one port in `W.diskVerts (ℓ - 1)` (`1 ≤ ℓ`, `ℓ < q`)
has ALL its ports in `W.diskVerts ℓ`, hence `F.verts ⊆ I.diskExtVerts W ℓ`! (Because any two ports
of `F` are adjacent in `I.D.plane`, so by `W.frame_step_le_one` their frame indices differ by `≤ 1`.) -/
public theorem flap_sub_diskExtVerts_of_port_in_prev (I : FlpszInstance) {q ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {F : FinSimpleGraph} (hF : F ∈ I.D.flaps)
    {p : ℕ} (hp : p ∈ I.D.ports F) (hpD : p ∈ W.diskVerts (ℓ - 1)) :
    I.D.ports F ⊆ W.diskVerts ℓ ∧ F.verts ⊆ I.diskExtVerts W ℓ := by
  have hsub : I.D.ports F ⊆ W.diskVerts ℓ := by
    intro q' hq'
    by_cases heq : q' = p
    · subst heq; exact W.diskVerts_mono (by omega) hpD
    · have hadj : I.D.plane.adj.Adj p q' := I.flap_ports_adj hF hp hq' (Ne.symm heq)
      rcases (W.mem_diskVerts_iff (ℓ - 1) p).mp hpD with ⟨t₁, ht1, hp_fr⟩
      rcases (W.mem_frameVerts_iff t₁ p).mp hp_fr with ⟨i₁, j₁, hf₁, hc₁⟩
      rcases W.observation_10_1 i₁ j₁ hc₁ hadj with ⟨i₂, j₂, hcq, hdi, hdj⟩ | ⟨hbdy, hnotW⟩
      · obtain ⟨t₂, hf₂⟩ := Workspace.exists_inFrame_of_cell q i₂ j₂
        have hq_fr : q' ∈ W.frameVerts t₂ := (W.mem_frameVerts_iff t₂ q').mpr ⟨i₂, j₂, hf₂, hcq⟩
        have hstep := W.frame_step_le_one hp_fr hq_fr hadj
        exact (W.mem_diskVerts_iff ℓ q').mpr ⟨t₂, by omega, hq_fr⟩
      · exfalso
        -- `p ∈ W.cell i₁ j₁` with `t₁ ≤ ℓ - 1 < q - 1` cannot be on the boundary of `W`!
        rcases hf₁ with ⟨_, hc⟩
        rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
          rcases hbdy with h | h | h | h <;> omega
  refine ⟨hsub, fun x hx => (I.mem_diskExtVerts_iff W ℓ x).mpr (Or.inr ⟨F, hF, hsub, hx⟩)⟩

/-- Every `G \ A`-neighbor of a vertex in `I.diskExtVerts W (ℓ - 1)` (`1 ≤ ℓ < q`) lies in
`I.diskExtVerts W ℓ`. -/
public theorem diskExtVerts_step_G (I : FlpszInstance) {q ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {x y : ℕ} (hx : x ∈ I.diskExtVerts W (ℓ - 1)) (hyA : y ∉ I.A)
    (hadj : I.G.graph.adj.Adj x y) :
    y ∈ I.diskExtVerts W ℓ := by
  have hxA : x ∉ I.A := fun hA => I.diskExtVerts_disjoint_A W (ℓ - 1) (Finset.mem_inter.mpr ⟨hx, hA⟩)
  have hadj_GA : (I.G.graph.deleteVerts I.A).adj.Adj x y :=
    FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hadj, hxA, hyA⟩
  have hnotA' : x ∉ I.A'.verts := by
    intro hxA'
    rcases (I.mem_diskExtVerts_iff W (ℓ - 1) x).mp hx with hxD | ⟨F, hF, hsub, hxF⟩
    · exact I.not_mem_A'_of_mem_workspace W (W.diskVerts_sub_verts _ hxD) hxA'
    · have hxB' : x ∈ I.B'.verts := I.Bstar_verts ▸ (I.D.flaps_sub F hF).1 hxF
      have honC : I.D.plane.OnCycleVert I.D.outerCycle x :=
        (I.sep_eq_C x).mp (Finset.mem_inter.mpr ⟨hxA', hxB'⟩)
      have hxG0 : x ∈ I.D.G0.verts := by
        rw [I.D.G0_verts_eq, PlaneGraph.mem_verts_iff]
        rcases honC with ⟨c, _, hl⟩; exact ⟨c, hl⟩
      have hxP : x ∈ I.D.ports F := Finset.mem_inter.mpr ⟨hxF, hxG0⟩
      exact I.not_mem_A'_of_mem_workspace W (W.diskVerts_sub_verts _ (hsub hxP)) hxA'
  have hadj_B' : I.B'.adj.Adj x y := by
    rcases (I.sep.2.2.2.1 x y).mp hadj_GA with hA' | hB'
    · exact absurd (I.A'.adj_verts x y hA').1 hnotA'
    · exact hB'
  have hadj_Bs : I.Bstar.adj.Adj x y := I.B'_adj_le hadj_B'
  rcases I.D.edges_cover x y hadj_Bs with hG0 | ⟨F, hF, hFadj⟩
  · have hxG0 : x ∈ I.D.G0.verts := (I.D.G0.adj_verts x y hG0).1
    have hxD : x ∈ W.diskVerts (ℓ - 1) := (I.mem_diskExtVerts_of_mem_G0 W hxG0).mp hx
    have hpl : I.D.plane.adj.Adj x y := I.D.G0_adj_le_plane hG0
    rcases (W.mem_diskVerts_iff (ℓ - 1) x).mp hxD with ⟨t₁, ht1, hx_fr⟩
    rcases (W.mem_frameVerts_iff t₁ x).mp hx_fr with ⟨i₁, j₁, hf₁, hc₁⟩
    rcases W.observation_10_1 i₁ j₁ hc₁ hpl with ⟨i₂, j₂, hcy, _, _⟩ | ⟨hbdy, _⟩
    · obtain ⟨t₂, hf₂⟩ := Workspace.exists_inFrame_of_cell q i₂ j₂
      have hy_fr : y ∈ W.frameVerts t₂ := (W.mem_frameVerts_iff t₂ y).mpr ⟨i₂, j₂, hf₂, hcy⟩
      have hstep := W.frame_step_le_one hx_fr hy_fr hpl
      exact (I.mem_diskExtVerts_iff W ℓ y).mpr (Or.inl ((W.mem_diskVerts_iff ℓ y).mpr ⟨t₂, by omega, hy_fr⟩))
    · exfalso
      rcases hf₁ with ⟨_, hc⟩
      rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
        rcases hbdy with h | h | h | h <;> omega
  · have hxF : x ∈ F.verts := (F.adj_verts x y hFadj).1
    have hyF : y ∈ F.verts := (F.adj_verts x y hFadj).2
    by_cases hxG0 : x ∈ I.D.G0.verts
    · have hxD : x ∈ W.diskVerts (ℓ - 1) := (I.mem_diskExtVerts_of_mem_G0 W hxG0).mp hx
      exact (I.flap_sub_diskExtVerts_of_port_in_prev W hℓ1 hℓq hF
        (Finset.mem_inter.mpr ⟨hxF, hxG0⟩) hxD).2 hyF
    · have hxI : x ∈ I.D.interior F := Finset.mem_sdiff.mpr ⟨hxF, hxG0⟩
      rcases (I.mem_diskExtVerts_iff W (ℓ - 1) x).mp hx with hxD | ⟨F', hF', hsub', hxF'⟩
      · exact absurd (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.diskVerts_sub_verts _ hxD)) hxG0
      · have hxI' : x ∈ I.D.interior F' := Finset.mem_sdiff.mpr ⟨hxF', hxG0⟩
        have hFeq : F = F' := by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hF
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hF'
          by_cases hij : (⟨i, hi⟩ : Fin I.D.flaps.length) = ⟨j, hj⟩
          · cases hij; rfl
          · exfalso
            exact hxG0 (I.D.flaps_inter_G0 ⟨i, hi⟩ ⟨j, hj⟩ hij (Finset.mem_inter.mpr ⟨hxF, hxF'⟩))
        subst hFeq
        exact I.diskExtVerts_mono W (by omega)
          ((I.mem_diskExtVerts_iff W (ℓ - 1) y).mpr (Or.inr ⟨F, hF, hsub', hyF⟩))

/-- Stepping into `I.diskExtVerts W ℓ` from `I.diskExtVerts W (ℓ - 1)` along a `G \ A`-walk:
if `x ∈ I.diskExtVerts W (ℓ - 1)` and `y ∈ I.diskExtVerts W ℓ` is adjacent to `x` in `G \ A`,
then either `y ∈ I.diskExtVerts W (ℓ - 1)` OR `y ∈ W.frameVerts ℓ` OR `y ∈ I.D.interior F` for a
flap `F ∈ I.diskFlaps W ℓ` having a port in `W.frameVerts ℓ`. -/
private theorem mem_diskExtVerts_prev_or_frame_or_flap (I : FlpszInstance) {q ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ)
    {y : ℕ} (hy : y ∈ I.diskExtVerts W ℓ) :
    y ∈ I.diskExtVerts W (ℓ - 1) ∨ y ∈ W.frameVerts ℓ ∨
      ∃ F ∈ I.D.flaps, I.D.ports F ⊆ W.diskVerts ℓ ∧ y ∈ I.D.interior F ∧
        ∃ p ∈ I.D.ports F, p ∈ W.frameVerts ℓ := by
  rcases (I.mem_diskExtVerts_iff W ℓ y).mp hy with hyD | ⟨F, hF, hsub, hyF⟩
  · rcases (W.mem_diskVerts_iff ℓ y).mp hyD with ⟨t, ht, hy_fr⟩
    by_cases hteq : t = ℓ
    · subst hteq; exact Or.inr (Or.inl hy_fr)
    · exact Or.inl ((I.mem_diskExtVerts_iff W (ℓ - 1) y).mpr
        (Or.inl ((W.mem_diskVerts_iff (ℓ - 1) y).mpr ⟨t, by omega, hy_fr⟩)))
  · by_cases hyG0 : y ∈ I.D.G0.verts
    · have hyD : y ∈ W.diskVerts ℓ := hsub (Finset.mem_inter.mpr ⟨hyF, hyG0⟩)
      rcases (W.mem_diskVerts_iff ℓ y).mp hyD with ⟨t, ht, hy_fr⟩
      by_cases hteq : t = ℓ
      · subst hteq; exact Or.inr (Or.inl hy_fr)
      · exact Or.inl ((I.mem_diskExtVerts_iff W (ℓ - 1) y).mpr
          (Or.inl ((W.mem_diskVerts_iff (ℓ - 1) y).mpr ⟨t, by omega, hy_fr⟩)))
    · by_cases hsub' : I.D.ports F ⊆ W.diskVerts (ℓ - 1)
      · exact Or.inl ((I.mem_diskExtVerts_iff W (ℓ - 1) y).mpr (Or.inr ⟨F, hF, hsub', hyF⟩))
      · right; right
        have hex : ∃ p ∈ I.D.ports F, p ∉ W.diskVerts (ℓ - 1) := by
          by_contra hno; push Not at hno; exact hsub' hno
        obtain ⟨p, hpP, hpNot⟩ := hex
        rcases (W.mem_diskVerts_iff ℓ p).mp (hsub hpP) with ⟨t, ht, hp_fr⟩
        have hteq : t = ℓ := by
          by_contra hne; exact hpNot ((W.mem_diskVerts_iff (ℓ - 1) p).mpr ⟨t, by omega, hp_fr⟩)
        subst hteq
        exact ⟨F, hF, hsub, Finset.mem_sdiff.mpr ⟨hyF, hyG0⟩, p, hpP, hp_fr⟩

/-- Helper: every vertex `x ∈ W.frameVerts ℓ` appearing on `M.varphi u v` ALSO appears on
`(I.repWitness M).varphi u v`, and in an `(ℓ, η)`-untangled witness `M` (`1 ≤ ℓ < q`),
the `Frame[ℓ]` cut set `I.extCutSet W ℓ M` satisfies:
1. Every `z ∈ I.extCutSet W ℓ M` lies in a unique left/right cell `p_z ∈ I.usedFrameNooses W ℓ (I.repWitness M)`,
2. Distinct `z₁ ≠ z₂ ∈ I.extCutSet W ℓ M` lie in DISTINCT cells of `Frame[ℓ]`,
3. `(I.extCutSet W ℓ M).card ≤ η`. -/
public theorem extCutSet_props (I : FlpszInstance) {q ℓ η : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (hunt : I.IsWitnessUntangled W ℓ η M) :
    (∀ z ∈ I.extCutSet W ℓ M,
      ∃ i j : Fin (2 * q), Workspace.inFrame q ℓ i j ∧
        (Workspace.frameSide q ℓ i j = .left ∨ Workspace.frameSide q ℓ i j = .right) ∧
        z ∈ W.cell i j) ∧
    (∀ i j : Fin (2 * q), Workspace.inFrame q ℓ i j →
      ∀ z₁ ∈ I.extCutSet W ℓ M, ∀ z₂ ∈ I.extCutSet W ℓ M,
        z₁ ∈ W.cell i j → z₂ ∈ W.cell i j → z₁ = z₂) ∧
    (I.extCutSet W ℓ M).card ≤ η := by
  classical
  set M' := I.repWitness M
  obtain ⟨htf3, hcard_used, hlr_used, hseg_cov, hseg_uniq⟩ := hunt
  have hmem_lr : ∀ z ∈ I.extCutSet W ℓ M,
      ∃ i j : Fin (2 * q), Workspace.inFrame q ℓ i j ∧
        (Workspace.frameSide q ℓ i j = .left ∨ Workspace.frameSide q ℓ i j = .right) ∧
        z ∈ W.cell i j := by
    intro z hz
    obtain ⟨hzF, u, v, hlt, haH, i, hi, heqz, _⟩ := Finset.mem_filter.mp hz
    rcases (W.mem_frameVerts_iff ℓ z).mp hzF with ⟨ci, cj, hfr, hcz⟩
    have hused : I.IsUsedNoose W M' ci cj :=
      ⟨u, v, hlt, haH, z, heqz ▸ List.getElem_mem _, hcz⟩
    exact ⟨ci, cj, hfr, hlr_used ci cj hfr hused, hcz⟩
  have huniq : ∀ i j : Fin (2 * q), Workspace.inFrame q ℓ i j →
      ∀ z₁ ∈ I.extCutSet W ℓ M, ∀ z₂ ∈ I.extCutSet W ℓ M,
        z₁ ∈ W.cell i j → z₂ ∈ W.cell i j → z₁ = z₂ := by
    intro ci cj hfr z₁ hz₁ z₂ hz₂ hc₁ hc₂
    obtain ⟨hz1F, u₁, v₁, hlt₁, haH₁, k₁, hk₁, heqz₁, hnbr₁⟩ := Finset.mem_filter.mp hz₁
    obtain ⟨hz2F, u₂, v₂, hlt₂, haH₂, k₂, hk₂, heqz₂, hnbr₂⟩ := Finset.mem_filter.mp hz₂
    obtain ⟨a₁, b₁, ha1k, hk1b, hseg₁⟩ := hseg_cov u₁ v₁ hlt₁ haH₁ k₁ hk₁ (heqz₁.symm ▸ hz1F)
    obtain ⟨a₂, b₂, ha2k, hk2b, hseg₂⟩ := hseg_cov u₂ v₂ hlt₂ haH₂ k₂ hk₂ (heqz₂.symm ▸ hz2F)
    have hsame := hseg_uniq ci cj hfr (u₁, v₁) (u₂, v₂) a₁ b₁ a₂ b₂ hseg₁ hseg₂
      ⟨⟨hlt₁, haH₁⟩, k₁, hk₁, ha1k, hk1b, heqz₁.symm ▸ hc₁⟩
      ⟨⟨hlt₂, haH₂⟩, k₂, hk₂, ha2k, hk2b, heqz₂.symm ▸ hc₂⟩
    rcases hsame with ⟨he_eq, rfl, rfl⟩
    rcases Prod.mk.inj he_eq with ⟨rfl, rfl⟩
    -- Now `k₁` and `k₂` are BOTH cut indices in the SAME cell `(ci, cj)` of the SAME disk/dangling segment `[a₁, b₁]`!
    -- Show `k₁ = k₂`!
    let w := M'.varphi u₁ v₁ hlt₁ haH₁
    have hlen := SimpleGraph.Walk.length_support w
    have hnot_prev : ∀ {p : Fin (2 * q) × Fin (2 * q)} {x : ℕ},
        Workspace.inFrame q ℓ p.1 p.2 → x ∈ W.cell p.1 p.2 → x ∉ I.diskExtVerts W (ℓ - 1) := by
      intro p x hfp hcx hxP
      have hxG0 : x ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hcx)
      have hxD : x ∈ W.diskVerts (ℓ - 1) := (I.mem_diskExtVerts_of_mem_G0 W hxG0).mp hxP
      rcases (W.mem_diskVerts_iff (ℓ - 1) x).mp hxD with ⟨t, ht, hx_fr⟩
      exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hx_fr
        ((W.mem_frameVerts_iff ℓ x).mpr ⟨p.1, p.2, hfp, hcx⟩)
    have hget_eq : ∀ {m₁ m₂ : ℕ} (h1 : m₁ < w.support.length) (h2 : m₂ < w.support.length),
        m₁ = m₂ → w.support[m₁]'h1 = w.support[m₂]'h2 := by rintro _ _ _ _ rfl; rfl
    have hk_eq : k₁ = k₂ := by
      rcases hseg₁ with ⟨_, _, hab, hb, ⟨pu, pv, hpu, hpv, hpuv_ne, a', b', haa', ha'b', hb'b, h1, h2, h3⟩, ha_out, hb_out⟩ |
                        ⟨_, _, hab, hb, ⟨hbA, ha_out, pu, hpu, a', haa', ha'b, h1, h2⟩ | ⟨haA, hb_out, pv, hpv, b', hab', hb'b, h1, h2⟩⟩
      · -- Disk segment: a vertex in `[a₁, b₁]` in `W.cell ci cj` with a neighbor in `diskExtVerts (ℓ - 1)`
        -- MUST be `a'` (if `(ci, cj) = pu`) or `b'` (if `(ci, cj) = pv`)!
        have hloc : ∀ k (hk : k ≤ w.length), a₁ ≤ k → k ≤ b₁ →
            w.support[k]'(by omega) ∈ W.cell ci cj →
            ((∃ h0 : 0 < k, w.support[k - 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1)) ∨
             (∃ hL : k < w.length, w.support[k + 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1))) →
            (k = a' ∧ (ci, cj) = pu) ∨ (k = b' ∧ (ci, cj) = pv) := by
          intro k hk hak hkb hkc hnb
          by_cases hka : k ≤ a'
          · have hcp : (ci, cj) = pu := by
              by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hkc (h1 k hk hak hka)
            left; refine ⟨?_, hcp⟩
            by_contra hne
            have hk_lt : k < a' := by omega
            rcases hnb with ⟨h0, hprev⟩ | ⟨hL, hnext⟩
            · by_cases hka1 : k = a₁
              · rcases ha_out with ⟨_, hout⟩
                have := hget_eq (m₁ := k - 1) (m₂ := a₁ - 1) (by omega) (by omega) (by omega)
                exact hout (I.diskExtVerts_mono W (by omega) (this ▸ hprev))
              · exact hnot_prev hpu (h1 (k - 1) (by omega) (by omega) (by omega)) hprev
            · exact hnot_prev hpu (h1 (k + 1) (by omega) (by omega) (by omega)) hnext
          · by_cases hkb' : b' ≤ k
            · have hcp : (ci, cj) = pv := by
                by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hkc (h3 k hk hkb' hkb)
              right; refine ⟨?_, hcp⟩
              by_contra hne
              have hk_gt : b' < k := by omega
              rcases hnb with ⟨h0, hprev⟩ | ⟨hL, hnext⟩
              · exact hnot_prev hpv (h3 (k - 1) (by omega) (by omega) (by omega)) hprev
              · by_cases hkb1 : k = b₁
                · rcases hb_out with ⟨_, hout⟩
                  have := hget_eq (m₁ := k + 1) (m₂ := b₁ + 1) (by omega) (by omega) (by omega)
                  exact hout (I.diskExtVerts_mono W (by omega) (this ▸ hnext))
                · exact hnot_prev hpv (h3 (k + 1) (by omega) (by omega) (by omega)) hnext
            · exact absurd (h2 k hk (by omega) (by omega)) (hnot_prev (p := (ci, cj)) hfr hkc)
        rcases hloc k₁ hk₁ ha1k hk1b (heqz₁.symm ▸ hc₁) hnbr₁ with ⟨rfl, hA⟩ | ⟨rfl, hA⟩ <;>
          rcases hloc k₂ hk₂ ha2k hk2b (heqz₂.symm ▸ hc₂) hnbr₂ with ⟨rfl, hB⟩ | ⟨rfl, hB⟩
        · rfl
        · exact absurd (hA.symm.trans hB) hpuv_ne
        · exact absurd (hB.symm.trans hA) hpuv_ne
        · rfl
      · -- Dangling segment case 1: only `a'` can be a cut index!
        have hloc : ∀ k (hk : k ≤ w.length), a₁ ≤ k → k ≤ b₁ →
            w.support[k]'(by omega) ∈ W.cell ci cj →
            ((∃ h0 : 0 < k, w.support[k - 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1)) ∨
             (∃ hL : k < w.length, w.support[k + 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1))) →
            k = a' := by
          intro k hk hak hkb hkc hnb
          by_cases hka : k ≤ a'
          · by_contra hne
            rcases hnb with ⟨h0, hprev⟩ | ⟨hL, hnext⟩
            · by_cases hka1 : k = a₁
              · rcases ha_out with ⟨_, hout⟩
                have := hget_eq (m₁ := k - 1) (m₂ := a₁ - 1) (by omega) (by omega) (by omega)
                exact hout (I.diskExtVerts_mono W (by omega) (this ▸ hprev))
              · exact hnot_prev hpu (h1 (k - 1) (by omega) (by omega) (by omega)) hprev
            · exact hnot_prev hpu (h1 (k + 1) (by omega) (by omega) (by omega)) hnext
          · exact absurd (h2 k hk (by omega) hkb) (hnot_prev (p := (ci, cj)) hfr hkc)
        exact (hloc k₁ hk₁ ha1k hk1b (heqz₁.symm ▸ hc₁) hnbr₁).trans
          (hloc k₂ hk₂ ha2k hk2b (heqz₂.symm ▸ hc₂) hnbr₂).symm
      · -- Dangling segment case 2: only `b'` can be a cut index!
        have hloc : ∀ k (hk : k ≤ w.length), a₁ ≤ k → k ≤ b₁ →
            w.support[k]'(by omega) ∈ W.cell ci cj →
            ((∃ h0 : 0 < k, w.support[k - 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1)) ∨
             (∃ hL : k < w.length, w.support[k + 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1))) →
            k = b' := by
          intro k hk hak hkb hkc hnb
          by_cases hkb' : b' ≤ k
          · by_contra hne
            rcases hnb with ⟨h0, hprev⟩ | ⟨hL, hnext⟩
            · exact hnot_prev hpv (h2 (k - 1) (by omega) (by omega) (by omega)) hprev
            · by_cases hkb1 : k = b₁
              · rcases hb_out with ⟨_, hout⟩
                have := hget_eq (m₁ := k + 1) (m₂ := b₁ + 1) (by omega) (by omega) (by omega)
                exact hout (I.diskExtVerts_mono W (by omega) (this ▸ hnext))
              · exact hnot_prev hpv (h2 (k + 1) (by omega) (by omega) (by omega)) hnext
          · exact absurd (h1 k hk hak (by omega)) (hnot_prev (p := (ci, cj)) hfr hkc)
        exact (hloc k₁ hk₁ ha1k hk1b (heqz₁.symm ▸ hc₁) hnbr₁).trans
          (hloc k₂ hk₂ ha2k hk2b (heqz₂.symm ▸ hc₂) hnbr₂).symm
    have hk1_lt : k₁ < w.support.length := by have : k₁ ≤ w.length := hk₁; omega
    have hk2_lt : k₂ < w.support.length := by have : k₂ ≤ w.length := hk₂; omega
    exact heqz₁.symm.trans ((hget_eq hk1_lt hk2_lt hk_eq).trans heqz₂)
  have hcard : (I.extCutSet W ℓ M).card ≤ η := by
    have hq_pos : 0 < 2 * q := by omega
    let g : ℕ → Fin (2 * q) × Fin (2 * q) := fun z =>
      if h : z ∈ I.extCutSet W ℓ M then
        ((hmem_lr z h).choose, (hmem_lr z h).choose_spec.choose)
      else (⟨0, hq_pos⟩, ⟨0, hq_pos⟩)
    have hmaps : ∀ z ∈ I.extCutSet W ℓ M, g z ∈ I.usedFrameNooses W ℓ M' := by
      intro z hz
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hz)]
      obtain ⟨hfr, _, hcz⟩ := (hmem_lr z hz).choose_spec.choose_spec
      obtain ⟨_, u, v, hlt, haH, i, hi, heqz, _⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfr,
        u, v, hlt, haH, z, heqz ▸ List.getElem_mem _, hcz⟩
    have hinj : Set.InjOn g (I.extCutSet W ℓ M) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hz1 : z₁ ∈ I.extCutSet W ℓ M := Finset.mem_coe.mp hz₁
      have hz2 : z₂ ∈ I.extCutSet W ℓ M := Finset.mem_coe.mp hz₂
      dsimp only [g] at heq
      rw [dite_eq_left_of_eq_true (eq_true hz1), dite_eq_left_of_eq_true (eq_true hz2)] at heq
      obtain ⟨hfr1, _, hc1⟩ := (hmem_lr z₁ hz1).choose_spec.choose_spec
      obtain ⟨_, _, hc2⟩ := (hmem_lr z₂ hz2).choose_spec.choose_spec
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hc2' : z₂ ∈ W.cell (hmem_lr z₁ hz1).choose (hmem_lr z₁ hz1).choose_spec.choose := by
        have hp_eq : ((hmem_lr z₁ hz1).choose, (hmem_lr z₁ hz1).choose_spec.choose) =
            ((hmem_lr z₂ hz2).choose, (hmem_lr z₂ hz2).choose_spec.choose) := heq
        have : z₂ ∈ W.cell ((hmem_lr z₂ hz2).choose, (hmem_lr z₂ hz2).choose_spec.choose).1
            ((hmem_lr z₂ hz2).choose, (hmem_lr z₂ hz2).choose_spec.choose).2 := hc2
        rw [← hp_eq] at this; exact this
      exact huniq _ _ hfr1 z₁ hz1 z₂ hz2 hc1 hc2'
    exact le_trans (Finset.card_le_card_of_injOn g hmaps hinj) hcard_used
  exact ⟨hmem_lr, huniq, hcard⟩

/-- Order preservation of `repWalk` on `I.D.G0.verts`: if `w` is a simple `G`-path and
`k₁ < k₂ ≤ w.length` with `w[k₁], w[k₂] ∈ I.D.G0.verts`, then in `I.repWalk w` the index of
`w[k₁]` is strictly less than the index of `w[k₂]`. -/
private theorem repWalk_G0_order_s (I : FlpszInstance) {s t : ℕ}
    (w : I.G.graph.adj.Walk s t) (hw : w.IsPath)
    {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk2 : k₂ ≤ w.length)
    (hG1 : w.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts)
    (hG2 : w.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts)
    {r₁ r₂ : ℕ} (hr1 : r₁ ≤ (I.repWalk w).length) (hr2 : r₂ ≤ (I.repWalk w).length)
    (heq1 : (I.repWalk w).support[r₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            w.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (heq2 : (I.repWalk w).support[r₂]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            w.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega)) :
    r₁ < r₂ := by
  have hlen := SimpleGraph.Walk.length_support w
  have hlenR := SimpleGraph.Walk.length_support (I.repWalk w)
  let sl1 := walkSlice w 0 k₁ (Nat.zero_le _) (by omega)
  let sl2 := walkSlice w k₁ w.length (by omega) le_rfl
  let p : I.G.graph.adj.Walk s (w.support[k₁]'(by omega)) :=
    sl1.2.2.copy ((walkSlice_fst w 0 k₁ (Nat.zero_le _) (by omega)).trans (walk_support_zero w))
      (walkSlice_snd w 0 k₁ (Nat.zero_le _) (by omega))
  let q : I.G.graph.adj.Walk (w.support[k₁]'(by omega)) t :=
    sl2.2.2.copy (walkSlice_fst w k₁ w.length (by omega) le_rfl)
      ((walkSlice_snd w k₁ w.length (by omega) le_rfl).trans (walk_support_last w))
  have hw_eq : p.append q = w := by
    apply SimpleGraph.Walk.ext_support
    rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append]
    refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
    · simp only [p, q, sl1, sl2, List.length_append, List.length_dropLast,
        SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_copy, walkSlice_len]
      omega
    · have hp_len : p.support.length = k₁ + 1 := by
        simp only [p, sl1, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_copy, walkSlice_len]; omega
      by_cases hi : i < k₁
      · rw [List.getElem_append_left (by rw [List.length_dropLast, hp_len]; omega),
            List.getElem_dropLast]
        simp only [p, sl1, SimpleGraph.Walk.support_copy]
        simpa using walkSlice_getElem w 0 k₁ (Nat.zero_le _) (by omega) i (by omega)
      · rw [List.getElem_append_right (by rw [List.length_dropLast, hp_len]; omega)]
        simp only [q, sl2, SimpleGraph.Walk.support_copy, List.length_dropLast, hp_len, Nat.add_sub_cancel]
        have hws := walkSlice_getElem w k₁ w.length (by omega) le_rfl (i - k₁) (by omega)
        have hsub : k₁ + (i - k₁) = i := by omega
        simpa only [hsub] using hws
  have hrep_eq : I.repWalk w = (I.repWalk p).append (I.repWalk q) := by
    have := I.repWalk_append_of_mem_G0 p q hG1
    simpa only [hw_eq] using this
  have hrep_path : (I.repWalk w).IsPath := (I.repWalk_props w).2.2.1 hw
  have hsupp_eq : (I.repWalk w).support = (I.repWalk p).support.dropLast ++ (I.repWalk q).support := by
    rw [hrep_eq, SimpleGraph.Walk.support_append_eq_support_dropLast_append]
  have hnd := hrep_path.support_nodup
  have hr1_eq : r₁ = (I.repWalk p).length := by
    have hget_m : (I.repWalk w).support[(I.repWalk p).length]'(by
        have := congrArg List.length hsupp_eq
        simp only [List.length_append, List.length_dropLast, SimpleGraph.Walk.length_support] at this
        omega) = w.support[k₁]'(by omega) := by
      have hcast : (I.repWalk w).support[(I.repWalk p).length]'(by
          have := congrArg List.length hsupp_eq
          simp only [List.length_append, List.length_dropLast, SimpleGraph.Walk.length_support] at this
          omega) = ((I.repWalk p).support.dropLast ++ (I.repWalk q).support)[(I.repWalk p).length]'(by
          simp only [List.length_append, List.length_dropLast, SimpleGraph.Walk.length_support]; omega) := by
        simp only [hsupp_eq]
      rw [hcast, List.getElem_append_right (by rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega)]
      simp only [List.length_dropLast, SimpleGraph.Walk.length_support, Nat.add_sub_cancel, Nat.sub_self]
      exact walk_support_zero (I.repWalk q)
    exact (List.Nodup.getElem_inj_iff hnd).mp (heq1.trans hget_m.symm)
  have hk2_in_q : w.support[k₂]'(by omega) ∈ q.support := by
    simp only [q, sl2, SimpleGraph.Walk.support_copy]
    exact (mem_walkSlice_support_iff w k₁ w.length (by omega) le_rfl _).mpr ⟨k₂, hk2, by omega, hk2, rfl⟩
  have hk2_in_rq : w.support[k₂]'(by omega) ∈ (I.repWalk q).support :=
    (I.repWalk_props q).2.1 _ hk2_in_q hG2
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hk2_in_rq
  have hj_pos : 0 < j := by
    by_contra h0; have : j = 0 := by omega
    subst this; rw [walk_support_zero (I.repWalk q)] at hjeq
    have := (List.Nodup.getElem_inj_iff hw.support_nodup).mp hjeq; omega
  have hr2_eq : r₂ = (I.repWalk p).length + j := by
    have hget_2 : (I.repWalk w).support[(I.repWalk p).length + j]'(by
        have := congrArg List.length hsupp_eq
        simp only [List.length_append, List.length_dropLast, SimpleGraph.Walk.length_support] at this
        have := SimpleGraph.Walk.length_support (I.repWalk q); omega) = w.support[k₂]'(by omega) := by
      have hcast : (I.repWalk w).support[(I.repWalk p).length + j]'(by
          have := congrArg List.length hsupp_eq
          simp only [List.length_append, List.length_dropLast, SimpleGraph.Walk.length_support] at this
          have := SimpleGraph.Walk.length_support (I.repWalk q); omega) =
          ((I.repWalk p).support.dropLast ++ (I.repWalk q).support)[(I.repWalk p).length + j]'(by
          have := SimpleGraph.Walk.length_support (I.repWalk q)
          simp only [List.length_append, List.length_dropLast, SimpleGraph.Walk.length_support]; omega) := by
        simp only [hsupp_eq]
      rw [hcast, List.getElem_append_right (by rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega)]
      simp only [List.length_dropLast, SimpleGraph.Walk.length_support, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      exact hjeq
    exact (List.Nodup.getElem_inj_iff hnd).mp (heq2.trans hget_2.symm)
  omega

/-- Helper: in any `G \ A`-walk `w` that stays outside `W.frameVerts ℓ` before the end, if `w`
starts in `I.diskExtVerts W (ℓ - 1)` (`1 ≤ ℓ < q`), then EVERY vertex of `w` lies in
`I.diskExtVerts W ℓ`, and every non-end vertex lies in `I.diskExtVerts W (ℓ - 1)` or in
`I.D.interior F` for a flap `F ∈ I.diskFlaps W ℓ`. -/
private theorem G_walk_stays_in_diskExt (I : FlpszInstance) {q ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {s t : ℕ} (w : I.G.graph.adj.Walk s t)
    (hnoA : ∀ x ∈ w.support, x ∉ I.A)
    (hs : s ∈ I.diskExtVerts W (ℓ - 1))
    (hno_fr : ∀ k (hk : k < w.length),
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.frameVerts ℓ) :
    ∀ k (hk : k ≤ w.length),
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.diskExtVerts W ℓ ∧
      (k < w.length →
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.diskExtVerts W (ℓ - 1) ∨
        ∃ F ∈ I.D.flaps, I.D.ports F ⊆ W.diskVerts ℓ ∧
          w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.interior F) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = s := walk_support_zero w
    rw [h0]
    exact ⟨I.diskExtVerts_mono W (by omega) hs, fun _ => Or.inl hs⟩
  | succ k ih =>
    intro hk
    have hlen := SimpleGraph.Walk.length_support w
    obtain ⟨_, hprev_case⟩ := ih (by omega)
    have hadj : I.G.graph.adj.Adj (w.support[k]'(by omega)) (w.support[k + 1]'(by omega)) :=
      w.adj_of_mem_edges (walk_step_mem_edges w (by omega))
    have hnext_notA : w.support[k + 1]'(by omega) ∉ I.A := hnoA _ (List.getElem_mem _)
    have hnext_D : w.support[k + 1]'(by omega) ∈ I.diskExtVerts W ℓ := by
      rcases hprev_case (by omega) with hprev_p | ⟨F, hF, hsub, hprev_I⟩
      · exact I.diskExtVerts_step_G W hℓ1 hℓq hprev_p hnext_notA hadj
      · have hprev_notA : w.support[k]'(by omega) ∉ I.A := hnoA _ (List.getElem_mem _)
        have hGA : (I.G.graph.deleteVerts I.A).adj.Adj (w.support[k]'(by omega)) (w.support[k + 1]'(by omega)) :=
          FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hadj, hprev_notA, hnext_notA⟩
        have hprev_notG0 : w.support[k]'(by omega) ∉ I.D.G0.verts := (Finset.mem_sdiff.mp hprev_I).2
        have hnotA' : w.support[k]'(by omega) ∉ I.A'.verts := by
          intro hA'
          have hB' : w.support[k]'(by omega) ∈ I.B'.verts :=
            I.Bstar_verts ▸ (I.D.flaps_sub F hF).1 (Finset.mem_sdiff.mp hprev_I).1
          have honC := (I.sep_eq_C _).mp (Finset.mem_inter.mpr ⟨hA', hB'⟩)
          have hG0 : w.support[k]'(by omega) ∈ I.D.G0.verts := by
            rw [I.D.G0_verts_eq, PlaneGraph.mem_verts_iff]; rcases honC with ⟨c, _, hl⟩; exact ⟨c, hl⟩
          exact hprev_notG0 hG0
        have hBs : I.Bstar.adj.Adj (w.support[k]'(by omega)) (w.support[k + 1]'(by omega)) := by
          rcases (I.sep.2.2.2.1 _ _).mp hGA with hA' | hB'
          · exact absurd (I.A'.adj_verts _ _ hA').1 hnotA'
          · exact I.B'_adj_le hB'
        rcases I.D.edges_cover _ _ hBs with hG0 | ⟨F', hF', hF'adj⟩
        · exact absurd (I.D.G0.adj_verts _ _ hG0).1 hprev_notG0
        · have hFeq : F = F' := by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hF
            obtain ⟨j, hj, hF'_eq⟩ := List.mem_iff_getElem.mp hF'
            by_cases hij : (⟨i, hi⟩ : Fin I.D.flaps.length) = ⟨j, hj⟩
            · cases hij; exact hF'_eq
            · exfalso
              exact hprev_notG0 (I.D.flaps_inter_G0 ⟨i, hi⟩ ⟨j, hj⟩ hij
                (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hprev_I).1, hF'_eq ▸ (F'.adj_verts _ _ hF'adj).1⟩))
          subst hFeq
          exact (I.mem_diskExtVerts_iff W ℓ _).mpr (Or.inr ⟨F, hF, hsub, (F.adj_verts _ _ hF'adj).2⟩)
    refine ⟨hnext_D, fun hlt => ?_⟩
    rcases I.mem_diskExtVerts_prev_or_frame_or_flap W hℓ1 hnext_D with h1 | h2 | ⟨F, hF, hsub, hI, _⟩
    · exact Or.inl h1
    · exact absurd h2 (hno_fr (k + 1) hlt)
    · exact Or.inr ⟨F, hF, hsub, hI⟩

/-- Helper: if `w` is an edge path of an `(ℓ, 3)`-terminal-free witness `M`, and `w[g1] ∈ W.frameBandVerts ℓ 3`
has NO `G0` vertices between `g1` and `e_idx` (`g1 < e_idx`), then `w[e_idx]` lies in `I.extRegion (W.frameBandVerts ℓ 3)`. -/
private theorem nonG0_after_band_in_extRegion (I : FlpszInstance) {q ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf3 : I.IsWitnessTermFree W ℓ 3 M)
    {u v : ℕ} (hlt : u < v) (haH : H.graph.adj.Adj u v)
    {g1 e_idx : ℕ} (hg1 : g1 < e_idx) (he_le : e_idx ≤ (M.varphi u v hlt haH).length)
    (hg1_band : (M.varphi u v hlt haH).support[g1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ 3)
    (hno_G0 : ∀ m (hm : m ≤ (M.varphi u v hlt haH).length), g1 < m → m ≤ e_idx →
      (M.varphi u v hlt haH).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.D.G0.verts) :
    (M.varphi u v hlt haH).support[e_idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
      I.extRegion (W.frameBandVerts ℓ 3) := by
  let wG := M.varphi u v hlt haH
  have he_le' : e_idx ≤ wG.length := he_le
  have hlenG : wG.support.length = wG.length + 1 := SimpleGraph.Walk.length_support wG
  have hg1_G0 : wG.support[g1]'(by omega) ∈ I.D.G0.verts :=
    I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ 3 hg1_band)
  have hedge_wG : ∀ m (hm : m < wG.length),
      M.realization.adj.Adj (wG.support[m]'(by omega)) (wG.support[m + 1]'(by omega)) := fun m hm =>
    ⟨(u, v), ⟨hlt, haH⟩, walk_step_mem_edges wG hm⟩
  have hg1_U : wG.support[g1]'(by omega) ∈ I.extRegion (W.frameBandVerts ℓ 3) :=
    (I.mem_extRegion_iff _ _).mpr (Or.inl hg1_band)
  have hg1_next_notA : wG.support[g1 + 1]'(by omega) ∉ I.A := fun hA =>
    htf3.2 _ hA _ hg1_U (hedge_wG g1 (by omega)).symm
  have hg1_notA : wG.support[g1]'(by omega) ∉ I.A :=
    (I.plane_verts_sub_G (W.verts_sub (W.frameBandVerts_sub_verts ℓ 3 hg1_band))).2
  have hg1_notA' : wG.support[g1]'(by omega) ∉ I.A'.verts :=
    I.not_mem_A'_of_mem_workspace W (W.frameBandVerts_sub_verts ℓ 3 hg1_band)
  have hBs1 : I.Bstar.adj.Adj (wG.support[g1]'(by omega)) (wG.support[g1 + 1]'(by omega)) := by
    have hGA : (I.G.graph.deleteVerts I.A).adj.Adj _ _ :=
      FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨M.realization_le.2 (hedge_wG g1 (by omega)), hg1_notA, hg1_next_notA⟩
    rcases (I.sep.2.2.2.1 _ _).mp hGA with hA' | hB'
    · exact absurd (I.A'.adj_verts _ _ hA').1 hg1_notA'
    · exact I.B'_adj_le hB'
  obtain ⟨F, hF, hFadj1⟩ : ∃ F ∈ I.D.flaps, F.adj.Adj (wG.support[g1]'(by omega)) (wG.support[g1 + 1]'(by omega)) := by
    rcases I.D.edges_cover _ _ hBs1 with hG0 | hFl
    · exact absurd (I.D.G0.adj_verts _ _ hG0).2 (hno_G0 (g1 + 1) (by omega) (by omega) (by omega))
    · exact hFl
  have hF_sub_U : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ 3) := fun y hy =>
    (I.mem_extRegion_iff _ y).mpr (Or.inr ⟨F, hF, ⟨wG.support[g1]'(by omega),
      Finset.mem_inter.mpr ⟨(F.adj_verts _ _ hFadj1).1, hg1_band⟩⟩, hy⟩)
  have hstay : ∀ d (hd : g1 + 1 + d ≤ e_idx), wG.support[g1 + 1 + d]'(by omega) ∈ I.D.interior F := by
    intro d
    induction d with
    | zero =>
      intro _
      exact Finset.mem_sdiff.mpr ⟨(F.adj_verts _ _ hFadj1).2, hno_G0 (g1 + 1) (by omega) (by omega) (by omega)⟩
    | succ d' ihd =>
      intro hd
      have hcur := ihd (by omega)
      have hcur_notA : wG.support[g1 + 1 + d']'(by omega) ∉ I.A := (I.flap_verts_sub_G hF (Finset.mem_sdiff.mp hcur).1).2
      have hnxt_notA : wG.support[g1 + 1 + (d' + 1)]'(by omega) ∉ I.A := fun hA =>
        htf3.2 _ hA _ (hF_sub_U (Finset.mem_sdiff.mp hcur).1) (hedge_wG (g1 + 1 + d') (by omega)).symm
      have hcur_notA' : wG.support[g1 + 1 + d']'(by omega) ∉ I.A'.verts := fun hA' => by
        have hB' : wG.support[g1 + 1 + d']'(by omega) ∈ I.B'.verts := I.Bstar_verts ▸ (I.D.flaps_sub F hF).1 (Finset.mem_sdiff.mp hcur).1
        have honC := (I.sep_eq_C _).mp (Finset.mem_inter.mpr ⟨hA', hB'⟩)
        exact (Finset.mem_sdiff.mp hcur).2 (by rw [I.D.G0_verts_eq, PlaneGraph.mem_verts_iff]; rcases honC with ⟨c, _, hl⟩; exact ⟨c, hl⟩)
      have hBs : I.Bstar.adj.Adj (wG.support[g1 + 1 + d']'(by omega)) (wG.support[g1 + 1 + (d' + 1)]'(by omega)) := by
        have hGA : (I.G.graph.deleteVerts I.A).adj.Adj _ _ :=
          FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨M.realization_le.2 (hedge_wG (g1 + 1 + d') (by omega)), hcur_notA, hnxt_notA⟩
        rcases (I.sep.2.2.2.1 _ _).mp hGA with hA' | hB'
        · exact absurd (I.A'.adj_verts _ _ hA').1 hcur_notA'
        · exact I.B'_adj_le hB'
      rcases I.D.edges_cover _ _ hBs with hG0 | ⟨F', hF', hF'adj⟩
      · exact absurd (I.D.G0.adj_verts _ _ hG0).1 (Finset.mem_sdiff.mp hcur).2
      · have hFeq : F = F' := by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hF
          obtain ⟨j, hj, hF'_eq⟩ := List.mem_iff_getElem.mp hF'
          by_cases hij : (⟨i, hi⟩ : Fin I.D.flaps.length) = ⟨j, hj⟩
          · cases hij; exact hF'_eq
          · exfalso
            exact (Finset.mem_sdiff.mp hcur).2 (I.D.flaps_inter_G0 ⟨i, hi⟩ ⟨j, hj⟩ hij
              (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hcur).1, hF'_eq ▸ (F'.adj_verts _ _ hF'adj).1⟩))
        subst hFeq
        exact Finset.mem_sdiff.mpr ⟨(F.adj_verts _ _ hF'adj).2, hno_G0 _ (by omega) (by omega) hd⟩
  have hze_I : wG.support[e_idx]'(by omega) ∈ I.D.interior F := by
    have hst := hstay (e_idx - (g1 + 1)) (by omega)
    have hadd : g1 + 1 + (e_idx - (g1 + 1)) = e_idx := by omega
    simpa only [hadd] using hst
  exact hF_sub_U (Finset.mem_sdiff.mp hze_I).1

/-- Symmetric backward version of `nonG0_after_band_in_extRegion`: if `w[g1] ∈ W.frameBandVerts ℓ 3`
has NO `G0` vertices between `e_idx` and `g1` (`e_idx < g1`), then `w[e_idx]` lies in
`I.extRegion (W.frameBandVerts ℓ 3)`. -/
private theorem nonG0_before_band_in_extRegion (I : FlpszInstance) {q ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf3 : I.IsWitnessTermFree W ℓ 3 M)
    {u v : ℕ} (hlt : u < v) (haH : H.graph.adj.Adj u v)
    {e_idx g1 : ℕ} (hg1 : e_idx < g1) (hg1_le : g1 ≤ (M.varphi u v hlt haH).length)
    (hg1_band : (M.varphi u v hlt haH).support[g1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ 3)
    (hno_G0 : ∀ m (hm : m ≤ (M.varphi u v hlt haH).length), e_idx ≤ m → m < g1 →
      (M.varphi u v hlt haH).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.D.G0.verts) :
    (M.varphi u v hlt haH).support[e_idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
      I.extRegion (W.frameBandVerts ℓ 3) := by
  let wG := M.varphi u v hlt haH
  have hg1_le' : g1 ≤ wG.length := hg1_le
  have hlenG : wG.support.length = wG.length + 1 := SimpleGraph.Walk.length_support wG
  have hedge_wG : ∀ m (hm : m < wG.length),
      M.realization.adj.Adj (wG.support[m]'(by omega)) (wG.support[m + 1]'(by omega)) := fun m hm =>
    ⟨(u, v), ⟨hlt, haH⟩, walk_step_mem_edges wG hm⟩
  have hg1_U : wG.support[g1]'(by omega) ∈ I.extRegion (W.frameBandVerts ℓ 3) :=
    (I.mem_extRegion_iff _ _).mpr (Or.inl hg1_band)
  have hprev_adj : M.realization.adj.Adj (wG.support[g1]'(by omega)) (wG.support[g1 - 1]'(by omega)) := by
    have hadd : g1 - 1 + 1 = g1 := by omega
    have h := (hedge_wG (g1 - 1) (by omega)).symm
    simpa only [hadd] using h
  have hg1_prev_notA : wG.support[g1 - 1]'(by omega) ∉ I.A := fun hA =>
    htf3.2 _ hA _ hg1_U hprev_adj.symm
  have hg1_notA : wG.support[g1]'(by omega) ∉ I.A :=
    (I.plane_verts_sub_G (W.verts_sub (W.frameBandVerts_sub_verts ℓ 3 hg1_band))).2
  have hg1_notA' : wG.support[g1]'(by omega) ∉ I.A'.verts :=
    I.not_mem_A'_of_mem_workspace W (W.frameBandVerts_sub_verts ℓ 3 hg1_band)
  have hBs1 : I.Bstar.adj.Adj (wG.support[g1]'(by omega)) (wG.support[g1 - 1]'(by omega)) := by
    have hGA : (I.G.graph.deleteVerts I.A).adj.Adj _ _ :=
      FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨M.realization_le.2 hprev_adj, hg1_notA, hg1_prev_notA⟩
    rcases (I.sep.2.2.2.1 _ _).mp hGA with hA' | hB'
    · exact absurd (I.A'.adj_verts _ _ hA').1 hg1_notA'
    · exact I.B'_adj_le hB'
  obtain ⟨F, hF, hFadj1⟩ : ∃ F ∈ I.D.flaps, F.adj.Adj (wG.support[g1]'(by omega)) (wG.support[g1 - 1]'(by omega)) := by
    rcases I.D.edges_cover _ _ hBs1 with hG0 | hFl
    · exact absurd (I.D.G0.adj_verts _ _ hG0).2 (hno_G0 (g1 - 1) (by omega) (by omega) (by omega))
    · exact hFl
  have hF_sub_U : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ 3) := fun y hy =>
    (I.mem_extRegion_iff _ y).mpr (Or.inr ⟨F, hF, ⟨wG.support[g1]'(by omega),
      Finset.mem_inter.mpr ⟨(F.adj_verts _ _ hFadj1).1, hg1_band⟩⟩, hy⟩)
  have hstay : ∀ d (hd : e_idx + d ≤ g1 - 1), wG.support[g1 - 1 - d]'(by omega) ∈ I.D.interior F := by
    intro d
    induction d with
    | zero =>
      intro _
      exact Finset.mem_sdiff.mpr ⟨(F.adj_verts _ _ hFadj1).2, hno_G0 (g1 - 1) (by omega) (by omega) (by omega)⟩
    | succ d' ihd =>
      intro hd
      have hcur := ihd (by omega)
      have hstep_adj : M.realization.adj.Adj (wG.support[g1 - 1 - d']'(by omega)) (wG.support[g1 - 1 - (d' + 1)]'(by omega)) := by
        have hadd : g1 - 1 - (d' + 1) + 1 = g1 - 1 - d' := by omega
        have h := (hedge_wG (g1 - 1 - (d' + 1)) (by omega)).symm
        simpa only [hadd] using h
      have hcur_notA : wG.support[g1 - 1 - d']'(by omega) ∉ I.A := (I.flap_verts_sub_G hF (Finset.mem_sdiff.mp hcur).1).2
      have hnxt_notA : wG.support[g1 - 1 - (d' + 1)]'(by omega) ∉ I.A := fun hA =>
        htf3.2 _ hA _ (hF_sub_U (Finset.mem_sdiff.mp hcur).1) hstep_adj.symm
      have hcur_notA' : wG.support[g1 - 1 - d']'(by omega) ∉ I.A'.verts := fun hA' => by
        have hB' : wG.support[g1 - 1 - d']'(by omega) ∈ I.B'.verts := I.Bstar_verts ▸ (I.D.flaps_sub F hF).1 (Finset.mem_sdiff.mp hcur).1
        have honC := (I.sep_eq_C _).mp (Finset.mem_inter.mpr ⟨hA', hB'⟩)
        exact (Finset.mem_sdiff.mp hcur).2 (by rw [I.D.G0_verts_eq, PlaneGraph.mem_verts_iff]; rcases honC with ⟨c, _, hl⟩; exact ⟨c, hl⟩)
      have hBs : I.Bstar.adj.Adj (wG.support[g1 - 1 - d']'(by omega)) (wG.support[g1 - 1 - (d' + 1)]'(by omega)) := by
        have hGA : (I.G.graph.deleteVerts I.A).adj.Adj _ _ :=
          FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨M.realization_le.2 hstep_adj, hcur_notA, hnxt_notA⟩
        rcases (I.sep.2.2.2.1 _ _).mp hGA with hA' | hB'
        · exact absurd (I.A'.adj_verts _ _ hA').1 hcur_notA'
        · exact I.B'_adj_le hB'
      rcases I.D.edges_cover _ _ hBs with hG0 | ⟨F', hF', hF'adj⟩
      · exact absurd (I.D.G0.adj_verts _ _ hG0).1 (Finset.mem_sdiff.mp hcur).2
      · have hFeq : F = F' := by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hF
          obtain ⟨j, hj, hF'_eq⟩ := List.mem_iff_getElem.mp hF'
          by_cases hij : (⟨i, hi⟩ : Fin I.D.flaps.length) = ⟨j, hj⟩
          · cases hij; exact hF'_eq
          · exfalso
            exact (Finset.mem_sdiff.mp hcur).2 (I.D.flaps_inter_G0 ⟨i, hi⟩ ⟨j, hj⟩ hij
              (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hcur).1, hF'_eq ▸ (F'.adj_verts _ _ hF'adj).1⟩))
        subst hFeq
        exact Finset.mem_sdiff.mpr ⟨(F.adj_verts _ _ hF'adj).2, hno_G0 _ (by omega) (by omega) (by omega)⟩
  have hze_I : wG.support[e_idx]'(by omega) ∈ I.D.interior F := by
    have hst := hstay (g1 - 1 - e_idx) (by omega)
    have hsub : g1 - 1 - (g1 - 1 - e_idx) = e_idx := by omega
    simpa only [hsub] using hst
  exact hF_sub_U (Finset.mem_sdiff.mp hze_I).1

/-- Helper: any simple subpath `P` whose vertices and edges lie in a simple path `wG` occupies a
contiguous index interval `[i₀, j₀]` of `wG`. -/
private theorem subpath_interval_in_walk {G : FinSimpleGraph} {a b s t : ℕ}
    (wG : G.adj.Walk s t) (hwG : wG.IsPath)
    (P : G.adj.Walk a b) (hP : P.IsPath) (hne : a ≠ b)
    (hV : ∀ x ∈ P.support, x ∈ wG.support)
    (hE : ∀ e ∈ P.edges, e ∈ wG.edges) :
    ∃ (i₀ j₀ : ℕ) (hij : i₀ < j₀) (hj : j₀ ≤ wG.length),
      (∀ x, x ∈ P.support ↔ ∃ (k : ℕ) (hk : k ≤ wG.length), i₀ ≤ k ∧ k ≤ j₀ ∧
        wG.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∧
      ((wG.support[i₀]'(by rw [SimpleGraph.Walk.length_support]; omega) = a ∧
        wG.support[j₀]'(by rw [SimpleGraph.Walk.length_support]; omega) = b) ∨
       (wG.support[i₀]'(by rw [SimpleGraph.Walk.length_support]; omega) = b ∧
        wG.support[j₀]'(by rw [SimpleGraph.Walk.length_support]; omega) = a)) := by
  classical
  have hlenG := SimpleGraph.Walk.length_support wG
  obtain ⟨ia, hia, heqa⟩ := List.mem_iff_getElem.mp (hV _ P.start_mem_support)
  obtain ⟨ib, hib, heqb⟩ := List.mem_iff_getElem.mp (hV _ P.end_mem_support)
  have hia_ne_ib : ia ≠ ib := fun h => hne (by rw [← heqa, ← heqb]; congr 1)
  let i₀ := min ia ib; let j₀ := max ia ib
  have hij : i₀ < j₀ := by dsimp only [i₀, j₀]; omega
  have hj : j₀ ≤ wG.length := by dsimp only [j₀]; omega
  have hidx_of : ∀ x ∈ P.support, ∃ (k : ℕ) (hk : k ≤ wG.length), wG.support[k]'(by omega) = x := fun x hx => by
    obtain ⟨k, hk, heqk⟩ := List.mem_iff_getElem.mp (hV x hx); exact ⟨k, by omega, heqk⟩
  have hstep_1 : ∀ {x y : ℕ}, s(x, y) ∈ P.edges →
      ∀ kx ky (hkx : kx ≤ wG.length) (hky : ky ≤ wG.length),
        wG.support[kx]'(by omega) = x → wG.support[ky]'(by omega) = y →
        ky = kx + 1 ∨ kx = ky + 1 := by
    intro x y hxy kx ky hkx hky hx hy
    obtain ⟨m, hm, hme⟩ := List.mem_iff_getElem.mp (hE _ hxy)
    have hm_lt : m < wG.length := by rwa [SimpleGraph.Walk.length_edges] at hm
    have hge : wG.edges[m]'hm = s(wG.support[m]'(by omega), wG.support[m + 1]'(by omega)) :=
      walk_edges_getElem_eq wG hm_lt
    rw [hge] at hme
    rcases Sym2.eq_iff.mp hme.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := (List.Nodup.getElem_inj_iff hwG.support_nodup).mp (hx.trans h1)
      have := (List.Nodup.getElem_inj_iff hwG.support_nodup).mp (hy.trans h2); omega
    · have := (List.Nodup.getElem_inj_iff hwG.support_nodup).mp (hx.trans h1)
      have := (List.Nodup.getElem_inj_iff hwG.support_nodup).mp (hy.trans h2); omega
  have hP_in_Icc : ∀ x ∈ P.support, ∃ (k : ℕ) (hk : k ≤ wG.length), i₀ ≤ k ∧ k ≤ j₀ ∧ wG.support[k]'(by omega) = x := by
    intro x hx
    obtain ⟨k, hk, heqk⟩ := hidx_of x hx
    refine ⟨k, hk, ?_, ?_, heqk⟩
    · by_contra hlt_i0
      let S_idx := (Finset.range (wG.length + 1)).filter fun m =>
        ∃ hm : m ≤ wG.length, wG.support[m]'(by omega) ∈ P.support
      have hS_ne : S_idx.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, heqk.symm ▸ hx⟩⟩
      let m0 := S_idx.min' hS_ne
      have hm0_le : m0 ≤ k := Finset.min'_le S_idx k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, heqk.symm ▸ hx⟩)
      obtain ⟨hm0_w, hm0_P⟩ := (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).2
      obtain ⟨idxP, hidxP, hidxP_eq⟩ := List.mem_iff_getElem.mp hm0_P
      have hP_len := SimpleGraph.Walk.length_support P
      have hidxP_ne0 : idxP ≠ 0 := fun h => by
        subst h; rw [walk_support_zero P] at hidxP_eq
        have := (List.Nodup.getElem_inj_iff hwG.support_nodup).mp (heqa.trans hidxP_eq); omega
      have hidxP_neL : idxP ≠ P.length := fun h => by
        subst h; rw [walk_support_last P] at hidxP_eq
        have := (List.Nodup.getElem_inj_iff hwG.support_nodup).mp (heqb.trans hidxP_eq); omega
      have he1 : s(P.support[idxP - 1]'(by omega), P.support[idxP]'hidxP) ∈ P.edges := by
        have hadd : idxP - 1 + 1 = idxP := by omega
        simpa only [hadd] using walk_step_mem_edges P (i := idxP - 1) (by omega)
      have he2 : s(P.support[idxP]'hidxP, P.support[idxP + 1]'(by omega)) ∈ P.edges :=
        walk_step_mem_edges P (i := idxP) (by omega)
      obtain ⟨kL, hkL, heqL⟩ := hidx_of _ (List.getElem_mem (show idxP - 1 < P.support.length by omega))
      obtain ⟨kR, hkR, heqR⟩ := hidx_of _ (List.getElem_mem (show idxP + 1 < P.support.length by omega))
      have hkL_ge : m0 ≤ kL := Finset.min'_le S_idx kL (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkL, heqL.symm ▸ List.getElem_mem _⟩)
      have hkR_ge : m0 ≤ kR := Finset.min'_le S_idx kR (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkR, heqR.symm ▸ List.getElem_mem _⟩)
      have hsL := hstep_1 he1 kL m0 hkL hm0_w heqL hidxP_eq.symm
      have hsR := hstep_1 he2 m0 kR hm0_w hkR hidxP_eq.symm heqR
      have hkLR : kL = kR := by omega
      have hp_eq : P.support[idxP - 1]'(by omega) = P.support[idxP + 1]'(by omega) := by
        rw [← heqL, ← heqR]; congr 1
      have := (List.Nodup.getElem_inj_iff hP.support_nodup).mp hp_eq; omega
    · by_contra hgt_j0
      let S_idx := (Finset.range (wG.length + 1)).filter fun m =>
        ∃ hm : m ≤ wG.length, wG.support[m]'(by omega) ∈ P.support
      have hS_ne : S_idx.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, heqk.symm ▸ hx⟩⟩
      let m0 := S_idx.max' hS_ne
      have hm0_ge : k ≤ m0 := Finset.le_max' S_idx k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, heqk.symm ▸ hx⟩)
      obtain ⟨hm0_w, hm0_P⟩ := (Finset.mem_filter.mp (Finset.max'_mem S_idx hS_ne)).2
      obtain ⟨idxP, hidxP, hidxP_eq⟩ := List.mem_iff_getElem.mp hm0_P
      have hP_len := SimpleGraph.Walk.length_support P
      have hidxP_ne0 : idxP ≠ 0 := fun h => by
        subst h; rw [walk_support_zero P] at hidxP_eq
        have := (List.Nodup.getElem_inj_iff hwG.support_nodup).mp (heqa.trans hidxP_eq); omega
      have hidxP_neL : idxP ≠ P.length := fun h => by
        subst h; rw [walk_support_last P] at hidxP_eq
        have := (List.Nodup.getElem_inj_iff hwG.support_nodup).mp (heqb.trans hidxP_eq); omega
      have he1 : s(P.support[idxP - 1]'(by omega), P.support[idxP]'hidxP) ∈ P.edges := by
        have hadd : idxP - 1 + 1 = idxP := by omega
        simpa only [hadd] using walk_step_mem_edges P (i := idxP - 1) (by omega)
      have he2 : s(P.support[idxP]'hidxP, P.support[idxP + 1]'(by omega)) ∈ P.edges :=
        walk_step_mem_edges P (i := idxP) (by omega)
      obtain ⟨kL, hkL, heqL⟩ := hidx_of _ (List.getElem_mem (show idxP - 1 < P.support.length by omega))
      obtain ⟨kR, hkR, heqR⟩ := hidx_of _ (List.getElem_mem (show idxP + 1 < P.support.length by omega))
      have hkL_le : kL ≤ m0 := Finset.le_max' S_idx kL (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkL, heqL.symm ▸ List.getElem_mem _⟩)
      have hkR_le : kR ≤ m0 := Finset.le_max' S_idx kR (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkR, heqR.symm ▸ List.getElem_mem _⟩)
      have hsL := hstep_1 he1 kL m0 hkL hm0_w heqL hidxP_eq.symm
      have hsR := hstep_1 he2 m0 kR hm0_w hkR hidxP_eq.symm heqR
      have hkLR : kL = kR := by omega
      have hp_eq : P.support[idxP - 1]'(by omega) = P.support[idxP + 1]'(by omega) := by
        rw [← heqL, ← heqR]; congr 1
      have := (List.Nodup.getElem_inj_iff hP.support_nodup).mp hp_eq; omega
  have hIcc_in_P : ∀ k (hk : k ≤ wG.length), i₀ ≤ k → k ≤ j₀ → wG.support[k]'(by omega) ∈ P.support := by
    intro k hk hk1 hk2
    have hstep_walk : ∀ {p' q' : ℕ} (Q : G.adj.Walk p' q'),
        (∀ x ∈ Q.support, ∃ (m : ℕ) (hm : m ≤ wG.length), wG.support[m]'(by omega) = x) →
        (∀ e ∈ Q.edges, e ∈ P.edges) →
        ∀ mp mq (hmp : mp ≤ wG.length) (hmq : mq ≤ wG.length),
          wG.support[mp]'(by omega) = p' → wG.support[mq]'(by omega) = q' →
          ((mp ≤ k ∧ k ≤ mq) ∨ (mq ≤ k ∧ k ≤ mp)) → wG.support[k]'(by omega) ∈ Q.support := by
      intro p' q' Q
      induction Q with
      | nil =>
        intro _ _ mp mq hmp hmq hp hq _
        have := (List.Nodup.getElem_inj_iff hwG.support_nodup).mp (hp.trans hq.symm)
        have hkeq : k = mp := by omega
        subst hkeq; rw [hp]; simp
      | @cons p' c' q' _ rest ih =>
        intro hQ hQe mp mq hmp hmq hp hq _
        by_cases hkeq : k = mp
        · subst hkeq; rw [hp]; simp
        · obtain ⟨mc, hmc, hc⟩ := hQ c' (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support)
          have hs := hstep_1 (hQe s(p', c') (by simp)) mp mc hmp hmc hp hc
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (ih (fun x hx => hQ x (List.mem_cons_of_mem _ hx))
            (fun e he => hQe e (List.mem_cons_of_mem _ he)) mc mq hmc hmq hc hq (by omega))
    exact hstep_walk P hidx_of (fun _ h => h) ia ib (by omega) (by omega) heqa heqb (by dsimp only [i₀, j₀] at hk1 hk2; omega)
  refine ⟨i₀, j₀, hij, hj, fun x => ⟨hP_in_Icc x, fun ⟨k, hk, h1, h2, hkx⟩ => hkx ▸ hIcc_in_P k hk h1 h2⟩, ?_⟩
  rcases le_total ia ib with hle | hle
  · left; exact ⟨by convert heqa using 2; exact min_eq_left hle, by convert heqb using 2; exact max_eq_right hle⟩
  · right; exact ⟨by convert heqb using 2; exact min_eq_right hle, by convert heqa using 2; exact max_eq_left hle⟩

/-- **Claim 12.1 + Outside-Edge Dichotomy** (`[FLPSZ, Claim 12.1]`):
In an `(ℓ, η)`-untangled witness `M` (`1 ≤ ℓ < q`), every edge `{a, b}` of `Ĥ = I.extendGraph W ℓ M`
is EITHER an **inside edge** (both endpoints and entire physical walk in `I.diskExtVerts W ℓ`, all
internal vertices of `I.repWalk P` in `I.diskExtVerts W (ℓ - 1)`), OR a length-1 **apex edge**, OR
an **outside edge** (entire walk disjoint from `I.diskExtVerts W (ℓ - 1)` and every `Frame[ℓ]`
vertex sharing its cell with `Mhat.phi a` or `Mhat.phi b`). -/
public theorem extendWitness_edge_dichotomy (I : FlpszInstance) {q ℓ η : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (hunt : I.IsWitnessUntangled W ℓ η M)
    {a b : ℕ} (hab : a < b) (hadj : (I.extendGraph W ℓ M).graph.adj.Adj a b) :
    let Mhat := I.extendWitness W M hunt.1
    let P := Mhat.varphi a b hab hadj
    (Mhat.phi a ∈ I.diskExtVerts W ℓ ∧ Mhat.phi b ∈ I.diskExtVerts W ℓ ∧
      (∀ x ∈ P.support, x ∈ I.diskExtVerts W ℓ) ∧
      (∀ x ∈ (I.repWalk P).support, x ≠ Mhat.phi a → x ≠ Mhat.phi b → x ∈ I.diskExtVerts W (ℓ - 1))) ∨
    ((Mhat.phi a ∈ I.A ∨ Mhat.phi b ∈ I.A) ∧ P.length = 1 ∧
      I.G.graph.adj.Adj (Mhat.phi a) (Mhat.phi b)) ∨
    (Mhat.phi a ∉ I.A ∧ Mhat.phi b ∉ I.A ∧
      (∀ x ∈ P.support, x ∉ I.diskExtVerts W (ℓ - 1)) ∧
      (∀ x ∈ P.support, x ∈ W.frameVerts ℓ →
        (∃ i j, Workspace.inFrame q ℓ i j ∧ Mhat.phi a ∈ W.cell i j ∧ x ∈ W.cell i j) ∨
        (∃ i j, Workspace.inFrame q ℓ i j ∧ Mhat.phi b ∈ W.cell i j ∧ x ∈ W.cell i j))) := by
  classical
  set Mstar := I.apexWitness M
  set Mhat := I.extendWitness W M hunt.1
  set P := Mhat.varphi a b hab hadj
  set M' := I.repWitness M
  have htf3 := hunt.1
  have hseg_cov := hunt.2.2.2.1
  have htf_star := I.apexWitness_termFree W M htf3
  obtain ⟨us, vs, hus, has, rs, hrs, hpair_s, hPsub, _, hPint, hPedges, _⟩ :=
    subWitness_edge_spec Mstar (I.extCutSet_disj_term W M htf3) (I.extCutSet_sub_real W M) hab hadj
  by_cases hA_parent : Mstar.phi us ∈ I.A ∨ Mstar.phi vs ∈ I.A
  · right; left
    obtain ⟨hlen1, hadjG⟩ := I.apexWitness_apex_edge_len_one M hus has hA_parent
    have hne_phi : Mstar.phi us ≠ Mstar.phi vs := fun h => by
      have := Mstar.phi_inj _ ((I.apexGraph M).graph.adj_verts _ _ has).1
        _ ((I.apexGraph M).graph.adj_verts _ _ has).2 h; omega
    have hc_len : (walkCutIdxs (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M)).length = 2 := by
      have hge := walkCutIdxs_length_ge_two (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M) hne_phi
      have hle : (walkCutIdxs (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M)).length ≤ 2 := by
        unfold walkCutIdxs
        calc ((List.range ((Mstar.varphi us vs hus has).length + 1)).filter _).length
            ≤ (List.range ((Mstar.varphi us vs hus has).length + 1)).length := List.length_filter_le _ _
          _ = 2 := by rw [List.length_range, hlen1]
      omega
    have hrs0 : rs = 0 := by omega
    subst hrs0
    have h0 := walkCutIdxs_getElem_zero (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M) hne_phi
    have h1 : (walkCutIdxs (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M))[1]'hrs = 1 := by
      have hlast := walkCutIdxs_getElem_last (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M) hne_phi
      have hidx : (walkCutIdxs (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M))[1]'hrs =
          (walkCutIdxs (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M))[(walkCutIdxs (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M)).length - 1]'(by omega) := by
        congr 1; omega
      rw [hidx, hlast, hlen1]
    have hab_eq : (a = us ∧ b = vs) ∨ (a = vs ∧ b = us) := by
      rcases hpair_s with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · left
        refine ⟨by rw [hA]; unfold subVertOf; simp [h0], ?_⟩
        rw [hB]; unfold subVertOf; rw [h1, hlen1]; simp
      · right
        refine ⟨?_, by rw [hB]; unfold subVertOf; simp [h0]⟩
        rw [hA]; unfold subVertOf; rw [h1, hlen1]; simp
    have hphi_us : Mhat.phi us = Mstar.phi us := by
      unfold Mhat extendWitness; rw [subWitness_phi]; unfold subPhi
      rw [ite_eq_left_of_eq_true _ _ (eq_true ((I.apexGraph M).graph.adj_verts _ _ has).1)]
    have hphi_vs : Mhat.phi vs = Mstar.phi vs := by
      unfold Mhat extendWitness; rw [subWitness_phi]; unfold subPhi
      rw [ite_eq_left_of_eq_true _ _ (eq_true ((I.apexGraph M).graph.adj_verts _ _ has).2)]
    have hP_len1 : P.length = 1 := by
      have hPne : Mhat.phi a ≠ Mhat.phi b := fun h => by
        have := Mhat.phi_inj a ((I.extendGraph W ℓ M).graph.adj_verts a b hadj).1
          b ((I.extendGraph W ℓ M).graph.adj_verts a b hadj).2 h; omega
      exact (walk_length_eq_one_of_no_intern P hPne fun c' hc' => by
        obtain ⟨k, _, hk1, hk2, _⟩ := hPint c' hc'
        rw [h0] at hk1; rw [h1] at hk2; omega).1
    rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by rwa [hphi_us, hphi_vs], hP_len1, by rwa [hphi_us, hphi_vs]⟩
    · exact ⟨by rw [hphi_us, hphi_vs]; exact hA_parent.symm, hP_len1, by rw [hphi_us, hphi_vs]; exact hadjG.symm⟩
  · rw [not_or] at hA_parent
    have hP_noA : ∀ x ∈ P.support, x ∉ I.A := fun x hx => by
      obtain ⟨k, _, _, _, rfl⟩ := hPsub x hx
      exact I.apexWitness_nonA_edge_avoid_A M hus has hA_parent.1 hA_parent.2 _ (List.getElem_mem _)
    have haNotA : Mhat.phi a ∉ I.A := hP_noA _ P.start_mem_support
    have hbNotA : Mhat.phi b ∉ I.A := hP_noA _ P.end_mem_support
    obtain ⟨u, v, hlt, haH, _, _, _, hSsub, _, _, hSedges, _⟩ :=
      subWitness_edge_spec M (I.apexCutSet_disj M) (I.apexCutSet_sub M) hus has
    let wG := M.varphi u v hlt haH
    let wR := M'.varphi u v hlt haH
    have hwG_path : wG.IsPath := M.varphi_isPath u v hlt haH
    have hwR_path : wR.IsPath := (I.repWalk_props wG).2.2.1 hwG_path
    have hlenG : wG.support.length = wG.length + 1 := SimpleGraph.Walk.length_support wG
    have hlenR : wR.support.length = wR.length + 1 := SimpleGraph.Walk.length_support wR
    have hP_sub_wG : ∀ x ∈ P.support, x ∈ wG.support := fun x hx => by
      obtain ⟨k, _, _, _, rfl⟩ := hPsub x hx
      obtain ⟨m, _, _, _, heqm⟩ := hSsub _ (List.getElem_mem _)
      exact heqm ▸ List.getElem_mem _
    have hP_no_int_cut : ∀ x ∈ P.support.tail.dropLast, x ∉ I.extCutSet W ℓ M := fun x hx hxK => by
      obtain ⟨k, hk, hk1, hk2, heqx⟩ := hPint x hx
      exact walkCutIdxs_no_mem_between (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M) hrs hk1 hk2
        ((mem_walkCutIdxs_iff _ _ k).mpr ⟨hk, Or.inr (Or.inr ⟨by rw [SimpleGraph.Walk.length_support]; omega, heqx.symm ▸ hxK⟩)⟩)
    have hend_mem : ∀ z ∈ ({Mhat.phi a, Mhat.phi b} : Finset ℕ),
        z ∈ Mstar.terminals ∨ z ∈ I.extCutSet W ℓ M := by
      intro z hz
      have h_of_v : ∀ v' ∈ (I.extendGraph W ℓ M).graph.verts,
          Mhat.phi v' ∈ Mstar.terminals ∨ Mhat.phi v' ∈ I.extCutSet W ℓ M := by
        intro v' hv'
        rcases Finset.mem_union.mp hv' with hvS | hvK
        · left
          have hphi : Mhat.phi v' = Mstar.phi v' := by
            unfold Mhat extendWitness subWitness subPhi; dsimp only
            rw [ite_eq_left_iff.mpr fun h => absurd hvS h]
          rw [hphi]; exact Finset.mem_image.mpr ⟨v', hvS, rfl⟩
        · obtain ⟨z', hz'K, rfl⟩ := Finset.mem_image.mp hvK
          right
          have hphi : Mhat.phi (subBase (I.apexGraph M) + z') = z' := by
            unfold Mhat extendWitness subWitness subPhi; dsimp only
            rw [ite_eq_right_iff.mpr fun h => absurd h (subBase_add_not_mem z'), Nat.add_sub_cancel_left]
          rwa [hphi]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h_of_v a ((I.extendGraph W ℓ M).graph.adj_verts a b hadj).1
      · exact h_of_v b ((I.extendGraph W ℓ M).graph.adj_verts a b hadj).2
    have hne_ab : Mhat.phi a ≠ Mhat.phi b := fun h => by
      have := Mhat.phi_inj a ((I.extendGraph W ℓ M).graph.adj_verts a b hadj).1
        b ((I.extendGraph W ℓ M).graph.adj_verts a b hadj).2 h; omega
    obtain ⟨i₀, j₀, hi0j0, hj0_le, hP_iff_wG, hP_ends_wG⟩ :=
      subpath_interval_in_walk wG hwG_path P (Mhat.varphi_isPath a b hab hadj) hne_ab hP_sub_wG
        (fun e he => hSedges e (hPedges e he))
    -- Core lemma: EVERY vertex `x ∈ P.support ∩ W.frameVerts ℓ` shares a `Frame[ℓ]` cell with an endpoint of `P`.
    have hframe_same_cell : ∀ x ∈ P.support, x ∈ W.frameVerts ℓ →
        (∃ i j, Workspace.inFrame q ℓ i j ∧ Mhat.phi a ∈ W.cell i j ∧ x ∈ W.cell i j) ∨
        (∃ i j, Workspace.inFrame q ℓ i j ∧ Mhat.phi b ∈ W.cell i j ∧ x ∈ W.cell i j) := by
      intro x hx hxF
      have hxG0 : x ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ hxF)
      obtain ⟨kx, hkx, hkx1, hkx2, heqkx⟩ := (hP_iff_wG x).mp hx
      have hx_wR : x ∈ wR.support := (I.repWalk_props wG).2.1 x (heqkx ▸ List.getElem_mem _) hxG0
      obtain ⟨kR, hkR, heqkR⟩ := List.mem_iff_getElem.mp hx_wR
      have hkR_le : kR ≤ ((I.repWitness M).varphi u v hlt haH).length := by
        change kR ≤ wR.length; have : kR < wR.support.length := hkR; omega
      obtain ⟨a₀, b₀, ha0k, hkb0, hseg⟩ := hseg_cov u v hlt haH kR hkR_le (heqkR.symm ▸ hxF)
      have hseg_cut : ∃ (p₀ : Fin (2 * q) × Fin (2 * q)) (k_cut : ℕ) (hk_cut : k_cut ≤ wR.length),
          Workspace.inFrame q ℓ p₀.1 p₀.2 ∧ x ∈ W.cell p₀.1 p₀.2 ∧
          wR.support[k_cut]'(by omega) ∈ W.cell p₀.1 p₀.2 ∧
          wR.support[k_cut]'(by omega) ∈ I.extCutSet W ℓ M ∧
          (∀ m (hm : m ≤ wR.length), min kR k_cut ≤ m → m ≤ max kR k_cut →
            wR.support[m]'(by omega) ∈ W.cell p₀.1 p₀.2) := by
        have hnot_prev : ∀ {p : Fin (2 * q) × Fin (2 * q)} {y : ℕ},
            Workspace.inFrame q ℓ p.1 p.2 → y ∈ W.cell p.1 p.2 → y ∉ I.diskExtVerts W (ℓ - 1) := by
          intro p y hfp hcy hyP
          have hyG0 : y ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hcy)
          rcases (W.mem_diskVerts_iff (ℓ - 1) y).mp ((I.mem_diskExtVerts_of_mem_G0 W hyG0).mp hyP) with ⟨t, ht, hyfr⟩
          exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hyfr
            ((W.mem_frameVerts_iff ℓ y).mpr ⟨p.1, p.2, hfp, hcy⟩)
        rcases hseg with ⟨_, _, hab0, hb0, ⟨pu, pv, hpu, hpv, _, a', b', haa', ha'b', hb'b, h1, h2, h3⟩, _, _⟩ |
                          ⟨_, _, hab0, hb0, ⟨_, _, pu, hpu, a', haa', ha'b, h1, h2⟩ | ⟨_, _, pv, hpv, b', hab', hb'b, h1, h2⟩⟩
        · have hb0' : b₀ ≤ wR.length := hb0
          by_cases hka' : kR ≤ a'
          · refine ⟨pu, a', by omega, hpu, heqkR ▸ h1 kR (by omega) ha0k hka', h1 a' (by omega) haa' le_rfl, ?_,
              fun m hm hm1 hm2 => h1 m hm (by omega) (by omega)⟩
            exact Finset.mem_filter.mpr ⟨(W.mem_frameVerts_iff ℓ _).mpr ⟨pu.1, pu.2, hpu, h1 a' (by omega) haa' le_rfl⟩,
              u, v, hlt, haH, a', by change a' ≤ wR.length; omega, rfl, Or.inr ⟨by change a' < wR.length; omega, h2 (a' + 1) (by omega) (by omega) (by omega)⟩⟩
          · by_cases hkb' : b' ≤ kR
            · refine ⟨pv, b', by omega, hpv, heqkR ▸ h3 kR (by omega) hkb' hkb0, h3 b' (by omega) le_rfl hb'b, ?_,
                fun m hm hm1 hm2 => h3 m hm (by omega) (by omega)⟩
              exact Finset.mem_filter.mpr ⟨(W.mem_frameVerts_iff ℓ _).mpr ⟨pv.1, pv.2, hpv, h3 b' (by omega) le_rfl hb'b⟩,
                u, v, hlt, haH, b', by change b' ≤ wR.length; omega, rfl, Or.inl ⟨by omega, h2 (b' - 1) (by omega) (by omega) (by omega)⟩⟩
            · exfalso; rcases (W.mem_frameVerts_iff ℓ x).mp hxF with ⟨ci, cj, hfr, hcx⟩
              exact hnot_prev (p := (ci, cj)) hfr (heqkR.symm ▸ hcx) (h2 kR (by omega) (by omega) (by omega))
        · have hb0' : b₀ ≤ wR.length := hb0
          by_cases hka' : kR ≤ a'
          · refine ⟨pu, a', by omega, hpu, heqkR ▸ h1 kR (by omega) ha0k hka', h1 a' (by omega) haa' le_rfl, ?_,
              fun m hm hm1 hm2 => h1 m hm (by omega) (by omega)⟩
            exact Finset.mem_filter.mpr ⟨(W.mem_frameVerts_iff ℓ _).mpr ⟨pu.1, pu.2, hpu, h1 a' (by omega) haa' le_rfl⟩,
              u, v, hlt, haH, a', by change a' ≤ wR.length; omega, rfl, Or.inr ⟨by change a' < wR.length; omega, h2 (a' + 1) (by omega) (by omega) (by omega)⟩⟩
          · exfalso; rcases (W.mem_frameVerts_iff ℓ x).mp hxF with ⟨ci, cj, hfr, hcx⟩
            exact hnot_prev (p := (ci, cj)) hfr (heqkR.symm ▸ hcx) (h2 kR (by omega) (by omega) hkb0)
        · have hb0' : b₀ ≤ wR.length := hb0
          by_cases hkb' : b' ≤ kR
          · refine ⟨pv, b', by omega, hpv, heqkR ▸ h2 kR (by omega) hkb' hkb0, h2 b' (by omega) le_rfl hb'b, ?_,
              fun m hm hm1 hm2 => h2 m hm (by omega) (by omega)⟩
            exact Finset.mem_filter.mpr ⟨(W.mem_frameVerts_iff ℓ _).mpr ⟨pv.1, pv.2, hpv, h2 b' (by omega) le_rfl hb'b⟩,
              u, v, hlt, haH, b', by change b' ≤ wR.length; omega, rfl, Or.inl ⟨by omega, h1 (b' - 1) (by omega) (by omega) (by omega)⟩⟩
          · exfalso; rcases (W.mem_frameVerts_iff ℓ x).mp hxF with ⟨ci, cj, hfr, hcx⟩
            exact hnot_prev (p := (ci, cj)) hfr (heqkR.symm ▸ hcx) (h1 kR (by omega) ha0k (by omega))
      obtain ⟨p₀, k_cut, hk_cut, hp₀, hxp₀, hcutp₀, hcut_inK, hall_p₀⟩ := hseg_cut
      set z_cut := wR.support[k_cut]'(by omega)
      obtain ⟨m_cut, hm_cut, heqm_cut⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).1 _ (List.getElem_mem _))
      have hcutG0 : z_cut ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hcutp₀)
      have hcut_end : m_cut = i₀ ∨ m_cut = j₀ := by
        have hnot_mid : ¬ (i₀ < m_cut ∧ m_cut < j₀) := by
          rintro ⟨h1, h2⟩
          have hz_P : z_cut ∈ P.support := (hP_iff_wG z_cut).mpr ⟨m_cut, by omega, by omega, by omega, heqm_cut⟩
          have hz_nea : z_cut ≠ Mhat.phi a := fun h => by
            rcases hP_ends_wG with ⟨hA, _⟩ | ⟨_, hB⟩
            · have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (heqm_cut.trans (h.trans hA.symm)); omega
            · have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (heqm_cut.trans (h.trans hB.symm)); omega
          have hz_neb : z_cut ≠ Mhat.phi b := fun h => by
            rcases hP_ends_wG with ⟨_, hB⟩ | ⟨hA, _⟩
            · have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (heqm_cut.trans (h.trans hB.symm)); omega
            · have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (heqm_cut.trans (h.trans hA.symm)); omega
          exact hP_no_int_cut z_cut (mem_intern_of_mem_support P (Mhat.varphi_isPath a b hab hadj) hz_P hz_nea hz_neb) hcut_inK
        have hno_end_between : ∀ (e_idx : ℕ) (he_le : e_idx ≤ wG.length),
            (m_cut < e_idx ∧ e_idx < kx) ∨ (kx < e_idx ∧ e_idx < m_cut) →
            wG.support[e_idx]'(by omega) ∈ Mstar.terminals ∨ wG.support[e_idx]'(by omega) ∈ I.extCutSet W ℓ M →
            False := by
          intro e_idx he_le hbt he_mem
          set ze := wG.support[e_idx]'(by omega)
          have hze_ne_cut : ze ≠ z_cut := fun h => by
            have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (h.trans heqm_cut.symm); omega
          by_cases hzeG0 : ze ∈ I.D.G0.verts
          · obtain ⟨r_e, hr_e, heqre⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).2.1 ze (List.getElem_mem _) hzeG0)
            have hre_le : r_e ≤ (I.repWalk wG).length := by
              have : r_e < (I.repWalk wG).support.length := hr_e; rw [SimpleGraph.Walk.length_support] at this; omega
            have hkr_le' : kR ≤ (I.repWalk wG).length := hkR_le
            have hkcut_le' : k_cut ≤ (I.repWalk wG).length := hk_cut
            have hmcut_le : m_cut ≤ wG.length := by have : m_cut < wG.support.length := hm_cut; omega
            have hcutG0' : wG.support[m_cut]'hm_cut ∈ I.D.G0.verts := by rw [heqm_cut]; exact hcutG0
            have hr_bt : min kR k_cut ≤ r_e ∧ r_e ≤ max kR k_cut := by
              rcases hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have ho1 := I.repWalk_G0_order_s wG hwG_path h1 he_le hcutG0' hzeG0 hkcut_le' hre_le heqm_cut.symm heqre
                have ho2 := I.repWalk_G0_order_s wG hwG_path h2 hkx hzeG0 (heqkx.symm ▸ hxG0) hre_le hkr_le' heqre (heqkR.trans heqkx.symm)
                omega
              · have ho1 := I.repWalk_G0_order_s wG hwG_path h1 he_le (heqkx.symm ▸ hxG0) hzeG0 hkr_le' hre_le (heqkR.trans heqkx.symm) heqre
                have ho2 := I.repWalk_G0_order_s wG hwG_path h2 hmcut_le hzeG0 hcutG0' hre_le hkcut_le' heqre heqm_cut.symm
                omega
            have hze_p0 : ze ∈ W.cell p₀.1 p₀.2 := heqre ▸ hall_p₀ r_e (by omega) hr_bt.1 hr_bt.2
            rcases he_mem with hT | hK
            · exact htf_star.1 ze hT ((I.mem_extRegion_iff _ ze).mpr (Or.inl
                ((W.mem_frameBandVerts_iff ℓ 3 ze).mpr ⟨ℓ, by omega, by omega,
                  (W.mem_frameVerts_iff ℓ ze).mpr ⟨p₀.1, p₀.2, hp₀, hze_p0⟩⟩)))
            · exact hze_ne_cut ((I.extCutSet_props W hℓ1 hℓq M hunt).2.1 p₀.1 p₀.2 hp₀ ze hK z_cut hcut_inK hze_p0 hcutp₀)
          · rcases he_mem with hT | hK
            · have hmcut_le : m_cut ≤ wG.length := by have : m_cut < wG.support.length := hm_cut; omega
              have hcutG0' : wG.support[m_cut]'hm_cut ∈ I.D.G0.verts := by rw [heqm_cut]; exact hcutG0
              let S_g1 := (Finset.range e_idx).filter fun m =>
                ∃ hm : m ≤ wG.length, wG.support[m]'(by omega) ∈ I.D.G0.verts
              have hS_g1_ne : S_g1.Nonempty := by
                rcases hbt with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact ⟨m_cut, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hmcut_le, hcutG0'⟩⟩
                · exact ⟨kx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hkx, heqkx.symm ▸ hxG0⟩⟩
              let g1 := S_g1.max' hS_g1_ne
              have hg1_lt : g1 < e_idx := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S_g1 hS_g1_ne)).1
              obtain ⟨hg1_le, hg1_G0⟩ := (Finset.mem_filter.mp (Finset.max'_mem S_g1 hS_g1_ne)).2
              have hg1_ge : min m_cut kx ≤ g1 := by
                rcases hbt with ⟨h1, _⟩ | ⟨h1, _⟩
                · have := Finset.le_max' S_g1 m_cut (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hmcut_le, hcutG0'⟩); omega
                · have := Finset.le_max' S_g1 kx (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hkx, heqkx.symm ▸ hxG0⟩); omega
              have hg1_p0 : wG.support[g1]'(by omega) ∈ W.cell p₀.1 p₀.2 := by
                obtain ⟨rg1, hrg1, heqrg1⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).2.1 _ (List.getElem_mem _) hg1_G0)
                have hrg1_le : rg1 ≤ wR.length := by have : rg1 < wR.support.length := hrg1; omega
                have hkR_le' : kR ≤ wR.length := by have : kR < wR.support.length := hkR; omega
                have hrg1_bt : min kR k_cut ≤ rg1 ∧ rg1 ≤ max kR k_cut := by
                  rcases hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have ho1 : k_cut ≤ rg1 := by
                      by_cases hgm : g1 = m_cut
                      · have heq_g : wG.support[g1]'(by omega) = z_cut := (by congr 1 : wG.support[g1]'_ = wG.support[m_cut]'hm_cut).trans heqm_cut
                        have := (List.Nodup.getElem_inj_iff hwR_path.support_nodup).mp (heqrg1.trans heq_g); omega
                      · exact Nat.le_of_lt (I.repWalk_G0_order_s wG hwG_path (by omega) hg1_le hcutG0' hg1_G0 hk_cut hrg1_le heqm_cut.symm heqrg1)
                    have ho2 := I.repWalk_G0_order_s wG hwG_path (by omega) hkx hg1_G0 (heqkx.symm ▸ hxG0) hrg1_le hkR_le' heqrg1 (heqkR.trans heqkx.symm)
                    omega
                  · have ho1 : kR ≤ rg1 := by
                      by_cases hgk : g1 = kx
                      · have heq_g : wG.support[g1]'(by omega) = x := (by congr 1 : wG.support[g1]'_ = wG.support[kx]'(by omega)).trans heqkx
                        have := (List.Nodup.getElem_inj_iff hwR_path.support_nodup).mp (heqrg1.trans (heq_g.trans heqkR.symm)); omega
                      · exact Nat.le_of_lt (I.repWalk_G0_order_s wG hwG_path (by omega) hg1_le (heqkx.symm ▸ hxG0) hg1_G0 hkR_le' hrg1_le (heqkR.trans heqkx.symm) heqrg1)
                    have ho2 := I.repWalk_G0_order_s wG hwG_path (by omega) hmcut_le hg1_G0 hcutG0' hrg1_le hk_cut heqrg1 heqm_cut.symm
                    omega
                exact heqrg1 ▸ hall_p₀ rg1 hrg1_le hrg1_bt.1 hrg1_bt.2
              have hno_G0_mid : ∀ m (hm : m ≤ wG.length), g1 < m → m ≤ e_idx → wG.support[m]'(by omega) ∉ I.D.G0.verts := by
                intro m hm hm1 hm2 hmG0
                by_cases hme : m = e_idx
                · subst hme; exact hzeG0 hmG0
                · have := Finset.le_max' S_g1 m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, hmG0⟩); omega
              have hg1_band : wG.support[g1]'(by omega) ∈ W.frameBandVerts ℓ 3 :=
                (W.mem_frameBandVerts_iff ℓ 3 _).mpr ⟨ℓ, by omega, by omega, (W.mem_frameVerts_iff ℓ _).mpr ⟨p₀.1, p₀.2, hp₀, hg1_p0⟩⟩
              exact htf_star.1 ze hT (I.nonG0_after_band_in_extRegion W M htf3 hlt haH hg1_lt he_le hg1_band hno_G0_mid)
            · exact hzeG0 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (Finset.mem_filter.mp hK).1))
        by_contra hneither; rw [not_or] at hneither
        by_cases hlt1 : m_cut < i₀
        · have hi0_mem := hend_mem (wG.support[i₀]'(by omega)) (by
            rcases hP_ends_wG with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [h1]; exact Finset.mem_insert_self _ _
            · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          by_cases hkx_eq : i₀ = kx
          · rcases hi0_mem with hT | hK
            · exact htf_star.1 _ hT ((I.mem_extRegion_iff _ _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr
                ⟨ℓ, by omega, by omega, by convert hxF using 1; rw [← heqkx]; congr 1⟩)))
            · have hx_eq := (I.extCutSet_props W hℓ1 hℓq M hunt).2.1 p₀.1 p₀.2 hp₀ _ hK z_cut hcut_inK
                (by convert hxp₀ using 1; rw [← heqkx]; congr 1) hcutp₀
              have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (hx_eq.trans heqm_cut.symm); omega
          · exact hno_end_between i₀ (by omega) (Or.inl ⟨hlt1, by omega⟩) hi0_mem
        · have hgt2 : j₀ < m_cut := by omega
          have hj0_mem := hend_mem (wG.support[j₀]'(by omega)) (by
            rcases hP_ends_wG with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · rw [h2]; exact Finset.mem_insert_self _ _)
          by_cases hkx_eq : j₀ = kx
          · rcases hj0_mem with hT | hK
            · exact htf_star.1 _ hT ((I.mem_extRegion_iff _ _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr
                ⟨ℓ, by omega, by omega, by convert hxF using 1; rw [← heqkx]; congr 1⟩)))
            · have hx_eq := (I.extCutSet_props W hℓ1 hℓq M hunt).2.1 p₀.1 p₀.2 hp₀ _ hK z_cut hcut_inK
                (by convert hxp₀ using 1; rw [← heqkx]; congr 1) hcutp₀
              have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (hx_eq.trans heqm_cut.symm); omega
          · exact hno_end_between j₀ hj0_le (Or.inr ⟨by omega, hgt2⟩) hj0_mem
      rcases hcut_end with rfl | rfl <;> rcases hP_ends_wG with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inl ⟨p₀.1, p₀.2, hp₀, (heqm_cut.symm.trans hA) ▸ hcutp₀, hxp₀⟩
      · exact Or.inr ⟨p₀.1, p₀.2, hp₀, (heqm_cut.symm.trans hA) ▸ hcutp₀, hxp₀⟩
      · exact Or.inr ⟨p₀.1, p₀.2, hp₀, (heqm_cut.symm.trans hB) ▸ hcutp₀, hxp₀⟩
      · exact Or.inl ⟨p₀.1, p₀.2, hp₀, (heqm_cut.symm.trans hB) ▸ hcutp₀, hxp₀⟩
    by_cases hhas_prev : ∃ y ∈ P.support, y ∈ I.diskExtVerts W (ℓ - 1)
    · left
      obtain ⟨y, hyP, hyPrev⟩ := hhas_prev
      have hno_int_fr : ∀ x ∈ P.support.tail.dropLast, x ∉ W.frameVerts ℓ := by
        intro x hx hxF
        obtain ⟨ky, hky, hky1, hky2, heqky⟩ := (hP_iff_wG y).mp hyP
        obtain ⟨kx, hkx, hkx1, hkx2, heqkx⟩ := (hP_iff_wG x).mp (List.tail_subset _ (List.dropLast_subset _ hx))
        have hx_ne := walk_mem_tail_dropLast_ne P (Mhat.varphi_isPath a b hab hadj) hx
        have hkx_gt : i₀ < kx := by
          by_contra hle; have heq : kx = i₀ := by omega
          rcases hP_ends_wG with ⟨hA, _⟩ | ⟨hA, _⟩
          · exact hx_ne.1 (heqkx.symm.trans ((by congr 1 : wG.support[kx]'(by omega) = wG.support[i₀]'(by omega)).trans hA))
          · exact hx_ne.2 (heqkx.symm.trans ((by congr 1 : wG.support[kx]'(by omega) = wG.support[i₀]'(by omega)).trans hA))
        have hkx_lt : kx < j₀ := by
          by_contra hge; have heq : kx = j₀ := by omega
          rcases hP_ends_wG with ⟨_, hB⟩ | ⟨_, hB⟩
          · exact hx_ne.2 (heqkx.symm.trans ((by congr 1 : wG.support[kx]'(by omega) = wG.support[j₀]'(by omega)).trans hB))
          · exact hx_ne.1 (heqkx.symm.trans ((by congr 1 : wG.support[kx]'(by omega) = wG.support[j₀]'(by omega)).trans hB))
        have hy_notF : y ∉ W.frameVerts ℓ := fun hF => by
          have hyG0 : y ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ hF)
          rcases (W.mem_diskVerts_iff (ℓ - 1) y).mp ((I.mem_diskExtVerts_of_mem_G0 W hyG0).mp hyPrev) with ⟨t, ht, hyfr⟩
          exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hyfr hF
        have hky_ne_kx : ky ≠ kx := fun h => hy_notF (by
          have : y = x := by rw [← heqky, ← heqkx]; congr 1
          rw [this]; exact hxF)
        have hfind_cut : ∀ {k_s k_t : ℕ} (hks : k_s ≤ wG.length) (hkt : k_t ≤ wG.length)
            (Q : I.G.graph.adj.Walk (wG.support[k_s]'(by omega)) (wG.support[k_t]'(by omega))),
            (∀ z ∈ Q.support, z ∈ P.support) →
            (∀ z ∈ Q.support, z = wG.support[k_s]'(by omega) ∨ z ∈ P.support.tail.dropLast) →
            wG.support[k_s]'(by omega) ∈ I.diskExtVerts W (ℓ - 1) →
            wG.support[k_t]'(by omega) ∈ W.frameVerts ℓ →
            ∀ (hQ_len : Q.length = if k_s ≤ k_t then k_t - k_s else k_s - k_t),
            (∀ (m : ℕ) (hm : m ≤ Q.length),
              Q.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) =
                if hle : k_s ≤ k_t then wG.support[k_s + m]'(by simp only [hle, ↓reduceIte] at hQ_len; omega)
                else wG.support[k_s - m]'(by omega)) →
            False := by
          intro k_s k_t hks hkt Q hQ_P hQ_int hQs hQt hQ_len hQ_get
          let S_hit := (Finset.range (Q.length + 1)).filter fun m =>
            ∃ hm : m ≤ Q.length, Q.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ
          have hS_ne : S_hit.Nonempty := ⟨Q.length, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), le_rfl, by rw [walk_support_last Q]; exact hQt⟩⟩
          let m0 := S_hit.min' hS_ne
          obtain ⟨hm0_le, hm0_fr⟩ := (Finset.mem_filter.mp (Finset.min'_mem S_hit hS_ne)).2
          have hm0_pos : 0 < m0 := by
            by_contra h0; have hm0z : m0 = 0 := by omega
            have hm0_fr0 : Q.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ := by
              have : Q.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = Q.support[m0]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
              rwa [this]
            rw [walk_support_zero Q] at hm0_fr0
            have hG0 : wG.support[k_s]'(by omega) ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ hm0_fr0)
            rcases (W.mem_diskVerts_iff (ℓ - 1) _).mp ((I.mem_diskExtVerts_of_mem_G0 W hG0).mp hQs) with ⟨t, ht, hfr⟩
            exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfr hm0_fr0
          have hno_before : ∀ m (hm : m < m0), Q.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.frameVerts ℓ :=
            fun m hm hF => by
              have := Finset.min'_le S_hit m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hF⟩); omega
          let sl0 := walkSlice Q 0 m0 (Nat.zero_le _) hm0_le
          have hlen0 : sl0.2.2.length = m0 := by simpa using walkSlice_len Q 0 m0 (Nat.zero_le _) hm0_le
          have hlen0_s : sl0.2.2.support.length = sl0.2.2.length + 1 := SimpleGraph.Walk.length_support sl0.2.2
          have hstay0 := I.G_walk_stays_in_diskExt W hℓ1 hℓq sl0.2.2
            (fun z hz => by
              obtain ⟨m, _, _, _, rfl⟩ := (mem_walkSlice_support_iff Q 0 m0 (Nat.zero_le _) hm0_le z).mp hz
              exact hP_noA _ (hQ_P _ (List.getElem_mem _)))
            (by rw [walkSlice_fst Q 0 m0 (Nat.zero_le _) hm0_le, walk_support_zero Q]; exact hQs)
            (fun m hm => by
              have hget := walkSlice_getElem Q 0 m0 (Nat.zero_le _) hm0_le m (by omega)
              simp only [Nat.zero_add] at hget
              rw [hget]
              exact hno_before m (by omega))
          set z_hit := Q.support[m0]'(by rw [SimpleGraph.Walk.length_support]; omega)
          have hzhit_int : z_hit ∈ P.support.tail.dropLast := by
            rcases hQ_int z_hit (List.getElem_mem _) with heq_s | hint
            · exfalso
              have hG0 : z_hit ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ hm0_fr)
              rcases (W.mem_diskVerts_iff (ℓ - 1) z_hit).mp ((I.mem_diskExtVerts_of_mem_G0 W hG0).mp (heq_s.symm ▸ hQs)) with ⟨t, ht, hfr⟩
              exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfr hm0_fr
            · exact hint
          have hzhit_G0 : z_hit ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ hm0_fr)
          obtain ⟨r_hit, hr_hit, heq_rhit⟩ := List.mem_iff_getElem.mp
            ((I.repWalk_props wG).2.1 z_hit (hP_sub_wG z_hit (hQ_P z_hit (List.getElem_mem _))) hzhit_G0)
          have hr_hit_le : r_hit ≤ wR.length := by have : r_hit < wR.support.length := hr_hit; omega
          have hmem_sl0_prev : ∀ (m : ℕ) (hm : m < m0),
              Q.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ wR.support →
              Q.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.diskExtVerts W (ℓ - 1) := by
            intro m hm hmwR
            have hget0 := walkSlice_getElem Q 0 m0 (Nat.zero_le _) hm0_le m (by omega)
            simp only [Nat.zero_add] at hget0
            have hcase := (hstay0 m (by omega)).2 (by omega)
            rw [hget0] at hcase
            rcases hcase with hP | ⟨F, hF, hsub, hI⟩
            · exact hP
            · rcases I.mem_diskExtVerts_prev_or_frame_or_flap W hℓ1
                ((I.mem_diskExtVerts_iff W ℓ _).mpr (Or.inr ⟨F, hF, hsub, (Finset.mem_sdiff.mp hI).1⟩)) with
                hP | hFr | ⟨F', hF', _, hI', p, hpP, hpFr⟩
              · exact hP
              · exact absurd hFr (hno_before m hm)
              · exfalso
                have hF'_sub_U : F'.verts ⊆ I.extRegion (W.frameBandVerts ℓ 3) := fun z hz =>
                  (I.mem_extRegion_iff _ z).mpr (Or.inr ⟨F', hF', ⟨p, Finset.mem_inter.mpr
                    ⟨(Finset.mem_inter.mp hpP).1, (W.mem_frameBandVerts_iff ℓ 3 p).mpr ⟨ℓ, by omega, by omega, hpFr⟩⟩⟩, hz⟩)
                exact (I.repWalk_props wG).2.2.2.2 F' hF' hwG_path
                  (fun h => htf3.1 _ (Finset.mem_image.mpr ⟨u, (H.graph.adj_verts u v haH).1, rfl⟩) (hF'_sub_U (Finset.mem_sdiff.mp h).1))
                  (fun h => htf3.1 _ (Finset.mem_image.mpr ⟨v, (H.graph.adj_verts u v haH).2, rfl⟩) (hF'_sub_U (Finset.mem_sdiff.mp h).1))
                  (fun a' ha' z hz he => htf3.2 a' ha' z (hF'_sub_U hz) ⟨(u, v), ⟨hlt, haH⟩, he⟩) _ hmwR hI'
          have hr_pos : 0 < r_hit := by
            by_contra h0; have hr0 : r_hit = 0 := by omega
            have heq0 : wR.support[0]'(by omega) = z_hit := (by congr 1; omega : wR.support[0]'_ = wR.support[r_hit]'hr_hit).trans heq_rhit
            rw [walk_support_zero wR] at heq0
            exact htf3.1 _ (Finset.mem_image.mpr ⟨u, (H.graph.adj_verts _ _ haH).1, rfl⟩)
              ((I.mem_extRegion_iff _ _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr ⟨ℓ, by omega, by omega, heq0 ▸ hm0_fr⟩)))
          have hr_lt : r_hit < wR.length := by
            by_contra hL; have hrL : r_hit = wR.length := by omega
            have heqL : wR.support[wR.length]'(by omega) = z_hit := (by congr 1; omega : wR.support[wR.length]'_ = wR.support[r_hit]'hr_hit).trans heq_rhit
            rw [walk_support_last wR] at heqL
            exact htf3.1 _ (Finset.mem_image.mpr ⟨v, (H.graph.adj_verts _ _ haH).2, rfl⟩)
              ((I.mem_extRegion_iff _ _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr ⟨ℓ, by omega, by omega, heqL ▸ hm0_fr⟩)))
          have hnbr_G0 : ∀ {z' : ℕ}, s(z_hit, z') ∈ wR.edges → z' ∈ I.D.G0.verts := fun {z'} he => by
            have hpl := (I.observation_11_1 W ℓ 3 htf3).2.2.2 z_hit z' ⟨(u, v), ⟨hlt, haH⟩, he⟩
              (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 z_hit).mpr ⟨ℓ, by omega, by omega, hm0_fr⟩))
            exact I.D.G0_verts_eq.symm ▸ (I.D.plane.toFinSimpleGraph.adj_verts z_hit z' hpl).2
          have hexit_G0_from_flap : wG.support[k_s]'(by omega) ∉ I.D.G0.verts →
              ∃ (mp : ℕ) (_ : 0 < mp) (_ : mp < m0), Q.support[mp]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts := by
            intro hksG0
            rcases (I.mem_diskExtVerts_iff W (ℓ - 1) _).mp hQs with hD | ⟨F_s, hFs, hsub_s, hksFs⟩
            · exact absurd (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.diskVerts_sub_verts _ hD)) hksG0
            · have hzhit_notFs : z_hit ∉ F_s.verts := fun h => by
                rcases (W.mem_diskVerts_iff (ℓ - 1) z_hit).mp (hsub_s (Finset.mem_inter.mpr ⟨h, hzhit_G0⟩)) with ⟨t, ht, hfr⟩
                exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfr hm0_fr
              let T_exit := (Finset.range (m0 + 1)).filter fun m =>
                ∃ hm : m ≤ Q.length, Q.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.D.interior F_s
              have hT_ne : T_exit.Nonempty := ⟨m0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm0_le, fun h => hzhit_notFs (Finset.mem_sdiff.mp h).1⟩⟩
              let me := T_exit.min' hT_ne
              have hme_le : me ≤ m0 := Finset.min'_le T_exit m0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm0_le, fun h => hzhit_notFs (Finset.mem_sdiff.mp h).1⟩)
              obtain ⟨hme_Q, hme_notI⟩ := (Finset.mem_filter.mp (Finset.min'_mem T_exit hT_ne)).2
              have hme_pos : 0 < me := by
                by_contra h0; have hmez : me = 0 := by omega
                have hnotI0 : Q.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.D.interior F_s := by
                  have : Q.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = Q.support[me]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
                  rwa [this]
                rw [walk_support_zero Q] at hnotI0
                exact hnotI0 (Finset.mem_sdiff.mpr ⟨hksFs, hksG0⟩)
              have hprev_I : Q.support[me - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.interior F_s := by
                by_contra hnot
                have := Finset.min'_le T_exit (me - 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hnot⟩); omega
              have hadj_me : I.G.graph.adj.Adj (Q.support[me - 1]'(by rw [SimpleGraph.Walk.length_support]; omega))
                  (Q.support[me]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
                have hadd : me - 1 + 1 = me := by omega
                exact Q.adj_of_mem_edges (by simpa only [hadd] using walk_step_mem_edges Q (i := me - 1) (by omega))
              have hme_Fs : Q.support[me]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ F_s.verts := by
                have hGA : (I.G.graph.deleteVerts I.A).adj.Adj (Q.support[me - 1]'(by rw [SimpleGraph.Walk.length_support]; omega))
                    (Q.support[me]'(by rw [SimpleGraph.Walk.length_support]; omega)) := FinSimpleGraph.deleteVerts_adj_iff.mpr
                  ⟨hadj_me, hP_noA _ (hQ_P _ (List.getElem_mem _)), hP_noA _ (hQ_P _ (List.getElem_mem _))⟩
                have hnotA' : Q.support[me - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.A'.verts := fun hA' => by
                  have hB' : _ ∈ I.B'.verts := I.Bstar_verts ▸ (I.D.flaps_sub F_s hFs).1 (Finset.mem_sdiff.mp hprev_I).1
                  have honC := (I.sep_eq_C _).mp (Finset.mem_inter.mpr ⟨hA', hB'⟩)
                  exact (Finset.mem_sdiff.mp hprev_I).2 (by rw [I.D.G0_verts_eq, PlaneGraph.mem_verts_iff]; rcases honC with ⟨c, _, hl⟩; exact ⟨c, hl⟩)
                have hBs : I.Bstar.adj.Adj (Q.support[me - 1]'(by rw [SimpleGraph.Walk.length_support]; omega))
                    (Q.support[me]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
                  rcases (I.sep.2.2.2.1 _ _).mp hGA with hA' | hB'
                  · exact absurd (I.A'.adj_verts _ _ hA').1 hnotA'
                  · exact I.B'_adj_le hB'
                rcases I.D.edges_cover _ _ hBs with hG0 | ⟨F', hF', hF'adj⟩
                · exact absurd (I.D.G0.adj_verts _ _ hG0).1 (Finset.mem_sdiff.mp hprev_I).2
                · have hFeq : F_s = F' := by
                    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hFs
                    obtain ⟨j, hj, hF'_eq⟩ := List.mem_iff_getElem.mp hF'
                    by_cases hij : (⟨i, hi⟩ : Fin I.D.flaps.length) = ⟨j, hj⟩
                    · cases hij; exact hF'_eq
                    · exfalso; exact (Finset.mem_sdiff.mp hprev_I).2 (I.D.flaps_inter_G0 ⟨i, hi⟩ ⟨j, hj⟩ hij
                        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hprev_I).1, hF'_eq ▸ (F'.adj_verts _ _ hF'adj).1⟩))
                  subst hFeq; exact (F_s.adj_verts _ _ hF'adj).2
              have hme_G0 : Q.support[me]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts := by
                by_contra hnot; exact hme_notI (Finset.mem_sdiff.mpr ⟨hme_Fs, hnot⟩)
              have hme_lt : me < m0 := by
                by_contra hge; have hmem : me = m0 := by omega
                have : Q.support[me]'(by rw [SimpleGraph.Walk.length_support]; omega) = z_hit := by congr 1
                exact hzhit_notFs (this ▸ hme_Fs)
              exact ⟨me, hme_pos, hme_lt, hme_G0⟩
          have hnbr_prev :
              (∃ h0 : 0 < r_hit, wR.support[r_hit - 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1)) ∨
              (∃ hL : r_hit < wR.length, wR.support[r_hit + 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1)) := by
            have hget_m0 := hQ_get m0 hm0_le
            by_cases hdir : k_s ≤ k_t
            · simp only [hdir, ↓reduceIte] at hQ_len
              left; refine ⟨hr_pos, ?_⟩
              set zn := wR.support[r_hit - 1]'(by omega)
              have he_zn : s(z_hit, zn) ∈ wR.edges := by
                have hstep := walk_step_mem_edges wR (i := r_hit - 1) (by omega)
                have h1' : wR.support[r_hit - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = zn := rfl
                have h2' : wR.support[r_hit - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = z_hit :=
                  (by congr 1; omega : wR.support[r_hit - 1 + 1]'_ = wR.support[r_hit]'hr_hit).trans heq_rhit
                rw [h1', h2'] at hstep; rwa [Sym2.eq_swap]
              have hzn_G0 : zn ∈ I.D.G0.verts := hnbr_G0 he_zn
              obtain ⟨kn, hkn, heqkn⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).1 zn (List.getElem_mem _))
              have hkn_le_G : kn ≤ wG.length := by have : kn < wG.support.length := hkn; omega
              have hkhit : wG.support[k_s + m0]'(by omega) = z_hit := by simpa only [hdir, ↓reduceDIte] using hget_m0.symm
              have hkn_lt : kn < k_s + m0 := by
                by_contra hge
                rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heqk | hgt
                · have : zn = z_hit := heqkn.symm.trans ((by congr 1; omega : wG.support[kn]'hkn = wG.support[k_s + m0]'(by omega)).trans hkhit)
                  have := (List.Nodup.getElem_inj_iff hwR_path.support_nodup).mp (this.trans heq_rhit.symm); omega
                · have := I.repWalk_G0_order_s wG hwG_path hgt hkn_le_G (hkhit.symm ▸ hzhit_G0) (heqkn.symm ▸ hzn_G0)
                    hr_hit_le (show r_hit - 1 ≤ wR.length by omega) (heq_rhit.trans hkhit.symm) heqkn.symm; omega
              by_cases hkn_ge : k_s ≤ kn
              · have hzn_Q : Q.support[kn - k_s]'(by rw [SimpleGraph.Walk.length_support]; omega) = zn := by
                  have hg := hQ_get (kn - k_s) (by omega); simp only [hdir, ↓reduceDIte] at hg
                  rw [hg]; convert heqkn using 2; omega
                have hzn_mem_wR : zn ∈ wR.support := List.getElem_mem (show r_hit - 1 < wR.support.length by omega)
                exact hzn_Q ▸ hmem_sl0_prev (kn - k_s) (by omega) (hzn_Q.symm ▸ hzn_mem_wR)
              · exfalso
                by_cases hksG0 : wG.support[k_s]'(by omega) ∈ I.D.G0.verts
                · obtain ⟨r_s, hr_s, heqrs⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).2.1 _ (List.getElem_mem _) hksG0)
                  have hr_s_le : r_s ≤ wR.length := by have : r_s < wR.support.length := hr_s; omega
                  have ho1 := I.repWalk_G0_order_s wG hwG_path (by omega) hks (heqkn.symm ▸ hzn_G0) hksG0 (show r_hit - 1 ≤ wR.length by omega) hr_s_le heqkn.symm heqrs
                  have ho2 := I.repWalk_G0_order_s wG hwG_path (by omega) (by omega) hksG0 (hkhit.symm ▸ hzhit_G0) hr_s_le hr_hit_le heqrs (heq_rhit.trans hkhit.symm)
                  omega
                · obtain ⟨mp, hmp0, hmp1, hmp_G0⟩ := hexit_G0_from_flap hksG0
                  have hg_mp : wG.support[k_s + mp]'(by omega) = Q.support[mp]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
                    simpa only [hdir, ↓reduceDIte] using (hQ_get mp (by omega)).symm
                  obtain ⟨r_p, hr_p, heqrp⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).2.1 _ (List.getElem_mem _) (hg_mp.symm ▸ hmp_G0))
                  have hr_p_le : r_p ≤ wR.length := by have : r_p < wR.support.length := hr_p; omega
                  have ho1 := I.repWalk_G0_order_s wG hwG_path (by omega) (by omega) (heqkn.symm ▸ hzn_G0) (hg_mp.symm ▸ hmp_G0) (show r_hit - 1 ≤ wR.length by omega) hr_p_le heqkn.symm heqrp
                  have ho2 := I.repWalk_G0_order_s wG hwG_path (by omega) (by omega) (hg_mp.symm ▸ hmp_G0) (hkhit.symm ▸ hzhit_G0) hr_p_le hr_hit_le heqrp (heq_rhit.trans hkhit.symm)
                  omega
            · simp only [hdir, ↓reduceIte] at hQ_len
              right; refine ⟨hr_lt, ?_⟩
              set zn := wR.support[r_hit + 1]'(by omega)
              have he_zn : s(z_hit, zn) ∈ wR.edges := by
                have hstep := walk_step_mem_edges wR (i := r_hit) hr_lt
                have h1' : wR.support[r_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) = z_hit := heq_rhit
                have h2' : wR.support[r_hit + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = zn := rfl
                rw [h1', h2'] at hstep; exact hstep
              have hzn_G0 : zn ∈ I.D.G0.verts := hnbr_G0 he_zn
              obtain ⟨kn, hkn, heqkn⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).1 zn (List.getElem_mem _))
              have hkn_le_G : kn ≤ wG.length := by have : kn < wG.support.length := hkn; omega
              have hkhit : wG.support[k_s - m0]'(by omega) = z_hit := by simpa only [hdir, ↓reduceDIte] using hget_m0.symm
              have hkn_gt : k_s - m0 < kn := by
                by_contra hle
                rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with heqk | hlt'
                · have : zn = z_hit := heqkn.symm.trans ((by congr 1 : wG.support[kn]'hkn = wG.support[k_s - m0]'(by omega)).trans hkhit)
                  have := (List.Nodup.getElem_inj_iff hwR_path.support_nodup).mp (this.trans heq_rhit.symm); omega
                · have := I.repWalk_G0_order_s wG hwG_path hlt' (by omega) (heqkn.symm ▸ hzn_G0) (hkhit.symm ▸ hzhit_G0)
                    (show r_hit + 1 ≤ wR.length by omega) hr_hit_le heqkn.symm (heq_rhit.trans hkhit.symm); omega
              by_cases hkn_le : kn ≤ k_s
              · have hzn_Q : Q.support[k_s - kn]'(by rw [SimpleGraph.Walk.length_support]; omega) = zn := by
                  have hg := hQ_get (k_s - kn) (by omega); simp only [hdir, ↓reduceDIte] at hg
                  rw [hg]; convert heqkn using 2; omega
                have hzn_mem_wR : zn ∈ wR.support := List.getElem_mem (show r_hit + 1 < wR.support.length by omega)
                exact hzn_Q ▸ hmem_sl0_prev (k_s - kn) (by omega) (hzn_Q.symm ▸ hzn_mem_wR)
              · exfalso
                by_cases hksG0 : wG.support[k_s]'(by omega) ∈ I.D.G0.verts
                · obtain ⟨r_s, hr_s, heqrs⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).2.1 _ (List.getElem_mem _) hksG0)
                  have hr_s_le : r_s ≤ wR.length := by have : r_s < wR.support.length := hr_s; omega
                  have ho1 := I.repWalk_G0_order_s wG hwG_path (by omega) hks (hkhit.symm ▸ hzhit_G0) hksG0 hr_hit_le hr_s_le (heq_rhit.trans hkhit.symm) heqrs
                  have ho2 := I.repWalk_G0_order_s wG hwG_path (by omega) hkn_le_G hksG0 (heqkn.symm ▸ hzn_G0) hr_s_le (show r_hit + 1 ≤ wR.length by omega) heqrs heqkn.symm
                  omega
                · obtain ⟨mp, hmp0, hmp1, hmp_G0⟩ := hexit_G0_from_flap hksG0
                  have hg_mp : wG.support[k_s - mp]'(by omega) = Q.support[mp]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
                    simpa only [hdir, ↓reduceDIte] using (hQ_get mp (by omega)).symm
                  obtain ⟨r_p, hr_p, heqrp⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).2.1 _ (List.getElem_mem _) (hg_mp.symm ▸ hmp_G0))
                  have hr_p_le : r_p ≤ wR.length := by have : r_p < wR.support.length := hr_p; omega
                  have ho1 := I.repWalk_G0_order_s wG hwG_path (by omega) (by omega) (hkhit.symm ▸ hzhit_G0) (hg_mp.symm ▸ hmp_G0) hr_hit_le hr_p_le (heq_rhit.trans hkhit.symm) heqrp
                  have ho2 := I.repWalk_G0_order_s wG hwG_path (by omega) hkn_le_G (hg_mp.symm ▸ hmp_G0) (heqkn.symm ▸ hzn_G0) hr_p_le (show r_hit + 1 ≤ wR.length by omega) heqrp heqkn.symm
                  omega
          exact hP_no_int_cut z_hit hzhit_int
            (Finset.mem_filter.mpr ⟨hm0_fr, u, v, hlt, haH, r_hit, by change r_hit ≤ wR.length; exact hr_hit_le, heq_rhit, hnbr_prev⟩)
        rcases lt_or_gt_of_ne hky_ne_kx with hlt_yx | hgt_yx
        · let sl := walkSlice wG ky kx (by omega) hkx
          let Q := sl.2.2.copy (walkSlice_fst wG ky kx (by omega) hkx) (walkSlice_snd wG ky kx (by omega) hkx)
          have hQlen : Q.length = kx - ky := by simp only [Q, sl, SimpleGraph.Walk.length_copy, walkSlice_len]
          refine hfind_cut hky hkx Q
            (fun z hz => by
              rw [SimpleGraph.Walk.support_copy] at hz
              obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff wG ky kx (by omega) hkx z).mp hz
              exact (hP_iff_wG _).mpr ⟨m, hm, by omega, by omega, rfl⟩)
            (fun z hz => by
              rw [SimpleGraph.Walk.support_copy] at hz
              obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff wG ky kx (by omega) hkx z).mp hz
              by_cases hmeq : m = ky
              · left; subst hmeq; rfl
              · right
                have hzP := (hP_iff_wG _).mpr ⟨m, hm, by omega, by omega, rfl⟩
                refine mem_intern_of_mem_support P (Mhat.varphi_isPath a b hab hadj) hzP ?_ ?_
                · intro h; rcases hP_ends_wG with ⟨hA, _⟩ | ⟨_, hB⟩
                  · have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (h.trans hA.symm); omega
                  · have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (h.trans hB.symm); omega
                · intro h; rcases hP_ends_wG with ⟨_, hB⟩ | ⟨hA, _⟩
                  · have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (h.trans hB.symm); omega
                  · have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (h.trans hA.symm); omega)
            (heqky.symm ▸ hyPrev) (heqkx.symm ▸ hxF)
            (by rw [hQlen]; simp [show ky ≤ kx by omega])
            (fun m hm => by
              simp only [Q, sl, SimpleGraph.Walk.support_copy, show ky ≤ kx by omega, ↓reduceDIte]
              exact walkSlice_getElem wG ky kx (by omega) hkx m (by rw [hQlen] at hm; omega))
        · let sl := walkSlice wG kx ky (by omega) hky
          let Q := sl.2.2.reverse.copy (walkSlice_snd wG kx ky (by omega) hky) (walkSlice_fst wG kx ky (by omega) hky)
          have hQlen : Q.length = ky - kx := by
            simp only [Q, sl, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse, walkSlice_len]
          refine hfind_cut hky hkx Q
            (fun z hz => by
              rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
              obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff wG kx ky (by omega) hky z).mp hz
              exact (hP_iff_wG _).mpr ⟨m, hm, by omega, by omega, rfl⟩)
            (fun z hz => by
              rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
              obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff wG kx ky (by omega) hky z).mp hz
              by_cases hmeq : m = ky
              · left; subst hmeq; rfl
              · right
                have hzP := (hP_iff_wG _).mpr ⟨m, hm, by omega, by omega, rfl⟩
                refine mem_intern_of_mem_support P (Mhat.varphi_isPath a b hab hadj) hzP ?_ ?_
                · intro h; rcases hP_ends_wG with ⟨hA, _⟩ | ⟨_, hB⟩
                  · have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (h.trans hA.symm); omega
                  · have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (h.trans hB.symm); omega
                · intro h; rcases hP_ends_wG with ⟨_, hB⟩ | ⟨hA, _⟩
                  · have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (h.trans hB.symm); omega
                  · have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (h.trans hA.symm); omega)
            (heqky.symm ▸ hyPrev) (heqkx.symm ▸ hxF)
            (by rw [hQlen]; simp [show ¬ ky ≤ kx by omega])
            (fun m hm => by
              have hnotle : ¬ ky ≤ kx := by omega
              simp only [Q, sl, SimpleGraph.Walk.support_copy, hnotle, ↓reduceDIte]
              have hsl_len : sl.2.2.support.length = ky - kx + 1 := by
                rw [SimpleGraph.Walk.length_support, walkSlice_len]
              have hcast : sl.2.2.reverse.support[m]'(by rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse, walkSlice_len]; rw [hQlen] at hm; omega) =
                  sl.2.2.support.reverse[m]'(by rw [List.length_reverse, hsl_len]; rw [hQlen] at hm; omega) := by
                simp only [SimpleGraph.Walk.support_reverse]
              rw [hcast, List.getElem_reverse]
              have hws := walkSlice_getElem wG kx ky (by omega) hky (ky - kx - m) (by rw [hQlen] at hm; omega)
              have hsub1 : sl.2.2.support.length - 1 - m = ky - kx - m := by omega
              have hsub2 : kx + (ky - kx - m) = ky - m := by omega
              have hcast2 : sl.2.2.support[sl.2.2.support.length - 1 - m]'(by omega) =
                  sl.2.2.support[ky - kx - m]'(by omega) := by congr 1
              rw [hcast2, hws]; congr 1)
      obtain ⟨idxY, hidxY, heqY⟩ := List.mem_iff_getElem.mp hyP
      have hPlen := SimpleGraph.Walk.length_support P
      let slR := walkSlice P idxY P.length (by omega) le_rfl
      let slL := walkSlice P 0 idxY (Nat.zero_le _) (by omega)
      have hnofr_R : ∀ m (hm : m < slR.2.2.length),
          slR.2.2.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.frameVerts ℓ := by
        intro m hm
        have hlenR' : slR.2.2.length = P.length - idxY := walkSlice_len P idxY P.length (by omega) le_rfl
        have hm' : m < P.length - idxY := by omega
        rw [walkSlice_getElem P idxY P.length (by omega) le_rfl m (by omega)]
        by_cases hm0 : idxY + m = 0
        · have heq0 : P.support[idxY + m]'(by omega) = y := by
            have : P.support[idxY + m]'(by omega) = P.support[idxY]'hidxY := by congr 1; omega
            exact this.trans heqY
          rw [heq0]; intro hF
          have hyG0 : y ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ hF)
          rcases (W.mem_diskVerts_iff (ℓ - 1) y).mp ((I.mem_diskExtVerts_of_mem_G0 W hyG0).mp hyPrev) with ⟨t, ht, hfr⟩
          exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfr hF
        · exact hno_int_fr _ (mem_tail_dropLast_of_getElem_u P (by omega) (by omega))
      have hnofr_L : ∀ m (hm : m < slL.2.2.reverse.length),
          slL.2.2.reverse.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.frameVerts ℓ := by
        intro m hm
        have hlenL' : slL.2.2.length = idxY := by simpa using walkSlice_len P 0 idxY (Nat.zero_le _) (by omega)
        rw [SimpleGraph.Walk.length_reverse] at hm
        have hslL_supp : slL.2.2.support.length = idxY + 1 := by rw [SimpleGraph.Walk.length_support, hlenL']
        have hcast0 : slL.2.2.reverse.support[m]'(by rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega) =
            slL.2.2.support.reverse[m]'(by rw [List.length_reverse, hslL_supp]; omega) := by
          simp only [SimpleGraph.Walk.support_reverse]
        rw [hcast0, List.getElem_reverse]
        have hget := walkSlice_getElem P 0 idxY (Nat.zero_le _) (by omega) (idxY - m) (by omega)
        have hcast : slL.2.2.support[slL.2.2.support.length - 1 - m]'(by omega) = P.support[idxY - m]'(by omega) := by
          have : slL.2.2.support[slL.2.2.support.length - 1 - m]'(by omega) = slL.2.2.support[idxY - m]'(by omega) := by congr 1; omega
          rw [this, hget]; simp
        rw [hcast]
        by_cases hmL : idxY - m = P.length
        · have heq0 : P.support[idxY - m]'(by omega) = y := by
            have : P.support[idxY - m]'(by omega) = P.support[idxY]'hidxY := by congr 1; omega
            exact this.trans heqY
          rw [heq0]; intro hF
          have hyG0 : y ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ hF)
          rcases (W.mem_diskVerts_iff (ℓ - 1) y).mp ((I.mem_diskExtVerts_of_mem_G0 W hyG0).mp hyPrev) with ⟨t, ht, hfr⟩
          exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfr hF
        · exact hno_int_fr _ (mem_tail_dropLast_of_getElem_u P (by omega) (by omega))
      have hstayR := I.G_walk_stays_in_diskExt W hℓ1 hℓq slR.2.2
        (fun z hz => by
          obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff P idxY P.length (by omega) le_rfl z).mp hz
          exact hP_noA _ (List.getElem_mem _))
        (by rw [walkSlice_fst P idxY P.length (by omega) le_rfl, heqY]; exact hyPrev) hnofr_R
      have hstayL := I.G_walk_stays_in_diskExt W hℓ1 hℓq slL.2.2.reverse
        (fun z hz => by
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
          obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff P 0 idxY (Nat.zero_le _) (by omega) z).mp hz
          exact hP_noA _ (List.getElem_mem _))
        (by rw [walkSlice_snd P 0 idxY (Nat.zero_le _) (by omega), heqY]; exact hyPrev) hnofr_L
      have hall_D : ∀ x ∈ P.support, x ∈ I.diskExtVerts W ℓ := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        by_cases hle : idxY ≤ k
        · have hlenR' : slR.2.2.length = P.length - idxY := walkSlice_len P idxY P.length (by omega) le_rfl
          have hget := walkSlice_getElem P idxY P.length (by omega) le_rfl (k - idxY) (by omega)
          have hst := (hstayR (k - idxY) (by omega)).1
          rw [hget] at hst
          have hadd : idxY + (k - idxY) = k := by omega
          simpa only [hadd] using hst
        · have hlenL' : slL.2.2.length = idxY := by simpa using walkSlice_len P 0 idxY (Nat.zero_le _) (by omega)
          have hslL_supp : slL.2.2.support.length = idxY + 1 := by rw [SimpleGraph.Walk.length_support, hlenL']
          have hst := (hstayL (idxY - k) (by rw [SimpleGraph.Walk.length_reverse]; omega)).1
          have hcast0 : slL.2.2.reverse.support[idxY - k]'(by rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega) =
              slL.2.2.support.reverse[idxY - k]'(by rw [List.length_reverse, hslL_supp]; omega) := by
            simp only [SimpleGraph.Walk.support_reverse]
          rw [hcast0, List.getElem_reverse] at hst
          have hget := walkSlice_getElem P 0 idxY (Nat.zero_le _) (by omega) k (by omega)
          have hcast : slL.2.2.support[slL.2.2.support.length - 1 - (idxY - k)]'(by omega) =
              slL.2.2.support[k]'(by omega) := by congr 1; omega
          rw [hcast, hget] at hst; simpa using hst
      refine ⟨hall_D _ P.start_mem_support, hall_D _ P.end_mem_support, hall_D, ?_⟩
      intro x hxR hxnea hxneb
      have hxP : x ∈ P.support := (I.repWalk_props P).1 x hxR
      have hx_int : x ∈ P.support.tail.dropLast :=
        mem_intern_of_mem_support P (Mhat.varphi_isPath a b hab hadj) hxP hxnea hxneb
      rcases I.mem_diskExtVerts_prev_or_frame_or_flap W hℓ1 (hall_D x hxP) with hPrev | hFr | ⟨F, hF, _, hI, p, hpP, hpFr⟩
      · exact hPrev
      · exact absurd hFr (hno_int_fr x hx_int)
      · exfalso
        have hF_sub_U : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ 3) := fun z hz =>
          (I.mem_extRegion_iff _ z).mpr (Or.inr ⟨F, hF, ⟨p, Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hpP).1, (W.mem_frameBandVerts_iff ℓ 3 p).mpr ⟨ℓ, by omega, by omega, hpFr⟩⟩⟩, hz⟩)
        have hno_a : Mhat.phi a ∉ I.D.interior F := fun h => by
          rcases hend_mem _ (Finset.mem_insert_self _ _) with hT | hK
          · exact htf_star.1 _ hT (hF_sub_U (Finset.mem_sdiff.mp h).1)
          · exact (Finset.mem_sdiff.mp h).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (Finset.mem_filter.mp hK).1))
        have hno_b : Mhat.phi b ∉ I.D.interior F := fun h => by
          rcases hend_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with hT | hK
          · exact htf_star.1 _ hT (hF_sub_U (Finset.mem_sdiff.mp h).1)
          · exact (Finset.mem_sdiff.mp h).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (Finset.mem_filter.mp hK).1))
        have hno_A : ∀ a' ∈ I.A, ∀ z ∈ F.verts, s(a', z) ∉ P.edges := fun a' ha' _ _ he =>
          hP_noA a' (P.fst_mem_support_of_mem_edges he) ha'
        exact (I.repWalk_props P).2.2.2.2 F hF (Mhat.varphi_isPath a b hab hadj) hno_a hno_b hno_A x hxR hI
    · push Not at hhas_prev
      right; right
      exact ⟨haNotA, hbNotA, hhas_prev, hframe_same_cell⟩

/-- The `(ℓ, η)`-restriction rooted graph `H'` (`[FLPSZ, Definition 12.8]`,
dropping the exterior-arch edges whose path leaves `I.diskExtVerts W ℓ`). -/
@[expose] public noncomputable def restrictGraph (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ : ℕ) {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ 3 M) : RootedGraph :=
  let Hhat := I.extendGraph W ℓ M
  let Mhat := I.extendWitness W M htf
  let V' := Hhat.graph.verts.filter fun v => Mhat.phi v ∈ I.diskExtVerts W ℓ
  let adjRel : ℕ → ℕ → Prop := fun x y =>
    x ∈ V' ∧ y ∈ V' ∧
    ∃ hadj : Hhat.graph.adj.Adj x y,
      (∃ hlt : x < y, ∀ z ∈ (Mhat.varphi x y hlt hadj).support, z ∈ I.diskExtVerts W ℓ) ∨
      (∃ hgt : y < x, ∀ z ∈ (Mhat.varphi y x hgt hadj.symm).support, z ∈ I.diskExtVerts W ℓ)
  { graph :=
      { verts := V'
        adj :=
          { Adj := adjRel
            symm := ⟨fun _ _ ⟨hx, hy, hadj, h⟩ => ⟨hy, hx, hadj.symm, h.symm⟩⟩
            loopless := ⟨fun x ⟨_, _, hadj, _⟩ => Hhat.graph.adj.loopless.irrefl x hadj⟩ }
        adj_verts := fun _ _ ⟨hx, hy, _, _⟩ => ⟨hx, hy⟩ }
    roots := V' ∩ Hhat.roots
    roots_sub := Finset.inter_subset_left
    label := Hhat.label
    label_inj := fun u hu v hv => Hhat.label_inj u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 }

open Classical in
/-- The restriction apex-neighborhood map `out'(v) = I.A ∩ N_{G'}(φ*(v))`
(`[FLPSZ, Definition 12.8]`). -/
@[expose] public noncomputable def restrictOut (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) : ℕ → Finset ℕ :=
  fun v => I.A.filter fun a => M.realization.adj.Adj a ((I.apexWitness M).phi v)

set_option maxHeartbeats 800000 in
/-- **Lemma 12.1** (`[FLPSZ, Lemma 12.1]`, `def:restrictIsPartial`):
For any `(ℓ, η)`-untangled witness `M : RootedTopoMinor H I.G` (`1 ≤ ℓ < q`,
`|E(H)| + is(H) ≤ I.δ_star`), `restrict` produces a valid `(ℓ, η)`-partial solution
`P : I.PartialSolution W ℓ η` with `P.H = I.apexGraph M`, `P.H' = I.restrictGraph W ℓ M hunt.1`,
`P.out = I.restrictOut M`, and `P.M_phys.phi = (I.extendWitness W M hunt.1).phi` on `V(H')`. -/
public theorem lemma_12_1_restrict_is_partial (I : FlpszInstance) {q ℓ η : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {H : RootedGraph} (hH : H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ I.δ_star)
    (M : RootedTopoMinor H I.G) (hunt : I.IsWitnessUntangled W ℓ η M) :
    ∃ P : I.PartialSolution W ℓ η,
      P.H = I.apexGraph M ∧
      P.H' = I.restrictGraph W ℓ M hunt.1 ∧
      P.out = I.restrictOut M ∧
      (∀ v ∈ P.H'.graph.verts, P.M_phys.phi v = (I.extendWitness W M hunt.1).phi v) := by
  classical
  set Hstar := I.apexGraph M
  set Mstar := I.apexWitness M
  set Hhat := I.extendGraph W ℓ M
  set Mhat := I.extendWitness W M hunt.1
  set H' := I.restrictGraph W ℓ M hunt.1
  have hunt' := hunt
  obtain ⟨htf3, _, _, hseg_cov, _⟩ := hunt'
  have htf_star := I.apexWitness_termFree W M htf3
  obtain ⟨hK_lr, hK_uniq, hK_card⟩ := I.extCutSet_props W hℓ1 hℓq M hunt
  -- `V(H') \ V(H*) = (I.extCutSet W ℓ M).image (subBase Hstar + ·)`
  have hC_eq : H'.graph.verts \ Hstar.graph.verts = (I.extCutSet W ℓ M).image (fun z => subBase Hstar + z) := by
    ext v
    simp only [H', restrictGraph, extendGraph, subGraph, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hS | ⟨z, hzK, rfl⟩, _⟩, hnotS⟩
      · exact absurd hS hnotS
      · exact ⟨z, hzK, rfl⟩
    · rintro ⟨z, hzK, rfl⟩
      have hphi : Mhat.phi (subBase Hstar + z) = z := by
        unfold Mhat extendWitness subWitness subPhi; dsimp only
        rw [ite_eq_right_iff.mpr fun h => absurd h (subBase_add_not_mem z), Nat.add_sub_cancel_left]
      have hzD : z ∈ I.diskExtVerts W ℓ :=
        (I.mem_diskExtVerts_iff W ℓ z).mpr (Or.inl ((W.mem_diskVerts_iff ℓ z).mpr
          ⟨ℓ, le_rfl, (Finset.mem_filter.mp hzK).1⟩))
      exact ⟨⟨Or.inr ⟨z, hzK, rfl⟩, hphi.symm ▸ hzD⟩, subBase_add_not_mem z⟩
  have hT_prev : ∀ v ∈ H'.graph.verts ∩ Hstar.graph.verts,
      Mhat.phi v = Mstar.phi v ∧ Mstar.phi v ∈ I.diskExtVerts W (ℓ - 1) ∧ Mstar.phi v ∉ I.A := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hv', hvS⟩
    have hphi : Mhat.phi v = Mstar.phi v := by
      unfold Mhat extendWitness subWitness subPhi; dsimp only
      rw [ite_eq_left_iff.mpr fun h => absurd hvS h]
    have hvD : Mstar.phi v ∈ I.diskExtVerts W ℓ := hphi ▸ (Finset.mem_filter.mp hv').2
    have hvNotA : Mstar.phi v ∉ I.A := fun hA =>
      I.diskExtVerts_disjoint_A W ℓ (Finset.mem_inter.mpr ⟨hvD, hA⟩)
    refine ⟨hphi, ?_, hvNotA⟩
    rcases I.mem_diskExtVerts_prev_or_frame_or_flap W hℓ1 hvD with hPrev | hFr | ⟨F, hF, _, hI, p, hpP, hpFr⟩
    · exact hPrev
    · exfalso; exact htf_star.1 _ (Finset.mem_image.mpr ⟨v, hvS, rfl⟩)
        ((I.mem_extRegion_iff _ _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr ⟨ℓ, by omega, by omega, hFr⟩)))
    · exfalso; exact htf_star.1 _ (Finset.mem_image.mpr ⟨v, hvS, rfl⟩)
        ((I.mem_extRegion_iff _ _).mpr (Or.inr ⟨F, hF, ⟨p, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hpP).1, (W.mem_frameBandVerts_iff ℓ 3 p).mpr ⟨ℓ, by omega, by omega, hpFr⟩⟩⟩,
          (Finset.mem_sdiff.mp hI).1⟩))
  -- Helper: an edge `{x, y}` of `Hhat` with `x, y ∈ V(H*)` is an edge of `H*`.
  have hedge_star_of_hat : ∀ x y, x ∈ Hstar.graph.verts → y ∈ Hstar.graph.verts →
      Hhat.graph.adj.Adj x y → Hstar.graph.adj.Adj x y := by
    intro x y hxS hyS hadj_hat
    have hne : x ≠ y := Hhat.graph.adj.ne_of_adj hadj_hat
    have hdir : ∀ {a b : ℕ} (hab : a < b), a ∈ Hstar.graph.verts → b ∈ Hstar.graph.verts →
        Hhat.graph.adj.Adj a b → Hstar.graph.adj.Adj a b := by
      intro a b hab haS hbS hadj'
      obtain ⟨us, vs, hus, has, rs, hrs, hpair_s, _, _, _, _, _⟩ :=
        subWitness_edge_spec Mstar (I.extCutSet_disj_term W M htf3) (I.extCutSet_sub_real W M) hab hadj'
      have hchk : ∀ {j : ℕ} (hj : j < (walkCutIdxs (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M)).length) {z : ℕ},
          z ∈ Hstar.graph.verts →
          z = subVertOf us vs (subBase Hstar) (Mstar.varphi us vs hus has)
            ((walkCutIdxs (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M))[j]'hj) →
          z = us ∨ z = vs := by
        intro j hj z hzS heq
        unfold subVertOf at heq
        by_cases h0 : (walkCutIdxs _ _)[j]'hj = 0
        · simp only [h0, ↓reduceIte] at heq; exact Or.inl heq
        · simp only [h0, ↓reduceIte] at heq
          by_cases hL : (walkCutIdxs _ _)[j]'hj = (Mstar.varphi us vs hus has).length
          · simp only [hL, ↓reduceIte] at heq; exact Or.inr heq
          · simp only [hL, ↓reduceIte] at heq
            have hle := ((mem_walkCutIdxs_iff _ _ _).mp (List.getElem_mem hj)).1
            have hls : (walkCutIdxs _ _)[j]'hj < (Mstar.varphi us vs hus has).support.length := by
              rw [SimpleGraph.Walk.length_support]; omega
            simp only [hls, ↓reduceDIte] at heq
            exact absurd (heq ▸ hzS) (subBase_add_not_mem _)
      rcases hpair_s with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hchk (by omega) haS h1 with rfl | rfl <;> rcases hchk hrs hbS h2 with rfl | rfl
        · exact absurd rfl (Nat.ne_of_lt hab)
        · exact has
        · exact has.symm
        · exact absurd rfl (Nat.ne_of_lt hab)
      · rcases hchk hrs haS h1 with rfl | rfl <;> rcases hchk (by omega) hbS h2 with rfl | rfl
        · exact absurd rfl (Nat.ne_of_lt hab)
        · exact has
        · exact has.symm
        · exact absurd rfl (Nat.ne_of_lt hab)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdir hlt hxS hyS hadj_hat
    · exact (hdir hgt hyS hxS hadj_hat.symm).symm
  -- 1. `TP_size` bound
  have hTP_size : (H'.graph.verts ∩ Hstar.graph.verts).card +
      (H'.graph.edgePairs.filter fun p => p.1 ∈ Hstar.graph.verts ∧ p.2 ∈ Hstar.graph.verts).card ≤
      I.snapBound := by
    let V0 := Hstar.graph.verts.filter fun v => Mstar.phi v ∉ I.A
    let E0 := Hstar.graph.edgePairs.filter fun p => p.1 ∈ V0 ∧ p.2 ∈ V0
    have hV_sub : H'.graph.verts ∩ Hstar.graph.verts ⊆ V0 := fun v hv =>
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hv).2, (hT_prev v hv).2.2⟩
    have hE_sub : (H'.graph.edgePairs.filter fun p => p.1 ∈ Hstar.graph.verts ∧ p.2 ∈ Hstar.graph.verts) ⊆ E0 := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpE, h1S, h2S⟩
      rcases Finset.mem_filter.mp hpE with ⟨hpProd, hlt, hadj'⟩
      rcases Finset.mem_product.mp hpProd with ⟨h1', h2'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h1S, h2S⟩, hlt, hedge_star_of_hat p.1 p.2 h1S h2S hadj'.2.2.choose⟩,
        hV_sub (Finset.mem_inter.mpr ⟨h1', h1S⟩), hV_sub (Finset.mem_inter.mpr ⟨h2', h2S⟩)⟩
    exact le_trans (Nat.add_le_add (Finset.card_le_card hV_sub) (Finset.card_le_card hE_sub))
      (I.apexGraph_nonA_size_le M hH)
  -- 2. Degree-1 for every `u ∈ V(H') \ V(H*)`
  have hdeg1_C : ∀ u ∈ H'.graph.verts \ Hstar.graph.verts, ∃! w, H'.graph.adj.Adj u w := by
    intro u hu
    rw [hC_eq] at hu
    obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hu
    have hphi_u : Mhat.phi (subBase Hstar + z) = z := by
      unfold Mhat extendWitness subWitness subPhi; dsimp only
      rw [ite_eq_right_iff.mpr fun h => absurd h (subBase_add_not_mem z), Nat.add_sub_cancel_left]
    have hz_real := I.extCutSet_sub_real W M z hzK
    have hz_notT := I.extCutSet_disj_term W M htf3 z hzK
    obtain ⟨us, vs, hus, has, kz, hkz, heqkz⟩ :
        ∃ (us vs : ℕ) (hus : us < vs) (has : Hstar.graph.adj.Adj us vs) (kz : ℕ)
          (hkz : kz < (Mstar.varphi us vs hus has).support.length),
          (Mstar.varphi us vs hus has).support[kz]'hkz = z := by
      rcases Finset.mem_union.mp hz_real with hT | hbi
      · exact absurd hT hz_notT
      · obtain ⟨p, _, hzp⟩ := Finset.mem_biUnion.mp hbi
        split_ifs at hzp with hp
        · obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hzp)
          exact ⟨p.1, p.2, hp.1, hp.2, k, hk, heq⟩
        · simp at hzp
    let ws := Mstar.varphi us vs hus has
    let cs := walkCutIdxs ws (I.extCutSet W ℓ M)
    have hlen_ws : ws.support.length = ws.length + 1 := SimpleGraph.Walk.length_support ws
    have hkz_le : kz ≤ ws.length := by have : kz < ws.support.length := hkz; omega
    have hkz0 : 0 < kz := by
      by_contra h0; have : kz = 0 := by omega
      subst this; rw [walk_support_zero ws] at heqkz
      exact hz_notT (heqkz ▸ Finset.mem_image.mpr ⟨us, (Hstar.graph.adj_verts _ _ has).1, rfl⟩)
    have hkzL : kz < ws.length := by
      by_contra hL; have : kz = ws.length := by omega
      subst this; rw [walk_support_last ws] at heqkz
      exact hz_notT (heqkz ▸ Finset.mem_image.mpr ⟨vs, (Hstar.graph.adj_verts _ _ has).2, rfl⟩)
    obtain ⟨rz, hrz, hcrz⟩ := List.mem_iff_getElem.mp
      ((mem_walkCutIdxs_iff ws _ kz).mpr ⟨hkz_le, Or.inr (Or.inr ⟨hkz, heqkz.symm ▸ hzK⟩)⟩)
    have hrz_cs : rz < cs.length := hrz
    have hne_phi : Mstar.phi us ≠ Mstar.phi vs := fun h => by
      have := Mstar.phi_inj _ (Hstar.graph.adj_verts _ _ has).1 _ (Hstar.graph.adj_verts _ _ has).2 h; omega
    have hrz0 : 0 < rz := by
      by_contra h0; have : rz = 0 := by omega
      subst this; rw [walkCutIdxs_getElem_zero ws _ hne_phi] at hcrz; omega
    have hrzL : rz + 1 < cs.length := by
      by_contra hL; have : rz = cs.length - 1 := by omega
      subst this; rw [walkCutIdxs_getElem_last ws _ hne_phi] at hcrz; omega
    have hu_eq : subVertOf us vs (subBase Hstar) ws (cs[rz]'hrz) = subBase Hstar + z := by
      unfold subVertOf; rw [hcrz, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        dite_eq_left_of_eq_true (eq_true hkz), heqkz]
    let xL := subVertOf us vs (subBase Hstar) ws (cs[rz - 1]'(by omega))
    let xR := subVertOf us vs (subBase Hstar) ws (cs[rz + 1]'hrzL)
    have hrz1_lt : rz - 1 + 1 < cs.length := by omega
    have hrz_eq1 : cs[rz - 1 + 1]'hrz1_lt = cs[rz]'hrz := by congr 1; omega
    have hadjL : Hhat.graph.adj.Adj (subBase Hstar + z) xL :=
      ⟨us, vs, hus, has, rz - 1, hrz1_lt,
        Or.inr ⟨(congrArg (subVertOf us vs (subBase Hstar) ws) hrz_eq1).trans hu_eq |>.symm, rfl⟩⟩
    have hadjR : Hhat.graph.adj.Adj (subBase Hstar + z) xR :=
      ⟨us, vs, hus, has, rz, hrzL, Or.inl ⟨hu_eq.symm, rfl⟩⟩
    have hnbrs_hat : ∀ w, Hhat.graph.adj.Adj (subBase Hstar + z) w → w = xL ∨ w = xR := by
      intro w hadjw
      obtain ⟨us', vs', hus', has', r', hr', hpair'⟩ := hadjw
      have hloc : ∀ {j : ℕ} (hj : j < (walkCutIdxs (Mstar.varphi us' vs' hus' has') (I.extCutSet W ℓ M)).length),
          subBase Hstar + z = subVertOf us' vs' (subBase Hstar) (Mstar.varphi us' vs' hus' has')
            ((walkCutIdxs (Mstar.varphi us' vs' hus' has') (I.extCutSet W ℓ M))[j]'hj) →
          us' = us ∧ vs' = vs ∧ j = rz := by
        intro j hj heq'
        let ws' := Mstar.varphi us' vs' hus' has'
        let idx' := (walkCutIdxs ws' (I.extCutSet W ℓ M))[j]'hj
        change subBase Hstar + z = subVertOf us' vs' (subBase Hstar) ws' idx' at heq'
        have hle' := ((mem_walkCutIdxs_iff ws' _ idx').mp (List.getElem_mem hj)).1
        have hlen' := SimpleGraph.Walk.length_support ws'
        have h0' : idx' ≠ 0 := fun h => by
          unfold subVertOf at heq'; simp only [h, ↓reduceIte] at heq'
          exact subBase_add_not_mem z (heq' ▸ (Hstar.graph.adj_verts _ _ has').1)
        have hL' : idx' ≠ ws'.length := fun h => by
          unfold subVertOf at heq'
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0'), ite_eq_left_of_eq_true _ _ (eq_true h)] at heq'
          exact subBase_add_not_mem z (heq'.symm ▸ (Hstar.graph.adj_verts _ _ has').2)
        have hwz' : ws'.support[idx']'(by omega) = z := by
          unfold subVertOf at heq'
          simp only [h0', hL', ↓reduceIte, show idx' < ws'.support.length by omega, ↓reduceDIte] at heq'
          omega
        have huv_eq : (us', vs') = (us, vs) := by
          by_contra hne
          exact Mstar.intern_disjoint us' vs' hus' has' us vs hus has hne z
            (hwz' ▸ mem_tail_dropLast_of_getElem_u ws' (by omega) (by omega))
            (heqkz ▸ mem_tail_dropLast_of_getElem_u ws hkz0 hkzL)
        rcases Prod.mk.inj huv_eq with ⟨rfl, rfl⟩
        have hidx_eq := (List.Nodup.getElem_inj_iff (Mstar.varphi_isPath us' vs' hus' has').support_nodup).mp (hwz'.trans heqkz.symm)
        exact ⟨rfl, rfl, (List.Nodup.getElem_inj_iff (walkCutIdxs_nodup ws _)).mp (hidx_eq.trans hcrz.symm)⟩
      rcases hpair' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, rfl, rfl⟩ := hloc (Nat.lt_of_succ_lt hr') h1; exact Or.inr h2
      · obtain ⟨rfl, rfl, hr_eq⟩ := hloc hr' h1
        have hr_sub : r' = rz - 1 := by omega
        left; rw [h2]; dsimp only [xL]; congr 1; simp only [cs, ws]; congr 1
    have h_in_H'_iff : ∀ {w : ℕ} (hadjw : Hhat.graph.adj.Adj (subBase Hstar + z) w),
        H'.graph.adj.Adj (subBase Hstar + z) w ↔
        (∃ hlt : subBase Hstar + z < w, ∀ y ∈ (Mhat.varphi (subBase Hstar + z) w hlt hadjw).support, y ∈ I.diskExtVerts W ℓ) ∨
        (∃ hgt : w < subBase Hstar + z, ∀ y ∈ (Mhat.varphi w (subBase Hstar + z) hgt hadjw.symm).support, y ∈ I.diskExtVerts W ℓ) := by
      intro w hadjw
      refine ⟨fun ⟨_, _, _, h⟩ => h, fun h => ?_⟩
      have hu' : subBase Hstar + z ∈ H'.graph.verts :=
        (Finset.mem_sdiff.mp (by rw [hC_eq]; exact Finset.mem_image.mpr ⟨z, hzK, rfl⟩)).1
      have hw' : w ∈ H'.graph.verts := by
        refine Finset.mem_filter.mpr ⟨(Hhat.graph.adj_verts _ _ hadjw).2, ?_⟩
        rcases h with ⟨hlt, hall⟩ | ⟨hgt, hall⟩
        · exact hall _ (Mhat.varphi _ _ hlt hadjw).end_mem_support
        · exact hall _ (Mhat.varphi _ _ hgt hadjw.symm).start_mem_support
      exact ⟨hu', hw', hadjw, h⟩
    -- Relate `ws` to parent edge `(u₀, v₀)` of `H`, `wG = M.varphi u₀ v₀`, `wR = M'.varphi u₀ v₀`:
    have hnotA_ws : Mstar.phi us ∉ I.A ∧ Mstar.phi vs ∉ I.A := by
      by_contra h; rw [not_and_or, not_not, not_not] at h
      have hlen1 : ws.length = 1 := (I.apexWitness_apex_edge_len_one M hus has h).1; omega
    have hws_noA : ∀ y ∈ ws.support, y ∉ I.A :=
      I.apexWitness_nonA_edge_avoid_A M hus has hnotA_ws.1 hnotA_ws.2
    obtain ⟨u₀, v₀, hu0, haH0, _, _, _, hSsub, _, _, hSedges, _⟩ :=
      subWitness_edge_spec M (I.apexCutSet_disj M) (I.apexCutSet_sub M) hus has
    let wG := M.varphi u₀ v₀ hu0 haH0
    let wR := (I.repWitness M).varphi u₀ v₀ hu0 haH0
    have hwG_path := M.varphi_isPath u₀ v₀ hu0 haH0
    have hwR_path := (I.repWalk_props wG).2.2.1 hwG_path
    have hlenR : wR.support.length = wR.length + 1 := SimpleGraph.Walk.length_support wR
    have hlenG : wG.support.length = wG.length + 1 := SimpleGraph.Walk.length_support wG
    have hz_G0 : z ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (Finset.mem_filter.mp hzK).1)
    have hz_wG : z ∈ wG.support := by
      obtain ⟨m, _, _, _, heqm⟩ := hSsub z (heqkz ▸ List.getElem_mem hkz); exact heqm ▸ List.getElem_mem _
    obtain ⟨m_z, hm_z, heqmz⟩ := List.mem_iff_getElem.mp hz_wG
    obtain ⟨kR, hkR, heqkR⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).2.1 z hz_wG hz_G0)
    have hkR_le : kR ≤ wR.length := by have : kR < wR.support.length := hkR; omega
    obtain ⟨a₀, b₀, ha0k, hkb0, hseg⟩ := hseg_cov u₀ v₀ hu0 haH0 kR hkR_le (heqkR.symm ▸ (Finset.mem_filter.mp hzK).1)
    have hkr_pos : 0 < kR := by
      by_contra h0; have hk0 : kR = 0 := by omega
      have hz0 : wR.support[0]'(by omega) = z := by
        have : wR.support[0]'(by omega) = wR.support[kR]'hkR := by congr 1; omega
        exact this.trans heqkR
      rw [walk_support_zero wR] at hz0
      exact htf3.1 _ (Finset.mem_image.mpr ⟨u₀, (H.graph.adj_verts _ _ haH0).1, rfl⟩)
        ((I.mem_extRegion_iff _ _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr ⟨ℓ, by omega, by omega, hz0 ▸ (Finset.mem_filter.mp hzK).1⟩)))
    have hkr_lt : kR < wR.length := by
      by_contra hL; have hkL : kR = wR.length := by omega
      have hzL : wR.support[wR.length]'(by omega) = z := by
        have : wR.support[wR.length]'(by omega) = wR.support[kR]'hkR := by congr 1; omega
        exact this.trans heqkR
      rw [walk_support_last wR] at hzL
      exact htf3.1 _ (Finset.mem_image.mpr ⟨v₀, (H.graph.adj_verts _ _ haH0).2, rfl⟩)
        ((I.mem_extRegion_iff _ _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr ⟨ℓ, by omega, by omega, hzL ▸ (Finset.mem_filter.mp hzK).1⟩)))
    -- Exact characterization of the two `wR`-neighbors of `z`: ONE is in `I.diskExtVerts W (ℓ - 1)`,
    -- and the OTHER is either outside `I.diskExtVerts W ℓ` or in the SAME `Frame[ℓ]` cell as `z`!
    have hxor_wR :
        (wR.support[kR - 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1) ∧
          (wR.support[kR + 1]'(by omega) ∉ I.diskExtVerts W ℓ ∨
            ∃ i j, Workspace.inFrame q ℓ i j ∧ z ∈ W.cell i j ∧ wR.support[kR + 1]'(by omega) ∈ W.cell i j)) ∨
        (wR.support[kR + 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1) ∧
          (wR.support[kR - 1]'(by omega) ∉ I.diskExtVerts W ℓ ∨
            ∃ i j, Workspace.inFrame q ℓ i j ∧ z ∈ W.cell i j ∧ wR.support[kR - 1]'(by omega) ∈ W.cell i j)) := by
      have hnot_prev : ∀ {p : Fin (2 * q) × Fin (2 * q)} {y : ℕ},
          Workspace.inFrame q ℓ p.1 p.2 → y ∈ W.cell p.1 p.2 → y ∉ I.diskExtVerts W (ℓ - 1) := by
        intro p y hfp hcy hyP
        have hyG0 : y ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hcy)
        rcases (W.mem_diskVerts_iff (ℓ - 1) y).mp ((I.mem_diskExtVerts_of_mem_G0 W hyG0).mp hyP) with ⟨t, ht, hyfr⟩
        exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hyfr
          ((W.mem_frameVerts_iff ℓ y).mpr ⟨p.1, p.2, hfp, hcy⟩)
      have hget_r : ∀ {m₁ m₂ : ℕ} (h1 : m₁ < wR.support.length) (h2 : m₂ < wR.support.length),
          m₁ = m₂ → wR.support[m₁]'h1 = wR.support[m₂]'h2 := by rintro _ _ _ _ rfl; rfl
      have hznbr : wR.support[kR - 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1) ∨
          wR.support[kR + 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1) := by
        obtain ⟨_, u₁, v₁, hu1, ha1, k₁, hk1, heq1, hnb1⟩ := Finset.mem_filter.mp hzK
        have huv_eq : (u₁, v₁) = (u₀, v₀) := by
          by_contra hne
          have hz_int1 : z ∈ ((I.repWitness M).varphi u₁ v₁ hu1 ha1).support.tail.dropLast :=
            mem_intern_of_mem_support _ ((I.repWitness M).varphi_isPath u₁ v₁ hu1 ha1)
              (heq1 ▸ List.getElem_mem _)
              (fun h => htf3.1 z (h ▸ Finset.mem_image.mpr ⟨u₁, (H.graph.adj_verts _ _ ha1).1, rfl⟩)
                ((I.mem_extRegion_iff _ z).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 z).mpr ⟨ℓ, by omega, by omega, (Finset.mem_filter.mp hzK).1⟩))))
              (fun h => htf3.1 z (h ▸ Finset.mem_image.mpr ⟨v₁, (H.graph.adj_verts _ _ ha1).2, rfl⟩)
                ((I.mem_extRegion_iff _ z).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 z).mpr ⟨ℓ, by omega, by omega, (Finset.mem_filter.mp hzK).1⟩))))
          exact (I.repWitness M).intern_disjoint u₁ v₁ hu1 ha1 u₀ v₀ hu0 haH0 hne z hz_int1
            (heqkR ▸ mem_tail_dropLast_of_getElem_u wR hkr_pos hkr_lt)
        rcases Prod.mk.inj huv_eq with ⟨rfl, rfl⟩
        have hk_eq : k₁ = kR := (List.Nodup.getElem_inj_iff ((I.repWitness M).varphi_isPath u₁ v₁ hu1 ha1).support_nodup).mp (heq1.trans heqkR.symm)
        have hlenR' : ((I.repWitness M).varphi u₁ v₁ hu1 ha1).support.length = wR.length + 1 := hlenR
        rcases hnb1 with ⟨h0', h⟩ | ⟨hL', h⟩
        · exact Or.inl (hget_r (m₁ := k₁ - 1) (m₂ := kR - 1) (by omega) (by omega) (by omega) ▸ h)
        · exact Or.inr (hget_r (m₁ := k₁ + 1) (m₂ := kR + 1) (by omega) (by omega) (by omega) ▸ h)
      have hwR_len_eq : ((I.repWitness M).varphi u₀ v₀ hu0 haH0).length = wR.length := rfl
      rcases hseg with ⟨_, _, hab0, hb0, ⟨pu, pv, hpu, hpv, _, a', b', haa', ha'b', hb'b, h1, h2, h3⟩, ha_out, hb_out⟩ |
                        ⟨_, _, hab0, hb0, ⟨_, ha_out, pu, hpu, a', haa', ha'b, h1, h2⟩ | ⟨_, hb_out, pv, hpv, b', hab', hb'b, h1, h2⟩⟩
      · by_cases hka' : kR ≤ a'
        · have heq_a' : kR = a' := by
            by_contra hne
            rcases hznbr with hL | hR
            · by_cases hka0 : kR = a₀
              · rcases ha_out with ⟨h0a, hout⟩
                exact hout (I.diskExtVerts_mono W (by omega) (hget_r (m₁ := kR - 1) (m₂ := a₀ - 1) (by omega) (by omega) (by omega) ▸ hL))
              · exact hnot_prev hpu (h1 (kR - 1) (by omega) (by omega) (by omega)) hL
            · exact hnot_prev hpu (h1 (kR + 1) (by omega) (by omega) (by omega)) hR
          right; refine ⟨h2 (kR + 1) (by omega) (by omega) (by omega), ?_⟩
          by_cases hka0 : kR = a₀
          · rcases ha_out with ⟨h0a, hout⟩
            exact Or.inl (hget_r (m₁ := a₀ - 1) (m₂ := kR - 1) (by omega) (by omega) (by omega) ▸ hout)
          · exact Or.inr ⟨pu.1, pu.2, hpu, heqkR ▸ h1 kR (by omega) ha0k hka', h1 (kR - 1) (by omega) (by omega) (by omega)⟩
        · by_cases hkb' : b' ≤ kR
          · have heq_b' : kR = b' := by
              by_contra hne
              rcases hznbr with hL | hR
              · exact hnot_prev hpv (h3 (kR - 1) (by omega) (by omega) (by omega)) hL
              · by_cases hkb0 : kR = b₀
                · rcases hb_out with ⟨hLb, hout⟩
                  exact hout (I.diskExtVerts_mono W (by omega) (hget_r (m₁ := kR + 1) (m₂ := b₀ + 1) (by omega) (by omega) (by omega) ▸ hR))
                · exact hnot_prev hpv (h3 (kR + 1) (by omega) (by omega) (by omega)) hR
            left; refine ⟨h2 (kR - 1) (by omega) (by omega) (by omega), ?_⟩
            by_cases hkb0_eq : kR = b₀
            · rcases hb_out with ⟨hLb, hout⟩
              exact Or.inl (hget_r (m₁ := b₀ + 1) (m₂ := kR + 1) (by omega) (by omega) (by omega) ▸ hout)
            · exact Or.inr ⟨pv.1, pv.2, hpv, heqkR ▸ h3 kR (by omega) hkb' hkb0, h3 (kR + 1) (by omega) (by omega) (by omega)⟩
          · exfalso; rcases (W.mem_frameVerts_iff ℓ z).mp (Finset.mem_filter.mp hzK).1 with ⟨ci, cj, hfr, hcz⟩
            exact hnot_prev (p := (ci, cj)) hfr (heqkR.symm ▸ hcz) (h2 kR (by omega) (by omega) (by omega))
      · by_cases hka' : kR ≤ a'
        · have heq_a' : kR = a' := by
            by_contra hne
            rcases hznbr with hL | hR
            · by_cases hka0 : kR = a₀
              · rcases ha_out with ⟨h0a, hout⟩
                exact hout (I.diskExtVerts_mono W (by omega) (hget_r (m₁ := kR - 1) (m₂ := a₀ - 1) (by omega) (by omega) (by omega) ▸ hL))
              · exact hnot_prev hpu (h1 (kR - 1) (by omega) (by omega) (by omega)) hL
            · exact hnot_prev hpu (h1 (kR + 1) (by omega) (by omega) (by omega)) hR
          right; refine ⟨h2 (kR + 1) (by omega) (by omega) (by omega), ?_⟩
          by_cases hka0 : kR = a₀
          · rcases ha_out with ⟨h0a, hout⟩
            exact Or.inl (hget_r (m₁ := a₀ - 1) (m₂ := kR - 1) (by omega) (by omega) (by omega) ▸ hout)
          · exact Or.inr ⟨pu.1, pu.2, hpu, heqkR ▸ h1 kR (by omega) ha0k hka', h1 (kR - 1) (by omega) (by omega) (by omega)⟩
        · exfalso; rcases (W.mem_frameVerts_iff ℓ z).mp (Finset.mem_filter.mp hzK).1 with ⟨ci, cj, hfr, hcz⟩
          exact hnot_prev (p := (ci, cj)) hfr (heqkR.symm ▸ hcz) (h2 kR (by omega) (by omega) hkb0)
      · by_cases hkb' : b' ≤ kR
        · have heq_b' : kR = b' := by
            by_contra hne
            rcases hznbr with hL | hR
            · exact hnot_prev hpv (h2 (kR - 1) (by omega) (by omega) (by omega)) hL
            · by_cases hkb0_eq : kR = b₀
              · rcases hb_out with ⟨hLb, hout⟩
                exact hout (I.diskExtVerts_mono W (by omega) (hget_r (m₁ := kR + 1) (m₂ := b₀ + 1) (by omega) (by omega) (by omega) ▸ hR))
              · exact hnot_prev hpv (h2 (kR + 1) (by omega) (by omega) (by omega)) hR
          left; refine ⟨h1 (kR - 1) (by omega) (by omega) (by omega), ?_⟩
          by_cases hkb0_eq : kR = b₀
          · rcases hb_out with ⟨hLb, hout⟩
            exact Or.inl (hget_r (m₁ := b₀ + 1) (m₂ := kR + 1) (by omega) (by omega) (by omega) ▸ hout)
          · exact Or.inr ⟨pv.1, pv.2, hpv, heqkR ▸ h2 kR (by omega) hkb' hkb0, h2 (kR + 1) (by omega) (by omega) (by omega)⟩
        · exfalso; rcases (W.mem_frameVerts_iff ℓ z).mp (Finset.mem_filter.mp hzK).1 with ⟨ci, cj, hfr, hcz⟩
          exact hnot_prev (p := (ci, cj)) hfr (heqkR.symm ▸ hcz) (h1 kR (by omega) ha0k (by omega))
    -- Express the two `Hhat`-edges `{base + z, xL}` and `{base + z, xR}` as intervals `[aL, m_z]` and `[m_z, bR]` on `wG`!
    let PL_supp (w : ℕ) (hadjw : Hhat.graph.adj.Adj (subBase Hstar + z) w) : List ℕ :=
      if h : subBase Hstar + z < w then (Mhat.varphi _ _ h hadjw).support
      else (Mhat.varphi _ _ (by have := Hhat.graph.adj.ne_of_adj hadjw; omega) hadjw.symm).support
    have hP_interval : ∀ (w : ℕ) (hadjw : Hhat.graph.adj.Adj (subBase Hstar + z) w),
        ∃ (i₁ j₁ : ℕ) (hij : i₁ < j₁) (hj : j₁ ≤ wG.length),
          (∀ y, y ∈ PL_supp w hadjw ↔ ∃ (k : ℕ) (hk : k ≤ wG.length), i₁ ≤ k ∧ k ≤ j₁ ∧ wG.support[k]'(by omega) = y) ∧
          ((i₁ = m_z ∧ wG.support[j₁]'(by omega) = Mhat.phi w) ∨
           (j₁ = m_z ∧ wG.support[i₁]'(by omega) = Mhat.phi w)) := by
      intro w hadjw
      have hne_w : subBase Hstar + z ≠ w := Hhat.graph.adj.ne_of_adj hadjw
      have hne_phi_w : Mhat.phi (subBase Hstar + z) ≠ Mhat.phi w := fun h => hne_w
        (Mhat.phi_inj _ (Hhat.graph.adj_verts _ _ hadjw).1 _ (Hhat.graph.adj_verts _ _ hadjw).2 h)
      have hgo : ∀ {p₁ p₂ : ℕ} (h12 : p₁ < p₂) (ha12 : Hhat.graph.adj.Adj p₁ p₂),
          ({p₁, p₂} : Finset ℕ) = {subBase Hstar + z, w} →
          ∃ (i₁ j₁ : ℕ) (hij : i₁ < j₁) (hj : j₁ ≤ wG.length),
            (∀ y, y ∈ (Mhat.varphi p₁ p₂ h12 ha12).support ↔ ∃ (k : ℕ) (hk : k ≤ wG.length), i₁ ≤ k ∧ k ≤ j₁ ∧ wG.support[k]'(by omega) = y) ∧
            ((i₁ = m_z ∧ wG.support[j₁]'(by omega) = Mhat.phi w) ∨
             (j₁ = m_z ∧ wG.support[i₁]'(by omega) = Mhat.phi w)) := by
        intro p₁ p₂ h12 ha12 hset
        obtain ⟨us', vs', hus', has', r', hr', hpair', hPsub', _, _, hPedges', _⟩ :=
          subWitness_edge_spec Mstar (I.extCutSet_disj_term W M htf3) (I.extCutSet_sub_real W M) h12 ha12
        -- `(us', vs') = (us, vs)` since `subBase Hstar + z` is one of `p₁, p₂`!
        have huv_s : us' = us ∧ vs' = vs := by
          have hz_in_p : subBase Hstar + z = p₁ ∨ subBase Hstar + z = p₂ := by
            have := hset ▸ Finset.mem_insert_self (subBase Hstar + z) {w}
            simpa using this
          have hchk : ∀ {j : ℕ} (hj : j < (walkCutIdxs (Mstar.varphi us' vs' hus' has') (I.extCutSet W ℓ M)).length),
              subBase Hstar + z = subVertOf us' vs' (subBase Hstar) (Mstar.varphi us' vs' hus' has')
                ((walkCutIdxs (Mstar.varphi us' vs' hus' has') (I.extCutSet W ℓ M))[j]'hj) →
              us' = us ∧ vs' = vs := by
            intro j hj heq'
            let ws' := Mstar.varphi us' vs' hus' has'
            let idx' := (walkCutIdxs ws' (I.extCutSet W ℓ M))[j]'hj
            change subBase Hstar + z = subVertOf us' vs' (subBase Hstar) ws' idx' at heq'
            have hle' := ((mem_walkCutIdxs_iff ws' _ idx').mp (List.getElem_mem hj)).1
            have hlen' := SimpleGraph.Walk.length_support ws'
            have h0' : idx' ≠ 0 := fun h => by
              unfold subVertOf at heq'; simp only [h, ↓reduceIte] at heq'
              exact subBase_add_not_mem z (heq' ▸ (Hstar.graph.adj_verts _ _ has').1)
            have hL' : idx' ≠ ws'.length := fun h => by
              unfold subVertOf at heq'
              rw [ite_eq_right_of_eq_false _ _ (eq_false h0'), ite_eq_left_of_eq_true _ _ (eq_true h)] at heq'
              exact subBase_add_not_mem z (heq'.symm ▸ (Hstar.graph.adj_verts _ _ has').2)
            have hwz' : ws'.support[idx']'(by omega) = z := by
              unfold subVertOf at heq'
              simp only [h0', hL', ↓reduceIte, show idx' < ws'.support.length by omega, ↓reduceDIte] at heq'
              omega
            have huv_eq : (us', vs') = (us, vs) := by
              by_contra hne
              exact Mstar.intern_disjoint us' vs' hus' has' us vs hus has hne z
                (hwz' ▸ mem_tail_dropLast_of_getElem_u ws' (by omega) (by omega))
                (heqkz ▸ mem_tail_dropLast_of_getElem_u ws hkz0 hkzL)
            exact Prod.mk.inj huv_eq
          rcases hz_in_p with hZ | hZ <;> rcases hpair' with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · exact hchk (Nat.lt_of_succ_lt hr') (hZ.trans hA)
          · exact hchk hr' (hZ.trans hA)
          · exact hchk hr' (hZ.trans hB)
          · exact hchk (Nat.lt_of_succ_lt hr') (hZ.trans hB)
        rcases huv_s with ⟨rfl, rfl⟩
        have hV' : ∀ y ∈ (Mhat.varphi p₁ p₂ h12 ha12).support, y ∈ wG.support := fun y hy => by
          obtain ⟨k, _, _, _, rfl⟩ := hPsub' y hy
          obtain ⟨m, _, _, _, heqm⟩ := hSsub _ (List.getElem_mem _); exact heqm ▸ List.getElem_mem _
        have hE' : ∀ e ∈ (Mhat.varphi p₁ p₂ h12 ha12).edges, e ∈ wG.edges := fun e he => hSedges e (hPedges' e he)
        have hne12 : Mhat.phi p₁ ≠ Mhat.phi p₂ := fun h => by
          have := Mhat.phi_inj _ (Hhat.graph.adj_verts _ _ ha12).1 _ (Hhat.graph.adj_verts _ _ ha12).2 h; omega
        obtain ⟨i₁, j₁, hij, hj, hiff, hends⟩ :=
          subpath_interval_in_walk wG hwG_path (Mhat.varphi p₁ p₂ h12 ha12) (Mhat.varphi_isPath p₁ p₂ h12 ha12) hne12 hV' hE'
        have hp_cases : (p₁ = subBase Hstar + z ∧ p₂ = w) ∨ (p₁ = w ∧ p₂ = subBase Hstar + z) := by
          have h1 : p₁ ∈ ({subBase Hstar + z, w} : Finset ℕ) := hset ▸ Finset.mem_insert_self p₁ {p₂}
          have h2 : p₂ ∈ ({subBase Hstar + z, w} : Finset ℕ) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
        refine ⟨i₁, j₁, hij, hj, hiff, ?_⟩
        rcases hp_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hends with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · exact Or.inl ⟨(List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (hA.trans (hphi_u.trans heqmz.symm)), hB⟩
        · exact Or.inr ⟨(List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (hB.trans (hphi_u.trans heqmz.symm)), hA⟩
        · exact Or.inr ⟨(List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (hB.trans (hphi_u.trans heqmz.symm)), hA⟩
        · exact Or.inl ⟨(List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (hA.trans (hphi_u.trans heqmz.symm)), hB⟩
      dsimp only [PL_supp]
      by_cases hlt : subBase Hstar + z < w
      · rw [dite_eq_left_of_eq_true (eq_true hlt)]; exact hgo hlt hadjw rfl
      · rw [dite_eq_right_of_eq_false (eq_false hlt)]
        exact hgo (by omega) hadjw.symm (Finset.pair_comm _ _)
    obtain ⟨iL, jL, hijL, hjL, hiffL, hendL⟩ := hP_interval xL hadjL
    obtain ⟨iR, jR, hijR, hjR, hiffR, hendR⟩ := hP_interval xR hadjR
    -- Because `{u, xL}` and `{u, xR}` are on OPPOSITE sides of `m_z` along `wG` (since `Mhat` is a topological minor,
    -- their internal vertices are disjoint!), ONE has `j = m_z` (left of `m_z`) and the OTHER has `i = m_z` (right of `m_z`)!
    have hcs_len : cs.length = (walkCutIdxs (Mstar.varphi us vs hus has) (I.extCutSet W ℓ M)).length := rfl
    have hxL_ne_xR : xL ≠ xR := by
      intro heq
      have hws_len := SimpleGraph.Walk.length_support ws
      have hpL := subPhi_subVertOf Mstar hus has (I.extCutSet W ℓ M) (j := rz - 1) (by omega)
      have hpR := subPhi_subVertOf Mstar hus has (I.extCutSet W ℓ M) (j := rz + 1) hrzL
      have hweq : ws.support[cs[rz - 1]'(by omega)]'(by
          have := ((mem_walkCutIdxs_iff ws _ _).mp (List.getElem_mem (show rz - 1 < cs.length by omega))).1; omega) =
          ws.support[cs[rz + 1]'hrzL]'(by
          have := ((mem_walkCutIdxs_iff ws _ _).mp (List.getElem_mem hrzL)).1; omega) :=
        (hpL.symm.trans (congrArg (subPhi Mstar) heq)).trans hpR
      have hceq := (List.Nodup.getElem_inj_iff (Mstar.varphi_isPath us vs hus has).support_nodup).mp hweq
      have := (List.Nodup.getElem_inj_iff (walkCutIdxs_nodup ws _)).mp hceq; omega
    have hopp : (jL = m_z ∧ iR = m_z) ∨ (iL = m_z ∧ jR = m_z) := by
      have hdisj_LR : ∀ y, y ∈ PL_supp xL hadjL → y ∈ PL_supp xR hadjR → y = z := by
        intro y hyL hyR
        by_contra hyz
        have h_int_or_end : ∀ (w : ℕ) (hadjw : Hhat.graph.adj.Adj (subBase Hstar + z) w),
            y ∈ PL_supp w hadjw → y = Mhat.phi w ∨
            (∃ h : subBase Hstar + z < w, y ∈ (Mhat.varphi _ _ h hadjw).support.tail.dropLast) ∨
            (∃ h : w < subBase Hstar + z, y ∈ (Mhat.varphi _ _ h hadjw.symm).support.tail.dropLast) := by
          intro w hadjw hy
          by_cases hyw : y = Mhat.phi w
          · exact Or.inl hyw
          · right
            dsimp only [PL_supp] at hy
            by_cases hlt : subBase Hstar + z < w
            · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hy
              exact Or.inl ⟨hlt, mem_intern_of_mem_support _ (Mhat.varphi_isPath _ _ hlt hadjw) hy (hphi_u.symm ▸ hyz) hyw⟩
            · rw [dite_eq_right_of_eq_false (eq_false hlt)] at hy
              have hgt : w < subBase Hstar + z := by have := Hhat.graph.adj.ne_of_adj hadjw; omega
              exact Or.inr ⟨hgt, mem_intern_of_mem_support _ (Mhat.varphi_isPath _ _ hgt hadjw.symm) hy hyw (hphi_u.symm ▸ hyz)⟩
        rcases h_int_or_end xL hadjL hyL with hyxL | ⟨h1, hi1⟩ | ⟨h1, hi1⟩ <;>
          rcases h_int_or_end xR hadjR hyR with hyxR | ⟨h2, hi2⟩ | ⟨h2, hi2⟩
        · exact hxL_ne_xR (Mhat.phi_inj _ (Hhat.graph.adj_verts _ _ hadjL).2 _ (Hhat.graph.adj_verts _ _ hadjR).2 (hyxL.symm.trans hyxR))
        · exact Mhat.intern_avoid_branch _ _ h2 hadjR xL (Hhat.graph.adj_verts _ _ hadjL).2 (hyxL ▸ hi2)
        · exact Mhat.intern_avoid_branch _ _ h2 hadjR.symm xL (Hhat.graph.adj_verts _ _ hadjL).2 (hyxL ▸ hi2)
        · exact Mhat.intern_avoid_branch _ _ h1 hadjL xR (Hhat.graph.adj_verts _ _ hadjR).2 (hyxR ▸ hi1)
        · exact Mhat.intern_disjoint _ _ h1 hadjL _ _ h2 hadjR (fun h => hxL_ne_xR (congrArg Prod.snd h)) y hi1 hi2
        · exact Mhat.intern_disjoint _ _ h1 hadjL _ _ h2 hadjR.symm (fun h => by have := congrArg Prod.fst h; omega) y hi1 hi2
        · exact Mhat.intern_avoid_branch _ _ h1 hadjL.symm xR (Hhat.graph.adj_verts _ _ hadjR).2 (hyxR ▸ hi1)
        · exact Mhat.intern_disjoint _ _ h1 hadjL.symm _ _ h2 hadjR (fun h => by have := congrArg Prod.fst h; omega) y hi1 hi2
        · exact Mhat.intern_disjoint _ _ h1 hadjL.symm _ _ h2 hadjR.symm (fun h => hxL_ne_xR (congrArg Prod.fst h)) y hi1 hi2
      rcases hendL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hendR with ⟨h2, _⟩ | ⟨h2, _⟩
      · exfalso
        have hstep := hdisj_LR (wG.support[m_z + 1]'(by omega))
          ((hiffL _).mpr ⟨m_z + 1, by omega, by omega, by omega, rfl⟩)
          ((hiffR _).mpr ⟨m_z + 1, by omega, by omega, by omega, rfl⟩)
        have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (hstep.trans heqmz.symm); omega
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exfalso
        have hstep := hdisj_LR (wG.support[m_z - 1]'(by omega))
          ((hiffL _).mpr ⟨m_z - 1, by omega, by omega, by omega, rfl⟩)
          ((hiffR _).mpr ⟨m_z - 1, by omega, by omega, by omega, rfl⟩)
        have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (hstep.trans heqmz.symm); omega
    -- Locate `wR[kR - 1]` and `wR[kR + 1]` on `wG`: `m_L < m_z < m_R`, and `wR[kR - 1]` lies inside the left interval
    -- (`[i, m_z]`) while `wR[kR + 1]` lies inside the right interval (`[m_z, j]`)!
    have hzn_in_interval : ∀ (zn : ℕ) (r_n : ℕ) (hr_n : r_n ≤ wR.length),
        wR.support[r_n]'(by omega) = zn →
        ((r_n + 1 = kR) ∨ (r_n = kR + 1)) →
        ∀ (w : ℕ) (hadjw : Hhat.graph.adj.Adj (subBase Hstar + z) w) (i₁ j₁ : ℕ)
          (hij1 : i₁ < j₁) (hj1 : j₁ ≤ wG.length),
          (∀ y, y ∈ PL_supp w hadjw ↔ ∃ (k : ℕ) (hk : k ≤ wG.length), i₁ ≤ k ∧ k ≤ j₁ ∧ wG.support[k]'(by omega) = y) →
          ((r_n + 1 = kR ∧ j₁ = m_z ∧ wG.support[i₁]'(by omega) = Mhat.phi w) ∨
           (r_n = kR + 1 ∧ i₁ = m_z ∧ wG.support[j₁]'(by omega) = Mhat.phi w)) →
          zn ∈ PL_supp w hadjw := by
      intro zn r_n hr_n heqrn hstep_r w hadjw i₁ j₁ hij1 hj1 hiff1 hside
      have he_zn : s(z, zn) ∈ wR.edges := by
        rcases hstep_r with h1 | h2
        · have hstep := walk_step_mem_edges wR (i := r_n) (by omega)
          have h1' : wR.support[r_n + 1]'(by omega) = z := by
            have : wR.support[r_n + 1]'(by omega) = wR.support[kR]'hkR := by congr 1
            exact this.trans heqkR
          rw [heqrn, h1'] at hstep
          rwa [Sym2.eq_swap]
        · have hstep := walk_step_mem_edges wR (i := kR) hkr_lt
          have h1' : wR.support[kR]'(by rw [SimpleGraph.Walk.length_support]; omega) = z := heqkR
          have h2' : wR.support[kR + 1]'(by omega) = zn := by
            have : wR.support[kR + 1]'(by omega) = wR.support[r_n]'(by omega) := by congr 1; omega
            exact this.trans heqrn
          rw [h1', h2'] at hstep
          exact hstep
      have hpl : I.D.plane.adj.Adj z zn :=
        (I.observation_11_1 W ℓ 3 htf3).2.2.2 z zn ⟨(u₀, v₀), ⟨hu0, haH0⟩, he_zn⟩
          (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 z).mpr ⟨ℓ, by omega, by omega, (Finset.mem_filter.mp hzK).1⟩))
      have hzn_G0 : zn ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ (I.D.plane.toFinSimpleGraph.adj_verts z zn hpl).2
      obtain ⟨mn, hmn, heqmn⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).1 zn (heqrn ▸ List.getElem_mem _))
      have hm_z_le : m_z ≤ wG.length := by have : m_z < wG.support.length := hm_z; omega
      have hmn_le : mn ≤ wG.length := by have : mn < wG.support.length := hmn; omega
      -- No vertex of `I.D.G0.verts` lies strictly between `mn` and `m_z` on `wG`!
      have hno_G0_bt : ∀ m (hm : m ≤ wG.length),
          ((mn < m ∧ m < m_z) ∨ (m_z < m ∧ m < mn)) → wG.support[m]'(by omega) ∉ I.D.G0.verts := by
        intro m hm hbt hmG0
        obtain ⟨rm, hrm, heqrm⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).2.1 _ (List.getElem_mem _) hmG0)
        have hrm_le : rm ≤ wR.length := by have : rm < wR.support.length := hrm; omega
        rcases hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ho1 := I.repWalk_G0_order_s wG hwG_path h1 hm (heqmn.symm ▸ hzn_G0) hmG0 hr_n hrm_le (heqrn.trans heqmn.symm) heqrm
          have ho2 := I.repWalk_G0_order_s wG hwG_path h2 hm_z_le hmG0 (heqmz.symm ▸ hz_G0) hrm_le hkR_le heqrm (heqkR.trans heqmz.symm)
          omega
        · have ho1 := I.repWalk_G0_order_s wG hwG_path h1 hm (heqmz.symm ▸ hz_G0) hmG0 hkR_le hrm_le (heqkR.trans heqmz.symm) heqrm
          have ho2 := I.repWalk_G0_order_s wG hwG_path h2 hmn_le hmG0 (heqmn.symm ▸ hzn_G0) hrm_le hr_n heqrm (heqrn.trans heqmn.symm)
          omega
      -- And `Mhat.phi w` CANNOT lie strictly between `mn` and `m_z`!
      have hw_mem : Mhat.phi w ∈ Mstar.terminals ∨ Mhat.phi w ∈ I.extCutSet W ℓ M := by
        rcases Finset.mem_union.mp (Hhat.graph.adj_verts _ _ hadjw).2 with hwS | hwK
        · left; have hphi : Mhat.phi w = Mstar.phi w := by
            unfold Mhat extendWitness; rw [subWitness_phi]; unfold subPhi; rw [ite_eq_left_of_eq_true _ _ (eq_true hwS)]
          rw [hphi]; exact Finset.mem_image.mpr ⟨w, hwS, rfl⟩
        · obtain ⟨zw, hzw, rfl⟩ := Finset.mem_image.mp hwK
          right; have hphi : Mhat.phi (subBase Hstar + zw) = zw := by
            unfold Mhat extendWitness; rw [subWitness_phi]; unfold subPhi
            rw [ite_eq_right_of_eq_false _ _ (eq_false (subBase_add_not_mem zw)), Nat.add_sub_cancel_left]
          rwa [hphi]
      rcases hside with ⟨hr1, hjeq, hw_eq⟩ | ⟨hr2, hieq, hw_eq⟩
      · have hmn_lt : mn < m_z := by
          by_contra hge
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heqk | hgt
          · have : zn = z := heqmn.symm.trans ((by congr 1; exact heqk.symm : wG.support[mn]'hmn = wG.support[m_z]'hm_z).trans heqmz)
            have := (List.Nodup.getElem_inj_iff hwR_path.support_nodup).mp (heqrn.trans (this.trans heqkR.symm)); omega
          · have := I.repWalk_G0_order_s wG hwG_path hgt hmn_le (heqmz.symm ▸ hz_G0) (heqmn.symm ▸ hzn_G0)
              hkR_le hr_n (heqkR.trans heqmz.symm) (heqrn.trans heqmn.symm); omega
        have hi1_le : i₁ ≤ mn := by
          by_contra hgt
          have hnotG0 := hno_G0_bt i₁ (by omega) (Or.inl ⟨by omega, by omega⟩)
          rcases hw_mem with hT | hK
          · exact htf_star.1 (Mhat.phi w) hT (hw_eq ▸ I.nonG0_before_band_in_extRegion W M htf3 hu0 haH0
              (show i₁ < m_z by omega) hm_z_le ((W.mem_frameBandVerts_iff ℓ 3 _).mpr ⟨ℓ, by omega, by omega, heqmz.symm ▸ (Finset.mem_filter.mp hzK).1⟩)
              (fun m hm hm1 hm2 => hno_G0_bt m hm (Or.inl ⟨by omega, hm2⟩)))
          · exact hnotG0 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (hw_eq.symm ▸ (Finset.mem_filter.mp hK).1)))
        exact (hiff1 zn).mpr ⟨mn, hmn_le, hi1_le, by omega, heqmn⟩
      · have hmn_gt : m_z < mn := by
          by_contra hle
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with heqk | hlt'
          · have : zn = z := heqmn.symm.trans ((by congr 1 : wG.support[mn]'hmn = wG.support[m_z]'hm_z).trans heqmz)
            have := (List.Nodup.getElem_inj_iff hwR_path.support_nodup).mp (heqrn.trans (this.trans heqkR.symm)); omega
          · have := I.repWalk_G0_order_s wG hwG_path hlt' hm_z_le (heqmn.symm ▸ hzn_G0) (heqmz.symm ▸ hz_G0)
              hr_n hkR_le (heqrn.trans heqmn.symm) (heqkR.trans heqmz.symm); omega
        have hj1_ge : mn ≤ j₁ := by
          by_contra hlt'
          have hnotG0 := hno_G0_bt j₁ hj1 (Or.inr ⟨by omega, by omega⟩)
          rcases hw_mem with hT | hK
          · exact htf_star.1 (Mhat.phi w) hT (hw_eq ▸ I.nonG0_after_band_in_extRegion W M htf3 hu0 haH0
              (show m_z < j₁ by omega) hj1 ((W.mem_frameBandVerts_iff ℓ 3 _).mpr ⟨ℓ, by omega, by omega, heqmz.symm ▸ (Finset.mem_filter.mp hzK).1⟩)
              (fun m hm hm1 hm2 => hno_G0_bt m hm (Or.inr ⟨hm1, by omega⟩)))
          · exact hnotG0 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (hw_eq.symm ▸ (Finset.mem_filter.mp hK).1)))
        exact (hiff1 zn).mpr ⟨mn, by omega, by omega, hj1_ge, heqmn⟩
    -- Helper: if `zn ∈ PL_supp w hadjw` and `zn ∈ I.diskExtVerts W (ℓ - 1)`, then `H'.adj (base + z) w`;
    -- if `zn ∈ PL_supp w hadjw` and (`zn ∉ diskExtVerts W ℓ` OR `zn ∈ W.cell p_z` with `zn ≠ z`), then `¬ H'.adj (base + z) w`!
    have h_inside_of_prev : ∀ (w : ℕ) (hadjw : Hhat.graph.adj.Adj (subBase Hstar + z) w) (zn : ℕ),
        zn ∈ PL_supp w hadjw → zn ∈ I.diskExtVerts W (ℓ - 1) → H'.graph.adj.Adj (subBase Hstar + z) w := by
      intro w hadjw zn hzn hznP
      rw [h_in_H'_iff hadjw]
      have hne_w := Hhat.graph.adj.ne_of_adj hadjw
      rcases lt_or_gt_of_ne hne_w with hlt | hgt
      · left; refine ⟨hlt, ?_⟩
        dsimp only [PL_supp] at hzn; rw [dite_eq_left_of_eq_true (eq_true hlt)] at hzn
        rcases I.extendWitness_edge_dichotomy W hℓ1 hℓq M hunt hlt hadjw with
          ⟨_, _, hall, _⟩ | ⟨hA, _, _⟩ | ⟨_, _, hnoP, _⟩
        · exact hall
        · exfalso
          have hnoA_z : z ∉ I.A := I.diskExtVerts_disjoint_A W ℓ |> fun h => fun hA => h (Finset.mem_inter.mpr
            ⟨(I.mem_diskExtVerts_iff W ℓ z).mpr (Or.inl ((W.mem_diskVerts_iff ℓ z).mpr ⟨ℓ, le_rfl, (Finset.mem_filter.mp hzK).1⟩)), hA⟩)
          have hw_notA : Mhat.phi w ∉ I.A := by
            have := hws_noA (Mhat.phi w) (by
              obtain ⟨_, _, _, _, _, _, _, hPsub', _, _, _, _⟩ :=
                subWitness_edge_spec Mstar (I.extCutSet_disj_term W M htf3) (I.extCutSet_sub_real W M) hlt hadjw
              have hmem_s : Mhat.phi w ∈ ws.support := by
                rcases hnbrs_hat w hadjw with rfl | rfl
                · have := subPhi_subVertOf Mstar hus has (I.extCutSet W ℓ M) (j := rz - 1) (by omega)
                  have hphi_eq : Mhat.phi xL = subPhi Mstar xL := rfl
                  rw [hphi_eq, this]; exact List.getElem_mem _
                · have := subPhi_subVertOf Mstar hus has (I.extCutSet W ℓ M) (j := rz + 1) hrzL
                  have hphi_eq : Mhat.phi xR = subPhi Mstar xR := rfl
                  rw [hphi_eq, this]; exact List.getElem_mem _
              exact hmem_s)
            exact this
          rcases hA with h1 | h2
          · exact hnoA_z (hphi_u ▸ h1)
          · exact hw_notA h2
        · exact absurd hznP (hnoP zn hzn)
      · right; refine ⟨hgt, ?_⟩
        dsimp only [PL_supp] at hzn; rw [dite_eq_right_of_eq_false (eq_false (by omega))] at hzn
        rcases I.extendWitness_edge_dichotomy W hℓ1 hℓq M hunt hgt hadjw.symm with
          ⟨_, _, hall, _⟩ | ⟨hA, _, _⟩ | ⟨_, _, hnoP, _⟩
        · exact hall
        · exfalso
          have hnoA_z : z ∉ I.A := fun hA => I.diskExtVerts_disjoint_A W ℓ (Finset.mem_inter.mpr
            ⟨(I.mem_diskExtVerts_iff W ℓ z).mpr (Or.inl ((W.mem_diskVerts_iff ℓ z).mpr ⟨ℓ, le_rfl, (Finset.mem_filter.mp hzK).1⟩)), hA⟩)
          have hw_notA : Mhat.phi w ∉ I.A := by
            refine hws_noA (Mhat.phi w) ?_
            rcases hnbrs_hat w hadjw with rfl | rfl
            · have := subPhi_subVertOf Mstar hus has (I.extCutSet W ℓ M) (j := rz - 1) (by omega)
              change subPhi Mstar xL ∈ ws.support; rw [this]; exact List.getElem_mem _
            · have := subPhi_subVertOf Mstar hus has (I.extCutSet W ℓ M) (j := rz + 1) hrzL
              change subPhi Mstar xR ∈ ws.support; rw [this]; exact List.getElem_mem _
          rcases hA with h1 | h2
          · exact hw_notA h1
          · exact hnoA_z (hphi_u ▸ h2)
        · exact absurd hznP (hnoP zn hzn)
    have h_outside_of_not_prev : ∀ (w : ℕ) (hadjw : Hhat.graph.adj.Adj (subBase Hstar + z) w) (zn : ℕ),
        zn ≠ z → zn ∈ PL_supp w hadjw →
        (zn ∉ I.diskExtVerts W ℓ ∨ ∃ i j, Workspace.inFrame q ℓ i j ∧ z ∈ W.cell i j ∧ zn ∈ W.cell i j) →
        ¬ H'.graph.adj.Adj (subBase Hstar + z) w := by
      intro w hadjw zn hzn_nez hzn hbad hIn
      rw [h_in_H'_iff hadjw] at hIn
      have hcheck : ∀ {p₁ p₂ : ℕ} (h12 : p₁ < p₂) (ha12 : Hhat.graph.adj.Adj p₁ p₂),
          ({p₁, p₂} : Finset ℕ) = {subBase Hstar + z, w} →
          zn ∈ (Mhat.varphi p₁ p₂ h12 ha12).support →
          (∀ y ∈ (Mhat.varphi p₁ p₂ h12 ha12).support, y ∈ I.diskExtVerts W ℓ) → False := by
        intro p₁ p₂ h12 ha12 hset hznP hall
        rcases hbad with hnotD | ⟨ci, cj, hfr, hcz, hczn⟩
        · exact hnotD (hall zn hznP)
        · -- `zn ∈ W.cell ci cj ⊆ W.frameVerts ℓ ⊆ I.D.G0.verts`, so `zn ∈ (I.repWalk P).support`,
          -- AND `zn ∉ I.diskExtVerts W (ℓ - 1)`!
          -- By `extendWitness_edge_dichotomy` (since `hall` holds, it must be Case 1!), `zn` must be an endpoint `{Mhat.phi p₁, Mhat.phi p₂}`!
          -- Since `zn ≠ z = Mhat.phi (base + z)`, we get `zn = Mhat.phi w`!
          -- Then `Mhat.phi w ∈ W.cell ci cj` forces `w ∉ V(H*)` (by `htf_star`), so `zn ∈ I.extCutSet W ℓ M`,
          -- contradicting `hK_uniq` (`zn = z`)!
          have hzn_notP : zn ∉ I.diskExtVerts W (ℓ - 1) := fun hP => by
            have hG0 : zn ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hczn)
            rcases (W.mem_diskVerts_iff (ℓ - 1) zn).mp ((I.mem_diskExtVerts_of_mem_G0 W hG0).mp hP) with ⟨t, ht, hfrt⟩
            exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfrt
              ((W.mem_frameVerts_iff ℓ zn).mpr ⟨ci, cj, hfr, hczn⟩)
          have hzn_rep : zn ∈ (I.repWalk (Mhat.varphi p₁ p₂ h12 ha12)).support :=
            (I.repWalk_props _).2.1 zn hznP (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hczn))
          have hzn_end : zn = Mhat.phi p₁ ∨ zn = Mhat.phi p₂ := by
            rcases I.extendWitness_edge_dichotomy W hℓ1 hℓq M hunt h12 ha12 with
              ⟨_, _, _, hint⟩ | ⟨hA, _, _⟩ | ⟨_, _, hnoP, _⟩
            · by_contra hne; rw [not_or] at hne; exact hzn_notP (hint zn hzn_rep hne.1 hne.2)
            · exfalso
              rcases hA with hA1 | hA2
              · exact I.diskExtVerts_disjoint_A W ℓ (Finset.mem_inter.mpr ⟨hall _ (Mhat.varphi _ _ h12 ha12).start_mem_support, hA1⟩)
              · exact I.diskExtVerts_disjoint_A W ℓ (Finset.mem_inter.mpr ⟨hall _ (Mhat.varphi _ _ h12 ha12).end_mem_support, hA2⟩)
            · exfalso
              have hw_not_cell : Mhat.phi w ∉ W.cell ci cj := fun hcw => by
                rcases Finset.mem_union.mp (Hhat.graph.adj_verts _ _ hadjw).2 with hwS | hwK
                · have hphi : Mhat.phi w = Mstar.phi w := by
                    unfold Mhat extendWitness subWitness subPhi; dsimp only; rw [ite_eq_left_iff.mpr fun h => absurd hwS h]
                  exact htf_star.1 _ (Finset.mem_image.mpr ⟨w, hwS, rfl⟩)
                    ((I.mem_extRegion_iff _ _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr
                      ⟨ℓ, by omega, by omega, (W.mem_frameVerts_iff ℓ _).mpr ⟨ci, cj, hfr, hphi ▸ hcw⟩⟩)))
                · obtain ⟨zw, hzw, rfl⟩ := Finset.mem_image.mp hwK
                  have hphi : Mhat.phi (subBase Hstar + zw) = zw := by
                    unfold Mhat extendWitness subWitness subPhi; dsimp only
                    rw [ite_eq_right_iff.mpr fun h => absurd h (subBase_add_not_mem zw), Nat.add_sub_cancel_left]
                  have heqz := hK_uniq ci cj hfr zw hzw z hzK (hphi ▸ hcw) hcz
                  exact Hhat.graph.adj.ne_of_adj hadjw (by rw [heqz])
              have hno_cell_jump : ∀ x₁ x₂, s(x₁, x₂) ∈ wR.edges →
                  x₁ ∈ W.cell ci cj → x₂ ∈ W.frameVerts ℓ → x₂ ∈ W.cell ci cj := by
                intro x₁ x₂ hxe hx1c hx2F
                obtain ⟨m, hm, hme⟩ := List.mem_iff_getElem.mp hxe
                have hm_lt : m < wR.length := by rwa [SimpleGraph.Walk.length_edges] at hm
                have hge : wR.edges[m]'hm = s(wR.support[m]'(by omega), wR.support[m + 1]'(by omega)) :=
                  walk_edges_getElem_eq wR hm_lt
                rw [hge] at hme
                have hstep_same : ∀ (idx₁ idx₂ : ℕ) (h1 : idx₁ ≤ wR.length) (h2 : idx₂ ≤ wR.length),
                    (idx₂ = idx₁ + 1 ∨ idx₁ = idx₂ + 1) →
                    wR.support[idx₁]'(by omega) ∈ W.cell ci cj →
                    wR.support[idx₂]'(by omega) ∈ W.frameVerts ℓ →
                    wR.support[idx₂]'(by omega) ∈ W.cell ci cj := by
                  intro idx₁ idx₂ h1 h2 hdiff h1c h2F
                  have h1F : wR.support[idx₁]'(by omega) ∈ W.frameVerts ℓ := (W.mem_frameVerts_iff ℓ _).mpr ⟨ci, cj, hfr, h1c⟩
                  have h2_notP : wR.support[idx₂]'(by omega) ∉ I.diskExtVerts W (ℓ - 1) := fun hP => by
                    have hG0 : wR.support[idx₂]'(by omega) ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ h2F)
                    rcases (W.mem_diskVerts_iff (ℓ - 1) _).mp ((I.mem_diskExtVerts_of_mem_G0 W hG0).mp hP) with ⟨t, ht, hfrt⟩
                    exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfrt h2F
                  have h2_inD : wR.support[idx₂]'(by omega) ∈ I.diskExtVerts W ℓ :=
                    (I.mem_diskExtVerts_iff W ℓ _).mpr (Or.inl ((W.mem_diskVerts_iff ℓ _).mpr ⟨ℓ, le_rfl, h2F⟩))
                  obtain ⟨a₁, b₁, ha1, hb1, hseg1⟩ := hseg_cov u₀ v₀ hu0 haH0 idx₁ h1 h1F
                  have hget_r : ∀ {m₁ m₂ : ℕ} (h1' : m₁ < wR.support.length) (h2' : m₂ < wR.support.length),
                      m₁ = m₂ → wR.support[m₁]'h1' = wR.support[m₂]'h2' := by rintro _ _ _ _ rfl; rfl
                  rcases hseg1 with ⟨_, _, hab1, hb1L, ⟨pu, pv, hpu, hpv, _, a', b', haa', ha'b', hb'b, hc1, hc2, hc3⟩, ha_out, hb_out⟩ |
                                    ⟨_, _, hab1, hb1L, ⟨hbA, ha_out, pu, hpu, a', haa', ha'b, hc1, hc2⟩ | ⟨haA, hb_out, pv, hpv, b', hab', hb'b, hc1, hc2⟩⟩
                  · have hb1L' : b₁ ≤ wR.length := hb1L
                    by_cases hia : idx₁ ≤ a'
                    · have hpeq : (ci, cj) = pu := by
                        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) h1c (hc1 idx₁ h1 ha1 hia)
                      rcases Prod.mk.inj hpeq with ⟨hpi, hpj⟩; rw [hpi, hpj]
                      by_cases h2in : a₁ ≤ idx₂ ∧ idx₂ ≤ a'
                      · exact hc1 idx₂ h2 h2in.1 h2in.2
                      · exfalso; rcases hdiff with rfl | rfl
                        · exact h2_notP (hc2 (idx₁ + 1) h2 (by omega) (by omega))
                        · rcases ha_out with ⟨_, hout⟩
                          exact hout (hget_r (m₁ := idx₂) (m₂ := a₁ - 1) (by omega) (by omega) (by omega) ▸ h2_inD)
                    · by_cases hib : b' ≤ idx₁
                      · have hpeq : (ci, cj) = pv := by
                          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) h1c (hc3 idx₁ h1 hib hb1)
                        rcases Prod.mk.inj hpeq with ⟨hpi, hpj⟩; rw [hpi, hpj]
                        by_cases h2in : b' ≤ idx₂ ∧ idx₂ ≤ b₁
                        · exact hc3 idx₂ h2 h2in.1 h2in.2
                        · exfalso; rcases hdiff with h_eq | h_eq
                          · rcases hb_out with ⟨_, hout⟩
                            exact hout (hget_r (m₁ := idx₂) (m₂ := b₁ + 1) (by omega) (by omega) (by omega) ▸ h2_inD)
                          · exact h2_notP (hc2 idx₂ h2 (by omega) (by omega))
                      · exfalso; have := hc2 idx₁ h1 (by omega) (by omega)
                        have hG0 : wR.support[idx₁]'(by omega) ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ h1F)
                        rcases (W.mem_diskVerts_iff (ℓ - 1) _).mp ((I.mem_diskExtVerts_of_mem_G0 W hG0).mp this) with ⟨t, ht, hfrt⟩
                        exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfrt h1F
                  · have hb1L' : b₁ ≤ wR.length := hb1L
                    by_cases hia : idx₁ ≤ a'
                    · have hpeq : (ci, cj) = pu := by
                        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) h1c (hc1 idx₁ h1 ha1 hia)
                      rcases Prod.mk.inj hpeq with ⟨hpi, hpj⟩; rw [hpi, hpj]
                      by_cases h2in : a₁ ≤ idx₂ ∧ idx₂ ≤ a'
                      · exact hc1 idx₂ h2 h2in.1 h2in.2
                      · exfalso; rcases hdiff with rfl | rfl
                        · exact h2_notP (hc2 (idx₁ + 1) h2 (by omega) (by omega))
                        · rcases ha_out with ⟨_, hout⟩
                          exact hout (hget_r (m₁ := idx₂) (m₂ := a₁ - 1) (by omega) (by omega) (by omega) ▸ h2_inD)
                    · exfalso; have := hc2 idx₁ h1 (by omega) hb1
                      have hG0 : wR.support[idx₁]'(by omega) ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ h1F)
                      rcases (W.mem_diskVerts_iff (ℓ - 1) _).mp ((I.mem_diskExtVerts_of_mem_G0 W hG0).mp this) with ⟨t, ht, hfrt⟩
                      exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfrt h1F
                  · have hb1L' : b₁ ≤ wR.length := hb1L
                    by_cases hib : b' ≤ idx₁
                    · have hpeq : (ci, cj) = pv := by
                        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) h1c (hc2 idx₁ h1 hib hb1)
                      rcases Prod.mk.inj hpeq with ⟨hpi, hpj⟩; rw [hpi, hpj]
                      by_cases h2in : b' ≤ idx₂ ∧ idx₂ ≤ b₁
                      · exact hc2 idx₂ h2 h2in.1 h2in.2
                      · exfalso; rcases hdiff with h_eq | h_eq
                        · rcases hb_out with ⟨_, hout⟩
                          exact hout (hget_r (m₁ := idx₂) (m₂ := b₁ + 1) (by omega) (by omega) (by omega) ▸ h2_inD)
                        · exact h2_notP (hc1 idx₂ h2 (by omega) (by omega))
                    · exfalso; have := hc1 idx₁ h1 ha1 (by omega)
                      have hG0 : wR.support[idx₁]'(by omega) ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ h1F)
                      rcases (W.mem_diskVerts_iff (ℓ - 1) _).mp ((I.mem_diskExtVerts_of_mem_G0 W hG0).mp this) with ⟨t, ht, hfrt⟩
                      exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfrt h1F
                rcases Sym2.eq_iff.mp hme.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h2 ▸ hstep_same m (m + 1) (by omega) (by omega) (Or.inl rfl) (h1.symm ▸ hx1c) (h2.symm ▸ hx2F)
                · exact h2 ▸ hstep_same (m + 1) m (by omega) (by omega) (Or.inr rfl) (h1.symm ▸ hx1c) (h2.symm ▸ hx2F)
              -- Now: `Mhat.phi w ∈ W.frameVerts ℓ` (since `hall` + `hnoP` + `htf_star`!), so `Mhat.phi w ∈ wR.support`,
              -- AND EVERY vertex of `wR` between `kR` and `Mhat.phi w`'s index lies in `P.support` (by `hP_interval` + `repWalk_G0_order_s`),
              -- hence in `W.frameVerts ℓ` (since `hall` + `hnoP` + `htf3`), so by induction using `hno_cell_jump`, `Mhat.phi w ∈ W.cell ci cj`,
              -- contradicting `hw_not_cell`!
              have hmw_D : Mhat.phi w ∈ I.diskExtVerts W ℓ := by
                have hwin : Mhat.phi w ∈ (Mhat.varphi p₁ p₂ h12 ha12).support := by
                  have hw_p : w ∈ ({p₁, p₂} : Finset ℕ) := hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw_p
                  rcases hw_p with rfl | rfl
                  · exact (Mhat.varphi _ _ h12 ha12).start_mem_support
                  · exact (Mhat.varphi _ _ h12 ha12).end_mem_support
                exact hall _ hwin
              have hmw_Fr : Mhat.phi w ∈ W.frameVerts ℓ := by
                have hmw_notP : Mhat.phi w ∉ I.diskExtVerts W (ℓ - 1) := by
                  have hwin : Mhat.phi w ∈ (Mhat.varphi p₁ p₂ h12 ha12).support := by
                    have hw_p : w ∈ ({p₁, p₂} : Finset ℕ) := hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_p
                    rcases hw_p with rfl | rfl
                    · exact (Mhat.varphi _ _ h12 ha12).start_mem_support
                    · exact (Mhat.varphi _ _ h12 ha12).end_mem_support
                  exact hnoP _ hwin
                rcases I.mem_diskExtVerts_prev_or_frame_or_flap W hℓ1 hmw_D with hP | hFr | ⟨F, hF, _, hI, p, hpP, hpFr⟩
                · exact absurd hP hmw_notP
                · exact hFr
                · exfalso
                  rcases Finset.mem_union.mp (Hhat.graph.adj_verts _ _ hadjw).2 with hwS | hwK
                  · have hphi : Mhat.phi w = Mstar.phi w := by
                      unfold Mhat extendWitness subWitness subPhi; dsimp only; rw [ite_eq_left_iff.mpr fun h => absurd hwS h]
                    exact htf_star.1 _ (Finset.mem_image.mpr ⟨w, hwS, rfl⟩) ((I.mem_extRegion_iff _ _).mpr
                      (Or.inr ⟨F, hF, ⟨p, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hpP).1, (W.mem_frameBandVerts_iff ℓ 3 p).mpr ⟨ℓ, by omega, by omega, hpFr⟩⟩⟩,
                        hphi ▸ (Finset.mem_sdiff.mp hI).1⟩))
                  · obtain ⟨zw, hzw, rfl⟩ := Finset.mem_image.mp hwK
                    have hphi : Mhat.phi (subBase Hstar + zw) = zw := by
                      unfold Mhat extendWitness subWitness subPhi; dsimp only
                      rw [ite_eq_right_iff.mpr fun h => absurd h (subBase_add_not_mem zw), Nat.add_sub_cancel_left]
                    exact (Finset.mem_sdiff.mp hI).2 (hphi.symm ▸ I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (Finset.mem_filter.mp hzw).1))
              have hmw_G0 : Mhat.phi w ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ hmw_Fr)
              obtain ⟨i₁, j₁, hij1, hj1, hiff1, hend1⟩ := hP_interval w hadjw
              have hsupp_eq : PL_supp w hadjw = (Mhat.varphi p₁ p₂ h12 ha12).support := by
                have h1 : p₁ ∈ ({subBase Hstar + z, w} : Finset ℕ) := hset ▸ Finset.mem_insert_self p₁ {p₂}
                have h2 : p₂ ∈ ({subBase Hstar + z, w} : Finset ℕ) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
                dsimp only [PL_supp]
                rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                · omega
                · rw [dite_eq_left_of_eq_true (eq_true h12)]
                · rw [dite_eq_right_of_eq_false (eq_false (by omega))]
                · omega
              have hmw_wG : Mhat.phi w ∈ wG.support := by
                rcases hend1 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h ▸ List.getElem_mem _
              obtain ⟨r_w, hr_w, heqrw⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).2.1 _ hmw_wG hmw_G0)
              have hr_w_le : r_w ≤ wR.length := by have : r_w < wR.support.length := hr_w; omega
              -- Every `wR[r]` between `kR` and `r_w` lies in `P.support` and hence in `W.frameVerts ℓ`!
              have hbt_Fr : ∀ r (hr : r ≤ wR.length), min kR r_w ≤ r → r ≤ max kR r_w →
                  wR.support[r]'(by omega) ∈ W.frameVerts ℓ := by
                intro r hr h1 h2
                obtain ⟨kr, hkr, heqkr⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).1 _ (List.getElem_mem (show r < wR.support.length by omega)))
                -- `kr ∈ [i₁, j₁]`:
                have hkr_in : i₁ ≤ kr ∧ kr ≤ j₁ := by
                  have hslice_sub : ∀ y ∈ wR.support,
                      (∃ (idx : ℕ) (hidx : idx ≤ wR.length), min kR r_w ≤ idx ∧ idx ≤ max kR r_w ∧ wR.support[idx]'(by omega) = y) →
                      y ∈ (Mhat.varphi p₁ p₂ h12 ha12).support := by
                    rintro y _ ⟨idx, hidx, hi1, hi2, rfl⟩
                    -- Split `wG` at `i₁` and `j₁` (BOTH endpoints `wG[i₁], wG[j₁]` lie in `I.D.G0.verts`!):
                    have hi1_G0 : wG.support[i₁]'(by omega) ∈ I.D.G0.verts := by
                      rcases hend1 with ⟨rfl, _⟩ | ⟨_, h⟩
                      · exact heqmz.symm ▸ hz_G0
                      · exact h.symm ▸ hmw_G0
                    have hj1_G0 : wG.support[j₁]'(by omega) ∈ I.D.G0.verts := by
                      rcases hend1 with ⟨_, h⟩ | ⟨rfl, _⟩
                      · exact h.symm ▸ hmw_G0
                      · exact heqmz.symm ▸ hz_G0
                    let slA := walkSlice wG 0 i₁ (Nat.zero_le _) (by omega)
                    let slB := walkSlice wG i₁ j₁ (by omega) hj1
                    let slC := walkSlice wG j₁ wG.length hj1 le_rfl
                    let pA := slA.2.2.copy ((walkSlice_fst wG 0 i₁ (Nat.zero_le _) (by omega)).trans (walk_support_zero wG)) (walkSlice_snd wG 0 i₁ (Nat.zero_le _) (by omega))
                    let pB := slB.2.2.copy (walkSlice_fst wG i₁ j₁ (by omega) hj1) (walkSlice_snd wG i₁ j₁ (by omega) hj1)
                    let pC := slC.2.2.copy (walkSlice_fst wG j₁ wG.length hj1 le_rfl) ((walkSlice_snd wG j₁ wG.length hj1 le_rfl).trans (walk_support_last wG))
                    have hcat : (pA.append pB).append pC = wG := by
                      apply SimpleGraph.Walk.ext_support
                      rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append,
                          SimpleGraph.Walk.support_append_eq_support_dropLast_append]
                      have hlpA : pA.support.length = i₁ + 1 := by simp only [pA, slA, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_copy, walkSlice_len]; omega
                      have hlpB : pB.support.length = j₁ - i₁ + 1 := by simp only [pB, slB, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_copy, walkSlice_len]
                      have hlpC : pC.support.length = wG.length - j₁ + 1 := by simp only [pC, slC, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_copy, walkSlice_len]
                      refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
                      · simp only [List.length_append, List.length_dropLast, hlpA, hlpB, hlpC]; omega
                      · by_cases hkA : k < i₁
                        · rw [List.getElem_append_left (by rw [List.length_dropLast, List.length_append, List.length_dropLast, hlpA, hlpB]; omega),
                              List.getElem_dropLast,
                              List.getElem_append_left (by rw [List.length_dropLast, hlpA]; omega),
                              List.getElem_dropLast]
                          simp only [pA, slA, SimpleGraph.Walk.support_copy]
                          simpa using walkSlice_getElem wG 0 i₁ (Nat.zero_le _) (by omega) k (by omega)
                        · by_cases hkB : k < j₁
                          · rw [List.getElem_append_left (by rw [List.length_dropLast, List.length_append, List.length_dropLast, hlpA, hlpB]; omega),
                                List.getElem_dropLast,
                                List.getElem_append_right (by rw [List.length_dropLast, hlpA]; omega)]
                            simp only [pB, slB, SimpleGraph.Walk.support_copy, List.length_dropLast, hlpA, Nat.add_sub_cancel]
                            rw [walkSlice_getElem wG i₁ j₁ (by omega) hj1 (k - i₁) (by omega)]
                            congr 1; omega
                          · rw [List.getElem_append_right (by rw [List.length_dropLast, List.length_append, List.length_dropLast, hlpA, hlpB]; omega)]
                            simp only [pC, slC, SimpleGraph.Walk.support_copy, List.length_dropLast, List.length_append, hlpA, hlpB]
                            have hsub_idx : k - (i₁ + 1 - 1 + (j₁ - i₁ + 1) - 1) = k - j₁ := by omega
                            have hcastC : slC.2.2.support[k - (i₁ + 1 - 1 + (j₁ - i₁ + 1) - 1)]'(by rw [SimpleGraph.Walk.length_support, walkSlice_len]; omega) =
                                slC.2.2.support[k - j₁]'(by rw [SimpleGraph.Walk.length_support, walkSlice_len]; omega) := by congr 1
                            rw [hcastC, walkSlice_getElem wG j₁ wG.length hj1 le_rfl (k - j₁) (by omega)]
                            congr 1; omega
                    have hrep_cat : wR = ((I.repWalk pA).append (I.repWalk pB)).append (I.repWalk pC) := by
                      have hrep_eq : I.repWalk wG = I.repWalk ((pA.append pB).append pC) := congrArg I.repWalk hcat.symm
                      change I.repWalk wG = _
                      rw [hrep_eq, I.repWalk_append_of_mem_G0 (pA.append pB) pC hj1_G0,
                          I.repWalk_append_of_mem_G0 pA pB hi1_G0]
                    have hsupp_cat : wR.support = (I.repWalk pA).support.dropLast ++ (I.repWalk pB).support.dropLast ++ (I.repWalk pC).support := by
                      have h0 : wR.support = (((I.repWalk pA).append (I.repWalk pB)).append (I.repWalk pC)).support :=
                        congrArg SimpleGraph.Walk.support hrep_cat
                      have hs1 := SimpleGraph.Walk.support_append_eq_support_dropLast_append ((I.repWalk pA).append (I.repWalk pB)) (I.repWalk pC)
                      have hs2 := SimpleGraph.Walk.support_append_eq_support_dropLast_append (I.repWalk pA) (I.repWalk pB)
                      exact h0.trans (hs1.trans (by rw [hs2, List.dropLast_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil (I.repWalk pB))]))
                    have hLA := SimpleGraph.Walk.length_support (I.repWalk pA)
                    have hLB := SimpleGraph.Walk.length_support (I.repWalk pB)
                    have hLC := SimpleGraph.Walk.length_support (I.repWalk pC)
                    have hget_end1 : wR.support[(I.repWalk pA).length]'(by
                        have := congrArg List.length hsupp_cat; simp only [List.length_append, List.length_dropLast, hLA, hLB, hLC] at this; omega) =
                        wG.support[i₁]'(by omega) := by
                      have hcast : wR.support[(I.repWalk pA).length]'(by
                          have := congrArg List.length hsupp_cat; simp only [List.length_append, List.length_dropLast, hLA, hLB, hLC] at this; omega) =
                          ((I.repWalk pA).support.dropLast ++ ((I.repWalk pB).support.dropLast ++ (I.repWalk pC).support))[(I.repWalk pA).length]'(by
                          simp only [List.length_append, List.length_dropLast, hLA, hLB, hLC]; omega) := by simp only [hsupp_cat, List.append_assoc]
                      rw [hcast, List.getElem_append_right (by rw [List.length_dropLast, hLA]; omega)]
                      simp only [List.length_dropLast, hLA, Nat.add_sub_cancel, Nat.sub_self]
                      by_cases hb0 : (I.repWalk pB).length = 0
                      · exfalso
                        have hnil : wG.support[i₁]'(by omega) = wG.support[j₁]'(by omega) := by
                          have hsp : (I.repWalk pB).support.length = 1 := by omega
                          have h0 := walk_support_zero (I.repWalk pB)
                          have hL := walk_support_last (I.repWalk pB)
                          have h0L : (I.repWalk pB).support[0]'(by omega) = (I.repWalk pB).support[(I.repWalk pB).length]'(by omega) := by congr 1; omega
                          exact h0.symm.trans (h0L.trans hL)
                        have := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp hnil; omega
                      · rw [List.getElem_append_left (by rw [List.length_dropLast, hLB]; omega), List.getElem_dropLast]
                        exact walk_support_zero (I.repWalk pB)
                    have hget_end2 : wR.support[(I.repWalk pA).length + (I.repWalk pB).length]'(by
                        have := congrArg List.length hsupp_cat; simp only [List.length_append, List.length_dropLast, hLA, hLB, hLC] at this; omega) =
                        wG.support[j₁]'(by omega) := by
                      have hcast : wR.support[(I.repWalk pA).length + (I.repWalk pB).length]'(by
                          have := congrArg List.length hsupp_cat; simp only [List.length_append, List.length_dropLast, hLA, hLB, hLC] at this; omega) =
                          ((I.repWalk pA).support.dropLast ++ (I.repWalk pB).support.dropLast ++ (I.repWalk pC).support)[(I.repWalk pA).length + (I.repWalk pB).length]'(by
                          simp only [List.length_append, List.length_dropLast, hLA, hLB, hLC]; omega) := by simp only [hsupp_cat]
                      rw [hcast, List.getElem_append_right (by rw [List.length_append, List.length_dropLast, List.length_dropLast, hLA, hLB]; omega)]
                      simp only [List.length_append, List.length_dropLast, hLA, hLB, Nat.add_sub_cancel, Nat.sub_self]
                      exact walk_support_zero (I.repWalk pC)
                    have hpair_r : (kR = (I.repWalk pA).length ∧ r_w = (I.repWalk pA).length + (I.repWalk pB).length) ∨
                        (r_w = (I.repWalk pA).length ∧ kR = (I.repWalk pA).length + (I.repWalk pB).length) := by
                      rcases hend1 with ⟨rfl, hmw⟩ | ⟨rfl, hmw⟩
                      · left; exact ⟨(List.Nodup.getElem_inj_iff hwR_path.support_nodup).mp (heqkR.trans (heqmz.symm.trans hget_end1.symm)),
                          (List.Nodup.getElem_inj_iff hwR_path.support_nodup).mp (heqrw.trans (hmw.symm.trans hget_end2.symm))⟩
                      · right; exact ⟨(List.Nodup.getElem_inj_iff hwR_path.support_nodup).mp (heqrw.trans (hmw.symm.trans hget_end1.symm)),
                          (List.Nodup.getElem_inj_iff hwR_path.support_nodup).mp (heqkR.trans (heqmz.symm.trans hget_end2.symm))⟩
                    -- Therefore `(I.repWalk pA).length ≤ idx ≤ (I.repWalk pA).length + (I.repWalk pB).length`,
                    -- so `wR[idx] ∈ (I.repWalk pB).support ⊆ pB.support ⊆ P.support`!
                    have hidx_in_B : wR.support[idx]'(by omega) ∈ (I.repWalk pB).support := by
                      by_cases hlastB : idx = (I.repWalk pA).length + (I.repWalk pB).length
                      · have : wR.support[idx]'(by omega) = wG.support[j₁]'(by omega) := by
                          rw [← hget_end2]; congr 1
                        rw [this]; exact (I.repWalk pB).end_mem_support
                      · have hcast : wR.support[idx]'(by omega) =
                            ((I.repWalk pA).support.dropLast ++ (I.repWalk pB).support.dropLast ++ (I.repWalk pC).support)[idx]'(by
                            simp only [List.length_append, List.length_dropLast, hLA, hLB, hLC]; omega) := by simp only [hsupp_cat]
                        rw [hcast, List.getElem_append_left (by rw [List.length_append, List.length_dropLast, List.length_dropLast, hLA, hLB]; omega),
                            List.getElem_append_right (by rw [List.length_dropLast, hLA]; omega),
                            List.getElem_dropLast]
                        exact List.getElem_mem _
                    have hmem_pB : wR.support[idx]'(by omega) ∈ pB.support := (I.repWalk_props pB).1 _ hidx_in_B
                    rw [← hsupp_eq, hiff1]
                    simp only [pB, slB, SimpleGraph.Walk.support_copy] at hmem_pB
                    exact (mem_walkSlice_support_iff wG i₁ j₁ (by omega) hj1 _).mp hmem_pB
                  have hyP : wR.support[r]'(by omega) ∈ (Mhat.varphi p₁ p₂ h12 ha12).support :=
                    hslice_sub _ (List.getElem_mem _) ⟨r, hr, h1, h2, rfl⟩
                  rw [← hsupp_eq, hiff1] at hyP
                  obtain ⟨k', hk', hk1, hk2, heqk'⟩ := hyP
                  have : kr = k' := (List.Nodup.getElem_inj_iff hwG_path.support_nodup).mp (heqkr.trans heqk'.symm)
                  omega
                have hmemP : wR.support[r]'(by omega) ∈ (Mhat.varphi p₁ p₂ h12 ha12).support := by
                  rw [← hsupp_eq, hiff1]; exact ⟨kr, by omega, hkr_in.1, hkr_in.2, heqkr⟩
                rcases I.mem_diskExtVerts_prev_or_frame_or_flap W hℓ1 (hall _ hmemP) with hP | hFr | ⟨F, hF, _, hI, p, hpP, hpFr⟩
                · exact absurd hP (hnoP _ hmemP)
                · exact hFr
                · exfalso
                  have hF_sub_U : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ 3) := fun q' hq' =>
                    (I.mem_extRegion_iff _ q').mpr (Or.inr ⟨F, hF, ⟨p, Finset.mem_inter.mpr
                      ⟨(Finset.mem_inter.mp hpP).1, (W.mem_frameBandVerts_iff ℓ 3 p).mpr ⟨ℓ, by omega, by omega, hpFr⟩⟩⟩, hq'⟩)
                  exact (I.repWalk_props wG).2.2.2.2 F hF hwG_path
                    (fun h => htf3.1 _ (Finset.mem_image.mpr ⟨u₀, (H.graph.adj_verts u₀ v₀ haH0).1, rfl⟩) (hF_sub_U (Finset.mem_sdiff.mp h).1))
                    (fun h => htf3.1 _ (Finset.mem_image.mpr ⟨v₀, (H.graph.adj_verts u₀ v₀ haH0).2, rfl⟩) (hF_sub_U (Finset.mem_sdiff.mp h).1))
                    (fun a' ha' q' hq' he => htf3.2 a' ha' q' (hF_sub_U hq') ⟨(u₀, v₀), ⟨hu0, haH0⟩, he⟩) _ (List.getElem_mem _) hI
              -- Induct from `kR` to `r_w` along `wR` using `hno_cell_jump` to deduce `Mhat.phi w ∈ W.cell ci cj`!
              have hstep_walk_cell : ∀ d (hd : d ≤ if kR ≤ r_w then r_w - kR else kR - r_w),
                  wR.support[if kR ≤ r_w then kR + d else kR - d]'(by by_cases h : kR ≤ r_w <;> simp only [h, ↓reduceIte] at hd ⊢ <;> omega) ∈ W.cell ci cj := by
                intro d
                induction d with
                | zero =>
                  intro _; split_ifs <;> simp only [Nat.add_zero, Nat.sub_zero] <;> exact heqkR.symm ▸ hcz
                | succ d' ihd =>
                  intro hd
                  have hprev := ihd (by omega)
                  by_cases hle : kR ≤ r_w
                  · simp only [hle, ↓reduceIte] at hd hprev ⊢
                    have he_d : s(wR.support[kR + d']'(by omega), wR.support[kR + (d' + 1)]'(by omega)) ∈ wR.edges :=
                      walk_step_mem_edges wR (i := kR + d') (by omega)
                    exact hno_cell_jump _ _ he_d hprev (hbt_Fr (kR + (d' + 1)) (by omega) (by omega) (by omega))
                  · simp only [hle, ↓reduceIte] at hd hprev ⊢
                    have he_d : s(wR.support[kR - d']'(by omega), wR.support[kR - (d' + 1)]'(by omega)) ∈ wR.edges := by
                      have hadd : kR - (d' + 1) + 1 = kR - d' := by omega
                      have : s(wR.support[kR - (d' + 1)]'(by omega), wR.support[kR - d']'(by omega)) ∈ wR.edges := by
                        simpa only [hadd] using walk_step_mem_edges wR (i := kR - (d' + 1)) (by omega)
                      rwa [Sym2.eq_swap]
                    exact hno_cell_jump _ _ he_d hprev (hbt_Fr (kR - (d' + 1)) (by omega) (by omega) (by omega))
              have hmw_cell : Mhat.phi w ∈ W.cell ci cj := by
                have := hstep_walk_cell (if kR ≤ r_w then r_w - kR else kR - r_w) le_rfl
                by_cases hle : kR ≤ r_w
                · simp only [hle, ↓reduceIte] at this
                  have hcast : wR.support[r_w]'hr_w = wR.support[kR + (r_w - kR)]'(by omega) := by congr 1; omega
                  exact heqrw ▸ (hcast.symm ▸ this)
                · simp only [hle, ↓reduceIte] at this
                  have hcast : wR.support[r_w]'hr_w = wR.support[kR - (kR - r_w)]'(by omega) := by congr 1; omega
                  exact heqrw ▸ (hcast.symm ▸ this)
              exact hw_not_cell hmw_cell
          -- Now `zn = Mhat.phi p₁ ∨ zn = Mhat.phi p₂`! Since `zn ≠ z = Mhat.phi (base + z)`, `zn = Mhat.phi w`!
          have hzn_mw : zn = Mhat.phi w := by
            have hp1_in : p₁ ∈ ({subBase Hstar + z, w} : Finset ℕ) := hset ▸ Finset.mem_insert_self p₁ {p₂}
            have hp2_in : p₂ ∈ ({subBase Hstar + z, w} : Finset ℕ) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_in hp2_in
            rcases hzn_end with rfl | rfl
            · rcases hp1_in with h1 | h1
              · exact absurd (h1 ▸ hphi_u) hzn_nez
              · rw [h1]
            · rcases hp2_in with h2 | h2
              · exact absurd (h2 ▸ hphi_u) hzn_nez
              · rw [h2]
          -- `Mhat.phi w ∈ W.cell ci cj`, contradicting `htf_star` or `hK_uniq`!
          rcases Finset.mem_union.mp (Hhat.graph.adj_verts _ _ hadjw).2 with hwS | hwK
          · have hphi : Mhat.phi w = Mstar.phi w := by
              unfold Mhat extendWitness subWitness subPhi; dsimp only; rw [ite_eq_left_iff.mpr fun h => absurd hwS h]
            exact htf_star.1 _ (Finset.mem_image.mpr ⟨w, hwS, rfl⟩)
              ((I.mem_extRegion_iff _ _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr
                ⟨ℓ, by omega, by omega, (W.mem_frameVerts_iff ℓ _).mpr ⟨ci, cj, hfr, hphi ▸ hzn_mw ▸ hczn⟩⟩)))
          · obtain ⟨zw, hzw, rfl⟩ := Finset.mem_image.mp hwK
            have hphi : Mhat.phi (subBase Hstar + zw) = zw := by
              unfold Mhat extendWitness subWitness subPhi; dsimp only
              rw [ite_eq_right_iff.mpr fun h => absurd h (subBase_add_not_mem zw), Nat.add_sub_cancel_left]
            exact hzn_nez ((hzn_mw.trans hphi).trans (hK_uniq ci cj hfr zw hzw z hzK (hphi ▸ hzn_mw ▸ hczn) hcz))
      dsimp only [PL_supp] at hzn
      rcases hIn with ⟨hlt, hall⟩ | ⟨hgt, hall⟩
      · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hzn
        exact hcheck hlt hadjw rfl hzn hall
      · rw [dite_eq_right_of_eq_false (eq_false (by omega))] at hzn
        exact hcheck hgt hadjw.symm (Finset.pair_comm _ _) hzn hall
    -- Assemble `∃! w, H'.graph.adj.Adj (subBase Hstar + z) w` from `hopp` and `hxor_wR`!
    have hne_prev_z : wR.support[kR - 1]'(by omega) ≠ z := fun h => by
      have := (List.Nodup.getElem_inj_iff hwR_path.support_nodup).mp (h.trans heqkR.symm); omega
    have hne_next_z : wR.support[kR + 1]'(by omega) ≠ z := fun h => by
      have := (List.Nodup.getElem_inj_iff hwR_path.support_nodup).mp (h.trans heqkR.symm); omega
    rcases hopp with ⟨hjL_eq, hiR_eq⟩ | ⟨hiL_eq, hjR_eq⟩
    · have hL_end : wG.support[iL]'(by omega) = Mhat.phi xL := by
        rcases hendL with ⟨h1, _⟩ | ⟨_, h2⟩; omega; exact h2
      have hR_end : wG.support[jR]'(by omega) = Mhat.phi xR := by
        rcases hendR with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2; omega
      have hzm_in_L := hzn_in_interval _ (kR - 1) (by omega) rfl (Or.inl (by omega)) xL hadjL iL jL hijL hjL hiffL (Or.inl ⟨by omega, hjL_eq, hL_end⟩)
      have hzp_in_R := hzn_in_interval _ (kR + 1) (by omega) rfl (Or.inr rfl) xR hadjR iR jR hijR hjR hiffR (Or.inr ⟨rfl, hiR_eq, hR_end⟩)
      rcases hxor_wR with ⟨hP_m, hB_p⟩ | ⟨hP_p, hB_m⟩
      · refine ⟨xL, h_inside_of_prev xL hadjL _ hzm_in_L hP_m, fun w hw => ?_⟩
        rcases hnbrs_hat w hw.2.2.choose with rfl | rfl
        · rfl
        · exact absurd hw (h_outside_of_not_prev xR hadjR _ hne_next_z hzp_in_R hB_p)
      · refine ⟨xR, h_inside_of_prev xR hadjR _ hzp_in_R hP_p, fun w hw => ?_⟩
        rcases hnbrs_hat w hw.2.2.choose with rfl | rfl
        · exact absurd hw (h_outside_of_not_prev xL hadjL _ hne_prev_z hzm_in_L hB_m)
        · rfl
    · have hL_end : wG.support[jL]'(by omega) = Mhat.phi xL := by
        rcases hendL with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2; omega
      have hR_end : wG.support[iR]'(by omega) = Mhat.phi xR := by
        rcases hendR with ⟨h1, _⟩ | ⟨_, h2⟩; omega; exact h2
      have hzm_in_R := hzn_in_interval _ (kR - 1) (by omega) rfl (Or.inl (by omega)) xR hadjR iR jR hijR hjR hiffR (Or.inl ⟨by omega, hjR_eq, hR_end⟩)
      have hzp_in_L := hzn_in_interval _ (kR + 1) (by omega) rfl (Or.inr rfl) xL hadjL iL jL hijL hjL hiffL (Or.inr ⟨rfl, hiL_eq, hL_end⟩)
      rcases hxor_wR with ⟨hP_m, hB_p⟩ | ⟨hP_p, hB_m⟩
      · refine ⟨xR, h_inside_of_prev xR hadjR _ hzm_in_R hP_m, fun w hw => ?_⟩
        rcases hnbrs_hat w hw.2.2.choose with rfl | rfl
        · exact absurd hw (h_outside_of_not_prev xL hadjL _ hne_next_z hzp_in_L hB_p)
        · rfl
      · refine ⟨xL, h_inside_of_prev xL hadjL _ hzp_in_L hP_p, fun w hw => ?_⟩
        rcases hnbrs_hat w hw.2.2.choose with rfl | rfl
        · rfl
        · exact absurd hw (h_outside_of_not_prev xR hadjR _ hne_prev_z hzm_in_R hB_m)
  -- 3. `IsSdEta Hstar η H'`
  have hsd : IsSdEta Hstar η H' := by
    refine ⟨rfl, fun _ _ => rfl, fun x y hxS hyS hadj' => hedge_star_of_hat x y hxS hyS hadj'.2.2.choose,
      hdeg1_C, ?_, ?_⟩
    · intro v hv
      have hvS : v ∈ Hstar.graph.verts := (Finset.mem_inter.mp hv).2
      have hsub : ((H'.graph.verts \ Hstar.graph.verts).filter fun u => H'.graph.adj.Adj v u) ⊆
          (Hhat.graph.verts.filter fun u => Hhat.graph.adj.Adj v u) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huC, hadj'⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp huC).1).1, hadj'.2.2.choose⟩
      exact le_trans (Finset.card_le_card hsub) (subGraph_deg_le Mstar (I.extCutSet_disj_term W M htf3) hvS)
    · rw [hC_eq]; exact le_trans Finset.card_image_le hK_card
  -- 4. Build physical witness `M_phys : RootedTopoMinor H' (I.starRooted W ℓ)` by restricting `Mhat`!
  have hlift_walk : ∀ {x y : ℕ} (w : I.G.graph.adj.Walk x y),
      (∀ z ∈ w.support, z ∈ I.diskExtVerts W ℓ) →
      ∃ w' : (I.starRooted W ℓ).graph.adj.Walk x y, w'.support = w.support := by
    intro x y w
    induction w with
    | nil => intro _; exact ⟨.nil, rfl⟩
    | @cons a b c hab rest ih =>
      intro hall
      have haD : a ∈ I.diskExtVerts W ℓ := hall a (by simp)
      have hbD : b ∈ I.diskExtVerts W ℓ := hall b (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support)
      obtain ⟨r', hr'⟩ := ih (fun z hz => hall z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz))
      exact ⟨.cons ⟨hab, haD, hbD⟩ r', by change a :: r'.support = a :: rest.support; rw [hr']⟩
  have hwalk_H' : ∀ (x y : ℕ) (hlt : x < y) (hadj' : H'.graph.adj.Adj x y),
      ∃ w' : (I.starRooted W ℓ).graph.adj.Walk (Mhat.phi x) (Mhat.phi y),
        w'.support = (Mhat.varphi x y hlt hadj'.2.2.choose).support := by
    intro x y hlt hadj'
    have hall : ∀ z ∈ (Mhat.varphi x y hlt hadj'.2.2.choose).support, z ∈ I.diskExtVerts W ℓ := by
      rcases hadj'.2.2.choose_spec with ⟨_, hall⟩ | ⟨hgt, _⟩
      · exact hall
      · omega
    exact hlift_walk (Mhat.varphi x y hlt hadj'.2.2.choose) hall
  let M_phys : RootedTopoMinor H' (I.starRooted W ℓ) :=
    { phi := Mhat.phi
      phi_maps := fun v hv => Finset.mem_inter.mpr
        ⟨Mhat.phi_maps v (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
      phi_inj := fun v₁ h1 v₂ h2 => Mhat.phi_inj v₁ (Finset.mem_filter.mp h1).1 v₂ (Finset.mem_filter.mp h2).1
      phi_roots := fun v hv =>
        ⟨Finset.mem_inter.mpr ⟨(Mhat.phi_roots v (Finset.mem_inter.mp hv).2).1, (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2⟩,
         (Mhat.phi_roots v (Finset.mem_inter.mp hv).2).2⟩
      varphi := fun x y hlt hadj' => (hwalk_H' x y hlt hadj').choose
      varphi_isPath := fun x y hlt hadj' => by
        rw [SimpleGraph.Walk.isPath_def, (hwalk_H' x y hlt hadj').choose_spec]
        exact (Mhat.varphi_isPath x y hlt hadj'.2.2.choose).support_nodup
      intern_avoid_branch := fun x y hlt hadj' h hh => by
        rw [(hwalk_H' x y hlt hadj').choose_spec]
        exact Mhat.intern_avoid_branch x y hlt hadj'.2.2.choose h (Finset.mem_filter.mp hh).1
      intern_disjoint := fun x₁ y₁ h1 ha1 x₂ y₂ h2 ha2 hne => by
        rw [(hwalk_H' x₁ y₁ h1 ha1).choose_spec, (hwalk_H' x₂ y₂ h2 ha2).choose_spec]
        exact Mhat.intern_disjoint x₁ y₁ h1 ha1.2.2.choose x₂ y₂ h2 ha2.2.2.choose hne }
  -- 5. Verify conditions 2(a)–2(d) for `PartialSolution`!
  have hrep_in_prev : ∀ x ∈ (I.repWitness (I.liftStarTopoMinor W ℓ M_phys)).realization.verts,
      x ∉ (H'.graph.verts \ Hstar.graph.verts).image M_phys.phi →
      1 ≤ ℓ ∧ x ∈ I.diskExtVerts W (ℓ - 1) := by
    intro x hx hxNotC
    refine ⟨hℓ1, ?_⟩
    rcases Finset.mem_union.mp hx with hxT | hxbi
    · obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hxT
      have hvS : v ∈ Hstar.graph.verts := by
        by_contra hnotS
        exact hxNotC (Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv', hnotS⟩, rfl⟩)
      have := hT_prev v (Finset.mem_inter.mpr ⟨hv', hvS⟩)
      exact this.1.symm ▸ this.2.1
    · obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hxbi
      split_ifs at hxp with hp
      · have hx_rep : x ∈ (I.repWalk ((I.liftStarTopoMinor W ℓ M_phys).varphi p.1 p.2 hp.1 hp.2)).support :=
          List.mem_toFinset.mp hxp
        -- Note `(I.liftStarTopoMinor W ℓ M_phys).varphi p.1 p.2` has the EXACT SAME support as `Mhat.varphi p.1 p.2`,
        -- hence IS EQUAL to `Mhat.varphi p.1 p.2` (by `SimpleGraph.Walk.ext_support`)!
        have hw_eq : (I.liftStarTopoMinor W ℓ M_phys).varphi p.1 p.2 hp.1 hp.2 =
            Mhat.varphi p.1 p.2 hp.1 hp.2.2.2.choose := by
          apply SimpleGraph.Walk.ext_support
          simp only [liftStarTopoMinor, SimpleGraph.Walk.support_map, M_phys]
          simpa using (hwalk_H' p.1 p.2 hp.1 hp.2).choose_spec
        rw [hw_eq] at hx_rep
        by_cases hx1 : x = Mhat.phi p.1
        · subst hx1
          have hp1S : p.1 ∈ Hstar.graph.verts := by
            by_contra hnotS
            exact hxNotC (Finset.mem_image.mpr ⟨p.1, Finset.mem_sdiff.mpr ⟨hp.2.1, hnotS⟩, rfl⟩)
          have := hT_prev p.1 (Finset.mem_inter.mpr ⟨hp.2.1, hp1S⟩)
          exact this.1.symm ▸ this.2.1
        · by_cases hx2 : x = Mhat.phi p.2
          · subst hx2
            have hp2S : p.2 ∈ Hstar.graph.verts := by
              by_contra hnotS
              exact hxNotC (Finset.mem_image.mpr ⟨p.2, Finset.mem_sdiff.mpr ⟨hp.2.2.1, hnotS⟩, rfl⟩)
            have := hT_prev p.2 (Finset.mem_inter.mpr ⟨hp.2.2.1, hp2S⟩)
            exact this.1.symm ▸ this.2.1
          · -- Internal vertex of `I.repWalk (Mhat.varphi p.1 p.2)` on an edge in `H'`!
            have hall_D : ∀ z ∈ (Mhat.varphi p.1 p.2 hp.1 hp.2.2.2.choose).support, z ∈ I.diskExtVerts W ℓ := by
              rcases hp.2.2.2.choose_spec with ⟨_, hall⟩ | ⟨hgt, _⟩
              · exact hall
              · omega
            rcases I.extendWitness_edge_dichotomy W hℓ1 hℓq M hunt hp.1 hp.2.2.2.choose with
              ⟨_, _, _, hint⟩ | ⟨hA, _, _⟩ | ⟨_, _, hnoP, _⟩
            · exact hint x hx_rep hx1 hx2
            · exfalso; rcases hA with hA1 | hA2
              · exact I.diskExtVerts_disjoint_A W ℓ (Finset.mem_inter.mpr ⟨hall_D _ (Mhat.varphi _ _ hp.1 hp.2.2.2.choose).start_mem_support, hA1⟩)
              · exact I.diskExtVerts_disjoint_A W ℓ (Finset.mem_inter.mpr ⟨hall_D _ (Mhat.varphi _ _ hp.1 hp.2.2.2.choose).end_mem_support, hA2⟩)
            · -- Case 3 cannot happen for an edge in `H'`: if `p.1 ∈ V(H*)`, `Mhat.phi p.1 ∈ diskExtVerts (ℓ - 1)` contradicts `hnoP`;
              exfalso
              by_cases hp1S : p.1 ∈ Hstar.graph.verts
              · exact hnoP _ (Mhat.varphi _ _ hp.1 hp.2.2.2.choose).start_mem_support
                  ((hT_prev p.1 (Finset.mem_inter.mpr ⟨hp.2.1, hp1S⟩)).1 ▸ (hT_prev p.1 (Finset.mem_inter.mpr ⟨hp.2.1, hp1S⟩)).2.1)
              · by_cases hp2S : p.2 ∈ Hstar.graph.verts
                · exact hnoP _ (Mhat.varphi _ _ hp.1 hp.2.2.2.choose).end_mem_support
                    ((hT_prev p.2 (Finset.mem_inter.mpr ⟨hp.2.2.1, hp2S⟩)).1 ▸ (hT_prev p.2 (Finset.mem_inter.mpr ⟨hp.2.2.1, hp2S⟩)).2.1)
                · -- Both `p.1, p.2 ∈ C_set`, so `Mhat.phi p.1, Mhat.phi p.2 ∈ I.extCutSet W ℓ M`!
                  rcases p with ⟨p1, p2⟩
                  have hp1C : p1 ∈ H'.graph.verts \ Hstar.graph.verts := Finset.mem_sdiff.mpr ⟨hp.2.1, hp1S⟩
                  have hp2C : p2 ∈ H'.graph.verts \ Hstar.graph.verts := Finset.mem_sdiff.mpr ⟨hp.2.2.1, hp2S⟩
                  rw [hC_eq] at hp1C hp2C
                  obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hp1C
                  obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hp2C
                  have hphi1 : Mhat.phi (subBase Hstar + z₁) = z₁ := by
                    unfold Mhat extendWitness subWitness subPhi; dsimp only
                    rw [ite_eq_right_iff.mpr fun h => absurd h (subBase_add_not_mem z₁), Nat.add_sub_cancel_left]
                  have hphi2 : Mhat.phi (subBase Hstar + z₂) = z₂ := by
                    unfold Mhat extendWitness subWitness subPhi; dsimp only
                    rw [ite_eq_right_iff.mpr fun h => absurd h (subBase_add_not_mem z₂), Nat.add_sub_cancel_left]
                  -- Look at `x ∈ (I.repWalk P).support`: every vertex of `I.repWalk P` lies in `W.frameVerts ℓ`!
                  -- Because `I.repWalk P` starts at `z₁ ∈ W.cell p₁`, ends at `z₂ ∈ W.cell p₂` (`p₁ ≠ p₂`),
                  -- and every step of `I.repWalk P` stays in `W.frameVerts ℓ`, `I.repWalk P` has a vertex in `W.cell p₁`
                  -- adjacent to a vertex in `W.frameVerts ℓ \ W.cell p₁` — contradicting that `M'` has NO edge between distinct `Frame[ℓ]` cells!
                  obtain ⟨ci1, cj1, hfr1, _, hcz1⟩ := hK_lr z₁ hz₁
                  have hz2_not_c1 : z₂ ∉ W.cell ci1 cj1 := fun hcz2 => by
                    have := hK_uniq ci1 cj1 hfr1 z₁ hz₁ z₂ hz₂ hcz1 hcz2; omega
                  -- Find an edge `s(y₁, y₂) ∈ (I.repWalk P).edges` with `y₁ ∈ W.cell ci1 cj1` and `y₂ ∉ W.cell ci1 cj1`!
                  have hall_rep_Fr : ∀ y ∈ (I.repWalk (Mhat.varphi _ _ hp.1 hp.2.2.2.choose)).support, y ∈ W.frameVerts ℓ := by
                    intro y hy
                    have hyP := (I.repWalk_props _).1 y hy
                    rcases I.mem_diskExtVerts_prev_or_frame_or_flap W hℓ1 (hall_D y hyP) with hP | hFr | ⟨F, hF, _, hI, q0, hqP, hqFr⟩
                    · exact absurd hP (hnoP y hyP)
                    · exact hFr
                    · exfalso
                      have hF_sub_U : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ 3) := fun q' hq' =>
                        (I.mem_extRegion_iff _ q').mpr (Or.inr ⟨F, hF, ⟨q0, Finset.mem_inter.mpr
                          ⟨(Finset.mem_inter.mp hqP).1, (W.mem_frameBandVerts_iff ℓ 3 q0).mpr ⟨ℓ, by omega, by omega, hqFr⟩⟩⟩, hq'⟩)
                      have hno_a : Mhat.phi (subBase Hstar + z₁) ∉ I.D.interior F := fun h =>
                        (Finset.mem_sdiff.mp h).2 (hphi1.symm ▸ I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (Finset.mem_filter.mp hz₁).1))
                      have hno_b : Mhat.phi (subBase Hstar + z₂) ∉ I.D.interior F := fun h =>
                        (Finset.mem_sdiff.mp h).2 (hphi2.symm ▸ I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (Finset.mem_filter.mp hz₂).1))
                      have hno_A : ∀ a' ∈ I.A, ∀ q' ∈ F.verts, s(a', q') ∉ (Mhat.varphi _ _ hp.1 hp.2.2.2.choose).edges := fun a' ha' _ _ he =>
                        I.diskExtVerts_disjoint_A W ℓ (Finset.mem_inter.mpr ⟨hall_D a' ((Mhat.varphi _ _ hp.1 hp.2.2.2.choose).fst_mem_support_of_mem_edges he), ha'⟩)
                      exact (I.repWalk_props _).2.2.2.2 F hF (Mhat.varphi_isPath _ _ hp.1 hp.2.2.2.choose) hno_a hno_b hno_A y hy hI
                  -- Every `y ∈ (I.repWalk P).support` lies in `W.cell ci1 cj1` or `W.cell ci2 cj2`; pick the first exit from `W.cell ci1 cj1`!
                  have hex_step : ∃ y₁ y₂, s(y₁, y₂) ∈ (I.repWalk (Mhat.varphi _ _ hp.1 hp.2.2.2.choose)).edges ∧
                      y₁ ∈ W.cell ci1 cj1 ∧ y₂ ∈ W.frameVerts ℓ ∧ y₂ ∉ W.cell ci1 cj1 := by
                    let Q := I.repWalk (Mhat.varphi _ _ hp.1 hp.2.2.2.choose)
                    have hQ_exit : ∀ {s' t' : ℕ} (R : I.repGraph.graph.adj.Walk s' t'),
                        s' ∈ W.cell ci1 cj1 → t' ∉ W.cell ci1 cj1 →
                        (∀ y ∈ R.support, y ∈ W.frameVerts ℓ) →
                        ∃ y₁ y₂, s(y₁, y₂) ∈ R.edges ∧ y₁ ∈ W.cell ci1 cj1 ∧ y₂ ∈ W.frameVerts ℓ ∧ y₂ ∉ W.cell ci1 cj1 := by
                      intro s' t' R
                      induction R with
                      | nil => intro h1 h2 _; exact absurd h1 h2
                      | @cons a' b' c' _ rest ih =>
                        intro ha hc hallR
                        by_cases hb : b' ∈ W.cell ci1 cj1
                        · obtain ⟨y₁, y₂, he, h1, h2, h3⟩ := ih hb hc (fun y hy => hallR y (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hy))
                          exact ⟨y₁, y₂, by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he, h1, h2, h3⟩
                        · exact ⟨a', b', by simp, ha, hallR b' (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support), hb⟩
                    exact hQ_exit Q (hphi1.symm ▸ hcz1) (hphi2.symm ▸ hz2_not_c1) hall_rep_Fr
                  obtain ⟨y₁, y₂, hy_e, hy1c, hy2F, hy2not⟩ := hex_step
                  -- `y₁, y₂` are consecutive vertices of `I.repWalk P` with BOTH in `I.D.G0.verts`, hence consecutive in `M'.varphi u₀ v₀`!
                  obtain ⟨us', vs', hus', has', _, _, _, hPsub', _, _, hPedges', _⟩ :=
                    subWitness_edge_spec Mstar (I.extCutSet_disj_term W M htf3) (I.extCutSet_sub_real W M) hp.1 hp.2.2.2.choose
                  obtain ⟨u₀, v₀, hu0, haH0, _, _, _, hSsub', _, _, hSedges', _⟩ :=
                    subWitness_edge_spec M (I.apexCutSet_disj M) (I.apexCutSet_sub M) hus' has'
                  let wG := M.varphi u₀ v₀ hu0 haH0
                  let wR := (I.repWitness M).varphi u₀ v₀ hu0 haH0
                  have hy_wR : s(y₁, y₂) ∈ wR.edges := by
                    -- `P` is a subpath of `wG` with endpoints `z₁, z₂ ∈ I.D.G0.verts`, so `I.repWalk P` is a subpath of `wR`!
                    have hne12 : Mhat.phi (subBase Hstar + z₁) ≠ Mhat.phi (subBase Hstar + z₂) := fun h => by
                      have := Mhat.phi_inj _ (Hhat.graph.adj_verts _ _ hp.2.2.2.choose).1 _ (Hhat.graph.adj_verts _ _ hp.2.2.2.choose).2 h; omega
                    obtain ⟨i₀, j₀, hij0, hj0, hiff0, hend0⟩ := subpath_interval_in_walk wG (M.varphi_isPath u₀ v₀ hu0 haH0)
                      (Mhat.varphi _ _ hp.1 hp.2.2.2.choose) (Mhat.varphi_isPath _ _ hp.1 hp.2.2.2.choose) hne12
                      (fun z hz => by obtain ⟨k, _, _, _, rfl⟩ := hPsub' z hz; obtain ⟨m, _, _, _, heqm⟩ := hSsub' _ (List.getElem_mem _); exact heqm ▸ List.getElem_mem _)
                      (fun e he => hSedges' e (hPedges' e he))
                    have hz1G0 : z₁ ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (Finset.mem_filter.mp hz₁).1)
                    have hz2G0 : z₂ ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (Finset.mem_filter.mp hz₂).1)
                    have hi0G0 : wG.support[i₀]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts := by
                      rcases hend0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
                      · exact hphi1.symm ▸ hz1G0
                      · exact hphi2.symm ▸ hz2G0
                    have hj0G0 : wG.support[j₀]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts := by
                      rcases hend0 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
                      · exact hphi2.symm ▸ hz2G0
                      · exact hphi1.symm ▸ hz1G0
                    have hy1G0 : y₁ ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hy1c)
                    have hy2G0 : y₂ ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ hy2F)
                    have hy1P : y₁ ∈ (Mhat.varphi _ _ hp.1 hp.2.2.2.choose).support := (I.repWalk_props _).1 y₁ ((I.repWalk _).fst_mem_support_of_mem_edges hy_e)
                    have hy2P : y₂ ∈ (Mhat.varphi _ _ hp.1 hp.2.2.2.choose).support := (I.repWalk_props _).1 y₂ ((I.repWalk _).snd_mem_support_of_mem_edges hy_e)
                    obtain ⟨ky1, hky1, hk1a, hk1b, heqky1⟩ := (hiff0 y₁).mp hy1P
                    obtain ⟨ky2, hky2, hk2a, hk2b, heqky2⟩ := (hiff0 y₂).mp hy2P
                    obtain ⟨ry1, hry1, heqry1⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).2.1 y₁ (heqky1 ▸ List.getElem_mem _) hy1G0)
                    obtain ⟨ry2, hry2, heqry2⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).2.1 y₂ (heqky2 ▸ List.getElem_mem _) hy2G0)
                    have hlenR' := SimpleGraph.Walk.length_support wR
                    have hlenR_eq : (I.repWalk wG).support.length = wR.length + 1 := hlenR'
                    have hlenR_len : (I.repWalk wG).length = wR.length := rfl
                    have hry1_le : ry1 ≤ wR.length := by omega
                    have hry2_le : ry2 ≤ wR.length := by omega
                    have hdiff1 : ry2 = ry1 + 1 ∨ ry1 = ry2 + 1 := by
                      have hne12_y : y₁ ≠ y₂ := fun h => hy2not (h ▸ hy1c)
                      have hry_ne : ry1 ≠ ry2 := fun h => hne12_y (heqry1.symm.trans ((by congr 1 : wR.support[ry1]'hry1 = wR.support[ry2]'hry2).trans heqry2))
                      have hnoG0_bt : ∀ m (hm : m ≤ wG.length),
                          ((ky1 < m ∧ m < ky2) ∨ (ky2 < m ∧ m < ky1)) → wG.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.D.G0.verts := by
                        intro m hm hbt hmG0
                        let P0 := Mhat.varphi _ _ hp.1 hp.2.2.2.choose
                        have hP0_path := Mhat.varphi_isPath _ _ hp.1 hp.2.2.2.choose
                        have hwmP : wG.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ P0.support :=
                          (hiff0 _).mpr ⟨m, hm, by omega, by omega, rfl⟩
                        obtain ⟨py1, hpy1, heqpy1⟩ := List.mem_iff_getElem.mp hy1P
                        obtain ⟨py2, hpy2, heqpy2⟩ := List.mem_iff_getElem.mp hy2P
                        obtain ⟨pm, hpm, heqpm⟩ := List.mem_iff_getElem.mp hwmP
                        obtain ⟨rpy1, hrpy1, heqrpy1⟩ := List.mem_iff_getElem.mp ((I.repWalk_props P0).2.1 y₁ hy1P hy1G0)
                        obtain ⟨rpy2, hrpy2, heqrpy2⟩ := List.mem_iff_getElem.mp ((I.repWalk_props P0).2.1 y₂ hy2P hy2G0)
                        obtain ⟨rpm, hrpm, heqrpm⟩ := List.mem_iff_getElem.mp ((I.repWalk_props P0).2.1 _ hwmP hmG0)
                        have hrpy_adj : rpy2 = rpy1 + 1 ∨ rpy1 = rpy2 + 1 := by
                          obtain ⟨e_i, he_i, he_eq⟩ := List.mem_iff_getElem.mp hy_e
                          have hei_lt : e_i < (I.repWalk P0).length := by rwa [SimpleGraph.Walk.length_edges] at he_i
                          have hge : (I.repWalk P0).edges[e_i]'he_i =
                              s((I.repWalk P0).support[e_i]'(by rw [SimpleGraph.Walk.length_support]; omega),
                                (I.repWalk P0).support[e_i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
                            walk_edges_getElem_eq (I.repWalk P0) hei_lt
                          rw [hge] at he_eq
                          have hnd := ((I.repWalk_props P0).2.2.1 hP0_path).support_nodup
                          rcases Sym2.eq_iff.mp he_eq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
                          · have := (List.Nodup.getElem_inj_iff hnd).mp (heqrpy1.trans h1)
                            have := (List.Nodup.getElem_inj_iff hnd).mp (heqrpy2.trans h2); omega
                          · have := (List.Nodup.getElem_inj_iff hnd).mp (heqrpy1.trans h1)
                            have := (List.Nodup.getElem_inj_iff hnd).mp (heqrpy2.trans h2); omega
                        have hlenP0 := SimpleGraph.Walk.length_support P0
                        have hpy1' : py1 < P0.support.length := hpy1
                        have hpy2' : py2 < P0.support.length := hpy2
                        have hpy1_le : py1 ≤ P0.length := by omega
                        have hpy2_le : py2 ≤ P0.length := by omega
                        have hpm_le : pm ≤ P0.length := by omega
                        have hpm_bt : (py1 < pm ∧ pm < py2) ∨ (py2 < pm ∧ pm < py1) := by
                          have hstepP0 : ∀ (t : ℕ) (ht : t < P0.length) (k1 k2 : ℕ) (hk1 : k1 ≤ wG.length) (hk2 : k2 ≤ wG.length),
                              wG.support[k1]'(by rw [SimpleGraph.Walk.length_support]; omega) = P0.support[t]'(by omega) →
                              wG.support[k2]'(by rw [SimpleGraph.Walk.length_support]; omega) = P0.support[t + 1]'(by omega) →
                              k2 = k1 + 1 ∨ k1 = k2 + 1 := by
                            intro t ht k1 k2 hk1 hk2 h1 h2
                            have he_t : s(P0.support[t]'(by omega), P0.support[t + 1]'(by omega)) ∈ wG.edges :=
                              hSedges' _ (hPedges' _ (walk_step_mem_edges P0 ht))
                            obtain ⟨ej, hej, heje⟩ := List.mem_iff_getElem.mp he_t
                            have hej_lt : ej < wG.length := by rwa [SimpleGraph.Walk.length_edges] at hej
                            have hge : wG.edges[ej]'hej = s(wG.support[ej]'(by rw [SimpleGraph.Walk.length_support]; omega),
                                wG.support[ej + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
                              walk_edges_getElem_eq wG hej_lt
                            rw [hge] at heje
                            have hndG := (M.varphi_isPath u₀ v₀ hu0 haH0).support_nodup
                            rcases Sym2.eq_iff.mp heje.symm with ⟨hA, hB⟩ | ⟨hA, hB⟩
                            · have := (List.Nodup.getElem_inj_iff hndG).mp (h1.trans hA)
                              have := (List.Nodup.getElem_inj_iff hndG).mp (h2.trans hB); omega
                            · have := (List.Nodup.getElem_inj_iff hndG).mp (h1.trans hA)
                              have := (List.Nodup.getElem_inj_iff hndG).mp (h2.trans hB); omega
                          have hivt : ∀ (d lo hi : ℕ) (_ : hi - lo = d) (_ : lo ≤ hi) (_ : hi ≤ P0.length)
                              (klo khi : ℕ) (_ : klo ≤ wG.length) (_ : khi ≤ wG.length),
                              wG.support[klo]'(by rw [SimpleGraph.Walk.length_support]; omega) = P0.support[lo]'(by omega) →
                              wG.support[khi]'(by rw [SimpleGraph.Walk.length_support]; omega) = P0.support[hi]'(by omega) →
                              ((klo < m ∧ m < khi) ∨ (khi < m ∧ m < klo)) →
                              ∃ (t : ℕ) (_ : lo < t) (_ : t < hi), P0.support[t]'(by omega) = wG.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
                            intro d
                            induction d with
                            | zero =>
                              intro lo hi hd hlo hhi klo khi hklo hkhi h1 h2 hbt'
                              have heql : lo = hi := by omega
                              subst heql
                              have := (List.Nodup.getElem_inj_iff (M.varphi_isPath u₀ v₀ hu0 haH0).support_nodup).mp (h1.trans h2.symm); omega
                            | succ d' ihd =>
                              intro lo hi hd hlo hhi klo khi hklo hkhi h1 h2 hbt'
                              obtain ⟨k_nxt, hk_nxt, _, _, hknxt_eq⟩ := (hiff0 _).mp (List.getElem_mem (show lo + 1 < P0.support.length by omega))
                              have hst := hstepP0 lo (by omega) klo k_nxt hklo hk_nxt h1 hknxt_eq
                              by_cases hm_nxt : k_nxt = m
                              · refine ⟨lo + 1, by omega, ?_, by rw [← hknxt_eq]; congr 1⟩
                                by_contra hge; have heql : lo + 1 = hi := by omega
                                have := (List.Nodup.getElem_inj_iff (M.varphi_isPath u₀ v₀ hu0 haH0).support_nodup).mp
                                  (hknxt_eq.trans ((by congr 1 : P0.support[lo + 1]'(by omega) = P0.support[hi]'(by omega)).trans h2.symm))
                                omega
                              · obtain ⟨t, ht1, ht2, hteq⟩ := ihd (lo + 1) hi (by omega) (by omega) hhi k_nxt khi hk_nxt hkhi hknxt_eq h2 (by omega)
                                exact ⟨t, by omega, ht2, hteq⟩
                          rcases lt_or_gt_of_ne (fun h : py1 = py2 => hne12_y (heqpy1.symm.trans ((by congr 1 : P0.support[py1]'hpy1 = P0.support[py2]'hpy2).trans heqpy2))) with hltp | hgtp
                          · obtain ⟨t, ht1, ht2, hteq⟩ := hivt (py2 - py1) py1 py2 rfl (by omega) hpy2_le ky1 ky2 hky1 hky2 (heqky1.trans heqpy1.symm) (heqky2.trans heqpy2.symm) hbt
                            have hteq' := (List.Nodup.getElem_inj_iff hP0_path.support_nodup).mp (hteq.trans heqpm.symm)
                            exact Or.inl ⟨by omega, by omega⟩
                          · obtain ⟨t, ht1, ht2, hteq⟩ := hivt (py1 - py2) py2 py1 rfl (by omega) hpy1_le ky2 ky1 hky2 hky1 (heqky2.trans heqpy2.symm) (heqky1.trans heqpy1.symm) hbt.symm
                            have hteq' := (List.Nodup.getElem_inj_iff hP0_path.support_nodup).mp (hteq.trans heqpm.symm)
                            exact Or.inr ⟨by omega, by omega⟩
                        have hlenRP0 := SimpleGraph.Walk.length_support (I.repWalk P0)
                        have hrpy1_le : rpy1 ≤ (I.repWalk P0).length := by omega
                        have hrpy2_le : rpy2 ≤ (I.repWalk P0).length := by omega
                        have hrpm_le : rpm ≤ (I.repWalk P0).length := by omega
                        rcases hpm_bt with ⟨h1, h2⟩ | ⟨h1, h2⟩
                        · have ho1 := I.repWalk_G0_order_s P0 hP0_path h1 hpm_le (heqpy1.symm ▸ hy1G0) (heqpm.symm ▸ hmG0) hrpy1_le hrpm_le (heqrpy1.trans heqpy1.symm) (heqrpm.trans heqpm.symm)
                          have ho2 := I.repWalk_G0_order_s P0 hP0_path h2 hpy2_le (heqpm.symm ▸ hmG0) (heqpy2.symm ▸ hy2G0) hrpm_le hrpy2_le (heqrpm.trans heqpm.symm) (heqrpy2.trans heqpy2.symm)
                          omega
                        · have ho1 := I.repWalk_G0_order_s P0 hP0_path h1 hpm_le (heqpy2.symm ▸ hy2G0) (heqpm.symm ▸ hmG0) hrpy2_le hrpm_le (heqrpy2.trans heqpy2.symm) (heqrpm.trans heqpm.symm)
                          have ho2 := I.repWalk_G0_order_s P0 hP0_path h2 hpy1_le (heqpm.symm ▸ hmG0) (heqpy1.symm ▸ hy1G0) hrpm_le hrpy1_le (heqrpm.trans heqpm.symm) (heqrpy1.trans heqpy1.symm)
                          omega
                      by_contra hnot1
                      rcases lt_or_gt_of_ne hry_ne with hlt_r | hgt_r
                      · set zm := wR.support[ry1 + 1]'(by omega)
                        have he_zm : s(y₁, zm) ∈ wR.edges := by
                          have hstep := walk_step_mem_edges wR (i := ry1) (by omega)
                          have h1' : wR.support[ry1]'(by omega) = y₁ := heqry1
                          have h2' : wR.support[ry1 + 1]'(by omega) = zm := rfl
                          rw [h1', h2'] at hstep; exact hstep
                        have hpl := (I.observation_11_1 W ℓ 3 htf3).2.2.2 y₁ zm ⟨(u₀, v₀), ⟨hu0, haH0⟩, he_zm⟩
                          (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 y₁).mpr ⟨ℓ, by omega, by omega, (W.mem_frameVerts_iff ℓ y₁).mpr ⟨ci1, cj1, hfr1, hy1c⟩⟩))
                        have hzmG0 : zm ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ (I.D.plane.toFinSimpleGraph.adj_verts y₁ zm hpl).2
                        obtain ⟨km, hkm, heqkm⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).1 zm (List.getElem_mem _))
                        have hkm_gt : ky1 < km := by
                          by_contra hle; rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with heq | hlt'
                          · have : zm = y₁ := heqkm.symm.trans ((by congr 1 : wG.support[km]'hkm = wG.support[ky1]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans heqky1)
                            have := (List.Nodup.getElem_inj_iff ((I.repWalk_props wG).2.2.1 (M.varphi_isPath u₀ v₀ hu0 haH0)).support_nodup).mp (this.trans heqry1.symm); omega
                          · have := I.repWalk_G0_order_s wG (M.varphi_isPath u₀ v₀ hu0 haH0) hlt' hky1 (heqkm.symm ▸ hzmG0) (heqky1.symm ▸ hy1G0) (by omega) hry1_le heqkm.symm (heqry1.trans heqky1.symm); omega
                        have hkm_lt : km < ky2 := by
                          by_contra hge; rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt'
                          · have : zm = y₂ := heqkm.symm.trans ((by congr 1; exact heq.symm : wG.support[km]'hkm = wG.support[ky2]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans heqky2)
                            have := (List.Nodup.getElem_inj_iff ((I.repWalk_props wG).2.2.1 (M.varphi_isPath u₀ v₀ hu0 haH0)).support_nodup).mp (this.trans heqry2.symm); omega
                          · have := I.repWalk_G0_order_s wG (M.varphi_isPath u₀ v₀ hu0 haH0) hgt' (by rw [SimpleGraph.Walk.length_support] at hkm; omega) (heqky2.symm ▸ hy2G0) (heqkm.symm ▸ hzmG0) hry2_le (by omega) (heqry2.trans heqky2.symm) heqkm.symm; omega
                        exact hnoG0_bt km (by rw [SimpleGraph.Walk.length_support] at hkm; omega) (Or.inl ⟨hkm_gt, hkm_lt⟩) (heqkm.symm ▸ hzmG0)
                      · set zm := wR.support[ry1 - 1]'(by omega)
                        have he_zm : s(y₁, zm) ∈ wR.edges := by
                          have hstep := walk_step_mem_edges wR (i := ry1 - 1) (by omega)
                          have h1' : wR.support[ry1 - 1]'(by omega) = zm := rfl
                          have h2' : wR.support[ry1 - 1 + 1]'(by omega) = y₁ :=
                            (by congr 1; omega : wR.support[ry1 - 1 + 1]'_ = wR.support[ry1]'hry1).trans heqry1
                          rw [h1', h2'] at hstep; rwa [Sym2.eq_swap]
                        have hpl := (I.observation_11_1 W ℓ 3 htf3).2.2.2 y₁ zm ⟨(u₀, v₀), ⟨hu0, haH0⟩, he_zm⟩
                          (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 y₁).mpr ⟨ℓ, by omega, by omega, (W.mem_frameVerts_iff ℓ y₁).mpr ⟨ci1, cj1, hfr1, hy1c⟩⟩))
                        have hzmG0 : zm ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ (I.D.plane.toFinSimpleGraph.adj_verts y₁ zm hpl).2
                        obtain ⟨km, hkm, heqkm⟩ := List.mem_iff_getElem.mp ((I.repWalk_props wG).1 zm (List.getElem_mem _))
                        have hkm_lt : km < ky1 := by
                          by_contra hge; rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt'
                          · have : zm = y₁ := heqkm.symm.trans ((by congr 1; exact heq.symm : wG.support[km]'hkm = wG.support[ky1]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans heqky1)
                            have := (List.Nodup.getElem_inj_iff ((I.repWalk_props wG).2.2.1 (M.varphi_isPath u₀ v₀ hu0 haH0)).support_nodup).mp (this.trans heqry1.symm); omega
                          · have := I.repWalk_G0_order_s wG (M.varphi_isPath u₀ v₀ hu0 haH0) hgt' (by rw [SimpleGraph.Walk.length_support] at hkm; omega) (heqky1.symm ▸ hy1G0) (heqkm.symm ▸ hzmG0) hry1_le (by omega) (heqry1.trans heqky1.symm) heqkm.symm; omega
                        have hkm_gt : ky2 < km := by
                          by_contra hle; rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with heq | hlt'
                          · have : zm = y₂ := heqkm.symm.trans ((by congr 1 : wG.support[km]'hkm = wG.support[ky2]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans heqky2)
                            have := (List.Nodup.getElem_inj_iff ((I.repWalk_props wG).2.2.1 (M.varphi_isPath u₀ v₀ hu0 haH0)).support_nodup).mp (this.trans heqry2.symm); omega
                          · have := I.repWalk_G0_order_s wG (M.varphi_isPath u₀ v₀ hu0 haH0) hlt' hky2 (heqkm.symm ▸ hzmG0) (heqky2.symm ▸ hy2G0) (by omega) hry2_le heqkm.symm (heqry2.trans heqky2.symm); omega
                        exact hnoG0_bt km (by rw [SimpleGraph.Walk.length_support] at hkm; omega) (Or.inr ⟨hkm_gt, hkm_lt⟩) (heqkm.symm ▸ hzmG0)
                    rcases hdiff1 with h_eq | h_eq
                    · have hstep := walk_step_mem_edges wR (i := ry1) (by omega)
                      have h1' : wR.support[ry1]'(by omega) = y₁ := heqry1
                      have h2' : wR.support[ry1 + 1]'(by omega) = y₂ := (by congr 1; omega : wR.support[ry1 + 1]'_ = wR.support[ry2]'hry2).trans heqry2
                      rw [h1', h2'] at hstep; exact hstep
                    · have hstep := walk_step_mem_edges wR (i := ry2) (by omega)
                      have h1' : wR.support[ry2]'(by omega) = y₂ := heqry2
                      have h2' : wR.support[ry2 + 1]'(by omega) = y₁ := (by congr 1; omega : wR.support[ry2 + 1]'_ = wR.support[ry1]'hry1).trans heqry1
                      rw [h1', h2'] at hstep; rwa [Sym2.eq_swap]
                  -- Now `s(y₁, y₂) ∈ wR.edges` with `y₁ ∈ W.cell ci1 cj1`, `y₂ ∈ W.frameVerts ℓ \ W.cell ci1 cj1`!
                  -- Contradicts Condition 4 of `IsWitnessUntangled` (`hseg_cov`)!
                  obtain ⟨m, hm, hme⟩ := List.mem_iff_getElem.mp hy_wR
                  have hm_lt : m < wR.length := by rwa [SimpleGraph.Walk.length_edges] at hm
                  have hlenR' := SimpleGraph.Walk.length_support wR
                  have hge : wR.edges[m]'hm = s(wR.support[m]'(by omega), wR.support[m + 1]'(by omega)) :=
                    walk_edges_getElem_eq wR hm_lt
                  rw [hge] at hme
                  have hjump : ∀ (idx₁ idx₂ : ℕ) (h1 : idx₁ ≤ wR.length) (h2 : idx₂ ≤ wR.length),
                      (idx₂ = idx₁ + 1 ∨ idx₁ = idx₂ + 1) →
                      wR.support[idx₁]'(by omega) ∈ W.cell ci1 cj1 →
                      wR.support[idx₂]'(by omega) ∈ W.frameVerts ℓ →
                      wR.support[idx₂]'(by omega) ∈ W.cell ci1 cj1 := by
                    intro idx₁ idx₂ h1 h2 hdiff h1c h2F
                    have h1F : wR.support[idx₁]'(by omega) ∈ W.frameVerts ℓ := (W.mem_frameVerts_iff ℓ _).mpr ⟨ci1, cj1, hfr1, h1c⟩
                    have h2_notP : wR.support[idx₂]'(by omega) ∉ I.diskExtVerts W (ℓ - 1) := fun hP => by
                      have hG0 : wR.support[idx₂]'(by omega) ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ h2F)
                      rcases (W.mem_diskVerts_iff (ℓ - 1) _).mp ((I.mem_diskExtVerts_of_mem_G0 W hG0).mp hP) with ⟨t, ht, hfrt⟩
                      exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfrt h2F
                    have h2_inD : wR.support[idx₂]'(by omega) ∈ I.diskExtVerts W ℓ :=
                      (I.mem_diskExtVerts_iff W ℓ _).mpr (Or.inl ((W.mem_diskVerts_iff ℓ _).mpr ⟨ℓ, le_rfl, h2F⟩))
                    obtain ⟨a₁, b₁, ha1, hb1, hseg1⟩ := hseg_cov u₀ v₀ hu0 haH0 idx₁ h1 h1F
                    have hget_r : ∀ {m₁ m₂ : ℕ} (h1' : m₁ < wR.support.length) (h2' : m₂ < wR.support.length),
                        m₁ = m₂ → wR.support[m₁]'h1' = wR.support[m₂]'h2' := by rintro _ _ _ _ rfl; rfl
                    rcases hseg1 with ⟨_, _, _, hb1L, ⟨pu, pv, hpu, hpv, _, a', b', haa', ha'b', hb'b, hc1, hc2, hc3⟩, ha_out, hb_out⟩ |
                                      ⟨_, _, _, hb1L, ⟨_, ha_out, pu, hpu, a', haa', ha'b, hc1, hc2⟩ | ⟨_, hb_out, pv, hpv, b', hab', hb'b, hc1, hc2⟩⟩
                    · have hb1L' : b₁ ≤ wR.length := hb1L
                      by_cases hia : idx₁ ≤ a'
                      · have hpeq : (ci1, cj1) = pu := by by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) h1c (hc1 idx₁ h1 ha1 hia)
                        rcases Prod.mk.inj hpeq with ⟨hpi, hpj⟩; rw [hpi, hpj]
                        by_cases h2in : a₁ ≤ idx₂ ∧ idx₂ ≤ a'
                        · exact hc1 idx₂ h2 h2in.1 h2in.2
                        · exfalso; rcases hdiff with h_eq | h_eq
                          · exact h2_notP (hc2 idx₂ h2 (by omega) (by omega))
                          · rcases ha_out with ⟨_, hout⟩; exact hout (hget_r (m₁ := idx₂) (m₂ := a₁ - 1) (by omega) (by omega) (by omega) ▸ h2_inD)
                      · by_cases hib : b' ≤ idx₁
                        · have hpeq : (ci1, cj1) = pv := by by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) h1c (hc3 idx₁ h1 hib hb1)
                          rcases Prod.mk.inj hpeq with ⟨hpi, hpj⟩; rw [hpi, hpj]
                          by_cases h2in : b' ≤ idx₂ ∧ idx₂ ≤ b₁
                          · exact hc3 idx₂ h2 h2in.1 h2in.2
                          · exfalso; rcases hdiff with h_eq | h_eq
                            · rcases hb_out with ⟨_, hout⟩; exact hout (hget_r (m₁ := idx₂) (m₂ := b₁ + 1) (by omega) (by omega) (by omega) ▸ h2_inD)
                            · exact h2_notP (hc2 idx₂ h2 (by omega) (by omega))
                        · exfalso; have hG0 : wR.support[idx₁]'(by omega) ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ h1F)
                          rcases (W.mem_diskVerts_iff (ℓ - 1) _).mp ((I.mem_diskExtVerts_of_mem_G0 W hG0).mp (hc2 idx₁ h1 (by omega) (by omega))) with ⟨t, ht, hfrt⟩
                          exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfrt h1F
                    · have hb1L' : b₁ ≤ wR.length := hb1L
                      by_cases hia : idx₁ ≤ a'
                      · have hpeq : (ci1, cj1) = pu := by by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) h1c (hc1 idx₁ h1 ha1 hia)
                        rcases Prod.mk.inj hpeq with ⟨hpi, hpj⟩; rw [hpi, hpj]
                        by_cases h2in : a₁ ≤ idx₂ ∧ idx₂ ≤ a'
                        · exact hc1 idx₂ h2 h2in.1 h2in.2
                        · exfalso; rcases hdiff with h_eq | h_eq
                          · exact h2_notP (hc2 idx₂ h2 (by omega) (by omega))
                          · rcases ha_out with ⟨_, hout⟩; exact hout (hget_r (m₁ := idx₂) (m₂ := a₁ - 1) (by omega) (by omega) (by omega) ▸ h2_inD)
                      · exfalso; have hG0 : wR.support[idx₁]'(by omega) ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ h1F)
                        rcases (W.mem_diskVerts_iff (ℓ - 1) _).mp ((I.mem_diskExtVerts_of_mem_G0 W hG0).mp (hc2 idx₁ h1 (by omega) hb1)) with ⟨t, ht, hfrt⟩
                        exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfrt h1F
                    · have hb1L' : b₁ ≤ wR.length := hb1L
                      by_cases hib : b' ≤ idx₁
                      · have hpeq : (ci1, cj1) = pv := by by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) h1c (hc2 idx₁ h1 hib hb1)
                        rcases Prod.mk.inj hpeq with ⟨hpi, hpj⟩; rw [hpi, hpj]
                        by_cases h2in : b' ≤ idx₂ ∧ idx₂ ≤ b₁
                        · exact hc2 idx₂ h2 h2in.1 h2in.2
                        · exfalso; rcases hdiff with h_eq | h_eq
                          · rcases hb_out with ⟨_, hout⟩; exact hout (hget_r (m₁ := idx₂) (m₂ := b₁ + 1) (by omega) (by omega) (by omega) ▸ h2_inD)
                          · exact h2_notP (hc1 idx₂ h2 (by omega) (by omega))
                      · exfalso; have hG0 : wR.support[idx₁]'(by omega) ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ h1F)
                        rcases (W.mem_diskVerts_iff (ℓ - 1) _).mp ((I.mem_diskExtVerts_of_mem_G0 W hG0).mp (hc1 idx₁ h1 ha1 (by omega))) with ⟨t, ht, hfrt⟩
                        exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t ≠ ℓ by omega)) hfrt h1F
                  rcases Sym2.eq_iff.mp hme.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact hy2not (h2 ▸ hjump m (m + 1) (by omega) (by omega) (Or.inl rfl) (h1.symm ▸ hy1c) (h2.symm ▸ hy2F))
                  · exact hy2not (h2 ▸ hjump (m + 1) m (by omega) (by omega) (Or.inr rfl) (h1.symm ▸ hy1c) (h2.symm ▸ hy2F))
      · simp at hxp
  have hnew_in_lr : ∀ v ∈ H'.graph.verts \ Hstar.graph.verts,
      ∃ i j : Fin (2 * q), Workspace.inFrame q ℓ i j ∧
        (Workspace.frameSide q ℓ i j = .left ∨ Workspace.frameSide q ℓ i j = .right) ∧
        M_phys.phi v ∈ W.cell i j := by
    intro v hv; rw [hC_eq] at hv; obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hv
    have hphi : M_phys.phi (subBase Hstar + z) = z := by
      unfold M_phys Mhat extendWitness subWitness subPhi; dsimp only
      rw [ite_eq_right_iff.mpr fun h => absurd h (subBase_add_not_mem z), Nat.add_sub_cancel_left]
    rw [hphi]; exact hK_lr z hzK
  have hnoose_uniq : ∀ i j : Fin (2 * q), Workspace.inFrame q ℓ i j →
      ∀ v₁ ∈ H'.graph.verts, ∀ v₂ ∈ H'.graph.verts,
        M_phys.phi v₁ ∈ W.cell i j → M_phys.phi v₂ ∈ W.cell i j → v₁ = v₂ := by
    intro ci cj hfr v₁ hv₁ v₂ hv₂ hc₁ hc₂
    have hnotS : ∀ v ∈ H'.graph.verts, M_phys.phi v ∈ W.cell ci cj → v ∉ Hstar.graph.verts := fun v hv hc hvS => by
      have hphi := (hT_prev v (Finset.mem_inter.mpr ⟨hv, hvS⟩)).1
      exact htf_star.1 _ (Finset.mem_image.mpr ⟨v, hvS, rfl⟩)
        ((I.mem_extRegion_iff _ _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr
          ⟨ℓ, by omega, by omega, (W.mem_frameVerts_iff ℓ _).mpr ⟨ci, cj, hfr, hphi ▸ hc⟩⟩)))
    have h1C : v₁ ∈ H'.graph.verts \ Hstar.graph.verts := Finset.mem_sdiff.mpr ⟨hv₁, hnotS v₁ hv₁ hc₁⟩
    have h2C : v₂ ∈ H'.graph.verts \ Hstar.graph.verts := Finset.mem_sdiff.mpr ⟨hv₂, hnotS v₂ hv₂ hc₂⟩
    rw [hC_eq] at h1C h2C
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp h1C
    obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp h2C
    have hphi1 : M_phys.phi (subBase Hstar + z₁) = z₁ := by
      unfold M_phys Mhat extendWitness subWitness subPhi; dsimp only
      rw [ite_eq_right_iff.mpr fun h => absurd h (subBase_add_not_mem z₁), Nat.add_sub_cancel_left]
    have hphi2 : M_phys.phi (subBase Hstar + z₂) = z₂ := by
      unfold M_phys Mhat extendWitness subWitness subPhi; dsimp only
      rw [ite_eq_right_iff.mpr fun h => absurd h (subBase_add_not_mem z₂), Nat.add_sub_cancel_left]
    rw [hK_uniq ci cj hfr z₁ hz₁ z₂ hz₂ (hphi1 ▸ hc₁) (hphi2 ▸ hc₂)]
  have hout_sub : ∀ v ∈ (H'.graph.verts ∩ Hstar.graph.verts) \ H'.roots,
      ∀ a ∈ I.restrictOut M v, a ∈ I.A ∧ I.G.graph.adj.Adj a (M_phys.phi v) := by
    intro v hv a ha
    have hvT := (Finset.mem_sdiff.mp hv).1
    have hphi : M_phys.phi v = Mstar.phi v := (hT_prev v hvT).1
    rcases Finset.mem_filter.mp ha with ⟨haA, hadj⟩
    exact ⟨haA, hphi.symm ▸ M.realization_le.2 hadj⟩
  exact ⟨{ H := Hstar
           H' := H'
           H_size := I.apexGraph_size_le M hH
           TP_size := hTP_size
           H'_sd := hsd
           M_phys := M_phys
           out := I.restrictOut M
           rep_in_prev := hrep_in_prev
           new_in_lr := hnew_in_lr
           noose_uniq := hnoose_uniq
           out_sub := hout_sub }, rfl, rfl, rfl, fun _ _ => rfl⟩

end FlpszInstance

end MinorDecomp
