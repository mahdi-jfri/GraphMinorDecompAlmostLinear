/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.WallOfGrid
public import MinorDecomp.Flpsz.Workspace
public import MinorDecomp.Society.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Public Grid and `B`-Free Workspace Block (the apex-or-folio step of Lemma 14.1)

This file constructs the public grid and `B`-free workspace block used in our formalization of
**Lemma 14.1** (Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in
Almost-Linear Time* (version of November 27, 2026).

Margin width: because our `Workspace Γ (2 * q)` uses a 2-cell
ambient collar (`(2q + 4) × (2q + 4)` `GridPartition`), we build an `8(q + 2) × 8(q + 2)` public
grid in `D` and divide its middle `6(q + 2) × 6(q + 2)` region into nine `(2q + 4) × (2q + 4)`
blocks; planarity of `S` (via `PlaneGraph.not_both_inStrictInner_of_alternating` and
`not_both_inStrictOuter_of_alternating`) guarantees that at least one block is completely disjoint
from `B`.

## Main results
* `PublicGridData`: packages `Z`, `ED`, `Marks`, `D`, `B`, the `N × N` partition `Part` of `D`,
  and the `(2q + 4) × (2q + 4)` `B`-free block offset `(r₀, c₀)` in the middle `6(q + 2)` square.
* `exists_publicGrid_and_Bfree_block`: constructs `PublicGridData` from any flat wall
  `W : Wall G_clean (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16)` (`1 ≤ q`).
-/

namespace MinorDecomp

/-! ## Section 1: Wall walk lifting, concentric cycles, 4-corner corridors, and cycle crossing -/

/-- Lift a single `elemWallAdj h r` edge `(u, v)` in `W : Wall G h r` to a walk in `W.compassGraph`
staying inside `(W.subdiv.edgePath s(u, v)).verts`. -/
private lemma wall_edge_to_compassWalk {G : Graph} {h r : ℕ} (W : Wall G h r)
    {u v : ℕ} (hu : u ∈ elemWallVerts h r) (hv : v ∈ elemWallVerts h r)
    (hadj : (elemWallAdj h r).Adj u v) :
    ∃ w : W.compassGraph.adj.Walk (W.subdiv.vertMap u) (W.subdiv.vertMap v),
      ∀ x ∈ w.support, x ∈ (W.subdiv.edgePath s(u, v)).verts := by
  have hval := W.subdiv.edgePath_valid u hu v hv hadj
  wr_set P := W.subdiv.edgePath s(u, v)
  have hP_comp : ∀ x ∈ P.verts, x ∈ W.compassVerts := fun x hx =>
    W.verts_subset_compassVerts (Or.inr ⟨u, hu, v, hv, hadj, hx⟩)
  have hstep : ∀ (k : ℕ) (hk : k + 1 < P.verts.length),
      W.compassGraph.adj.Adj (P.verts[k]'(by wr_omega)) (P.verts[k + 1]'hk) := by
    intro k hk
    have hk' : k < P.edges.length := by have := hval.1.2.2.1; wr_omega
    obtain ⟨hm, _, hj⟩ := hval.1.2.2.2.2 ⟨k, hk'⟩
    dsimp only at hj
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hk] at hj
    have hne : P.verts[k]'(by wr_omega) ≠ P.verts[k + 1]'hk := fun h => by
      have := (List.Nodup.getElem_inj_iff hval.1.2.1).mp h; wr_omega
    have he_mem : G.edge ⟨P.edges[k]'hk', hm⟩ ∈ W.compassGraph.edges := by
      rw [W.compassGraph_edge_mem_iff]
      refine ⟨⟨P.edges[k]'hk', hm⟩, rfl, ?_, ?_⟩
      · rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.symm ▸ hP_comp _ (List.getElem_mem (by wr_omega))
        · exact h1.symm ▸ hP_comp _ (List.getElem_mem hk)
      · rcases hj with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.symm ▸ hP_comp _ (List.getElem_mem hk)
        · exact h2.symm ▸ hP_comp _ (List.getElem_mem (by wr_omega))
    exact ⟨hne, G.edge ⟨P.edges[k]'hk', hm⟩, he_mem, hj⟩
  have hwalk_idx : ∀ (k : ℕ) (hk : k < P.verts.length),
      ∃ w : W.compassGraph.adj.Walk (P.verts[0]'(List.length_pos_of_ne_nil hval.1.1)) (P.verts[k]'hk),
        ∀ x ∈ w.support, x ∈ P.verts := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨SimpleGraph.Walk.nil, fun x hx => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ List.getElem_mem _⟩
    | succ k ih =>
      intro hk
      obtain ⟨w, hw⟩ := ih (by wr_omega)
      refine ⟨w.append (SimpleGraph.Walk.cons (hstep k hk) SimpleGraph.Walk.nil), fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact hw x h1
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_singleton] at h2
        exact h2 ▸ List.getElem_mem hk
  have h0_eq : P.verts[0]'(List.length_pos_of_ne_nil hval.1.1) = P.first := by
    have h0 : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
      cases l with | nil => simp at hl | cons _ _ => rfl
    exact h0 P.verts _
  have hlen_pos : 0 < P.verts.length := List.length_pos_of_ne_nil hval.1.1
  have hlast_eq : P.verts[P.verts.length - 1]'(by wr_omega) = P.last := by
    have hne := hval.1.1
    have hgl : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
      induction l with | nil => exact absurd rfl hl | cons c cs ih =>
        cases cs with | nil => rfl | cons d ds => exact ih (by simp)
    rw [← List.getLast_eq_getElem hne, hgl _ hne]; rfl
  obtain ⟨w, hw⟩ := hwalk_idx (P.verts.length - 1) (by wr_omega)
  rcases hval.2 with ⟨hf, hl⟩ | ⟨hf, hl⟩
  · have h1 : P.verts[0]'hlen_pos = W.subdiv.vertMap u := h0_eq.trans hf
    have h2 : P.verts[P.verts.length - 1]'(by wr_omega) = W.subdiv.vertMap v :=
      hlast_eq.trans hl
    exact ⟨w.copy h1 h2, fun x hx => hw x (by simpa [SimpleGraph.Walk.support_copy] using hx)⟩
  · have h1 : P.verts[0]'hlen_pos = W.subdiv.vertMap v := h0_eq.trans hf
    have h2 : P.verts[P.verts.length - 1]'(by wr_omega) = W.subdiv.vertMap u :=
      hlast_eq.trans hl
    exact ⟨(w.copy h1 h2).reverse, fun x hx => by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at hx
      exact hw x hx⟩

/-- Lift a walk in `elemWallAdj h r` staying inside a subset `S ⊆ elemWallVerts h r` to a walk
in `W.compassGraph` staying inside the `W`-realization of `S`. -/
private lemma lift_elemWallWalk {G : Graph} {h r : ℕ} (W : Wall G h r)
    {S : Set ℕ} (hS : ∀ u ∈ S, u ∈ elemWallVerts h r)
    {a b : ℕ} (w : (elemWallAdj h r).Walk a b) (hw : ∀ x ∈ w.support, x ∈ S) :
    ∃ wc : W.compassGraph.adj.Walk (W.subdiv.vertMap a) (W.subdiv.vertMap b),
      ∀ z ∈ wc.support,
        (∃ u ∈ S, z = W.subdiv.vertMap u) ∨
        (∃ u ∈ S, ∃ v ∈ S, (elemWallAdj h r).Adj u v ∧ z ∈ (W.subdiv.edgePath s(u, v)).verts) := by
  induction w with
  | @nil a =>
    have ha : a ∈ S := hw a (SimpleGraph.Walk.start_mem_support _)
    exact ⟨SimpleGraph.Walk.nil, fun z hz => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact Or.inl ⟨a, ha, hz⟩⟩
  | @cons a c b hac rest ih =>
    have ha : a ∈ S := hw a (by simp)
    have hc : c ∈ S := hw c (by simp)
    obtain ⟨w1, hw1⟩ := wall_edge_to_compassWalk W (hS a ha) (hS c hc) hac
    obtain ⟨w2, hw2⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem a hx))
    refine ⟨w1.append w2, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact Or.inr ⟨a, ha, c, hc, hac, hw1 z h1⟩
    · exact hw2 z (List.mem_of_mem_tail h2)

/-- Lift any edge-path vertex `x ∈ (W.subdiv.edgePath s(u, v)).verts` to reach `W.subdiv.vertMap u`
inside `(W.subdiv.edgePath s(u, v)).verts` in `W.compassGraph`. -/
private lemma edgePath_vert_reaches_end {G : Graph} {h r : ℕ} (W : Wall G h r)
    {u v : ℕ} (hu : u ∈ elemWallVerts h r) (hv : v ∈ elemWallVerts h r)
    (hadj : (elemWallAdj h r).Adj u v) {x : ℕ} (hx : x ∈ (W.subdiv.edgePath s(u, v)).verts) :
    ∃ w : W.compassGraph.adj.Walk x (W.subdiv.vertMap u),
      ∀ z ∈ w.support, z ∈ (W.subdiv.edgePath s(u, v)).verts := by
  obtain ⟨w_uv, hw_uv⟩ := wall_edge_to_compassWalk W hu hv hadj
  -- Actually `w_uv` traverses the ENTIRE `edgePath.verts`, so `x ∈ w_uv.support`!
  -- Prove directly by walking along `P.verts` from `x`'s index to `0` or `len - 1`.
  have hval := W.subdiv.edgePath_valid u hu v hv hadj
  wr_set P := W.subdiv.edgePath s(u, v)
  have hP_comp : ∀ z ∈ P.verts, z ∈ W.compassVerts := fun z hz =>
    W.verts_subset_compassVerts (Or.inr ⟨u, hu, v, hv, hadj, hz⟩)
  have hstep : ∀ (k : ℕ) (hk : k + 1 < P.verts.length),
      W.compassGraph.adj.Adj (P.verts[k]'(by wr_omega)) (P.verts[k + 1]'hk) := by
    intro k hk
    have hk' : k < P.edges.length := by have := hval.1.2.2.1; wr_omega
    obtain ⟨hm, _, hj⟩ := hval.1.2.2.2.2 ⟨k, hk'⟩
    dsimp only at hj
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hk] at hj
    have hne : P.verts[k]'(by wr_omega) ≠ P.verts[k + 1]'hk := fun h => by
      have := (List.Nodup.getElem_inj_iff hval.1.2.1).mp h; wr_omega
    have he_mem : G.edge ⟨P.edges[k]'hk', hm⟩ ∈ W.compassGraph.edges := by
      rw [W.compassGraph_edge_mem_iff]
      refine ⟨⟨P.edges[k]'hk', hm⟩, rfl, ?_, ?_⟩
      · rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.symm ▸ hP_comp _ (List.getElem_mem (by wr_omega))
        · exact h1.symm ▸ hP_comp _ (List.getElem_mem hk)
      · rcases hj with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.symm ▸ hP_comp _ (List.getElem_mem hk)
        · exact h2.symm ▸ hP_comp _ (List.getElem_mem (by wr_omega))
    exact ⟨hne, G.edge ⟨P.edges[k]'hk', hm⟩, he_mem, hj⟩
  have hwalk_idx : ∀ (k : ℕ) (hk : k < P.verts.length),
      ∃ w : W.compassGraph.adj.Walk (P.verts[0]'(List.length_pos_of_ne_nil hval.1.1)) (P.verts[k]'hk),
        ∀ z ∈ w.support, z ∈ P.verts := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨SimpleGraph.Walk.nil, fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ List.getElem_mem _⟩
    | succ k ih =>
      intro hk
      obtain ⟨w, hw⟩ := ih (by wr_omega)
      refine ⟨w.append (SimpleGraph.Walk.cons (hstep k hk) SimpleGraph.Walk.nil), fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
      rcases hz with h1 | h2
      · exact hw z h1
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_singleton] at h2
        exact h2 ▸ List.getElem_mem hk
  have hlen_pos : 0 < P.verts.length := List.length_pos_of_ne_nil hval.1.1
  have h0_eq : P.verts[0]'hlen_pos = P.first := by
    have h0 : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
      cases l with | nil => simp at hl | cons _ _ => rfl
    exact h0 P.verts _
  have hlast_eq : P.verts[P.verts.length - 1]'(by wr_omega) = P.last := by
    have hne := hval.1.1
    have hgl : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
      induction l with | nil => exact absurd rfl hl | cons c cs ih =>
        cases cs with | nil => rfl | cons d ds => exact ih (by simp)
    rw [← List.getLast_eq_getElem hne, hgl _ hne]; rfl
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨wx, hwx⟩ := hwalk_idx ix hix
  rcases hval.2 with ⟨hf, _⟩ | ⟨_, hl⟩
  · refine ⟨wx.reverse.copy rfl (h0_eq.trans hf), fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact hwx z hz
  · obtain ⟨wend, hwend⟩ := hwalk_idx (P.verts.length - 1) (by wr_omega)
    refine ⟨(wx.reverse.append wend).copy rfl (hlast_eq.trans hl), fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hwx z h1
    · exact hwend z (List.mem_of_mem_tail h2)

/-- For an elementary wall edge `(u, v)`, every internal vertex `x ∈ (edgePath s(u, v)).inner`
reaches `W.subdiv.vertMap u` in `W.compassGraph` staying inside `{vertMap u} ∪ edgePath.inner`,
AND there is a vertex `z ∈ {vertMap u} ∪ edgePath.inner` directly adjacent in `W.compassGraph`
to `W.subdiv.vertMap v`. -/
private lemma edgePath_inner_reaches_and_adj {G : Graph} {h r : ℕ} (W : Wall G h r)
    {u v : ℕ} (hu : u ∈ elemWallVerts h r) (hv : v ∈ elemWallVerts h r)
    (hadj : (elemWallAdj h r).Adj u v) :
    (∀ x ∈ (W.subdiv.edgePath s(u, v)).inner,
      ∃ w : W.compassGraph.adj.Walk x (W.subdiv.vertMap u),
        ∀ z ∈ w.support, z = W.subdiv.vertMap u ∨ z ∈ (W.subdiv.edgePath s(u, v)).inner) ∧
    (∃ z, (z = W.subdiv.vertMap u ∨ z ∈ (W.subdiv.edgePath s(u, v)).inner) ∧
      W.compassGraph.adj.Adj z (W.subdiv.vertMap v)) := by
  have hval := W.subdiv.edgePath_valid u hu v hv hadj
  wr_set P := W.subdiv.edgePath s(u, v)
  have hP_comp : ∀ z ∈ P.verts, z ∈ W.compassVerts := fun z hz =>
    W.verts_subset_compassVerts (Or.inr ⟨u, hu, v, hv, hadj, hz⟩)
  have hstep : ∀ (k : ℕ) (hk : k + 1 < P.verts.length),
      W.compassGraph.adj.Adj (P.verts[k]'(by wr_omega)) (P.verts[k + 1]'hk) := by
    intro k hk
    have hk' : k < P.edges.length := by have := hval.1.2.2.1; wr_omega
    obtain ⟨hm, _, hj⟩ := hval.1.2.2.2.2 ⟨k, hk'⟩
    dsimp only at hj
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hk] at hj
    have hne : P.verts[k]'(by wr_omega) ≠ P.verts[k + 1]'hk := fun h => by
      have := (List.Nodup.getElem_inj_iff hval.1.2.1).mp h; wr_omega
    have he_mem : G.edge ⟨P.edges[k]'hk', hm⟩ ∈ W.compassGraph.edges := by
      rw [W.compassGraph_edge_mem_iff]
      refine ⟨⟨P.edges[k]'hk', hm⟩, rfl, ?_, ?_⟩
      · rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.symm ▸ hP_comp _ (List.getElem_mem (by wr_omega))
        · exact h1.symm ▸ hP_comp _ (List.getElem_mem hk)
      · rcases hj with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.symm ▸ hP_comp _ (List.getElem_mem hk)
        · exact h2.symm ▸ hP_comp _ (List.getElem_mem (by wr_omega))
    exact ⟨hne, G.edge ⟨P.edges[k]'hk', hm⟩, he_mem, hj⟩
  have hlen_ge2 : 2 ≤ P.verts.length := by
    have hne : W.subdiv.vertMap u ≠ W.subdiv.vertMap v := fun heq =>
      hadj.ne (W.subdiv.vertMap_inj u hu v hv heq)
    have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hval.1.1
    by_contra hlt
    have hlen1 : P.verts.length = 1 := by wr_omega
    rcases l_eq : P.verts with _ | ⟨a, _ | ⟨b, _⟩⟩
    · simp [l_eq] at hlen1
    · have hf : P.first = a := by simp [Path.first, l_eq]
      have hl : P.last = a := by simp [Path.last, l_eq]
      rcases hval.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne ((hf.symm.trans h1).symm.trans (hl.symm.trans h2))
      · exact hne ((hl.symm.trans h2).symm.trans (hf.symm.trans h1))
    · simp [l_eq] at hlen1
  have h0_eq : P.verts[0]'(by wr_omega) = P.first := by
    have h0 : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
      cases l with | nil => simp at hl | cons _ _ => rfl
    exact h0 P.verts _
  have hlast_eq : P.verts[P.verts.length - 1]'(by wr_omega) = P.last := by
    have hne := hval.1.1
    have hgl : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
      induction l with | nil => exact absurd rfl hl | cons c cs ih =>
        cases cs with | nil => rfl | cons d ds => exact ih (by simp)
    rw [← List.getLast_eq_getElem hne, hgl _ hne]; rfl
  have hmem_inner_of_idx : ∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < P.verts.length),
      P.verts[k]'(by wr_omega) ∈ P.inner := by
    intro k hk1 hk2
    have hk' : k - 1 < P.verts.tail.dropLast.length := by
      rw [List.length_dropLast, List.length_tail]; wr_omega
    have hget : P.verts.tail.dropLast[k - 1]'hk' = P.verts[k]'(by wr_omega) := by
      rw [List.getElem_dropLast, List.getElem_tail]; congr 1; wr_omega
    exact hget ▸ List.getElem_mem hk'
  have hidx_of_inner : ∀ x ∈ P.inner, ∃ (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < P.verts.length),
      P.verts[k]'(by wr_omega) = x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    dsimp only [Path.inner] at hj ⊢
    rw [List.length_dropLast, List.length_tail] at hj
    refine ⟨j + 1, by wr_omega, by wr_omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]
  have hseg : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < P.verts.length),
      ∃ w : W.compassGraph.adj.Walk (P.verts[a]'(by wr_omega)) (P.verts[b]'hb),
        ∀ z ∈ w.support, ∃ k, a ≤ k ∧ k ≤ b ∧ ∃ hk : k < P.verts.length, z = P.verts[k]'hk := by
    intro a b hab hb
    suffices ∀ (d : ℕ) (hd : a + d < P.verts.length),
        ∃ w : W.compassGraph.adj.Walk (P.verts[a]'(by wr_omega)) (P.verts[a + d]'hd),
          ∀ z ∈ w.support, ∃ k, a ≤ k ∧ k ≤ a + d ∧ ∃ hk : k < P.verts.length, z = P.verts[k]'hk by
      obtain ⟨w, hw⟩ := this (b - a) (by wr_omega)
      have heq : P.verts[a + (b - a)]'(by wr_omega) = P.verts[b]'hb := by congr 1; wr_omega
      refine ⟨w.copy rfl heq, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hz
      obtain ⟨k, h1, h2, hk, rfl⟩ := hw z hz
      exact ⟨k, h1, by wr_omega, hk, rfl⟩
    intro d
    induction d with
    | zero =>
      intro hd
      exact ⟨SimpleGraph.Walk.nil, fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact ⟨a, le_rfl, by wr_omega, by wr_omega, hz⟩⟩
    | succ d ih =>
      intro hd
      obtain ⟨w, hw⟩ := ih (by wr_omega)
      refine ⟨w.append (SimpleGraph.Walk.cons (hstep (a + d) hd) SimpleGraph.Walk.nil), fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
      rcases hz with h1 | h2
      · obtain ⟨k, p1, p2, hk, rfl⟩ := hw z h1
        exact ⟨k, p1, by wr_omega, hk, rfl⟩
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_singleton] at h2
        exact ⟨a + d + 1, by wr_omega, le_rfl, hd, h2⟩
  rcases hval.2 with ⟨hf, hl⟩ | ⟨hf, hl⟩
  · have h0u : P.verts[0]'(by wr_omega) = W.subdiv.vertMap u := h0_eq.trans hf
    have hlv : P.verts[P.verts.length - 1]'(by wr_omega) = W.subdiv.vertMap v := hlast_eq.trans hl
    constructor
    · intro x hx
      obtain ⟨ix, hix1, hix2, rfl⟩ := hidx_of_inner x hx
      obtain ⟨w, hw⟩ := hseg 0 ix (Nat.zero_le _) (by wr_omega)
      refine ⟨w.reverse.copy rfl h0u, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      obtain ⟨k, _, hk2, hk, rfl⟩ := hw z hz
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl h0u
      · exact Or.inr (hmem_inner_of_idx k (by wr_omega) (by wr_omega))
    · refine ⟨P.verts[P.verts.length - 2]'(by wr_omega), ?_, ?_⟩
      · by_cases h2 : P.verts.length = 2
        · left
          have hidx0 : P.verts[P.verts.length - 2]'(by wr_omega) = P.verts[0]'(by wr_omega) := by congr 1; wr_omega
          exact hidx0.trans h0u
        · right; exact hmem_inner_of_idx (P.verts.length - 2) (by wr_omega) (by wr_omega)
      · have hst := hstep (P.verts.length - 2) (by wr_omega)
        have hidx1 : P.verts[P.verts.length - 2 + 1]'(by wr_omega) = W.subdiv.vertMap v :=
          (by congr 1; wr_omega : P.verts[P.verts.length - 2 + 1]'(by wr_omega) = P.verts[P.verts.length - 1]'(by wr_omega)).trans hlv
        rwa [hidx1] at hst
  · have h0v : P.verts[0]'(by wr_omega) = W.subdiv.vertMap v := h0_eq.trans hf
    have hlu : P.verts[P.verts.length - 1]'(by wr_omega) = W.subdiv.vertMap u := hlast_eq.trans hl
    constructor
    · intro x hx
      obtain ⟨ix, hix1, hix2, rfl⟩ := hidx_of_inner x hx
      obtain ⟨w, hw⟩ := hseg ix (P.verts.length - 1) (by wr_omega) (by wr_omega)
      refine ⟨w.copy rfl hlu, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hz
      obtain ⟨k, hk1, _, hk, rfl⟩ := hw z hz
      by_cases hkl : k = P.verts.length - 1
      · subst hkl; exact Or.inl hlu
      · exact Or.inr (hmem_inner_of_idx k (by wr_omega) (by wr_omega))
    · refine ⟨P.verts[1]'(by wr_omega), ?_, ?_⟩
      · by_cases h2 : P.verts.length = 2
        · left
          have hidx1 : P.verts[1]'(by wr_omega) = P.verts[P.verts.length - 1]'(by wr_omega) := by congr 1; wr_omega
          exact hidx1.trans hlu
        · right; exact hmem_inner_of_idx 1 (by wr_omega) (by wr_omega)
      · exact (h0v ▸ (hstep 0 (by wr_omega))).symm

/-- Elementary wall horizontal walk along row `i` from column `j₁` to `j₂` (`j₁ ≤ j₂`), staying
strictly within row `i` and columns `[j₁, j₂]`. -/
private lemma elemWall_horiz_walk {h r : ℕ} (i j₁ j₂ : ℕ) (hi : i < h) (hle : j₁ ≤ j₂)
    (hj₂ : j₂ < 2 * r)
    (hnc : ∀ j, j₁ ≤ j → j ≤ j₂ → isElemWallCorner h r i j = false) :
    ∃ w : (elemWallAdj h r).Walk (gridVertex (2 * r) i j₁) (gridVertex (2 * r) i j₂),
      ∀ x ∈ w.support, ∃ j, j₁ ≤ j ∧ j ≤ j₂ ∧ x = gridVertex (2 * r) i j := by
  have hind : ∀ d (hd : j₁ + d ≤ j₂),
      ∃ w : (elemWallAdj h r).Walk (gridVertex (2 * r) i j₁) (gridVertex (2 * r) i (j₁ + d)),
        ∀ x ∈ w.support, ∃ j, j₁ ≤ j ∧ j ≤ j₁ + d ∧ x = gridVertex (2 * r) i j := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨SimpleGraph.Walk.nil, fun x hx => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact ⟨j₁, le_rfl, by wr_omega, hx⟩⟩
    | succ d ih =>
      intro hd
      obtain ⟨w, hw⟩ := ih (by wr_omega)
      have hadj : (elemWallAdj h r).Adj (gridVertex (2 * r) i (j₁ + d)) (gridVertex (2 * r) i (j₁ + d + 1)) :=
        ⟨i, j₁ + d, i, j₁ + d + 1, rfl, rfl, hi, by wr_omega, hi, by wr_omega,
          hnc (j₁ + d) (by wr_omega) (by wr_omega), hnc (j₁ + d + 1) (by wr_omega) (by wr_omega),
          Or.inl ⟨rfl, Or.inl rfl⟩⟩
      refine ⟨w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
      rcases hx with h1 | h2
      · obtain ⟨j, hj1, hj2, rfl⟩ := hw x h1
        exact ⟨j, hj1, by wr_omega, rfl⟩
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_singleton] at h2
        exact ⟨j₁ + d + 1, by wr_omega, by wr_omega, h2⟩
  obtain ⟨w, hw⟩ := hind (j₂ - j₁) (by wr_omega)
  have heq : j₁ + (j₂ - j₁) = j₂ := by wr_omega
  refine ⟨w.copy rfl (by rw [heq]), fun x hx => ?_⟩
  rw [SimpleGraph.Walk.support_copy] at hx
  obtain ⟨j, hj1, hj2, rfl⟩ := hw x hx
  exact ⟨j, hj1, by wr_omega, rfl⟩

/-- Elementary wall zigzag vertical walk in column-pair `c` (`j ∈ {2c, 2c + 1}`) from `(i₁, j₁)`
to `(i₂, j₂)` (`i₁ ≤ i₂`), assuming all pairs in `[i₁, i₂] × {2c, 2c + 1}` except possibly the
corner endpoints are non-corners. Specifically: for any `i₁ ≤ i₂ < h`, `c < r`, assuming EVERY
`(i, j)` with `i₁ < i < i₂ ∧ j ∈ {2c, 2c+1}` is non-corner, and at `i₁`, `(i₁, 2c + i₁ % 2)` is
non-corner, and at `i₂`, `(i₂, 2c + (i₂ - 1) % 2)` is non-corner when `i₁ < i₂`. -/
private lemma elemWall_zigzag_walk {h r : ℕ} (c : ℕ) (hc : c < r)
    (i₁ i₂ : ℕ) (hle : i₁ ≤ i₂) (hi₂ : i₂ < h)
    (hnc : ∀ i j, i₁ ≤ i → i ≤ i₂ → (j = 2 * c ∨ j = 2 * c + 1) →
      ¬ (i = i₁ ∧ j ≠ 2 * c + i₁ % 2) →
      ¬ (i = i₂ ∧ i₁ < i₂ ∧ j ≠ 2 * c + (i₂ - 1) % 2) →
      isElemWallCorner h r i j = false) :
    ∃ w : (elemWallAdj h r).Walk
        (gridVertex (2 * r) i₁ (2 * c + i₁ % 2))
        (gridVertex (2 * r) i₂ (if i₁ = i₂ then 2 * c + i₁ % 2 else 2 * c + (i₂ - 1) % 2)),
      ∀ x ∈ w.support, ∃ i j, i₁ ≤ i ∧ i ≤ i₂ ∧ (j = 2 * c ∨ j = 2 * c + 1) ∧
        isElemWallCorner h r i j = false ∧ x = gridVertex (2 * r) i j := by
  have hind : ∀ d (hd : i₁ + d ≤ i₂),
      ∃ w : (elemWallAdj h r).Walk
          (gridVertex (2 * r) i₁ (2 * c + i₁ % 2))
          (gridVertex (2 * r) (i₁ + d) (if d = 0 then 2 * c + i₁ % 2 else 2 * c + (i₁ + d - 1) % 2)),
        ∀ x ∈ w.support, ∃ i j, i₁ ≤ i ∧ i ≤ i₁ + d ∧ (j = 2 * c ∨ j = 2 * c + 1) ∧
          isElemWallCorner h r i j = false ∧ x = gridVertex (2 * r) i j := by
    intro d
    induction d with
    | zero =>
      intro _
      have hnc0 : isElemWallCorner h r i₁ (2 * c + i₁ % 2) = false :=
        hnc i₁ (2 * c + i₁ % 2) le_rfl hle (by wr_omega) (by simp) (by wr_omega)
      refine ⟨SimpleGraph.Walk.nil, fun x hx => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact ⟨i₁, 2 * c + i₁ % 2, le_rfl, by wr_omega, by wr_omega, hnc0, hx⟩
    | succ d ih =>
      intro hd
      obtain ⟨w, hw⟩ := ih (by wr_omega)
      let i := i₁ + d
      let j_cur := if d = 0 then 2 * c + i₁ % 2 else 2 * c + (i - 1) % 2
      let j_go := 2 * c + i % 2
      have hnc_go : isElemWallCorner h r i j_go = false :=
        hnc i j_go (by wr_omega) (by wr_omega) (by dsimp [j_go]; wr_omega)
          (by intro ⟨h1, h2⟩; dsimp [i, j_go] at h1 h2; wr_omega) (by dsimp [i]; wr_omega)
      have hnc_next : isElemWallCorner h r (i + 1) j_go = false :=
        hnc (i + 1) j_go (by wr_omega) (by wr_omega) (by dsimp [j_go]; wr_omega)
          (by dsimp [i]; wr_omega)
          (by intro ⟨_, _, h3⟩; dsimp [i, j_go] at h3; wr_omega)
      have hv_step : (elemWallAdj h r).Adj (gridVertex (2 * r) i j_go) (gridVertex (2 * r) (i + 1) j_go) :=
        ⟨i, j_go, i + 1, j_go, rfl, rfl, by wr_omega, by dsimp [j_go]; wr_omega, by wr_omega, by dsimp [j_go]; wr_omega,
          hnc_go, hnc_next, Or.inr ⟨rfl, Or.inl ⟨rfl, by dsimp [j_go]; wr_omega⟩⟩⟩
      have htarget : (if d + 1 = 0 then 2 * c + i₁ % 2 else 2 * c + (i₁ + (d + 1) - 1) % 2) = j_go := by
        simp only [Nat.succ_ne_zero, ↓reduceIte, j_go, i]; congr 2
      by_cases hd0 : d = 0
      · subst hd0
        have heq_j : j_cur = j_go := by simp [j_cur, j_go, i]
        refine ⟨(w.append (SimpleGraph.Walk.cons (heq_j ▸ hv_step) SimpleGraph.Walk.nil)).copy rfl
            (by rw [htarget, heq_j]; rfl), fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append, List.mem_append] at hx
        rcases hx with h1 | h2
        · obtain ⟨i', j', h1', h2', h3', h4', rfl⟩ := hw x h1
          exact ⟨i', j', h1', by wr_omega, h3', h4', rfl⟩
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
            List.mem_singleton] at h2
          exact ⟨i + 1, j_go, by wr_omega, by wr_omega, by dsimp [j_go]; wr_omega, hnc_next, h2⟩
      · have hnc_cur : isElemWallCorner h r i j_cur = false :=
          hnc i j_cur (by wr_omega) (by wr_omega) (by dsimp [j_cur]; simp only [hd0, ↓reduceIte]; wr_omega)
            (by dsimp [i]; wr_omega) (by dsimp [i]; wr_omega)
        have hhoriz : (elemWallAdj h r).Adj (gridVertex (2 * r) i j_cur) (gridVertex (2 * r) i j_go) := by
          refine ⟨i, j_cur, i, j_go, rfl, rfl, by wr_omega, by dsimp [j_cur]; simp only [hd0, ↓reduceIte]; wr_omega,
            by wr_omega, by dsimp [j_go]; wr_omega, hnc_cur, hnc_go, Or.inl ⟨rfl, ?_⟩⟩
          dsimp only [j_cur, j_go, i]; simp only [hd0, ↓reduceIte]; wr_omega
        refine ⟨(w.append (SimpleGraph.Walk.cons hhoriz
            (SimpleGraph.Walk.cons hv_step SimpleGraph.Walk.nil))).copy rfl (by rw [htarget]; rfl), fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append, List.mem_append] at hx
        rcases hx with h1 | h2
        · obtain ⟨i', j', h1', h2', h3', h4', rfl⟩ := hw x h1
          exact ⟨i', j', h1', by wr_omega, h3', h4', rfl⟩
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
            List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl
          · exact ⟨i, j_go, by wr_omega, by wr_omega, by dsimp [j_go]; wr_omega, hnc_go, rfl⟩
          · exact ⟨i + 1, j_go, by wr_omega, by wr_omega, by dsimp [j_go]; wr_omega, hnc_next, rfl⟩
  obtain ⟨w, hw⟩ := hind (i₂ - i₁) (by wr_omega)
  have heq : i₁ + (i₂ - i₁) = i₂ := by wr_omega
  have hif : (if i₂ - i₁ = 0 then 2 * c + i₁ % 2 else 2 * c + (i₁ + (i₂ - i₁) - 1) % 2) =
      (if i₁ = i₂ then 2 * c + i₁ % 2 else 2 * c + (i₂ - 1) % 2) := by
    split_ifs <;> first | rfl | wr_omega
  refine ⟨w.copy rfl (by rw [hif, heq]), fun x hx => ?_⟩
  rw [SimpleGraph.Walk.support_copy] at hx
  obtain ⟨i, j, h1, h2, h3, h4, rfl⟩ := hw x hx
  exact ⟨i, j, h1, by wr_omega, h3, h4, rfl⟩

/-- `W.perimeterVerts` is connected in `W.compassGraph` for any even `h ≥ 4`: every vertex of
`W.perimeterVerts` reaches `W.corner 0` via a walk staying inside `W.perimeterVerts`. -/
private lemma perimeterVerts_connected {G : Graph} {h : ℕ} (hh : 4 ≤ h) (heven : Even h)
    (W : Wall G h h) :
    ∀ x ∈ W.perimeterVerts, ∃ w : W.compassGraph.adj.Walk x (W.corner 0),
      ∀ z ∈ w.support, z ∈ W.perimeterVerts := by
  have hmod2 : h % 2 = 0 := by obtain ⟨k, hk⟩ := heven; wr_omega
  -- Helper: every `u ∈ elemWallOuterBoundary h h` reaches `elemWallCorner h h 0 = (0, 0)` inside `elemWallOuterBoundary h h`.
  have helem : ∀ u ∈ elemWallOuterBoundary h h,
      ∃ w : (elemWallAdj h h).Walk u (elemWallCorner h h 0),
        ∀ v ∈ w.support, v ∈ elemWallOuterBoundary h h := by
    have htop : ∀ j, j < 2 * h - 1 →
        ∃ w : (elemWallAdj h h).Walk (gridVertex (2 * h) 0 j) (gridVertex (2 * h) 0 0),
          ∀ v ∈ w.support, v ∈ elemWallOuterBoundary h h := by
      intro j hj
      obtain ⟨w, hw⟩ := elemWall_horiz_walk (h := h) (r := h) 0 0 j (by wr_omega) (Nat.zero_le j) (by wr_omega)
        (fun j' _ hj' => by
          rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]; exact ⟨by wr_omega, by wr_omega⟩)
      refine ⟨w.reverse, fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
      obtain ⟨j', _, hj'2, rfl⟩ := hw v hv
      have hnc : isElemWallCorner h h 0 j' = false := by
        rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]; exact ⟨by wr_omega, by wr_omega⟩
      exact (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
        ⟨0, j', rfl, by wr_omega, by wr_omega, hnc, Or.inl rfl⟩
    have hleft_zig : ∃ w : (elemWallAdj h h).Walk (gridVertex (2 * h) 0 0) (gridVertex (2 * h) (h - 1) 0),
        ∀ v ∈ w.support, v ∈ elemWallOuterBoundary h h := by
      obtain ⟨w, hw⟩ := elemWall_zigzag_walk (h := h) (r := h) 0 (by wr_omega) 0 (h - 1) (by wr_omega) (by wr_omega)
        (fun i j _ _ hj _ _ => by
          rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]
          refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega)
      have h1 : 2 * 0 + 0 % 2 = 0 := by wr_omega
      have h2 : (if 0 = h - 1 then 2 * 0 + 0 % 2 else 2 * 0 + (h - 1 - 1) % 2) = 0 := by
        have : ¬ (0 = h - 1) := by wr_omega
        simp only [this, ↓reduceIte]; wr_omega
      refine ⟨w.copy (by rw [h1]) (by rw [h2]), fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hv
      obtain ⟨i, j, _, hi2, hj, hnc, rfl⟩ := hw v hv
      exact (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
        ⟨i, j, rfl, by wr_omega, by wr_omega, hnc, Or.inr (Or.inr (Or.inl (by wr_omega)))⟩
    intro u hu
    obtain ⟨i, j, rfl, hi, hj, hnc, hcase⟩ := (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mp hu
    change ∃ w : (elemWallAdj h h).Walk (gridVertex (2 * h) i j) (gridVertex (2 * h) 0 0),
      ∀ v ∈ w.support, v ∈ elemWallOuterBoundary h h
    rcases hcase with rfl | rfl | hj0 | hjl
    · -- Top row `i = 0`:
      have hj' : j < 2 * h - 1 := by
        rw [isElemWallCorner_eq_false_iff] at hnc
        by_contra hge; exact hnc.1 ⟨rfl, by wr_omega⟩
      exact htop j hj'
    · -- Bottom row `i = h - 1`: go left to `(h - 1, 0)` then up `hleft_zig`!
      have hj' : j < 2 * h - 1 := by
        rw [isElemWallCorner_eq_false_iff] at hnc; simp only [hmod2, ↓reduceIte] at hnc
        by_contra hge; exact hnc.2 ⟨trivial, by wr_omega⟩
      obtain ⟨wb, hwb⟩ := elemWall_horiz_walk (h := h) (r := h) (h - 1) 0 j (by wr_omega) (Nat.zero_le j) (by wr_omega)
        (fun j' _ hj'2 => by
          rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]
          refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega)
      obtain ⟨wl, hwl⟩ := hleft_zig
      refine ⟨wb.reverse.append wl.reverse, fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
      rcases hv with h1 | h2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
        obtain ⟨j', _, hj'2, rfl⟩ := hwb v h1
        have hnc' : isElemWallCorner h h (h - 1) j' = false := by
          rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]
          refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega
        exact (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
          ⟨h - 1, j', rfl, by wr_omega, by wr_omega, hnc', Or.inr (Or.inl rfl)⟩
      · have := List.mem_of_mem_tail h2
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact hwl v this
    · -- Left col `j ≤ 1`:
      by_cases hi0 : i = 0
      · subst hi0; exact htop j (by wr_omega)
      · have hstep0 : ∃ w : (elemWallAdj h h).Walk (gridVertex (2 * h) 0 0) (gridVertex (2 * h) i j),
            ∀ v ∈ w.support, v ∈ elemWallOuterBoundary h h := by
          obtain ⟨wz, hwz⟩ := elemWall_zigzag_walk (h := h) (r := h) 0 (by wr_omega) 0 i (by wr_omega) hi
            (fun i' j' _ _ hj' _ _ => by
              rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]
              refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega)
          have h1 : 2 * 0 + 0 % 2 = 0 := by wr_omega
          have hne0 : ¬ (0 = i) := by wr_omega
          let je := 2 * 0 + (i - 1) % 2
          have h2 : (if 0 = i then 2 * 0 + 0 % 2 else 2 * 0 + (i - 1) % 2) = je := by simp [hne0, je]
          let hwz' : (elemWallAdj h h).Walk (gridVertex (2 * h) 0 0) (gridVertex (2 * h) i je) :=
            wz.copy (by rw [h1]) (by rw [h2])
          have hwz_mem : ∀ v ∈ hwz'.support, v ∈ elemWallOuterBoundary h h := fun v hv => by
            dsimp only [hwz'] at hv
            rw [SimpleGraph.Walk.support_copy] at hv
            obtain ⟨i', j', _, hi'2, hj', hnc', rfl⟩ := hwz v hv
            exact (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
              ⟨i', j', rfl, by wr_omega, by wr_omega, hnc', Or.inr (Or.inr (Or.inl (by wr_omega)))⟩
          by_cases hje : je = j
          · exact ⟨hwz'.copy rfl (by rw [hje]), fun v hv => hwz_mem v (by simpa [SimpleGraph.Walk.support_copy] using hv)⟩
          · have hnc_je : isElemWallCorner h h i je = false := by
              rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]
              refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega
            have hadj : (elemWallAdj h h).Adj (gridVertex (2 * h) i je) (gridVertex (2 * h) i j) :=
              ⟨i, je, i, j, rfl, rfl, hi, by dsimp [je]; wr_omega, hi, hj, hnc_je, hnc,
                Or.inl ⟨rfl, by dsimp [je] at hje ⊢; wr_omega⟩⟩
            refine ⟨hwz'.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), fun v hv => ?_⟩
            rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
            rcases hv with h1' | h2'
            · exact hwz_mem v h1'
            · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
                List.mem_singleton] at h2'
              exact h2' ▸ hu
        obtain ⟨w, hw⟩ := hstep0
        exact ⟨w.reverse, fun v hv => hw v (by simpa [SimpleGraph.Walk.support_reverse] using hv)⟩
    · -- Right col `2 * h - 2 ≤ j`: walk up to `(0, 2 * h - 2)` then left along `htop`!
      by_cases hi0 : i = 0
      · subst hi0
        have hj' : j < 2 * h - 1 := by
          rw [isElemWallCorner_eq_false_iff] at hnc
          by_contra hge; exact hnc.1 ⟨rfl, by wr_omega⟩
        exact htop j hj'
      · obtain ⟨wz, hwz⟩ := elemWall_zigzag_walk (h := h) (r := h) (h - 1) (by wr_omega) 0 i (by wr_omega) hi
          (fun i' j' _ _ hj' hne1 hne2 => by
            rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]
            refine ⟨fun ⟨ha, hb⟩ => hne1 ⟨ha, by wr_omega⟩, fun ⟨ha, hb⟩ => ?_⟩
            have hi_eq : i = h - 1 := by wr_omega
            subst hi_eq; exact hne2 ⟨ha, by wr_omega, by wr_omega⟩)
        have h1 : 2 * (h - 1) + 0 % 2 = 2 * h - 2 := by wr_omega
        have hne0 : ¬ (0 = i) := by wr_omega
        let je := 2 * (h - 1) + (i - 1) % 2
        have h2 : (if 0 = i then 2 * (h - 1) + 0 % 2 else 2 * (h - 1) + (i - 1) % 2) = je := by simp [hne0, je]
        let hwz' : (elemWallAdj h h).Walk (gridVertex (2 * h) 0 (2 * h - 2)) (gridVertex (2 * h) i je) :=
          wz.copy (by rw [h1]) (by rw [h2])
        have hwz_mem : ∀ v ∈ hwz'.support, v ∈ elemWallOuterBoundary h h := fun v hv => by
          dsimp only [hwz'] at hv
          rw [SimpleGraph.Walk.support_copy] at hv
          obtain ⟨i', j', _, hi'2, hj', hnc', rfl⟩ := hwz v hv
          exact (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr
            ⟨i', j', rfl, by wr_omega, by wr_omega, hnc', Or.inr (Or.inr (Or.inr (by wr_omega)))⟩
        obtain ⟨wt, hwt⟩ := htop (2 * h - 2) (by wr_omega)
        by_cases hje : je = j
        · refine ⟨(hwz'.copy rfl (by rw [hje])).reverse.append wt, fun v hv => ?_⟩
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
          rcases hv with h1' | h2'
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at h1'
            exact hwz_mem v h1'
          · exact hwt v (List.mem_of_mem_tail h2')
        · have hnc_je : isElemWallCorner h h i je = false := by
            rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]
            refine ⟨fun ⟨ha, _⟩ => hi0 ha, fun ⟨ha, hb⟩ => by dsimp [je] at hb; wr_omega⟩
          have hadj : (elemWallAdj h h).Adj (gridVertex (2 * h) i j) (gridVertex (2 * h) i je) :=
            ⟨i, j, i, je, rfl, rfl, hi, hj, hi, by dsimp [je]; wr_omega, hnc, hnc_je,
              Or.inl ⟨rfl, by dsimp [je] at hje ⊢; wr_omega⟩⟩
          refine ⟨SimpleGraph.Walk.cons hadj (hwz'.reverse.append wt), fun v hv => ?_⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact hu
          · rw [SimpleGraph.Walk.support_append, List.mem_append] at hv'
            rcases hv' with h1' | h2'
            · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1'; exact hwz_mem v h1'
            · exact hwt v (List.mem_of_mem_tail h2')
  -- Lift `helem` to `W.perimeterVerts`!
  intro x hx
  rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hx⟩
  · obtain ⟨w, hw⟩ := helem u hu
    obtain ⟨wc, hwc⟩ := lift_elemWallWalk W
      (fun a ha => elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) ha) w hw
    exact ⟨wc, fun z hz => hwc z hz⟩
  · obtain ⟨w1, hw1⟩ := edgePath_vert_reaches_end W
      (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu)
      (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hv) hadj hx
    obtain ⟨w, hw⟩ := helem u hu
    obtain ⟨w2, hw2⟩ := lift_elemWallWalk W
      (fun a ha => elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) ha) w hw
    refine ⟨w1.append w2, fun z hz => ?_⟩
    dsimp only [Wall.corner] at hz
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact Or.inr ⟨u, hu, v, hv, hadj, hw1 z h1⟩
    · exact hw2 z (List.mem_of_mem_tail h2)

/-- Coordinate predicate for concentric cycle `k` (`1 ≤ k ≤ 4`) of an `h × h`-wall (`h ≥ 20`). -/
private def ringCoord (h k : ℕ) (i j : ℕ) : Prop :=
  (i = k ∧ 2 * k ≤ j ∧ j ≤ 2 * (h - 1 - k) + 1) ∨
  (i = h - 1 - k ∧ 2 * k ≤ j ∧ j ≤ 2 * (h - 1 - k) + 1) ∨
  (k ≤ i ∧ i ≤ h - 1 - k ∧ (j = 2 * k ∨ j = 2 * k + 1)) ∨
  (k ≤ i ∧ i ≤ h - 1 - k ∧ (j = 2 * (h - 1 - k) ∨ j = 2 * (h - 1 - k) + 1))

/-- Coordinate predicate for the interior of cycle `k`. -/
private def insideRingCoord (h k : ℕ) (i j : ℕ) : Prop :=
  k < i ∧ i < h - 1 - k ∧ 2 * k + 1 < j ∧ j < 2 * (h - 1 - k)

/-- Coordinate predicate for the exterior of cycle `k`. -/
private def outsideRingCoord (h k : ℕ) (i j : ℕ) : Prop :=
  i < k ∨ h - 1 - k < i ∨ j < 2 * k ∨ 2 * (h - 1 - k) + 1 < j

/-- Elementary vertices of cycle `k`. -/
private def elemRingVerts (h k : ℕ) : Set ℕ :=
  {u | ∃ i j, u = gridVertex (2 * h) i j ∧ ringCoord h k i j}

/-- Realized vertices of cycle `k` in `W`. -/
private def wallRingVerts {G : Graph} {h : ℕ} (W : Wall G h h) (k : ℕ) : Set ℕ :=
  {x | (∃ u ∈ elemRingVerts h k, x = W.subdiv.vertMap u) ∨
       (∃ u ∈ elemRingVerts h k, ∃ v ∈ elemRingVerts h k,
         (elemWallAdj h h).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).verts)}

/-- Elementary coordinates of the inner region `W_in` (`6 ≤ i ≤ h - 7 ∧ 12 ≤ j ≤ 2 * h - 13`). -/
private def innerCoord (h i j : ℕ) : Prop :=
  6 ≤ i ∧ i + 6 < h ∧ 12 ≤ j ∧ j + 12 < 2 * h

/-- Realized vertices of `W_in` in `W`. -/
private def wallInnerVerts {G : Graph} {h : ℕ} (W : Wall G h h) : Set ℕ :=
  {x | (∃ i j, innerCoord h i j ∧ x = W.subdiv.vertMap (gridVertex (2 * h) i j)) ∨
       (∃ i₁ j₁ i₂ j₂, innerCoord h i₁ j₁ ∧ innerCoord h i₂ j₂ ∧
         (elemWallAdj h h).Adj (gridVertex (2 * h) i₁ j₁) (gridVertex (2 * h) i₂ j₂) ∧
         x ∈ (W.subdiv.edgePath s(gridVertex (2 * h) i₁ j₁, gridVertex (2 * h) i₂ j₂)).verts)}

private lemma ringCoord_valid {h k i j : ℕ} (hh : 20 ≤ h) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hr : ringCoord h k i j) :
    i < h ∧ j < 2 * h ∧ isElemWallCorner h h i j = false := by
  have h1 : i < h ∧ j < 2 * h ∧ 1 ≤ i ∧ i + 1 < h := by
    rcases hr with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> wr_omega
  refine ⟨h1.1, h1.2.1, ?_⟩
  rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega

private lemma innerCoord_valid {h i j : ℕ} (hh : 20 ≤ h) (hi : innerCoord h i j) :
    i < h ∧ j < 2 * h ∧ isElemWallCorner h h i j = false := by
  dsimp only [innerCoord] at hi
  refine ⟨by wr_omega, by wr_omega, ?_⟩
  rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega

private lemma elemRingVerts_subset {h k : ℕ} (hh : 20 ≤ h) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ∀ u ∈ elemRingVerts h k, u ∈ elemWallVerts h h := by
  rintro u ⟨i, j, rfl, hr⟩
  have hv := ringCoord_valid hh hk1 hk4 hr
  exact gridVertex_mem_elemWallVerts hv.1 hv.2.1 hv.2.2

/-- Any two distinct cycles `1 ≤ k₁ ≠ k₂ ≤ 4` have disjoint vertex sets in `W`. -/
private lemma wallRingVerts_disjoint {G : Graph} {h : ℕ} (hh : 20 ≤ h) (W : Wall G h h)
    {k₁ k₂ : ℕ} (h1a : 1 ≤ k₁) (h1b : k₁ ≤ 4) (h2a : 1 ≤ k₂) (h2b : k₂ ≤ 4) (hne : k₁ ≠ k₂) :
    Disjoint (wallRingVerts W k₁) (wallRingVerts W k₂) := by
  have hdisj_elem : ∀ u ∈ elemRingVerts h k₁, ∀ v ∈ elemRingVerts h k₂, u ≠ v := by
    rintro u ⟨i₁, j₁, rfl, hr1⟩ v ⟨i₂, j₂, rfl, hr2⟩ heq
    have hv1 := ringCoord_valid hh h1a h1b hr1
    have hv2 := ringCoord_valid hh h2a h2b hr2
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hv1.2.1 hv2.2.1 heq
    rcases hr1 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      rcases hr2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> wr_omega
  have hinner_or_end : ∀ u v, u ∈ elemWallVerts h h → v ∈ elemWallVerts h h →
      (elemWallAdj h h).Adj u v → ∀ x ∈ (W.subdiv.edgePath s(u, v)).verts,
      x = W.subdiv.vertMap u ∨ x = W.subdiv.vertMap v ∨ x ∈ (W.subdiv.edgePath s(u, v)).inner := by
    intro u v hu hv hadj x hx
    have hval := W.subdiv.edgePath_valid u hu v hv hadj
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : idx = 0
    · subst h0
      have hf : (W.subdiv.edgePath s(u, v)).verts[0]'hidx = (W.subdiv.edgePath s(u, v)).first := by
        have : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
          cases l with | nil => simp at hl | cons _ _ => rfl
        exact this _ hidx
      rcases hval.2 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl (hf.trans h1)
      · exact Or.inr (Or.inl (hf.trans h1))
    · by_cases hl : idx + 1 = (W.subdiv.edgePath s(u, v)).verts.length
      · have hlast : (W.subdiv.edgePath s(u, v)).verts[idx]'hidx = (W.subdiv.edgePath s(u, v)).last := by
          have hne' := hval.1.1
          have hgl : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
            induction l with | nil => exact absurd rfl hl | cons c cs ih =>
              cases cs with | nil => rfl | cons d ds => exact ih (by simp)
          have heq_i : idx = (W.subdiv.edgePath s(u, v)).verts.length - 1 := by wr_omega
          change _ = (W.subdiv.edgePath s(u, v)).verts.getLastD 0
          rw [← hgl _ hne', List.getLast_eq_getElem hne']; congr 1
        rcases hval.2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl (hlast.trans h2))
        · exact Or.inl (hlast.trans h2)
      · right; right
        have hnd := hval.1.2.1
        have hk : idx - 1 < (W.subdiv.edgePath s(u, v)).verts.tail.dropLast.length := by
          rw [List.length_dropLast, List.length_tail]; wr_omega
        have hget : (W.subdiv.edgePath s(u, v)).verts.tail.dropLast[idx - 1]'hk =
            (W.subdiv.edgePath s(u, v)).verts[idx]'hidx := by
          rw [List.getElem_dropLast, List.getElem_tail]; congr 1; wr_omega
        rw [← hget]; exact List.getElem_mem hk
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hs1 := elemRingVerts_subset hh h1a h1b
  have hs2 := elemRingVerts_subset hh h2a h2b
  rcases hx1 with ⟨u1, hu1, rfl⟩ | ⟨u1, hu1, v1, hv1, ha1, hx1⟩
  · rcases hx2 with ⟨u2, hu2, heq⟩ | ⟨u2, hu2, v2, hv2, ha2, hx2⟩
    · exact hdisj_elem u1 hu1 u2 hu2 (W.subdiv.vertMap_inj u1 (hs1 u1 hu1) u2 (hs2 u2 hu2) heq)
    · rcases hinner_or_end u2 v2 (hs2 u2 hu2) (hs2 v2 hv2) ha2 _ hx2 with h | h | h
      · exact hdisj_elem u1 hu1 u2 hu2 (W.subdiv.vertMap_inj _ (hs1 _ hu1) _ (hs2 _ hu2) h)
      · exact hdisj_elem u1 hu1 v2 hv2 (W.subdiv.vertMap_inj _ (hs1 _ hu1) _ (hs2 _ hv2) h)
      · exact W.subdiv.inner_disjoint_verts u2 (hs2 u2 hu2) v2 (hs2 v2 hv2) ha2 u1 (hs1 u1 hu1) h
  · rcases hinner_or_end u1 v1 (hs1 u1 hu1) (hs1 v1 hv1) ha1 x hx1 with rfl | rfl | hin1
    · rcases hx2 with ⟨u2, hu2, heq⟩ | ⟨u2, hu2, v2, hv2, ha2, hx2⟩
      · exact hdisj_elem u1 hu1 u2 hu2 (W.subdiv.vertMap_inj _ (hs1 _ hu1) _ (hs2 _ hu2) heq)
      · rcases hinner_or_end u2 v2 (hs2 u2 hu2) (hs2 v2 hv2) ha2 _ hx2 with h | h | h
        · exact hdisj_elem u1 hu1 u2 hu2 (W.subdiv.vertMap_inj _ (hs1 _ hu1) _ (hs2 _ hu2) h)
        · exact hdisj_elem u1 hu1 v2 hv2 (W.subdiv.vertMap_inj _ (hs1 _ hu1) _ (hs2 _ hv2) h)
        · exact W.subdiv.inner_disjoint_verts u2 (hs2 u2 hu2) v2 (hs2 v2 hv2) ha2 u1 (hs1 u1 hu1) h
    · rcases hx2 with ⟨u2, hu2, heq⟩ | ⟨u2, hu2, v2, hv2, ha2, hx2⟩
      · exact hdisj_elem v1 hv1 u2 hu2 (W.subdiv.vertMap_inj _ (hs1 _ hv1) _ (hs2 _ hu2) heq)
      · rcases hinner_or_end u2 v2 (hs2 u2 hu2) (hs2 v2 hv2) ha2 _ hx2 with h | h | h
        · exact hdisj_elem v1 hv1 u2 hu2 (W.subdiv.vertMap_inj _ (hs1 _ hv1) _ (hs2 _ hu2) h)
        · exact hdisj_elem v1 hv1 v2 hv2 (W.subdiv.vertMap_inj _ (hs1 _ hv1) _ (hs2 _ hv2) h)
        · exact W.subdiv.inner_disjoint_verts u2 (hs2 u2 hu2) v2 (hs2 v2 hv2) ha2 v1 (hs1 v1 hv1) h
    · rcases hx2 with ⟨u2, hu2, rfl⟩ | ⟨u2, hu2, v2, hv2, ha2, hx2⟩
      · exact W.subdiv.inner_disjoint_verts u1 (hs1 u1 hu1) v1 (hs1 v1 hv1) ha1 u2 (hs2 u2 hu2) hin1
      · have hne_e : s(u1, v1) ≠ s(u2, v2) := fun heq => by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hdisj_elem u1 hu1 u2 hu2 h
          · exact hdisj_elem u1 hu1 v2 hv2 h
        exact W.subdiv.edgePath_disjoint u1 (hs1 u1 hu1) v1 (hs1 v1 hv1) ha1
          u2 (hs2 u2 hu2) v2 (hs2 v2 hv2) ha2 hne_e x hin1 hx2

/-- Generic coordinate-set disjointness lemma for `W`-realizations. -/
private lemma wall_sub_disjoint_of_elem_disjoint {G : Graph} {h : ℕ} (W : Wall G h h)
    {A B : Set ℕ} (hA : ∀ u ∈ A, u ∈ elemWallVerts h h) (hB : ∀ u ∈ B, u ∈ elemWallVerts h h)
    (hdisj : Disjoint A B) :
    Disjoint
      {x | (∃ u ∈ A, x = W.subdiv.vertMap u) ∨
           (∃ u ∈ A, ∃ v ∈ A, (elemWallAdj h h).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).verts)}
      {x | (∃ u ∈ B, x = W.subdiv.vertMap u) ∨
           (∃ u ∈ B, ∃ v ∈ B, (elemWallAdj h h).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).verts)} := by
  have hinner_or_end : ∀ u v, u ∈ elemWallVerts h h → v ∈ elemWallVerts h h →
      (elemWallAdj h h).Adj u v → ∀ x ∈ (W.subdiv.edgePath s(u, v)).verts,
      x = W.subdiv.vertMap u ∨ x = W.subdiv.vertMap v ∨ x ∈ (W.subdiv.edgePath s(u, v)).inner := by
    intro u v hu hv hadj x hx
    have hval := W.subdiv.edgePath_valid u hu v hv hadj
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : idx = 0
    · subst h0
      have hf : (W.subdiv.edgePath s(u, v)).verts[0]'hidx = (W.subdiv.edgePath s(u, v)).first := by
        have : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
          cases l with | nil => simp at hl | cons _ _ => rfl
        exact this _ hidx
      rcases hval.2 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl (hf.trans h1)
      · exact Or.inr (Or.inl (hf.trans h1))
    · by_cases hl : idx + 1 = (W.subdiv.edgePath s(u, v)).verts.length
      · have hlast : (W.subdiv.edgePath s(u, v)).verts[idx]'hidx = (W.subdiv.edgePath s(u, v)).last := by
          have hne' := hval.1.1
          have hgl : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
            induction l with | nil => exact absurd rfl hl | cons c cs ih =>
              cases cs with | nil => rfl | cons d ds => exact ih (by simp)
          have heq_i : idx = (W.subdiv.edgePath s(u, v)).verts.length - 1 := by wr_omega
          change _ = (W.subdiv.edgePath s(u, v)).verts.getLastD 0
          rw [← hgl _ hne', List.getLast_eq_getElem hne']; congr 1
        rcases hval.2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl (hlast.trans h2))
        · exact Or.inl (hlast.trans h2)
      · right; right
        have hk : idx - 1 < (W.subdiv.edgePath s(u, v)).verts.tail.dropLast.length := by
          rw [List.length_dropLast, List.length_tail]; wr_omega
        have hget : (W.subdiv.edgePath s(u, v)).verts.tail.dropLast[idx - 1]'hk =
            (W.subdiv.edgePath s(u, v)).verts[idx]'hidx := by
          rw [List.getElem_dropLast, List.getElem_tail]; congr 1; wr_omega
        rw [← hget]; exact List.getElem_mem hk
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hne_ab : ∀ u ∈ A, ∀ v ∈ B, u ≠ v := fun u hu v hv h => Set.disjoint_left.mp hdisj hu (h ▸ hv)
  rcases hx1 with ⟨u1, hu1, rfl⟩ | ⟨u1, hu1, v1, hv1, ha1, hx1⟩
  · rcases hx2 with ⟨u2, hu2, heq⟩ | ⟨u2, hu2, v2, hv2, ha2, hx2⟩
    · exact hne_ab u1 hu1 u2 hu2 (W.subdiv.vertMap_inj u1 (hA u1 hu1) u2 (hB u2 hu2) heq)
    · rcases hinner_or_end u2 v2 (hB u2 hu2) (hB v2 hv2) ha2 _ hx2 with h | h | h
      · exact hne_ab u1 hu1 u2 hu2 (W.subdiv.vertMap_inj _ (hA _ hu1) _ (hB _ hu2) h)
      · exact hne_ab u1 hu1 v2 hv2 (W.subdiv.vertMap_inj _ (hA _ hu1) _ (hB _ hv2) h)
      · exact W.subdiv.inner_disjoint_verts u2 (hB u2 hu2) v2 (hB v2 hv2) ha2 u1 (hA u1 hu1) h
  · rcases hinner_or_end u1 v1 (hA u1 hu1) (hA v1 hv1) ha1 x hx1 with rfl | rfl | hin1
    · rcases hx2 with ⟨u2, hu2, heq⟩ | ⟨u2, hu2, v2, hv2, ha2, hx2⟩
      · exact hne_ab u1 hu1 u2 hu2 (W.subdiv.vertMap_inj _ (hA _ hu1) _ (hB _ hu2) heq)
      · rcases hinner_or_end u2 v2 (hB u2 hu2) (hB v2 hv2) ha2 _ hx2 with h | h | h
        · exact hne_ab u1 hu1 u2 hu2 (W.subdiv.vertMap_inj _ (hA _ hu1) _ (hB _ hu2) h)
        · exact hne_ab u1 hu1 v2 hv2 (W.subdiv.vertMap_inj _ (hA _ hu1) _ (hB _ hv2) h)
        · exact W.subdiv.inner_disjoint_verts u2 (hB u2 hu2) v2 (hB v2 hv2) ha2 u1 (hA u1 hu1) h
    · rcases hx2 with ⟨u2, hu2, heq⟩ | ⟨u2, hu2, v2, hv2, ha2, hx2⟩
      · exact hne_ab v1 hv1 u2 hu2 (W.subdiv.vertMap_inj _ (hA _ hv1) _ (hB _ hu2) heq)
      · rcases hinner_or_end u2 v2 (hB u2 hu2) (hB v2 hv2) ha2 _ hx2 with h | h | h
        · exact hne_ab v1 hv1 u2 hu2 (W.subdiv.vertMap_inj _ (hA _ hv1) _ (hB _ hu2) h)
        · exact hne_ab v1 hv1 v2 hv2 (W.subdiv.vertMap_inj _ (hA _ hv1) _ (hB _ hv2) h)
        · exact W.subdiv.inner_disjoint_verts u2 (hB u2 hu2) v2 (hB v2 hv2) ha2 v1 (hA v1 hv1) h
    · rcases hx2 with ⟨u2, hu2, rfl⟩ | ⟨u2, hu2, v2, hv2, ha2, hx2⟩
      · exact W.subdiv.inner_disjoint_verts u1 (hA u1 hu1) v1 (hA v1 hv1) ha1 u2 (hB u2 hu2) hin1
      · have hne_e : s(u1, v1) ≠ s(u2, v2) := fun heq => by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hne_ab u1 hu1 u2 hu2 h
          · exact hne_ab u1 hu1 v2 hv2 h
        exact W.subdiv.edgePath_disjoint u1 (hA u1 hu1) v1 (hA v1 hv1) ha1
          u2 (hB u2 hu2) v2 (hB v2 hv2) ha2 hne_e x hin1 hx2

/-- Every cycle `wallRingVerts W k` (`1 ≤ k ≤ 4`, `h ≥ 20`) is connected in `W.compassGraph`. -/
private lemma wallRingVerts_connected {G : Graph} {h : ℕ} (hh : 20 ≤ h) (W : Wall G h h)
    {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ∀ x ∈ wallRingVerts W k, ∀ y ∈ wallRingVerts W k,
      ∃ w : W.compassGraph.adj.Walk x y, ∀ z ∈ w.support, z ∈ wallRingVerts W k := by
  let anchor := gridVertex (2 * h) k (2 * k)
  have hreach_anchor : ∀ u ∈ elemRingVerts h k,
      ∃ w : (elemWallAdj h h).Walk u anchor, ∀ v ∈ w.support, v ∈ elemRingVerts h k := by
    have htop : ∀ j, 2 * k ≤ j → j ≤ 2 * (h - 1 - k) + 1 →
        ∃ w : (elemWallAdj h h).Walk (gridVertex (2 * h) k j) anchor,
          ∀ v ∈ w.support, v ∈ elemRingVerts h k := by
      intro j hj1 hj2
      obtain ⟨w, hw⟩ := elemWall_horiz_walk (h := h) (r := h) k (2 * k) j (by wr_omega) hj1 (by wr_omega)
        (fun j' h1 h2 => (ringCoord_valid hh hk1 hk4 (Or.inl ⟨rfl, h1, by wr_omega⟩)).2.2)
      refine ⟨w.reverse, fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
      obtain ⟨j', h1, h2, rfl⟩ := hw v hv
      exact ⟨k, j', rfl, Or.inl ⟨rfl, h1, by wr_omega⟩⟩
    have hleft_zig : ∀ i j, k ≤ i → i ≤ h - 1 - k → (j = 2 * k ∨ j = 2 * k + 1) →
        ∃ w : (elemWallAdj h h).Walk (gridVertex (2 * h) i j) anchor,
          ∀ v ∈ w.support, v ∈ elemRingVerts h k := by
      intro i j hi1 hi2 hj
      obtain ⟨wz, hwz⟩ := elemWall_zigzag_walk (h := h) (r := h) k (by wr_omega) k i hi1 (by wr_omega)
        (fun i' j' a b c _ _ => (ringCoord_valid hh hk1 hk4 (Or.inr (Or.inr (Or.inl ⟨a, by wr_omega, c⟩)))).2.2)
      have hstart : 2 * k + k % 2 = 2 * k ∨ 2 * k + k % 2 = 2 * k + 1 := by wr_omega
      obtain ⟨w0, hw0⟩ := htop (2 * k + k % 2) (by wr_omega) (by wr_omega)
      let je := if k = i then 2 * k + k % 2 else 2 * k + (i - 1) % 2
      have hwz_mem : ∀ v ∈ wz.support, v ∈ elemRingVerts h k := fun v hv => by
        obtain ⟨i', j', a, b, c, _, rfl⟩ := hwz v hv
        exact ⟨i', j', rfl, Or.inr (Or.inr (Or.inl ⟨a, by wr_omega, c⟩))⟩
      by_cases hje : je = j
      · refine ⟨(wz.copy rfl (by simp only [je] at hje; rw [hje])).reverse.append w0, fun v hv => ?_⟩
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
        rcases hv with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at h1
          exact hwz_mem v h1
        · exact hw0 v (List.mem_of_mem_tail h2)
      · have hje_c : je = 2 * k ∨ je = 2 * k + 1 := by dsimp [je]; split_ifs <;> wr_omega
        have hadj : (elemWallAdj h h).Adj (gridVertex (2 * h) i j) (gridVertex (2 * h) i je) :=
          ⟨i, j, i, je, rfl, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
            (ringCoord_valid hh hk1 hk4 (Or.inr (Or.inr (Or.inl ⟨hi1, hi2, hj⟩)))).2.2,
            (ringCoord_valid hh hk1 hk4 (Or.inr (Or.inr (Or.inl ⟨hi1, hi2, hje_c⟩)))).2.2,
            Or.inl ⟨rfl, by wr_omega⟩⟩
        refine ⟨SimpleGraph.Walk.cons hadj (wz.reverse.append w0), fun v hv => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact ⟨i, j, rfl, Or.inr (Or.inr (Or.inl ⟨hi1, hi2, hj⟩))⟩
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at hv'
          rcases hv' with h1 | h2
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hwz_mem v h1
          · exact hw0 v (List.mem_of_mem_tail h2)
    have hright_zig : ∀ i j, k ≤ i → i ≤ h - 1 - k → (j = 2 * (h - 1 - k) ∨ j = 2 * (h - 1 - k) + 1) →
        ∃ w : (elemWallAdj h h).Walk (gridVertex (2 * h) i j) anchor,
          ∀ v ∈ w.support, v ∈ elemRingVerts h k := by
      intro i j hi1 hi2 hj
      obtain ⟨wz, hwz⟩ := elemWall_zigzag_walk (h := h) (r := h) (h - 1 - k) (by wr_omega) k i hi1 (by wr_omega)
        (fun i' j' a b c _ _ => (ringCoord_valid hh hk1 hk4 (Or.inr (Or.inr (Or.inr ⟨a, by wr_omega, c⟩)))).2.2)
      obtain ⟨w0, hw0⟩ := htop (2 * (h - 1 - k) + k % 2) (by wr_omega) (by wr_omega)
      let je := if k = i then 2 * (h - 1 - k) + k % 2 else 2 * (h - 1 - k) + (i - 1) % 2
      have hwz_mem : ∀ v ∈ wz.support, v ∈ elemRingVerts h k := fun v hv => by
        obtain ⟨i', j', a, b, c, _, rfl⟩ := hwz v hv
        exact ⟨i', j', rfl, Or.inr (Or.inr (Or.inr ⟨a, by wr_omega, c⟩))⟩
      by_cases hje : je = j
      · refine ⟨(wz.copy rfl (by simp only [je] at hje; rw [hje])).reverse.append w0, fun v hv => ?_⟩
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
        rcases hv with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at h1
          exact hwz_mem v h1
        · exact hw0 v (List.mem_of_mem_tail h2)
      · have hje_c : je = 2 * (h - 1 - k) ∨ je = 2 * (h - 1 - k) + 1 := by dsimp [je]; split_ifs <;> wr_omega
        have hadj : (elemWallAdj h h).Adj (gridVertex (2 * h) i j) (gridVertex (2 * h) i je) :=
          ⟨i, j, i, je, rfl, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
            (ringCoord_valid hh hk1 hk4 (Or.inr (Or.inr (Or.inr ⟨hi1, hi2, hj⟩)))).2.2,
            (ringCoord_valid hh hk1 hk4 (Or.inr (Or.inr (Or.inr ⟨hi1, hi2, hje_c⟩)))).2.2,
            Or.inl ⟨rfl, by wr_omega⟩⟩
        refine ⟨SimpleGraph.Walk.cons hadj (wz.reverse.append w0), fun v hv => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact ⟨i, j, rfl, Or.inr (Or.inr (Or.inr ⟨hi1, hi2, hj⟩))⟩
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at hv'
          rcases hv' with h1 | h2
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hwz_mem v h1
          · exact hw0 v (List.mem_of_mem_tail h2)
    rintro u ⟨i, j, rfl, hr⟩
    rcases hr with ⟨rfl, hj1, hj2⟩ | ⟨rfl, hj1, hj2⟩ | ⟨hi1, hi2, hj⟩ | ⟨hi1, hi2, hj⟩
    · exact htop j hj1 hj2
    · obtain ⟨wb, hwb⟩ := elemWall_horiz_walk (h := h) (r := h) (h - 1 - k) (2 * k) j (by wr_omega) hj1 (by wr_omega)
        (fun j' h1 h2 => (ringCoord_valid hh hk1 hk4 (Or.inr (Or.inl ⟨rfl, h1, by wr_omega⟩))).2.2)
      obtain ⟨wl, hwl⟩ := hleft_zig (h - 1 - k) (2 * k) (by wr_omega) le_rfl (Or.inl rfl)
      refine ⟨wb.reverse.append wl, fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
      rcases hv with h1 | h2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
        obtain ⟨j', a, b, rfl⟩ := hwb v h1
        exact ⟨h - 1 - k, j', rfl, Or.inr (Or.inl ⟨rfl, a, by wr_omega⟩)⟩
      · exact hwl v (List.mem_of_mem_tail h2)
    · exact hleft_zig i j hi1 hi2 hj
    · exact hright_zig i j hi1 hi2 hj
  have hto_anchor : ∀ x ∈ wallRingVerts W k,
      ∃ w : W.compassGraph.adj.Walk x (W.subdiv.vertMap anchor),
        ∀ z ∈ w.support, z ∈ wallRingVerts W k := by
    intro x hx
    have hsub := elemRingVerts_subset hh hk1 hk4
    rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hx⟩
    · obtain ⟨w, hw⟩ := hreach_anchor u hu
      exact lift_elemWallWalk W hsub w hw
    · obtain ⟨w1, hw1⟩ := edgePath_vert_reaches_end W (hsub u hu) (hsub v hv) hadj hx
      obtain ⟨w, hw⟩ := hreach_anchor u hu
      obtain ⟨w2, hw2⟩ := lift_elemWallWalk W hsub w hw
      refine ⟨w1.append w2, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
      rcases hz with h1 | h2
      · exact Or.inr ⟨u, hu, v, hv, hadj, hw1 z h1⟩
      · exact hw2 z (List.mem_of_mem_tail h2)
  intro x hx y hy
  obtain ⟨wx, hwx⟩ := hto_anchor x hx
  obtain ⟨wy, hwy⟩ := hto_anchor y hy
  refine ⟨wx.append wy.reverse, fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
  rcases hz with h1 | h2
  · exact hwx z h1
  · have := List.mem_of_mem_tail h2
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
    exact hwy z this

/-- **Four pairwise vertex-disjoint paths to the 4 corners `Ω` in `W`** from any four coordinates
`(r_top, c_left)`, `(r_top, c_right)`, `(r_bot, c_right)`, `(r_bot, c_left)` satisfying
`1 ≤ r_top < r_bot ≤ h - 2`, `2 ≤ c_left`, `c_left + 2 ≤ c_right ≤ 2 * h - 3` (even `h ≥ 20`). -/
private lemma four_disjoint_corner_paths {G : Graph} {h : ℕ} (hh : 20 ≤ h) (heven : Even h)
    (W : Wall G h h)
    (r_top r_bot c_left c_right : ℕ)
    (hrt : 1 ≤ r_top) (hrtb : r_top < r_bot) (hrb : r_bot + 1 < h)
    (hcl : 2 ≤ c_left) (hclr : c_left + 1 < c_right) (hcr : c_right + 2 < 2 * h) :
    ∃ (P : Fin 4 → Set ℕ) (start : Fin 4 → ℕ),
      start 0 = W.subdiv.vertMap (gridVertex (2 * h) r_top c_left) ∧
      start 1 = W.subdiv.vertMap (gridVertex (2 * h) r_top c_right) ∧
      start 2 = W.subdiv.vertMap (gridVertex (2 * h) r_bot c_right) ∧
      start 3 = W.subdiv.vertMap (gridVertex (2 * h) r_bot c_left) ∧
      (∀ t : Fin 4, ∃ w : W.compassGraph.adj.Walk (start t) (W.corner t), ∀ z ∈ w.support, z ∈ P t) ∧
      (∀ t₁ t₂ : Fin 4, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂)) := by
  have hmod2 : h % 2 = 0 := by obtain ⟨k, hk⟩ := heven; wr_omega
  -- Define 4 pairwise-disjoint elementary coordinate boxes `Box 0..3`:
  let Box : Fin 4 → Set ℕ := fun t =>
    match t.1 with
    | 0 => {u | ∃ i j, u = gridVertex (2 * h) i j ∧ i < h ∧ j < 2 * h ∧ isElemWallCorner h h i j = false ∧
              ((i = r_top ∧ j ≤ c_left) ∨ (i < r_top ∧ j ≤ 1))}
    | 1 => {u | ∃ i j, u = gridVertex (2 * h) i j ∧ i < h ∧ j < 2 * h ∧ isElemWallCorner h h i j = false ∧
              ((i = r_top ∧ c_right ≤ j) ∨ (i < r_top ∧ 2 * h - 2 ≤ j))}
    | 2 => {u | ∃ i j, u = gridVertex (2 * h) i j ∧ i < h ∧ j < 2 * h ∧ isElemWallCorner h h i j = false ∧
              ((i = r_bot ∧ c_right ≤ j) ∨ (r_bot < i ∧ 2 * h - 2 ≤ j))}
    | _ => {u | ∃ i j, u = gridVertex (2 * h) i j ∧ i < h ∧ j < 2 * h ∧ isElemWallCorner h h i j = false ∧
              ((i = r_bot ∧ j ≤ c_left) ∨ (r_bot < i ∧ j ≤ 1))}
  have hBox_sub : ∀ t u, u ∈ Box t → u ∈ elemWallVerts h h := by
    intro t u hu
    fin_cases t <;> rcases hu with ⟨i, j, rfl, hi, hj, hnc, _⟩ <;> exact gridVertex_mem_elemWallVerts hi hj hnc
  have hBox_disj : ∀ t₁ t₂ : Fin 4, t₁ ≠ t₂ → Disjoint (Box t₁) (Box t₂) := by
    intro t₁ t₂ hne
    rw [Set.disjoint_left]
    intro u hu1 hu2
    fin_cases t₁ <;> fin_cases t₂
    all_goals first
      | exact hne rfl
      | (rcases hu1 with ⟨i₁, j₁, rfl, _, hj₁, _, h1⟩; rcases hu2 with ⟨i₂, j₂, heq, _, hj₂, _, h2⟩;
         obtain ⟨rfl, rfl⟩ := gridVertex_inj hj₁ hj₂ heq;
         rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> wr_omega)
  let P (t : Fin 4) : Set ℕ :=
    {x | (∃ u ∈ Box t, x = W.subdiv.vertMap u) ∨
         (∃ u ∈ Box t, ∃ v ∈ Box t, (elemWallAdj h h).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).verts)}
  have hP_disj : ∀ t₁ t₂ : Fin 4, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂) := fun t₁ t₂ hne =>
    wall_sub_disjoint_of_elem_disjoint W (hBox_sub t₁) (hBox_sub t₂) (hBox_disj t₁ t₂ hne)
  -- Build the 4 elementary walks inside `Box 0..3`:
  have hnc_int : ∀ i j, 1 ≤ i → i + 1 < h → j < 2 * h → isElemWallCorner h h i j = false := by
    intro i j _ _ _
    rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]; exact ⟨by wr_omega, by wr_omega⟩
  have hw0 : ∃ w : (elemWallAdj h h).Walk (gridVertex (2 * h) r_top c_left) (elemWallCorner h h 0),
      ∀ u ∈ w.support, u ∈ Box 0 := by
    dsimp only [elemWallCorner]
    obtain ⟨wh, hwh⟩ := elemWall_horiz_walk (h := h) (r := h) r_top ((r_top - 1) % 2) c_left (by wr_omega) (by wr_omega) (by wr_omega)
      (fun j' _ _ => hnc_int r_top j' hrt (by wr_omega) (by wr_omega))
    obtain ⟨wz, hwz⟩ := elemWall_zigzag_walk (h := h) (r := h) 0 (by wr_omega) 0 r_top (by wr_omega) (by wr_omega)
      (fun i j _ _ hj _ _ => by
        rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]
        refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega)
    have h1 : 2 * 0 + 0 % 2 = 0 := by wr_omega
    have h2 : (if 0 = r_top then 2 * 0 + 0 % 2 else 2 * 0 + (r_top - 1) % 2) = (r_top - 1) % 2 := by
      have hne : ¬ (0 = r_top) := by wr_omega
      simp [hne]
    refine ⟨wh.reverse.append (wz.copy (by rw [h1]) (by rw [h2])).reverse, fun u hu => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hu
    rcases hu with ha | hb
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ha
      obtain ⟨j', _, hj2, rfl⟩ := hwh u ha
      exact ⟨r_top, j', rfl, by wr_omega, by wr_omega, hnc_int r_top j' hrt (by wr_omega) (by wr_omega), Or.inl ⟨rfl, hj2⟩⟩
    · have := List.mem_of_mem_tail hb
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at this
      obtain ⟨i', j', _, hi2, hj', hnc', rfl⟩ := hwz u this
      refine ⟨i', j', rfl, by wr_omega, by wr_omega, hnc', ?_⟩
      by_cases he : i' = r_top
      · exact Or.inl ⟨he, by wr_omega⟩
      · exact Or.inr ⟨by wr_omega, by wr_omega⟩
  have hw1 : ∃ w : (elemWallAdj h h).Walk (gridVertex (2 * h) r_top c_right) (elemWallCorner h h 1),
      ∀ u ∈ w.support, u ∈ Box 1 := by
    dsimp only [elemWallCorner]
    obtain ⟨wh, hwh⟩ := elemWall_horiz_walk (h := h) (r := h) r_top c_right (2 * (h - 1) + (r_top - 1) % 2)
      (by wr_omega) (by wr_omega) (by wr_omega) (fun j' _ _ => hnc_int r_top j' hrt (by wr_omega) (by wr_omega))
    obtain ⟨wz, hwz⟩ := elemWall_zigzag_walk (h := h) (r := h) (h - 1) (by wr_omega) 0 r_top (by wr_omega) (by wr_omega)
      (fun i j _ _ hj hne1 _ => by
        rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]
        refine ⟨fun ⟨ha, hb⟩ => hne1 ⟨ha, by wr_omega⟩, fun ⟨ha, _⟩ => by wr_omega⟩)
    have h1 : 2 * (h - 1) + 0 % 2 = 2 * h - 2 := by wr_omega
    have h2 : (if 0 = r_top then 2 * (h - 1) + 0 % 2 else 2 * (h - 1) + (r_top - 1) % 2) =
        2 * (h - 1) + (r_top - 1) % 2 := by
      have hne : ¬ (0 = r_top) := by wr_omega
      simp [hne]
    refine ⟨wh.append (wz.copy (by rw [h1]) (by rw [h2])).reverse, fun u hu => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hu
    rcases hu with ha | hb
    · obtain ⟨j', hj1, _, rfl⟩ := hwh u ha
      exact ⟨r_top, j', rfl, by wr_omega, by wr_omega, hnc_int r_top j' hrt (by wr_omega) (by wr_omega), Or.inl ⟨rfl, hj1⟩⟩
    · have := List.mem_of_mem_tail hb
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at this
      obtain ⟨i', j', _, hi2, hj', hnc', rfl⟩ := hwz u this
      refine ⟨i', j', rfl, by wr_omega, by wr_omega, hnc', ?_⟩
      by_cases he : i' = r_top
      · exact Or.inl ⟨he, by wr_omega⟩
      · exact Or.inr ⟨by wr_omega, by wr_omega⟩
  have hw2 : ∃ w : (elemWallAdj h h).Walk (gridVertex (2 * h) r_bot c_right) (elemWallCorner h h 2),
      ∀ u ∈ w.support, u ∈ Box 2 := by
    dsimp only [elemWallCorner]
    obtain ⟨wh, hwh⟩ := elemWall_horiz_walk (h := h) (r := h) r_bot c_right (2 * (h - 1) + r_bot % 2)
      (by wr_omega) (by wr_omega) (by wr_omega) (fun j' _ _ => hnc_int r_bot j' (by wr_omega) hrb (by wr_omega))
    obtain ⟨wz, hwz⟩ := elemWall_zigzag_walk (h := h) (r := h) (h - 1) (by wr_omega) r_bot (h - 1) (by wr_omega) (by wr_omega)
      (fun i j _ _ hj _ hne2 => by
        rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]
        refine ⟨fun ⟨ha, _⟩ => by wr_omega, fun ⟨ha, hb⟩ => hne2 ⟨ha, by wr_omega, by wr_omega⟩⟩)
    have h2 : (if r_bot = h - 1 then 2 * (h - 1) + r_bot % 2 else 2 * (h - 1) + (h - 1 - 1) % 2) =
        (if h % 2 = 0 then 2 * h - 2 else 2 * h - 1) := by
      have hne : ¬ (r_bot = h - 1) := by wr_omega
      simp only [hne, hmod2, ↓reduceIte]; wr_omega
    refine ⟨wh.append (wz.copy rfl (by rw [h2])), fun u hu => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hu
    rcases hu with ha | hb
    · obtain ⟨j', hj1, _, rfl⟩ := hwh u ha
      exact ⟨r_bot, j', rfl, by wr_omega, by wr_omega, hnc_int r_bot j' (by wr_omega) hrb (by wr_omega), Or.inl ⟨rfl, hj1⟩⟩
    · have := List.mem_of_mem_tail hb
      rw [SimpleGraph.Walk.support_copy] at this
      obtain ⟨i', j', hi1, hi2, hj', hnc', rfl⟩ := hwz u this
      refine ⟨i', j', rfl, by wr_omega, by wr_omega, hnc', ?_⟩
      by_cases he : i' = r_bot
      · exact Or.inl ⟨he, by wr_omega⟩
      · exact Or.inr ⟨by wr_omega, by wr_omega⟩
  have hw3 : ∃ w : (elemWallAdj h h).Walk (gridVertex (2 * h) r_bot c_left) (elemWallCorner h h 3),
      ∀ u ∈ w.support, u ∈ Box 3 := by
    dsimp only [elemWallCorner]
    obtain ⟨wh, hwh⟩ := elemWall_horiz_walk (h := h) (r := h) r_bot (r_bot % 2) c_left
      (by wr_omega) (by wr_omega) (by wr_omega) (fun j' _ _ => hnc_int r_bot j' (by wr_omega) hrb (by wr_omega))
    obtain ⟨wz, hwz⟩ := elemWall_zigzag_walk (h := h) (r := h) 0 (by wr_omega) r_bot (h - 1) (by wr_omega) (by wr_omega)
      (fun i j _ _ hj _ _ => by
        rw [isElemWallCorner_eq_false_iff]; simp only [hmod2, ↓reduceIte]
        refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega)
    have h1 : 2 * 0 + r_bot % 2 = r_bot % 2 := by wr_omega
    have h2 : (if r_bot = h - 1 then 2 * 0 + r_bot % 2 else 2 * 0 + (h - 1 - 1) % 2) =
        (if h % 2 = 0 then 0 else 1) := by
      have hne : ¬ (r_bot = h - 1) := by wr_omega
      simp only [hne, hmod2, ↓reduceIte]; wr_omega
    refine ⟨wh.reverse.append (wz.copy (by rw [h1]) (by rw [h2])), fun u hu => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hu
    rcases hu with ha | hb
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ha
      obtain ⟨j', _, hj2, rfl⟩ := hwh u ha
      exact ⟨r_bot, j', rfl, by wr_omega, by wr_omega, hnc_int r_bot j' (by wr_omega) hrb (by wr_omega), Or.inl ⟨rfl, hj2⟩⟩
    · have := List.mem_of_mem_tail hb
      rw [SimpleGraph.Walk.support_copy] at this
      obtain ⟨i', j', hi1, hi2, hj', hnc', rfl⟩ := hwz u this
      refine ⟨i', j', rfl, by wr_omega, by wr_omega, hnc', ?_⟩
      by_cases he : i' = r_bot
      · exact Or.inl ⟨he, by wr_omega⟩
      · exact Or.inr ⟨by wr_omega, by wr_omega⟩
  let start : Fin 4 → ℕ := fun t =>
    match t.1 with
    | 0 => W.subdiv.vertMap (gridVertex (2 * h) r_top c_left)
    | 1 => W.subdiv.vertMap (gridVertex (2 * h) r_top c_right)
    | 2 => W.subdiv.vertMap (gridVertex (2 * h) r_bot c_right)
    | _ => W.subdiv.vertMap (gridVertex (2 * h) r_bot c_left)
  refine ⟨P, start, rfl, rfl, rfl, rfl, fun t => ?_, hP_disj⟩
  fin_cases t
  · obtain ⟨w, hw⟩ := hw0; exact lift_elemWallWalk W (hBox_sub 0) w hw
  · obtain ⟨w, hw⟩ := hw1; exact lift_elemWallWalk W (hBox_sub 1) w hw
  · obtain ⟨w, hw⟩ := hw2; exact lift_elemWallWalk W (hBox_sub 2) w hw
  · obtain ⟨w, hw⟩ := hw3; exact lift_elemWallWalk W (hBox_sub 3) w hw

/-- Any connected set `U ⊆ W.compassVerts` containing the 4 start vertices of `four_disjoint_corner_paths`
must intersect any 4-linked bag `Z` of `W.compassSociety`. -/
private lemma connected_with_four_paths_meets_Z {G : Graph} (hG : G.IsValid) {h : ℕ}
    (hh : 20 ≤ h) (W : Wall G h h) {Z : Finset ℕ}
    (hZ : IsLinkedBag W.compassSociety.graph W.compassSociety.sites.toFinset Z 4)
    {U : Set ℕ} (hU_conn : ∀ x ∈ U, ∀ y ∈ U, ∃ w : W.compassGraph.adj.Walk x y, ∀ z ∈ w.support, z ∈ U)
    {P : Fin 4 → Set ℕ} {start : Fin 4 → ℕ}
    (hstart : ∀ t : Fin 4, start t ∈ U)
    (hP_walk : ∀ t : Fin 4, ∃ w : W.compassGraph.adj.Walk (start t) (W.corner t), ∀ z ∈ w.support, z ∈ P t)
    (hP_disj : ∀ t₁ t₂ : Fin 4, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂)) :
    ∃ z ∈ U, z ∈ Z := by
  by_contra hnone
  push Not at hnone
  have hcomp_valid := W.compassGraph_isValid hG
  have hwalk_start_lt : ∀ {a b : ℕ} (w : W.compassGraph.adj.Walk a b),
      b < W.compassGraph.n → a < W.compassGraph.n := by
    intro a b w hb
    cases w with
    | nil => exact hb
    | cons hadj _ => exact (hcomp_valid.adj_lt hadj).1
  have hs0_lt : start 0 < W.compassGraph.n := by
    obtain ⟨w0, _⟩ := hP_walk 0
    exact hwalk_start_lt w0 (W.corner_lt (by wr_omega) (by wr_omega) 0)
  have hU_lt : ∀ u ∈ U, u < W.compassGraph.n := fun u hu => by
    obtain ⟨w, _⟩ := hU_conn u hu (start 0) (hstart 0)
    exact hwalk_start_lt w hs0_lt
  let s0 := start 0
  have hs0 : s0 < W.compassGraph.n ∧ s0 ∉ Z := ⟨hs0_lt, hnone s0 (hstart 0)⟩
  have hreach_U : ∀ u (hu : u ∈ U),
      (W.compassGraph.adj.induce {v | v < W.compassGraph.n ∧ v ∉ Z}).Reachable
        ⟨s0, hs0⟩ ⟨u, hU_lt u hu, hnone u hu⟩ := by
    intro u hu
    obtain ⟨w, hw⟩ := hU_conn s0 (hstart 0) u hu
    suffices ∀ {a b : ℕ} (q : W.compassGraph.adj.Walk a b) (hq : ∀ x ∈ q.support, x ∈ U),
        (W.compassGraph.adj.induce {v | v < W.compassGraph.n ∧ v ∉ Z}).Reachable
          ⟨a, hU_lt a (hq a (SimpleGraph.Walk.start_mem_support q)), hnone a (hq a (SimpleGraph.Walk.start_mem_support q))⟩
          ⟨b, hU_lt b (hq b (SimpleGraph.Walk.end_mem_support q)), hnone b (hq b (SimpleGraph.Walk.end_mem_support q))⟩ from
      this w hw
    intro a b q
    induction q with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons a c b hac rest ih =>
      intro hq
      have haU : a ∈ U := hq a (by simp)
      have hcU : c ∈ U := hq c (by simp)
      have hstep : (W.compassGraph.adj.induce {v | v < W.compassGraph.n ∧ v ∉ Z}).Adj
          ⟨a, hU_lt a haU, hnone a haU⟩ ⟨c, hU_lt c hcU, hnone c hcU⟩ := hac
      exact hstep.reachable.trans (ih (fun x hx => hq x (List.mem_cons_of_mem a hx)))
  have hfirst_Z : ∀ {a b : ℕ} (q : W.compassGraph.adj.Walk a b)
      (ha_lt : a < W.compassGraph.n) (haZ : a ∉ Z), b ∈ Z →
      ∃ z ∈ q.support, z ∈ Z ∧ ∃ w' : ℕ, ∃ hw' : w' < W.compassGraph.n ∧ w' ∉ Z,
        (W.compassGraph.adj.induce {v | v < W.compassGraph.n ∧ v ∉ Z}).Reachable ⟨a, ha_lt, haZ⟩ ⟨w', hw'⟩ ∧
        W.compassGraph.adj.Adj w' z := by
    intro a b q
    induction q with
    | nil => intro _ ha hb; exact absurd hb ha
    | @cons a c b hac rest ih =>
      intro ha_lt haZ hbZ
      by_cases hcZ : c ∈ Z
      · exact ⟨c, by simp, hcZ, a, ⟨ha_lt, haZ⟩, SimpleGraph.Reachable.refl _, hac⟩
      · have hc_lt : c < W.compassGraph.n := (hcomp_valid.adj_lt hac).2
        obtain ⟨z, hz_sup, hzZ, w', hw', hr, hadj⟩ := ih hc_lt hcZ hbZ
        have hstep : (W.compassGraph.adj.induce {v | v < W.compassGraph.n ∧ v ∉ Z}).Adj
            ⟨a, ha_lt, haZ⟩ ⟨c, hc_lt, hcZ⟩ := hac
        exact ⟨z, List.mem_cons_of_mem a hz_sup, hzZ, w', hw', hstep.reachable.trans hr, hadj⟩
  have hpick : ∀ t : Fin 4, ∃ z ∈ P t, z ∈ omittedCompNbrs W.compassGraph Z s0 := by
    intro t
    obtain ⟨wt, hwt⟩ := hP_walk t
    have hct_Z : W.corner t ∈ Z := hZ.1 (List.mem_toFinset.mpr (by
      fin_cases t <;> simp [Wall.compassSociety, Wall.cornerList]))
    obtain ⟨z, hz_sup, hzZ, w', hw', hr, hadj⟩ := hfirst_Z wt (hU_lt _ (hstart t)) (hnone _ (hstart t)) hct_Z
    refine ⟨z, hwt z hz_sup, (mem_omittedCompNbrs_iff hs0).mpr ⟨hzZ, w', hw',
      (hreach_U (start t) (hstart t)).trans hr, hadj⟩⟩
  let zf : Fin 4 → ℕ := fun t => (hpick t).choose
  have hzf_P : ∀ t, zf t ∈ P t := fun t => (hpick t).choose_spec.1
  have hzf_nbr : ∀ t, zf t ∈ omittedCompNbrs W.compassGraph Z s0 := fun t => (hpick t).choose_spec.2
  have hzf_inj : Function.Injective zf := fun t₁ t₂ heq => by
    by_contra hne
    exact Set.disjoint_left.mp (hP_disj t₁ t₂ hne) (hzf_P t₁) (heq ▸ hzf_P t₂)
  have h4_le : 4 ≤ (omittedCompNbrs W.compassGraph Z s0).card := by
    calc 4 = (Finset.univ.image zf).card := by rw [Finset.card_image_of_injective _ hzf_inj, Finset.card_fin]
      _ ≤ (omittedCompNbrs W.compassGraph Z s0).card := Finset.card_le_card fun x hx => by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact hzf_nbr t
  have hlt4 := hZ.2.2.1 s0 hs0.1 hs0.2
  dsimp only [Wall.compassSociety] at hlt4
  wr_omega

/-- Every cycle `wallRingVerts W k` (`1 ≤ k ≤ 4`) intersects `Z`. -/
private lemma wallRingVerts_meets_Z {G : Graph} (hG : G.IsValid) {h : ℕ}
    (hh : 20 ≤ h) (heven : Even h) (W : Wall G h h) {Z : Finset ℕ}
    (hZ : IsLinkedBag W.compassSociety.graph W.compassSociety.sites.toFinset Z 4)
    {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ∃ z ∈ wallRingVerts W k, z ∈ Z := by
  obtain ⟨P, start, hs0, hs1, hs2, hs3, hPw, hPd⟩ :=
    four_disjoint_corner_paths hh heven W k (h - 1 - k) (2 * k) (2 * (h - 1 - k) + 1)
      hk1 (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
  exact connected_with_four_paths_meets_Z hG hh W hZ (wallRingVerts_connected hh W hk1 hk4)
    (fun t => by
      fin_cases t
      · dsimp; rw [hs0]; exact Or.inl ⟨_, ⟨k, 2 * k, rfl, Or.inl ⟨rfl, le_rfl, by wr_omega⟩⟩, rfl⟩
      · dsimp; rw [hs1]; exact Or.inl ⟨_, ⟨k, 2 * (h - 1 - k) + 1, rfl, Or.inl ⟨rfl, by wr_omega, le_rfl⟩⟩, rfl⟩
      · dsimp; rw [hs2]; exact Or.inl ⟨_, ⟨h - 1 - k, 2 * (h - 1 - k) + 1, rfl, Or.inr (Or.inl ⟨rfl, by wr_omega, le_rfl⟩)⟩, rfl⟩
      · dsimp; rw [hs3]; exact Or.inl ⟨_, ⟨h - 1 - k, 2 * k, rfl, Or.inr (Or.inl ⟨rfl, le_rfl, by wr_omega⟩)⟩, rfl⟩)
    hPw hPd

/-- **Cycle-crossing lemma:**
For `1 ≤ k ≤ 4` and a flat wall `W` (`h ≥ 20`), EVERY walk in `W.compassGraph` from
`W.perimeterVerts` to `wallInnerVerts W` must visit a vertex of `wallRingVerts W k`. -/
private lemma walk_per_to_inner_hits_ring {G : Graph} (hG : G.IsValid) {h : ℕ}
    (hh : 20 ≤ h) (W : Wall G h h) (hflat : W.IsFlat)
    {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {a b : ℕ} (ha : a ∈ W.perimeterVerts) (hb : b ∈ wallInnerVerts W)
    (w : W.compassGraph.adj.Walk a b) :
    ∃ v ∈ w.support, v ∈ wallRingVerts W k := by
  classical
  -- Classify every `v ∈ W.verts` as `isIn k v` (strictly inside cycle `k`) vs not.
  let elemIn : Set ℕ := {u | ∃ i j, u = gridVertex (2 * h) i j ∧ insideRingCoord h k i j}
  let elemOut : Set ℕ := {u | ∃ i j, u = gridVertex (2 * h) i j ∧ i < h ∧ j < 2 * h ∧
    isElemWallCorner h h i j = false ∧ outsideRingCoord h k i j}
  -- Helper: every `u ∈ elemWallVerts h h` lies in `elemOut`, `elemRingVerts h k`, or `elemIn`.
  have htrich : ∀ u ∈ elemWallVerts h h, u ∈ elemOut ∨ u ∈ elemRingVerts h k ∨ u ∈ elemIn := by
    intro u hu
    obtain ⟨i, j, rfl, hi, hj, hnc⟩ := mem_elemWallVerts_iff.mp hu
    by_cases hout : outsideRingCoord h k i j
    · exact Or.inl ⟨i, j, rfl, hi, hj, hnc, hout⟩
    · by_cases hin : insideRingCoord h k i j
      · exact Or.inr (Or.inr ⟨i, j, rfl, hin⟩)
      · right; left; refine ⟨i, j, rfl, ?_⟩
        dsimp only [outsideRingCoord, insideRingCoord, ringCoord] at hout hin ⊢
        wr_omega
  -- Helper: NO `elemWallAdj h h` edge joins `elemOut` directly to `elemIn`!
  have hno_elem_jump : ∀ u ∈ elemOut, ∀ v ∈ elemIn, ¬ (elemWallAdj h h).Adj u v := by
    rintro u ⟨i₁, j₁, rfl, _, hj₁, _, hout⟩ v ⟨i₂, j₂, rfl, hin⟩ hadj
    rcases hadj with ⟨a₁, b₁, a₂, b₂, h1, h2, _, hb₁, _, hb₂, _, _, hdir⟩
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hj₁ hb₁ h1
    obtain ⟨rfl, rfl⟩ := gridVertex_inj (by dsimp [insideRingCoord] at hin; wr_omega) hb₂ h2
    dsimp only [outsideRingCoord, insideRingCoord] at hout hin
    rcases hdir with ⟨rfl, h | h⟩ | ⟨rfl, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> wr_omega
  -- Helper: NO single brick `(a, b)` meets both `elemOut` and `elemIn`!
  have hno_brick_jump : ∀ a b, a + 1 < h → b + 1 < h →
      ∀ u ∈ elemWallBrickVerts h a b, ∀ v ∈ elemWallBrickVerts h a b,
      u ∈ elemOut → v ∈ elemIn → False := by
    intro a b ha hb u hu v hv ⟨i₁, j₁, hu_eq, _, hj₁, _, hout⟩ ⟨i₂, j₂, hv_eq, hin⟩
    obtain ⟨r₁, c₁, hc1, hr1_a, hc1_lo, hc1_hi⟩ := mem_elemWallBrickVerts_iff.mp (hu_eq ▸ hu)
    obtain ⟨r₂, c₂, hc2, hr2_a, hc2_lo, hc2_hi⟩ := mem_elemWallBrickVerts_iff.mp (hv_eq ▸ hv)
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hj₁ (by wr_omega) hc1
    obtain ⟨rfl, rfl⟩ := gridVertex_inj (by dsimp [insideRingCoord] at hin; wr_omega) (by wr_omega) hc2
    dsimp only [outsideRingCoord, insideRingCoord] at hout hin
    wr_omega
  let strictIn : Set ℕ :=
    {x | x ∉ wallRingVerts W k ∧
         ((∃ u ∈ elemIn, x = W.subdiv.vertMap u) ∨
          (∃ u ∈ elemWallVerts h h, ∃ v ∈ elemWallVerts h h, (elemWallAdj h h).Adj u v ∧
            (u ∈ elemIn ∨ v ∈ elemIn) ∧ x ∈ (W.subdiv.edgePath s(u, v)).verts))}
  have hsub_elemIn : ∀ u ∈ elemIn, u ∈ elemWallVerts h h := by
    rintro u ⟨i, j, rfl, hin⟩
    dsimp only [insideRingCoord] at hin
    exact gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (by
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega)
  have hsub_elemOut : ∀ u ∈ elemOut, u ∈ elemWallVerts h h := by
    rintro u ⟨i, j, rfl, hi, hj, hnc, _⟩; exact gridVertex_mem_elemWallVerts hi hj hnc
  -- Helper: any `x ∈ W.verts` belongs to `strictIn`, `wallRingVerts W k`, or `strictOut` (where
  -- `strictOut` = `vertMap` of `elemOut` or `edgePath` with at least one end in `elemOut` and not
  -- on cycle)!
  -- Specifically, show:
  -- (a) `a ∈ W.perimeterVerts → a ∉ strictIn` (and `a ∉ wallRingVerts W k`),
  -- (b) `b ∈ wallInnerVerts W → b ∈ strictIn`,
  -- (c) NO `W`-edge connects `W.verts \ (strictIn ∪ wallRingVerts W k)` to `strictIn`!
  -- (d) NO `W`-path connects `W.verts \ (strictIn ∪ wallRingVerts W k)` to `strictIn`!
  have hcarrier_elem : ∀ x ∈ W.verts,
      (∃ u ∈ elemWallVerts h h, x = W.subdiv.vertMap u) ∨
      (∃ u ∈ elemWallVerts h h, ∃ v ∈ elemWallVerts h h,
        (elemWallAdj h h).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner) := by
    intro x hx
    rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hx⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · have hval := W.subdiv.edgePath_valid u hu v hv hadj
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases h0 : idx = 0
      · subst h0
        have hf : (W.subdiv.edgePath s(u, v)).verts[0]'hidx = (W.subdiv.edgePath s(u, v)).first := by
          have : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
            cases l with | nil => simp at hl | cons _ _ => rfl
          exact this _ hidx
        rcases hval.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl ⟨u, hu, hf.trans h1⟩
        · exact Or.inl ⟨v, hv, hf.trans h1⟩
      · by_cases hl : idx + 1 = (W.subdiv.edgePath s(u, v)).verts.length
        · have hlast : (W.subdiv.edgePath s(u, v)).verts[idx]'hidx = (W.subdiv.edgePath s(u, v)).last := by
            have hne' := hval.1.1
            have hgl : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
              induction l with | nil => exact absurd rfl hl | cons c cs ih =>
                cases cs with | nil => rfl | cons d ds => exact ih (by simp)
            have heq_i : idx = (W.subdiv.edgePath s(u, v)).verts.length - 1 := by wr_omega
            change _ = (W.subdiv.edgePath s(u, v)).verts.getLastD 0
            rw [← hgl _ hne', List.getLast_eq_getElem hne']; congr 1
          rcases hval.2 with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inl ⟨v, hv, hlast.trans h2⟩
          · exact Or.inl ⟨u, hu, hlast.trans h2⟩
        · right
          have hk' : idx - 1 < (W.subdiv.edgePath s(u, v)).verts.tail.dropLast.length := by
            rw [List.length_dropLast, List.length_tail]; wr_omega
          have hget : (W.subdiv.edgePath s(u, v)).verts.tail.dropLast[idx - 1]'hk' =
              (W.subdiv.edgePath s(u, v)).verts[idx]'hidx := by
            rw [List.getElem_dropLast, List.getElem_tail]; congr 1; wr_omega
          exact ⟨u, hu, v, hv, hadj, hget ▸ List.getElem_mem hk'⟩
  -- For any `x ∈ strictIn`, `x` is NEVER in `W.perimeterVerts` and NEVER on a brick with a `strictOut` vertex!
  have hstrictIn_elem : ∀ x, x ∈ strictIn →
      (∃ u ∈ elemIn, x = W.subdiv.vertMap u) ∨
      (∃ u ∈ elemWallVerts h h, ∃ v ∈ elemWallVerts h h, (elemWallAdj h h).Adj u v ∧
        (u ∈ elemIn ∨ v ∈ elemIn) ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner) := by
    intro x ⟨hnotR, hcase⟩
    rcases hcase with h1 | ⟨u, hu, v, hv, hadj, hin, hxv⟩
    · exact Or.inl h1
    · rcases hcarrier_elem x (Or.inr ⟨u, hu, v, hv, hadj, hxv⟩) with ⟨w, hw, rfl⟩ | ⟨u', hu', v', hv', ha', hxin⟩
      · -- `vertMap w ∈ (edgePath s(u, v)).verts` implies `w = u ∨ w = v`!
        have hwu : w = u ∨ w = v := by
          by_contra hne; push Not at hne
          have hval := W.subdiv.edgePath_valid u hu v hv hadj
          obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hxv
          have h0 : idx ≠ 0 := by
            intro h0; subst h0
            have hf : (W.subdiv.edgePath s(u, v)).verts[0]'hidx = (W.subdiv.edgePath s(u, v)).first := by
              have : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
                cases l with | nil => simp at hl | cons _ _ => rfl
              exact this _ hidx
            rcases hval.2 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hne.1 (W.subdiv.vertMap_inj w hw u hu (heq.symm.trans (hf.trans h1)))
            · exact hne.2 (W.subdiv.vertMap_inj w hw v hv (heq.symm.trans (hf.trans h1)))
          have hl : idx + 1 ≠ (W.subdiv.edgePath s(u, v)).verts.length := by
            intro hl
            have hlast : (W.subdiv.edgePath s(u, v)).verts[idx]'hidx = (W.subdiv.edgePath s(u, v)).last := by
              have hne' := hval.1.1
              have hgl : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
                induction l with | nil => exact absurd rfl hl | cons c cs ih =>
                  cases cs with | nil => rfl | cons d ds => exact ih (by simp)
              have heq_i : idx = (W.subdiv.edgePath s(u, v)).verts.length - 1 := by wr_omega
              change _ = (W.subdiv.edgePath s(u, v)).verts.getLastD 0
              rw [← hgl _ hne', List.getLast_eq_getElem hne']; congr 1
            rcases hval.2 with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hne.2 (W.subdiv.vertMap_inj w hw v hv (heq.symm.trans (hlast.trans h2)))
            · exact hne.1 (W.subdiv.vertMap_inj w hw u hu (heq.symm.trans (hlast.trans h2)))
          have hk' : idx - 1 < (W.subdiv.edgePath s(u, v)).verts.tail.dropLast.length := by
            rw [List.length_dropLast, List.length_tail]; wr_omega
          have hget : (W.subdiv.edgePath s(u, v)).verts.tail.dropLast[idx - 1]'hk' =
              (W.subdiv.edgePath s(u, v)).verts[idx]'hidx := by
            rw [List.getElem_dropLast, List.getElem_tail]; congr 1; wr_omega
          exact W.subdiv.inner_disjoint_verts u hu v hv hadj w hw (heq ▸ hget ▸ List.getElem_mem hk')
        -- Since `w ∈ {u, v}` and one of `{u, v}` is in `elemIn` and `w ∉ elemRingVerts h k` (since `vertMap w ∉ wallRingVerts W k`),
        -- `w` MUST be in `elemIn` (cannot be in `elemOut` by `hno_elem_jump`)!
        rcases htrich w hw with hwOut | hwRing | hwIn
        · exfalso
          rcases hwu with rfl | rfl <;> rcases hin with h | h
          · exact hno_elem_jump w hwOut w h (by
              -- `w ∈ elemOut` and `w ∈ elemIn` is impossible!
              rcases hwOut with ⟨i1, j1, heq1, _, hj1, _, hout⟩
              rcases h with ⟨i2, j2, heq2, hin2⟩
              obtain ⟨rfl, rfl⟩ := gridVertex_inj hj1 (by dsimp [insideRingCoord] at hin2; wr_omega) (heq1.symm.trans heq2)
              dsimp only [outsideRingCoord, insideRingCoord] at hout hin2; wr_omega)
          · exact hno_elem_jump w hwOut v h hadj
          · exact hno_elem_jump w hwOut u h hadj.symm
          · rcases hwOut with ⟨i1, j1, heq1, _, hj1, _, hout⟩
            rcases h with ⟨i2, j2, heq2, hin2⟩
            obtain ⟨rfl, rfl⟩ := gridVertex_inj hj1 (by dsimp [insideRingCoord] at hin2; wr_omega) (heq1.symm.trans heq2)
            dsimp only [outsideRingCoord, insideRingCoord] at hout hin2; wr_omega
        · exact absurd (Or.inl ⟨w, hwRing, rfl⟩) hnotR
        · exact Or.inl ⟨w, hwIn, rfl⟩
      · have hsame : s(u', v') = s(u, v) := by
          by_contra hne
          exact W.subdiv.edgePath_disjoint u' hu' v' hv' ha' u hu v hv hadj hne x hxin hxv
        rw [Sym2.eq_iff] at hsame
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2; exact Or.inr ⟨u', hu', v', hv', ha', hin, hxin⟩
        · subst h1; subst h2; exact Or.inr ⟨u', hu', v', hv', ha', hin.symm, hxin⟩
  -- Dually, any `x ∈ W.verts \ (wallRingVerts W k ∪ strictIn)` is carried by `elemOut`!
  have hstrictOut_elem : ∀ x ∈ W.verts, x ∉ wallRingVerts W k → x ∉ strictIn →
      (∃ u ∈ elemOut, x = W.subdiv.vertMap u) ∨
      (∃ u ∈ elemWallVerts h h, ∃ v ∈ elemWallVerts h h, (elemWallAdj h h).Adj u v ∧
        (u ∈ elemOut ∨ v ∈ elemOut) ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner) := by
    intro x hxW hnotR hnotIn
    rcases hcarrier_elem x hxW with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hxin⟩
    · rcases htrich u hu with huOut | huRing | huIn
      · exact Or.inl ⟨u, huOut, rfl⟩
      · exact absurd (Or.inl ⟨u, huRing, rfl⟩) hnotR
      · exact absurd ⟨hnotR, Or.inl ⟨u, huIn, rfl⟩⟩ hnotIn
    · rcases htrich u hu with huOut | huRing | huIn
      · exact Or.inr ⟨u, hu, v, hv, hadj, Or.inl huOut, hxin⟩
      · rcases htrich v hv with hvOut | hvRing | hvIn
        · exact Or.inr ⟨u, hu, v, hv, hadj, Or.inr hvOut, hxin⟩
        · exact absurd (Or.inr ⟨u, huRing, v, hvRing, hadj, List.mem_of_mem_tail (List.mem_of_mem_dropLast hxin)⟩) hnotR
        · exact absurd ⟨hnotR, Or.inr ⟨u, hu, v, hv, hadj, Or.inr hvIn, List.mem_of_mem_tail (List.mem_of_mem_dropLast hxin)⟩⟩ hnotIn
      · exact absurd ⟨hnotR, Or.inr ⟨u, hu, v, hv, hadj, Or.inl huIn, List.mem_of_mem_tail (List.mem_of_mem_dropLast hxin)⟩⟩ hnotIn
  -- Show: no two vertices `x ∈ strictOut` and `y ∈ strictIn` lie on the same brick or both on perimeter,
  -- AND no edge of `W.compassGraph` joins `x ∈ strictOut` directly to `y ∈ strictIn`!
  have hper_not_in : ∀ x ∈ W.perimeterVerts, x ∉ strictIn := by
    intro x hxper hxIn
    have hper_sub_out : ∀ u ∈ elemWallOuterBoundary h h, u ∈ elemOut := by
      intro u hu
      obtain ⟨i, j, rfl, hi, hj, hnc, hcase⟩ := (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mp hu
      refine ⟨i, j, rfl, hi, hj, hnc, ?_⟩
      dsimp only [outsideRingCoord]
      rcases hcase with rfl | rfl | hj0 | hjl <;> wr_omega
    have hdisj_in_out : Disjoint elemOut elemIn := by
      rw [Set.disjoint_left]; rintro u ⟨i1, j1, rfl, _, hj1, _, hout⟩ ⟨i2, j2, heq, hin⟩
      obtain ⟨rfl, rfl⟩ := gridVertex_inj hj1 (by dsimp [insideRingCoord] at hin; wr_omega) heq
      dsimp only [outsideRingCoord, insideRingCoord] at hout hin; wr_omega
    rcases hstrictIn_elem x hxIn with ⟨u, huIn, rfl⟩ | ⟨u, hu, v, hv, hadj, huvIn, hxin⟩
    · rcases hxper with ⟨u', hu', heq⟩ | ⟨u', hu', v', hv', ha', hxv'⟩
      · exact Set.disjoint_left.mp hdisj_in_out (hper_sub_out u' hu')
          (W.subdiv.vertMap_inj u (hsub_elemIn u huIn) u' (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu') heq ▸ huIn)
      · have hval := W.subdiv.edgePath_valid u' (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu')
          v' (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hv') ha'
        -- `vertMap u` is on `edgePath s(u', v')`, so `u = u' ∨ u = v'`, impossible since `u ∈ elemIn`, `u', v' ∈ elemOut`!
        have : u = u' ∨ u = v' := by
          by_contra hne; push Not at hne
          obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hxv'
          have h0 : idx ≠ 0 := fun h0 => by
            subst h0
            have hf : (W.subdiv.edgePath s(u', v')).verts[0]'hidx = (W.subdiv.edgePath s(u', v')).first := by
              have : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
                cases l with | nil => simp at hl | cons _ _ => rfl
              exact this _ hidx
            rcases hval.2 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hne.1 (W.subdiv.vertMap_inj u (hsub_elemIn u huIn) u' (hsub_elemOut u' (hper_sub_out u' hu')) (heq.symm.trans (hf.trans h1)))
            · exact hne.2 (W.subdiv.vertMap_inj u (hsub_elemIn u huIn) v' (hsub_elemOut v' (hper_sub_out v' hv')) (heq.symm.trans (hf.trans h1)))
          have hl : idx + 1 ≠ (W.subdiv.edgePath s(u', v')).verts.length := fun hl => by
            have hlast : (W.subdiv.edgePath s(u', v')).verts[idx]'hidx = (W.subdiv.edgePath s(u', v')).last := by
              have hne' := hval.1.1
              have hgl : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
                induction l with | nil => exact absurd rfl hl | cons c cs ih =>
                  cases cs with | nil => rfl | cons d ds => exact ih (by simp)
              have heq_i : idx = (W.subdiv.edgePath s(u', v')).verts.length - 1 := by wr_omega
              change _ = (W.subdiv.edgePath s(u', v')).verts.getLastD 0
              rw [← hgl _ hne', List.getLast_eq_getElem hne']; congr 1
            rcases hval.2 with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hne.2 (W.subdiv.vertMap_inj u (hsub_elemIn u huIn) v' (hsub_elemOut v' (hper_sub_out v' hv')) (heq.symm.trans (hlast.trans h2)))
            · exact hne.1 (W.subdiv.vertMap_inj u (hsub_elemIn u huIn) u' (hsub_elemOut u' (hper_sub_out u' hu')) (heq.symm.trans (hlast.trans h2)))
          have hk' : idx - 1 < (W.subdiv.edgePath s(u', v')).verts.tail.dropLast.length := by
            rw [List.length_dropLast, List.length_tail]; wr_omega
          have hget : (W.subdiv.edgePath s(u', v')).verts.tail.dropLast[idx - 1]'hk' =
              (W.subdiv.edgePath s(u', v')).verts[idx]'hidx := by
            rw [List.getElem_dropLast, List.getElem_tail]; congr 1; wr_omega
          exact W.subdiv.inner_disjoint_verts u' (hsub_elemOut _ (hper_sub_out _ hu'))
            v' (hsub_elemOut _ (hper_sub_out _ hv')) ha' u (hsub_elemIn u huIn) (heq ▸ hget ▸ List.getElem_mem hk')
        rcases this with rfl | rfl
        · exact Set.disjoint_left.mp hdisj_in_out (hper_sub_out u hu') huIn
        · exact Set.disjoint_left.mp hdisj_in_out (hper_sub_out u hv') huIn
    · rcases hxper with ⟨u', hu', rfl⟩ | ⟨u', hu', v', hv', ha', hxv'⟩
      · exact W.subdiv.inner_disjoint_verts u hu v hv hadj u' (hsub_elemOut u' (hper_sub_out u' hu')) hxin
      · have hne_e : s(u, v) ≠ s(u', v') := fun heq => by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huvIn with h | h
          · exact Set.disjoint_left.mp hdisj_in_out (hper_sub_out u hu') h
          · exact Set.disjoint_left.mp hdisj_in_out (hper_sub_out v hv') h
          · exact Set.disjoint_left.mp hdisj_in_out (hper_sub_out u hv') h
          · exact Set.disjoint_left.mp hdisj_in_out (hper_sub_out v hu') h
        exact W.subdiv.edgePath_disjoint u hu v hv hadj u' (hsub_elemOut u' (hper_sub_out u' hu'))
          v' (hsub_elemOut v' (hper_sub_out v' hv')) ha' hne_e x hxin hxv'
  -- Helper: no `strictOut` and `strictIn` lie on the same brick!
  have hno_same_brick : ∀ x y, x ∈ W.verts → x ∉ wallRingVerts W k → x ∉ strictIn →
      y ∈ strictIn → ¬ W.OnSameBrick x y := by
    intro x y hxW hxR hxIn hyIn ⟨a, b, ha, hb, hxbr, hybr⟩
    have hmem_br_vert : ∀ z u, u ∈ elemWallVerts h h → z = W.subdiv.vertMap u →
        z ∈ W.brickVerts a b → u ∈ elemWallBrickVerts h a b := by
      intro z u hu rfl hzb
      rcases hzb with ⟨u', hu', heq⟩ | ⟨u', hu', v', hv', ha', hxv'⟩
      · rwa [W.subdiv.vertMap_inj u hu u' (elemWallBrickVerts_subset_verts ha hb hu') heq]
      · have hval := W.subdiv.edgePath_valid u' (elemWallBrickVerts_subset_verts ha hb hu')
          v' (elemWallBrickVerts_subset_verts ha hb hv') ha'
        by_contra hnot
        have hne1 : u ≠ u' := fun h => hnot (h ▸ hu')
        have hne2 : u ≠ v' := fun h => hnot (h ▸ hv')
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hxv'
        have h0 : idx ≠ 0 := fun h0 => by
          subst h0
          have hf : (W.subdiv.edgePath s(u', v')).verts[0]'hidx = (W.subdiv.edgePath s(u', v')).first := by
            have : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
              cases l with | nil => simp at hl | cons _ _ => rfl
            exact this _ hidx
          rcases hval.2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne1 (W.subdiv.vertMap_inj u hu u' (elemWallBrickVerts_subset_verts ha hb hu') (heq.symm.trans (hf.trans h1)))
          · exact hne2 (W.subdiv.vertMap_inj u hu v' (elemWallBrickVerts_subset_verts ha hb hv') (heq.symm.trans (hf.trans h1)))
        have hl : idx + 1 ≠ (W.subdiv.edgePath s(u', v')).verts.length := fun hl => by
          have hlast : (W.subdiv.edgePath s(u', v')).verts[idx]'hidx = (W.subdiv.edgePath s(u', v')).last := by
            have hne' := hval.1.1
            have hgl : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
              induction l with | nil => exact absurd rfl hl | cons c cs ih =>
                cases cs with | nil => rfl | cons d ds => exact ih (by simp)
            have heq_i : idx = (W.subdiv.edgePath s(u', v')).verts.length - 1 := by wr_omega
            change _ = (W.subdiv.edgePath s(u', v')).verts.getLastD 0
            rw [← hgl _ hne', List.getLast_eq_getElem hne']; congr 1
          rcases hval.2 with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hne2 (W.subdiv.vertMap_inj u hu v' (elemWallBrickVerts_subset_verts ha hb hv') (heq.symm.trans (hlast.trans h2)))
          · exact hne1 (W.subdiv.vertMap_inj u hu u' (elemWallBrickVerts_subset_verts ha hb hu') (heq.symm.trans (hlast.trans h2)))
        have hk' : idx - 1 < (W.subdiv.edgePath s(u', v')).verts.tail.dropLast.length := by
          rw [List.length_dropLast, List.length_tail]; wr_omega
        have hget : (W.subdiv.edgePath s(u', v')).verts.tail.dropLast[idx - 1]'hk' =
            (W.subdiv.edgePath s(u', v')).verts[idx]'hidx := by
          rw [List.getElem_dropLast, List.getElem_tail]; congr 1; wr_omega
        exact W.subdiv.inner_disjoint_verts u' (elemWallBrickVerts_subset_verts ha hb hu')
          v' (elemWallBrickVerts_subset_verts ha hb hv') ha' u hu (heq ▸ hget ▸ List.getElem_mem hk')
    have hmem_br_inner : ∀ z u v, u ∈ elemWallVerts h h → v ∈ elemWallVerts h h →
        (elemWallAdj h h).Adj u v → z ∈ (W.subdiv.edgePath s(u, v)).inner →
        z ∈ W.brickVerts a b → u ∈ elemWallBrickVerts h a b ∧ v ∈ elemWallBrickVerts h a b := by
      intro z u v hu hv hadj hzin hzb
      rcases hzb with ⟨u', hu', rfl⟩ | ⟨u', hu', v', hv', ha', hxv'⟩
      · exact absurd hzin (W.subdiv.inner_disjoint_verts u hu v hv hadj u' (elemWallBrickVerts_subset_verts ha hb hu'))
      · have hsame : s(u, v) = s(u', v') := by
          by_contra hne
          exact W.subdiv.edgePath_disjoint u hu v hv hadj u' (elemWallBrickVerts_subset_verts ha hb hu')
            v' (elemWallBrickVerts_subset_verts ha hb hv') ha' hne z hzin hxv'
        rw [Sym2.eq_iff] at hsame
        rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hu', hv'⟩
        · exact ⟨hv', hu'⟩
    have hx_out : ∃ ux ∈ elemWallBrickVerts h a b, ux ∈ elemOut := by
      rcases hstrictOut_elem x hxW hxR hxIn with ⟨u, huOut, rfl⟩ | ⟨u, hu, v, hv, hadj, huvOut, hxin⟩
      · exact ⟨u, hmem_br_vert _ u (hsub_elemOut u huOut) rfl hxbr, huOut⟩
      · obtain ⟨hu', hv'⟩ := hmem_br_inner x u v hu hv hadj hxin hxbr
        rcases huvOut with h | h
        · exact ⟨u, hu', h⟩
        · exact ⟨v, hv', h⟩
    have hy_in : ∃ uy ∈ elemWallBrickVerts h a b, uy ∈ elemIn := by
      rcases hstrictIn_elem y hyIn with ⟨u, huIn, rfl⟩ | ⟨u, hu, v, hv, hadj, huvIn, hxin⟩
      · exact ⟨u, hmem_br_vert _ u (hsub_elemIn u huIn) rfl hybr, huIn⟩
      · obtain ⟨hu', hv'⟩ := hmem_br_inner y u v hu hv hadj hxin hybr
        rcases huvIn with h | h
        · exact ⟨u, hu', h⟩
        · exact ⟨v, hv', h⟩
    obtain ⟨ux, hux1, hux2⟩ := hx_out
    obtain ⟨uy, huy1, huy2⟩ := hy_in
    exact hno_brick_jump a b ha hb ux hux1 uy huy1 hux2 huy2
  -- Now show NO `W`-path AND NO direct `W`-edge jumps from `strictOut` to `strictIn`!
  -- Actually, ANY simple path `P_sub` in `G` between `x ∈ W.verts \ (wallRingVerts ∪ strictIn)` and
  -- `y ∈ strictIn` whose internal vertices are ALL outside `W.verts` is EITHER:
  --  (1) a single edge of `W.edges` (so `x, y` lie on one `edgePath s(u, v)`, hence on one brick — contradiction!), OR
  --  (2) a `W`-path (`W.IsWallPath P_sub`), so by `hflat.path_ends_per_or_brick` both ends are on perimeter or one brick — contradiction!
  have hno_W_step : ∀ {x y : ℕ} (q : W.compassGraph.adj.Walk x y),
      x ∈ W.verts → x ∉ wallRingVerts W k → x ∉ strictIn →
      y ∈ strictIn →
      (∀ z ∈ q.support.tail.dropLast, z ∉ W.verts) → False := by
    intro x y q hxW hxR hxIn hyIn hmid
    have hyW : y ∈ W.verts := by
      rcases hyIn.2 with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, _, hxv⟩
      · exact Or.inl ⟨u, hsub_elemIn u hu, rfl⟩
      · exact Or.inr ⟨u, hu, v, hv, hadj, hxv⟩
    have hxy_ne : x ≠ y := fun h => hxIn (h ▸ hyIn)
    -- Extract a simple path `p` in `G` from `q.toPath`!
    have hq_G : ∀ {s t : ℕ} (r : W.compassGraph.adj.Walk s t),
        ∃ rG : G.adj.Walk s t, rG.support = r.support := by
      intro s t r
      induction r with
      | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons u v c huv _ ih =>
        obtain ⟨rG, hrG⟩ := ih
        obtain ⟨hne, e, he, hj⟩ := huv
        rw [W.compassGraph_edge_mem_iff] at he
        obtain ⟨j, rfl, _, _⟩ := he
        exact ⟨SimpleGraph.Walk.cons ⟨hne, G.edge j, List.getElem_mem j.2, hj⟩ rG,
          by change _ :: rG.support = _ :: _; rw [hrG]⟩
    obtain ⟨qG, hqG_sup⟩ := hq_G q
    let pG := qG.toPath
    have hpG_sub : ∀ z ∈ pG.1.support, z ∈ q.support := fun z hz =>
      hqG_sup ▸ SimpleGraph.Walk.support_toPath_subset_support qG hz
    have hx_lt : x < G.n := W.verts_lt hxW
    -- Convert `pG` to a `Path` `P` in `G`!
    have hwalk_adj_succ : ∀ {a b : ℕ} (r : G.adj.Walk a b) (i : ℕ) (hi : i < r.length),
        G.adj.Adj (r.support[i]'(by rw [r.length_support]; wr_omega))
                  (r.support[i + 1]'(by rw [r.length_support]; wr_omega)) := by
      intro a b r
      induction r with
      | nil => intro i hi; simp at hi
      | @cons u v c huv rest ih =>
        intro i hi
        cases i with
        | zero =>
          simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
          have h0 : rest.support[0]'(List.length_pos_of_ne_nil rest.support_ne_nil) = v := by
            have : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.head (List.ne_nil_of_length_pos hl) :=
              fun l hl => by cases l with | nil => simp at hl | cons _ _ => rfl
            exact (this _ _).trans (SimpleGraph.Walk.head_support rest)
          rwa [h0]
        | succ i =>
          simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
          exact ih i (by simp at hi; wr_omega)
    have hpick : ∀ i : Fin pG.1.length, ∃ j : Fin G.m,
        Joins (G.edge j) (pG.1.support.getD i.1 0) (pG.1.support.getD (i.1 + 1) 0) := by
      intro i
      have hadj := hwalk_adj_succ pG.1 i.1 i.2
      rw [List.getD_eq_getElem _ _ (by rw [pG.1.length_support]; wr_omega),
          List.getD_eq_getElem _ _ (by rw [pG.1.length_support]; wr_omega)]
      rcases hadj with ⟨_, e, he, hj⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨⟨idx, hidx⟩, hj⟩
    let P : Path := { verts := pG.1.support, edges := List.ofFn fun i => (hpick i).choose.1 }
    have hP_first : P.first = x := by
      have : ∀ (l : List ℕ) (hl : l ≠ []), l.headD 0 = l.head hl := fun l hl => by
        cases l with | nil => exact absurd rfl hl | cons _ _ => rfl
      exact (this _ (SimpleGraph.Walk.support_ne_nil pG.1)).trans (SimpleGraph.Walk.head_support pG.1)
    have hP_last : P.last = y := by
      have hgl : ∀ (l : List ℕ) (hl : l ≠ []), l.getLastD 0 = l.getLast hl := fun l hl => by
        induction l with | nil => exact absurd rfl hl | cons c cs ih =>
          cases cs with | nil => rfl | cons d ds => exact ih (by simp)
      exact (hgl _ (SimpleGraph.Walk.support_ne_nil pG.1)).trans (SimpleGraph.Walk.getLast_support pG.1)
    have hP_inner : ∀ z ∈ P.inner, z ∉ W.verts := by
      intro z hz
      -- `z ∈ pG.1.support`, `z ≠ x`, `z ≠ y`, so `z ∈ q.support.tail.dropLast`!
      have hz_pG : z ∈ pG.1.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hz)
      have hnd := pG.2.support_nodup
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hz_pG
      have hpos : 0 < idx := by
        obtain ⟨k', hk', hget⟩ := List.mem_iff_getElem.mp hz
        dsimp only [Path.inner, P] at hk' hget
        rw [List.length_dropLast, List.length_tail] at hk'
        rw [List.getElem_dropLast, List.getElem_tail] at hget
        have := (List.Nodup.getElem_inj_iff hnd).mp hget; wr_omega
      have hlt : idx + 1 < pG.1.support.length := by
        obtain ⟨k', hk', hget⟩ := List.mem_iff_getElem.mp hz
        dsimp only [Path.inner, P] at hk' hget
        rw [List.length_dropLast, List.length_tail] at hk'
        rw [List.getElem_dropLast, List.getElem_tail] at hget
        have := (List.Nodup.getElem_inj_iff hnd).mp hget; wr_omega
      have hzx : pG.1.support[idx]'hidx ≠ x := fun h => by
        have h0 : pG.1.support[0]'(by wr_omega) = x := by
          have : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.head (List.ne_nil_of_length_pos hl) :=
            fun l hl => by cases l with | nil => simp at hl | cons _ _ => rfl
          exact (this _ _).trans (SimpleGraph.Walk.head_support pG.1)
        have := (List.Nodup.getElem_inj_iff hnd).mp (h.trans h0.symm); wr_omega
      have hzy : pG.1.support[idx]'hidx ≠ y := fun h => by
        have hlast : pG.1.support[pG.1.support.length - 1]'(by wr_omega) = y := by
          rw [← List.getLast_eq_getElem (SimpleGraph.Walk.support_ne_nil pG.1)]
          exact SimpleGraph.Walk.getLast_support pG.1
        have := (List.Nodup.getElem_inj_iff hnd).mp (h.trans hlast.symm); wr_omega
      have hz_q : pG.1.support[idx]'hidx ∈ q.support := hpG_sub _ hz_pG
      -- Any `z ∈ q.support` with `z ≠ x` and `z ≠ y` lies in `q.support.tail.dropLast`!
      have hz_q_int : pG.1.support[idx]'hidx ∈ q.support.tail.dropLast := by
        have hne_q := SimpleGraph.Walk.support_ne_nil q
        have hhd_q : q.support.head hne_q = x := SimpleGraph.Walk.head_support q
        have hgl_q : q.support.getLast hne_q = y := SimpleGraph.Walk.getLast_support q
        have h1 := List.mem_cons.mp (by rw [List.cons_head_tail hne_q]; exact hz_q)
        have htl : pG.1.support[idx]'hidx ∈ q.support.tail := h1.resolve_left (hhd_q.symm ▸ hzx)
        have htl_ne : q.support.tail ≠ [] := List.ne_nil_of_mem htl
        have hsp := (List.dropLast_append_getLast htl_ne).symm
        rw [hsp, List.mem_append, List.mem_singleton] at htl
        have hgl_tl : q.support.tail.getLast htl_ne = y := by
          generalize q.support = l at hne_q hgl_q htl_ne ⊢
          cases l with
          | nil => exact absurd rfl hne_q
          | cons a tl =>
            cases tl with
            | nil => simp at htl_ne
            | cons b bs => exact hgl_q
        exact htl.resolve_right (hgl_tl.symm ▸ hzy)
      exact hmid _ hz_q_int
    -- Check whether `P.edges` meets `W.edges`!
    by_cases hW_e : ∀ e ∈ P.edges, e ∉ W.edges
    · -- `P` is a `W`-path! Apply `hflat.path_ends_per_or_brick`!
      have hP_in : P.IsPathIn G {v | v < G.n} {e | e < G.m} := by
        refine ⟨SimpleGraph.Walk.support_ne_nil pG.1, pG.2.support_nodup, by simp [P, pG.1.length_support], ?_, ?_⟩
        · intro z hz
          have : ∀ {a b : ℕ} (r : G.adj.Walk a b), a < G.n → ∀ z ∈ r.support, z < G.n := by
            intro a b r; induction r with
            | nil => intro ha z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
            | cons hab _ ih => intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                               rcases hz with rfl | hz'; exact ha; exact ih (hG.adj_lt hab).2 z hz'
          exact this pG.1 hx_lt z hz
        · intro i
          have hi : i.1 < pG.1.length := by simpa [P] using i.2
          have heq : P.edges[i] = (hpick ⟨i.1, hi⟩).choose.1 := by dsimp only [P]; exact List.getElem_ofFn i.2
          refine ⟨heq ▸ (hpick ⟨i.1, hi⟩).choose.2, heq ▸ (hpick ⟨i.1, hi⟩).choose.2, ?_⟩
          have hidx : (⟨P.edges[i], heq ▸ (hpick ⟨i.1, hi⟩).choose.2⟩ : Fin G.m) = (hpick ⟨i.1, hi⟩).choose := Fin.ext heq
          rw [hidx]; exact (hpick ⟨i.1, hi⟩).choose_spec
      have hWpath : W.IsWallPath P := ⟨hP_in, hP_first.symm ▸ hP_last.symm ▸ hxy_ne,
        hP_first ▸ hxW, hP_last ▸ hyW, hP_inner, hW_e⟩
      rcases hflat.path_ends_per_or_brick hG (by wr_omega) (by wr_omega) hWpath with ⟨_, hl⟩ | hbr
      · exact hper_not_in y (hP_last ▸ hl) hyIn
      · exact hno_same_brick x y hxW hxR hxIn hyIn (hP_first ▸ hP_last ▸ hbr)
    · -- Some edge `e ∈ P.edges` lies in `W.edges`: its endpoints BOTH lie in `W.verts` AND in `P.verts`,
      -- hence since `P.inner` avoids `W.verts`, its endpoints must be `{x, y}`! So `x` and `y` lie on one
      -- `edgePath s(u, v)` of `W`, hence on a single brick of `W` — contradiction!
      push Not at hW_e
      obtain ⟨e, heP, u, hu, v, hv, hadj, heW⟩ := hW_e
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heP
      have hi_len : i < pG.1.length := by simpa [P] using hi
      have he_eq : P.edges[i]'hi = (hpick ⟨i, hi_len⟩).choose.1 := by dsimp only [P]; exact List.getElem_ofFn hi
      have hjoin_P := (hpick ⟨i, hi_len⟩).choose_spec
      have hvalW := W.subdiv.edgePath_valid u hu v hv hadj
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp heW
      have hj_e := hvalW.1.2.2.2.2 ⟨j, hj⟩
      obtain ⟨hmW, _, hjoin_W⟩ := hj_e
      change Joins (G.edge ⟨(W.subdiv.edgePath s(u, v)).edges[j]'hj, hmW⟩) _ _ at hjoin_W
      have hsame_edge : G.edge ⟨(W.subdiv.edgePath s(u, v)).edges[j]'hj, hmW⟩ = G.edge (hpick ⟨i, hi_len⟩).choose := by
        congr 1; apply Fin.ext; exact hj_eq.trans he_eq
      rw [hsame_edge] at hjoin_W
      have ha_in_W : (pG.1.support.getD i 0) ∈ (W.subdiv.edgePath s(u, v)).verts := by
        have h1 : (W.subdiv.edgePath s(u, v)).verts.getD j 0 ∈ (W.subdiv.edgePath s(u, v)).verts := by
          rw [List.getD_eq_getElem _ _ (by have := hvalW.1.2.2.1; wr_omega)]; exact List.getElem_mem _
        have h2 : (W.subdiv.edgePath s(u, v)).verts.getD (j + 1) 0 ∈ (W.subdiv.edgePath s(u, v)).verts := by
          rw [List.getD_eq_getElem _ _ (by have := hvalW.1.2.2.1; wr_omega)]; exact List.getElem_mem _
        rcases hjoin_P with ⟨a1, _⟩ | ⟨_, a1⟩ <;> rcases hjoin_W with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact (a1.symm.trans b1) ▸ h1
        · exact (a1.symm.trans b1) ▸ h2
        · exact (a1.symm.trans b2) ▸ h2
        · exact (a1.symm.trans b2) ▸ h1
      have hb_in_W : (pG.1.support.getD (i + 1) 0) ∈ (W.subdiv.edgePath s(u, v)).verts := by
        have h1 : (W.subdiv.edgePath s(u, v)).verts.getD j 0 ∈ (W.subdiv.edgePath s(u, v)).verts := by
          rw [List.getD_eq_getElem _ _ (by have := hvalW.1.2.2.1; wr_omega)]; exact List.getElem_mem _
        have h2 : (W.subdiv.edgePath s(u, v)).verts.getD (j + 1) 0 ∈ (W.subdiv.edgePath s(u, v)).verts := by
          rw [List.getD_eq_getElem _ _ (by have := hvalW.1.2.2.1; wr_omega)]; exact List.getElem_mem _
        rcases hjoin_P with ⟨_, a2⟩ | ⟨a2, _⟩ <;> rcases hjoin_W with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact (a2.symm.trans b2) ▸ h2
        · exact (a2.symm.trans b2) ▸ h1
        · exact (a2.symm.trans b1) ▸ h1
        · exact (a2.symm.trans b1) ▸ h2
      -- Both `pG.1.support[i]` and `pG.1.support[i + 1]` are in `W.verts`, so neither is in `P.inner`!
      -- Thus `i = 0` and `i + 1 = pG.1.length`, so `x, y ∈ (W.subdiv.edgePath s(u, v)).verts`!
      have hi0 : i = 0 := by
        by_contra h0
        have hmem_in : pG.1.support[i]'(by rw [pG.1.length_support]; wr_omega) ∈ P.inner := by
          have hk' : i - 1 < pG.1.support.tail.dropLast.length := by
            rw [List.length_dropLast, List.length_tail, pG.1.length_support]; wr_omega
          have hget : pG.1.support.tail.dropLast[i - 1]'hk' = pG.1.support[i]'(by rw [pG.1.length_support]; wr_omega) := by
            rw [List.getElem_dropLast, List.getElem_tail]; congr 1; wr_omega
          exact hget ▸ List.getElem_mem hk'
        rw [List.getD_eq_getElem _ _ (by rw [pG.1.length_support]; wr_omega)] at ha_in_W
        exact hP_inner _ hmem_in (Or.inr ⟨u, hu, v, hv, hadj, ha_in_W⟩)
      have hil : i + 1 = pG.1.length := by
        by_contra hl
        have hmem_in : pG.1.support[i + 1]'(by rw [pG.1.length_support]; wr_omega) ∈ P.inner := by
          have hk' : i < pG.1.support.tail.dropLast.length := by
            rw [List.length_dropLast, List.length_tail, pG.1.length_support]; wr_omega
          have hget : pG.1.support.tail.dropLast[i]'hk' = pG.1.support[i + 1]'(by rw [pG.1.length_support]; wr_omega) := by
            rw [List.getElem_dropLast, List.getElem_tail]
          exact hget ▸ List.getElem_mem hk'
        rw [List.getD_eq_getElem _ _ (by rw [pG.1.length_support]; wr_omega)] at hb_in_W
        exact hP_inner _ hmem_in (Or.inr ⟨u, hu, v, hv, hadj, hb_in_W⟩)
      have hx_e : x ∈ (W.subdiv.edgePath s(u, v)).verts := by
        rw [hi0, List.getD_eq_getElem _ _ (by rw [pG.1.length_support]; wr_omega)] at ha_in_W
        have h0_eq : pG.1.support[0]'(by rw [pG.1.length_support]; wr_omega) = x := by
          have : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.head (List.ne_nil_of_length_pos hl) :=
            fun l hl => by cases l with | nil => simp at hl | cons _ _ => rfl
          exact (this _ _).trans (SimpleGraph.Walk.head_support pG.1)
        exact h0_eq ▸ ha_in_W
      have hy_e : y ∈ (W.subdiv.edgePath s(u, v)).verts := by
        rw [List.getD_eq_getElem _ _ (by rw [pG.1.length_support]; wr_omega)] at hb_in_W
        have hlast_eq : pG.1.support[i + 1]'(by rw [pG.1.length_support]; wr_omega) = y := by
          have h1 := SimpleGraph.Walk.getLast_support pG.1
          rw [List.getLast_eq_getElem (SimpleGraph.Walk.support_ne_nil pG.1)] at h1
          have hi_eq : i + 1 = pG.1.support.length - 1 := by rw [pG.1.length_support]; wr_omega
          exact (by congr 1 : pG.1.support[i + 1]'(by rw [pG.1.length_support]; wr_omega) =
            pG.1.support[pG.1.support.length - 1]'(by rw [pG.1.length_support]; wr_omega)).trans h1
        exact hlast_eq ▸ hb_in_W
      -- Every `elemWallAdj` edge `(u, v)` lies on a single brick `(a, b)` of `W`!
      obtain ⟨a_br, b_br, ha_br, hb_br, hu_br, hv_br⟩ :
          ∃ a_br b_br, a_br + 1 < h ∧ b_br + 1 < h ∧
            u ∈ elemWallBrickVerts h a_br b_br ∧ v ∈ elemWallBrickVerts h a_br b_br := by
        rcases hadj with ⟨i1, j1, i2, j2, rfl, rfl, hi1, hj1, hi2, hj2, hc1, hc2, hdir⟩
        -- Compute explicit brick `(a_br, b_br)` containing `(i1, j1)` and `(i2, j2)`!
        have hmem_c : ∀ a' b' i' j', a' + 1 < h → b' + 1 < h →
            (i' = a' ∨ i' = a' + 1) → 2 * b' + a' % 2 ≤ j' → j' ≤ 2 * b' + a' % 2 + 2 →
            gridVertex (2 * h) i' j' ∈ elemWallBrickVerts h a' b' := fun a' b' i' j' _ _ hi' hj1' hj2' =>
          mem_elemWallBrickVerts_iff.mpr ⟨i', j', rfl, hi', hj1', hj2'⟩
        rcases hdir with ⟨rfl, rfl | rfl⟩ | ⟨rfl, ⟨rfl, hp⟩ | ⟨rfl, hp⟩⟩
        · -- Horizontal `(i1, j1) — (i1, j1 + 1)`:
          by_cases hil : i1 + 1 < h
          · let a' := i1
            let b' := (j1 - a' % 2) / 2
            by_cases hbl : b' + 1 < h ∧ 2 * b' + a' % 2 ≤ j1 ∧ j1 + 1 ≤ 2 * b' + a' % 2 + 2
            · exact ⟨a', b', hil, hbl.1, hmem_c a' b' i1 j1 hil hbl.1 (Or.inl rfl) hbl.2.1 (by wr_omega),
                hmem_c a' b' i1 (j1 + 1) hil hbl.1 (Or.inl rfl) (by wr_omega) hbl.2.2⟩
            · -- Fallback: if `i1` is odd and `j1 = 0`, use brick `(i1 - 1, 0)`; if at right edge, use `b' = h - 2`!
              by_cases hj0 : j1 = 0
              · subst hj0
                have hi1_pos : 0 < i1 := by
                  by_contra h0
                  have hi0 : i1 = 0 := by wr_omega
                  subst hi0
                  apply hbl; dsimp [a', b']; wr_omega
                exact ⟨i1 - 1, 0, by wr_omega, by wr_omega,
                  hmem_c (i1 - 1) 0 i1 0 (by wr_omega) (by wr_omega) (Or.inr (by wr_omega)) (by wr_omega) (by wr_omega),
                  hmem_c (i1 - 1) 0 i1 1 (by wr_omega) (by wr_omega) (Or.inr (by wr_omega)) (by wr_omega) (by wr_omega)⟩
              · -- Right edge (`j1 + 1 = 2 * h - 1`, so `i1 > 0`, `i1 % 2 = 0`, use `(i1 - 1, h - 2)`)!
                have hi1_pos : 0 < i1 := by
                  by_contra h0
                  have hi0 : i1 = 0 := by wr_omega
                  subst hi0
                  rw [isElemWallCorner_eq_false_iff] at hc2
                  apply hbl; dsimp [a', b']; wr_omega
                exact ⟨i1 - 1, h - 2, by wr_omega, by wr_omega,
                  hmem_c (i1 - 1) (h - 2) i1 j1 (by wr_omega) (by wr_omega) (Or.inr (by wr_omega)) (by dsimp [a', b'] at hbl; wr_omega) (by dsimp [a', b'] at hbl; wr_omega),
                  hmem_c (i1 - 1) (h - 2) i1 (j1 + 1) (by wr_omega) (by wr_omega) (Or.inr (by wr_omega)) (by dsimp [a', b'] at hbl; wr_omega) (by dsimp [a', b'] at hbl; wr_omega)⟩
          · -- Bottom row `i1 = h - 1`: use `a' = h - 2`, `b' = (j1 - (h - 2) % 2) / 2` (or `h - 2` if at right edge)!
            have hi1_eq : i1 = h - 1 := by wr_omega
            subst hi1_eq
            let a' := h - 2
            let b' := min (h - 2) ((j1 - a' % 2) / 2)
            refine ⟨a', b', by wr_omega, by dsimp [b']; wr_omega,
              hmem_c a' b' (h - 1) j1 (by wr_omega) (by dsimp [b']; wr_omega) (Or.inr (by wr_omega)) ?_ ?_,
              hmem_c a' b' (h - 1) (j1 + 1) (by wr_omega) (by dsimp [b']; wr_omega) (Or.inr (by wr_omega)) ?_ ?_⟩
            all_goals (rw [isElemWallCorner_eq_false_iff] at hc1 hc2; dsimp [a', b']; split_ifs at hc1 hc2 <;> wr_omega)
        · -- Horizontal `(i1, j2 + 1) — (i1, j2)` (symmetric):
          by_cases hil : i1 + 1 < h
          · let a' := i1
            let b' := (j2 - a' % 2) / 2
            by_cases hbl : b' + 1 < h ∧ 2 * b' + a' % 2 ≤ j2 ∧ j2 + 1 ≤ 2 * b' + a' % 2 + 2
            · exact ⟨a', b', hil, hbl.1, hmem_c a' b' i1 (j2 + 1) hil hbl.1 (Or.inl rfl) (by wr_omega) hbl.2.2,
                hmem_c a' b' i1 j2 hil hbl.1 (Or.inl rfl) hbl.2.1 (by wr_omega)⟩
            · by_cases hj0 : j2 = 0
              · subst hj0
                have hi1_pos : 0 < i1 := by
                  by_contra h0
                  have hi0 : i1 = 0 := by wr_omega
                  subst hi0; apply hbl; dsimp [a', b']; wr_omega
                exact ⟨i1 - 1, 0, by wr_omega, by wr_omega,
                  hmem_c (i1 - 1) 0 i1 1 (by wr_omega) (by wr_omega) (Or.inr (by wr_omega)) (by wr_omega) (by wr_omega),
                  hmem_c (i1 - 1) 0 i1 0 (by wr_omega) (by wr_omega) (Or.inr (by wr_omega)) (by wr_omega) (by wr_omega)⟩
              · have hi1_pos : 0 < i1 := by
                  by_contra h0
                  have hi0 : i1 = 0 := by wr_omega
                  subst hi0
                  rw [isElemWallCorner_eq_false_iff] at hc1; apply hbl; dsimp [a', b']; wr_omega
                exact ⟨i1 - 1, h - 2, by wr_omega, by wr_omega,
                  hmem_c (i1 - 1) (h - 2) i1 (j2 + 1) (by wr_omega) (by wr_omega) (Or.inr (by wr_omega)) (by dsimp [a', b'] at hbl; wr_omega) (by dsimp [a', b'] at hbl; wr_omega),
                  hmem_c (i1 - 1) (h - 2) i1 j2 (by wr_omega) (by wr_omega) (Or.inr (by wr_omega)) (by dsimp [a', b'] at hbl; wr_omega) (by dsimp [a', b'] at hbl; wr_omega)⟩
          · have hi1_eq : i1 = h - 1 := by wr_omega
            subst hi1_eq
            let a' := h - 2; let b' := min (h - 2) ((j2 - a' % 2) / 2)
            refine ⟨a', b', by wr_omega, by dsimp [b']; wr_omega,
              hmem_c a' b' (h - 1) (j2 + 1) (by wr_omega) (by dsimp [b']; wr_omega) (Or.inr (by wr_omega)) ?_ ?_,
              hmem_c a' b' (h - 1) j2 (by wr_omega) (by dsimp [b']; wr_omega) (Or.inr (by wr_omega)) ?_ ?_⟩
            all_goals (rw [isElemWallCorner_eq_false_iff] at hc1 hc2; dsimp [a', b']; split_ifs at hc1 hc2 <;> wr_omega)
        · -- Vertical `(i1, j1) — (i1 + 1, j1)` with `i1 % 2 = j1 % 2`:
          let b' := min (h - 2) ((j1 - i1 % 2) / 2)
          exact ⟨i1, b', by wr_omega, by dsimp [b']; wr_omega,
            hmem_c i1 b' i1 j1 (by wr_omega) (by dsimp [b']; wr_omega) (Or.inl rfl) (by dsimp [b']; wr_omega) (by dsimp [b']; wr_omega),
            hmem_c i1 b' (i1 + 1) j1 (by wr_omega) (by dsimp [b']; wr_omega) (Or.inr rfl) (by dsimp [b']; wr_omega) (by dsimp [b']; wr_omega)⟩
        · -- Vertical `(i2 + 1, j1) — (i2, j1)` with `i2 % 2 = j1 % 2`:
          let b' := min (h - 2) ((j1 - i2 % 2) / 2)
          exact ⟨i2, b', by wr_omega, by dsimp [b']; wr_omega,
            hmem_c i2 b' (i2 + 1) j1 (by wr_omega) (by dsimp [b']; wr_omega) (Or.inr rfl) (by dsimp [b']; wr_omega) (by dsimp [b']; wr_omega),
            hmem_c i2 b' i2 j1 (by wr_omega) (by dsimp [b']; wr_omega) (Or.inl rfl) (by dsimp [b']; wr_omega) (by dsimp [b']; wr_omega)⟩
      exact hno_same_brick x y hxW hxR hxIn hyIn
        ⟨a_br, b_br, ha_br, hb_br, Or.inr ⟨u, hu_br, v, hv_br, hadj, hx_e⟩, Or.inr ⟨u, hu_br, v, hv_br, hadj, hy_e⟩⟩
  -- Now prove by strong induction on `w.length` that ANY walk `w` from `a ∈ W.verts \ strictIn` to `b ∈ strictIn`
  -- hits `wallRingVerts W k`!
  have haW : a ∈ W.verts := W.perimeterVerts_subset_verts (by wr_omega) (by wr_omega) ha
  have ha_notIn : a ∉ strictIn := hper_not_in a ha
  have hb_in : b ∈ strictIn := by
    have hb_notR : b ∉ wallRingVerts W k := by
      have hdisj := wall_sub_disjoint_of_elem_disjoint W
        (elemRingVerts_subset hh hk1 hk4)
        (show ∀ u ∈ {u | ∃ i j, u = gridVertex (2 * h) i j ∧ innerCoord h i j}, u ∈ elemWallVerts h h from by
          rintro u ⟨i, j, rfl, hi⟩; have := innerCoord_valid hh hi; exact gridVertex_mem_elemWallVerts this.1 this.2.1 this.2.2)
        (by
          rw [Set.disjoint_left]; rintro u ⟨i1, j1, rfl, hr⟩ ⟨i2, j2, heq, hi⟩
          have hv1 := ringCoord_valid hh hk1 hk4 hr; have hv2 := innerCoord_valid hh hi
          obtain ⟨rfl, rfl⟩ := gridVertex_inj hv1.2.1 hv2.2.1 heq
          dsimp only [ringCoord, innerCoord] at hr hi
          rcases hr with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> wr_omega)
      intro hR
      apply Set.disjoint_left.mp hdisj hR
      rcases hb with ⟨i, j, hi, rfl⟩ | ⟨i1, j1, i2, j2, h1, h2, hadj, hxv⟩
      · exact Or.inl ⟨_, ⟨i, j, rfl, hi⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨i1, j1, rfl, h1⟩, _, ⟨i2, j2, rfl, h2⟩, hadj, hxv⟩
    refine ⟨hb_notR, ?_⟩
    rcases hb with ⟨i, j, hi, rfl⟩ | ⟨i1, j1, i2, j2, h1, h2, hadj, hxv⟩
    · exact Or.inl ⟨_, ⟨i, j, rfl, by dsimp [innerCoord, insideRingCoord] at hi ⊢; wr_omega⟩, rfl⟩
    · have hv1 := innerCoord_valid hh h1; have hv2 := innerCoord_valid hh h2
      exact Or.inr ⟨_, gridVertex_mem_elemWallVerts hv1.1 hv1.2.1 hv1.2.2,
        _, gridVertex_mem_elemWallVerts hv2.1 hv2.2.1 hv2.2.2, hadj,
        Or.inl ⟨i1, j1, rfl, by dsimp [innerCoord, insideRingCoord] at h1 ⊢; wr_omega⟩, hxv⟩
  suffices hmain : ∀ (len : ℕ) {s t : ℕ} (q : W.compassGraph.adj.Walk s t),
      q.length ≤ len → s ∈ W.verts → s ∉ strictIn → t ∈ strictIn →
      ∃ v ∈ q.support, v ∈ wallRingVerts W k from
    hmain w.length w le_rfl haW ha_notIn hb_in
  intro len
  induction len with
  | zero =>
    intro s t q hlen _ hs ht
    have hst := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact absurd (hst ▸ ht) hs
  | succ len ih =>
    intro s t q hlen hsW hsIn htIn
    by_cases hsR : s ∈ wallRingVerts W k
    · exact ⟨s, SimpleGraph.Walk.start_mem_support q, hsR⟩
    · cases q with
      | nil => exact absurd htIn hsIn
      | @cons _ c _ hsc rest =>
        -- Find the FIRST vertex of `rest` that lies in `W.verts` (exists since `t ∈ strictIn ⊆ W.verts`)!
        have htW : t ∈ W.verts := by
          rcases htIn.2 with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, _, hxv⟩
          · exact Or.inl ⟨u, hsub_elemIn u hu, rfl⟩
          · exact Or.inr ⟨u, hu, v, hv, hadj, hxv⟩
        have hfirst_W : ∀ {a' b' : ℕ} (r : W.compassGraph.adj.Walk a' b'), b' ∈ W.verts →
            ∃ m ∈ r.support, m ∈ W.verts ∧ ∃ (r1 : W.compassGraph.adj.Walk a' m) (r2 : W.compassGraph.adj.Walk m b'),
              r1.length + r2.length = r.length ∧
              (∀ z ∈ r1.support, z ∈ r.support) ∧ (∀ z ∈ r2.support, z ∈ r.support) ∧
              (∀ z ∈ r1.support.dropLast, z ∉ W.verts) := by
          intro a' b' r
          induction r with
          | nil =>
            intro hbW
            exact ⟨_, SimpleGraph.Walk.start_mem_support _, hbW, .nil, .nil, rfl,
              fun _ h => h, fun _ h => h, fun _ h => by simp at h⟩
          | @cons u v c' huv r' ihr =>
            intro hbW
            by_cases huW : u ∈ W.verts
            · exact ⟨u, by simp, huW, .nil, SimpleGraph.Walk.cons huv r', by simp,
                fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; simp [hz],
                fun _ h => h, fun _ h => by simp at h⟩
            · obtain ⟨m, hm_sup, hmW, r1, r2, hlen_r, h1s, h2s, hdl⟩ := ihr hbW
              refine ⟨m, List.mem_cons_of_mem u hm_sup, hmW, SimpleGraph.Walk.cons huv r1, r2, by simp; wr_omega,
                fun z hz => by rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢; exact hz.imp id (h1s z),
                fun z hz => List.mem_cons_of_mem u (h2s z hz), fun z hz => ?_⟩
              rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil r1),
                List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact huW
              · exact hdl z hz'
        obtain ⟨m, _, hmW, r1, r2, hlen_r, h1s, h2s, hdl⟩ := hfirst_W rest htW
        by_cases hmIn : m ∈ strictIn
        · exfalso
          exact hno_W_step (SimpleGraph.Walk.cons hsc r1) hsW hsR hsIn hmIn (fun z hz => by
            rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hz; exact hdl z hz)
        · obtain ⟨v, hv_r2, hvR⟩ := ih r2 (by simp at hlen; wr_omega) hmW hmIn htIn
          exact ⟨v, List.mem_cons_of_mem s (h2s v hv_r2), hvR⟩

/-- **No vertex of `wallInnerVerts W` lies in `Marks` or in an omitted component meeting `W.perimeterVerts`**
(the apex-or-folio step of Lemma 14.1). -/
private lemma innerVerts_disjoint_marks_and_perComps {G : Graph} (hG : G.IsValid) {h : ℕ}
    (hh : 20 ≤ h) (heven : Even h) (W : Wall G h h) (hflat : W.IsFlat) {Z : Finset ℕ}
    (hZ : IsLinkedBag W.compassSociety.graph W.compassSociety.sites.toFinset Z 4) :
    (∀ v ∈ wallInnerVerts W, v ∉ W.perimeterVerts) ∧
    (∀ w (hw_lt : w < W.compassGraph.n) (hwZ : w ∉ Z), w ∈ W.perimeterVerts →
      ∀ v ∈ wallInnerVerts W,
        v ∉ omittedCompNbrs W.compassGraph Z w ∧
        (∀ hv : v < W.compassGraph.n ∧ v ∉ Z,
          ¬ (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ Z}).Reachable
              ⟨w, hw_lt, hwZ⟩ ⟨v, hv⟩)) := by
  have hper_disj : ∀ v ∈ wallInnerVerts W, v ∉ W.perimeterVerts := by
    intro v hv hper
    obtain ⟨z, hz, hzR⟩ := walk_per_to_inner_hits_ring hG hh W hflat (k := 1) le_rfl (by wr_omega) hper hv
      (SimpleGraph.Walk.nil : W.compassGraph.adj.Walk v v)
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    -- `v ∈ wallRingVerts W 1` and `v ∈ wallInnerVerts W` is impossible!
    have hdisj := wall_sub_disjoint_of_elem_disjoint W
      (elemRingVerts_subset hh (k := 1) le_rfl (by wr_omega))
      (show ∀ u ∈ {u | ∃ i j, u = gridVertex (2 * h) i j ∧ innerCoord h i j}, u ∈ elemWallVerts h h from by
        rintro u ⟨i, j, rfl, hi⟩; have := innerCoord_valid hh hi; exact gridVertex_mem_elemWallVerts this.1 this.2.1 this.2.2)
      (by
        rw [Set.disjoint_left]; rintro u ⟨i1, j1, rfl, hr⟩ ⟨i2, j2, heq, hi⟩
        have hv1 := ringCoord_valid hh (k := 1) le_rfl (by wr_omega) hr; have hv2 := innerCoord_valid hh hi
        obtain ⟨rfl, rfl⟩ := gridVertex_inj hv1.2.1 hv2.2.1 heq
        dsimp only [ringCoord, innerCoord] at hr hi
        rcases hr with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> wr_omega)
    apply Set.disjoint_left.mp hdisj hzR
    rcases hv with ⟨i, j, hi, rfl⟩ | ⟨i1, j1, i2, j2, h1, h2, hadj, hxv⟩
    · exact Or.inl ⟨_, ⟨i, j, rfl, hi⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨i1, j1, rfl, h1⟩, _, ⟨i2, j2, rfl, h2⟩, hadj, hxv⟩
  refine ⟨hper_disj, fun w hw_lt hwZ hw_per v hv_in => ?_⟩
  have hcomp_valid := W.compassGraph_isValid hG
  have hno_walk_offZ : ∀ (q : W.compassGraph.adj.Walk w v),
      (∀ x ∈ q.support.dropLast, x < W.compassGraph.n ∧ x ∉ Z) → False := by
    intro q hdl
    have hreach_pref : ∀ {a b : ℕ} (r : W.compassGraph.adj.Walk a b)
        (hdl' : ∀ x ∈ r.support.dropLast, x < W.compassGraph.n ∧ x ∉ Z)
        (x : ℕ) (hx : x ∈ r.support.dropLast),
          (W.compassGraph.adj.induce {u | u < W.compassGraph.n ∧ u ∉ Z}).Reachable
            ⟨a, hdl' a (by
              cases r with
              | nil => simp at hx
              | cons _ r' => rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil r'.support_ne_nil]; simp)⟩
            ⟨x, hdl' x hx⟩ := by
      intro a b r
      induction r with
      | nil => intro _ x hx; simp at hx
      | @cons u c b' huc r' ihr =>
        intro hdl' x hx
        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil r'.support_ne_nil, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact SimpleGraph.Reachable.refl _
        · have hdl_r' : ∀ y ∈ r'.support.dropLast, y < W.compassGraph.n ∧ y ∉ Z := fun y hy =>
            hdl' y (by rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil r'.support_ne_nil]; exact List.mem_cons_of_mem u hy)
          have hu_ok := hdl' u (by rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil r'.support_ne_nil]; simp)
          have hc_ok : c < W.compassGraph.n ∧ c ∉ Z := hdl_r' c (by
            cases r' with | nil => simp at hx' | cons _ r'' =>
              rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil r''.support_ne_nil]; simp)
          have hstep : (W.compassGraph.adj.induce {y | y < W.compassGraph.n ∧ y ∉ Z}).Adj ⟨u, hu_ok⟩ ⟨c, hc_ok⟩ := huc
          exact hstep.reachable.trans (ihr hdl_r' x hx')
    have hport : ∀ t : Fin 4, ∃ z ∈ wallRingVerts W (t.1 + 1), z ∈ omittedCompNbrs W.compassGraph Z w := by
      intro t
      let k := t.1 + 1
      obtain ⟨r, hr_sup, hr_ring⟩ := walk_per_to_inner_hits_ring hG hh W hflat (k := k) (by wr_omega) (by wr_omega) hw_per hv_in q
      have hr_ne_v : r ≠ v := by
        intro heq; subst heq
        have hdisj := wall_sub_disjoint_of_elem_disjoint W
          (elemRingVerts_subset hh (k := k) (by wr_omega) (by wr_omega))
          (show ∀ u ∈ {u | ∃ i j, u = gridVertex (2 * h) i j ∧ innerCoord h i j}, u ∈ elemWallVerts h h from by
            rintro u ⟨i, j, rfl, hi⟩; have := innerCoord_valid hh hi; exact gridVertex_mem_elemWallVerts this.1 this.2.1 this.2.2)
          (by
            rw [Set.disjoint_left]; rintro u ⟨i1, j1, rfl, hr'⟩ ⟨i2, j2, heq', hi⟩
            have hv1 := ringCoord_valid hh (k := k) (by wr_omega) (by wr_omega) hr'; have hv2 := innerCoord_valid hh hi
            obtain ⟨rfl, rfl⟩ := gridVertex_inj hv1.2.1 hv2.2.1 heq'
            dsimp only [ringCoord, innerCoord] at hr' hi
            rcases hr' with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> wr_omega)
        apply Set.disjoint_left.mp hdisj hr_ring
        rcases hv_in with ⟨i, j, hi, rfl⟩ | ⟨i1, j1, i2, j2, h1, h2, hadj, hxv⟩
        · exact Or.inl ⟨_, ⟨i, j, rfl, hi⟩, rfl⟩
        · exact Or.inr ⟨_, ⟨i1, j1, rfl, h1⟩, _, ⟨i2, j2, rfl, h2⟩, hadj, hxv⟩
      have hr_dl : r ∈ q.support.dropLast := by
        have hsp := (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil q)).symm
        rw [hsp, List.mem_append, List.mem_singleton] at hr_sup
        exact hr_sup.resolve_right (by rw [SimpleGraph.Walk.getLast_support q]; exact hr_ne_v)
      have hr_reach := hreach_pref q hdl r hr_dl
      obtain ⟨z0, hz0_ring, hz0_Z⟩ := wallRingVerts_meets_Z hG hh heven W hZ (k := k) (by wr_omega) (by wr_omega)
      obtain ⟨wr, hwr⟩ := wallRingVerts_connected hh W (k := k) (by wr_omega) (by wr_omega) r hr_ring z0 hz0_ring
      have hfirst : ∀ {a' b' : ℕ} (p : W.compassGraph.adj.Walk a' b')
          (ha'_lt : a' < W.compassGraph.n) (ha'Z : a' ∉ Z), b' ∈ Z →
          (∀ x ∈ p.support, x ∈ wallRingVerts W k) →
          ∃ z ∈ wallRingVerts W k, z ∈ Z ∧ ∃ w', ∃ hw' : w' < W.compassGraph.n ∧ w' ∉ Z,
            (W.compassGraph.adj.induce {u | u < W.compassGraph.n ∧ u ∉ Z}).Reachable ⟨a', ha'_lt, ha'Z⟩ ⟨w', hw'⟩ ∧
            W.compassGraph.adj.Adj w' z := by
        intro a' b' p
        induction p with
        | nil => intro _ ha hb _; exact absurd hb ha
        | @cons u c b' huc p' ihp =>
          intro hu_lt huZ hbZ hp
          by_cases hcZ : c ∈ Z
          · exact ⟨c, hp c (by simp), hcZ, u, ⟨hu_lt, huZ⟩, SimpleGraph.Reachable.refl _, huc⟩
          · have hc_lt : c < W.compassGraph.n := (hcomp_valid.adj_lt huc).2
            obtain ⟨z, hzR, hzZ, w', hw', hr', hadj'⟩ := ihp hc_lt hcZ hbZ (fun x hx => hp x (List.mem_cons_of_mem u hx))
            have hstep : (W.compassGraph.adj.induce {y | y < W.compassGraph.n ∧ y ∉ Z}).Adj ⟨u, hu_lt, huZ⟩ ⟨c, hc_lt, hcZ⟩ := huc
            exact ⟨z, hzR, hzZ, w', hw', hstep.reachable.trans hr', hadj'⟩
      obtain ⟨z, hzR, hzZ, w', hw', hr2, hadj⟩ := hfirst wr (hdl r hr_dl).1 (hdl r hr_dl).2 hz0_Z hwr
      exact ⟨z, hzR, (mem_omittedCompNbrs_iff ⟨hw_lt, hwZ⟩).mpr ⟨hzZ, w', hw', hr_reach.trans hr2, hadj⟩⟩
    let zf : Fin 4 → ℕ := fun t => (hport t).choose
    have hzf_ring : ∀ t, zf t ∈ wallRingVerts W (t.1 + 1) := fun t => (hport t).choose_spec.1
    have hzf_nbr : ∀ t, zf t ∈ omittedCompNbrs W.compassGraph Z w := fun t => (hport t).choose_spec.2
    have hzf_inj : Function.Injective zf := fun t₁ t₂ heq => by
      by_contra hne
      have hne' : t₁.1 + 1 ≠ t₂.1 + 1 := fun h => hne (Fin.ext (by wr_omega))
      exact Set.disjoint_left.mp (wallRingVerts_disjoint hh W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) hne')
        (hzf_ring t₁) (heq ▸ hzf_ring t₂)
    have h4_le : 4 ≤ (omittedCompNbrs W.compassGraph Z w).card := by
      calc 4 = (Finset.univ.image zf).card := by rw [Finset.card_image_of_injective _ hzf_inj, Finset.card_fin]
        _ ≤ (omittedCompNbrs W.compassGraph Z w).card := Finset.card_le_card fun x hx => by
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact hzf_nbr t
    have hlt4 := hZ.2.2.1 w hw_lt hwZ
    dsimp only [Wall.compassSociety] at hlt4
    wr_omega
  constructor
  · intro hv_nbr
    obtain ⟨_, w', hw', ⟨q_ind⟩, hadj⟩ := (mem_omittedCompNbrs_iff ⟨hw_lt, hwZ⟩).mp hv_nbr
    let emb : W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ Z} →g W.compassGraph.adj := ⟨Subtype.val, fun h => h⟩
    let q : W.compassGraph.adj.Walk w v := (q_ind.map emb).append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    apply hno_walk_offZ q
    intro x hx
    have hsp : q.support.dropLast = (q_ind.map emb).support := by
      simp only [q, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.dropLast_append_of_ne_nil (by simp : [v] ≠ []), List.dropLast_singleton, List.append_nil]
    rw [hsp, SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx; exact y.2
  · intro hv ⟨q_ind⟩
    let emb : W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ Z} →g W.compassGraph.adj := ⟨Subtype.val, fun h => h⟩
    apply hno_walk_offZ (q_ind.map emb)
    intro x hx
    have hx' := List.mem_of_mem_dropLast hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx'
    obtain ⟨y, _, rfl⟩ := hx'; exact y.2

/-! ## Section 2: Torso shortcutting, `Marks` connectivity, and `PlaneGraph` of `ExteriorDiskDrawing` -/

open Classical in
/-- Turn an `ExteriorDiskDrawing S Z Ω Z S none` into a `PlaneGraph` `Γ` whose underlying adjacency
is identically `S` and whose vertex set is identically `Z`. -/
private noncomputable def exteriorDrawingToPlaneGraph {S : SimpleGraph ℕ} {Z : Finset ℕ}
    {Ω : List ℕ} (ED : ExteriorDiskDrawing S Z Ω Z S none) : PlaneGraph where
  map :=
    { toNodeMap := ED.map
      real := fun z => !decide (∃ i : Fin Ω.length, ED.map.SameEdge z (ED.map.faceStep^[i.1] ED.f_out)) }
  outerFace := ED.f_out
  map_valid := by
    refine ⟨ED.isValid, ?_, ?_, ?_⟩
    · intro x
      have hse_inv : ∀ y, ED.map.SameEdge x y →
          (!decide (∃ i : Fin Ω.length, ED.map.SameEdge y (ED.map.faceStep^[i.1] ED.f_out))) =
          (!decide (∃ i : Fin Ω.length, ED.map.SameEdge x (ED.map.faceStep^[i.1] ED.f_out))) := by
        intro y hxy
        congr 1; apply decide_eq_decide.mpr
        exact ⟨fun ⟨i, hi⟩ => ⟨i, hxy.trans hi⟩, fun ⟨i, hi⟩ => ⟨i, hxy.symm.trans hi⟩⟩
      exact ⟨hse_inv _ (ED.map.sameEdge_t0 x), hse_inv _ (ED.map.sameEdge_t2 x)⟩
    · intro x hx
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists] at hx
      obtain ⟨u, v, hu, hv, hadj⟩ := ED.nonRim_simple x hx (fun _ _ hc => by cases hc)
      refine ⟨?_, ?_, ?_⟩
      · exact hu ▸ Option.some_ne_none u
      · exact hv ▸ Option.some_ne_none v
      · intro heq; exact hadj.ne (Option.some.inj (hu.symm.trans (heq.trans hv)))
    · intro x y hx hy hpair
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists] at hx hy
      obtain ⟨u, v, hu, hv, _⟩ := ED.nonRim_simple x hx (fun _ _ hc => by cases hc)
      obtain ⟨u', v', hu', hv', _⟩ := ED.nonRim_simple y hy (fun _ _ hc => by cases hc)
      change s(ED.map.lab x, ED.map.lab (ED.map.t0 x)) = s(ED.map.lab y, ED.map.lab (ED.map.t0 y)) at hpair
      rw [hu, hv, hu', hv', Sym2.eq_iff] at hpair
      have hpair' : (ED.map.lab y = some u ∧ ED.map.lab (ED.map.t0 y) = some v) ∨
          (ED.map.lab y = some v ∧ ED.map.lab (ED.map.t0 y) = some u) := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hu'.trans h1.symm, hv'.trans h2.symm⟩
        · exact Or.inr ⟨hu'.trans h2.symm, hv'.trans h1.symm⟩
      exact ED.nonRim_unique x y hx (fun _ _ hc => by cases hc) hy (fun _ _ hc => by cases hc) u v hu hv hpair'
  map_sphere := ED.eulerChar

open Classical in
private lemma exteriorDrawingToPlaneGraph_adj {S : SimpleGraph ℕ} {Z : Finset ℕ} {Ω : List ℕ}
    (ED : ExteriorDiskDrawing S Z Ω Z S none) :
    (exteriorDrawingToPlaneGraph ED).adj = S := by
  ext u v
  constructor
  · rintro ⟨z, hreal, hu, hv⟩
    simp only [exteriorDrawingToPlaneGraph, Bool.not_eq_true', decide_eq_false_iff_not, not_exists] at hreal
    obtain ⟨u', v', hu', hv', hadj⟩ := ED.nonRim_simple z hreal (fun _ _ hc => by cases hc)
    have h1 := Option.some.inj (hu.symm.trans hu')
    have h2 := Option.some.inj (hv.symm.trans hv')
    rwa [h1, h2]
  · intro hadj
    obtain ⟨z, hu, hv, hnr, _⟩ := ED.extEdge u v hadj
    refine ⟨z, ?_, hu, hv⟩
    simp only [exteriorDrawingToPlaneGraph, Bool.not_eq_true', decide_eq_false_iff_not, not_exists]
    exact hnr

private lemma exteriorDrawingToPlaneGraph_verts {S : SimpleGraph ℕ} {Z : Finset ℕ} {Ω : List ℕ}
    (ED : ExteriorDiskDrawing S Z Ω Z S none) :
    (exteriorDrawingToPlaneGraph ED).verts = Z := by
  ext v
  rw [(exteriorDrawingToPlaneGraph ED).mem_verts_iff]
  exact ED.isNode_iff v

/-- Torso shortcutting of a walk `w` in `K` between `a, b ∈ Z`: produces a walk in `setTorso K Z`
whose vertices all lie in `w.support ∩ Z`. -/
private lemma torso_shortcut_walk {K : Graph} (hK : K.IsValid) {Z : Finset ℕ}
    {a b : ℕ} (ha : a ∈ Z) (hb : b ∈ Z) (w : K.adj.Walk a b) :
    ∃ wt : (setTorso K Z).Walk a b, ∀ z ∈ wt.support, z ∈ w.support ∧ z ∈ Z := by
  suffices h : ∀ (n : ℕ) {a b : ℕ} (w : K.adj.Walk a b),
      w.length ≤ n → a ∈ Z → b ∈ Z →
      ∃ wt : (setTorso K Z).Walk a b, ∀ z ∈ wt.support, z ∈ w.support ∧ z ∈ Z from
    h w.length w le_rfl ha hb
  intro n
  induction n with
  | zero =>
    intro a b w hlen ha _
    have hab := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hab
    exact ⟨SimpleGraph.Walk.nil, fun z hz => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact ⟨hz ▸ SimpleGraph.Walk.start_mem_support w, hz ▸ ha⟩⟩
  | succ n ih =>
    intro a b w hlen ha hb
    cases w with
    | nil =>
      exact ⟨SimpleGraph.Walk.nil, fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact ⟨hz ▸ SimpleGraph.Walk.start_mem_support _, hz ▸ ha⟩⟩
    | @cons _ c _ hac rest =>
      by_cases hcZ : c ∈ Z
      · obtain ⟨wt, hwt⟩ := ih rest (by simp at hlen; wr_omega) hcZ hb
        have hadjT : (setTorso K Z).Adj a c := ⟨hac.ne, ha, hcZ, Or.inl hac⟩
        refine ⟨SimpleGraph.Walk.cons hadjT wt, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ⟨by simp, ha⟩
        · obtain ⟨h1, h2⟩ := hwt z hz'
          exact ⟨List.mem_cons_of_mem a h1, h2⟩
      · -- Find the FIRST vertex `d ∈ rest.support` with `d ∈ Z`!
        have hfirst : ∀ {u v : ℕ} (r : K.adj.Walk u v) (hu_lt : u < K.n) (huZ : u ∉ Z), v ∈ Z →
            ∃ d ∈ Z, ∃ (r2 : K.adj.Walk d v), r2.length < r.length ∧
              (∀ z ∈ r2.support, z ∈ r.support) ∧
              ∃ w' : ℕ, ∃ hw' : w' < K.n ∧ w' ∉ Z,
                (K.adj.induce {x | x < K.n ∧ x ∉ Z}).Reachable ⟨u, hu_lt, huZ⟩ ⟨w', hw'⟩ ∧
                K.adj.Adj w' d := by
          intro u v r
          induction r with
          | nil => intro _ hu hv; exact absurd hv hu
          | @cons u1 u2 v' h12 r' ihr =>
            intro hu1_lt hu1Z hvZ
            by_cases hu2Z : u2 ∈ Z
            · exact ⟨u2, hu2Z, r', by simp, fun z hz => List.mem_cons_of_mem u1 hz,
                u1, ⟨hu1_lt, hu1Z⟩, SimpleGraph.Reachable.refl _, h12⟩
            · have hu2_lt : u2 < K.n := (hK.adj_lt h12).2
              obtain ⟨d, hdZ, r2, hlen2, hsup2, w', hw', hr', hadj'⟩ := ihr hu2_lt hu2Z hvZ
              have hstep : (K.adj.induce {x | x < K.n ∧ x ∉ Z}).Adj ⟨u1, hu1_lt, hu1Z⟩ ⟨u2, hu2_lt, hu2Z⟩ := h12
              exact ⟨d, hdZ, r2, by simp; wr_omega, fun z hz => List.mem_cons_of_mem u1 (hsup2 z hz),
                w', hw', hstep.reachable.trans hr', hadj'⟩
        have hc_lt : c < K.n := (hK.adj_lt hac).2
        obtain ⟨d, hdZ, r2, hlen2, hsup2, w', hw', hr', hadj'⟩ := hfirst rest hc_lt hcZ hb
        obtain ⟨wt, hwt⟩ := ih r2 (by simp at hlen; wr_omega) hdZ hb
        by_cases had : a = d
        · subst had
          exact ⟨wt, fun z hz => ⟨List.mem_cons_of_mem a (hsup2 z (hwt z hz).1), (hwt z hz).2⟩⟩
        · have hadjT : (setTorso K Z).Adj a d :=
            ⟨had, ha, hdZ, Or.inr ⟨c, ⟨hc_lt, hcZ⟩, w', hw', hr', hac.symm, hadj'⟩⟩
          refine ⟨SimpleGraph.Walk.cons hadjT wt, fun z hz => ?_⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact ⟨by simp, ha⟩
          · obtain ⟨h1, h2⟩ := hwt z hz'
            exact ⟨List.mem_cons_of_mem a (hsup2 z h1), h2⟩

/-- Adjacency lift between two disjoint connected sets in `K` (each meeting `Z`) connected by a
single `K`-edge: their intersections with `Z` have an edge in `setTorso K Z`. -/
private lemma torso_join_of_connected_sets {K : Graph} (hK : K.IsValid) {Z A₁ A₂ : Finset ℕ}
    (hdisj : Disjoint A₁ A₂)
    (hconn1 : ∀ x ∈ A₁, ∀ y ∈ A₁, ∃ w : K.adj.Walk x y, ∀ z ∈ w.support, z ∈ A₁)
    (hconn2 : ∀ x ∈ A₂, ∀ y ∈ A₂, ∃ w : K.adj.Walk x y, ∀ z ∈ w.support, z ∈ A₂)
    (hne1 : (A₁ ∩ Z).Nonempty) (hne2 : (A₂ ∩ Z).Nonempty)
    {u₁ u₂ : ℕ} (hu₁ : u₁ ∈ A₁) (hu₂ : u₂ ∈ A₂) (hadj : K.adj.Adj u₁ u₂) :
    ∃ z₁ ∈ A₁ ∩ Z, ∃ z₂ ∈ A₂ ∩ Z, (setTorso K Z).Adj z₁ z₂ := by
  -- Helper: from `u ∈ A` to `A ∩ Z`, find first vertex in `Z`!
  have hfirst_A : ∀ {A : Finset ℕ} (hconn : ∀ x ∈ A, ∀ y ∈ A, ∃ w : K.adj.Walk x y, ∀ z ∈ w.support, z ∈ A)
      (hne : (A ∩ Z).Nonempty) {u : ℕ} (hu : u ∈ A) (hu_lt : u < K.n) (huZ : u ∉ Z),
      ∃ z ∈ A ∩ Z, ∃ w' : ℕ, ∃ hw' : w' < K.n ∧ w' ∉ Z,
        (K.adj.induce {x | x < K.n ∧ x ∉ Z}).Reachable ⟨u, hu_lt, huZ⟩ ⟨w', hw'⟩ ∧
        K.adj.Adj w' z := by
    intro A hconn ⟨z0, hz0⟩ u hu hu_lt huZ
    obtain ⟨w, hw⟩ := hconn u hu z0 (Finset.mem_inter.mp hz0).1
    have haux : ∀ {a b : ℕ} (q : K.adj.Walk a b) (ha_lt : a < K.n) (haZ : a ∉ Z), b ∈ Z → (∀ x ∈ q.support, x ∈ A) →
        ∃ z ∈ A ∩ Z, ∃ w' : ℕ, ∃ hw' : w' < K.n ∧ w' ∉ Z,
          (K.adj.induce {x | x < K.n ∧ x ∉ Z}).Reachable ⟨a, ha_lt, haZ⟩ ⟨w', hw'⟩ ∧ K.adj.Adj w' z := by
      intro a b q
      induction q with
      | nil => intro _ ha hb _; exact absurd hb ha
      | @cons a1 a2 b' h12 rest ih =>
        intro ha1_lt ha1Z hbZ hq
        by_cases ha2Z : a2 ∈ Z
        · exact ⟨a2, Finset.mem_inter.mpr ⟨hq a2 (by simp), ha2Z⟩, a1, ⟨ha1_lt, ha1Z⟩, SimpleGraph.Reachable.refl _, h12⟩
        · have ha2_lt : a2 < K.n := (hK.adj_lt h12).2
          obtain ⟨z, hz, w', hw', hr, h'⟩ := ih ha2_lt ha2Z hbZ (fun x hx => hq x (List.mem_cons_of_mem a1 hx))
          have hstep : (K.adj.induce {x | x < K.n ∧ x ∉ Z}).Adj ⟨a1, ha1_lt, ha1Z⟩ ⟨a2, ha2_lt, ha2Z⟩ := h12
          exact ⟨z, hz, w', hw', hstep.reachable.trans hr, h'⟩
    exact haux w hu_lt huZ (Finset.mem_inter.mp hz0).2 hw
  have hu1_lt : u₁ < K.n := (hK.adj_lt hadj).1
  have hu2_lt : u₂ < K.n := (hK.adj_lt hadj).2
  by_cases h1Z : u₁ ∈ Z <;> by_cases h2Z : u₂ ∈ Z
  · exact ⟨u₁, Finset.mem_inter.mpr ⟨hu₁, h1Z⟩, u₂, Finset.mem_inter.mpr ⟨hu₂, h2Z⟩,
      ⟨hadj.ne, h1Z, h2Z, Or.inl hadj⟩⟩
  · obtain ⟨z₂, hz₂, w₂, hw₂, hr₂, hadj₂⟩ := hfirst_A hconn2 hne2 hu₂ hu2_lt h2Z
    have hne : u₁ ≠ z₂ := fun h => Finset.disjoint_left.mp hdisj hu₁ (h ▸ (Finset.mem_inter.mp hz₂).1)
    exact ⟨u₁, Finset.mem_inter.mpr ⟨hu₁, h1Z⟩, z₂, hz₂,
      ⟨hne, h1Z, (Finset.mem_inter.mp hz₂).2, Or.inr ⟨u₂, ⟨hu2_lt, h2Z⟩, w₂, hw₂, hr₂, hadj.symm, hadj₂⟩⟩⟩
  · obtain ⟨z₁, hz₁, w₁, hw₁, hr₁, hadj₁⟩ := hfirst_A hconn1 hne1 hu₁ hu1_lt h1Z
    have hne : z₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz₁).1 (h ▸ hu₂)
    exact ⟨z₁, hz₁, u₂, Finset.mem_inter.mpr ⟨hu₂, h2Z⟩,
      ⟨hne, (Finset.mem_inter.mp hz₁).2, h2Z, Or.inr ⟨w₁, hw₁, u₁, ⟨hu1_lt, h1Z⟩, hr₁.symm, hadj₁, hadj⟩⟩⟩
  · obtain ⟨z₁, hz₁, w₁, hw₁, hr₁, hadj₁⟩ := hfirst_A hconn1 hne1 hu₁ hu1_lt h1Z
    obtain ⟨z₂, hz₂, w₂, hw₂, hr₂, hadj₂⟩ := hfirst_A hconn2 hne2 hu₂ hu2_lt h2Z
    have hne : z₁ ≠ z₂ := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz₁).1 (h ▸ (Finset.mem_inter.mp hz₂).1)
    have hstep : (K.adj.induce {x | x < K.n ∧ x ∉ Z}).Adj ⟨u₁, hu1_lt, h1Z⟩ ⟨u₂, hu2_lt, h2Z⟩ := hadj
    exact ⟨z₁, hz₁, z₂, hz₂,
      ⟨hne, (Finset.mem_inter.mp hz₁).2, (Finset.mem_inter.mp hz₂).2,
        Or.inr ⟨w₁, hw₁, w₂, hw₂, hr₁.symm.trans (hstep.reachable.trans hr₂), hadj₁, hadj₂⟩⟩⟩

/-! ## Section 3: Greedily growing an `N × N` grid minor to a full partition of `D` -/

/-- Given a connected set `D` in `S` and an `N × N` family of pairwise disjoint nonempty connected
cells `Cell : Fin N → Fin N → Finset ℕ` inside `D` with grid adjacencies, greedily absorb all
remaining vertices of `D` into adjacent cells to obtain a full `N × N` partition of `D`. -/
private lemma grow_grid_to_partition {S : SimpleGraph ℕ} {D : Finset ℕ} {N : ℕ}
    (hN : 0 < N)
    (hD_conn : (S.induce (D : Set ℕ)).Connected)
    (Cell : Fin N → Fin N → Finset ℕ)
    (hsub : ∀ r c, Cell r c ⊆ D)
    (hne : ∀ r c, (Cell r c).Nonempty)
    (hdisj : ∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (Cell r₁ c₁) (Cell r₂ c₂))
    (hconn : ∀ r c, ∀ u ∈ Cell r c, ∀ v ∈ Cell r c, ∃ w : S.Walk u v, ∀ x ∈ w.support, x ∈ Cell r c)
    (hadj : ∀ p₁ p₂ : Fin N × Fin N, CellGridAdj p₁ p₂ →
      ∃ u ∈ Cell p₁.1 p₁.2, ∃ v ∈ Cell p₂.1 p₂.2, S.Adj u v) :
    ∃ Part : Fin N → Fin N → Finset ℕ,
      (∀ r c, Part r c ⊆ D) ∧
      (∀ r c, (Part r c).Nonempty) ∧
      (∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (Part r₁ c₁) (Part r₂ c₂)) ∧
      (∀ v ∈ D, ∃ r c, v ∈ Part r c) ∧
      (∀ r c, ∀ u ∈ Part r c, ∀ v ∈ Part r c, ∃ w : S.Walk u v, ∀ x ∈ w.support, x ∈ Part r c) ∧
      (∀ p₁ p₂ : Fin N × Fin N, CellGridAdj p₁ p₂ →
        ∃ u ∈ Part p₁.1 p₁.2, ∃ v ∈ Part p₂.1 p₂.2, S.Adj u v) := by
  classical
  let used (C : Fin N → Fin N → Finset ℕ) : Finset ℕ :=
    (Finset.univ : Finset (Fin N × Fin N)).biUnion fun p => C p.1 p.2
  suffices h : ∀ (rem : ℕ) (C : Fin N → Fin N → Finset ℕ),
      (D \ used C).card ≤ rem →
      (∀ r c, C r c ⊆ D) →
      (∀ r c, (C r c).Nonempty) →
      (∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (C r₁ c₁) (C r₂ c₂)) →
      (∀ r c, ∀ u ∈ C r c, ∀ v ∈ C r c, ∃ w : S.Walk u v, ∀ x ∈ w.support, x ∈ C r c) →
      (∀ p₁ p₂ : Fin N × Fin N, CellGridAdj p₁ p₂ →
        ∃ u ∈ C p₁.1 p₁.2, ∃ v ∈ C p₂.1 p₂.2, S.Adj u v) →
      ∃ Part : Fin N → Fin N → Finset ℕ,
        (∀ r c, Part r c ⊆ D) ∧
        (∀ r c, (Part r c).Nonempty) ∧
        (∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (Part r₁ c₁) (Part r₂ c₂)) ∧
        (∀ v ∈ D, ∃ r c, v ∈ Part r c) ∧
        (∀ r c, ∀ u ∈ Part r c, ∀ v ∈ Part r c, ∃ w : S.Walk u v, ∀ x ∈ w.support, x ∈ Part r c) ∧
        (∀ p₁ p₂ : Fin N × Fin N, CellGridAdj p₁ p₂ →
          ∃ u ∈ Part p₁.1 p₁.2, ∃ v ∈ Part p₂.1 p₂.2, S.Adj u v) from
    h (D \ used Cell).card Cell le_rfl hsub hne hdisj hconn hadj
  intro rem
  induction rem with
  | zero =>
    intro C hcard hsubC hneC hdisjC hconnC hadjC
    have hempty : D \ used C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨C, hsubC, hneC, hdisjC, fun v hv => ?_, hconnC, hadjC⟩
    have hvU : v ∈ used C := by
      by_contra hnot
      have : v ∈ D \ used C := Finset.mem_sdiff.mpr ⟨hv, hnot⟩
      rw [hempty] at this; exact Finset.notMem_empty v this
    obtain ⟨⟨r, c⟩, _, hvc⟩ := Finset.mem_biUnion.mp hvU
    exact ⟨r, c, hvc⟩
  | succ rem ih =>
    intro C hcard hsubC hneC hdisjC hconnC hadjC
    by_cases hdone : (D \ used C).card = 0
    · have hempty : D \ used C = ∅ := Finset.card_eq_zero.mp hdone
      refine ⟨C, hsubC, hneC, hdisjC, fun v hv => ?_, hconnC, hadjC⟩
      have hvU : v ∈ used C := by
        by_contra hnot
        have : v ∈ D \ used C := Finset.mem_sdiff.mpr ⟨hv, hnot⟩
        rw [hempty] at this; exact Finset.notMem_empty v this
      obtain ⟨⟨r, c⟩, _, hvc⟩ := Finset.mem_biUnion.mp hvU
      exact ⟨r, c, hvc⟩
    · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hdone)
      have hv₀D := (Finset.mem_sdiff.mp hv₀).1
      have hv₀notU := (Finset.mem_sdiff.mp hv₀).2
      obtain ⟨u₀, hu₀⟩ := hneC ⟨0, hN⟩ ⟨0, hN⟩
      have hu₀D : u₀ ∈ D := hsubC ⟨0, hN⟩ ⟨0, hN⟩ hu₀
      have hu₀U : u₀ ∈ used C := Finset.mem_biUnion.mpr ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _, hu₀⟩
      obtain ⟨w⟩ := hD_conn.preconnected ⟨v₀, hv₀D⟩ ⟨u₀, hu₀D⟩
      -- Find a vertex `x ∈ D \ used C` adjacent in `S` to some `y ∈ used C`!
      have hfind : ∀ {a b : (D : Set ℕ)} (q : (S.induce (D : Set ℕ)).Walk a b),
          a.1 ∉ used C → b.1 ∈ used C →
          ∃ x ∈ D \ used C, ∃ y ∈ used C, S.Adj x y := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact absurd hb ha
        | @cons a1 a2 b' h12 rest ihq =>
          intro ha1 hb
          by_cases ha2 : a2.1 ∈ used C
          · exact ⟨a1.1, Finset.mem_sdiff.mpr ⟨a1.2, ha1⟩, a2.1, ha2, h12⟩
          · exact ihq ha2 hb
      obtain ⟨x, hx_sdiff, y, hyU, hxy⟩ := hfind w hv₀notU hu₀U
      have hxD := (Finset.mem_sdiff.mp hx_sdiff).1
      have hxnotU := (Finset.mem_sdiff.mp hx_sdiff).2
      obtain ⟨⟨r₀, c₀⟩, _, hyC⟩ := Finset.mem_biUnion.mp hyU
      let C' : Fin N → Fin N → Finset ℕ := fun r c =>
        if (r, c) = (r₀, c₀) then insert x (C r c) else C r c
      have hC_sub_C' : ∀ r c, C r c ⊆ C' r c := fun r c => by
        dsimp only [C']; split_ifs; exact Finset.subset_insert x _; exact Finset.Subset.rfl
      have hused' : used C' = insert x (used C) := by
        ext z
        simp only [used, C', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨⟨r, c⟩, hz⟩
          split_ifs at hz with heq
          · rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Or.inl rfl
            · exact Or.inr ⟨(r, c), hz'⟩
          · exact Or.inr ⟨(r, c), hz⟩
        · rintro (rfl | ⟨⟨r, c⟩, hz⟩)
          · exact ⟨(r₀, c₀), by simp⟩
          · exact ⟨(r, c), by split_ifs; exact Finset.mem_insert_of_mem hz; exact hz⟩
      have hcard' : (D \ used C').card ≤ rem := by
        rw [hused']
        have hsub_sd : D \ insert x (used C) = (D \ used C).erase x := by
          ext z; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        rw [hsub_sd, Finset.card_erase_of_mem hx_sdiff]; wr_omega
      refine ih C' hcard'
        (fun r c z hz => by
          dsimp only [C'] at hz; split_ifs at hz
          · rcases Finset.mem_insert.mp hz with rfl | hz'; exact hxD; exact hsubC r c hz'
          · exact hsubC r c hz)
        (fun r c => (hneC r c).mono (hC_sub_C' r c))
        (fun r₁ c₁ r₂ c₂ hne' => by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          have hx_notC : ∀ r c, x ∉ C r c := fun r c h =>
            hxnotU (Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_univ _, h⟩)
          dsimp only [C'] at hz1 hz2
          split_ifs at hz1 with h1 <;> split_ifs at hz2 with h2
          · exact hne' (h1.trans h2.symm)
          · rcases Finset.mem_insert.mp hz1 with rfl | hz1'
            · exact hx_notC r₂ c₂ hz2
            · exact Finset.disjoint_left.mp (hdisjC r₁ c₁ r₂ c₂ hne') hz1' hz2
          · rcases Finset.mem_insert.mp hz2 with rfl | hz2'
            · exact hx_notC r₁ c₁ hz1
            · exact Finset.disjoint_left.mp (hdisjC r₁ c₁ r₂ c₂ hne') hz1 hz2'
          · exact Finset.disjoint_left.mp (hdisjC r₁ c₁ r₂ c₂ hne') hz1 hz2)
        (fun r c u hu v hv => by
          dsimp only [C'] at hu hv ⊢
          split_ifs at hu hv ⊢ with heq
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            have hto_y : ∀ a ∈ insert x (C r c), ∃ w : S.Walk a y, ∀ z ∈ w.support, z ∈ insert x (C r c) := by
              intro a ha
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · exact ⟨SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil, fun z hz => by
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hz
                  rcases hz with rfl | rfl
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem hyC⟩
              · obtain ⟨w, hw⟩ := hconnC r c a ha' y hyC
                exact ⟨w, fun z hz => Finset.mem_insert_of_mem (hw z hz)⟩
            obtain ⟨wu, hwu⟩ := hto_y u hu
            obtain ⟨wv, hwv⟩ := hto_y v hv
            refine ⟨wu.append wv.reverse, fun z hz => ?_⟩
            rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
            rcases hz with h1 | h2
            · exact hwu z h1
            · have := List.mem_of_mem_tail h2
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
              exact hwv z this
          · exact hconnC r c u hu v hv)
        (fun p₁ p₂ hga => by
          obtain ⟨u, hu, v, hv, huv⟩ := hadjC p₁ p₂ hga
          exact ⟨u, hC_sub_C' _ _ hu, v, hC_sub_C' _ _ hv, huv⟩)

/-! ## Section 4: Finding a `B`-free `(2q + 4) × (2q + 4)` block in the middle `6(q + 2)` square -/

/-- **Planar `B`-free block theorem (the apex-or-folio step of Lemma 14.1):**
Given a `PlaneGraph` `Γ` with vertex set `Z`, a partition `Part` of `D ⊆ Z` into `8 * (q + 2)`
square cells (`1 ≤ q`), and a connected complement `Z \ D` with `B = N_Γ(Z \ D) ∩ D`, at least one
of the nine `(2q + 4) × (2q + 4)` blocks in the middle `6(q + 2) × 6(q + 2)` subgrid of `Part` is
completely disjoint from `B`. -/
private lemma exists_Bfree_block {Γ : PlaneGraph} {Z D B : Finset ℕ} {q : ℕ} (hq : 1 ≤ q)
    (hΓ_verts : Γ.verts = Z) (hDZ : D ⊆ Z)
    (hZD_conn : (Γ.adj.induce ((Z \ D : Finset ℕ) : Set ℕ)).Connected)
    (hB_def : ∀ v ∈ B, v ∈ D ∧ ∃ w ∈ Z \ D, Γ.adj.Adj v w)
    (Part : Fin (8 * (q + 2)) → Fin (8 * (q + 2)) → Finset ℕ)
    (hP_sub : ∀ r c, Part r c ⊆ D)
    (hP_ne : ∀ r c, (Part r c).Nonempty)
    (hP_disj : ∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (Part r₁ c₁) (Part r₂ c₂))
    (hP_cov : ∀ v ∈ D, ∃ r c, v ∈ Part r c)
    (hP_conn : ∀ r c, ∀ u ∈ Part r c, ∀ v ∈ Part r c, ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ Part r c)
    (hP_adj : ∀ p₁ p₂ : Fin (8 * (q + 2)) × Fin (8 * (q + 2)), CellGridAdj p₁ p₂ →
      ∃ u ∈ Part p₁.1 p₁.2, ∃ v ∈ Part p₂.1 p₂.2, Γ.adj.Adj u v) :
    ∃ (bi bj : Fin 3),
      let m := 2 * q + 4
      let r₀ := q + 2 + bi.1 * m
      let c₀ := q + 2 + bj.1 * m
      ∀ (i j : Fin m), Disjoint (Part ⟨r₀ + i.1, by have h1 : bi.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := bi.2; wr_omega); have := i.2; wr_omega⟩
                                      ⟨c₀ + j.1, by have h1 : bj.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := bj.2; wr_omega); have := j.2; wr_omega⟩) B := by
  classical
  let m := 2 * q + 4
  by_contra hall
  push Not at hall
  -- Define the 9 blocks `Blk : Fin 3 → Fin 3 → Finset ℕ` in the middle `6(q + 2) × 6(q + 2)`!
  let Blk (bi bj : Fin 3) : Finset ℕ :=
    ((Finset.univ : Finset (Fin m × Fin m))).biUnion fun p =>
      Part ⟨q + 2 + bi.1 * m + p.1.1, by have h1 : bi.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := bi.2; wr_omega); have := p.1.2; wr_omega⟩
           ⟨q + 2 + bj.1 * m + p.2.1, by have h1 : bj.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := bj.2; wr_omega); have := p.2.2; wr_omega⟩
  have hBlk_sub_D : ∀ bi bj, Blk bi bj ⊆ D := fun bi bj v hv => by
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hv
    exact hP_sub _ _ hp
  have hBlk_ne : ∀ bi bj, (Blk bi bj).Nonempty := fun bi bj => by
    obtain ⟨v, hv⟩ := hP_ne ⟨q + 2 + bi.1 * m, by have h1 : bi.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := bi.2; wr_omega); wr_omega⟩
      ⟨q + 2 + bj.1 * m, by have h1 : bj.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := bj.2; wr_omega); wr_omega⟩
    exact ⟨v, Finset.mem_biUnion.mpr ⟨(⟨0, by wr_omega⟩, ⟨0, by wr_omega⟩), Finset.mem_univ _, by simpa using hv⟩⟩
  have hBlk_disj : ∀ b1 c1 b2 c2 : Fin 3, (b1, c1) ≠ (b2, c2) → Disjoint (Blk b1 c1) (Blk b2 c2) := by
    intro b1 c1 b2 c2 hne
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨⟨i1, j1⟩, _, h1⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨⟨i2, j2⟩, _, h2⟩ := Finset.mem_biUnion.mp hv2
    have hne_idx : ((⟨q + 2 + b1.1 * m + i1.1, by have h := Nat.mul_le_mul_right m (by have := b1.2; wr_omega : b1.1 ≤ 2); have := i1.2; wr_omega⟩,
                     ⟨q + 2 + c1.1 * m + j1.1, by have h := Nat.mul_le_mul_right m (by have := c1.2; wr_omega : c1.1 ≤ 2); have := j1.2; wr_omega⟩) :
                     Fin (8 * (q + 2)) × Fin (8 * (q + 2))) ≠
                    (⟨q + 2 + b2.1 * m + i2.1, by have h := Nat.mul_le_mul_right m (by have := b2.2; wr_omega : b2.1 ≤ 2); have := i2.2; wr_omega⟩,
                     ⟨q + 2 + c2.1 * m + j2.1, by have h := Nat.mul_le_mul_right m (by have := c2.2; wr_omega : c2.1 ≤ 2); have := j2.2; wr_omega⟩) := by
      intro heq
      have h1' : b1.1 * m + i1.1 = b2.1 * m + i2.1 := by
        have := congrArg (fun p : Fin (8 * (q + 2)) × Fin (8 * (q + 2)) => p.1.1) heq; dsimp at this; wr_omega
      have h2' : c1.1 * m + j1.1 = c2.1 * m + j2.1 := by
        have := congrArg (fun p : Fin (8 * (q + 2)) × Fin (8 * (q + 2)) => p.2.1) heq; dsimp at this; wr_omega
      have hb : b1.1 = b2.1 := by
        have hi1 := i1.2; have hi2 := i2.2
        have h1d : (b1.1 * m + i1.1) / m = b1.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by wr_omega : 0 < m), Nat.div_eq_of_lt hi1, Nat.zero_add]
        have h2d : (b2.1 * m + i2.1) / m = b2.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by wr_omega : 0 < m), Nat.div_eq_of_lt hi2, Nat.zero_add]
        rw [← h1d, ← h2d, h1']
      have hc : c1.1 = c2.1 := by
        have hj1 := j1.2; have hj2 := j2.2
        have h1d : (c1.1 * m + j1.1) / m = c1.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by wr_omega : 0 < m), Nat.div_eq_of_lt hj1, Nat.zero_add]
        have h2d : (c2.1 * m + j2.1) / m = c2.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by wr_omega : 0 < m), Nat.div_eq_of_lt hj2, Nat.zero_add]
        rw [← h1d, ← h2d, h2']
      exact hne (Prod.ext (Fin.ext hb) (Fin.ext hc))
    exact Finset.disjoint_left.mp (hP_disj _ _ _ _ hne_idx) h1 h2
  -- Helper: connectivity of any sub-rectangle of `Part`!
  have hrect_conn : ∀ (r₁ r₂ c₁ c₂ : ℕ), r₁ < r₂ → r₂ ≤ 8 * (q + 2) → c₁ < c₂ → c₂ ≤ 8 * (q + 2) →
      let R := ((Finset.univ : Finset (Fin (8 * (q + 2)) × Fin (8 * (q + 2)))).filter
        fun p => r₁ ≤ p.1.1 ∧ p.1.1 < r₂ ∧ c₁ ≤ p.2.1 ∧ p.2.1 < c₂).biUnion fun p => Part p.1 p.2
      ∀ u ∈ R, ∀ v ∈ R, ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ R := by
    intro r₁ r₂ c₁ c₂ hr1 hr2 hc1 hc2 R
    have hstep : ∀ p₁ p₂ : Fin (8 * (q + 2)) × Fin (8 * (q + 2)),
        (r₁ ≤ p₁.1.1 ∧ p₁.1.1 < r₂ ∧ c₁ ≤ p₁.2.1 ∧ p₁.2.1 < c₂) →
        (r₁ ≤ p₂.1.1 ∧ p₂.1.1 < r₂ ∧ c₁ ≤ p₂.2.1 ∧ p₂.2.1 < c₂) →
        CellGridAdj p₁ p₂ →
        ∀ u ∈ Part p₁.1 p₁.2, ∀ v ∈ Part p₂.1 p₂.2,
          ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ R := by
      intro p₁ p₂ hp1 hp2 hga u hu v hv
      obtain ⟨a1, ha1, a2, ha2, h12⟩ := hP_adj p₁ p₂ hga
      obtain ⟨w1, hw1⟩ := hP_conn p₁.1 p₁.2 u hu a1 ha1
      obtain ⟨w2, hw2⟩ := hP_conn p₂.1 p₂.2 a2 ha2 v hv
      refine ⟨w1.append (SimpleGraph.Walk.cons h12 w2), fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩, hw1 x h1⟩
      · rw [SimpleGraph.Walk.support_cons, List.tail_cons] at h2
        exact Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩, hw2 x h2⟩
    have hto_corner : ∀ (dr dc : ℕ) (hdr : r₁ + dr < r₂) (hdc : c₁ + dc < c₂),
        ∀ u ∈ Part ⟨r₁ + dr, by wr_omega⟩ ⟨c₁ + dc, by wr_omega⟩,
        ∃ v0 ∈ Part ⟨r₁, by wr_omega⟩ ⟨c₁, by wr_omega⟩,
        ∃ w : Γ.adj.Walk u v0, ∀ x ∈ w.support, x ∈ R := by
      intro dr
      induction dr with
      | zero =>
        intro dc
        induction dc with
        | zero =>
          intro _ _ u hu
          exact ⟨u, by simpa using hu, SimpleGraph.Walk.nil, fun x hx => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
            exact Finset.mem_biUnion.mpr ⟨(⟨r₁, by wr_omega⟩, ⟨c₁, by wr_omega⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨le_rfl, hr1, le_rfl, hc1⟩⟩, by simpa [hx] using hu⟩⟩
        | succ dc ihc =>
          intro hdr hdc u hu
          obtain ⟨v1, hv1⟩ := hP_ne ⟨r₁ + 0, by wr_omega⟩ ⟨c₁ + dc, by wr_omega⟩
          obtain ⟨w1, hw1⟩ := hstep (⟨r₁ + 0, by wr_omega⟩, ⟨c₁ + (dc + 1), by wr_omega⟩)
            (⟨r₁ + 0, by wr_omega⟩, ⟨c₁ + dc, by wr_omega⟩)
            ⟨by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩
            ⟨by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩
            (by dsimp [CellGridAdj]; wr_omega) u hu v1 hv1
          obtain ⟨v0, hv0, w2, hw2⟩ := ihc hdr (by wr_omega) v1 hv1
          refine ⟨v0, hv0, w1.append w2, fun x hx => ?_⟩
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
          rcases hx with h1 | h2
          · exact hw1 x h1
          · exact hw2 x (List.mem_of_mem_tail h2)
      | succ dr ihr =>
        intro dc hdr hdc u hu
        obtain ⟨v1, hv1⟩ := hP_ne ⟨r₁ + dr, by wr_omega⟩ ⟨c₁ + dc, by wr_omega⟩
        obtain ⟨w1, hw1⟩ := hstep (⟨r₁ + (dr + 1), by wr_omega⟩, ⟨c₁ + dc, by wr_omega⟩)
          (⟨r₁ + dr, by wr_omega⟩, ⟨c₁ + dc, by wr_omega⟩)
          ⟨by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩
          ⟨by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩
          (by dsimp [CellGridAdj]; wr_omega) u hu v1 hv1
        obtain ⟨v0, hv0, w2, hw2⟩ := ihr dc (by wr_omega) hdc v1 hv1
        refine ⟨v0, hv0, w1.append w2, fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hw1 x h1
        · exact hw2 x (List.mem_of_mem_tail h2)
    intro u hu v hv
    obtain ⟨pu, hpu, hup⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨pv, hpv, hvp⟩ := Finset.mem_biUnion.mp hv
    have hpu' := (Finset.mem_filter.mp hpu).2
    have hpv' := (Finset.mem_filter.mp hpv).2
    have hpu1 : (⟨r₁ + (pu.1.1 - r₁), by wr_omega⟩ : Fin (8 * (q + 2))) = pu.1 := Fin.ext (by dsimp; wr_omega)
    have hpu2 : (⟨c₁ + (pu.2.1 - c₁), by wr_omega⟩ : Fin (8 * (q + 2))) = pu.2 := Fin.ext (by dsimp; wr_omega)
    have hpv1 : (⟨r₁ + (pv.1.1 - r₁), by wr_omega⟩ : Fin (8 * (q + 2))) = pv.1 := Fin.ext (by dsimp; wr_omega)
    have hpv2 : (⟨c₁ + (pv.2.1 - c₁), by wr_omega⟩ : Fin (8 * (q + 2))) = pv.2 := Fin.ext (by dsimp; wr_omega)
    obtain ⟨u0, hu0, wu, hwu⟩ := hto_corner (pu.1.1 - r₁) (pu.2.1 - c₁) (by wr_omega) (by wr_omega) u
      (by rwa [hpu1, hpu2])
    obtain ⟨v0, hv0, wv, hwv⟩ := hto_corner (pv.1.1 - r₁) (pv.2.1 - c₁) (by wr_omega) (by wr_omega) v
      (by rwa [hpv1, hpv2])
    obtain ⟨wm, hwm⟩ := hP_conn ⟨r₁, by wr_omega⟩ ⟨c₁, by wr_omega⟩ u0 hu0 v0 hv0
    refine ⟨(wu.append wm).append wv.reverse, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
    rcases hx with h1 | h2
    · rw [SimpleGraph.Walk.support_append, List.mem_append] at h1
      rcases h1 with h1a | h1b
      · exact hwu x h1a
      · exact Finset.mem_biUnion.mpr ⟨(⟨r₁, by wr_omega⟩, ⟨c₁, by wr_omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨le_rfl, hr1, le_rfl, hc1⟩⟩, hwm x (List.mem_of_mem_tail h1b)⟩
    · have := List.mem_of_mem_tail h2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
      exact hwv x this
  have hBlk_conn : ∀ bi bj : Fin 3, ∀ u ∈ Blk bi bj, ∀ v ∈ Blk bi bj,
      ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ Blk bi bj := by
    intro bi bj
    have hbi_m : bi.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := bi.2; wr_omega)
    have hbj_m : bj.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := bj.2; wr_omega)
    have hEq : Blk bi bj = ((Finset.univ : Finset (Fin (8 * (q + 2)) × Fin (8 * (q + 2)))).filter
        fun p => q + 2 + bi.1 * m ≤ p.1.1 ∧ p.1.1 < q + 2 + bi.1 * m + m ∧
                 q + 2 + bj.1 * m ≤ p.2.1 ∧ p.2.1 < q + 2 + bj.1 * m + m).biUnion fun p => Part p.1 p.2 := by
      ext x; simp only [Blk, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, j⟩, hx⟩
        exact ⟨(⟨q + 2 + bi.1 * m + i.1, by have := i.2; wr_omega⟩,
                ⟨q + 2 + bj.1 * m + j.1, by have := j.2; wr_omega⟩),
          ⟨by dsimp; wr_omega, by dsimp; have := i.2; wr_omega, by dsimp; wr_omega, by dsimp; have := j.2; wr_omega⟩, hx⟩
      · rintro ⟨⟨r, c⟩, ⟨h1, h2, h3, h4⟩, hx⟩
        dsimp only at h1 h2 h3 h4
        have hr_eq : (⟨q + 2 + bi.1 * m + (r.1 - (q + 2 + bi.1 * m)), by wr_omega⟩ : Fin (8 * (q + 2))) = r :=
          Fin.ext (by dsimp; wr_omega)
        have hc_eq : (⟨q + 2 + bj.1 * m + (c.1 - (q + 2 + bj.1 * m)), by wr_omega⟩ : Fin (8 * (q + 2))) = c :=
          Fin.ext (by dsimp; wr_omega)
        exact ⟨(⟨r.1 - (q + 2 + bi.1 * m), by wr_omega⟩, ⟨c.1 - (q + 2 + bj.1 * m), by wr_omega⟩), by rwa [hr_eq, hc_eq]⟩
    rw [hEq]
    exact hrect_conn _ _ _ _ (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
  have hBlk_adj : ∀ p₁ p₂ : Fin 3 × Fin 3, CellGridAdj p₁ p₂ →
      ∃ u ∈ Blk p₁.1 p₁.2, ∃ v ∈ Blk p₂.1 p₂.2, Γ.adj.Adj u v := by
    intro ⟨b1, c1⟩ ⟨b2, c2⟩ hga
    have hb1m : b1.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := b1.2; wr_omega)
    have hc1m : c1.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := c1.2; wr_omega)
    have hb2m : b2.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := b2.2; wr_omega)
    have hc2m : c2.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := c2.2; wr_omega)
    have hcase : (b1.1 = b2.1 ∧ (c1.1 + 1 = c2.1 ∨ c2.1 + 1 = c1.1)) ∨
        (c1.1 = c2.1 ∧ (b1.1 + 1 = b2.1 ∨ b2.1 + 1 = b1.1)) := by
      dsimp only [CellGridAdj] at hga; wr_omega
    rcases hcase with ⟨hb, hc | hc⟩ | ⟨hc, hb | hb⟩
    · have hmul : (c2.1 : ℤ) * (m : ℤ) = (c1.1 : ℤ) * (m : ℤ) + (m : ℤ) := by
        exact_mod_cast (show c2.1 * m = c1.1 * m + m by rw [← hc, Nat.add_mul, one_mul])
      obtain ⟨u, hu, v, hv, huv⟩ := hP_adj
        (⟨q + 2 + b1.1 * m, by wr_omega⟩, ⟨q + 2 + c1.1 * m + (m - 1), by wr_omega⟩)
        (⟨q + 2 + b2.1 * m, by wr_omega⟩, ⟨q + 2 + c2.1 * m, by wr_omega⟩)
        (by dsimp [CellGridAdj]; rw [hb, hmul]; wr_omega)
      refine ⟨u, Finset.mem_biUnion.mpr ⟨(⟨0, by wr_omega⟩, ⟨m - 1, by wr_omega⟩), Finset.mem_univ _, by simpa using hu⟩,
        v, Finset.mem_biUnion.mpr ⟨(⟨0, by wr_omega⟩, ⟨0, by wr_omega⟩), Finset.mem_univ _, by simpa using hv⟩, huv⟩
    · have hmul : (c1.1 : ℤ) * (m : ℤ) = (c2.1 : ℤ) * (m : ℤ) + (m : ℤ) := by
        exact_mod_cast (show c1.1 * m = c2.1 * m + m by rw [← hc, Nat.add_mul, one_mul])
      obtain ⟨u, hu, v, hv, huv⟩ := hP_adj
        (⟨q + 2 + b1.1 * m, by wr_omega⟩, ⟨q + 2 + c1.1 * m, by wr_omega⟩)
        (⟨q + 2 + b2.1 * m, by wr_omega⟩, ⟨q + 2 + c2.1 * m + (m - 1), by wr_omega⟩)
        (by dsimp [CellGridAdj]; rw [hb, hmul]; wr_omega)
      refine ⟨u, Finset.mem_biUnion.mpr ⟨(⟨0, by wr_omega⟩, ⟨0, by wr_omega⟩), Finset.mem_univ _, by simpa using hu⟩,
        v, Finset.mem_biUnion.mpr ⟨(⟨0, by wr_omega⟩, ⟨m - 1, by wr_omega⟩), Finset.mem_univ _, by simpa using hv⟩, huv⟩
    · have hmul : (b2.1 : ℤ) * (m : ℤ) = (b1.1 : ℤ) * (m : ℤ) + (m : ℤ) := by
        exact_mod_cast (show b2.1 * m = b1.1 * m + m by rw [← hb, Nat.add_mul, one_mul])
      obtain ⟨u, hu, v, hv, huv⟩ := hP_adj
        (⟨q + 2 + b1.1 * m + (m - 1), by wr_omega⟩, ⟨q + 2 + c1.1 * m, by wr_omega⟩)
        (⟨q + 2 + b2.1 * m, by wr_omega⟩, ⟨q + 2 + c2.1 * m, by wr_omega⟩)
        (by dsimp [CellGridAdj]; rw [hc, hmul]; wr_omega)
      refine ⟨u, Finset.mem_biUnion.mpr ⟨(⟨m - 1, by wr_omega⟩, ⟨0, by wr_omega⟩), Finset.mem_univ _, by simpa using hu⟩,
        v, Finset.mem_biUnion.mpr ⟨(⟨0, by wr_omega⟩, ⟨0, by wr_omega⟩), Finset.mem_univ _, by simpa using hv⟩, huv⟩
    · have hmul : (b1.1 : ℤ) * (m : ℤ) = (b2.1 : ℤ) * (m : ℤ) + (m : ℤ) := by
        exact_mod_cast (show b1.1 * m = b2.1 * m + m by rw [← hb, Nat.add_mul, one_mul])
      obtain ⟨u, hu, v, hv, huv⟩ := hP_adj
        (⟨q + 2 + b1.1 * m, by wr_omega⟩, ⟨q + 2 + c1.1 * m, by wr_omega⟩)
        (⟨q + 2 + b2.1 * m + (m - 1), by wr_omega⟩, ⟨q + 2 + c2.1 * m, by wr_omega⟩)
        (by dsimp [CellGridAdj]; rw [hc, hmul]; wr_omega)
      refine ⟨u, Finset.mem_biUnion.mpr ⟨(⟨0, by wr_omega⟩, ⟨0, by wr_omega⟩), Finset.mem_univ _, by simpa using hu⟩,
        v, Finset.mem_biUnion.mpr ⟨(⟨m - 1, by wr_omega⟩, ⟨0, by wr_omega⟩), Finset.mem_univ _, by simpa using hv⟩, huv⟩
  -- Every block `Blk bi bj` meets `B`, hence has an edge to `Z \ D`!
  have hBlk_hits_ZD : ∀ bi bj : Fin 3, ∃ u ∈ Blk bi bj, ∃ w ∈ Z \ D, Γ.adj.Adj u w := by
    intro bi bj
    have hall' := hall bi bj
    dsimp only at hall'
    push Not at hall'
    obtain ⟨i, j, hnot_disj⟩ := hall'
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨u, huP, huB⟩ := hnot_disj
    obtain ⟨_, w, hwZD, huw⟩ := hB_def u huB
    exact ⟨u, Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, huP⟩, w, hwZD, huw⟩
  -- Pick a temporary `outerFace` touching `Blk 0 0` and build `Super : GridPartition Γ_tmp 3 3`!
  obtain ⟨v00, hv00⟩ := hBlk_ne 0 0
  have hv00_V : v00 ∈ Γ.verts := hΓ_verts.symm ▸ hDZ (hBlk_sub_D 0 0 hv00)
  obtain ⟨f00, hf00_lab⟩ := (Γ.mem_verts_iff v00).mp hv00_V
  let Γ_tmp : PlaneGraph := ⟨Γ.map, f00, Γ.map_valid, Γ.map_sphere⟩
  have hΓ_tmp_adj : Γ_tmp.adj = Γ.adj := rfl
  have hΓ_tmp_verts : Γ_tmp.verts = Z := hΓ_verts
  let hSuper : GridPartition Γ_tmp 3 3 :=
    { a_pos := by wr_omega
      b_pos := by wr_omega
      cell := Blk
      cell_sub := fun r c => by rw [hΓ_tmp_verts]; exact (hBlk_sub_D r c).trans hDZ
      cell_nonempty := hBlk_ne
      cell_disj := hBlk_disj
      cell_conn := hBlk_conn
      cell_adj := hBlk_adj
      outer_cell := ⟨v00, hv00, ⟨f00, Γ.map.toMap.sameFace_refl f00, hf00_lab⟩⟩
      outer_outside := fun v hv hnot_in => by
        refine ⟨v00, hv00_V, ⟨f00, Γ.map.toMap.sameFace_refl f00, hf00_lab⟩, ?_⟩
        have hnot11 : ∀ w : Γ.adj.Walk v v00, (∀ x ∈ w.support, x ∉ Blk 1 1) →
            ∃ w' : Γ_tmp.adj.Walk v v00, ∀ x ∈ w'.support,
              ∀ r c : Fin 3, 0 < r.1 → r.1 + 1 < 3 → 0 < c.1 → c.1 + 1 < 3 → x ∉ Blk r c := by
          intro w hw
          refine ⟨w, fun x hx r c hr1 hr2 hc1 hc2 => ?_⟩
          have hr : r = 1 := Fin.ext (by wr_omega)
          have hc : c = 1 := Fin.ext (by wr_omega)
          subst hr; subst hc; exact hw x hx
        by_cases hvD : v ∈ D
        · obtain ⟨r, c, hvrc⟩ := hP_cov v hvD
          have hnot_mid : ¬ (q + 2 + m ≤ r.1 ∧ r.1 < q + 2 + 2 * m ∧ q + 2 + m ≤ c.1 ∧ c.1 < q + 2 + 2 * m) := by
            rintro ⟨a1, a2, a3, a4⟩
            have hr_eq : (⟨q + 2 + (1 : Fin 3).1 * m + (r.1 - (q + 2 + m)), by wr_omega⟩ : Fin (8 * (q + 2))) = r :=
              Fin.ext (by dsimp; wr_omega)
            have hc_eq : (⟨q + 2 + (1 : Fin 3).1 * m + (c.1 - (q + 2 + m)), by wr_omega⟩ : Fin (8 * (q + 2))) = c :=
              Fin.ext (by dsimp; wr_omega)
            exact hnot_in 1 1 (Finset.mem_biUnion.mpr ⟨(⟨r.1 - (q + 2 + m), by wr_omega⟩, ⟨c.1 - (q + 2 + m), by wr_omega⟩),
              Finset.mem_univ _, by rwa [hr_eq, hc_eq]⟩)
          have hv00_in_top : ∀ x ∈ Blk 0 0, x ∉ Blk 1 1 := fun x hx h11 =>
            Finset.disjoint_left.mp (hBlk_disj 0 0 1 1 (by decide)) hx h11
          have hstrip_disj_11 : ∀ (r₁ r₂ c₁ c₂ : ℕ),
              (r₂ ≤ q + 2 + m ∨ q + 2 + 2 * m ≤ r₁ ∨ c₂ ≤ q + 2 + m ∨ q + 2 + 2 * m ≤ c₁) →
              ∀ x ∈ ((Finset.univ : Finset (Fin (8 * (q + 2)) × Fin (8 * (q + 2)))).filter
                fun p => r₁ ≤ p.1.1 ∧ p.1.1 < r₂ ∧ c₁ ≤ p.2.1 ∧ p.2.1 < c₂).biUnion fun p => Part p.1 p.2,
              x ∉ Blk 1 1 := by
            intro r₁ r₂ c₁ c₂ hsep x hx h11
            obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
            have hp' := (Finset.mem_filter.mp hp).2
            obtain ⟨⟨i, j⟩, _, hx11⟩ := Finset.mem_biUnion.mp h11
            have hne_p : p ≠ (⟨q + 2 + 1 * m + i.1, by have := i.2; wr_omega⟩,
                              ⟨q + 2 + 1 * m + j.1, by have := j.2; wr_omega⟩) := by
              intro heq
              have h1 := congrArg (fun z : Fin (8 * (q + 2)) × Fin (8 * (q + 2)) => z.1.1) heq
              have h2 := congrArg (fun z : Fin (8 * (q + 2)) × Fin (8 * (q + 2)) => z.2.1) heq
              dsimp at h1 h2; have := i.2; have := j.2; rcases hsep with h | h | h | h <;> wr_omega
            exact Finset.disjoint_left.mp (hP_disj _ _ _ _ hne_p) hxp hx11
          obtain ⟨u00, hu00⟩ := hP_ne ⟨q + 2, by wr_omega⟩ ⟨q + 2, by wr_omega⟩
          have hu00_Blk : u00 ∈ Blk 0 0 :=
            Finset.mem_biUnion.mpr ⟨(⟨0, by wr_omega⟩, ⟨0, by wr_omega⟩), Finset.mem_univ _, by simpa using hu00⟩
          obtain ⟨w_end, hw_end⟩ := hBlk_conn 0 0 u00 hu00_Blk v00 hv00
          have hfin : (∃ w : Γ.adj.Walk v u00, ∀ x ∈ w.support, x ∉ Blk 1 1) →
              ∃ w' : Γ_tmp.adj.Walk v v00, ∀ x ∈ w'.support,
                ∀ r c : Fin 3, 0 < r.1 → r.1 + 1 < 3 → 0 < c.1 → c.1 + 1 < 3 → x ∉ Blk r c := by
            rintro ⟨w1, hw1⟩
            refine hnot11 (w1.append w_end) (fun x hx => ?_)
            rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
            rcases hx with h1 | h2
            · exact hw1 x h1
            · exact hv00_in_top x (hw_end x (List.mem_of_mem_tail h2))
          apply hfin
          by_cases hr_lo : r.1 < q + 2 + m
          · obtain ⟨w, hw⟩ := hrect_conn 0 (q + 2 + m) 0 (8 * (q + 2)) (by wr_omega) (by wr_omega) (by wr_omega) le_rfl
              v (Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; wr_omega, hr_lo, by dsimp; wr_omega, c.2⟩⟩, hvrc⟩)
              u00 (Finset.mem_biUnion.mpr ⟨(⟨q + 2, by wr_omega⟩, ⟨q + 2, by wr_omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩⟩, hu00⟩)
            exact ⟨w, fun x hx => hstrip_disj_11 _ _ _ _ (Or.inl le_rfl) x (hw x hx)⟩
          · by_cases hc_lo : c.1 < q + 2 + m
            · obtain ⟨w, hw⟩ := hrect_conn 0 (8 * (q + 2)) 0 (q + 2 + m) (by wr_omega) le_rfl (by wr_omega) (by wr_omega)
                v (Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; wr_omega, r.2, by dsimp; wr_omega, hc_lo⟩⟩, hvrc⟩)
                u00 (Finset.mem_biUnion.mpr ⟨(⟨q + 2, by wr_omega⟩, ⟨q + 2, by wr_omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩⟩, hu00⟩)
              exact ⟨w, fun x hx => hstrip_disj_11 _ _ _ _ (Or.inr (Or.inr (Or.inl le_rfl))) x (hw x hx)⟩
            · by_cases hr_hi : q + 2 + 2 * m ≤ r.1
              · obtain ⟨ub, hub⟩ := hP_ne ⟨q + 2 + 2 * m, by wr_omega⟩ ⟨0, by wr_omega⟩
                obtain ⟨w1, hw1⟩ := hrect_conn (q + 2 + 2 * m) (8 * (q + 2)) 0 (8 * (q + 2)) (by wr_omega) le_rfl (by wr_omega) le_rfl
                  v (Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hr_hi, r.2, by dsimp; wr_omega, c.2⟩⟩, hvrc⟩)
                  ub (Finset.mem_biUnion.mpr ⟨(⟨q + 2 + 2 * m, by wr_omega⟩, ⟨0, by wr_omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩⟩, hub⟩)
                obtain ⟨w2, hw2⟩ := hrect_conn 0 (8 * (q + 2)) 0 (q + 2 + m) (by wr_omega) le_rfl (by wr_omega) (by wr_omega)
                  ub (Finset.mem_biUnion.mpr ⟨(⟨q + 2 + 2 * m, by wr_omega⟩, ⟨0, by wr_omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩⟩, hub⟩)
                  u00 (Finset.mem_biUnion.mpr ⟨(⟨q + 2, by wr_omega⟩, ⟨q + 2, by wr_omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩⟩, hu00⟩)
                refine ⟨w1.append w2, fun x hx => ?_⟩
                rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
                rcases hx with h1 | h2
                · exact hstrip_disj_11 _ _ _ _ (Or.inr (Or.inl le_rfl)) x (hw1 x h1)
                · exact hstrip_disj_11 _ _ _ _ (Or.inr (Or.inr (Or.inl le_rfl))) x (hw2 x (List.mem_of_mem_tail h2))
              · have hc_hi : q + 2 + 2 * m ≤ c.1 := by wr_omega
                obtain ⟨ur, hur⟩ := hP_ne ⟨0, by wr_omega⟩ ⟨q + 2 + 2 * m, by wr_omega⟩
                obtain ⟨w1, hw1⟩ := hrect_conn 0 (8 * (q + 2)) (q + 2 + 2 * m) (8 * (q + 2)) (by wr_omega) le_rfl (by wr_omega) le_rfl
                  v (Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; wr_omega, r.2, hc_hi, c.2⟩⟩, hvrc⟩)
                  ur (Finset.mem_biUnion.mpr ⟨(⟨0, by wr_omega⟩, ⟨q + 2 + 2 * m, by wr_omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩⟩, hur⟩)
                obtain ⟨w2, hw2⟩ := hrect_conn 0 (q + 2 + m) 0 (8 * (q + 2)) (by wr_omega) (by wr_omega) (by wr_omega) le_rfl
                  ur (Finset.mem_biUnion.mpr ⟨(⟨0, by wr_omega⟩, ⟨q + 2 + 2 * m, by wr_omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩⟩, hur⟩)
                  u00 (Finset.mem_biUnion.mpr ⟨(⟨q + 2, by wr_omega⟩, ⟨q + 2, by wr_omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩⟩, hu00⟩)
                refine ⟨w1.append w2, fun x hx => ?_⟩
                rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
                rcases hx with h1 | h2
                · exact hstrip_disj_11 _ _ _ _ (Or.inr (Or.inr (Or.inr le_rfl))) x (hw1 x h1)
                · exact hstrip_disj_11 _ _ _ _ (Or.inl le_rfl) x (hw2 x (List.mem_of_mem_tail h2))
        · have hvZD : v ∈ Z \ D := Finset.mem_sdiff.mpr ⟨hΓ_tmp_verts ▸ hv, hvD⟩
          obtain ⟨u00, hu00, w00, hw00, huw00⟩ := hBlk_hits_ZD 0 0
          obtain ⟨w_zd⟩ := hZD_conn.preconnected ⟨v, hvZD⟩ ⟨w00, hw00⟩
          let embZD : Γ.adj.induce ((Z \ D : Finset ℕ) : Set ℕ) →g Γ.adj := ⟨Subtype.val, fun h => h⟩
          obtain ⟨w_b0, hw_b0⟩ := hBlk_conn 0 0 u00 hu00 v00 hv00
          refine hnot11 ((w_zd.map embZD).append (SimpleGraph.Walk.cons huw00.symm w_b0)) (fun x hx => ?_)
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
          rcases hx with h1 | h2
          · rw [SimpleGraph.Walk.support_map, List.mem_map] at h1
            obtain ⟨y, _, rfl⟩ := h1
            exact fun h11 => (Finset.mem_sdiff.mp y.2).2 (hBlk_sub_D 1 1 h11)
          · rw [SimpleGraph.Walk.support_cons, List.tail_cons] at h2
            exact Finset.disjoint_left.mp (hBlk_disj 0 0 1 1 (by decide)) (hw_b0 x h2) }
  -- Extract real cycle `C_mid` around the 8 outer blocks of `Super`!
  let loop : List (Fin 3 × Fin 3) := [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (1, 0)]
  obtain ⟨C_mid, hC_real, hC_len, hC_in_loop, hloop_on_C, hC_mono⟩ :=
    hSuper.exists_cycle_of_cellLoop loop (by decide) (by decide) (fun i => by
      fin_cases i <;> simp [loop, CellGridAdj])
  have hnot_on_C_of_not_loop : ∀ x, (∀ p ∈ loop, x ∉ Blk p.1 p.2) → ¬ Γ_tmp.OnCycleVert C_mid x := by
    intro x hnot hC
    obtain ⟨p, hp, hxp⟩ := hC_in_loop x hC
    exact hnot p hp hxp
  -- Build `K₁`: `(1, 1)` + bridge in `(0, 1)` to `C_mid ∩ (0, 1)` + bridge in `(2, 1)` to `C_mid ∩ (2, 1)`!
  obtain ⟨u11, hu11_blk, w11, hw11_ZD, huw11⟩ := hBlk_hits_ZD 1 1
  have h11_notC : ∀ v ∈ Blk 1 1, ¬ Γ_tmp.OnCycleVert C_mid v := fun v hv =>
    hnot_on_C_of_not_loop v fun p hp hvp => by
      have hne : ((1, 1) : Fin 3 × Fin 3) ≠ p := by
        intro heq; subst heq; simp [loop] at hp
      exact Finset.disjoint_left.mp (hBlk_disj 1 1 p.1 p.2 hne) hv hvp
  obtain ⟨B_top, v_top, hu11_Bt, hBt_cells, hBt_av, hBt_conn, hvtop_cell, hvtop_C, btop, hbtop_B, hbtop_adj⟩ :=
    hSuper.exists_bridge_to_cycle (p₀ := (0, 1)) (p₁ := (1, 1)) (by simp [CellGridAdj])
      (hloop_on_C (0, 1) (by simp [loop])) h11_notC hu11_blk
  obtain ⟨B_bot, v_bot, hu11_Bb, hBb_cells, hBb_av, hBb_conn, hvbot_cell, hvbot_C, bbot, hbbot_B, hbbot_adj⟩ :=
    hSuper.exists_bridge_to_cycle (p₀ := (2, 1)) (p₁ := (1, 1)) (by simp [CellGridAdj])
      (hloop_on_C (2, 1) (by simp [loop])) h11_notC hu11_blk
  let K₁ : Set ℕ := B_top ∪ B_bot
  -- Build `K₂`: `(Z \ D)` + bridge in `(0, 2)` to `C_mid ∩ (0, 2)` + bridge in `(2, 0)` to `C_mid ∩ (2, 0)`!
  -- Helper: from any `u ∈ Blk bi bj` (where `(bi, bj) ∈ loop`), find a connected set `Br ⊆ Blk bi bj`
  -- avoiding `C_mid` (or empty if `u` is already on `C_mid`!) reaching a vertex `v_C ∈ Blk bi bj ∩ C_mid`!
  have hbridge_in_blk : ∀ (bi bj : Fin 3), (bi, bj) ∈ loop →
      ∀ u ∈ Blk bi bj, ∀ w ∈ Z \ D, Γ_tmp.adj.Adj w u →
      ∃ (Br : Set ℕ) (v_C : ℕ),
        (∀ x ∈ Br, x ∈ Blk bi bj ∧ ¬ Γ_tmp.OnCycleVert C_mid x) ∧
        (∀ x ∈ Br, ∃ p : Γ_tmp.adj.Walk w x, ∀ z ∈ p.support, z = w ∨ z ∈ Br) ∧
        v_C ∈ Blk bi bj ∧ Γ_tmp.OnCycleVert C_mid v_C ∧
        (∃ a, (a = w ∨ a ∈ Br) ∧ Γ_tmp.adj.Adj a v_C) := by
    intro bi bj hmem u hu w _ hwu
    obtain ⟨v0, hv0_blk, hv0_C⟩ := hloop_on_C (bi, bj) hmem
    obtain ⟨p, hp⟩ := hBlk_conn bi bj u hu v0 hv0_blk
    -- Stop `p` at its FIRST vertex on `C_mid`!
    have hfirst_C : ∀ {a b : ℕ} (q : Γ_tmp.adj.Walk a b),
        (∀ x ∈ q.support, x ∈ Blk bi bj) → Γ_tmp.OnCycleVert C_mid b →
        ∃ (v_C : ℕ) (pref : Γ_tmp.adj.Walk a v_C),
          v_C ∈ Blk bi bj ∧ Γ_tmp.OnCycleVert C_mid v_C ∧
          (∀ x ∈ pref.support, x ∈ Blk bi bj) ∧
          (∀ x ∈ pref.support.dropLast, ¬ Γ_tmp.OnCycleVert C_mid x) := by
      intro a b q
      induction q with
      | nil =>
        intro hq hbC
        exact ⟨_, .nil, hq _ (by simp), hbC, hq, fun _ h => by simp at h⟩
      | @cons a1 a2 b' h12 rest ihq =>
        intro hq hbC
        by_cases ha1C : Γ_tmp.OnCycleVert C_mid a1
        · exact ⟨a1, .nil, hq a1 (by simp), ha1C, fun x hx => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hq a1 (by simp),
            fun _ h => by simp at h⟩
        · obtain ⟨v_C, pref, hvC_b, hvC_on, hpref_b, hpref_av⟩ :=
            ihq (fun x hx => hq x (List.mem_cons_of_mem a1 hx)) hbC
          refine ⟨v_C, SimpleGraph.Walk.cons h12 pref, hvC_b, hvC_on, fun x hx => ?_, fun x hx => ?_⟩
          · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
            rcases hx with rfl | hx'; exact hq x (by simp); exact hpref_b x hx'
          · rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil pref.support_ne_nil, List.mem_cons] at hx
            rcases hx with rfl | hx'; exact ha1C; exact hpref_av x hx'
    obtain ⟨v_C, pref, hvC_b, hvC_on, hpref_b, hpref_av⟩ := hfirst_C p hp hv0_C
    -- Take `Br := {x | x ∈ pref.support.dropLast}`!
    refine ⟨{x | x ∈ pref.support.dropLast}, v_C,
      fun x hx => ⟨hpref_b x (List.dropLast_subset _ hx), hpref_av x hx⟩, ?_, hvC_b, hvC_on, ?_⟩
    · intro x hx
      have hreach : ∀ {a b : ℕ} (q : Γ_tmp.adj.Walk a b),
          ∀ z ∈ q.support.dropLast, ∃ r : Γ_tmp.adj.Walk a z, ∀ y ∈ r.support, y ∈ q.support.dropLast := by
        intro a b q
        induction q with
        | nil => intro z hz; simp at hz
        | @cons a1 a2 b' h12 r' ihr =>
          intro z hz
          rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil r'.support_ne_nil, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact ⟨.nil, fun y hy => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
              rw [hy, SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil r'.support_ne_nil]; simp⟩
          · obtain ⟨r, hr⟩ := ihr z hz'
            refine ⟨SimpleGraph.Walk.cons h12 r, fun y hy => ?_⟩
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
            rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil r'.support_ne_nil, List.mem_cons]
            exact hy.imp id (hr y)
      obtain ⟨r, hr⟩ := hreach pref x hx
      refine ⟨SimpleGraph.Walk.cons hwu r, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      exact hz.imp id (hr z)
    · cases pref with
      | nil => exact ⟨w, Or.inl rfl, hwu⟩
      | @cons _ a2 _ h12 r' =>
        have hlast_adj : ∀ {a b : ℕ} (q : Γ_tmp.adj.Walk a b), 0 < q.length →
            ∃ z ∈ q.support.dropLast, Γ_tmp.adj.Adj z b := by
          intro a b q
          induction q with
          | nil => intro h; simp at h
          | @cons u1 u2 b' h12' r'' ihq =>
            intro _
            cases r'' with
            | nil => exact ⟨u1, by simp, h12'⟩
            | cons h23 r''' =>
              obtain ⟨z, hz, hadj⟩ := ihq (by simp)
              exact ⟨z, by rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]; exact List.mem_cons_of_mem u1 hz, hadj⟩
        obtain ⟨z, hz, hadj⟩ := hlast_adj (SimpleGraph.Walk.cons h12 r') (by simp)
        exact ⟨z, Or.inr hz, hadj⟩
  obtain ⟨u02, hu02_blk, w02, hw02_ZD, huw02⟩ := hBlk_hits_ZD 0 2
  obtain ⟨u20, hu20_blk, w20, hw20_ZD, huw20⟩ := hBlk_hits_ZD 2 0
  obtain ⟨Br02, v02, hBr02_sub, hBr02_reach, hv02_blk, hv02_C, a02, ha02_mem, ha02_adj⟩ :=
    hbridge_in_blk 0 2 (by simp [loop]) u02 hu02_blk w02 hw02_ZD huw02.symm
  obtain ⟨Br20, v20, hBr20_sub, hBr20_reach, hv20_blk, hv20_C, a20, ha20_mem, ha20_adj⟩ :=
    hbridge_in_blk 2 0 (by simp [loop]) u20 hu20_blk w20 hw20_ZD huw20.symm
  let K₂ : Set ℕ := ((Z \ D : Finset ℕ) : Set ℕ) ∪ Br02 ∪ Br20
  -- Verify `K₁` and `K₂` are disjoint, avoid `C_mid`, are connected, attach at alternating indices,
  -- and share an edge `u11 — w11` (so lie on the SAME side of `C_mid`!) → contradiction!
  have hK_disj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hx1_blks : x ∈ Blk 1 1 ∨ x ∈ Blk 0 1 ∨ x ∈ Blk 2 1 := by
      rcases hx1 with h | h
      · rcases hBt_cells x h with a | b; exact Or.inl a; exact Or.inr (Or.inl b)
      · rcases hBb_cells x h with a | b; exact Or.inl a; exact Or.inr (Or.inr b)
    rcases hx2 with (hxZD | hx02) | hx20
    · rcases hx1_blks with h | h | h
      · exact (Finset.mem_sdiff.mp hxZD).2 (hBlk_sub_D 1 1 h)
      · exact (Finset.mem_sdiff.mp hxZD).2 (hBlk_sub_D 0 1 h)
      · exact (Finset.mem_sdiff.mp hxZD).2 (hBlk_sub_D 2 1 h)
    · have h02 := (hBr02_sub x hx02).1
      rcases hx1_blks with h | h | h
      · exact Finset.disjoint_left.mp (hBlk_disj 1 1 0 2 (by decide)) h h02
      · exact Finset.disjoint_left.mp (hBlk_disj 0 1 0 2 (by decide)) h h02
      · exact Finset.disjoint_left.mp (hBlk_disj 2 1 0 2 (by decide)) h h02
    · have h20 := (hBr20_sub x hx20).1
      rcases hx1_blks with h | h | h
      · exact Finset.disjoint_left.mp (hBlk_disj 1 1 2 0 (by decide)) h h20
      · exact Finset.disjoint_left.mp (hBlk_disj 0 1 2 0 (by decide)) h h20
      · exact Finset.disjoint_left.mp (hBlk_disj 2 1 2 0 (by decide)) h h20
  have hK₁_av : ∀ x ∈ K₁, ¬ Γ_tmp.OnCycleVert C_mid x := fun x hx =>
    hx.elim (hBt_av x) (hBb_av x)
  have hK₂_av : ∀ x ∈ K₂, ¬ Γ_tmp.OnCycleVert C_mid x := fun x hx => by
    rcases hx with (hxZD | hx02) | hx20
    · exact hnot_on_C_of_not_loop x fun p _ hxp => (Finset.mem_sdiff.mp hxZD).2 (hBlk_sub_D p.1 p.2 hxp)
    · exact (hBr02_sub x hx02).2
    · exact (hBr20_sub x hx20).2
  have hK₁_conn : ∀ u ∈ K₁, ∀ v ∈ K₁, ∃ w : Γ_tmp.adj.Walk u v, ∀ x ∈ w.support, x ∈ K₁ := by
    have hto : ∀ u ∈ K₁, ∃ w : Γ_tmp.adj.Walk u u11, ∀ x ∈ w.support, x ∈ K₁ := fun u hu => by
      rcases hu with h | h
      · obtain ⟨w, hw⟩ := hBt_conn u h u11 hu11_Bt
        exact ⟨w, fun x hx => Or.inl (hw x hx)⟩
      · obtain ⟨w, hw⟩ := hBb_conn u h u11 hu11_Bb
        exact ⟨w, fun x hx => Or.inr (hw x hx)⟩
    intro u hu v hv
    obtain ⟨wu, hwu⟩ := hto u hu; obtain ⟨wv, hwv⟩ := hto v hv
    refine ⟨wu.append wv.reverse, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact hwu x h1
    · exact hwv x (by have := List.mem_of_mem_tail h2; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this; exact this)
  have hK₂_conn : ∀ u ∈ K₂, ∀ v ∈ K₂, ∃ w : Γ_tmp.adj.Walk u v, ∀ x ∈ w.support, x ∈ K₂ := by
    let embZD : Γ.adj.induce ((Z \ D : Finset ℕ) : Set ℕ) →g Γ_tmp.adj := ⟨Subtype.val, fun h => h⟩
    have hzd_w : ∀ a (ha : a ∈ Z \ D) b (hb : b ∈ Z \ D),
        ∃ w : Γ_tmp.adj.Walk a b, ∀ x ∈ w.support, x ∈ K₂ := by
      intro a ha b hb
      obtain ⟨w⟩ := hZD_conn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨w.map embZD, fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx; exact Or.inl (Or.inl y.2)
    have hto : ∀ u ∈ K₂, ∃ w : Γ_tmp.adj.Walk u w11, ∀ x ∈ w.support, x ∈ K₂ := by
      intro u hu
      rcases hu with (huZD | hu02) | hu20
      · exact hzd_w u huZD w11 hw11_ZD
      · obtain ⟨w1, hw1⟩ := hBr02_reach u hu02
        obtain ⟨w2, hw2⟩ := hzd_w w02 hw02_ZD w11 hw11_ZD
        refine ⟨w1.reverse.append w2, fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
        rcases hx with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
          rcases hw1 x h1 with rfl | hx'; exact Or.inl (Or.inl hw02_ZD); exact Or.inl (Or.inr hx')
        · exact hw2 x (List.mem_of_mem_tail h2)
      · obtain ⟨w1, hw1⟩ := hBr20_reach u hu20
        obtain ⟨w2, hw2⟩ := hzd_w w20 hw20_ZD w11 hw11_ZD
        refine ⟨w1.reverse.append w2, fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
        rcases hx with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
          rcases hw1 x h1 with rfl | hx'; exact Or.inl (Or.inl hw20_ZD); exact Or.inr hx'
        · exact hw2 x (List.mem_of_mem_tail h2)
    intro u hu v hv
    obtain ⟨wu, hwu⟩ := hto u hu; obtain ⟨wv, hwv⟩ := hto v hv
    refine ⟨wu.append wv.reverse, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact hwu x h1
    · exact hwv x (by have := List.mem_of_mem_tail h2; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this; exact this)
  -- Extract indices `i₁ < j₁ < i₂ < j₂` on `C_mid` for `v_top ∈ (0, 1)`, `v02 ∈ (0, 2)`, `v_bot ∈ (2, 1)`, `v20 ∈ (2, 0)`!
  obtain ⟨c_top, hct_mem, hct_lab⟩ := hvtop_C
  obtain ⟨i₁, hi₁, hct_eq⟩ := List.mem_iff_getElem.mp hct_mem
  obtain ⟨c_02, hc02_mem, hc02_lab⟩ := hv02_C
  obtain ⟨j₁, hj₁, hc02_eq⟩ := List.mem_iff_getElem.mp hc02_mem
  obtain ⟨c_bot, hcb_mem, hcb_lab⟩ := hvbot_C
  obtain ⟨i₂, hi₂, hcb_eq⟩ := List.mem_iff_getElem.mp hcb_mem
  obtain ⟨c_20, hc20_mem, hc20_lab⟩ := hv20_C
  obtain ⟨j₂, hj₂, hc20_eq⟩ := List.mem_iff_getElem.mp hc20_mem
  rw [← hct_eq] at hct_lab; rw [← hc02_eq] at hc02_lab; rw [← hcb_eq] at hcb_lab; rw [← hc20_eq] at hc20_lab
  -- loop[1] = (0, 1), loop[2] = (0, 2), loop[5] = (2, 1), loop[6] = (2, 0)!
  have h1 : i₁ < j₁ := hC_mono 1 2 (by decide) (by decide) (by decide) i₁ j₁ hi₁ hj₁ v_top v02 hct_lab hvtop_cell hc02_lab hv02_blk
  have h2 : j₁ < i₂ := hC_mono 2 5 (by decide) (by decide) (by decide) j₁ i₂ hj₁ hi₂ v02 v_bot hc02_lab hv02_blk hcb_lab hvbot_cell
  have h3 : i₂ < j₂ := hC_mono 5 6 (by decide) (by decide) (by decide) i₂ j₂ hi₂ hj₂ v_bot v20 hcb_lab hvbot_cell hc20_lab hv20_blk
  have hu11_K₁ : u11 ∈ K₁ := Or.inl hu11_Bt
  have hw11_K₂ : w11 ∈ K₂ := Or.inl (Or.inl hw11_ZD)
  have ha₁ : ∃ u ∈ K₁, Γ_tmp.adj.Adj u v_top := ⟨btop, Or.inl hbtop_B, hbtop_adj⟩
  have ha₂ : ∃ u ∈ K₁, Γ_tmp.adj.Adj u v_bot := ⟨bbot, Or.inr hbbot_B, hbbot_adj⟩
  have hb₁ : ∃ u ∈ K₂, Γ_tmp.adj.Adj u v02 := ⟨a02, ha02_mem.elim (fun h => h ▸ Or.inl (Or.inl hw02_ZD)) (fun h => Or.inl (Or.inr h)), ha02_adj⟩
  have hb₂ : ∃ u ∈ K₂, Γ_tmp.adj.Adj u v20 := ⟨a20, ha20_mem.elim (fun h => h ▸ Or.inl (Or.inl hw20_ZD)) (fun h => Or.inr h), ha20_adj⟩
  -- Since `Γ_tmp.adj.Adj u11 w11` avoids `C_mid`, `u11` and `w11` lie on the SAME side of `C_mid`!
  let hedge_walk : Γ_tmp.adj.Walk u11 w11 := SimpleGraph.Walk.cons huw11 SimpleGraph.Walk.nil
  have hedge_av : ∀ x ∈ hedge_walk.support, ¬ Γ_tmp.OnCycleVert C_mid x := fun x hx => by
    change x ∈ [u11, w11] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hK₁_av x hu11_K₁
    · exact hK₂_av x hw11_K₂
  by_cases hin : Γ_tmp.InStrictInner C_mid u11
  · have hin2 : Γ_tmp.InStrictInner C_mid w11 :=
      (Γ_tmp.inStrictInner_iff_of_walk_avoiding hC_real.1 hedge_walk hedge_av).mp hin
    exact Γ_tmp.not_both_inStrictInner_of_alternating hC_real hC_len hK_disj hK₁_av hK₂_av
      hK₁_conn hK₂_conn h1 h2 h3 hj₂ hct_lab hc02_lab hcb_lab hc20_lab ha₁ ha₂ hb₁ hb₂
      ⟨u11, hu11_K₁, hin⟩ ⟨w11, hw11_K₂, hin2⟩
  · have hout1 : ¬ Γ_tmp.InClosedInner C_mid u11 := fun h =>
      h.elim (hK₁_av u11 hu11_K₁) hin
    have hout2 : ¬ Γ_tmp.InClosedInner C_mid w11 :=
      (Γ_tmp.not_inClosedInner_iff_of_walk_avoiding hC_real.1 hedge_walk hedge_av).mp hout1
    have hu11_V : u11 ∈ Γ_tmp.verts := hΓ_tmp_verts.symm ▸ hDZ (hBlk_sub_D 1 1 hu11_blk)
    have hw11_V : w11 ∈ Γ_tmp.verts := hΓ_tmp_verts.symm ▸ (Finset.mem_sdiff.mp hw11_ZD).1
    exact Γ_tmp.not_both_inStrictOuter_of_alternating hC_real hC_len hK_disj hK₁_av hK₂_av
      hK₁_conn hK₂_conn h1 h2 h3 hj₂ hct_lab hc02_lab hcb_lab hc20_lab ha₁ ha₂ hb₁ hb₂
      ⟨u11, hu11_K₁, hu11_V, hout1⟩ ⟨w11, hw11_K₂, hw11_V, hout2⟩

/-! ## Section 5: Main public structure and theorem `exists_publicGrid_and_Bfree_block` -/

@[expose] public section

/-- Bundled output of the public-grid part of the apex-or-folio step of Lemma 14.1 for a flat wall
`W` of height `h_comp = 3 * (8 * (q + 2)) + 16`:
* linked bag `Z ⊆ W.compassVerts` with `ExteriorDiskDrawing` `ED` of `S = setTorso P.graph Z`;
* connected mark set `Marks ⊆ Z` containing `Ω = W.cornerList` and all terminals of
  perimeter-touching omitted components;
* connected component `D` of `S - Marks` with boundary `B = N_S(Marks) ∩ D ≠ ∅` and connected
  complement `Z \ D` containing `Marks`;
* full `8(q + 2) × 8(q + 2)` partition `Part` of `D` in `S`, and a `B`-free `(2q + 4) × (2q + 4)`
  block at `(r₀, c₀)` strictly inside the `q + 2` margin of `Part`. -/
structure PublicGridData {G : Graph} {q : ℕ}
    (W : Wall G (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16)) where
  /-- 4-linked public vertex set `Z`. -/
  Z : Finset ℕ
  /-- `Z` is a 4-linked bag of `W.compassSociety`. -/
  hZ : IsLinkedBag W.compassSociety.graph W.compassSociety.sites.toFinset Z 4
  /-- Every nonempty `U ⊆ Z \ Ω` has at least 4 torso neighbours in `Z`. -/
  h4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ Z → Disjoint U W.compassSociety.sites.toFinset →
    4 ≤ (torsoNbrs W.compassSociety.graph Z U).card
  /-- Every vertex of `Z` lies in `W.compassVerts`. -/
  hZ_comp : ∀ z ∈ Z, z ∈ W.compassVerts
  /-- Disk drawing of the public torso `S = setTorso P.graph Z`. -/
  ED : ExteriorDiskDrawing (setTorso W.compassSociety.graph Z) Z W.compassSociety.sites
    Z (setTorso W.compassSociety.graph Z) none
  /-- Public vertices of `per(W)` plus all terminals of omitted components meeting `per(W)`. -/
  Marks : Finset ℕ
  /-- Explicit characterization of `Marks`. -/
  hMarks_def : ∀ z, z ∈ Marks ↔ z ∈ Z ∧
    (z ∈ W.perimeterVerts ∨ ∃ w < W.compassGraph.n, w ∉ Z ∧ w ∈ W.perimeterVerts ∧
      z ∈ omittedCompNbrs W.compassGraph Z w)
  /-- `Marks ⊆ Z`. -/
  hMarks_sub : Marks ⊆ Z
  /-- `Ω ⊆ Marks`. -/
  hΩ_sub_Marks : W.compassSociety.sites.toFinset ⊆ Marks
  /-- `S[Marks]` is connected. -/
  hMarks_conn : ((setTorso W.compassSociety.graph Z).induce (Marks : Set ℕ)).Connected
  /-- Connected component `D` of `S - Marks`. -/
  D : Finset ℕ
  /-- `D ⊆ Z \ Marks`. -/
  hD_sub : D ⊆ Z \ Marks
  /-- `D` is nonempty. -/
  hD_ne : D.Nonempty
  /-- `S[D]` is connected. -/
  hD_conn : ((setTorso W.compassSociety.graph Z).induce (D : Set ℕ)).Connected
  /-- `D` is a full component of `S - Marks`: every `S`-edge out of `D` lands in `Marks`. -/
  hD_comp : ∀ u ∈ D, ∀ v ∈ Z, (setTorso W.compassSociety.graph Z).Adj u v → v ∈ D ∨ v ∈ Marks
  /-- Boundary `B = N_S(Marks) ∩ D`. -/
  B : Finset ℕ
  /-- Explicit characterization of `B`. -/
  hB_def : ∀ v, v ∈ B ↔ v ∈ D ∧ ∃ m ∈ Marks, (setTorso W.compassSociety.graph Z).Adj v m
  /-- `B ⊆ D`. -/
  hB_sub : B ⊆ D
  /-- `B` is nonempty. -/
  hB_ne : B.Nonempty
  /-- Every `S`-edge from `D` to `Z \ D` starts in `B`. -/
  hB_sep : ∀ u ∈ D, ∀ v ∈ Z \ D, (setTorso W.compassSociety.graph Z).Adj u v → u ∈ B
  /-- `S[Z \ D]` is connected. -/
  hZD_conn : ((setTorso W.compassSociety.graph Z).induce ((Z \ D : Finset ℕ) : Set ℕ)).Connected
  /-- Full `8(q + 2) × 8(q + 2)` partition of `D` in `S`. -/
  Part : Fin (8 * (q + 2)) → Fin (8 * (q + 2)) → Finset ℕ
  hP_sub : ∀ r c, Part r c ⊆ D
  hP_ne : ∀ r c, (Part r c).Nonempty
  hP_disj : ∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (Part r₁ c₁) (Part r₂ c₂)
  hP_cov : ∀ v ∈ D, ∃ r c, v ∈ Part r c
  hP_conn : ∀ r c, ∀ u ∈ Part r c, ∀ v ∈ Part r c,
    ∃ w : (setTorso W.compassSociety.graph Z).Walk u v, ∀ x ∈ w.support, x ∈ Part r c
  hP_adj : ∀ p₁ p₂ : Fin (8 * (q + 2)) × Fin (8 * (q + 2)), CellGridAdj p₁ p₂ →
    ∃ u ∈ Part p₁.1 p₁.2, ∃ v ∈ Part p₂.1 p₂.2, (setTorso W.compassSociety.graph Z).Adj u v
  /-- Block indices `(bi, bj) ∈ Fin 3 × Fin 3` giving the `B`-free `(2q + 4) × (2q + 4)` block! -/
  bi : Fin 3
  bj : Fin 3
  /-- Every cell of the `(2q + 4) × (2q + 4)` block at `(q + 2 + bi * (2q + 4), q + 2 + bj * (2q + 4))`
  is completely disjoint from `B`. -/
  hBlock_Bfree : ∀ (i j : Fin (2 * q + 4)),
    Disjoint (Part ⟨q + 2 + bi.1 * (2 * q + 4) + i.1, by have := Nat.mul_le_mul_right (2 * q + 4) (by have := bi.2; wr_omega : bi.1 ≤ 2); have := i.2; wr_omega⟩
                   ⟨q + 2 + bj.1 * (2 * q + 4) + j.1, by have := Nat.mul_le_mul_right (2 * q + 4) (by have := bj.2; wr_omega : bj.1 ≤ 2); have := j.2; wr_omega⟩) B

end

set_option maxHeartbeats 800000 in
/-- **Main theorem of `PublicGrid.lean` (the apex-or-folio step of Lemma 14.1):**
Given a valid graph `G_clean`, `1 ≤ q`, and a flat wall `W` of height `3 * (8 * (q + 2)) + 16`,
there exists a `PublicGridData W`. -/
public theorem exists_publicGrid_and_Bfree_block {G_clean : Graph} (hG : G_clean.IsValid)
    {q : ℕ} (hq : 1 ≤ q)
    (W : Wall G_clean (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16))
    (hflat : W.IsFlat) :
    Nonempty (PublicGridData W) := by
  classical
  let N := 8 * (q + 2)
  let h := 3 * N + 16
  have hN_ge : 24 ≤ N := by dsimp [N]; wr_omega
  have hh_ge : 20 ≤ h := by dsimp [h, N]; wr_omega
  have hh_even : Even h := ⟨12 * (q + 2) + 8, by dsimp [h, N]; wr_omega⟩
  have hP_valid : W.compassSociety.IsValid := W.compassSociety_isValid hG (by wr_omega) (by wr_omega)
  have hcomp_valid : W.compassGraph.IsValid := W.compassGraph_isValid hG
  have hnc : ¬ W.compassSociety.HasProperCross := (lemma_8_3_iff hP_valid).mp hflat
  obtain ⟨Z, hZ, h4, _⟩ := lemma_8_3_guarantees hP_valid
  obtain ⟨ED⟩ := torso_exteriorDiskDrawing hP_valid (by simp [Wall.compassSociety, Wall.cornerList]) hZ hnc
  let S := setTorso W.compassGraph Z
  -- 1. Every `z ∈ Z` lies in `W.compassVerts`:
  have hZ_comp : ∀ z ∈ Z, z ∈ W.compassVerts := by
    intro z hz
    by_cases hzΩ : z ∈ W.compassSociety.sites.toFinset
    · simp only [Wall.compassSociety, Wall.cornerList, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hzΩ
      rcases hzΩ with rfl | rfl | rfl | rfl <;>
        exact W.verts_subset_compassVerts (W.perimeterVerts_subset_verts (by wr_omega) (by wr_omega)
          (W.corner_mem_perimeterVerts (by wr_omega) (by wr_omega) _))
    · have h4z := h4 {z} (Finset.singleton_nonempty z) (Finset.singleton_subset_iff.mpr hz)
        (Finset.disjoint_singleton_left.mpr hzΩ)
      dsimp only [Wall.compassSociety] at h4z
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by wr_omega : 0 < (torsoNbrs W.compassGraph Z {z}).card)
      obtain ⟨_, _, u, hu, hadj⟩ := Finset.mem_filter.mp hw
      rw [Finset.mem_singleton] at hu; subst hu
      rcases hadj.2.2.2 with htrue | ⟨w₁, _, _, _, _, hzw, _⟩
      · rcases htrue with ⟨_, e, he, hj⟩
        rw [W.compassGraph_edge_mem_iff] at he
        obtain ⟨_, _, h1, h2⟩ := he
        rcases hj with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact h1; exact h2
      · rcases hzw with ⟨_, e, he, hj⟩
        rw [W.compassGraph_edge_mem_iff] at he
        obtain ⟨_, _, h1, h2⟩ := he
        rcases hj with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact h2; exact h1
  -- 2. Define `Marks` and prove `Marks` is connected in `S` and contains `Ω`:
  let Marks : Finset ℕ := Z.filter fun z =>
    z ∈ W.perimeterVerts ∨ ∃ w < W.compassGraph.n, w ∉ Z ∧ w ∈ W.perimeterVerts ∧
      z ∈ omittedCompNbrs W.compassGraph Z w
  have hMarks_def : ∀ z, z ∈ Marks ↔ z ∈ Z ∧
      (z ∈ W.perimeterVerts ∨ ∃ w < W.compassGraph.n, w ∉ Z ∧ w ∈ W.perimeterVerts ∧
        z ∈ omittedCompNbrs W.compassGraph Z w) := fun z => Finset.mem_filter
  have hMarks_sub : Marks ⊆ Z := Finset.filter_subset _ _
  have hΩ_sub_Marks : W.compassSociety.sites.toFinset ⊆ Marks := by
    intro v hv
    refine (hMarks_def v).mpr ⟨hZ.1 hv, Or.inl ?_⟩
    simp only [Wall.compassSociety, Wall.cornerList, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact W.corner_mem_perimeterVerts (by wr_omega) (by wr_omega) _
  have hc0_Marks : W.corner 0 ∈ Marks := hΩ_sub_Marks (by simp [Wall.compassSociety, Wall.cornerList])
  have hMarks_conn : (S.induce (Marks : Set ℕ)).Connected := by
    have : Nonempty (Marks : Set ℕ) := ⟨⟨W.corner 0, hc0_Marks⟩⟩
    have hto_c0 : ∀ z (hz : z ∈ Marks),
        (S.induce (Marks : Set ℕ)).Reachable ⟨z, hz⟩ ⟨W.corner 0, hc0_Marks⟩ := by
      intro z hz
      have hper_to_c0 : ∀ u (huZ : u ∈ Z) (huP : u ∈ W.perimeterVerts),
          (S.induce (Marks : Set ℕ)).Reachable ⟨u, (hMarks_def u).mpr ⟨huZ, Or.inl huP⟩⟩
            ⟨W.corner 0, hc0_Marks⟩ := by
        intro u huZ huP
        obtain ⟨wp, hwp⟩ := perimeterVerts_connected (by wr_omega) hh_even W u huP
        obtain ⟨wt, hwt⟩ := torso_shortcut_walk hcomp_valid huZ (hMarks_sub hc0_Marks) wp
        suffices ∀ {a b : ℕ} (q : S.Walk a b) (hq : ∀ x ∈ q.support, x ∈ W.perimeterVerts ∧ x ∈ Z),
            (S.induce (Marks : Set ℕ)).Reachable
              ⟨a, (hMarks_def a).mpr ⟨(hq a (SimpleGraph.Walk.start_mem_support q)).2, Or.inl (hq a (SimpleGraph.Walk.start_mem_support q)).1⟩⟩
              ⟨b, (hMarks_def b).mpr ⟨(hq b (SimpleGraph.Walk.end_mem_support q)).2, Or.inl (hq b (SimpleGraph.Walk.end_mem_support q)).1⟩⟩ from
          this wt (fun x hx => ⟨hwp x (hwt x hx).1, (hwt x hx).2⟩)
        intro a b q
        induction q with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons a1 a2 b' h12 rest ihq =>
          intro hq
          have h1 : a1 ∈ Marks := (hMarks_def a1).mpr ⟨(hq a1 (by simp)).2, Or.inl (hq a1 (by simp)).1⟩
          have h2 : a2 ∈ Marks := (hMarks_def a2).mpr ⟨(hq a2 (by simp)).2, Or.inl (hq a2 (by simp)).1⟩
          have hstep : (S.induce (Marks : Set ℕ)).Adj ⟨a1, h1⟩ ⟨a2, h2⟩ := h12
          exact hstep.reachable.trans (ihq fun x hx => hq x (List.mem_cons_of_mem a1 hx))
      rcases ((hMarks_def z).mp hz).2 with hzP | ⟨w, hw_lt, hwZ, hwP, hz_nbr⟩
      · exact hper_to_c0 z ((hMarks_def z).mp hz).1 hzP
      · -- Walk in `W.perimeterVerts` from `w` to `W.corner 0 ∈ Z`, stop at first vertex `z'` in `Z`!
        obtain ⟨wp, hwp⟩ := perimeterVerts_connected (by wr_omega) hh_even W w hwP
        have hfirst : ∀ {a b : ℕ} (q : W.compassGraph.adj.Walk a b),
            a < W.compassGraph.n → a ∉ Z → b ∈ Z → (∀ x ∈ q.support, x ∈ W.perimeterVerts) →
            ∃ z' ∈ Z, z' ∈ W.perimeterVerts ∧ z' ∈ omittedCompNbrs W.compassGraph Z a := by
          intro a b q
          induction q with
          | nil => intro _ ha hb _; exact absurd hb ha
          | @cons a1 a2 b' h12 rest ihq =>
            intro ha1_lt ha1Z hbZ hq
            by_cases ha2Z : a2 ∈ Z
            · exact ⟨a2, ha2Z, hq a2 (by simp), (mem_omittedCompNbrs_iff ⟨ha1_lt, ha1Z⟩).mpr
                ⟨ha2Z, a1, ⟨ha1_lt, ha1Z⟩, SimpleGraph.Reachable.refl _, h12⟩⟩
            · have ha2_lt : a2 < W.compassGraph.n := (hcomp_valid.adj_lt h12).2
              obtain ⟨z', hz'Z, hz'P, hz'nbr⟩ := ihq ha2_lt ha2Z hbZ (fun x hx => hq x (List.mem_cons_of_mem a1 hx))
              have hstep : (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ Z}).Adj
                  ⟨a1, ha1_lt, ha1Z⟩ ⟨a2, ha2_lt, ha2Z⟩ := h12
              rw [← omittedCompNbrs_eq_of_reachable ⟨ha1_lt, ha1Z⟩ ⟨ha2_lt, ha2Z⟩ hstep.reachable] at hz'nbr
              exact ⟨z', hz'Z, hz'P, hz'nbr⟩
        obtain ⟨z', hz'Z, hz'P, hz'nbr⟩ := hfirst wp hw_lt hwZ (hMarks_sub hc0_Marks) hwp
        by_cases hzz' : z = z'
        · subst hzz'; exact hper_to_c0 z hz'Z hz'P
        · obtain ⟨_, w1, hw1, hr1, ha1⟩ := (mem_omittedCompNbrs_iff ⟨hw_lt, hwZ⟩).mp hz_nbr
          obtain ⟨_, w2, hw2, hr2, ha2⟩ := (mem_omittedCompNbrs_iff ⟨hw_lt, hwZ⟩).mp hz'nbr
          have hadj : S.Adj z z' :=
            ⟨hzz', ((hMarks_def z).mp hz).1, hz'Z, Or.inr ⟨w1, hw1, w2, hw2, hr1.symm.trans hr2, ha1, ha2⟩⟩
          have hz'M : z' ∈ Marks := (hMarks_def z').mpr ⟨hz'Z, Or.inl hz'P⟩
          exact (show (S.induce (Marks : Set ℕ)).Adj ⟨z, hz⟩ ⟨z', hz'M⟩ from hadj).reachable.trans
            (hper_to_c0 z' hz'Z hz'P)
    exact ⟨fun a b => (hto_c0 a.1 a.2).trans (hto_c0 b.1 b.2).symm⟩
  -- 3. Build `N × N` disjoint `3 × 3` wall blocks inside `W_in` (`rows 6 .. 3*N + 5`, `cols 12 .. 6*N + 11`),
  --    intersect with `Z`, and verify each cell is nonempty, connected in `S`, disjoint from `Marks`, and grid-adjacent!
  obtain ⟨hInner_notPer, hInner_notComp⟩ := innerVerts_disjoint_marks_and_perComps hG hh_ge hh_even W hflat hZ
  have hInner_notMarks : ∀ v ∈ wallInnerVerts W, v ∉ Marks := by
    intro v hv hM
    rcases ((hMarks_def v).mp hM).2 with hper | ⟨w, hw_lt, hwZ, hwPer, hnbr⟩
    · exact hInner_notPer v hv hper
    · exact (hInner_notComp w hw_lt hwZ hwPer v hv).1 hnbr
  -- Coordinate block `(a, b) : Fin N × Fin N`: rows `[6 + 3*a, 6 + 3*a + 2]`, cols `[12 + 6*b, 12 + 6*b + 5]`!
  let BlkCoord (a b : Fin N) : Set ℕ :=
    {u | ∃ i j, u = gridVertex (2 * h) i j ∧
      6 + 3 * a.1 ≤ i ∧ i < 6 + 3 * a.1 + 3 ∧
      12 + 6 * b.1 ≤ j ∧ j < 12 + 6 * b.1 + 6}
  have hBlkCoord_inner : ∀ a b u, u ∈ BlkCoord a b →
      ∃ i j, u = gridVertex (2 * h) i j ∧ innerCoord h i j := by
    rintro a b u ⟨i, j, rfl, h1, h2, h3, h4⟩
    exact ⟨i, j, rfl, by dsimp [innerCoord]; have := a.2; have := b.2; wr_omega⟩
  have hBlkCoord_sub : ∀ a b u, u ∈ BlkCoord a b → u ∈ elemWallVerts h h := by
    intro a b u hu
    obtain ⟨i, j, rfl, hi⟩ := hBlkCoord_inner a b u hu
    have hv := innerCoord_valid hh_ge hi
    exact gridVertex_mem_elemWallVerts hv.1 hv.2.1 hv.2.2
  let BlkWall (a b : Fin N) : Finset ℕ :=
    (Finset.range W.compassGraph.n).filter fun x =>
      (∃ u ∈ BlkCoord a b, x = W.subdiv.vertMap u) ∨
      (∃ u ∈ BlkCoord a b, ∃ v ∈ BlkCoord a b,
        (elemWallAdj h h).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).verts)
  have hBlkWall_in_inner : ∀ a b x, x ∈ BlkWall a b → x ∈ wallInnerVerts W := by
    intro a b x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hxv⟩
    · obtain ⟨i, j, rfl, hi⟩ := hBlkCoord_inner a b u hu
      exact Or.inl ⟨i, j, hi, rfl⟩
    · obtain ⟨i1, j1, rfl, h1⟩ := hBlkCoord_inner a b u hu
      obtain ⟨i2, j2, rfl, h2⟩ := hBlkCoord_inner a b v hv
      exact Or.inr ⟨i1, j1, i2, j2, h1, h2, hadj, hxv⟩
  have hBlkWall_disj : ∀ a₁ b₁ a₂ b₂ : Fin N, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (BlkWall a₁ b₁) (BlkWall a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hdisjC : Disjoint (BlkCoord a₁ b₁) (BlkCoord a₂ b₂) := by
      rw [Set.disjoint_left]; rintro u ⟨i1, j1, rfl, p1, p2, p3, p4⟩ ⟨i2, j2, heq, q1, q2, q3, q4⟩
      have hb1 := b₁.2; have hb2 := b₂.2
      obtain ⟨rfl, rfl⟩ := gridVertex_inj (by wr_omega) (by wr_omega) heq
      have ha : a₁ = a₂ := Fin.ext (by wr_omega)
      have hb : b₁ = b₂ := Fin.ext (by wr_omega)
      exact hne (Prod.ext ha hb)
    exact Set.disjoint_left.mp (wall_sub_disjoint_of_elem_disjoint W (hBlkCoord_sub a₁ b₁) (hBlkCoord_sub a₂ b₂) hdisjC)
      (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  have hBlkWall_conn : ∀ a b : Fin N, ∀ x ∈ BlkWall a b, ∀ y ∈ BlkWall a b,
      ∃ w : W.compassGraph.adj.Walk x y, ∀ z ∈ w.support, z ∈ BlkWall a b := by
    intro a b
    let r0 := 6 + 3 * a.1
    let c0 := 12 + 6 * b.1
    have hmemC : ∀ i j, r0 ≤ i → i < r0 + 3 → c0 ≤ j → j < c0 + 6 →
        gridVertex (2 * h) i j ∈ BlkCoord a b := fun i j h1 h2 h3 h4 => ⟨i, j, rfl, h1, h2, h3, h4⟩
    have hto_anchor : ∀ u ∈ BlkCoord a b,
        ∃ w : (elemWallAdj h h).Walk u (gridVertex (2 * h) r0 c0), ∀ v ∈ w.support, v ∈ BlkCoord a b := by
      rintro u ⟨i, j, rfl, h1, h2, h3, h4⟩
      have hhor : ∀ i' j1 j2, r0 ≤ i' → i' < r0 + 3 → c0 ≤ j1 → j1 ≤ j2 → j2 < c0 + 6 →
          ∃ w : (elemWallAdj h h).Walk (gridVertex (2 * h) i' j1) (gridVertex (2 * h) i' j2),
            ∀ v ∈ w.support, v ∈ BlkCoord a b := by
        intro i' j1 j2 hi1 hi2 hj1 hle hj2
        obtain ⟨w, hw⟩ := elemWall_horiz_walk (h := h) (r := h) i' j1 j2 (by have := a.2; wr_omega) hle
          (by have := b.2; wr_omega) (fun j' a1 a2 => (innerCoord_valid hh_ge (by dsimp [innerCoord]; have := a.2; have := b.2; wr_omega)).2.2)
        refine ⟨w, fun v hv => ?_⟩
        obtain ⟨j', a1, a2, rfl⟩ := hw v hv
        exact hmemC i' j' hi1 hi2 (by wr_omega) (by wr_omega)
      obtain ⟨w1, hw1⟩ := hhor i c0 j h1 h2 le_rfl h3 h4
      obtain ⟨wz, hwz⟩ := elemWall_zigzag_walk (h := h) (r := h) (6 + 3 * b.1) (by have := b.2; wr_omega)
        r0 i h1 (by have := a.2; wr_omega) (fun i' j' p1 p2 p3 _ _ =>
          (innerCoord_valid hh_ge (by dsimp [innerCoord]; have := a.2; have := b.2; wr_omega)).2.2)
      have hc0_eq : 2 * (6 + 3 * b.1) = c0 := by dsimp [c0]; wr_omega
      let js := c0 + r0 % 2
      let je := if r0 = i then c0 + r0 % 2 else c0 + (i - 1) % 2
      have hjs_eq : 2 * (6 + 3 * b.1) + r0 % 2 = js := by dsimp [js]; wr_omega
      have hje_eq : (if r0 = i then 2 * (6 + 3 * b.1) + r0 % 2 else 2 * (6 + 3 * b.1) + (i - 1) % 2) = je := by
        dsimp [je]; split_ifs <;> wr_omega
      let hwz' : (elemWallAdj h h).Walk (gridVertex (2 * h) r0 js) (gridVertex (2 * h) i je) :=
        wz.copy (by rw [hjs_eq]) (by rw [hje_eq])
      have hwz_mem : ∀ v ∈ hwz'.support, v ∈ BlkCoord a b := fun v hv => by
        dsimp only [hwz'] at hv
        rw [SimpleGraph.Walk.support_copy] at hv
        obtain ⟨i', j', p1, p2, p3, _, rfl⟩ := hwz v hv
        exact hmemC i' j' p1 (by wr_omega) (by wr_omega) (by wr_omega)
      obtain ⟨wtop, hwtop⟩ := hhor r0 c0 js le_rfl (by wr_omega) le_rfl (by dsimp [js]; wr_omega) (by dsimp [js]; wr_omega)
      obtain ⟨wbot, hwbot⟩ := hhor i c0 je h1 h2 le_rfl (by dsimp [je]; split_ifs <;> wr_omega) (by dsimp [je]; split_ifs <;> wr_omega)
      refine ⟨(w1.reverse.append wbot).append (hwz'.reverse.append wtop.reverse), fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
      rcases hv with hA | hB
      · rw [SimpleGraph.Walk.support_append, List.mem_append] at hA
        rcases hA with hA1 | hA2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hA1; exact hw1 v hA1
        · exact hwbot v (List.mem_of_mem_tail hA2)
      · have hB' := List.mem_of_mem_tail hB
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hB'
        rcases hB' with hB1 | hB2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hB1; exact hwz_mem v hB1
        · have := List.mem_of_mem_tail hB2
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this; exact hwtop v this
    have hto_anc_G : ∀ x ∈ BlkWall a b,
        ∃ w : W.compassGraph.adj.Walk x (W.subdiv.vertMap (gridVertex (2 * h) r0 c0)),
          ∀ z ∈ w.support, z ∈ BlkWall a b := by
      intro x hx
      have hlift_in : ∀ z, ((∃ u ∈ BlkCoord a b, z = W.subdiv.vertMap u) ∨
          (∃ u ∈ BlkCoord a b, ∃ v ∈ BlkCoord a b,
            (elemWallAdj h h).Adj u v ∧ z ∈ (W.subdiv.edgePath s(u, v)).verts)) → z ∈ BlkWall a b := by
        intro z hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hz⟩
        rcases hz with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hzv⟩
        · exact W.subdiv.vertMap_lt u (hBlkCoord_sub a b u hu)
        · exact (W.subdiv.edgePath_valid u (hBlkCoord_sub a b u hu) v (hBlkCoord_sub a b v hv) hadj).1.2.2.2.1 z hzv
      rcases (Finset.mem_filter.mp hx).2 with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hxv⟩
      · obtain ⟨w, hw⟩ := hto_anchor u hu
        obtain ⟨wc, hwc⟩ := lift_elemWallWalk W (hBlkCoord_sub a b) w hw
        exact ⟨wc, fun z hz => hlift_in z (hwc z hz)⟩
      · obtain ⟨w1, hw1⟩ := edgePath_vert_reaches_end W (hBlkCoord_sub a b u hu) (hBlkCoord_sub a b v hv) hadj hxv
        obtain ⟨w, hw⟩ := hto_anchor u hu
        obtain ⟨w2, hw2⟩ := lift_elemWallWalk W (hBlkCoord_sub a b) w hw
        refine ⟨w1.append w2, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
        rcases hz with h1 | h2
        · exact hlift_in z (Or.inr ⟨u, hu, v, hv, hadj, hw1 z h1⟩)
        · exact hlift_in z (hw2 z (List.mem_of_mem_tail h2))
    intro x hx y hy
    obtain ⟨wx, hwx⟩ := hto_anc_G x hx; obtain ⟨wy, hwy⟩ := hto_anc_G y hy
    refine ⟨wx.append wy.reverse, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact hwx z h1
    · exact hwy z (by have := List.mem_of_mem_tail h2; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this; exact this)
  -- Each `BlkWall a b` contains an inner brick `(6 + 3*a, 6 + 3*b + 1)` with 4 disjoint paths to `Ω`, hence meets `Z`!
  have hBlkWall_meets_Z : ∀ a b : Fin N, (BlkWall a b ∩ Z).Nonempty := by
    intro a b
    let r_t := 6 + 3 * a.1
    let r_b := r_t + 1
    let c_l := 12 + 6 * b.1
    let c_r := c_l + 2
    obtain ⟨P4, st, hs0, hs1, hs2, hs3, hPw, hPd⟩ :=
      four_disjoint_corner_paths hh_ge hh_even W r_t r_b c_l c_r
        (by wr_omega) (by wr_omega) (by have := a.2; wr_omega) (by wr_omega) (by wr_omega) (by have := b.2; wr_omega)
    have hmem_bw : ∀ i j, r_t ≤ i → i < r_t + 3 → c_l ≤ j → j < c_l + 6 →
        W.subdiv.vertMap (gridVertex (2 * h) i j) ∈ BlkWall a b := fun i j p1 p2 p3 p4 =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W.subdiv.vertMap_lt _ (hBlkCoord_sub a b _ ⟨i, j, rfl, p1, p2, p3, p4⟩)),
        Or.inl ⟨_, ⟨i, j, rfl, p1, p2, p3, p4⟩, rfl⟩⟩
    obtain ⟨z, hzBW, hzZ⟩ := connected_with_four_paths_meets_Z hG hh_ge W hZ (hBlkWall_conn a b)
      (fun t => by
        fin_cases t
        · dsimp; rw [hs0]; exact hmem_bw r_t c_l le_rfl (by wr_omega) le_rfl (by wr_omega)
        · dsimp; rw [hs1]; exact hmem_bw r_t c_r le_rfl (by wr_omega) (by wr_omega) (by wr_omega)
        · dsimp; rw [hs2]; exact hmem_bw r_b c_r (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        · dsimp; rw [hs3]; exact hmem_bw r_b c_l (by wr_omega) (by wr_omega) le_rfl (by wr_omega))
      hPw hPd
    exact ⟨z, Finset.mem_inter.mpr ⟨hzBW, hzZ⟩⟩
  -- Extend `BlkWall a b` with the internal vertices of the single right-connector edge (when `b + 1 < N`)
  -- and single down-connector edge (when `a + 1 < N`) so grid-adjacent blocks share a direct `W.compassGraph`-edge!
  let rightU (a b : Fin N) : ℕ := gridVertex (2 * h) (6 + 3 * a.1) (12 + 6 * b.1 + 5)
  let rightV (a b : Fin N) : ℕ := gridVertex (2 * h) (6 + 3 * a.1) (12 + 6 * b.1 + 6)
  let downU (a b : Fin N) : ℕ := gridVertex (2 * h) (6 + 3 * a.1 + 2) (12 + 6 * b.1 + (6 + 3 * a.1 + 2) % 2)
  let downV (a b : Fin N) : ℕ := gridVertex (2 * h) (6 + 3 * a.1 + 3) (12 + 6 * b.1 + (6 + 3 * a.1 + 2) % 2)
  have hrightU_in : ∀ a b : Fin N, innerCoord h (6 + 3 * a.1) (12 + 6 * b.1 + 5) := fun a b => by
    dsimp [innerCoord]; have := a.2; have := b.2; wr_omega
  have hrightV_in : ∀ (a b : Fin N), b.1 + 1 < N → innerCoord h (6 + 3 * a.1) (12 + 6 * b.1 + 6) := fun a b hb => by
    dsimp [innerCoord]; have := a.2; wr_omega
  have hdownU_in : ∀ a b : Fin N, innerCoord h (6 + 3 * a.1 + 2) (12 + 6 * b.1 + (6 + 3 * a.1 + 2) % 2) := fun a b => by
    dsimp [innerCoord]; have := a.2; have := b.2; wr_omega
  have hdownV_in : ∀ (a b : Fin N), a.1 + 1 < N →
      innerCoord h (6 + 3 * a.1 + 3) (12 + 6 * b.1 + (6 + 3 * a.1 + 2) % 2) := fun a b ha => by
    dsimp [innerCoord]; have := b.2; wr_omega
  have hright_adj : ∀ (a b : Fin N), b.1 + 1 < N → (elemWallAdj h h).Adj (rightU a b) (rightV a b) := by
    intro a b hb
    have h1 := innerCoord_valid hh_ge (hrightU_in a b)
    have h2 := innerCoord_valid hh_ge (hrightV_in a b hb)
    exact ⟨6 + 3 * a.1, 12 + 6 * b.1 + 5, 6 + 3 * a.1, 12 + 6 * b.1 + 6, rfl, rfl,
      h1.1, h1.2.1, h2.1, h2.2.1, h1.2.2, h2.2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  have hdown_adj : ∀ (a b : Fin N), a.1 + 1 < N → (elemWallAdj h h).Adj (downU a b) (downV a b) := by
    intro a b ha
    have h1 := innerCoord_valid hh_ge (hdownU_in a b)
    have h2 := innerCoord_valid hh_ge (hdownV_in a b ha)
    exact ⟨6 + 3 * a.1 + 2, 12 + 6 * b.1 + (6 + 3 * a.1 + 2) % 2,
      6 + 3 * a.1 + 3, 12 + 6 * b.1 + (6 + 3 * a.1 + 2) % 2, rfl, rfl,
      h1.1, h1.2.1, h2.1, h2.2.1, h1.2.2, h2.2.2, Or.inr ⟨rfl, Or.inl ⟨rfl, by wr_omega⟩⟩⟩
  let rightInner (a b : Fin N) : Finset ℕ :=
    if b.1 + 1 < N then
      (Finset.range W.compassGraph.n).filter fun x => x ∈ (W.subdiv.edgePath s(rightU a b, rightV a b)).inner
    else ∅
  let downInner (a b : Fin N) : Finset ℕ :=
    if a.1 + 1 < N then
      (Finset.range W.compassGraph.n).filter fun x => x ∈ (W.subdiv.edgePath s(downU a b, downV a b)).inner
    else ∅
  let BlkWallExt (a b : Fin N) : Finset ℕ := BlkWall a b ∪ rightInner a b ∪ downInner a b
  have hBlkWallExt_in_inner : ∀ a b x, x ∈ BlkWallExt a b → x ∈ wallInnerVerts W := by
    intro a b x hx
    rcases Finset.mem_union.mp hx with hx1 | hxd
    · rcases Finset.mem_union.mp hx1 with hxb | hxr
      · exact hBlkWall_in_inner a b x hxb
      · dsimp only [rightInner] at hxr; split_ifs at hxr with hb
        · exact Or.inr ⟨6 + 3 * a.1, 12 + 6 * b.1 + 5, 6 + 3 * a.1, 12 + 6 * b.1 + 6,
            hrightU_in a b, hrightV_in a b hb, hright_adj a b hb,
            List.mem_of_mem_tail (List.mem_of_mem_dropLast (Finset.mem_filter.mp hxr).2)⟩
        · exact absurd hxr (Finset.notMem_empty x)
    · dsimp only [downInner] at hxd; split_ifs at hxd with ha
      · exact Or.inr ⟨6 + 3 * a.1 + 2, 12 + 6 * b.1 + (6 + 3 * a.1 + 2) % 2,
          6 + 3 * a.1 + 3, 12 + 6 * b.1 + (6 + 3 * a.1 + 2) % 2,
          hdownU_in a b, hdownV_in a b ha, hdown_adj a b ha,
          List.mem_of_mem_tail (List.mem_of_mem_dropLast (Finset.mem_filter.mp hxd).2)⟩
      · exact absurd hxd (Finset.notMem_empty x)
  have hinner_not_BlkWall : ∀ (a b : Fin N) (u v : ℕ),
      u ∈ elemWallVerts h h → v ∈ elemWallVerts h h → (elemWallAdj h h).Adj u v →
      ¬ (u ∈ BlkCoord a b ∧ v ∈ BlkCoord a b) →
      ∀ x ∈ (W.subdiv.edgePath s(u, v)).inner, x ∉ BlkWall a b := by
    intro a b u v hu hv hadj hnotboth x hxin hxBW
    rcases (Finset.mem_filter.mp hxBW).2 with ⟨u', hu', rfl⟩ | ⟨u', hu', v', hv', ha', hxv'⟩
    · exact W.subdiv.inner_disjoint_verts u hu v hv hadj u' (hBlkCoord_sub a b u' hu') hxin
    · have hne_e : s(u, v) ≠ s(u', v') := fun heq => by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnotboth ⟨hu', hv'⟩
        · exact hnotboth ⟨hv', hu'⟩
      exact W.subdiv.edgePath_disjoint u hu v hv hadj u' (hBlkCoord_sub a b u' hu') v' (hBlkCoord_sub a b v' hv') ha' hne_e x hxin hxv'
  have hright_not_both : ∀ a₁ b₁ a₂ b₂ : Fin N, b₁.1 + 1 < N →
      ¬ (rightU a₁ b₁ ∈ BlkCoord a₂ b₂ ∧ rightV a₁ b₁ ∈ BlkCoord a₂ b₂) := by
    rintro a₁ b₁ a₂ b₂ hb ⟨⟨i1, j1, h1, _, _, p3, p4⟩, ⟨i2, j2, h2, _, _, q3, q4⟩⟩
    have hb1 := b₁.2; have hb2 := b₂.2
    obtain ⟨_, rfl⟩ := gridVertex_inj (by wr_omega) (by wr_omega) h1
    obtain ⟨_, rfl⟩ := gridVertex_inj (by wr_omega) (by wr_omega) h2
    wr_omega
  have hdown_not_both : ∀ a₁ b₁ a₂ b₂ : Fin N, a₁.1 + 1 < N →
      ¬ (downU a₁ b₁ ∈ BlkCoord a₂ b₂ ∧ downV a₁ b₁ ∈ BlkCoord a₂ b₂) := by
    rintro a₁ b₁ a₂ b₂ ha ⟨⟨i1, j1, h1, p1, p2, _, _⟩, ⟨i2, j2, h2, q1, q2, _, _⟩⟩
    have ha1 := a₁.2; have ha2 := a₂.2; have hb1 := b₁.2; have hb2 := b₂.2
    obtain ⟨rfl, _⟩ := gridVertex_inj (by wr_omega) (by wr_omega) h1
    obtain ⟨rfl, _⟩ := gridVertex_inj (by wr_omega) (by wr_omega) h2
    wr_omega
  have hBlkWallExt_disj : ∀ a₁ b₁ a₂ b₂ : Fin N, (a₁, b₁) ≠ (a₂, b₂) →
      Disjoint (BlkWallExt a₁ b₁) (BlkWallExt a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ hne
    have hV_elem : ∀ {i j}, innerCoord h i j → gridVertex (2 * h) i j ∈ elemWallVerts h h := fun hi => by
      have hv := innerCoord_valid hh_ge hi; exact gridVertex_mem_elemWallVerts hv.1 hv.2.1 hv.2.2
    have hr_ne_r : ∀ (hb1 : b₁.1 + 1 < N) (hb2 : b₂.1 + 1 < N),
        s(rightU a₁ b₁, rightV a₁ b₁) ≠ s(rightU a₂ b₂, rightV a₂ b₂) := by
      intro hb1 hb2 heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · obtain ⟨ha, hb⟩ := gridVertex_inj (by have := b₁.2; wr_omega) (by have := b₂.2; wr_omega) e1
        exact hne (Prod.ext (Fin.ext (by dsimp; wr_omega)) (Fin.ext (by dsimp; wr_omega)))
      · obtain ⟨ha, hb⟩ := gridVertex_inj (by have := b₁.2; wr_omega) (by wr_omega) e1
        obtain ⟨_, hb'⟩ := gridVertex_inj (by wr_omega) (by have := b₂.2; wr_omega) e2
        wr_omega
    have hd_ne_d : ∀ (ha1 : a₁.1 + 1 < N) (ha2 : a₂.1 + 1 < N),
        s(downU a₁ b₁, downV a₁ b₁) ≠ s(downU a₂ b₂, downV a₂ b₂) := by
      intro ha1 ha2 heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · obtain ⟨ha, hb⟩ := gridVertex_inj (by have := b₁.2; wr_omega) (by have := b₂.2; wr_omega) e1
        exact hne (Prod.ext (Fin.ext (by dsimp; wr_omega)) (Fin.ext (by dsimp; wr_omega)))
      · obtain ⟨ha, _⟩ := gridVertex_inj (by have := b₁.2; wr_omega) (by have := b₂.2; wr_omega) e1
        obtain ⟨ha', _⟩ := gridVertex_inj (by have := b₁.2; wr_omega) (by have := b₂.2; wr_omega) e2
        wr_omega
    have hr_ne_d : ∀ (x₁ y₁ x₂ y₂ : Fin N) (hb1 : y₁.1 + 1 < N) (ha2 : x₂.1 + 1 < N),
        s(rightU x₁ y₁, rightV x₁ y₁) ≠ s(downU x₂ y₂, downV x₂ y₂) := by
      intro x₁ y₁ x₂ y₂ hb1 ha2 heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · obtain ⟨ha, _⟩ := gridVertex_inj (by have := y₁.2; wr_omega) (by have := y₂.2; wr_omega) e1
        obtain ⟨ha', _⟩ := gridVertex_inj (by wr_omega) (by have := y₂.2; wr_omega) e2
        wr_omega
      · obtain ⟨ha, _⟩ := gridVertex_inj (by have := y₁.2; wr_omega) (by have := y₂.2; wr_omega) e1
        obtain ⟨ha', _⟩ := gridVertex_inj (by wr_omega) (by have := y₂.2; wr_omega) e2
        wr_omega
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_union.mp hx1 with hx1 | hx1d <;> rcases Finset.mem_union.mp hx2 with hx2 | hx2d
    · rcases Finset.mem_union.mp hx1 with hx1b | hx1r <;> rcases Finset.mem_union.mp hx2 with hx2b | hx2r
      · exact Finset.disjoint_left.mp (hBlkWall_disj a₁ b₁ a₂ b₂ hne) hx1b hx2b
      · dsimp only [rightInner] at hx2r; split_ifs at hx2r with hb2
        · exact hinner_not_BlkWall a₁ b₁ _ _ (hV_elem (hrightU_in a₂ b₂)) (hV_elem (hrightV_in a₂ b₂ hb2))
            (hright_adj a₂ b₂ hb2) (hright_not_both a₂ b₂ a₁ b₁ hb2) x (Finset.mem_filter.mp hx2r).2 hx1b
        · exact absurd hx2r (Finset.notMem_empty x)
      · dsimp only [rightInner] at hx1r; split_ifs at hx1r with hb1
        · exact hinner_not_BlkWall a₂ b₂ _ _ (hV_elem (hrightU_in a₁ b₁)) (hV_elem (hrightV_in a₁ b₁ hb1))
            (hright_adj a₁ b₁ hb1) (hright_not_both a₁ b₁ a₂ b₂ hb1) x (Finset.mem_filter.mp hx1r).2 hx2b
        · exact absurd hx1r (Finset.notMem_empty x)
      · dsimp only [rightInner] at hx1r hx2r; split_ifs at hx1r with hb1 <;> split_ifs at hx2r with hb2
        · exact W.subdiv.edgePath_disjoint _ (hV_elem (hrightU_in a₁ b₁)) _ (hV_elem (hrightV_in a₁ b₁ hb1))
            (hright_adj a₁ b₁ hb1) _ (hV_elem (hrightU_in a₂ b₂)) _ (hV_elem (hrightV_in a₂ b₂ hb2))
            (hright_adj a₂ b₂ hb2) (hr_ne_r hb1 hb2) x (Finset.mem_filter.mp hx1r).2
            (List.mem_of_mem_tail (List.mem_of_mem_dropLast (Finset.mem_filter.mp hx2r).2))
        · exact absurd hx2r (Finset.notMem_empty x)
        · exact absurd hx1r (Finset.notMem_empty x)
        · exact absurd hx1r (Finset.notMem_empty x)
    · dsimp only [downInner] at hx2d; split_ifs at hx2d with ha2
      · rcases Finset.mem_union.mp hx1 with hx1b | hx1r
        · exact hinner_not_BlkWall a₁ b₁ _ _ (hV_elem (hdownU_in a₂ b₂)) (hV_elem (hdownV_in a₂ b₂ ha2))
            (hdown_adj a₂ b₂ ha2) (hdown_not_both a₂ b₂ a₁ b₁ ha2) x (Finset.mem_filter.mp hx2d).2 hx1b
        · dsimp only [rightInner] at hx1r; split_ifs at hx1r with hb1
          · exact W.subdiv.edgePath_disjoint _ (hV_elem (hrightU_in a₁ b₁)) _ (hV_elem (hrightV_in a₁ b₁ hb1))
              (hright_adj a₁ b₁ hb1) _ (hV_elem (hdownU_in a₂ b₂)) _ (hV_elem (hdownV_in a₂ b₂ ha2))
              (hdown_adj a₂ b₂ ha2) (hr_ne_d a₁ b₁ a₂ b₂ hb1 ha2) x (Finset.mem_filter.mp hx1r).2
              (List.mem_of_mem_tail (List.mem_of_mem_dropLast (Finset.mem_filter.mp hx2d).2))
          · exact absurd hx1r (Finset.notMem_empty x)
      · exact absurd hx2d (Finset.notMem_empty x)
    · dsimp only [downInner] at hx1d; split_ifs at hx1d with ha1
      · rcases Finset.mem_union.mp hx2 with hx2b | hx2r
        · exact hinner_not_BlkWall a₂ b₂ _ _ (hV_elem (hdownU_in a₁ b₁)) (hV_elem (hdownV_in a₁ b₁ ha1))
            (hdown_adj a₁ b₁ ha1) (hdown_not_both a₁ b₁ a₂ b₂ ha1) x (Finset.mem_filter.mp hx1d).2 hx2b
        · dsimp only [rightInner] at hx2r; split_ifs at hx2r with hb2
          · exact W.subdiv.edgePath_disjoint _ (hV_elem (hdownU_in a₁ b₁)) _ (hV_elem (hdownV_in a₁ b₁ ha1))
              (hdown_adj a₁ b₁ ha1) _ (hV_elem (hrightU_in a₂ b₂)) _ (hV_elem (hrightV_in a₂ b₂ hb2))
              (hright_adj a₂ b₂ hb2) (hr_ne_d a₂ b₂ a₁ b₁ hb2 ha1).symm x (Finset.mem_filter.mp hx1d).2
              (List.mem_of_mem_tail (List.mem_of_mem_dropLast (Finset.mem_filter.mp hx2r).2))
          · exact absurd hx2r (Finset.notMem_empty x)
      · exact absurd hx1d (Finset.notMem_empty x)
    · dsimp only [downInner] at hx1d hx2d; split_ifs at hx1d with ha1 <;> split_ifs at hx2d with ha2
      · exact W.subdiv.edgePath_disjoint _ (hV_elem (hdownU_in a₁ b₁)) _ (hV_elem (hdownV_in a₁ b₁ ha1))
          (hdown_adj a₁ b₁ ha1) _ (hV_elem (hdownU_in a₂ b₂)) _ (hV_elem (hdownV_in a₂ b₂ ha2))
          (hdown_adj a₂ b₂ ha2) (hd_ne_d ha1 ha2) x (Finset.mem_filter.mp hx1d).2
          (List.mem_of_mem_tail (List.mem_of_mem_dropLast (Finset.mem_filter.mp hx2d).2))
      · exact absurd hx2d (Finset.notMem_empty x)
      · exact absurd hx1d (Finset.notMem_empty x)
      · exact absurd hx1d (Finset.notMem_empty x)
  have hBlkWallExt_conn : ∀ a b : Fin N, ∀ x ∈ BlkWallExt a b, ∀ y ∈ BlkWallExt a b,
      ∃ w : W.compassGraph.adj.Walk x y, ∀ z ∈ w.support, z ∈ BlkWallExt a b := by
    intro a b
    have hV_elem : ∀ {i j}, innerCoord h i j → gridVertex (2 * h) i j ∈ elemWallVerts h h := fun hi => by
      have hv := innerCoord_valid hh_ge hi; exact gridVertex_mem_elemWallVerts hv.1 hv.2.1 hv.2.2
    let anc := W.subdiv.vertMap (gridVertex (2 * h) (6 + 3 * a.1) (12 + 6 * b.1))
    have hanc_mem : anc ∈ BlkWall a b := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (W.subdiv.vertMap_lt _ (hBlkCoord_sub a b _ ⟨6 + 3 * a.1, 12 + 6 * b.1, rfl, le_rfl, by wr_omega, le_rfl, by wr_omega⟩)),
       Or.inl ⟨_, ⟨6 + 3 * a.1, 12 + 6 * b.1, rfl, le_rfl, by wr_omega, le_rfl, by wr_omega⟩, rfl⟩⟩
    have hto_anc : ∀ x ∈ BlkWallExt a b, ∃ w : W.compassGraph.adj.Walk x anc, ∀ z ∈ w.support, z ∈ BlkWallExt a b := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hxd
      · rcases Finset.mem_union.mp hx1 with hxb | hxr
        · obtain ⟨w, hw⟩ := hBlkWall_conn a b x hxb anc hanc_mem
          exact ⟨w, fun z hz => Finset.mem_union_left _ (Finset.mem_union_left _ (hw z hz))⟩
        · dsimp only [rightInner] at hxr; split_ifs at hxr with hb
          · have hru_elem := hV_elem (hrightU_in a b)
            have hrv_elem := hV_elem (hrightV_in a b hb)
            obtain ⟨hreach, _⟩ := edgePath_inner_reaches_and_adj W hru_elem hrv_elem (hright_adj a b hb)
            obtain ⟨w1, hw1⟩ := hreach x (Finset.mem_filter.mp hxr).2
            have hru_bw : W.subdiv.vertMap (rightU a b) ∈ BlkWall a b := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (W.subdiv.vertMap_lt _ hru_elem),
               Or.inl ⟨rightU a b, ⟨6 + 3 * a.1, 12 + 6 * b.1 + 5, rfl, le_rfl, by wr_omega, by wr_omega, by wr_omega⟩, rfl⟩⟩
            obtain ⟨w2, hw2⟩ := hBlkWall_conn a b _ hru_bw anc hanc_mem
            refine ⟨w1.append w2, fun z hz => ?_⟩
            rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
            rcases hz with h1 | h2
            · rcases hw1 z h1 with rfl | hzin
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hru_bw)
              · have hz_lt := (W.subdiv.edgePath_valid _ hru_elem _ hrv_elem (hright_adj a b hb)).1.2.2.2.1 z
                  (List.mem_of_mem_tail (List.mem_of_mem_dropLast hzin))
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
                  dsimp only [rightInner]; simp only [hb, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz_lt, hzin⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hw2 z (List.mem_of_mem_tail h2)))
          · exact absurd hxr (Finset.notMem_empty x)
      · dsimp only [downInner] at hxd; split_ifs at hxd with ha
        · have hdu_elem := hV_elem (hdownU_in a b)
          have hdv_elem := hV_elem (hdownV_in a b ha)
          obtain ⟨hreach, _⟩ := edgePath_inner_reaches_and_adj W hdu_elem hdv_elem (hdown_adj a b ha)
          obtain ⟨w1, hw1⟩ := hreach x (Finset.mem_filter.mp hxd).2
          have hdu_bw : W.subdiv.vertMap (downU a b) ∈ BlkWall a b := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (W.subdiv.vertMap_lt _ hdu_elem),
             Or.inl ⟨downU a b, ⟨6 + 3 * a.1 + 2, 12 + 6 * b.1 + (6 + 3 * a.1 + 2) % 2, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩, rfl⟩⟩
          obtain ⟨w2, hw2⟩ := hBlkWall_conn a b _ hdu_bw anc hanc_mem
          refine ⟨w1.append w2, fun z hz => ?_⟩
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
          rcases hz with h1 | h2
          · rcases hw1 z h1 with rfl | hzin
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hdu_bw)
            · have hz_lt := (W.subdiv.edgePath_valid _ hdu_elem _ hdv_elem (hdown_adj a b ha)).1.2.2.2.1 z
                (List.mem_of_mem_tail (List.mem_of_mem_dropLast hzin))
              exact Finset.mem_union_right _ (by
                dsimp only [downInner]; simp only [ha, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz_lt, hzin⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hw2 z (List.mem_of_mem_tail h2)))
        · exact absurd hxd (Finset.notMem_empty x)
    intro x hx y hy
    obtain ⟨wx, hwx⟩ := hto_anc x hx; obtain ⟨wy, hwy⟩ := hto_anc y hy
    refine ⟨wx.append wy.reverse, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact hwx z h1
    · exact hwy z (by have := List.mem_of_mem_tail h2; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this; exact this)
  have hBlkWallExt_meets_Z : ∀ a b : Fin N, (BlkWallExt a b ∩ Z).Nonempty := fun a b =>
    (hBlkWall_meets_Z a b).mono (Finset.inter_subset_inter_right
      (Finset.subset_union_left.trans Finset.subset_union_left))
  -- Define `Cell (a b : Fin N) := BlkWallExt a b ∩ Z`!
  let Cell (a b : Fin N) : Finset ℕ := BlkWallExt a b ∩ Z
  have hCell_notMarks : ∀ a b v, v ∈ Cell a b → v ∉ Marks := fun a b v hv =>
    hInner_notMarks v (hBlkWallExt_in_inner a b v (Finset.mem_inter.mp hv).1)
  have hCell_disj : ∀ a₁ b₁ a₂ b₂ : Fin N, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (Cell a₁ b₁) (Cell a₂ b₂) :=
    fun a₁ b₁ a₂ b₂ hne => (hBlkWallExt_disj a₁ b₁ a₂ b₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hCell_conn : ∀ a b, ∀ u ∈ Cell a b, ∀ v ∈ Cell a b, ∃ w : S.Walk u v, ∀ x ∈ w.support, x ∈ Cell a b := by
    intro a b u hu v hv
    obtain ⟨w, hw⟩ := hBlkWallExt_conn a b u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
    obtain ⟨wt, hwt⟩ := torso_shortcut_walk hcomp_valid (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2 w
    exact ⟨wt, fun x hx => Finset.mem_inter.mpr ⟨hw x (hwt x hx).1, (hwt x hx).2⟩⟩
  have hCell_adj : ∀ p₁ p₂ : Fin N × Fin N, CellGridAdj p₁ p₂ →
      ∃ u ∈ Cell p₁.1 p₁.2, ∃ v ∈ Cell p₂.1 p₂.2, S.Adj u v := by
    have hV_elem : ∀ {i j}, innerCoord h i j → gridVertex (2 * h) i j ∈ elemWallVerts h h := fun hi => by
      have hv := innerCoord_valid hh_ge hi; exact gridVertex_mem_elemWallVerts hv.1 hv.2.1 hv.2.2
    have hright_step : ∀ (a b : Fin N) (hb : b.1 + 1 < N),
        ∃ u ∈ Cell a b, ∃ v ∈ Cell a ⟨b.1 + 1, hb⟩, S.Adj u v := by
      intro a b hb
      have hru := hV_elem (hrightU_in a b); have hrv := hV_elem (hrightV_in a b hb)
      obtain ⟨_, z, hz, hadj⟩ := edgePath_inner_reaches_and_adj W hru hrv (hright_adj a b hb)
      have hz_ext : z ∈ BlkWallExt a b := by
        rcases hz with rfl | hzin
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (W.subdiv.vertMap_lt _ hru),
             Or.inl ⟨rightU a b, ⟨6 + 3 * a.1, 12 + 6 * b.1 + 5, rfl, le_rfl, by wr_omega, by wr_omega, by wr_omega⟩, rfl⟩⟩))
        · have hz_lt := (W.subdiv.edgePath_valid _ hru _ hrv (hright_adj a b hb)).1.2.2.2.1 z
            (List.mem_of_mem_tail (List.mem_of_mem_dropLast hzin))
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
            dsimp only [rightInner]; simp only [hb, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz_lt, hzin⟩))
      have hv_ext : W.subdiv.vertMap (rightV a b) ∈ BlkWallExt a ⟨b.1 + 1, hb⟩ :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (W.subdiv.vertMap_lt _ hrv),
           Or.inl ⟨rightV a b, ⟨6 + 3 * a.1, 12 + 6 * b.1 + 6, rfl, le_rfl, by wr_omega, by dsimp; wr_omega, by dsimp; wr_omega⟩, rfl⟩⟩))
      exact torso_join_of_connected_sets hcomp_valid
        (hBlkWallExt_disj a b a ⟨b.1 + 1, hb⟩ (by intro heq; have := congrArg (fun p : Fin N × Fin N => p.2.1) heq; dsimp at this; wr_omega))
        (hBlkWallExt_conn a b) (hBlkWallExt_conn a ⟨b.1 + 1, hb⟩)
        (hBlkWallExt_meets_Z a b) (hBlkWallExt_meets_Z a ⟨b.1 + 1, hb⟩) hz_ext hv_ext hadj
    have hdown_step : ∀ (a b : Fin N) (ha : a.1 + 1 < N),
        ∃ u ∈ Cell a b, ∃ v ∈ Cell ⟨a.1 + 1, ha⟩ b, S.Adj u v := by
      intro a b ha
      have hdu := hV_elem (hdownU_in a b); have hdv := hV_elem (hdownV_in a b ha)
      obtain ⟨_, z, hz, hadj⟩ := edgePath_inner_reaches_and_adj W hdu hdv (hdown_adj a b ha)
      have hz_ext : z ∈ BlkWallExt a b := by
        rcases hz with rfl | hzin
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (W.subdiv.vertMap_lt _ hdu),
             Or.inl ⟨downU a b, ⟨6 + 3 * a.1 + 2, 12 + 6 * b.1 + (6 + 3 * a.1 + 2) % 2, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩, rfl⟩⟩))
        · have hz_lt := (W.subdiv.edgePath_valid _ hdu _ hdv (hdown_adj a b ha)).1.2.2.2.1 z
            (List.mem_of_mem_tail (List.mem_of_mem_dropLast hzin))
          exact Finset.mem_union_right _ (by
            dsimp only [downInner]; simp only [ha, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz_lt, hzin⟩)
      have hv_ext : W.subdiv.vertMap (downV a b) ∈ BlkWallExt ⟨a.1 + 1, ha⟩ b :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (W.subdiv.vertMap_lt _ hdv),
           Or.inl ⟨downV a b, ⟨6 + 3 * a.1 + 3, 12 + 6 * b.1 + (6 + 3 * a.1 + 2) % 2, rfl, by dsimp; wr_omega, by dsimp; wr_omega, by wr_omega, by wr_omega⟩, rfl⟩⟩))
      exact torso_join_of_connected_sets hcomp_valid
        (hBlkWallExt_disj a b ⟨a.1 + 1, ha⟩ b (by intro heq; have := congrArg (fun p : Fin N × Fin N => p.1.1) heq; dsimp at this; wr_omega))
        (hBlkWallExt_conn a b) (hBlkWallExt_conn ⟨a.1 + 1, ha⟩ b)
        (hBlkWallExt_meets_Z a b) (hBlkWallExt_meets_Z ⟨a.1 + 1, ha⟩ b) hz_ext hv_ext hadj
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hga
    have hcase : (a₁ = a₂ ∧ b₁.1 + 1 = b₂.1) ∨ (a₁ = a₂ ∧ b₂.1 + 1 = b₁.1) ∨
        (b₁ = b₂ ∧ a₁.1 + 1 = a₂.1) ∨ (b₁ = b₂ ∧ a₂.1 + 1 = a₁.1) := by
      dsimp only [CellGridAdj] at hga
      have h1 : (a₁.1 = a₂.1 ∧ (b₁.1 + 1 = b₂.1 ∨ b₂.1 + 1 = b₁.1)) ∨
          (b₁.1 = b₂.1 ∧ (a₁.1 + 1 = a₂.1 ∨ a₂.1 + 1 = a₁.1)) := by wr_omega
      rcases h1 with ⟨ha, hb | hb⟩ | ⟨hb, ha | ha⟩
      · exact Or.inl ⟨Fin.ext ha, hb⟩
      · exact Or.inr (Or.inl ⟨Fin.ext ha, hb⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext hb, ha⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨Fin.ext hb, ha⟩))
    rcases hcase with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · have hb' : b₂ = ⟨b₁.1 + 1, by have := b₂.2; wr_omega⟩ := Fin.ext hb.symm
      rw [hb']; exact hright_step a₁ b₁ (by have := b₂.2; wr_omega)
    · have hb' : b₁ = ⟨b₂.1 + 1, by have := b₁.2; wr_omega⟩ := Fin.ext hb.symm
      rw [hb']; obtain ⟨u, hu, v, hv, huv⟩ := hright_step a₁ b₂ (by have := b₁.2; wr_omega)
      exact ⟨v, hv, u, hu, huv.symm⟩
    · have ha' : a₂ = ⟨a₁.1 + 1, by have := a₂.2; wr_omega⟩ := Fin.ext ha.symm
      rw [ha']; exact hdown_step a₁ b₁ (by have := a₂.2; wr_omega)
    · have ha' : a₁ = ⟨a₂.1 + 1, by have := a₁.2; wr_omega⟩ := Fin.ext ha.symm
      rw [ha']; obtain ⟨u, hu, v, hv, huv⟩ := hdown_step a₂ b₁ (by have := a₁.2; wr_omega)
      exact ⟨v, hv, u, hu, huv.symm⟩
  -- 4. Define `D` as the connected component of `S - Marks` containing `Cell 0 0`, and `B := N_S(Marks) ∩ D`!
  obtain ⟨v₀, hv₀⟩ := hBlkWallExt_meets_Z ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩
  have hv₀_ZM : v₀ ∈ Z \ Marks := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv₀).2, hCell_notMarks _ _ _ hv₀⟩
  let D : Finset ℕ := (Z \ Marks).filter fun v =>
    ∃ hv : v ∈ Z \ Marks, (S.induce ((Z \ Marks : Finset ℕ) : Set ℕ)).Reachable ⟨v₀, hv₀_ZM⟩ ⟨v, hv⟩
  have hD_sub : D ⊆ Z \ Marks := Finset.filter_subset _ _
  have hD_sub_Z : D ⊆ Z := hD_sub.trans Finset.sdiff_subset
  have hv₀_D : v₀ ∈ D := Finset.mem_filter.mpr ⟨hv₀_ZM, hv₀_ZM, SimpleGraph.Reachable.refl _⟩
  have hD_ne : D.Nonempty := ⟨v₀, hv₀_D⟩
  have hD_conn : (S.induce (D : Set ℕ)).Connected := by
    have : Nonempty (D : Set ℕ) := ⟨⟨v₀, hv₀_D⟩⟩
    have hto : ∀ v (hv : v ∈ D), (S.induce (D : Set ℕ)).Reachable ⟨v₀, hv₀_D⟩ ⟨v, hv⟩ := by
      intro v hv
      obtain ⟨hvZM, _, ⟨w⟩⟩ := Finset.mem_filter.mp hv
      suffices ∀ {a b : ((Z \ Marks : Finset ℕ) : Set ℕ)} (q : (S.induce ((Z \ Marks : Finset ℕ) : Set ℕ)).Walk a b),
          a.1 ∈ D → ∃ ha : a.1 ∈ D, ∃ hb : b.1 ∈ D, (S.induce (D : Set ℕ)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ by
        obtain ⟨_, _, hr⟩ := this w hv₀_D; exact hr
      intro a b q
      induction q with
      | nil => intro ha; exact ⟨ha, ha, SimpleGraph.Reachable.refl _⟩
      | @cons a1 a2 b' h12 rest ihq =>
        intro ha1
        obtain ⟨_, _, hr1⟩ := Finset.mem_filter.mp ha1
        have ha2 : a2.1 ∈ D := Finset.mem_filter.mpr ⟨a2.2, a2.2, hr1.trans h12.reachable⟩
        obtain ⟨_, hb', hr2⟩ := ihq ha2
        have hstep : (S.induce (D : Set ℕ)).Adj ⟨a1.1, ha1⟩ ⟨a2.1, ha2⟩ := h12
        exact ⟨ha1, hb', hstep.reachable.trans hr2⟩
    exact ⟨fun a b => (hto a.1 a.2).symm.trans (hto b.1 b.2)⟩
  have hD_comp : ∀ u ∈ D, ∀ v ∈ Z, S.Adj u v → v ∈ D ∨ v ∈ Marks := by
    intro u hu v hvZ huv
    by_cases hvM : v ∈ Marks
    · exact Or.inr hvM
    · left
      have hvZM : v ∈ Z \ Marks := Finset.mem_sdiff.mpr ⟨hvZ, hvM⟩
      obtain ⟨huZM, _, hru⟩ := Finset.mem_filter.mp hu
      have hstep : (S.induce ((Z \ Marks : Finset ℕ) : Set ℕ)).Adj ⟨u, huZM⟩ ⟨v, hvZM⟩ := huv
      exact Finset.mem_filter.mpr ⟨hvZM, hvZM, hru.trans hstep.reachable⟩
  have hCell_sub_D : ∀ a b : Fin N, Cell a b ⊆ D := by
    have hcell_closed : ∀ a b, (∃ x ∈ Cell a b, x ∈ D) → Cell a b ⊆ D := by
      rintro a b ⟨x, hxC, hxD⟩ y hyC
      obtain ⟨w, hw⟩ := hCell_conn a b x hxC y hyC
      suffices ∀ {u1 u2 : ℕ} (q : S.Walk u1 u2), (∀ z ∈ q.support, z ∈ Cell a b) → u1 ∈ D → u2 ∈ D from
        this w hw hxD
      intro u1 u2 q
      induction q with
      | nil => intro _ hu; exact hu
      | @cons c1 c2 u2' h12 rest ihq =>
        intro hq hc1
        have hc2C := hq c2 (by simp)
        have hc2D : c2 ∈ D := (hD_comp c1 hc1 c2 (Finset.mem_inter.mp hc2C).2 h12).resolve_right (hCell_notMarks a b c2 hc2C)
        exact ihq (fun z hz => hq z (List.mem_cons_of_mem c1 hz)) hc2D
    have hind : ∀ (i j : ℕ) (hi : i < N) (hj : j < N), Cell ⟨i, hi⟩ ⟨j, hj⟩ ⊆ D := by
      intro i
      induction i with
      | zero =>
        intro j
        induction j with
        | zero => intro hi hj; exact hcell_closed ⟨0, hi⟩ ⟨0, hj⟩ ⟨v₀, hv₀, hv₀_D⟩
        | succ j ihj =>
          intro hi hj
          have hprev := ihj hi (by wr_omega)
          obtain ⟨u, hu, v, hv, huv⟩ := hCell_adj (⟨0, hi⟩, ⟨j, by wr_omega⟩) (⟨0, hi⟩, ⟨j + 1, hj⟩)
            (by dsimp [CellGridAdj]; wr_omega)
          have hvD : v ∈ D := (hD_comp u (hprev hu) v (Finset.mem_inter.mp hv).2 huv).resolve_right
            (hCell_notMarks ⟨0, hi⟩ ⟨j + 1, hj⟩ v hv)
          exact hcell_closed ⟨0, hi⟩ ⟨j + 1, hj⟩ ⟨v, hv, hvD⟩
      | succ i ihi =>
        intro j hi hj
        have hprev := ihi j (by wr_omega) hj
        obtain ⟨u, hu, v, hv, huv⟩ := hCell_adj (⟨i, by wr_omega⟩, ⟨j, hj⟩) (⟨i + 1, hi⟩, ⟨j, hj⟩)
          (by dsimp [CellGridAdj]; wr_omega)
        have hvD : v ∈ D := (hD_comp u (hprev hu) v (Finset.mem_inter.mp hv).2 huv).resolve_right
          (hCell_notMarks ⟨i + 1, hi⟩ ⟨j, hj⟩ v hv)
        exact hcell_closed ⟨i + 1, hi⟩ ⟨j, hj⟩ ⟨v, hv, hvD⟩
    exact fun a b => hind a.1 b.1 a.2 b.2
  let B : Finset ℕ := D.filter fun v => ∃ m ∈ Marks, S.Adj v m
  have hB_def : ∀ v, v ∈ B ↔ v ∈ D ∧ ∃ m ∈ Marks, S.Adj v m := fun v => Finset.mem_filter
  have hB_sub : B ⊆ D := Finset.filter_subset _ _
  have hB_sep : ∀ u ∈ D, ∀ v ∈ Z \ D, S.Adj u v → u ∈ B := by
    intro u hu v hv huv
    have hvM : v ∈ Marks := (hD_comp u hu v (Finset.mem_sdiff.mp hv).1 huv).resolve_left (Finset.mem_sdiff.mp hv).2
    exact (hB_def u).mpr ⟨hu, v, hvM, huv⟩
  have hB_ne : B.Nonempty := by
    have hdisj_Ω : Disjoint D W.compassSociety.sites.toFinset := by
      rw [Finset.disjoint_left]; intro v hvD hvΩ
      exact (Finset.mem_sdiff.mp (hD_sub hvD)).2 (hΩ_sub_Marks hvΩ)
    have h4D := h4 D hD_ne hD_sub_Z hdisj_Ω
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (by wr_omega : 0 < (torsoNbrs W.compassSociety.graph Z D).card)
    obtain ⟨hmZ, hmD, u, huD, hum⟩ := Finset.mem_filter.mp hm
    exact ⟨u, hB_sep u huD m (Finset.mem_sdiff.mpr ⟨hmZ, hmD⟩) hum⟩
  have hMarks_sub_ZD : Marks ⊆ Z \ D := fun m hm =>
    Finset.mem_sdiff.mpr ⟨hMarks_sub hm, fun hmD => (Finset.mem_sdiff.mp (hD_sub hmD)).2 hm⟩
  have hZD_conn : (S.induce ((Z \ D : Finset ℕ) : Set ℕ)).Connected := by
    have hc0_ZD : W.corner 0 ∈ Z \ D := hMarks_sub_ZD hc0_Marks
    have : Nonempty ((Z \ D : Finset ℕ) : Set ℕ) := ⟨⟨W.corner 0, hc0_ZD⟩⟩
    have hlift_M : ∀ m (hm : m ∈ Marks),
        (S.induce ((Z \ D : Finset ℕ) : Set ℕ)).Reachable ⟨m, hMarks_sub_ZD hm⟩ ⟨W.corner 0, hc0_ZD⟩ := by
      intro m hm
      obtain ⟨w⟩ := hMarks_conn.preconnected ⟨m, hm⟩ ⟨W.corner 0, hc0_Marks⟩
      let embM : S.induce (Marks : Set ℕ) →g S.induce ((Z \ D : Finset ℕ) : Set ℕ) :=
        ⟨fun x => ⟨x.1, hMarks_sub_ZD x.2⟩, fun h => h⟩
      exact ⟨w.map embM⟩
    have hto_c0 : ∀ v (hv : v ∈ Z \ D),
        (S.induce ((Z \ D : Finset ℕ) : Set ℕ)).Reachable ⟨v, hv⟩ ⟨W.corner 0, hc0_ZD⟩ := by
      intro v hv
      by_cases hvM : v ∈ Marks
      · exact hlift_M v hvM
      · have hvZM : v ∈ Z \ Marks := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hvM⟩
        let Cv : Finset ℕ := (Z \ Marks).filter fun x =>
          ∃ hx : x ∈ Z \ Marks, (S.induce ((Z \ Marks : Finset ℕ) : Set ℕ)).Reachable ⟨v, hvZM⟩ ⟨x, hx⟩
        have hv_Cv : v ∈ Cv := Finset.mem_filter.mpr ⟨hvZM, hvZM, SimpleGraph.Reachable.refl _⟩
        have hCv_sub_ZD : Cv ⊆ Z \ D := by
          intro x hx
          obtain ⟨hxZM, _, hrvx⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxZM).1, fun hxD => ?_⟩
          obtain ⟨_, _, hr0x⟩ := Finset.mem_filter.mp hxD
          exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvZM, hvZM, hr0x.trans hrvx.symm⟩)
        have hCv_disj_Ω : Disjoint Cv W.compassSociety.sites.toFinset := by
          rw [Finset.disjoint_left]; intro x hx hxΩ
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (hΩ_sub_Marks hxΩ)
        have h4Cv := h4 Cv ⟨v, hv_Cv⟩ (hCv_sub_ZD.trans Finset.sdiff_subset) hCv_disj_Ω
        obtain ⟨m, hm⟩ := Finset.card_pos.mp (by wr_omega : 0 < (torsoNbrs W.compassSociety.graph Z Cv).card)
        obtain ⟨hmZ, hmCv, u, huCv, hum⟩ := Finset.mem_filter.mp hm
        have hmM : m ∈ Marks := by
          by_contra hm_notM
          have hmZM : m ∈ Z \ Marks := Finset.mem_sdiff.mpr ⟨hmZ, hm_notM⟩
          obtain ⟨huZM, _, hrvu⟩ := Finset.mem_filter.mp huCv
          have hstep : (S.induce ((Z \ Marks : Finset ℕ) : Set ℕ)).Adj ⟨u, huZM⟩ ⟨m, hmZM⟩ := hum
          exact hmCv (Finset.mem_filter.mpr ⟨hmZM, hmZM, hrvu.trans hstep.reachable⟩)
        obtain ⟨_, _, ⟨w⟩⟩ := Finset.mem_filter.mp huCv
        have hlift_w : ∀ {a b : ((Z \ Marks : Finset ℕ) : Set ℕ)}
            (q : (S.induce ((Z \ Marks : Finset ℕ) : Set ℕ)).Walk a b),
            a.1 ∈ Cv → ∃ ha : a.1 ∈ Z \ D, ∃ hb : b.1 ∈ Z \ D,
              (S.induce ((Z \ D : Finset ℕ) : Set ℕ)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b q
          induction q with
          | nil => intro ha; exact ⟨hCv_sub_ZD ha, hCv_sub_ZD ha, SimpleGraph.Reachable.refl _⟩
          | @cons a1 a2 b' h12 rest ihq =>
            intro ha1
            obtain ⟨_, _, hr1⟩ := Finset.mem_filter.mp ha1
            have ha2 : a2.1 ∈ Cv := Finset.mem_filter.mpr ⟨a2.2, a2.2, hr1.trans h12.reachable⟩
            obtain ⟨_, hb', hr2⟩ := ihq ha2
            have hstep : (S.induce ((Z \ D : Finset ℕ) : Set ℕ)).Adj ⟨a1.1, hCv_sub_ZD ha1⟩ ⟨a2.1, hCv_sub_ZD ha2⟩ := h12
            exact ⟨hCv_sub_ZD ha1, hb', hstep.reachable.trans hr2⟩
        obtain ⟨_, huZD, hvu⟩ := hlift_w w hv_Cv
        have hum_step : (S.induce ((Z \ D : Finset ℕ) : Set ℕ)).Adj ⟨u, huZD⟩ ⟨m, hMarks_sub_ZD hmM⟩ := hum
        exact (hvu.trans hum_step.reachable).trans (hlift_M m hmM)
    exact ⟨fun a b => (hto_c0 a.1 a.2).trans (hto_c0 b.1 b.2).symm⟩
  -- 5. Grow `Cell` to a full `N × N` partition `Part` of `D`, and extract a `B`-free `(2q + 4) × (2q + 4)` block!
  obtain ⟨Part, hP_sub, hP_ne, hP_disj, hP_cov, hP_conn, hP_adj⟩ :=
    grow_grid_to_partition (by wr_omega) hD_conn Cell hCell_sub_D hBlkWallExt_meets_Z hCell_disj hCell_conn hCell_adj
  let Γ := exteriorDrawingToPlaneGraph ED
  have hΓ_adj : Γ.adj = S := exteriorDrawingToPlaneGraph_adj ED
  have hΓ_verts : Γ.verts = Z := exteriorDrawingToPlaneGraph_verts ED
  obtain ⟨bi, bj, hBlock_Bfree⟩ :=
    exists_Bfree_block (Γ := Γ) hq hΓ_verts hD_sub_Z
      (hΓ_adj.symm ▸ hZD_conn)
      (fun v hvB => by
        obtain ⟨hvD, m, hmM, hvm⟩ := (hB_def v).mp hvB
        exact ⟨hvD, m, hMarks_sub_ZD hmM, hΓ_adj.symm ▸ hvm⟩)
      Part hP_sub hP_ne hP_disj hP_cov
      (fun r c u hu v hv => hΓ_adj.symm ▸ hP_conn r c u hu v hv)
      (fun p₁ p₂ hga => hΓ_adj.symm ▸ hP_adj p₁ p₂ hga)
  exact ⟨{
    Z := Z
    hZ := hZ
    h4 := h4
    hZ_comp := hZ_comp
    ED := ED
    Marks := Marks
    hMarks_def := hMarks_def
    hMarks_sub := hMarks_sub
    hΩ_sub_Marks := hΩ_sub_Marks
    hMarks_conn := hMarks_conn
    D := D
    hD_sub := hD_sub
    hD_ne := hD_ne
    hD_conn := hD_conn
    hD_comp := hD_comp
    B := B
    hB_def := hB_def
    hB_sub := hB_sub
    hB_ne := hB_ne
    hB_sep := hB_sep
    hZD_conn := hZD_conn
    Part := Part
    hP_sub := hP_sub
    hP_ne := hP_ne
    hP_disj := hP_disj
    hP_cov := hP_cov
    hP_conn := hP_conn
    hP_adj := hP_adj
    bi := bi
    bj := bj
    hBlock_Bfree := hBlock_Bfree
  }⟩

end MinorDecomp
