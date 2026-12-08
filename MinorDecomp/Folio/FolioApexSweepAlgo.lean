/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.FolioApexOrderAlgo
public import MinorDecomp.Folio.FolioApexFormulaProof
public import MinorDecomp.Dyn.Contract
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Single-Component Suffix-Quotient Clearing Sweep (the apex-or-folio step of Lemma 14.1 & Lemma
11.4)

This file implements and verifies the single-component suffix-quotient sweep of **the apex-or-folio
step of Lemma 14.1** (executing **Lemma 11.4**, `par:suffix-quotient`):

1. **Treewidth preservation lemmas** (`folioApexColoredGraph_tw_delEdge`,
   `folioApexColoredGraph_tw_add_star`, `folioApexColoredGraph_tw_of_edges_in_finset`,
   `folioApexColoredGraph_tw_of_delete_finset`, `folioApexCompRes_tw_of_final_sweep`):
   - During initialization, all edges lie inside `X_loc ∪ {y}` of size `a + 1`, so `tw ≤ a ≤ kDyn`.
   - On a query miss (`folioApexFormula_complete`), `tw(Q - (X_loc ∪ {y})) ≤ W_bnd`, so adding
     `X_loc ∪ {y}` to every bag gives `tw(Q) ≤ W_bnd + a + 1 = kDyn - 1`; exposing `v = expOrd[t]`
     adds only edges incident to `v`, keeping `tw ≤ kDyn`.
   - Deleting an irrelevant vertex `x` only removes edges, keeping `tw ≤ kDyn`.
   - At completion (`t = c - 1`, `U_{c - 1} = {y_seed}`), `tw(Q_{c - 1}) ≤ kDyn` transfers to the
     surviving component subgraph `F_comp = H[alive \ X_loc]`.
2. **Sweep invariant & potentials (`FolioApexCompCtx`, `FolioApexSweepInv`, `folioApexOpPot`,
   `folioApexDegPot`)**:
   - Tracks exact quotient adjacency, `(a + 1)`-coloring (`X_loc` in colors `0 .. a - 1`, marker
     `y = n₀` in color `a`), folio invariance `folioOn H aliveSet X_loc d = folioOn H (range n₀) X_loc d`,
     and treewidth promise `HasTreewidthAtMost (folioApexWidth p a d)`.
3. **Verified parameter-free Word-RAM module `folioApexSweepMod : Module String`**:
   - Exports `"folioApexSweepLoop"` (calling `folioApexSweepInit`, `folioApexSweepDelete`,
     `folioApexSweepExpose` and the `DynMSO2Contract` operations), stopping either on a marker hit
     (`hitY = 1`, certifying `HasApexGridMinorOff Q X_loc p` and `Q.HasTreewidthAtMost kDyn`) or at
     completion (`hitY = 0`, certifying `folioOn` preservation and `tw(F_comp) ≤ kDyn`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.Dyn MinorDecomp.FolioApexOrder MinorDecomp.FolioApexMso

@[expose] public section

namespace FolioApexSweep

/-! ## Section 1: Treewidth preservation lemmas -/

private def treeIsoSameEdges {D D' : TreeDecomp} (hk : D'.k = D.k)
    (he : D'.treeEdges = D.treeEdges) : D'.tree ≃g D.tree where
  toEquiv := finCongr hk
  map_rel_iff' := by
    intro a b
    simp only [TreeDecomp.tree, he, finCongr_apply, Fin.val_cast, ne_eq, Fin.ext_iff]

private lemma isTree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : H.IsTree) : G.IsTree := by
  have : Nonempty W := hH.connected.nonempty
  have : Nonempty V := ⟨e.symm (Classical.arbitrary W)⟩
  refine ⟨⟨fun a b => ?_⟩, fun u c hc => ?_⟩
  · obtain ⟨p⟩ := hH.connected.preconnected (e a) (e b)
    exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply a) (e.symm_apply_apply b)⟩
  · exact hH.isAcyclic (c.map e.toHom) (hc.map e.injective)

private lemma induce_conn_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} {T : Set W} (hST : ∀ x, x ∈ S ↔ e x ∈ T)
    (hT : (H.induce T).Connected) : (G.induce S).Connected := by
  obtain ⟨⟨w0, hw0⟩⟩ := hT.nonempty
  refine { nonempty := ⟨⟨e.symm w0, (hST _).mpr (by simpa using hw0)⟩⟩, preconnected := fun a b => ?_ }
  have ha : e a.1 ∈ T := (hST a.1).mp a.2
  have hb : e b.1 ∈ T := (hST b.1).mp b.2
  obtain ⟨p⟩ := hT.preconnected ⟨e a.1, ha⟩ ⟨e b.1, hb⟩
  let f : H.induce T →g G.induce S :=
    ⟨fun w => ⟨e.symm w.1, (hST _).mpr (by simp [w.2])⟩,
      fun {_ _} hxy => e.symm.map_rel_iff.mpr hxy⟩
  exact ⟨(p.map f).copy (Subtype.ext (e.symm_apply_apply a.1)) (Subtype.ext (e.symm_apply_apply b.1))⟩

/-- Canonical simple `Graph` realizing a `ColoredGraph`. -/
noncomputable def folioApexGraphOfColored {c : ℕ} (G : ColoredGraph c) : Graph where
  n := G.n
  edges := (List.range G.n).flatMap fun a =>
    (List.range G.n).filterMap fun b =>
      if a < b ∧ s(a, b) ∈ G.edges then some (a, b) else none

theorem folioApexGraphOfColored_isValid {c : ℕ} (G : ColoredGraph c) :
    (folioApexGraphOfColored G).IsValid := by
  intro e he
  simp only [folioApexGraphOfColored, List.mem_flatMap, List.mem_filterMap, List.mem_range] at he
  obtain ⟨a, ha, b, hb, h⟩ := he
  split_ifs at h with hc
  simp only [Option.some.injEq] at h; subst h; exact ⟨ha, hb⟩

theorem folioApexGraphOfColored_adj {c : ℕ} (G : ColoredGraph c) :
    (folioApexGraphOfColored G).adj = G.adj := by
  ext u v
  simp only [Graph.adj, ColoredGraph.adj, folioApexGraphOfColored, List.mem_flatMap, List.mem_filterMap,
    List.mem_range]
  constructor
  · rintro ⟨hne, e, ⟨a, ha, b, hb, h⟩, hJ⟩
    split_ifs at h with hc
    simp only [Option.some.injEq] at h; subst h
    refine ⟨hne, ?_⟩
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc.2
    · rw [Sym2.eq_swap]; exact hc.2
  · rintro ⟨hne, hed⟩
    have ⟨_, hlt⟩ := G.edges_valid s(u, v) hed
    have hu : u < G.n := hlt u (by simp)
    have hv : v < G.n := hlt v (by simp)
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    · exact ⟨hne, (u, v), ⟨u, hu, v, hv, by simp [hlt', hed]⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (v, u), ⟨v, hv, u, hu, by simp [hgt', Sym2.eq_swap ▸ hed]⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Passing to any subgraph on the same vertex count preserves `HasTreewidthAtMost k`. -/
theorem folioApexColoredGraph_tw_mono {c k : ℕ} {G G' : ColoredGraph c}
    (h : G.HasTreewidthAtMost k) (hn' : G'.n = G.n) (hsub : G'.edges ⊆ G.edges) :
    G'.HasTreewidthAtMost k := by
  obtain ⟨G₀, D, hn, hadj, hD, hw⟩ := h
  refine ⟨folioApexGraphOfColored G', D, rfl, folioApexGraphOfColored_adj _, ?_, hw⟩
  refine ⟨hD.1, hD.2.1, hD.2.2.1, fun h0 => hD.2.2.2.1 (by simpa [folioApexGraphOfColored, hn', hn] using h0),
    fun t x hx => by have := hD.2.2.2.2.1 t x hx; simpa [folioApexGraphOfColored, hn', hn] using this,
    fun x hx => hD.2.2.2.2.2.1 x (by simpa [folioApexGraphOfColored, hn', hn] using hx), ?_,
    fun x hx => hD.2.2.2.2.2.2.2 x (by simpa [folioApexGraphOfColored, hn', hn] using hx)⟩
  intro e he
  have hne : e.1 ≠ e.2 := by
    simp only [folioApexGraphOfColored, List.mem_flatMap, List.mem_filterMap, List.mem_range] at he
    obtain ⟨a, _, b, _, h⟩ := he; split_ifs at h with hc; simp at h; subst h; wr_omega
  have hG'_adj : G'.adj.Adj e.1 e.2 := by
    rw [← folioApexGraphOfColored_adj]; exact ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
  have hG_adj : G₀.adj.Adj e.1 e.2 := by
    rw [hadj]; exact ⟨hG'_adj.1, hsub hG'_adj.2⟩
  obtain ⟨_, e', he', hJ⟩ := hG_adj
  obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e' he'
  rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨t, h1 ▸ ht1, h2 ▸ ht2⟩
  · exact ⟨t, h2 ▸ ht2, h1 ▸ ht1⟩

/-- Deleting an edge preserves `HasTreewidthAtMost k`. -/
theorem folioApexColoredGraph_tw_delEdge {c k : ℕ} {G : ColoredGraph c} (h : G.HasTreewidthAtMost k)
    (u v : ℕ) : (G.delEdge u v).HasTreewidthAtMost k :=
  folioApexColoredGraph_tw_mono h rfl fun _ he => (Finset.mem_erase.mp he).2

/-- Insert vertex `v` into every bag of a tree decomposition `D`. -/
def folioApexAddVertexAll (D : TreeDecomp) (v : ℕ) : TreeDecomp where
  bags := D.bags.map fun b => v :: b
  treeEdges := D.treeEdges

theorem folioApexAddVertexAll_width {D : TreeDecomp} {k : ℕ} (v : ℕ)
    (hw : D.WidthAtMost k) : (folioApexAddVertexAll D v).WidthAtMost (k + 1) := by
  intro t
  have hk : (folioApexAddVertexAll D v).k = D.k := by simp [folioApexAddVertexAll, TreeDecomp.k]
  have ht : t.1 < D.bags.length := by have := t.2; simp [folioApexAddVertexAll, TreeDecomp.k] at this; exact this
  have hbag : (folioApexAddVertexAll D v).bag t.1 = insert v (D.bag t.1) := by
    unfold TreeDecomp.bag folioApexAddVertexAll
    rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map, List.getD_eq_getElem _ _ ht,
      List.toFinset_cons]
  rw [hbag]
  have hcard : (D.bag t.1).card ≤ k + 1 := hw ⟨t.1, by rw [← hk]; exact t.2⟩
  exact (Finset.card_insert_le v (D.bag t.1)).trans (by wr_omega)

/-- Adding any subset of edges incident to a single vertex `v` increases `HasTreewidthAtMost` by at
most `1`. -/
theorem folioApexColoredGraph_tw_add_star {c k : ℕ} {s s' : ColoredGraph c} {v : ℕ}
    (hs : s.HasTreewidthAtMost k) (hn : s'.n = s.n) (hv : v < s.n)
    (hsub : ∀ ed ∈ s'.edges, v ∈ ed ∨ ed ∈ s.edges) :
    s'.HasTreewidthAtMost (k + 1) := by
  obtain ⟨G₀, D, hn₀, hadj₀, hD, hw⟩ := hs
  have hk : (folioApexAddVertexAll D v).k = D.k := by simp [folioApexAddVertexAll, TreeDecomp.k]
  have hbag : ∀ i < D.k, (folioApexAddVertexAll D v).bag i = insert v (D.bag i) := fun i hi => by
    have hi' : i < D.bags.length := hi
    unfold TreeDecomp.bag folioApexAddVertexAll
    rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_map, List.getD_eq_getElem _ _ hi',
      List.toFinset_cons]
  let iso : (folioApexAddVertexAll D v).tree ≃g D.tree := treeIsoSameEdges hk rfl
  refine ⟨folioApexGraphOfColored s', folioApexAddVertexAll D v, rfl, folioApexGraphOfColored_adj _, ?_,
    folioApexAddVertexAll_width v hw⟩
  refine ⟨fun e he => by simpa [hk] using hD.1 e he, hD.2.1, isTree_of_iso iso hD.2.2.1,
    fun h0 => by rw [hk]; exact hD.2.2.2.1 (by simp [folioApexGraphOfColored] at h0; wr_omega), ?_, ?_, ?_, ?_⟩
  · intro t u hu
    have ht : t.1 < D.k := by rw [← hk]; exact t.2
    rw [hbag t.1 ht, Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · simp [folioApexGraphOfColored]; wr_omega
    · have := hD.2.2.2.2.1 ⟨t.1, ht⟩ u hu; simp [folioApexGraphOfColored]; wr_omega
  · intro u hu
    obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 u (by simp [folioApexGraphOfColored] at hu; wr_omega)
    exact ⟨⟨t.1, by rw [hk]; exact t.2⟩, by rw [hbag t.1 t.2]; exact Finset.mem_insert_of_mem ht⟩
  · intro e he
    simp only [folioApexGraphOfColored, List.mem_flatMap, List.mem_filterMap, List.mem_range] at he
    obtain ⟨a, ha, b, hb, h⟩ := he
    split_ifs at h with hc
    simp only [Option.some.injEq] at h; subst h
    rcases hsub s(a, b) hc.2 with hvmem | hsmem
    · simp only [Sym2.mem_iff] at hvmem
      rcases hvmem with rfl | rfl
      · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 b (by wr_omega)
        exact ⟨⟨t.1, by rw [hk]; exact t.2⟩, by rw [hbag t.1 t.2]; exact Finset.mem_insert_self ..,
          by rw [hbag t.1 t.2]; exact Finset.mem_insert_of_mem ht⟩
      · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 a (by wr_omega)
        exact ⟨⟨t.1, by rw [hk]; exact t.2⟩, by rw [hbag t.1 t.2]; exact Finset.mem_insert_of_mem ht,
          by rw [hbag t.1 t.2]; exact Finset.mem_insert_self ..⟩
    · have hadj : G₀.adj.Adj a b := by rw [hadj₀]; exact ⟨by wr_omega, hsmem⟩
      obtain ⟨_, e', he', hJ⟩ := hadj
      obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e' he'
      refine ⟨⟨t.1, by rw [hk]; exact t.2⟩, ?_, ?_⟩
      · rw [hbag t.1 t.2]
        rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Finset.mem_insert_of_mem (h1 ▸ ht1)
        · exact Finset.mem_insert_of_mem (h2 ▸ ht2)
      · rw [hbag t.1 t.2]
        rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Finset.mem_insert_of_mem (h2 ▸ ht2)
        · exact Finset.mem_insert_of_mem (h1 ▸ ht1)
  · intro u hu
    by_cases huv : u = v
    · subst huv
      have htree' : (folioApexAddVertexAll D u).tree.IsTree := isTree_of_iso iso hD.2.2.1
      obtain ⟨t0⟩ := htree'.connected.nonempty
      refine { nonempty := ⟨⟨t0, by
                  change u ∈ (folioApexAddVertexAll D u).bag t0.1
                  rw [hbag t0.1 (by rw [← hk]; exact t0.2)]; exact Finset.mem_insert_self ..⟩⟩,
               preconnected := fun a b => ?_ }
      obtain ⟨p⟩ := htree'.connected.preconnected a.1 b.1
      let f : (folioApexAddVertexAll D u).tree →g
          (folioApexAddVertexAll D u).tree.induce {t : Fin (folioApexAddVertexAll D u).k | u ∈ (folioApexAddVertexAll D u).bag t.1} :=
        ⟨fun t => ⟨t, by
            change u ∈ (folioApexAddVertexAll D u).bag t.1
            rw [hbag t.1 (by rw [← hk]; exact t.2)]; exact Finset.mem_insert_self ..⟩,
          fun h => h⟩
      exact ⟨(p.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
    · refine induce_conn_of_iso iso (T := {t : Fin D.k | u ∈ D.bag t.1}) (fun t => ?_)
        (hD.2.2.2.2.2.2.2 u (by simp [folioApexGraphOfColored] at hu; wr_omega))
      change u ∈ (folioApexAddVertexAll D v).bag t.1 ↔ u ∈ D.bag t.1
      rw [hbag t.1 (by rw [← hk]; exact t.2), Finset.mem_insert]
      exact ⟨fun h => h.resolve_left huv, Or.inr⟩

/-- A star tree on `m + 1` nodes centered at `0` is a tree. -/
private lemma starTreeDecomp_isTree (bags : List (List ℕ)) (m : ℕ) (hlen : bags.length = m + 1) :
    let D : TreeDecomp := ⟨bags, (List.range m).map fun i => (0, i + 1)⟩
    (D.treeEdges.map fun e => s(e.1, e.2)).Nodup ∧ D.tree.IsTree := by
  intro D
  have hDk : D.k = m + 1 := hlen
  have htree_adj : ∀ a b : Fin D.k, D.tree.Adj a b ↔
      (a.1 = 0 ∧ b.1 ≠ 0) ∨ (b.1 = 0 ∧ a.1 ≠ 0) := by
    intro a b
    simp only [TreeDecomp.tree, D, Joins, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨_, e, ⟨i, _, rfl⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · left; exact ⟨h1.symm, by dsimp at h2; wr_omega⟩
      · right; exact ⟨h1.symm, by dsimp at h2; wr_omega⟩
    · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · refine ⟨fun h => hb (by rw [← h, ha]), (0, b.1), ⟨b.1 - 1, by wr_omega, by ext <;> simp; wr_omega⟩,
          Or.inl ⟨ha.symm, rfl⟩⟩
      · refine ⟨fun h => ha (by rw [h, hb]), (0, a.1), ⟨a.1 - 1, by wr_omega, by ext <;> simp; wr_omega⟩,
          Or.inr ⟨hb.symm, rfl⟩⟩
  have hnd : (D.treeEdges.map fun e => s(e.1, e.2)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [D, List.getElem_map, List.getElem_range] at hij
    rcases Sym2.eq_iff.mp hij with ⟨_, h⟩ | ⟨h, _⟩
    · exact Fin.ext (by wr_omega)
    · wr_omega
  refine ⟨hnd, ?_⟩
  have : Nonempty (Fin D.k) := ⟨⟨0, by wr_omega⟩⟩
  refine ⟨⟨fun a b => ?_⟩, ?_⟩
  · let z : Fin D.k := ⟨0, by wr_omega⟩
    have hreach : ∀ x : Fin D.k, D.tree.Reachable z x := fun x => by
      by_cases hx : x.1 = 0
      · have : z = x := Fin.ext hx.symm; rw [this]
      · exact SimpleGraph.Adj.reachable ((htree_adj z x).mpr (Or.inl ⟨rfl, hx⟩))
    exact (hreach a).symm.trans (hreach b)
  · intro u c hc
    have hlen_c : 3 ≤ c.length := hc.three_le_length
    have hsup := hc.support_nodup
    cases c with
    | nil => simp at hlen_c
    | cons h1 w1 =>
      rename_i v1
      cases w1 with
      | nil => simp at hlen_c
      | cons h2 w2 =>
        rename_i v2
        cases w2 with
        | nil => simp at hlen_c
        | cons h3 w3 =>
          rename_i v3
          have h1' := (htree_adj u v1).mp h1
          have h2' := (htree_adj v1 v2).mp h2
          have h3' := (htree_adj v2 v3).mp h3
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hsup
          rcases h1' with ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩
          · have hv2 : v2.1 = 0 := by rcases h2' with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h h1b; exact h
            have hv2_eq : v2 = u := Fin.ext (hv2.trans h1a.symm)
            cases w3 with
            | nil =>
              rcases h3' with ⟨_, hne⟩ | ⟨_, hne⟩
              · exact hne h1a
              · exact hne hv2
            | cons h4 w4 =>
              exact hsup.2.1 (by simp [hv2_eq])
          · have hv2 : v2.1 ≠ 0 := by rcases h2' with ⟨_, h⟩ | ⟨_, h⟩; exact h; exact absurd h1b h
            have hv3 : v3.1 = 0 := by rcases h3' with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hv2; exact h
            have hv3_eq : v3 = v1 := Fin.ext (hv3.trans h1b.symm)
            exact hsup.1 (Or.inr (by rw [← hv3_eq]; exact SimpleGraph.Walk.start_mem_support w3))

/-- Any colored graph on `n > 0` vertices whose edges all have both endpoints in a finset
`S ⊆ Finset.range n` with `S.card ≤ k + 1` has `HasTreewidthAtMost k` (used for every
intermediate state during `folioApexSweepInit`, where `S = X_loc ∪ {n₀}`). -/
theorem folioApexColoredGraph_tw_of_edges_in_finset {c k : ℕ} {G : ColoredGraph c} {S : Finset ℕ}
    (hn : 0 < G.n) (hS_sub : S ⊆ Finset.range G.n) (hS_card : S.card ≤ k + 1)
    (hE : ∀ ed ∈ G.edges, ∀ v ∈ ed, v ∈ S) :
    G.HasTreewidthAtMost k := by
  let bags : List (List ℕ) := S.toList :: (List.range G.n).map fun v => [v]
  let D : TreeDecomp := ⟨bags, (List.range G.n).map fun i => (0, i + 1)⟩
  have hDk : D.k = G.n + 1 := by simp [D, bags, TreeDecomp.k]
  have hbag0 : D.bag 0 = S := by
    unfold TreeDecomp.bag; simp [D, bags]
  have hbagS : ∀ v (hv : v < G.n), D.bag (v + 1) = {v} := fun v hv => by
    unfold TreeDecomp.bag; dsimp only [D, bags]
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_cons_succ, List.getElem_map,
      List.getElem_range]
    simp
  obtain ⟨hnd, htree⟩ := starTreeDecomp_isTree bags G.n (by simp [bags])
  have htree_adj0 : ∀ v (hv : v < G.n),
      D.tree.Adj ⟨0, by wr_omega⟩ ⟨v + 1, by wr_omega⟩ := fun v hv => by
    refine ⟨by intro h; simp [Fin.ext_iff] at h, (0, v + 1), ?_, Or.inl ⟨rfl, rfl⟩⟩
    exact List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩
  refine ⟨folioApexGraphOfColored G, D, rfl, folioApexGraphOfColored_adj G, ?_, ?_⟩
  · refine ⟨fun e he => ?_, hnd, htree, fun h0 => by simp [folioApexGraphOfColored] at h0; wr_omega,
      ?_, ?_, ?_, ?_⟩
    · simp only [D, List.mem_map, List.mem_range] at he
      obtain ⟨i, hi, rfl⟩ := he; wr_omega
    · intro t u hu
      rcases t with ⟨t, ht⟩
      cases t with
      | zero => rw [hbag0] at hu; exact Finset.mem_range.mp (hS_sub hu)
      | succ v =>
        have hv : v < G.n := by wr_omega
        rw [hbagS v hv, Finset.mem_singleton] at hu; subst hu; exact hv
    · intro u hu
      have hu' : u < G.n := by simpa [folioApexGraphOfColored] using hu
      exact ⟨⟨u + 1, by wr_omega⟩, by change u ∈ D.bag (u + 1); rw [hbagS u hu']; exact Finset.mem_singleton_self u⟩
    · intro e he
      simp only [folioApexGraphOfColored, List.mem_flatMap, List.mem_filterMap, List.mem_range] at he
      obtain ⟨a, _, b, _, h⟩ := he
      split_ifs at h with hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨⟨0, by wr_omega⟩, by rw [hbag0]; exact hE s(a, b) hc.2 a (by simp),
        by rw [hbag0]; exact hE s(a, b) hc.2 b (by simp)⟩
    · intro u hu
      have hu' : u < G.n := by simpa [folioApexGraphOfColored] using hu
      refine { nonempty := ⟨⟨⟨u + 1, by wr_omega⟩, by change u ∈ D.bag (u + 1); rw [hbagS u hu']; exact Finset.mem_singleton_self u⟩⟩,
               preconnected := fun a b => ?_ }
      have hmem : ∀ t : Fin D.k, u ∈ D.bag t.1 → t.1 = 0 ∨ t.1 = u + 1 := fun t ht => by
        rcases t with ⟨t, hlt⟩
        cases t with
        | zero => left; rfl
        | succ v =>
          have hv : v < G.n := by rw [hDk] at hlt; wr_omega
          change u ∈ D.bag (v + 1) at ht
          rw [hbagS v hv, Finset.mem_singleton] at ht; right; dsimp; wr_omega
      have hreach_u : ∀ x : {t : Fin D.k | u ∈ D.bag t.1},
          (D.tree.induce {t : Fin D.k | u ∈ D.bag t.1}).Reachable x ⟨⟨u + 1, by wr_omega⟩,
            by change u ∈ D.bag (u + 1); rw [hbagS u hu']; exact Finset.mem_singleton_self u⟩ := fun x => by
        rcases hmem x.1 x.2 with h0 | hu1
        · have hx0 : x.1 = ⟨0, by wr_omega⟩ := Fin.ext h0
          have hadj : (D.tree.induce {t : Fin D.k | u ∈ D.bag t.1}).Adj x
              ⟨⟨u + 1, by wr_omega⟩, by change u ∈ D.bag (u + 1); rw [hbagS u hu']; exact Finset.mem_singleton_self u⟩ := by
            change D.tree.Adj x.1 ⟨u + 1, by wr_omega⟩
            rw [hx0]; exact htree_adj0 u hu'
          exact hadj.reachable
        · have hx1 : x = ⟨⟨u + 1, by wr_omega⟩, by change u ∈ D.bag (u + 1); rw [hbagS u hu']; exact Finset.mem_singleton_self u⟩ :=
            Subtype.ext (Fin.ext hu1)
          rw [hx1]
      exact (hreach_u a).trans (hreach_u b).symm
  · intro t
    rcases t with ⟨t, ht⟩
    cases t with
    | zero => rw [hbag0]; exact hS_card
    | succ v =>
      have hv : v < G.n := by wr_omega
      rw [hbagS v hv, Finset.card_singleton]; wr_omega

/-- Adding a finset `S` of vertices back into a tree decomposition of `Q - S` of width `≤ W`
produces a tree decomposition of `Q` of width `≤ W + S.card`. -/
theorem folioApexColoredGraph_tw_of_delete_finset {c W : ℕ} {s : ColoredGraph c} {S : Finset ℕ}
    (hn : 0 < s.n) (hS_sub : S ⊆ Finset.range s.n)
    (hD : ∃ D : TreeDecomp,
      D.IsTreeDecomposition (inducedSubgraph (folioApexGraphOfColored s) (Finset.range s.n \ S)) ∧
      D.WidthAtMost W) :
    s.HasTreewidthAtMost (W + S.card) := by
  let Q := folioApexGraphOfColored s
  let R := Finset.range s.n \ S
  by_cases hR : R = ∅
  · have hsub : Finset.range s.n ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hR
    refine folioApexColoredGraph_tw_of_edges_in_finset hn hS_sub (by wr_omega) fun ed hed v hv => ?_
    exact hsub (Finset.mem_range.mpr ((s.edges_valid ed hed).2 v hv))
  · obtain ⟨D, hDT, hDw⟩ := hD
    let origV := inducedOrigV Q R
    have hQn : Q.n = s.n := rfl
    have hRn : (inducedSubgraph Q R).n = origV.length := rfl
    have hR_pos : 0 < origV.length := by
      obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hR
      have hv0_lt : v0 < Q.n := Finset.mem_range.mp (Finset.mem_sdiff.mp hv0).1
      have hmem : v0 ∈ origV := mem_subOrigV_iff.mpr ⟨hv0_lt, by simp [hv0]⟩
      exact List.length_pos_of_mem hmem
    let mapBag (b : List ℕ) : List ℕ := S.toList ++ b.map fun i => origV.getD i 0
    let D' : TreeDecomp := ⟨D.bags.map mapBag, D.treeEdges⟩
    have hk : D'.k = D.k := by simp [D', TreeDecomp.k]
    have hbag : ∀ i < D.k, D'.bag i = S ∪ (D.bag i).image (fun j => origV.getD j 0) := fun i hi => by
      have hi' : i < D.bags.length := hi
      unfold TreeDecomp.bag; dsimp only [D']
      rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_map, List.getD_eq_getElem _ _ hi']
      ext x; simp [mapBag]
    let iso : D'.tree ≃g D.tree := treeIsoSameEdges hk rfl
    refine ⟨Q, D', rfl, folioApexGraphOfColored_adj s, ?_, ?_⟩
    · refine ⟨fun e he => by simpa [hk] using hDT.1 e he, hDT.2.1, isTree_of_iso iso hDT.2.2.1,
        fun h0 => by exfalso; wr_omega, ?_, ?_, ?_, ?_⟩
      · intro t u hu
        have ht : t.1 < D.k := by rw [← hk]; exact t.2
        rw [hbag t.1 ht, Finset.mem_union] at hu
        rcases hu with huS | huI
        · exact Finset.mem_range.mp (hS_sub huS)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huI
          have hj_lt : j < origV.length := hDT.2.2.2.2.1 ⟨t.1, ht⟩ j hj
          exact (subOrigV_getD_lt_and_pred hj_lt).1
      · intro u hu
        by_cases huS : u ∈ S
        · obtain ⟨t0⟩ := hDT.2.2.1.connected.nonempty
          exact ⟨⟨t0.1, by rw [hk]; exact t0.2⟩, by rw [hbag t0.1 t0.2]; exact Finset.mem_union_left _ huS⟩
        · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu, huS⟩
          have hid_lt : subNewId (fun v => decide (v ∈ R)) u < origV.length :=
            subNewId_lt hu (by simp [huR])
          obtain ⟨t, ht⟩ := hDT.2.2.2.2.2.1 _ hid_lt
          refine ⟨⟨t.1, by rw [hk]; exact t.2⟩, ?_⟩
          rw [hbag t.1 t.2]
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, ht, ?_⟩)
          exact subOrigV_getD_subNewId hu (by simp [huR])
      · intro e he
        have hev := folioApexGraphOfColored_isValid s e he
        by_cases h1 : e.1 ∈ S
        · by_cases h2 : e.2 ∈ S
          · obtain ⟨t0⟩ := hDT.2.2.1.connected.nonempty
            exact ⟨⟨t0.1, by rw [hk]; exact t0.2⟩,
              by rw [hbag t0.1 t0.2]; exact Finset.mem_union_left _ h1,
              by rw [hbag t0.1 t0.2]; exact Finset.mem_union_left _ h2⟩
          · have h2R : e.2 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hev.2, h2⟩
            have hid2 : subNewId (fun v => decide (v ∈ R)) e.2 < origV.length :=
              subNewId_lt hev.2 (by simp [h2R])
            obtain ⟨t, ht⟩ := hDT.2.2.2.2.2.1 _ hid2
            exact ⟨⟨t.1, by rw [hk]; exact t.2⟩,
              by rw [hbag t.1 t.2]; exact Finset.mem_union_left _ h1,
              by rw [hbag t.1 t.2]; exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨_, ht, subOrigV_getD_subNewId hev.2 (by simp [h2R])⟩)⟩
        · by_cases h2 : e.2 ∈ S
          · have h1R : e.1 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hev.1, h1⟩
            have hid1 : subNewId (fun v => decide (v ∈ R)) e.1 < origV.length :=
              subNewId_lt hev.1 (by simp [h1R])
            obtain ⟨t, ht⟩ := hDT.2.2.2.2.2.1 _ hid1
            exact ⟨⟨t.1, by rw [hk]; exact t.2⟩,
              by rw [hbag t.1 t.2]; exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨_, ht, subOrigV_getD_subNewId hev.1 (by simp [h1R])⟩),
              by rw [hbag t.1 t.2]; exact Finset.mem_union_left _ h2⟩
          · have h1R : e.1 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hev.1, h1⟩
            have h2R : e.2 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hev.2, h2⟩
            obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
            have hj_mem : j ∈ subOrigE Q (fun ed => decide (ed.1 ∈ R ∧ ed.2 ∈ R)) := by
              rw [mem_subOrigE_iff]; refine ⟨hj, ?_⟩
              rw [List.getD_eq_getElem _ _ hj, hje]; simp [h1R, h2R]
            have he'_mem : (subNewId (fun v => decide (v ∈ R)) e.1,
                subNewId (fun v => decide (v ∈ R)) e.2) ∈ (inducedSubgraph Q R).edges := by
              refine List.mem_map.mpr ⟨j, hj_mem, ?_⟩
              rw [List.getD_eq_getElem _ _ hj, hje]
            obtain ⟨t, ht1, ht2⟩ := hDT.2.2.2.2.2.2.1 _ he'_mem
            exact ⟨⟨t.1, by rw [hk]; exact t.2⟩,
              by rw [hbag t.1 t.2]; exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨_, ht1, subOrigV_getD_subNewId hev.1 (by simp [h1R])⟩),
              by rw [hbag t.1 t.2]; exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨_, ht2, subOrigV_getD_subNewId hev.2 (by simp [h2R])⟩)⟩
      · intro u hu
        by_cases huS : u ∈ S
        · have htree' : D'.tree.IsTree := isTree_of_iso iso hDT.2.2.1
          obtain ⟨t0⟩ := htree'.connected.nonempty
          refine { nonempty := ⟨⟨t0, by
                      change u ∈ D'.bag t0.1
                      rw [hbag t0.1 (by rw [← hk]; exact t0.2)]; exact Finset.mem_union_left _ huS⟩⟩,
                   preconnected := fun a b => ?_ }
          obtain ⟨p⟩ := htree'.connected.preconnected a.1 b.1
          let f : D'.tree →g D'.tree.induce {t : Fin D'.k | u ∈ D'.bag t.1} :=
            ⟨fun t => ⟨t, by
                change u ∈ D'.bag t.1
                rw [hbag t.1 (by rw [← hk]; exact t.2)]; exact Finset.mem_union_left _ huS⟩,
              fun h => h⟩
          exact ⟨(p.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
        · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu, huS⟩
          let j := subNewId (fun v => decide (v ∈ R)) u
          have hj_lt : j < origV.length := subNewId_lt hu (by simp [huR])
          refine induce_conn_of_iso iso (T := {t : Fin D.k | j ∈ D.bag t.1}) (fun t => ?_)
            (hDT.2.2.2.2.2.2.2 j hj_lt)
          have ht : t.1 < D.k := by rw [← hk]; exact t.2
          change u ∈ D'.bag t.1 ↔ j ∈ D.bag t.1
          rw [hbag t.1 ht, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (hS | ⟨j', hj', heq⟩)
            · exact absurd hS huS
            · have hj'_lt : j' < origV.length := hDT.2.2.2.2.1 ⟨t.1, ht⟩ j' hj'
              have hsub_id : subNewId (fun v => decide (v ∈ R)) (origV.getD j' 0) = j' :=
                subNewId_subOrigV_getD hj'_lt
              rw [heq] at hsub_id
              change j = j' at hsub_id
              rwa [hsub_id]
          · intro hj
            exact Or.inr ⟨j, hj, subOrigV_getD_subNewId hu (by simp [huR])⟩
    · intro t
      have ht : t.1 < D.k := by rw [← hk]; exact t.2
      rw [hbag t.1 ht]
      calc (S ∪ (D.bag t.1).image (fun j => origV.getD j 0)).card
          ≤ S.card + ((D.bag t.1).image (fun j => origV.getD j 0)).card := Finset.card_union_le _ _
        _ ≤ S.card + (D.bag t.1).card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ S.card + (W + 1) := Nat.add_le_add_left (hDw ⟨t.1, ht⟩) _
        _ = (W + S.card) + 1 := by wr_omega

/-- At completion of the single-component sweep (`t = c - 1`, `U_{c-1} = {y_seed}`), any
treewidth-`≤ k` bound on the final suffix quotient transfers to any simple graph `F_comp`
representing `H[U_comp]` (via strictly-increasing/injective `compOrigV` onto `U_comp ⊆ range H.n`
with `y_seed ∈ U_comp`). -/
theorem folioApexCompRes_tw_of_final_sweep {c k : ℕ} {H F_comp : Graph} {s : ColoredGraph c}
    {U_comp : Finset ℕ} {y_seed : ℕ} {compOrigV : List ℕ}
    (_hH : H.IsValid) (hF_val : F_comp.IsValid)
    (hy_mem : y_seed ∈ U_comp) (hU_sub : U_comp ⊆ Finset.range H.n)
    (hOrig_len : compOrigV.length = F_comp.n) (hOrig_nd : compOrigV.Nodup)
    (hOrig_set : ∀ u, u ∈ U_comp ↔ u ∈ compOrigV)
    (hF_adj : ∀ i < F_comp.n, ∀ j < F_comp.n,
      F_comp.adj.Adj i j ↔ H.adj.Adj (compOrigV.getD i 0) (compOrigV.getD j 0))
    (hs_n : s.n = H.n + 1)
    (hs_adj : ∀ u ∈ U_comp, ∀ v ∈ U_comp,
      H.adj.Adj u v →
        s.adj.Adj (if u = y_seed then H.n else u) (if v = y_seed then H.n else v))
    (hs_tw : s.HasTreewidthAtMost k) :
    ∃ D : TreeDecomp, D.IsTreeDecomposition F_comp ∧ D.WidthAtMost k := by
  classical
  obtain ⟨G₀, D, hG₀n, hG₀adj, hD, hDw⟩ := hs_tw
  let back : ℕ → Option ℕ := fun x =>
    let x' := if x = H.n then y_seed else if x = y_seed then H.n else x
    if h : x' ∈ compOrigV then some (compOrigV.idxOf x') else none
  have hback_of_i : ∀ i (hi : i < F_comp.n),
      let u := compOrigV.getD i 0
      back (if u = y_seed then H.n else u) = some i := fun i hi => by
    intro u
    have hu_mem : u ∈ compOrigV := by
      dsimp only [u]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega)
    have hu_lt : u < H.n := Finset.mem_range.mp (hU_sub ((hOrig_set u).mpr hu_mem))
    have hidx : compOrigV.idxOf u = i := by
      dsimp only [u]; rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.Nodup.idxOf_getElem hOrig_nd i (by wr_omega)
    by_cases huy : u = y_seed
    · have hy_mem' : y_seed ∈ compOrigV := huy ▸ hu_mem
      have hidx' : compOrigV.idxOf y_seed = i := huy ▸ hidx
      simp only [back, huy, ↓reduceIte, hy_mem', ↓reduceDIte, hidx']
    · simp only [back, huy, ↓reduceIte, show u ≠ H.n by wr_omega, hu_mem, ↓reduceDIte, hidx]
  have hback_inj : ∀ x i, back x = some i →
      i < F_comp.n ∧ x = (if compOrigV.getD i 0 = y_seed then H.n else compOrigV.getD i 0) := by
    intro x i hbx
    simp only [back] at hbx
    by_cases h1 : x = H.n
    · subst h1; simp only [↓reduceIte] at hbx
      by_cases h2 : y_seed ∈ compOrigV
      · simp only [h2, ↓reduceDIte, Option.some.injEq] at hbx; subst hbx
        have hlt : compOrigV.idxOf y_seed < F_comp.n := by
          rw [← hOrig_len]; exact List.idxOf_lt_length_of_mem h2
        have hget : compOrigV.getD (compOrigV.idxOf y_seed) 0 = y_seed := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_idxOf (by wr_omega)
        exact ⟨hlt, by rw [hget]; simp⟩
      · simp [h2] at hbx
    · simp only [h1, ↓reduceIte] at hbx
      by_cases h2 : x = y_seed
      · subst h2; simp only [↓reduceIte] at hbx
        by_cases h3 : H.n ∈ compOrigV
        · have := Finset.mem_range.mp (hU_sub ((hOrig_set H.n).mpr h3)); wr_omega
        · simp [h3] at hbx
      · simp only [h2, ↓reduceIte] at hbx
        by_cases h3 : x ∈ compOrigV
        · simp only [h3, ↓reduceDIte, Option.some.injEq] at hbx; subst hbx
          have hlt : compOrigV.idxOf x < F_comp.n := by
            rw [← hOrig_len]; exact List.idxOf_lt_length_of_mem h3
          have hget : compOrigV.getD (compOrigV.idxOf x) 0 = x := by
            rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_idxOf (by wr_omega)
          exact ⟨hlt, by rw [hget]; simp [h2]⟩
        · simp [h3] at hbx
  let mapBag (b : List ℕ) : List ℕ := b.filterMap back
  let D' : TreeDecomp := ⟨D.bags.map mapBag, D.treeEdges⟩
  have hk : D'.k = D.k := by simp [D', TreeDecomp.k]
  have hbag_iff : ∀ t < D.k, ∀ i, i ∈ D'.bag t ↔
      i < F_comp.n ∧ (if compOrigV.getD i 0 = y_seed then H.n else compOrigV.getD i 0) ∈ D.bag t := by
    intro t ht i
    have ht' : t < D.bags.length := ht
    unfold TreeDecomp.bag; dsimp only [D']
    rw [List.getD_eq_getElem _ _ (by simp [ht']), List.getElem_map, List.getD_eq_getElem _ _ ht']
    simp only [mapBag, List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨x, hx, hbx⟩
      obtain ⟨hlt, rfl⟩ := hback_inj x i hbx
      exact ⟨hlt, hx⟩
    · rintro ⟨hlt, hmem⟩
      exact ⟨_, hmem, hback_of_i i hlt⟩
  let iso : D'.tree ≃g D.tree := treeIsoSameEdges hk rfl
  have hFn_pos : 0 < F_comp.n := by
    have : y_seed ∈ compOrigV := (hOrig_set y_seed).mp hy_mem
    have := List.length_pos_of_mem this; wr_omega
  refine ⟨D', ⟨fun e he => by simpa [hk] using hD.1 e he, hD.2.1, isTree_of_iso iso hD.2.2.1,
    fun h0 => by exfalso; wr_omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t i hi
    exact ((hbag_iff t.1 (by rw [← hk]; exact t.2) i).mp hi).1
  · intro i hi
    have hu_mem : compOrigV.getD i 0 ∈ U_comp :=
      (hOrig_set _).mpr (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega))
    have hq_lt : (if compOrigV.getD i 0 = y_seed then H.n else compOrigV.getD i 0) < G₀.n := by
      have := Finset.mem_range.mp (hU_sub hu_mem); split_ifs <;> wr_omega
    obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 _ hq_lt
    exact ⟨⟨t.1, by rw [hk]; exact t.2⟩, (hbag_iff t.1 t.2 i).mpr ⟨hi, ht⟩⟩
  · intro e he
    have hev := hF_val e he
    by_cases heq : e.1 = e.2
    · have hu_mem : compOrigV.getD e.1 0 ∈ U_comp :=
        (hOrig_set _).mpr (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega))
      have hq_lt : (if compOrigV.getD e.1 0 = y_seed then H.n else compOrigV.getD e.1 0) < G₀.n := by
        have := Finset.mem_range.mp (hU_sub hu_mem); split_ifs <;> wr_omega
      obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 _ hq_lt
      exact ⟨⟨t.1, by rw [hk]; exact t.2⟩, (hbag_iff t.1 t.2 e.1).mpr ⟨hev.1, ht⟩,
        heq ▸ (hbag_iff t.1 t.2 e.1).mpr ⟨hev.1, ht⟩⟩
    · have hFadj : F_comp.adj.Adj e.1 e.2 := ⟨heq, e, he, Or.inl ⟨rfl, rfl⟩⟩
      have hHadj := (hF_adj e.1 hev.1 e.2 hev.2).mp hFadj
      have hu1 : compOrigV.getD e.1 0 ∈ U_comp :=
        (hOrig_set _).mpr (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega))
      have hu2 : compOrigV.getD e.2 0 ∈ U_comp :=
        (hOrig_set _).mpr (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega))
      have hG0adj : G₀.adj.Adj (if compOrigV.getD e.1 0 = y_seed then H.n else compOrigV.getD e.1 0)
          (if compOrigV.getD e.2 0 = y_seed then H.n else compOrigV.getD e.2 0) := by
        rw [hG₀adj]; exact hs_adj _ hu1 _ hu2 hHadj
      obtain ⟨_, e', he', hJ⟩ := hG0adj
      obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e' he'
      refine ⟨⟨t.1, by rw [hk]; exact t.2⟩, (hbag_iff t.1 t.2 e.1).mpr ⟨hev.1, ?_⟩,
        (hbag_iff t.1 t.2 e.2).mpr ⟨hev.2, ?_⟩⟩
      · rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ ht1; exact h2 ▸ ht2
      · rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ ht2; exact h1 ▸ ht1
  · intro i hi
    have hu_mem : compOrigV.getD i 0 ∈ U_comp :=
      (hOrig_set _).mpr (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega))
    have hq_lt : (if compOrigV.getD i 0 = y_seed then H.n else compOrigV.getD i 0) < G₀.n := by
      have := Finset.mem_range.mp (hU_sub hu_mem); split_ifs <;> wr_omega
    refine induce_conn_of_iso iso
      (T := {t : Fin D.k | (if compOrigV.getD i 0 = y_seed then H.n else compOrigV.getD i 0) ∈ D.bag t.1})
      (fun t => ?_) (hD.2.2.2.2.2.2.2 _ hq_lt)
    change i ∈ D'.bag t.1 ↔ _
    rw [hbag_iff t.1 (by rw [← hk]; exact t.2) i]
    exact ⟨And.right, fun h => ⟨hi, h⟩⟩
  · intro t
    have ht : t.1 < D.k := by rw [← hk]; exact t.2
    have hsub : (D'.bag t.1).card ≤ (D.bag t.1).card := by
      refine Finset.card_le_card_of_injOn (fun i => if compOrigV.getD i 0 = y_seed then H.n else compOrigV.getD i 0)
        (fun i hi => ((hbag_iff t.1 ht i).mp hi).2) (fun i hi j hj heq => ?_)
      have hi_lt := ((hbag_iff t.1 ht i).mp hi).1
      have hj_lt := ((hbag_iff t.1 ht j).mp hj).1
      have hbi := hback_of_i i hi_lt
      have hbj := hback_of_i j hj_lt
      dsimp only at hbi hbj heq
      rw [heq] at hbi
      exact Option.some.inj (hbi.symm.trans hbj)
    exact hsub.trans (hDw ⟨t.1, ht⟩)

/-! ## Section 2: Component context, sweep invariant, and potentials -/

/-- Fixed per-component context for the apex-or-folio step's suffix-quotient sweep. -/
structure FolioApexCompCtx where
  H : Graph
  inX : List ℕ
  xLocal : List ℕ
  disc : List ℕ
  expPos : List ℕ
  p : ℕ
  d : ℕ
  y_seed : ℕ
  hp : 2 ≤ p
  hSimple : H.IsSimple
  hInX_len : inX.length = H.n
  hInX_bin : ∀ v < H.n, inX.getD v 0 = 0 ∨ inX.getD v 0 = 1
  hXLoc_nd : xLocal.Nodup
  hXLoc_iff : ∀ v, v ∈ xLocal ↔ v < H.n ∧ inX.getD v 0 = 1
  hBfs : IsBfsDiscovery H (inXSet inX) y_seed disc
  hExpPos : IsExpPos H.n (mkExpOrd disc) expPos
  hCovers : disc.toFinset = (Finset.range H.n).filter fun v => v ∉ inXSet inX

namespace FolioApexCompCtx

def a (ctx : FolioApexCompCtx) : ℕ := ctx.xLocal.length
def n₀ (ctx : FolioApexCompCtx) : ℕ := ctx.H.n
def m₀ (ctx : FolioApexCompCtx) : ℕ := ctx.H.m
def c (ctx : FolioApexCompCtx) : ℕ := ctx.disc.length
def expOrd (ctx : FolioApexCompCtx) : List ℕ := mkExpOrd ctx.disc
def lastNbr1 (ctx : FolioApexCompCtx) : List ℕ := lastNbr1Table ctx.H ctx.expPos ctx.c
def xSet (ctx : FolioApexCompCtx) : Finset ℕ := inXSet ctx.inX
def kDyn (ctx : FolioApexCompCtx) : ℕ := folioApexWidth ctx.p ctx.a ctx.d

lemma hValid (ctx : FolioApexCompCtx) : ctx.H.IsValid := ctx.hSimple.1

lemma c_pos (ctx : FolioApexCompCtx) : 0 < ctx.c := ctx.hBfs.nonempty

lemma expOrd_len (ctx : FolioApexCompCtx) : ctx.expOrd.length = ctx.c := by
  simp [expOrd, mkExpOrd, c]

lemma lastNbr1_len (ctx : FolioApexCompCtx) : ctx.lastNbr1.length = ctx.n₀ := by
  simp [lastNbr1, lastNbr1Table, n₀]

lemma xSet_eq_xLocal (ctx : FolioApexCompCtx) : ctx.xSet = ctx.xLocal.toFinset := by
  ext v; simp only [xSet, mem_inXSet, List.mem_toFinset, ctx.hXLoc_iff, ctx.hInX_len]
  constructor
  · rintro ⟨hv, hne⟩; exact ⟨hv, (ctx.hInX_bin v hv).resolve_left hne⟩
  · rintro ⟨hv, h1⟩; exact ⟨hv, by wr_omega⟩

lemma xSet_card (ctx : FolioApexCompCtx) : ctx.xSet.card = ctx.a := by
  rw [ctx.xSet_eq_xLocal, List.toFinset_card_of_nodup ctx.hXLoc_nd]; rfl

lemma xSet_sub (ctx : FolioApexCompCtx) : ctx.xSet ⊆ Finset.range ctx.n₀ := by
  intro v hv; exact Finset.mem_range.mpr (by have := (mem_inXSet.mp hv).1; rw [ctx.hInX_len] at this; exact this)

lemma a_le_n0 (ctx : FolioApexCompCtx) : ctx.a ≤ ctx.n₀ := by
  rw [← ctx.xSet_card]; exact (Finset.card_le_card ctx.xSet_sub).trans (by simp)

lemma c_le_n0 (ctx : FolioApexCompCtx) : ctx.c ≤ ctx.n₀ := by
  have h1 : ctx.disc.toFinset ⊆ Finset.range ctx.n₀ := by
    rw [ctx.hCovers]; exact Finset.filter_subset _ _
  have := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup ctx.hBfs.nodup, Finset.card_range] at this
  exact this

lemma mem_expOrd_iff (ctx : FolioApexCompCtx) {v : ℕ} :
    v ∈ ctx.expOrd ↔ v < ctx.n₀ ∧ v ∉ ctx.xSet := by
  have h1 : v ∈ ctx.expOrd ↔ v ∈ ctx.disc.toFinset := by
    simp [expOrd, mkExpOrd]
  rw [h1, ctx.hCovers, Finset.mem_filter, Finset.mem_range]; rfl

lemma suffixSet_zero (ctx : FolioApexCompCtx) :
    suffixSet ctx.expOrd 0 = Finset.range ctx.n₀ \ ctx.xSet := by
  ext v
  simp only [suffixSet, List.drop_zero, List.mem_toFinset, ctx.mem_expOrd_iff,
    Finset.mem_sdiff, Finset.mem_range]

lemma suffixSet_last (ctx : FolioApexCompCtx) :
    suffixSet ctx.expOrd (ctx.c - 1) = {ctx.y_seed} := by
  have hc : 0 < ctx.disc.length := ctx.c_pos
  unfold suffixSet expOrd mkExpOrd
  rw [List.drop_reverse, List.toFinset_reverse]
  have hsub : ctx.disc.length - (ctx.c - 1) = 1 := by change ctx.disc.length - (ctx.disc.length - 1) = 1; wr_omega
  rw [hsub]
  have htake : ctx.disc.take 1 = [ctx.y_seed] := by
    cases hd : ctx.disc with
    | nil => simp [hd] at hc
    | cons x xs =>
      have hx : x = ctx.y_seed := by
        have := ctx.hBfs.head_eq; simp [hd] at this; exact this
      simp [hx]
  rw [htake]; simp

lemma suffixSet_succ (ctx : FolioApexCompCtx) {t : ℕ} (ht : t < ctx.c) :
    suffixSet ctx.expOrd t =
      insert (ctx.expOrd.getD t 0) (suffixSet ctx.expOrd (t + 1)) ∧
    ctx.expOrd.getD t 0 ∉ suffixSet ctx.expOrd (t + 1) := by
  have ht' : t < ctx.expOrd.length := by rw [ctx.expOrd_len]; exact ht
  have hdrop : ctx.expOrd.drop t = (ctx.expOrd[t]'ht') :: ctx.expOrd.drop (t + 1) :=
    List.drop_eq_getElem_cons ht'
  have hnd : (ctx.expOrd.drop t).Nodup := ctx.hExpPos.2.1.sublist (List.drop_sublist t _)
  rw [hdrop, List.nodup_cons] at hnd
  rw [List.getD_eq_getElem _ _ ht']
  exact ⟨by unfold suffixSet; rw [hdrop, List.toFinset_cons], by unfold suffixSet; simpa using hnd.1⟩

lemma expOrd_getD_lt_notX (ctx : FolioApexCompCtx) {t : ℕ} (ht : t < ctx.c) :
    ctx.expOrd.getD t 0 < ctx.n₀ ∧ ctx.expOrd.getD t 0 ∉ ctx.xSet := by
  have ht' : t < ctx.expOrd.length := by rw [ctx.expOrd_len]; exact ht
  have hmem : ctx.expOrd.getD t 0 ∈ ctx.expOrd := by
    rw [List.getD_eq_getElem _ _ ht']; exact List.getElem_mem ht'
  exact ctx.mem_expOrd_iff.mp hmem

lemma lastNbr1_eq_succ_iff (ctx : FolioApexCompCtx) {u t : ℕ} (hu : u < ctx.n₀) (ht : t < ctx.c) :
    (ctx.H.adj.Adj u (ctx.expOrd.getD t 0) ∧ ¬ (t + 1 < ctx.lastNbr1.getD u 0)) ↔
      (t < ctx.lastNbr1.getD u 0 ∧ ctx.lastNbr1.getD u 0 = t + 1) := by
  have hm1 := marker_edge_iff_lastNbr1 ctx.hValid ctx.hExpPos (u := u) (t := t) hu
  have hm2 := marker_edge_iff_lastNbr1 ctx.hValid ctx.hExpPos (u := u) (t := t + 1) hu
  have hml : (mkExpOrd ctx.disc).length = ctx.c := ctx.expOrd_len
  rw [hml] at hm1 hm2
  have hss := (ctx.suffixSet_succ ht).1
  constructor
  · rintro ⟨hadj, hnot⟩
    have hgt : t < ctx.lastNbr1.getD u 0 := hm1.mp ⟨ctx.expOrd.getD t 0, hss ▸ Finset.mem_insert_self .., hadj⟩
    exact ⟨hgt, by wr_omega⟩
  · rintro ⟨hgt, heq⟩
    refine ⟨?_, by wr_omega⟩
    obtain ⟨w, hwS, hadj⟩ := hm1.mpr hgt
    change w ∈ suffixSet ctx.expOrd t at hwS
    rw [hss, Finset.mem_insert] at hwS
    rcases hwS with rfl | hw2
    · exact hadj
    · have hlt2 : t + 1 < ctx.lastNbr1.getD u 0 := hm2.mp ⟨w, hw2, hadj⟩
      wr_omega

end FolioApexCompCtx

/-- Finset of alive vertices `< n₀` encoded by a `0/1` array `alive`. -/
def folioApexAliveSet (alive : List ℕ) (n₀ : ℕ) : Finset ℕ :=
  (Finset.range n₀).filter fun v => alive.getD v 0 ≠ 0

/-- Finset of exposed vertices `< n₀` encoded by a `0/1` array `exposed`. -/
def folioApexExposedSet (exposed : List ℕ) (n₀ : ℕ) : Finset ℕ :=
  (Finset.range n₀).filter fun v => exposed.getD v 0 = 1

/-- Main sweep loop invariant for a single component `ctx` at exposure step `t`. -/
structure FolioApexSweepInv (ctx : FolioApexCompCtx) (t : ℕ) (alive exposed hasY : List ℕ)
    (s : ColoredGraph (ctx.a + 1)) : Prop where
  alive_len : alive.length = ctx.n₀
  exposed_len : exposed.length = ctx.n₀
  hasY_len : hasY.length = ctx.n₀
  alive_bin : ∀ v < ctx.n₀, alive.getD v 0 = 0 ∨ alive.getD v 0 = 1
  exposed_bin : ∀ v < ctx.n₀, exposed.getD v 0 = 0 ∨ exposed.getD v 0 = 1
  hasY_bin : ∀ v < ctx.n₀, hasY.getD v 0 = 0 ∨ hasY.getD v 0 = 1
  t_le : t ≤ ctx.c - 1
  x_sub : ctx.xSet ⊆ folioApexAliveSet alive ctx.n₀
  suffix_sub : suffixSet ctx.expOrd t ⊆ folioApexAliveSet alive ctx.n₀
  exposed_iff : ∀ v < ctx.n₀, exposed.getD v 0 = 1 ↔
    v ∈ folioApexAliveSet alive ctx.n₀ ∧ v ∉ suffixSet ctx.expOrd t
  hasY_iff : ∀ v < ctx.n₀, hasY.getD v 0 = 1 ↔
    exposed.getD v 0 = 1 ∧ t < ctx.lastNbr1.getD v 0
  s_n : s.n = ctx.n₀ + 1
  s_colX : ∀ i : Fin ctx.a,
    s.color ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = {ctx.xLocal.getD i.1 0}
  s_colY : s.color ⟨ctx.a, Nat.lt_succ_self ctx.a⟩ = {ctx.n₀}
  s_adj : ∀ u v, s.adj.Adj u v ↔
    (u < ctx.n₀ ∧ v < ctx.n₀ ∧ exposed.getD u 0 = 1 ∧ exposed.getD v 0 = 1 ∧ ctx.H.adj.Adj u v) ∨
    (u < ctx.n₀ ∧ v = ctx.n₀ ∧ hasY.getD u 0 = 1) ∨
    (v < ctx.n₀ ∧ u = ctx.n₀ ∧ hasY.getD v 0 = 1)
  folio_eq : folioOn ctx.H (folioApexAliveSet alive ctx.n₀) ctx.xSet ctx.d =
    folioOn ctx.H (Finset.range ctx.n₀) ctx.xSet ctx.d
  s_tw : s.HasTreewidthAtMost ctx.kDyn

/-- Dynamic-operation potential for the apex-or-folio step's sweep: drops by at least `ops + 1` on
every query plus delete/expose step. -/
noncomputable def folioApexOpPot (ctx : FolioApexCompCtx) (t : ℕ) (alive : List ℕ)
    (s : ColoredGraph (ctx.a + 1)) : ℕ :=
  2 * (ctx.H.edges.filter fun e =>
        e.1 ∈ suffixSet ctx.expOrd t ∨ e.2 ∈ suffixSet ctx.expOrd t).length +
  2 * (s.edges.filter fun ed => ctx.n₀ ∈ ed).card +
  (s.edges.filter fun ed => ctx.n₀ ∉ ed).card +
  4 * (ctx.c - 1 - t) +
  (folioApexAliveSet alive ctx.n₀ \ ctx.xSet).card

/-- Degree-scan potential for the apex-or-folio step's sweep: pays for every `incNbrList` scan in
`folioApexSweepDelete` and `folioApexSweepExpose`. -/
def folioApexDegPot (ctx : FolioApexCompCtx) (t : ℕ) (alive : List ℕ) : ℕ :=
  (∑ v ∈ folioApexAliveSet alive ctx.n₀ \ ctx.xSet, (incNbrList ctx.H v).length) +
  (∑ v ∈ suffixSet ctx.expOrd t, (incNbrList ctx.H v).length)

private lemma sum_incNbrList_sub_le (H : Graph) (hV : H.IsValid) (S : Finset ℕ)
    (hS : S ⊆ Finset.range H.n) :
    (∑ v ∈ S, (incNbrList H v).length) ≤ 2 * H.m := by
  have h1 : ∑ v ∈ S, (incNbrList H v).length ≤ ∑ v ∈ Finset.range H.n, (incNbrList H v).length :=
    Finset.sum_le_sum_of_subset hS
  have h2 : ∀ k, ∑ v ∈ Finset.range k, (incNbrList H v).length = start (incNbrList H) k := fun k => by
    induction k with
    | zero => simp [start]
    | succ k ih => rw [Finset.sum_range_succ, ih, start_succ]
  rw [h2 H.n, start_incNbrList_eq hV] at h1; wr_omega

theorem folioApexDegPot_le (ctx : FolioApexCompCtx) (t : ℕ) (alive : List ℕ) :
    folioApexDegPot ctx t alive ≤ 4 * ctx.m₀ := by
  unfold folioApexDegPot
  have h1 : folioApexAliveSet alive ctx.n₀ \ ctx.xSet ⊆ Finset.range ctx.n₀ :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have h2 : suffixSet ctx.expOrd t ⊆ Finset.range ctx.n₀ := fun v hv =>
    Finset.mem_range.mpr (ctx.hExpPos.2.2.1 v (List.mem_of_mem_drop (List.mem_toFinset.mp hv)))
  have := sum_incNbrList_sub_le ctx.H ctx.hValid _ h1
  have := sum_incNbrList_sub_le ctx.H ctx.hValid _ h2
  dsimp only [FolioApexCompCtx.m₀, FolioApexCompCtx.n₀] at *; wr_omega

private lemma sym2_eq_of_mem' {a b : ℕ} {ed : Sym2 ℕ} (hab : a ≠ b) (ha : a ∈ ed) (hb : b ∈ ed) :
    ed = s(a, b) := by
  induction ed using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab

/-! ### Soundness & completeness bridges from `FolioApexSweepInv` to `folioApexFormula` -/

private lemma folioApexSweepInv_formula_hyps {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hI : FolioApexSweepInv ctx t alive exposed hasY s) :
    let Q := folioApexGraphOfColored s
    let U_cur := folioApexExposedSet exposed ctx.n₀
    let U_full := folioApexAliveSet alive ctx.n₀
    Q.IsValid ∧
    U_full ⊆ Finset.range ctx.H.n ∧
    ctx.xSet ⊆ U_cur ∧
    U_cur ⊆ U_full ∧
    ctx.xSet.card = ctx.a ∧
    s.n = Q.n ∧
    s.adj = Q.adj ∧
    (∀ i : Fin ctx.a, s.color ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = {ctx.xLocal.getD i.1 0}) ∧
    (∀ v, v ∈ ctx.xSet ↔ ∃ i : Fin ctx.a, ctx.xLocal.getD i.1 0 = v) ∧
    s.color ⟨ctx.a, Nat.lt_succ_self ctx.a⟩ = {ctx.n₀} ∧
    ctx.n₀ < Q.n ∧
    ctx.n₀ ∉ U_cur ∧
    U_cur ⊆ Finset.range Q.n ∧
    (∀ u ∈ U_cur, ∀ v ∈ U_cur, Q.adj.Adj u v ↔ ctx.H.adj.Adj u v) ∧
    (∀ u v, Q.adj.Adj u v → u ∈ insert ctx.n₀ U_cur ∧ v ∈ insert ctx.n₀ U_cur) ∧
    (∀ u ∈ U_cur, ∀ w ∈ U_full \ U_cur, ctx.H.adj.Adj u w → Q.adj.Adj u ctx.n₀) := by
  intro Q U_cur U_full
  have hQadj : Q.adj = s.adj := folioApexGraphOfColored_adj s
  have hQn : Q.n = ctx.n₀ + 1 := hI.s_n
  have hXU : ctx.xSet ⊆ U_cur := fun v hv => by
    have hv_lt : v < ctx.n₀ := Finset.mem_range.mp (ctx.xSet_sub hv)
    have hv_notS : v ∉ suffixSet ctx.expOrd t := fun hs =>
      (ctx.mem_expOrd_iff.mp (List.mem_of_mem_drop (List.mem_toFinset.mp hs))).2 hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, (hI.exposed_iff v hv_lt).mpr ⟨hI.x_sub hv, hv_notS⟩⟩
  have hU_sub : U_cur ⊆ U_full := fun v hv => by
    obtain ⟨hvr, hve⟩ := Finset.mem_filter.mp hv
    exact ((hI.exposed_iff v (Finset.mem_range.mp hvr)).mp hve).1
  refine ⟨folioApexGraphOfColored_isValid s, Finset.filter_subset _ _, hXU, hU_sub, ctx.xSet_card,
    rfl, hQadj.symm, hI.s_colX, ?_, hI.s_colY, by wr_omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [ctx.xSet_eq_xLocal, List.mem_toFinset, List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi, heq⟩ => ⟨⟨i, hi⟩, by rwa [List.getD_eq_getElem _ _ hi]⟩,
      fun ⟨i, heq⟩ => ⟨i.1, i.2, by rwa [List.getD_eq_getElem _ _ i.2] at heq⟩⟩
  · intro hm; have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; wr_omega
  · intro v hv; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hv).1; wr_omega)
  · intro u hu v hv
    obtain ⟨hur, hue⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvr, hve⟩ := Finset.mem_filter.mp hv
    have hu_lt := Finset.mem_range.mp hur
    have hv_lt := Finset.mem_range.mp hvr
    rw [hQadj, hI.s_adj]
    constructor
    · rintro (⟨_, _, _, _, hadj⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩)
      · exact hadj
      · wr_omega
      · wr_omega
    · intro hadj; exact Or.inl ⟨hu_lt, hv_lt, hue, hve, hadj⟩
  · intro u v huv
    rw [hQadj, hI.s_adj] at huv
    rcases huv with ⟨hu, hv, heu, hev, _⟩ | ⟨hu, rfl, hyu⟩ | ⟨hv, rfl, hyv⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, heu⟩),
             Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hev⟩)⟩
    · have heu := ((hI.hasY_iff u hu).mp hyu).1
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, heu⟩),
             Finset.mem_insert_self ..⟩
    · have hev := ((hI.hasY_iff v hv).mp hyv).1
      exact ⟨Finset.mem_insert_self ..,
             Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hev⟩)⟩
  · intro u hu w hw huv
    obtain ⟨hur, hue⟩ := Finset.mem_filter.mp hu
    have hu_lt := Finset.mem_range.mp hur
    obtain ⟨hwA, hwNotU⟩ := Finset.mem_sdiff.mp hw
    have hw_lt : w < ctx.n₀ := Finset.mem_range.mp (Finset.mem_filter.mp hwA).1
    have hwS : w ∈ suffixSet ctx.expOrd t := by
      by_contra hns
      exact hwNotU (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt, (hI.exposed_iff w hw_lt).mpr ⟨hwA, hns⟩⟩)
    have hgt : t < ctx.lastNbr1.getD u 0 := by
      have hm := marker_edge_iff_lastNbr1 ctx.hValid ctx.hExpPos (u := u) (t := t) hu_lt
      have hml : (mkExpOrd ctx.disc).length = ctx.c := ctx.expOrd_len
      rw [hml] at hm
      exact hm.mp ⟨w, hwS, huv⟩
    rw [hQadj, hI.s_adj]
    exact Or.inr (Or.inl ⟨hu_lt, rfl, (hI.hasY_iff u hu_lt).mpr ⟨hue, hgt⟩⟩)

/-- **Marker-hit soundness:** if `(folioApexFormula p a d).HoldsOne s n₀`, then
`folioApexGraphOfColored s` contains an `apexGrid p`-minor model off `X_loc`. -/
theorem d4_hitY_apex {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hI : FolioApexSweepInv ctx t alive exposed hasY s)
    (hsat : (folioApexFormula ctx.p ctx.a ctx.d).HoldsOne s ctx.n₀) :
    HasApexGridMinorOff (folioApexGraphOfColored s) ctx.xSet ctx.p := by
  have hyps := folioApexSweepInv_formula_hyps hI
  rcases folioApexFormula_sound ctx.hValid hyps.1 hyps.2.1 hyps.2.2.1 hyps.2.2.2.1
      hyps.2.2.2.2.1 hyps.2.2.2.2.2.1 hyps.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.1
      hyps.2.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.2.2.2.1
      hyps.2.2.2.2.2.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hsat with
    ⟨_, hApex⟩ | ⟨_, hne, _⟩
  · exact hApex
  · exact absurd rfl hne

/-- **Exposed-vertex-hit soundness:** if `x < n₀` and `(folioApexFormula p a d).HoldsOne s x`, then
`x` is exposed, not in `X_loc`, and erasing `x` from `folioApexAliveSet alive n₀` preserves the
folio. -/
theorem d4_hitX_sound {ctx : FolioApexCompCtx} {t x : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hI : FolioApexSweepInv ctx t alive exposed hasY s)
    (hx_lt : x < ctx.n₀) (hsat : (folioApexFormula ctx.p ctx.a ctx.d).HoldsOne s x) :
    exposed.getD x 0 = 1 ∧ x ∉ ctx.xSet ∧
    folioOn ctx.H ((folioApexAliveSet alive ctx.n₀).erase x) ctx.xSet ctx.d =
      folioOn ctx.H (Finset.range ctx.n₀) ctx.xSet ctx.d := by
  have hyps := folioApexSweepInv_formula_hyps hI
  rcases folioApexFormula_sound ctx.hValid hyps.1 hyps.2.1 hyps.2.2.1 hyps.2.2.2.1
      hyps.2.2.2.2.1 hyps.2.2.2.2.2.1 hyps.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.1
      hyps.2.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.2.2.2.1
      hyps.2.2.2.2.2.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hsat with
    ⟨hxn, _⟩ | ⟨hxUX, _, hfol⟩
  · wr_omega
  · obtain ⟨hxU, hxNotX⟩ := Finset.mem_sdiff.mp hxUX
    exact ⟨(Finset.mem_filter.mp hxU).2, hxNotX, hfol.trans hI.folio_eq⟩

/-- **Query-miss treewidth bound:** on a query miss (`∀ z < n₀ + 1, ¬ HoldsOne s z`), the current
quotient `s` has treewidth at most `kDyn - 1` (`folioApexWidth p a d - 1`). -/
theorem d4_miss_tw {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hI : FolioApexSweepInv ctx t alive exposed hasY s)
    (hmiss : ∀ z < s.n, ¬ (folioApexFormula ctx.p ctx.a ctx.d).HoldsOne s z) :
    s.HasTreewidthAtMost (ctx.kDyn - 1) := by
  have hyps := folioApexSweepInv_formula_hyps hI
  obtain ⟨hApexC, hTwC⟩ := folioApexFormula_complete ctx.hValid hyps.1 hyps.2.1 hyps.2.2.1
    hyps.2.2.2.1 ctx.hp hyps.2.2.2.2.1 hyps.2.2.2.2.2.1 hyps.2.2.2.2.2.2.1
    hyps.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.2.1
    hyps.2.2.2.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.2.2.2.2.1
    hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hnoApex : ¬ HasApexGridMinorOff (folioApexGraphOfColored s) ctx.xSet ctx.p := fun hA =>
    hmiss ctx.n₀ (by rw [hI.s_n]; wr_omega) (hApexC hA)
  have hnotGt : ¬ (inducedSubgraph (folioApexGraphOfColored s)
      (Finset.range s.n \ insert ctx.n₀ ctx.xSet)).TreewidthGt
      (planarForcingBound ((2 * claim13AHeight (ctx.p * ctx.p + 1)
        (ctx.p * (folioApexCompassWallH ctx.p ctx.a ctx.d + 4) + 4)) ^ 2)) := by
    intro hgt
    obtain ⟨z, hz, hsat⟩ := hTwC hnoApex hgt
    have hz_lt : z < s.n := Finset.mem_range.mp (hyps.2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.mem_sdiff.mp hz).1)
    exact hmiss z hz_lt hsat
  rw [Graph.treewidthGt_iff_not_exists_widthAtMost, not_not] at hnotGt
  have hS_sub : insert ctx.n₀ ctx.xSet ⊆ Finset.range s.n := by
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hvX
    · exact Finset.mem_range.mpr (by rw [hI.s_n]; wr_omega)
    · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (ctx.xSet_sub hvX); rw [hI.s_n]; wr_omega)
  have htw_add := folioApexColoredGraph_tw_of_delete_finset (by rw [hI.s_n]; wr_omega) hS_sub hnotGt
  have hcard : (insert ctx.n₀ ctx.xSet).card = ctx.a + 1 := by
    rw [Finset.card_insert_of_notMem (fun hm => by have := Finset.mem_range.mp (ctx.xSet_sub hm); wr_omega),
      ctx.xSet_card]
  have hEq : planarForcingBound ((2 * claim13AHeight (ctx.p * ctx.p + 1)
      (ctx.p * (folioApexCompassWallH ctx.p ctx.a ctx.d + 4) + 4)) ^ 2) +
      (insert ctx.n₀ ctx.xSet).card = ctx.kDyn - 1 := by
    rw [hcard]
    unfold FolioApexCompCtx.kDyn folioApexWidth folioApexBigWallH folioApexFlatWallH
    wr_omega
  rwa [hEq] at htw_add

/-! ### Pure models for `folioApexSweepInit`, `folioApexSweepDelete`, and `folioApexSweepExpose` -/

/-- Flip colors `0 .. k - 1` on `xLocal[0 .. k - 1]`. -/
noncomputable def flipXPrefix (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) :
    ℕ → ColoredGraph (ctx.a + 1)
  | 0 => s
  | k + 1 =>
    let sk := flipXPrefix ctx s k
    if h : k < ctx.a ∧ ctx.xLocal.getD k 0 < sk.n then
      sk.flipColor h.2 ⟨k, Nat.lt_succ_of_lt h.1⟩
    else sk

private lemma flipXPrefix_succ_pos (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) (k : ℕ)
    (h : k < ctx.a ∧ ctx.xLocal.getD k 0 < (flipXPrefix ctx s k).n) :
    flipXPrefix ctx s (k + 1) = (flipXPrefix ctx s k).flipColor h.2 ⟨k, Nat.lt_succ_of_lt h.1⟩ := by
  change (if h' : k < ctx.a ∧ ctx.xLocal.getD k 0 < (flipXPrefix ctx s k).n then
    (flipXPrefix ctx s k).flipColor h'.2 ⟨k, Nat.lt_succ_of_lt h'.1⟩ else flipXPrefix ctx s k) = _
  rw [dite_eq_left h]

private lemma flipXPrefix_spec (ctx : FolioApexCompCtx) (s0 : ColoredGraph (ctx.a + 1))
    (hs0_n : s0.n = ctx.n₀ + 1) (hs0_e : s0.edges = ∅) (hs0_c : ∀ i, s0.color i = ∅) :
    ∀ k ≤ ctx.a,
      let sk := flipXPrefix ctx s0 k
      sk.n = ctx.n₀ + 1 ∧ sk.edges = ∅ ∧
      (∀ i : Fin (ctx.a + 1),
        sk.color i = if i.1 < k then {ctx.xLocal.getD i.1 0} else ∅) := by
  intro k
  induction k with
  | zero => intro _; simp [flipXPrefix, hs0_n, hs0_e, hs0_c]
  | succ k ih =>
    intro hk
    obtain ⟨hn, he, hcol⟩ := ih (by wr_omega)
    have hlt : ctx.xLocal.getD k 0 < ctx.n₀ := by
      have hm : ctx.xLocal.getD k 0 ∈ ctx.xLocal := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      exact (ctx.hXLoc_iff _).mp hm |>.1
    have hcond : k < ctx.a ∧ ctx.xLocal.getD k 0 < (flipXPrefix ctx s0 k).n := ⟨hk, by wr_omega⟩
    rw [flipXPrefix_succ_pos ctx s0 k hcond]
    refine ⟨by simpa [ColoredGraph.flipColor] using hn, by simpa [ColoredGraph.flipColor] using he, fun i => ?_⟩
    by_cases hik : i.1 = k
    · have hi_eq : i = ⟨k, Nat.lt_succ_of_lt hk⟩ := Fin.ext hik
      rw [hi_eq]; simp only [ColoredGraph.flipColor, ↓reduceIte, hcol ⟨k, Nat.lt_succ_of_lt hk⟩,
        Nat.lt_irrefl, Finset.notMem_empty, Nat.lt_succ_self]; rfl
    · have hi_ne : i ≠ ⟨k, Nat.lt_succ_of_lt hk⟩ := fun h => hik (congrArg Fin.val h)
      simp only [ColoredGraph.flipColor, hi_ne, ↓reduceIte, hcol i]
      by_cases hlt' : i.1 < k
      · rw [ite_eq_left hlt', ite_eq_left (by wr_omega)]
      · rw [ite_eq_right hlt', ite_eq_right (by wr_omega)]

/-- Add `X`-internal edges incident to `u = xLocal[i]` from `nbrs.take j` with `u < v ∧ inX[v] = 1`. -/
noncomputable def initXEdgeLoop (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) (u : ℕ)
    (nbrs : List ℕ) : ℕ → ColoredGraph (ctx.a + 1) × ℕ
  | 0 => (s, 0)
  | j + 1 =>
    let (sj, oj) := initXEdgeLoop ctx s u nbrs j
    let v := nbrs.getD j 0
    if h : u < v ∧ ctx.inX.getD v 0 = 1 ∧ u < sj.n ∧ v < sj.n then
      (sj.addEdge h.2.2.1 h.2.2.2 (by wr_omega), oj + 1)
    else (sj, oj)

private lemma initXEdgeLoop_succ_pos (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) (u : ℕ)
    (nbrs : List ℕ) (j : ℕ)
    (h : u < nbrs.getD j 0 ∧ ctx.inX.getD (nbrs.getD j 0) 0 = 1 ∧
      u < (initXEdgeLoop ctx s u nbrs j).1.n ∧ nbrs.getD j 0 < (initXEdgeLoop ctx s u nbrs j).1.n) :
    initXEdgeLoop ctx s u nbrs (j + 1) =
      ((initXEdgeLoop ctx s u nbrs j).1.addEdge h.2.2.1 h.2.2.2 (by wr_omega),
       (initXEdgeLoop ctx s u nbrs j).2 + 1) := by
  change (match ((initXEdgeLoop ctx s u nbrs j).1, (initXEdgeLoop ctx s u nbrs j).2) with
    | (sj, oj) => let v := nbrs.getD j 0;
      if h' : u < v ∧ ctx.inX.getD v 0 = 1 ∧ u < sj.n ∧ v < sj.n then
        (sj.addEdge h'.2.2.1 h'.2.2.2 (by wr_omega), oj + 1) else (sj, oj)) = _
  dsimp only; rw [dite_eq_left h]

private lemma initXEdgeLoop_succ_neg (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) (u : ℕ)
    (nbrs : List ℕ) (j : ℕ)
    (h : ¬ (u < nbrs.getD j 0 ∧ ctx.inX.getD (nbrs.getD j 0) 0 = 1 ∧
      u < (initXEdgeLoop ctx s u nbrs j).1.n ∧ nbrs.getD j 0 < (initXEdgeLoop ctx s u nbrs j).1.n)) :
    initXEdgeLoop ctx s u nbrs (j + 1) = initXEdgeLoop ctx s u nbrs j := by
  change (match ((initXEdgeLoop ctx s u nbrs j).1, (initXEdgeLoop ctx s u nbrs j).2) with
    | (sj, oj) => let v := nbrs.getD j 0;
      if h' : u < v ∧ ctx.inX.getD v 0 = 1 ∧ u < sj.n ∧ v < sj.n then
        (sj.addEdge h'.2.2.1 h'.2.2.2 (by wr_omega), oj + 1) else (sj, oj)) = _
  dsimp only; rw [dite_eq_right h]

/-- Add `X`-internal edges for `xLocal[0 .. k - 1]`. -/
noncomputable def initXEdgesAll (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) :
    ℕ → ColoredGraph (ctx.a + 1) × ℕ
  | 0 => (s, 0)
  | k + 1 =>
    let (sk, ok) := initXEdgesAll ctx s k
    let u := ctx.xLocal.getD k 0
    let nbrs := incNbrList ctx.H u
    let r := initXEdgeLoop ctx sk u nbrs nbrs.length
    (r.1, ok + r.2)

/-- Add initial `(u, n₀)` edges for `u = xLocal[0 .. k - 1]` with `0 < lastNbr1[u]`. -/
noncomputable def initYEdgesLoop (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) (hasY : List ℕ) :
    ℕ → ColoredGraph (ctx.a + 1) × List ℕ × ℕ
  | 0 => (s, hasY, 0)
  | k + 1 =>
    let (sk, hyk, ok) := initYEdgesLoop ctx s hasY k
    let u := ctx.xLocal.getD k 0
    if h : 0 < ctx.lastNbr1.getD u 0 ∧ u < sk.n ∧ ctx.n₀ < sk.n ∧ u ≠ ctx.n₀ then
      (sk.addEdge h.2.1 h.2.2.1 h.2.2.2, hyk.set u 1, ok + 1)
    else (sk, hyk, ok)

private lemma initYEdgesLoop_succ_pos (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1))
    (hasY : List ℕ) (k : ℕ)
    (h : 0 < ctx.lastNbr1.getD (ctx.xLocal.getD k 0) 0 ∧
      ctx.xLocal.getD k 0 < (initYEdgesLoop ctx s hasY k).1.n ∧
      ctx.n₀ < (initYEdgesLoop ctx s hasY k).1.n ∧ ctx.xLocal.getD k 0 ≠ ctx.n₀) :
    initYEdgesLoop ctx s hasY (k + 1) =
      ((initYEdgesLoop ctx s hasY k).1.addEdge h.2.1 h.2.2.1 h.2.2.2,
       (initYEdgesLoop ctx s hasY k).2.1.set (ctx.xLocal.getD k 0) 1,
       (initYEdgesLoop ctx s hasY k).2.2 + 1) := by
  change (match ((initYEdgesLoop ctx s hasY k).1, (initYEdgesLoop ctx s hasY k).2.1,
      (initYEdgesLoop ctx s hasY k).2.2) with
    | (sk, hyk, ok) => let u := ctx.xLocal.getD k 0;
      if h' : 0 < ctx.lastNbr1.getD u 0 ∧ u < sk.n ∧ ctx.n₀ < sk.n ∧ u ≠ ctx.n₀ then
        (sk.addEdge h'.2.1 h'.2.2.1 h'.2.2.2, hyk.set u 1, ok + 1) else (sk, hyk, ok)) = _
  dsimp only; rw [dite_eq_left h]

private lemma initYEdgesLoop_succ_neg (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1))
    (hasY : List ℕ) (k : ℕ)
    (h : ¬ (0 < ctx.lastNbr1.getD (ctx.xLocal.getD k 0) 0 ∧
      ctx.xLocal.getD k 0 < (initYEdgesLoop ctx s hasY k).1.n ∧
      ctx.n₀ < (initYEdgesLoop ctx s hasY k).1.n ∧ ctx.xLocal.getD k 0 ≠ ctx.n₀)) :
    initYEdgesLoop ctx s hasY (k + 1) = initYEdgesLoop ctx s hasY k := by
  change (match ((initYEdgesLoop ctx s hasY k).1, (initYEdgesLoop ctx s hasY k).2.1,
      (initYEdgesLoop ctx s hasY k).2.2) with
    | (sk, hyk, ok) => let u := ctx.xLocal.getD k 0;
      if h' : 0 < ctx.lastNbr1.getD u 0 ∧ u < sk.n ∧ ctx.n₀ < sk.n ∧ u ≠ ctx.n₀ then
        (sk.addEdge h'.2.1 h'.2.2.1 h'.2.2.2, hyk.set u 1, ok + 1) else (sk, hyk, ok)) = _
  dsimp only; rw [dite_eq_right h]

private lemma incNbrList_ne_self_of_simple {H : Graph} (hS : H.IsSimple) {u v : ℕ}
    (hv : v ∈ incNbrList H u) : v ≠ u := by
  unfold incNbrList incidences dirIncidences at hv
  simp only [List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hv
  obtain ⟨⟨w, j⟩, ⟨⟨a, b, k⟩, ⟨⟨m, hm, hmem⟩, rfl⟩, heq⟩, rfl⟩ := hv
  have hne := hS.2.1 (H.edges.getD m (0, 0)) (by rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm)
  cases heq
  rcases hmem with h1 | h2
  · cases h1; exact Ne.symm hne
  · cases h2; exact hne

private lemma incNbrList_nodup_of_simple {H : Graph} (hS : H.IsSimple) (u : ℕ) :
    (incNbrList H u).Nodup := by
  have hfilt : incNbrList H u =
      (List.range H.m).filterMap fun j =>
        let e := H.edges.getD j (0, 0)
        if e.1 = u then some e.2 else if e.2 = u then some e.1 else none := by
    have hno : ∀ j < H.m, (H.edges.getD j (0, 0)).1 ≠ (H.edges.getD j (0, 0)).2 := fun j hj =>
      hS.2.1 _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    have hgen : ∀ l : List ℕ, (∀ j ∈ l, (H.edges.getD j (0, 0)).1 ≠ (H.edges.getD j (0, 0)).2) →
        (((l.flatMap fun j => let e := H.edges.getD j (0, 0); [(e.1, e.2, j), (e.2, e.1, j)]).filter
          fun t => t.1 = u).map fun t => (t.2.1, t.2.2)).map Prod.fst =
        l.filterMap fun j =>
          let e := H.edges.getD j (0, 0)
          if e.1 = u then some e.2 else if e.2 = u then some e.1 else none := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons j tl ih =>
        intro hneq
        have hj := hneq j (List.mem_cons_self ..)
        have ih' := ih (fun k hk => hneq k (List.mem_cons_of_mem _ hk))
        simp only [List.flatMap_cons, List.filter_append, List.map_append, List.filterMap_cons, ih']
        wr_set e := H.edges.getD j (0, 0)
        by_cases h1 : e.1 = u
        · have h2 : e.2 ≠ u := fun h => hj (h1.trans h.symm)
          simp only [List.filter_cons, List.filter_nil, h1, h2, decide_true, decide_false,
            Bool.false_eq_true, List.map_cons, List.map_nil, List.cons_append, List.nil_append, ↓reduceIte]
        · by_cases h2 : e.2 = u
          · simp only [List.filter_cons, List.filter_nil, h1, h2, decide_true, decide_false,
              Bool.false_eq_true, List.map_cons, List.map_nil, List.cons_append, List.nil_append, ↓reduceIte]
          · simp only [List.filter_cons, List.filter_nil, h1, h2, decide_false,
              Bool.false_eq_true, List.map_nil, List.nil_append, ↓reduceIte]
    exact hgen (List.range H.m) (fun j hj => hno j (List.mem_range.mp hj))
  rw [hfilt]
  have hnd : ∀ l : List ℕ, l.Nodup → (∀ j ∈ l, j < H.m) →
      (l.filterMap fun j =>
        let e := H.edges.getD j (0, 0)
        if e.1 = u then some e.2 else if e.2 = u then some e.1 else none).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons j tl ih =>
      intro hnd_l hlt_l
      rw [List.nodup_cons] at hnd_l
      have ih' := ih hnd_l.2 (fun k hk => hlt_l k (List.mem_cons_of_mem _ hk))
      have hj_lt : j < H.m := hlt_l j (List.mem_cons_self ..)
      simp only [List.filterMap_cons]
      have hsym_inj : ∀ k ∈ tl, s((H.edges.getD k (0, 0)).1, (H.edges.getD k (0, 0)).2) ≠
          s((H.edges.getD j (0, 0)).1, (H.edges.getD j (0, 0)).2) := fun k hk heq => by
        have hk_lt : k < H.m := hlt_l k (List.mem_cons_of_mem _ hk)
        have heq' : (H.edges.map fun e => s(e.1, e.2))[k]'(by simp only [List.length_map]; exact hk_lt) =
            (H.edges.map fun e => s(e.1, e.2))[j]'(by simp only [List.length_map]; exact hj_lt) := by
          simp only [List.getElem_map]
          rwa [List.getD_eq_getElem _ _ hk_lt, List.getD_eq_getElem _ _ hj_lt] at heq
        have hkj := (List.Nodup.getElem_inj_iff hS.2.2).mp heq'
        exact hnd_l.1 (hkj ▸ hk)
      by_cases h1 : (H.edges.getD j (0, 0)).1 = u
      · simp only [h1, ↓reduceIte, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih'⟩
        obtain ⟨k, hk, hkeq⟩ := List.mem_filterMap.mp hmem
        apply hsym_inj k hk
        by_cases hk1 : (H.edges.getD k (0, 0)).1 = u
        · simp only [hk1, ↓reduceIte, Option.some.injEq] at hkeq; rw [h1, hk1, hkeq]
        · by_cases hk2 : (H.edges.getD k (0, 0)).2 = u
          · simp only [hk1, hk2, ↓reduceIte, Option.some.injEq] at hkeq; rw [h1, hk2, hkeq, Sym2.eq_swap]
          · simp only [hk1, hk2, ↓reduceIte] at hkeq; cases hkeq
      · by_cases h2 : (H.edges.getD j (0, 0)).2 = u
        · simp only [h1, h2, ↓reduceIte, List.nodup_cons]
          refine ⟨fun hmem => ?_, ih'⟩
          obtain ⟨k, hk, hkeq⟩ := List.mem_filterMap.mp hmem
          apply hsym_inj k hk
          by_cases hk1 : (H.edges.getD k (0, 0)).1 = u
          · simp only [hk1, ↓reduceIte, Option.some.injEq] at hkeq; rw [h2, hk1, hkeq, Sym2.eq_swap]
          · by_cases hk2 : (H.edges.getD k (0, 0)).2 = u
            · simp only [hk1, hk2, ↓reduceIte, Option.some.injEq] at hkeq; rw [h2, hk2, hkeq]
            · simp only [hk1, hk2, ↓reduceIte] at hkeq; cases hkeq
        · simp only [h1, h2, ↓reduceIte]; exact ih'
  exact hnd (List.range H.m) List.nodup_range (fun j hj => List.mem_range.mp hj)

private lemma initXEdgeLoop_spec (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) (u : ℕ)
    (hs_n : s.n = ctx.n₀ + 1) (hu_lt : u < ctx.n₀) (hu_X : u ∈ ctx.xSet)
    (hE_in : ∀ ed ∈ s.edges, ∀ v ∈ ed, v ∈ ctx.xSet)
    (hno_u : ∀ v, u < v → s(u, v) ∉ s.edges) :
    let nbrs := incNbrList ctx.H u
    ∀ j ≤ nbrs.length,
      let r := initXEdgeLoop ctx s u nbrs j
      r.1.n = ctx.n₀ + 1 ∧ r.1.color = s.color ∧
      (∀ ed ∈ r.1.edges, ∀ v ∈ ed, v ∈ ctx.xSet) ∧
      (∀ ed, ed ∈ r.1.edges ↔ ed ∈ s.edges ∨
        ∃ i < j, u < nbrs.getD i 0 ∧ ctx.inX.getD (nbrs.getD i 0) 0 = 1 ∧ ed = s(u, nbrs.getD i 0)) ∧
      r.2 ≤ j := by
  intro nbrs j
  induction j with
  | zero =>
    intro _
    exact ⟨hs_n, rfl, hE_in, fun ed => by simp [initXEdgeLoop], le_rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨hn, hcol, hEin, hed, hops⟩ := ih (by wr_omega)
    have hj_lt : j < nbrs.length := by wr_omega
    wr_set v := nbrs.getD j 0
    have hv_mem : v ∈ incNbrList ctx.H u := by
      dsimp only [v, nbrs]; rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    have hv_lt : v < ctx.n₀ := incNbrList_lt ctx.hValid hv_mem
    simp only [initXEdgeLoop]
    split_ifs with hcond
    · refine ⟨by simpa [ColoredGraph.addEdge] using hn, by simpa [ColoredGraph.addEdge] using hcol,
        ?_, ?_, by wr_omega⟩
      · intro ed hed' w hw
        simp only [ColoredGraph.addEdge, Finset.mem_insert] at hed'
        rcases hed' with rfl | hed'
        · simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact hu_X
          · exact mem_inXSet.mpr ⟨by rw [ctx.hInX_len]; exact hv_lt, by wr_omega⟩
        · exact hEin ed hed' w hw
      · intro ed
        simp only [ColoredGraph.addEdge, Finset.mem_insert, hed ed]
        constructor
        · rintro (rfl | hs' | ⟨i, hi, h1, h2, rfl⟩)
          · exact Or.inr ⟨j, Nat.lt_succ_self j, hcond.1, hcond.2.1, rfl⟩
          · exact Or.inl hs'
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, h1, h2, rfl⟩
        · rintro (hs' | ⟨i, hi, h1, h2, rfl⟩)
          · exact Or.inr (Or.inl hs')
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact Or.inr (Or.inr ⟨i, hlt, h1, h2, rfl⟩)
            · exact Or.inl rfl
    · refine ⟨hn, hcol, hEin, fun ed => ?_, by wr_omega⟩
      rw [hed ed]
      constructor
      · rintro (hs' | ⟨i, hi, h1, h2, rfl⟩)
        · exact Or.inl hs'
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, h1, h2, rfl⟩
      · rintro (hs' | ⟨i, hi, h1, h2, rfl⟩)
        · exact Or.inl hs'
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact Or.inr ⟨i, hlt, h1, h2, rfl⟩
          · have hjn := hn
            exact absurd ⟨h1, h2, by wr_omega, by wr_omega⟩ hcond

private lemma initXEdgesAll_spec (ctx : FolioApexCompCtx) (s0 : ColoredGraph (ctx.a + 1))
    (hs0_n : s0.n = ctx.n₀ + 1) (hs0_e : s0.edges = ∅) :
    ∀ k ≤ ctx.a,
      let r := initXEdgesAll ctx s0 k
      r.1.n = ctx.n₀ + 1 ∧ r.1.color = s0.color ∧
      (∀ ed ∈ r.1.edges, ∀ v ∈ ed, v ∈ ctx.xSet) ∧
      (∀ ed, ed ∈ r.1.edges ↔
        ∃ i < k, ∃ v < ctx.n₀, ctx.xLocal.getD i 0 < v ∧
          ctx.inX.getD v 0 = 1 ∧ ctx.H.adj.Adj (ctx.xLocal.getD i 0) v ∧
          ed = s(ctx.xLocal.getD i 0, v)) ∧
      r.2 = r.1.edges.card := by
  intro k
  induction k with
  | zero => intro _; simp [initXEdgesAll, hs0_n, hs0_e]
  | succ k ih =>
    intro hk
    obtain ⟨hn, hcol, hEin, hed, hops⟩ := ih (by wr_omega)
    wr_set u := ctx.xLocal.getD k 0
    have hu_mem : u ∈ ctx.xLocal := by
      dsimp only [u]; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    obtain ⟨hu_lt, hu_inX⟩ := (ctx.hXLoc_iff u).mp hu_mem
    have hu_X : u ∈ ctx.xSet := mem_inXSet.mpr ⟨by rw [ctx.hInX_len]; exact hu_lt, by wr_omega⟩
    have hno_u : ∀ v, u < v → s(u, v) ∉ (initXEdgesAll ctx s0 k).1.edges := fun v huv hm => by
      obtain ⟨i, hi, w, _, hui, _, _, heq⟩ := (hed _).mp hm
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hnd := ctx.hXLoc_nd
        have hlen_x : ctx.xLocal.length = ctx.a := rfl
        have h1' : ctx.xLocal[k]'hk = ctx.xLocal[i]'(by wr_omega) := by
          dsimp only [u] at h1; rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by wr_omega)] at h1
        have := (List.Nodup.getElem_inj_iff hnd).mp h1'; wr_omega
      · wr_omega
    have hloop := initXEdgeLoop_spec ctx (initXEdgesAll ctx s0 k).1 u hn hu_lt hu_X hEin hno_u
      (incNbrList ctx.H u).length le_rfl
    -- Exact edge-count equality: each added edge was genuinely new
    have hcard : ∀ j ≤ (incNbrList ctx.H u).length,
        (initXEdgeLoop ctx (initXEdgesAll ctx s0 k).1 u (incNbrList ctx.H u) j).2 +
          (initXEdgesAll ctx s0 k).1.edges.card =
        (initXEdgeLoop ctx (initXEdgesAll ctx s0 k).1 u (incNbrList ctx.H u) j).1.edges.card := by
      intro j
      induction j with
      | zero => intro _; simp [initXEdgeLoop]
      | succ j ihj =>
        intro hj
        have hstep := ihj (by wr_omega)
        have hj_lt : j < (incNbrList ctx.H u).length := by wr_omega
        have hspec_j := initXEdgeLoop_spec ctx (initXEdgesAll ctx s0 k).1 u hn hu_lt hu_X hEin hno_u j (by wr_omega)
        simp only [initXEdgeLoop]
        split_ifs with hcond
        · have hnot_mem : s(u, (incNbrList ctx.H u).getD j 0) ∉
              (initXEdgeLoop ctx (initXEdgesAll ctx s0 k).1 u (incNbrList ctx.H u) j).1.edges := by
            intro hm
            rcases (hspec_j.2.2.2.1 _).mp hm with hs' | ⟨i, hi, _, _, heq⟩
            · exact hno_u _ hcond.1 hs'
            · have heq' : (incNbrList ctx.H u)[j]'hj_lt = (incNbrList ctx.H u)[i]'(by wr_omega) := by
                rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
                · rwa [List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ (by wr_omega)] at h2
                · wr_omega
              have := (List.Nodup.getElem_inj_iff (incNbrList_nodup_of_simple ctx.hSimple u)).mp heq'
              wr_omega
          simp only [ColoredGraph.addEdge, Finset.card_insert_of_notMem hnot_mem]
          wr_omega
        · exact hstep
    simp only [initXEdgesAll]
    have hcard_fin : (initXEdgeLoop ctx (initXEdgesAll ctx s0 k).1 u (incNbrList ctx.H u)
        (incNbrList ctx.H u).length).2 + (initXEdgesAll ctx s0 k).1.edges.card =
        (initXEdgeLoop ctx (initXEdgesAll ctx s0 k).1 u (incNbrList ctx.H u)
        (incNbrList ctx.H u).length).1.edges.card := hcard _ le_rfl
    refine ⟨hloop.1, hloop.2.1.trans hcol, hloop.2.2.1, fun ed => ?_, ?_⟩
    · rw [hloop.2.2.2.1 ed, hed ed]
      constructor
      · rintro (⟨i, hi, v, hv, huv, hvx, hadj, rfl⟩ | ⟨j, hj, huv, hvx, rfl⟩)
        · exact ⟨i, Nat.lt_succ_of_lt hi, v, hv, huv, hvx, hadj, rfl⟩
        · have hv_mem : (incNbrList ctx.H u).getD j 0 ∈ incNbrList ctx.H u := by
            rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          have hv_lt := incNbrList_lt ctx.hValid hv_mem
          have hadj : ctx.H.adj.Adj u ((incNbrList ctx.H u).getD j 0) :=
            (adj_iff_mem_incNbrList (G := ctx.H)).mpr ⟨by wr_omega, hv_mem⟩
          exact ⟨k, Nat.lt_succ_self k, _, hv_lt, huv, hvx, hadj, rfl⟩
      · rintro ⟨i, hi, v, hv, huv, hvx, hadj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, v, hv, huv, hvx, hadj, rfl⟩
        · have hv_mem : v ∈ incNbrList ctx.H u := ((adj_iff_mem_incNbrList (G := ctx.H)).mp hadj).2
          obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hv_mem
          exact Or.inr ⟨j, hj, by rwa [List.getD_eq_getElem _ _ hj, hjv],
            by rwa [List.getD_eq_getElem _ _ hj, hjv], by rw [List.getD_eq_getElem _ _ hj, hjv]⟩
    · have hops' : (initXEdgesAll ctx s0 k).2 = (initXEdgesAll ctx s0 k).1.edges.card := hops
      dsimp only [u] at hcard_fin
      wr_omega

private lemma initYEdgesLoop_spec (ctx : FolioApexCompCtx) (s1 : ColoredGraph (ctx.a + 1))
    (hs1_n : s1.n = ctx.n₀ + 1)
    (hs1_in : ∀ ed ∈ s1.edges, ∀ v ∈ ed, v ∈ ctx.xSet) :
    ∀ k ≤ ctx.a,
      let r := initYEdgesLoop ctx s1 (List.replicate ctx.n₀ 0) k
      r.1.n = ctx.n₀ + 1 ∧ r.1.color = s1.color ∧
      r.2.1.length = ctx.n₀ ∧
      (∀ v < ctx.n₀, r.2.1.getD v 0 = 0 ∨ r.2.1.getD v 0 = 1) ∧
      (∀ v < ctx.n₀, r.2.1.getD v 0 = 1 ↔
        ∃ i < k, ctx.xLocal.getD i 0 = v ∧ 0 < ctx.lastNbr1.getD v 0) ∧
      (∀ ed ∈ r.1.edges, ∀ v ∈ ed, v ∈ insert ctx.n₀ ctx.xSet) ∧
      (∀ ed, ed ∈ r.1.edges ↔ ed ∈ s1.edges ∨
        ∃ i < k, 0 < ctx.lastNbr1.getD (ctx.xLocal.getD i 0) 0 ∧ ed = s(ctx.xLocal.getD i 0, ctx.n₀)) ∧
      r.2.2 ≤ k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨hs1_n, rfl, by simp [initYEdgesLoop],
      fun v hv => Or.inl (by dsimp [initYEdgesLoop]; rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]),
      fun v hv => by dsimp [initYEdgesLoop]; rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]; simp,
      fun ed hed w hw => Finset.mem_insert_of_mem (hs1_in ed hed w hw),
      fun ed => by simp [initYEdgesLoop], le_rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨hn, hcol, hlen, hbin, hiff, hEin, hed, hops⟩ := ih (by wr_omega)
    simp only [initYEdgesLoop]
    wr_set rk := initYEdgesLoop ctx s1 (List.replicate ctx.n₀ 0) k
    have hn' : rk.1.n = ctx.n₀ + 1 := hn
    have hlen' : rk.2.1.length = ctx.n₀ := hlen
    have hops' : rk.2.2 ≤ k := hops
    wr_set u := ctx.xLocal.getD k 0
    have hu_mem : u ∈ ctx.xLocal := by
      dsimp only [u]; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    obtain ⟨hu_lt, _⟩ := (ctx.hXLoc_iff u).mp hu_mem
    have hu_X : u ∈ ctx.xSet := by rw [ctx.xSet_eq_xLocal]; exact List.mem_toFinset.mpr hu_mem
    split_ifs with hcond
    · refine ⟨by simpa [ColoredGraph.addEdge] using hn', by simpa [ColoredGraph.addEdge] using hcol,
        by simp [hlen'], ?_, ?_, ?_, ?_, Nat.add_le_add_right hops' 1⟩
      · intro v hv
        by_cases hvu : v = u
        · subst hvu; right; rw [List.getD_eq_getElem _ _ (by simp [hlen', hv]), List.getElem_set_self]
        · rw [List.getD_eq_getElem _ _ (by simp [hlen', hv]), List.getElem_set_ne (Ne.symm hvu),
            ← List.getD_eq_getElem _ _ (by rw [hlen']; exact hv)]; exact hbin v hv
      · intro v hv
        by_cases hvu : v = u
        · subst hvu
          rw [List.getD_eq_getElem _ _ (by simp [hlen', hv]), List.getElem_set_self]
          exact ⟨fun _ => ⟨k, Nat.lt_succ_self k, rfl, hcond.1⟩, fun _ => rfl⟩
        · rw [List.getD_eq_getElem _ _ (by simp [hlen', hv]), List.getElem_set_ne (Ne.symm hvu),
            ← List.getD_eq_getElem _ _ (by rw [hlen']; exact hv), hiff v hv]
          constructor
          · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
          · rintro ⟨i, hi, h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact ⟨i, hlt, h1, h2⟩
            · exact absurd h1.symm hvu
      · intro ed hed' w hw
        simp only [ColoredGraph.addEdge, Finset.mem_insert] at hed'
        rcases hed' with rfl | hed'
        · simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_insert_of_mem hu_X
          · exact Finset.mem_insert_self ..
        · exact hEin ed hed' w hw
      · intro ed
        simp only [ColoredGraph.addEdge, Finset.mem_insert, hed ed]
        constructor
        · rintro (rfl | hs1' | ⟨i, hi, hgt, rfl⟩)
          · exact Or.inr ⟨k, Nat.lt_succ_self k, hcond.1, rfl⟩
          · exact Or.inl hs1'
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hgt, rfl⟩
        · rintro (hs1' | ⟨i, hi, hgt, rfl⟩)
          · exact Or.inr (Or.inl hs1')
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact Or.inr (Or.inr ⟨i, hlt, hgt, rfl⟩)
            · exact Or.inl rfl
    · refine ⟨hn', hcol, hlen', hbin, fun v hv => ?_, hEin, fun ed => ?_, hops'.trans (Nat.le_succ k)⟩
      · rw [hiff v hv]
        constructor
        · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
        · rintro ⟨i, hi, h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact ⟨i, hlt, h1, h2⟩
          · exact absurd ⟨h1 ▸ h2, by rw [hn']; exact Nat.lt_succ_of_lt hu_lt,
              by rw [hn']; exact Nat.lt_succ_self ctx.n₀, Nat.ne_of_lt hu_lt⟩ hcond
      · rw [hed ed]
        constructor
        · rintro (hs1' | ⟨i, hi, hgt, rfl⟩)
          · exact Or.inl hs1'
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hgt, rfl⟩
        · rintro (hs1' | ⟨i, hi, hgt, rfl⟩)
          · exact Or.inl hs1'
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact Or.inr ⟨i, hlt, hgt, rfl⟩
            · exact absurd ⟨hgt, by rw [hn']; exact Nat.lt_succ_of_lt hu_lt,
                by rw [hn']; exact Nat.lt_succ_self ctx.n₀, Nat.ne_of_lt hu_lt⟩ hcond

/-- Complete pure model of `folioApexSweepInit`: returns `(s₀, hasY₀, totalInitOps)`. -/
noncomputable def folioApexInitOut (ctx : FolioApexCompCtx) : ColoredGraph (ctx.a + 1) × List ℕ × ℕ :=
  let s_emp := ColoredGraph.empty (ctx.a + 1) (ctx.n₀ + 1)
  let s_colX := flipXPrefix ctx s_emp ctx.a
  let s_col := s_colX.flipColor (u := ctx.n₀) (by
    have h : s_colX.n = ctx.n₀ + 1 := (flipXPrefix_spec ctx s_emp rfl rfl (fun _ => rfl) ctx.a le_rfl).1
    wr_omega)
    ⟨ctx.a, Nat.lt_succ_self ctx.a⟩
  let rX := initXEdgesAll ctx s_col ctx.a
  let rY := initYEdgesLoop ctx rX.1 (List.replicate ctx.n₀ 0) ctx.a
  (rY.1, rY.2.1, ctx.a + 1 + rX.2 + rY.2.2)

/-- `folioApexInitOut` establishes `FolioApexSweepInv` at `t = 0` with linear initial potentials and
op count. -/
theorem folioApexInitOut_spec (ctx : FolioApexCompCtx) :
    let r := folioApexInitOut ctx
    FolioApexSweepInv ctx 0 (List.replicate ctx.n₀ 1) ctx.inX r.2.1 r.1 ∧
    folioApexOpPot ctx 0 (List.replicate ctx.n₀ 1) r.1 ≤ 3 * ctx.m₀ + 7 * ctx.n₀ ∧
    folioApexDegPot ctx 0 (List.replicate ctx.n₀ 1) ≤ 4 * ctx.m₀ ∧
    r.2.2 ≤ ctx.m₀ + 2 * ctx.n₀ + 1 := by
  intro r
  wr_set s_emp := ColoredGraph.empty (ctx.a + 1) (ctx.n₀ + 1)
  have hfc := flipXPrefix_spec ctx s_emp rfl rfl (fun _ => rfl) ctx.a le_rfl
  wr_set s_colX := flipXPrefix ctx s_emp ctx.a
  have hsx_n : s_colX.n = ctx.n₀ + 1 := hfc.1
  wr_set s_col := s_colX.flipColor (u := ctx.n₀) (by wr_omega) ⟨ctx.a, Nat.lt_succ_self ctx.a⟩
  have hsc_n : s_col.n = ctx.n₀ + 1 := by simpa [s_col, ColoredGraph.flipColor] using hsx_n
  have hsc_e : s_col.edges = ∅ := by simpa [s_col, ColoredGraph.flipColor] using hfc.2.1
  have hX := initXEdgesAll_spec ctx s_col hsc_n hsc_e ctx.a le_rfl
  have hY := initYEdgesLoop_spec ctx (initXEdgesAll ctx s_col ctx.a).1 hX.1 hX.2.2.1 ctx.a le_rfl
  have halive_eq : folioApexAliveSet (List.replicate ctx.n₀ 1) ctx.n₀ = Finset.range ctx.n₀ := by
    ext v; simp only [folioApexAliveSet, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hv; rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]; wr_omega
  have hX_edges_le : (initXEdgesAll ctx s_col ctx.a).1.edges.card ≤ ctx.m₀ := by
    have hsub : (initXEdgesAll ctx s_col ctx.a).1.edges ⊆
        (ctx.H.edges.map fun e => s(e.1, e.2)).toFinset := by
      intro ed hed
      obtain ⟨i, _, v, _, _, _, hadj, rfl⟩ := (hX.2.2.2.1 ed).mp hed
      obtain ⟨_, e, he, hJ⟩ := hadj
      rw [List.mem_toFinset]
      refine List.mem_map.mpr ⟨e, he, ?_⟩
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp [FolioApexCompCtx.m₀, Graph.m]))
  have hy_edges_le : (r.1.edges.filter fun ed => ctx.n₀ ∈ ed).card ≤ ctx.a := by
    have hsub : (r.1.edges.filter fun ed => ctx.n₀ ∈ ed) ⊆ ctx.xSet.image (fun u => s(u, ctx.n₀)) := by
      intro ed hed
      obtain ⟨hed1, hmem⟩ := Finset.mem_filter.mp hed
      rcases (hY.2.2.2.2.2.2.1 ed).mp hed1 with h1 | ⟨i, hi, _, rfl⟩
      · have := Finset.mem_range.mp (ctx.xSet_sub (hX.2.2.1 ed h1 ctx.n₀ hmem)); wr_omega
      · refine Finset.mem_image.mpr ⟨ctx.xLocal.getD i 0, ?_, rfl⟩
        rw [ctx.xSet_eq_xLocal, List.mem_toFinset, List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [ctx.xSet_card]))
  have hnonY_edges_le : (r.1.edges.filter fun ed => ctx.n₀ ∉ ed).card ≤ ctx.m₀ := by
    have hsub : (r.1.edges.filter fun ed => ctx.n₀ ∉ ed) ⊆ (initXEdgesAll ctx s_col ctx.a).1.edges := by
      intro ed hed
      obtain ⟨hed1, hnot⟩ := Finset.mem_filter.mp hed
      rcases (hY.2.2.2.2.2.2.1 ed).mp hed1 with h1 | ⟨_, _, _, rfl⟩
      · exact h1
      · exact absurd (by simp) hnot
    exact (Finset.card_le_card hsub).trans hX_edges_le
  have hInv : FolioApexSweepInv ctx 0 (List.replicate ctx.n₀ 1) ctx.inX r.2.1 r.1 := by
    have hr1 : r.1 = (initYEdgesLoop ctx (initXEdgesAll ctx s_col ctx.a).1 (List.replicate ctx.n₀ 0) ctx.a).1 := rfl
    have hr21 : r.2.1 = (initYEdgesLoop ctx (initXEdgesAll ctx s_col ctx.a).1 (List.replicate ctx.n₀ 0) ctx.a).2.1 := rfl
    refine
      { alive_len := by simp
        exposed_len := ctx.hInX_len
        hasY_len := hY.2.2.1
        alive_bin := fun v hv => Or.inr (by rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate])
        exposed_bin := ctx.hInX_bin
        hasY_bin := hY.2.2.2.1
        t_le := Nat.zero_le _
        x_sub := by rw [halive_eq]; exact ctx.xSet_sub
        suffix_sub := by rw [halive_eq, ctx.suffixSet_zero]; exact Finset.sdiff_subset
        exposed_iff := fun v hv => by
          rw [halive_eq, ctx.suffixSet_zero]
          simp only [Finset.mem_range, Finset.mem_sdiff, hv, true_and, not_not]
          constructor
          · intro h1; exact mem_inXSet.mpr ⟨by rw [ctx.hInX_len]; exact hv, by wr_omega⟩
          · intro hx; exact (ctx.hInX_bin v hv).resolve_left (mem_inXSet.mp hx).2
        hasY_iff := fun v hv => by
          rw [hr21, hY.2.2.2.2.1 v hv]
          constructor
          · rintro ⟨i, hi, rfl, hgt⟩
            have hm : ctx.xLocal.getD i 0 ∈ ctx.xLocal := by
              rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
            exact ⟨((ctx.hXLoc_iff _).mp hm).2, hgt⟩
          · rintro ⟨h1, hgt⟩
            have hm : v ∈ ctx.xLocal := (ctx.hXLoc_iff v).mpr ⟨hv, h1⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
            exact ⟨i, hi, List.getD_eq_getElem _ _ hi, hgt⟩
        s_n := hY.1
        s_colX := fun i => by
          rw [hr1, hY.2.1, hX.2.1]
          have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (ctx.a + 1)) ≠ ⟨ctx.a, Nat.lt_succ_self ctx.a⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega
          simp only [s_col, ColoredGraph.flipColor, hne, ↓reduceIte, hfc.2.2, i.2]
        s_colY := by
          rw [hr1, hY.2.1, hX.2.1]
          simp only [s_col, ColoredGraph.flipColor, ↓reduceIte, hfc.2.2, Nat.lt_irrefl,
            Finset.notMem_empty]
          rfl
        s_adj := fun u v => by
          rw [hr1, hr21]
          simp only [ColoredGraph.adj, hY.2.2.2.2.2.2.1, hX.2.2.2.1]
          constructor
          · rintro ⟨hne, ⟨i, hi, w, hw, huw, hwx, hadj, heq⟩ | ⟨i, hi, hgt, heq⟩⟩
            · have hui_mem : ctx.xLocal.getD i 0 ∈ ctx.xLocal := by
                rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
              obtain ⟨hui_lt, hui_X⟩ := (ctx.hXLoc_iff _).mp hui_mem
              left
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hui_lt, hw, hui_X, hwx, hadj⟩
              · exact ⟨hw, hui_lt, hwx, hui_X, hadj.symm⟩
            · have hui_mem : ctx.xLocal.getD i 0 ∈ ctx.xLocal := by
                rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
              obtain ⟨hui_lt, _⟩ := (ctx.hXLoc_iff _).mp hui_mem
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨hui_lt, rfl, (hY.2.2.2.2.1 _ hui_lt).mpr ⟨i, hi, rfl, hgt⟩⟩)
              · exact Or.inr (Or.inr ⟨hui_lt, rfl, (hY.2.2.2.2.1 _ hui_lt).mpr ⟨i, hi, rfl, hgt⟩⟩)
          · rintro (⟨hu, hv, hux, hvx, hadj⟩ | ⟨hu, rfl, hyu⟩ | ⟨hv, rfl, hyv⟩)
            · refine ⟨hadj.ne, Or.inl ?_⟩
              rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
              · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((ctx.hXLoc_iff u).mpr ⟨hu, hux⟩)
                exact ⟨i, hi, v, hv, by rwa [List.getD_eq_getElem _ _ hi], hvx,
                  by rwa [List.getD_eq_getElem _ _ hi], by rw [List.getD_eq_getElem _ _ hi]⟩
              · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((ctx.hXLoc_iff v).mpr ⟨hv, hvx⟩)
                exact ⟨i, hi, u, hu, by rwa [List.getD_eq_getElem _ _ hi], hux,
                  by rw [List.getD_eq_getElem _ _ hi]; exact hadj.symm,
                  by rw [List.getD_eq_getElem _ _ hi, Sym2.eq_swap]⟩
            · obtain ⟨i, hi, h1, h2⟩ := (hY.2.2.2.2.1 u hu).mp hyu
              exact ⟨by wr_omega, Or.inr ⟨i, hi, h1 ▸ h2, by rw [h1]⟩⟩
            · obtain ⟨i, hi, h1, h2⟩ := (hY.2.2.2.2.1 v hv).mp hyv
              exact ⟨by wr_omega, Or.inr ⟨i, hi, h1 ▸ h2, by rw [h1, Sym2.eq_swap]⟩⟩
        folio_eq := by rw [halive_eq]
        s_tw := by
          rw [hr1]
          have hr1_n : (initYEdgesLoop ctx (initXEdgesAll ctx s_col ctx.a).1 (List.replicate ctx.n₀ 0) ctx.a).1.n = ctx.n₀ + 1 := hY.1
          refine folioApexColoredGraph_tw_of_edges_in_finset (S := insert ctx.n₀ ctx.xSet)
            (by wr_omega) ?_ ?_ hY.2.2.2.2.2.1
          · intro v hv
            rw [Finset.mem_insert] at hv
            rcases hv with rfl | hvX
            · exact Finset.mem_range.mpr (by wr_omega)
            · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (ctx.xSet_sub hvX); wr_omega)
          · have hcard : (insert ctx.n₀ ctx.xSet).card ≤ ctx.a + 1 :=
              (Finset.card_insert_le _ _).trans (by rw [ctx.xSet_card])
            have hk : ctx.a ≤ ctx.kDyn := by unfold FolioApexCompCtx.kDyn folioApexWidth; wr_omega
            wr_omega }
  refine ⟨hInv, ?_, folioApexDegPot_le ctx 0 _, ?_⟩
  · unfold folioApexOpPot
    have h1 : (ctx.H.edges.filter fun e => e.1 ∈ suffixSet ctx.expOrd 0 ∨ e.2 ∈ suffixSet ctx.expOrd 0).length ≤ ctx.m₀ :=
      List.length_filter_le _ _
    have h2 : (folioApexAliveSet (List.replicate ctx.n₀ 1) ctx.n₀ \ ctx.xSet).card ≤ ctx.n₀ := by
      rw [halive_eq]; exact (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
    have ha := ctx.a_le_n0
    have hc := ctx.c_le_n0
    wr_omega
  · have ha := ctx.a_le_n0
    have hrx : (initXEdgesAll ctx s_col ctx.a).2 ≤ ctx.m₀ := by rw [hX.2.2.2.2]; exact hX_edges_le
    have hry : r.2.2 = ctx.a + 1 + (initXEdgesAll ctx s_col ctx.a).2 +
        (initYEdgesLoop ctx (initXEdgesAll ctx s_col ctx.a).1 (List.replicate ctx.n₀ 0) ctx.a).2.2 := rfl
    have hry2 := hY.2.2.2.2.2.2.2
    wr_omega

/-- Pure model of the `for` loop in `folioApexSweepDelete`. -/
noncomputable def folioApexDelLoop {numColors : ℕ} (s : ColoredGraph numColors) (x : ℕ)
    (exposed nbrs : List ℕ) : ℕ → ColoredGraph numColors × ℕ
  | 0 => (s, 0)
  | j + 1 =>
    let (sj, oj) := folioApexDelLoop s x exposed nbrs j
    let u := nbrs.getD j 0
    if exposed.getD u 0 ≠ 0 then (sj.delEdge x u, oj + 1) else (sj, oj)

theorem folioApexDelLoop_spec {numColors : ℕ} (s : ColoredGraph numColors) (x : ℕ)
    (exposed nbrs : List ℕ) :
    ∀ j ≤ nbrs.length,
      let r := folioApexDelLoop s x exposed nbrs j
      r.1.n = s.n ∧ r.1.color = s.color ∧ r.1.edges ⊆ s.edges ∧
      (∀ ed, ed ∈ r.1.edges ↔ ed ∈ s.edges ∧
        ∀ i < j, exposed.getD (nbrs.getD i 0) 0 ≠ 0 → ed ≠ s(x, nbrs.getD i 0)) ∧
      r.2 = ((nbrs.take j).filter fun u => exposed.getD u 0 ≠ 0).length
  | 0, _ => by simp [folioApexDelLoop]
  | j + 1, hj => by
    obtain ⟨hn, hcol, hsub, hed, hops⟩ := folioApexDelLoop_spec s x exposed nbrs j (by wr_omega)
    have hj_lt : j < nbrs.length := by wr_omega
    simp only [folioApexDelLoop]
    split_ifs with heu
    · refine ⟨by simpa [ColoredGraph.delEdge] using hn, by simpa [ColoredGraph.delEdge] using hcol,
        fun e he => hsub (Finset.mem_erase.mp he).2, fun e => ?_, ?_⟩
      · simp only [ColoredGraph.delEdge, Finset.mem_erase, hed e]
        constructor
        · rintro ⟨hne, hes, hall⟩
          refine ⟨hes, fun i hi hiu => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hall i hlt hiu
          · exact hne
        · rintro ⟨hes, hall⟩
          exact ⟨hall j (Nat.lt_succ_self j) heu, hes, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩
      · rw [List.take_succ_eq_append_getElem hj_lt, List.filter_append, List.length_append, ← hops]
        rw [List.getD_eq_getElem _ _ hj_lt] at heu
        rw [List.filter_cons, decide_eq_true heu]; simp
    · refine ⟨hn, hcol, hsub, fun e => ?_, ?_⟩
      · rw [hed e]
        constructor
        · rintro ⟨hes, hall⟩
          refine ⟨hes, fun i hi hiu => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hall i hlt hiu
          · exact absurd hiu heu
        · rintro ⟨hes, hall⟩
          exact ⟨hes, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩
      · rw [List.take_succ_eq_append_getElem hj_lt, List.filter_append, List.length_append, ← hops]
        rw [List.getD_eq_getElem _ _ hj_lt] at heu
        simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, heu, ↓reduceIte,
          List.length_nil, Nat.add_zero]

/-- Total pure output of `folioApexSweepDelete`. -/
noncomputable def folioApexDelOut {numColors : ℕ} (s : ColoredGraph numColors) (n₀ x : ℕ)
    (exposed hasY nbrs : List ℕ) : ColoredGraph numColors × ℕ :=
  let s1 := if hasY.getD x 0 ≠ 0 then s.delEdge x n₀ else s
  let o1 := if hasY.getD x 0 ≠ 0 then 1 else 0
  let r := folioApexDelLoop s1 x (exposed.set x 0) nbrs nbrs.length
  (r.1, o1 + r.2)

/-- Correctness and potential-drop theorem for `folioApexSweepDelete`. -/
theorem folioApexDelOut_preserves {ctx : FolioApexCompCtx} {t x : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)}
    (hI : FolioApexSweepInv ctx t alive exposed hasY s)
    (hx_lt : x < ctx.n₀) (hx_exp : exposed.getD x 0 = 1) (hx_notX : x ∉ ctx.xSet)
    (hfol : folioOn ctx.H ((folioApexAliveSet alive ctx.n₀).erase x) ctx.xSet ctx.d =
      folioOn ctx.H (Finset.range ctx.n₀) ctx.xSet ctx.d) :
    let nbrs := incNbrList ctx.H x
    let out := folioApexDelOut s ctx.n₀ x exposed hasY nbrs
    let alive' := alive.set x 0
    let exposed' := exposed.set x 0
    let hasY' := hasY.set x 0
    FolioApexSweepInv ctx t alive' exposed' hasY' out.1 ∧
    folioApexOpPot ctx t alive' out.1 + out.2 + 1 ≤ folioApexOpPot ctx t alive s ∧
    folioApexDegPot ctx t alive' + nbrs.length = folioApexDegPot ctx t alive := by
  intro nbrs out alive' exposed' hasY'
  have ⟨hx_V, hx_notS⟩ := (hI.exposed_iff x hx_lt).mp hx_exp
  have halive'_eq : folioApexAliveSet alive' ctx.n₀ = (folioApexAliveSet alive ctx.n₀).erase x := by
    ext v; simp only [folioApexAliveSet, alive', Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    by_cases hvx : v = x
    · subst hvx
      have h0 : (alive.set v 0).getD v 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hI.alive_len]; exact hx_lt), List.getElem_set_self]
      rw [h0]; simp
    · simp only [hvx, ne_eq, not_false_eq_true, true_and]
      by_cases hv : v < ctx.n₀
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hI.alive_len]; exact hv),
            List.getElem_set_ne (Ne.symm hvx), ← List.getD_eq_getElem _ _ (by rw [hI.alive_len]; exact hv)]
      · simp [hv]
  have hset_ne : ∀ (l : List ℕ) (v : ℕ), l.length = ctx.n₀ → v < ctx.n₀ → v ≠ x →
      (l.set x 0).getD v 0 = l.getD v 0 := fun l v hl hv hvx => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hl]; exact hv),
        List.getElem_set_ne (Ne.symm hvx), ← List.getD_eq_getElem _ _ (by rw [hl]; exact hv)]
  have hset_eq : ∀ (l : List ℕ), l.length = ctx.n₀ → (l.set x 0).getD x 0 = 0 := fun l hl => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hl]; exact hx_lt), List.getElem_set_self]
  wr_set s1 := if hasY.getD x 0 ≠ 0 then s.delEdge x ctx.n₀ else s
  wr_set o1 := if hasY.getD x 0 ≠ 0 then 1 else 0
  have hs1_n : s1.n = ctx.n₀ + 1 := by
    dsimp only [s1]; split_ifs <;> simp [ColoredGraph.delEdge, hI.s_n]
  have hs1_col : s1.color = s.color := by
    dsimp only [s1]; split_ifs <;> simp [ColoredGraph.delEdge]
  have hs1_sub : s1.edges ⊆ s.edges := by
    dsimp only [s1]; split_ifs
    · exact fun e he => (Finset.mem_erase.mp he).2
    · exact Finset.Subset.refl _
  have hloop := folioApexDelLoop_spec s1 x exposed' nbrs nbrs.length le_rfl
  have hout_edges : ∀ ed, ed ∈ out.1.edges ↔ ed ∈ s.edges ∧ x ∉ ed := by
    intro ed
    change ed ∈ (folioApexDelLoop s1 x exposed' nbrs nbrs.length).1.edges ↔ _
    rw [hloop.2.2.2.1 ed]
    constructor
    · rintro ⟨hes1, hno⟩
      have hes : ed ∈ s.edges := hs1_sub hes1
      refine ⟨hes, fun hx_in => ?_⟩
      induction ed using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := (s.edges_valid s(a, b) hes).1
        have hadj : s.adj.Adj a b := ⟨hne, hes⟩
        simp only [Sym2.mem_iff] at hx_in
        have hw : ∃ w, s(a, b) = s(x, w) ∧ s.adj.Adj x w := by
          rcases hx_in with rfl | rfl
          · exact ⟨b, rfl, hadj⟩
          · exact ⟨a, Sym2.eq_swap, hadj.symm⟩
        obtain ⟨w, heq, hadj_xw⟩ := hw
        rw [heq] at hes1 hno
        rcases (hI.s_adj x w).mp hadj_xw with ⟨_, hw_lt, _, hwe, hHadj⟩ | ⟨_, rfl, hyx⟩ | ⟨_, hxn, _⟩
        · have hw_mem : w ∈ nbrs := ((adj_iff_mem_incNbrList (G := ctx.H)).mp hHadj).2
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw_mem
          have hne_xw : (nbrs[i]'hi) ≠ x := Ne.symm hHadj.ne
          have hne0 : exposed'.getD (nbrs.getD i 0) 0 ≠ 0 := by
            rw [List.getD_eq_getElem _ _ hi, hset_ne exposed _ hI.exposed_len hw_lt hne_xw]; wr_omega
          exact hno i hi hne0 (by rw [List.getD_eq_getElem _ _ hi])
        · dsimp only [s1] at hes1
          rw [ite_eq_left (by wr_omega : hasY.getD x 0 ≠ 0)] at hes1
          exact (Finset.mem_erase.mp hes1).1 rfl
        · wr_omega
    · rintro ⟨hes, hx_not⟩
      refine ⟨?_, fun i _ _ heq => hx_not (heq ▸ Sym2.mem_mk_left x _)⟩
      dsimp only [s1]; split_ifs
      · exact Finset.mem_erase.mpr ⟨fun h => hx_not (h ▸ Sym2.mem_mk_left x _), hes⟩
      · exact hes
  -- 1. Invariant preservation
  have hInv' : FolioApexSweepInv ctx t alive' exposed' hasY' out.1 := by
    refine
      { alive_len := by simp [alive', hI.alive_len]
        exposed_len := by simp [exposed', hI.exposed_len]
        hasY_len := by simp [hasY', hI.hasY_len]
        alive_bin := fun v hv => by
          by_cases hvx : v = x
          · subst hvx; left; exact hset_eq alive hI.alive_len
          · rw [hset_ne alive v hI.alive_len hv hvx]; exact hI.alive_bin v hv
        exposed_bin := fun v hv => by
          by_cases hvx : v = x
          · subst hvx; left; exact hset_eq exposed hI.exposed_len
          · rw [hset_ne exposed v hI.exposed_len hv hvx]; exact hI.exposed_bin v hv
        hasY_bin := fun v hv => by
          by_cases hvx : v = x
          · subst hvx; left; exact hset_eq hasY hI.hasY_len
          · rw [hset_ne hasY v hI.hasY_len hv hvx]; exact hI.hasY_bin v hv
        t_le := hI.t_le
        x_sub := fun v hv => by rw [halive'_eq]; exact Finset.mem_erase.mpr ⟨fun h => hx_notX (h ▸ hv), hI.x_sub hv⟩
        suffix_sub := fun v hv => by rw [halive'_eq]; exact Finset.mem_erase.mpr ⟨fun h => hx_notS (h ▸ hv), hI.suffix_sub hv⟩
        exposed_iff := fun v hv => by
          rw [halive'_eq]
          by_cases hvx : v = x
          · subst hvx; rw [hset_eq exposed hI.exposed_len]; simp
          · rw [hset_ne exposed v hI.exposed_len hv hvx, hI.exposed_iff v hv, Finset.mem_erase]
            simp [hvx]
        hasY_iff := fun v hv => by
          by_cases hvx : v = x
          · subst hvx; rw [hset_eq hasY hI.hasY_len, hset_eq exposed hI.exposed_len]; simp
          · rw [hset_ne hasY v hI.hasY_len hv hvx, hset_ne exposed v hI.exposed_len hv hvx, hI.hasY_iff v hv]
        s_n := hloop.1.trans hs1_n
        s_colX := fun i => by dsimp only [out, folioApexDelOut]; rw [hloop.2.1, hs1_col]; exact hI.s_colX i
        s_colY := by dsimp only [out, folioApexDelOut]; rw [hloop.2.1, hs1_col]; exact hI.s_colY
        s_adj := fun u v => by
          simp only [ColoredGraph.adj, hout_edges, Sym2.mem_iff, not_or]
          have hbase := hI.s_adj u v
          simp only [ColoredGraph.adj] at hbase
          constructor
          · rintro ⟨hne, hed, hux, hvx⟩
            rcases hbase.mp ⟨hne, hed⟩ with ⟨hu, hv, heu, hev, hadj⟩ | ⟨hu, rfl, hyu⟩ | ⟨hv, rfl, hyv⟩
            · exact Or.inl ⟨hu, hv, by rwa [hset_ne exposed u hI.exposed_len hu (Ne.symm hux)],
                by rwa [hset_ne exposed v hI.exposed_len hv (Ne.symm hvx)], hadj⟩
            · exact Or.inr (Or.inl ⟨hu, rfl, by rwa [hset_ne hasY u hI.hasY_len hu (Ne.symm hux)]⟩)
            · exact Or.inr (Or.inr ⟨hv, rfl, by rwa [hset_ne hasY v hI.hasY_len hv (Ne.symm hvx)]⟩)
          · rintro (⟨hu, hv, heu, hev, hadj⟩ | ⟨hu, rfl, hyu⟩ | ⟨hv, rfl, hyv⟩)
            · have hux : u ≠ x := fun h => by subst h; rw [hset_eq exposed hI.exposed_len] at heu; wr_omega
              have hvx : v ≠ x := fun h => by subst h; rw [hset_eq exposed hI.exposed_len] at hev; wr_omega
              rw [hset_ne exposed u hI.exposed_len hu hux] at heu
              rw [hset_ne exposed v hI.exposed_len hv hvx] at hev
              obtain ⟨hne, hed⟩ := hbase.mpr (Or.inl ⟨hu, hv, heu, hev, hadj⟩)
              exact ⟨hne, hed, Ne.symm hux, Ne.symm hvx⟩
            · have hux : u ≠ x := fun h => by subst h; rw [hset_eq hasY hI.hasY_len] at hyu; wr_omega
              rw [hset_ne hasY u hI.hasY_len hu hux] at hyu
              obtain ⟨hne, hed⟩ := hbase.mpr (Or.inr (Or.inl ⟨hu, rfl, hyu⟩))
              exact ⟨hne, hed, Ne.symm hux, by wr_omega⟩
            · have hvx : v ≠ x := fun h => by subst h; rw [hset_eq hasY hI.hasY_len] at hyv; wr_omega
              rw [hset_ne hasY v hI.hasY_len hv hvx] at hyv
              obtain ⟨hne, hed⟩ := hbase.mpr (Or.inr (Or.inr ⟨hv, rfl, hyv⟩))
              exact ⟨hne, hed, by wr_omega, Ne.symm hvx⟩
        folio_eq := by rw [halive'_eq]; exact hfol
        s_tw := folioApexColoredGraph_tw_mono hI.s_tw (by dsimp only [out, folioApexDelOut]; rw [hloop.1, hs1_n, hI.s_n])
          (hloop.2.2.1.trans hs1_sub) }
  -- 2. Potential drop
  have hY_drop : (out.1.edges.filter fun ed => ctx.n₀ ∈ ed).card + o1 =
      (s.edges.filter fun ed => ctx.n₀ ∈ ed).card := by
    have hsub : (out.1.edges.filter fun ed => ctx.n₀ ∈ ed) ⊆ (s.edges.filter fun ed => ctx.n₀ ∈ ed) :=
      fun ed hed => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hed
        exact Finset.mem_filter.mpr ⟨(hout_edges ed).mp h1 |>.1, h2⟩
    by_cases hyx : hasY.getD x 0 ≠ 0
    · have hyx1 : hasY.getD x 0 = 1 := (hI.hasY_bin x hx_lt).resolve_left hyx
      have hmem : s(x, ctx.n₀) ∈ s.edges.filter fun ed => ctx.n₀ ∈ ed := by
        refine Finset.mem_filter.mpr ⟨((hI.s_adj x ctx.n₀).mpr (Or.inr (Or.inl ⟨hx_lt, rfl, hyx1⟩))).2, by simp⟩
      have heq : (out.1.edges.filter fun ed => ctx.n₀ ∈ ed) =
          (s.edges.filter fun ed => ctx.n₀ ∈ ed).erase s(x, ctx.n₀) := by
        ext ed; simp only [Finset.mem_filter, Finset.mem_erase, hout_edges]
        constructor
        · rintro ⟨⟨hes, hx_not⟩, hn_in⟩
          exact ⟨fun h => hx_not (h ▸ Sym2.mem_mk_left x _), hes, hn_in⟩
        · rintro ⟨hne, hes, hn_in⟩
          exact ⟨⟨hes, fun hx_in => hne (sym2_eq_of_mem' (by wr_omega) hx_in hn_in)⟩, hn_in⟩
      rw [heq, Finset.card_erase_of_mem hmem]
      have hpos : 0 < (s.edges.filter fun ed => ctx.n₀ ∈ ed).card := Finset.card_pos.mpr ⟨_, hmem⟩
      dsimp only [o1]; rw [ite_eq_left hyx]; wr_omega
    · have heq : (out.1.edges.filter fun ed => ctx.n₀ ∈ ed) = (s.edges.filter fun ed => ctx.n₀ ∈ ed) := by
        ext ed; simp only [Finset.mem_filter, hout_edges]
        refine ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨hes, hn_in⟩ => ⟨⟨hes, fun hx_in => ?_⟩, hn_in⟩⟩
        have heq := sym2_eq_of_mem' (by wr_omega) hx_in hn_in
        rw [heq] at hes
        rcases (hI.s_adj x ctx.n₀).mp ⟨by wr_omega, hes⟩ with ⟨_, hlt, _, _, _⟩ | ⟨_, _, hyx1⟩ | ⟨hlt, _, _⟩
        · wr_omega
        · exact absurd (by wr_omega : hasY.getD x 0 = 1) (fun h => hyx (by wr_omega))
        · wr_omega
      rw [heq]; dsimp only [o1]; rw [ite_eq_right hyx]; wr_omega
  have hNonY_drop : (out.1.edges.filter fun ed => ctx.n₀ ∉ ed).card +
      (nbrs.filter fun u => exposed'.getD u 0 ≠ 0).length =
      (s.edges.filter fun ed => ctx.n₀ ∉ ed).card := by
    let delSet : Finset (Sym2 ℕ) := (nbrs.filter fun u => exposed'.getD u 0 ≠ 0).toFinset.image fun u => s(x, u)
    have hdisj : Disjoint (out.1.edges.filter fun ed => ctx.n₀ ∉ ed) delSet := by
      rw [Finset.disjoint_left]; intro ed hed hdel
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hdel
      exact ((hout_edges s(x, u)).mp (Finset.mem_filter.mp hed).1).2 (Sym2.mem_mk_left x u)
    have hunion : (out.1.edges.filter fun ed => ctx.n₀ ∉ ed) ∪ delSet =
        (s.edges.filter fun ed => ctx.n₀ ∉ ed) := by
      ext ed; simp only [Finset.mem_union, Finset.mem_filter, hout_edges, delSet,
        Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (⟨⟨hes, _⟩, hn⟩ | ⟨u, ⟨hu_n, hue'⟩, rfl⟩)
        · exact ⟨hes, hn⟩
        · have hu_lt := incNbrList_lt ctx.hValid hu_n
          have hux : u ≠ x := fun h => by subst h; rw [hset_eq exposed hI.exposed_len] at hue'; wr_omega
          rw [hset_ne exposed u hI.exposed_len hu_lt hux] at hue'
          have hue1 : exposed.getD u 0 = 1 := (hI.exposed_bin u hu_lt).resolve_left hue'
          have hHadj : ctx.H.adj.Adj x u := (adj_iff_mem_incNbrList (G := ctx.H)).mpr ⟨Ne.symm hux, hu_n⟩
          exact ⟨((hI.s_adj x u).mpr (Or.inl ⟨hx_lt, hu_lt, hx_exp, hue1, hHadj⟩)).2,
            by simp only [Sym2.mem_iff, not_or]; exact ⟨Nat.ne_of_gt hx_lt, Nat.ne_of_gt hu_lt⟩⟩
      · rintro ⟨hes, hn⟩
        by_cases hx_in : x ∈ ed
        · right
          induction ed using Sym2.ind with
          | _ a b =>
            have hne := (s.edges_valid s(a, b) hes).1
            simp only [Sym2.mem_iff] at hx_in
            have ⟨w, heq, hadj⟩ : ∃ w, s(a, b) = s(x, w) ∧ s.adj.Adj x w := by
              rcases hx_in with rfl | rfl
              · exact ⟨b, rfl, ⟨hne, hes⟩⟩
              · exact ⟨a, Sym2.eq_swap, ⟨Ne.symm hne, Sym2.eq_swap ▸ hes⟩⟩
            rw [heq] at hn
            rcases (hI.s_adj x w).mp hadj with ⟨_, hw_lt, _, hwe, hHadj⟩ | ⟨_, rfl, _⟩ | ⟨_, hxn, _⟩
            · refine ⟨w, ⟨((adj_iff_mem_incNbrList (G := ctx.H)).mp hHadj).2, ?_⟩, heq.symm⟩
              rw [hset_ne exposed w hI.exposed_len hw_lt (Ne.symm hHadj.ne)]; wr_omega
            · exact absurd (Sym2.mem_mk_right x ctx.n₀) hn
            · wr_omega
        · exact Or.inl ⟨⟨hes, hx_in⟩, hn⟩
    have hcard_del : delSet.card = (nbrs.filter fun u => exposed'.getD u 0 ≠ 0).length := by
      have hinj : Set.InjOn (fun u => s(x, u)) ((nbrs.filter fun u => exposed'.getD u 0 ≠ 0).toFinset : Set ℕ) := by
        intro u _ v _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exact h2.trans h1
      rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup
        ((incNbrList_nodup_of_simple ctx.hSimple x).filter _)]
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_del]
  have halive_card : (folioApexAliveSet alive' ctx.n₀ \ ctx.xSet).card + 1 =
      (folioApexAliveSet alive ctx.n₀ \ ctx.xSet).card := by
    have hmem : x ∈ folioApexAliveSet alive ctx.n₀ \ ctx.xSet := Finset.mem_sdiff.mpr ⟨hx_V, hx_notX⟩
    have heq : folioApexAliveSet alive' ctx.n₀ \ ctx.xSet = (folioApexAliveSet alive ctx.n₀ \ ctx.xSet).erase x := by
      rw [halive'_eq]; ext v; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [heq, Finset.card_erase_of_mem hmem]
    have := Finset.card_pos.mpr ⟨x, hmem⟩; wr_omega
  have hop_drop : folioApexOpPot ctx t alive' out.1 + out.2 + 1 ≤ folioApexOpPot ctx t alive s := by
    have hout2 : out.2 = o1 + (nbrs.filter fun u => exposed'.getD u 0 ≠ 0).length := by
      dsimp only [out, folioApexDelOut]
      rw [hloop.2.2.2.2, List.take_length]
    unfold folioApexOpPot; wr_omega
  have hdeg_drop : folioApexDegPot ctx t alive' + nbrs.length = folioApexDegPot ctx t alive := by
    have hmem : x ∈ folioApexAliveSet alive ctx.n₀ \ ctx.xSet := Finset.mem_sdiff.mpr ⟨hx_V, hx_notX⟩
    have heq : folioApexAliveSet alive' ctx.n₀ \ ctx.xSet = (folioApexAliveSet alive ctx.n₀ \ ctx.xSet).erase x := by
      rw [halive'_eq]; ext v; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    unfold folioApexDegPot
    rw [heq]
    have hsum := Finset.add_sum_erase (folioApexAliveSet alive ctx.n₀ \ ctx.xSet)
      (fun v => (incNbrList ctx.H v).length) hmem
    dsimp only [nbrs]; wr_omega
  exact ⟨hInv', hop_drop, hdeg_drop⟩

/-- Pure model of the `for` loop in `folioApexSweepExpose`: for each `u` in `nbrs.take j` with
`exposed[u] = 1`, adds `(u, v)` and, if `hasY[u] = 1 ∧ lastNbr1[u] = t + 1`, sets `hasY[u] := 0`
and deletes `(u, n₀)`. -/
noncomputable def folioApexExpLoop (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) (t v : ℕ)
    (exposed hasY nbrs : List ℕ) : ℕ → ColoredGraph (ctx.a + 1) × List ℕ × ℕ
  | 0 => (s, hasY, 0)
  | j + 1 =>
    let (sj, hyj, oj) := folioApexExpLoop ctx s t v exposed hasY nbrs j
    let u := nbrs.getD j 0
    if h : exposed.getD u 0 ≠ 0 ∧ u < sj.n ∧ v < sj.n ∧ u ≠ v then
      let s1 := sj.addEdge h.2.1 h.2.2.1 h.2.2.2
      if hyj.getD u 0 ≠ 0 ∧ ctx.lastNbr1.getD u 0 = t + 1 then
        (s1.delEdge u ctx.n₀, hyj.set u 0, oj + 2)
      else
        (s1, hyj, oj + 1)
    else (sj, hyj, oj)

private lemma folioApexExpLoop_succ_hit2 (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) (t v : ℕ)
    (exposed hasY nbrs : List ℕ) (j : ℕ)
    (h1 : exposed.getD (nbrs.getD j 0) 0 ≠ 0 ∧
      nbrs.getD j 0 < (folioApexExpLoop ctx s t v exposed hasY nbrs j).1.n ∧
      v < (folioApexExpLoop ctx s t v exposed hasY nbrs j).1.n ∧ nbrs.getD j 0 ≠ v)
    (h2 : (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.1.getD (nbrs.getD j 0) 0 ≠ 0 ∧
      ctx.lastNbr1.getD (nbrs.getD j 0) 0 = t + 1) :
    folioApexExpLoop ctx s t v exposed hasY nbrs (j + 1) =
      (((folioApexExpLoop ctx s t v exposed hasY nbrs j).1.addEdge h1.2.1 h1.2.2.1 h1.2.2.2).delEdge (nbrs.getD j 0) ctx.n₀,
       (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.1.set (nbrs.getD j 0) 0,
       (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.2 + 2) := by
  change (match ((folioApexExpLoop ctx s t v exposed hasY nbrs j).1, (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.1,
      (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.2) with
    | (sj, hyj, oj) => let u := nbrs.getD j 0;
      if h : exposed.getD u 0 ≠ 0 ∧ u < sj.n ∧ v < sj.n ∧ u ≠ v then
        let s1 := sj.addEdge h.2.1 h.2.2.1 h.2.2.2;
        if hyj.getD u 0 ≠ 0 ∧ ctx.lastNbr1.getD u 0 = t + 1 then (s1.delEdge u ctx.n₀, hyj.set u 0, oj + 2)
        else (s1, hyj, oj + 1)
      else (sj, hyj, oj)) = _
  dsimp only; rw [dite_eq_left h1, ite_eq_left h2]

private lemma folioApexExpLoop_succ_hit1 (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) (t v : ℕ)
    (exposed hasY nbrs : List ℕ) (j : ℕ)
    (h1 : exposed.getD (nbrs.getD j 0) 0 ≠ 0 ∧
      nbrs.getD j 0 < (folioApexExpLoop ctx s t v exposed hasY nbrs j).1.n ∧
      v < (folioApexExpLoop ctx s t v exposed hasY nbrs j).1.n ∧ nbrs.getD j 0 ≠ v)
    (h2 : ¬ ((folioApexExpLoop ctx s t v exposed hasY nbrs j).2.1.getD (nbrs.getD j 0) 0 ≠ 0 ∧
      ctx.lastNbr1.getD (nbrs.getD j 0) 0 = t + 1)) :
    folioApexExpLoop ctx s t v exposed hasY nbrs (j + 1) =
      ((folioApexExpLoop ctx s t v exposed hasY nbrs j).1.addEdge h1.2.1 h1.2.2.1 h1.2.2.2,
       (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.1,
       (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.2 + 1) := by
  change (match ((folioApexExpLoop ctx s t v exposed hasY nbrs j).1, (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.1,
      (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.2) with
    | (sj, hyj, oj) => let u := nbrs.getD j 0;
      if h : exposed.getD u 0 ≠ 0 ∧ u < sj.n ∧ v < sj.n ∧ u ≠ v then
        let s1 := sj.addEdge h.2.1 h.2.2.1 h.2.2.2;
        if hyj.getD u 0 ≠ 0 ∧ ctx.lastNbr1.getD u 0 = t + 1 then (s1.delEdge u ctx.n₀, hyj.set u 0, oj + 2)
        else (s1, hyj, oj + 1)
      else (sj, hyj, oj)) = _
  dsimp only; rw [dite_eq_left h1, ite_eq_right h2]

private lemma folioApexExpLoop_succ_miss (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) (t v : ℕ)
    (exposed hasY nbrs : List ℕ) (j : ℕ)
    (h1 : ¬ (exposed.getD (nbrs.getD j 0) 0 ≠ 0 ∧
      nbrs.getD j 0 < (folioApexExpLoop ctx s t v exposed hasY nbrs j).1.n ∧
      v < (folioApexExpLoop ctx s t v exposed hasY nbrs j).1.n ∧ nbrs.getD j 0 ≠ v)) :
    folioApexExpLoop ctx s t v exposed hasY nbrs (j + 1) = folioApexExpLoop ctx s t v exposed hasY nbrs j := by
  change (match ((folioApexExpLoop ctx s t v exposed hasY nbrs j).1, (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.1,
      (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.2) with
    | (sj, hyj, oj) => let u := nbrs.getD j 0;
      if h : exposed.getD u 0 ≠ 0 ∧ u < sj.n ∧ v < sj.n ∧ u ≠ v then
        let s1 := sj.addEdge h.2.1 h.2.2.1 h.2.2.2;
        if hyj.getD u 0 ≠ 0 ∧ ctx.lastNbr1.getD u 0 = t + 1 then (s1.delEdge u ctx.n₀, hyj.set u 0, oj + 2)
        else (s1, hyj, oj + 1)
      else (sj, hyj, oj)) = _
  dsimp only; rw [dite_eq_right h1]

private lemma folioApexExpLoop_succ_ops_pos (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) (t v : ℕ)
    (exposed hasY nbrs : List ℕ) (j : ℕ)
    (h1 : exposed.getD (nbrs.getD j 0) 0 ≠ 0 ∧
      nbrs.getD j 0 < (folioApexExpLoop ctx s t v exposed hasY nbrs j).1.n ∧
      v < (folioApexExpLoop ctx s t v exposed hasY nbrs j).1.n ∧ nbrs.getD j 0 ≠ v) :
    (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.2 + 1 ≤
      (folioApexExpLoop ctx s t v exposed hasY nbrs (j + 1)).2.2 := by
  by_cases h2 : (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.1.getD (nbrs.getD j 0) 0 ≠ 0 ∧
      ctx.lastNbr1.getD (nbrs.getD j 0) 0 = t + 1
  · rw [folioApexExpLoop_succ_hit2 ctx s t v exposed hasY nbrs j h1 h2]; dsimp only; wr_omega
  · rw [folioApexExpLoop_succ_hit1 ctx s t v exposed hasY nbrs j h1 h2]

theorem folioApexExpLoop_spec {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)}
    (hI : FolioApexSweepInv ctx t alive exposed hasY s) (ht : t < ctx.c - 1) :
    let v := ctx.expOrd.getD t 0
    let nbrs := incNbrList ctx.H v
    ∀ j ≤ nbrs.length,
      let r := folioApexExpLoop ctx s t v exposed hasY nbrs j
      r.1.n = ctx.n₀ + 1 ∧ r.1.color = s.color ∧ r.2.1.length = ctx.n₀ ∧
      (∀ w < ctx.n₀, r.2.1.getD w 0 = 0 ∨ r.2.1.getD w 0 = 1) ∧
      (∀ w < ctx.n₀, r.2.1.getD w 0 = 1 ↔ hasY.getD w 0 = 1 ∧
        ∀ i < j, nbrs.getD i 0 = w → ¬ (exposed.getD w 0 ≠ 0 ∧ ctx.lastNbr1.getD w 0 = t + 1)) ∧
      (∀ ed ∈ r.1.edges, v ∈ ed ∨ ed ∈ s.edges) ∧
      (∀ ed, ed ∈ r.1.edges ↔
        (ed ∈ s.edges ∧ ∀ i < j, exposed.getD (nbrs.getD i 0) 0 ≠ 0 →
          hasY.getD (nbrs.getD i 0) 0 ≠ 0 → ctx.lastNbr1.getD (nbrs.getD i 0) 0 = t + 1 →
          ed ≠ s(nbrs.getD i 0, ctx.n₀)) ∨
        ∃ i < j, exposed.getD (nbrs.getD i 0) 0 ≠ 0 ∧ ed = s(nbrs.getD i 0, v)) ∧
      r.2.2 = ((nbrs.take j).filter fun u => exposed.getD u 0 ≠ 0).length +
              ((nbrs.take j).filter fun u => exposed.getD u 0 ≠ 0 ∧ hasY.getD u 0 ≠ 0 ∧
                ctx.lastNbr1.getD u 0 = t + 1).length := by
  intro v nbrs j
  have hc_pos := ctx.c_pos
  have hv_lt : v < ctx.n₀ := (ctx.expOrd_getD_lt_notX (by wr_omega)).1
  have hv_inS : v ∈ suffixSet ctx.expOrd t := (ctx.suffixSet_succ (t := t) (by wr_omega)).1 ▸ Finset.mem_insert_self ..
  have hv_exp0 : exposed.getD v 0 = 0 := by
    rcases hI.exposed_bin v hv_lt with h0 | h1
    · exact h0
    · exact absurd hv_inS ((hI.exposed_iff v hv_lt).mp h1).2
  induction j with
  | zero =>
    intro _
    refine ⟨hI.s_n, rfl, hI.hasY_len, hI.hasY_bin, fun w _ => by simp [folioApexExpLoop],
      fun ed hed => Or.inr hed, fun ed => by simp [folioApexExpLoop], by simp [folioApexExpLoop]⟩
  | succ j ih =>
    intro hj
    obtain ⟨hn, hcol, hlen, hbin, hhy, hstar, hed, hops⟩ := ih (by wr_omega)
    have hj_lt : j < nbrs.length := by wr_omega
    wr_set u := nbrs.getD j 0
    have hu_mem : u ∈ incNbrList ctx.H v := by
      dsimp only [u, nbrs]; rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    have hu_lt : u < ctx.n₀ := incNbrList_lt ctx.hValid hu_mem
    have hne_uv : u ≠ v := incNbrList_ne_self_of_simple ctx.hSimple hu_mem
    have hu_fresh : ∀ i < j, nbrs.getD i 0 ≠ u := fun i hi heq => by
      have heq' : nbrs[i]'(by wr_omega) = nbrs[j]'hj_lt := by
        dsimp only [u] at heq; rwa [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hj_lt] at heq
      have := (List.Nodup.getElem_inj_iff (incNbrList_nodup_of_simple ctx.hSimple v)).mp heq'; wr_omega
    have hhy_u_eq : (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.1.getD u 0 = hasY.getD u 0 := by
      rcases hI.hasY_bin u hu_lt with h0 | h1
      · rcases hbin u hu_lt with h0' | h1'
        · exact h0'.trans h0.symm
        · have := ((hhy u hu_lt).mp h1').1; wr_omega
      · rw [h1]; exact (hhy u hu_lt).mpr ⟨h1, fun i hi heq => absurd heq (hu_fresh i hi)⟩
    have hget_j : nbrs[j]'hj_lt = u := (List.getD_eq_getElem _ _ hj_lt).symm
    dsimp only [folioApexExpLoop]
    by_cases heu : exposed.getD u 0 ≠ 0
    · have hcond : exposed.getD u 0 ≠ 0 ∧ u < (folioApexExpLoop ctx s t v exposed hasY nbrs j).1.n ∧
          v < (folioApexExpLoop ctx s t v exposed hasY nbrs j).1.n ∧ u ≠ v := ⟨heu, by wr_omega, by wr_omega, hne_uv⟩
      rw [dite_eq_left hcond]
      by_cases hdrop : (folioApexExpLoop ctx s t v exposed hasY nbrs j).2.1.getD u 0 ≠ 0 ∧ ctx.lastNbr1.getD u 0 = t + 1
      · have hdrop_orig : hasY.getD u 0 ≠ 0 ∧ ctx.lastNbr1.getD u 0 = t + 1 := by
          rwa [hhy_u_eq] at hdrop
        rw [ite_eq_left hdrop]
        refine ⟨by simpa [ColoredGraph.delEdge, ColoredGraph.addEdge] using hn,
          by simpa [ColoredGraph.delEdge, ColoredGraph.addEdge] using hcol,
          by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
        · intro w hw
          by_cases hwu : w = u
          · subst hwu; left; rw [List.getD_eq_getElem _ _ (by simp [hlen, hw]), List.getElem_set_self]
          · rw [List.getD_eq_getElem _ _ (by simp [hlen, hw]), List.getElem_set_ne (Ne.symm hwu),
              ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hw)]; exact hbin w hw
        · intro w hw
          by_cases hwu : w = u
          · subst hwu
            rw [List.getD_eq_getElem _ _ (by simp [hlen, hw]), List.getElem_set_self]
            exact ⟨fun h => by wr_omega, fun ⟨_, hall⟩ => absurd ⟨heu, hdrop.2⟩ (hall j (Nat.lt_succ_self j) rfl)⟩
          · rw [List.getD_eq_getElem _ _ (by simp [hlen, hw]), List.getElem_set_ne (Ne.symm hwu),
              ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hw), hhy w hw]
            constructor
            · rintro ⟨hy, hall⟩; refine ⟨hy, fun i hi heq => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact hall i hlt heq
              · exact absurd heq.symm hwu
            · rintro ⟨hy, hall⟩; exact ⟨hy, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩
        · intro ed hed'
          simp only [ColoredGraph.delEdge, ColoredGraph.addEdge, Finset.mem_erase, Finset.mem_insert] at hed'
          rcases hed'.2 with rfl | hprev
          · exact Or.inl (Sym2.mem_mk_right u v)
          · exact hstar ed hprev
        · intro ed
          simp only [ColoredGraph.delEdge, ColoredGraph.addEdge, Finset.mem_erase, Finset.mem_insert, hed ed]
          have hne_ed : s(u, v) ≠ s(u, ctx.n₀) := fun h => by
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
          constructor
          · rintro ⟨hne, rfl | ⟨hes, hall⟩ | ⟨i, hi, heui, rfl⟩⟩
            · exact Or.inr ⟨j, Nat.lt_succ_self j, heu, rfl⟩
            · refine Or.inl ⟨hes, fun i hi he1 he2 hl => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact hall i hlt he1 he2 hl
              · exact hne
            · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, heui, rfl⟩
          · rintro (⟨hes, hall⟩ | ⟨i, hi, heui, rfl⟩)
            · exact ⟨hall j (Nat.lt_succ_self j) heu hdrop_orig.1 hdrop_orig.2,
                Or.inr (Or.inl ⟨hes, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩)⟩
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · have hne2 : s(nbrs.getD i 0, v) ≠ s(u, ctx.n₀) := fun h => by
                  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
                  · wr_omega
                  · have hi_mem : nbrs.getD i 0 ∈ incNbrList ctx.H v := by
                      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega)
                    have := incNbrList_lt ctx.hValid hi_mem; wr_omega
                exact ⟨hne2, Or.inr (Or.inr ⟨i, hlt, heui, rfl⟩)⟩
              · exact ⟨hne_ed, Or.inl rfl⟩
        · rw [List.take_succ_eq_append_getElem hj_lt, List.filter_append, List.filter_append,
            List.length_append, List.length_append, hget_j]
          rw [List.filter_cons, decide_eq_true heu, List.filter_cons,
            decide_eq_true ⟨heu, hdrop_orig.1, hdrop_orig.2⟩]
          simp only [List.filter_nil, ↓reduceIte, List.length_singleton]
          rw [hops]; wr_omega
      · have hdrop_orig : ¬ (hasY.getD u 0 ≠ 0 ∧ ctx.lastNbr1.getD u 0 = t + 1) := by
          rwa [← hhy_u_eq]
        rw [ite_eq_right hdrop]
        refine ⟨by simpa [ColoredGraph.addEdge] using hn, by simpa [ColoredGraph.addEdge] using hcol,
          hlen, hbin, fun w hw => ?_, ?_, fun ed => ?_, ?_⟩
        · rw [hhy w hw]
          constructor
          · rintro ⟨hy, hall⟩; refine ⟨hy, fun i hi heq => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact hall i hlt heq
            · change u = w at heq; subst heq; rintro ⟨_, hl⟩; exact hdrop_orig ⟨by wr_omega, hl⟩
          · rintro ⟨hy, hall⟩; exact ⟨hy, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩
        · intro ed hed'
          simp only [ColoredGraph.addEdge, Finset.mem_insert] at hed'
          rcases hed' with rfl | hprev
          · exact Or.inl (Sym2.mem_mk_right u v)
          · exact hstar ed hprev
        · simp only [ColoredGraph.addEdge, Finset.mem_insert, hed ed]
          constructor
          · rintro (rfl | ⟨hes, hall⟩ | ⟨i, hi, heui, rfl⟩)
            · exact Or.inr ⟨j, Nat.lt_succ_self j, heu, rfl⟩
            · refine Or.inl ⟨hes, fun i hi he1 he2 hl => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact hall i hlt he1 he2 hl
              · exact absurd ⟨he2, hl⟩ hdrop_orig
            · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, heui, rfl⟩
          · rintro (⟨hes, hall⟩ | ⟨i, hi, heui, rfl⟩)
            · exact Or.inr (Or.inl ⟨hes, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact Or.inr (Or.inr ⟨i, hlt, heui, rfl⟩)
              · exact Or.inl rfl
        · rw [List.take_succ_eq_append_getElem hj_lt, List.filter_append, List.filter_append,
            List.length_append, List.length_append, hget_j]
          have hnot_all : ¬ (exposed.getD u 0 ≠ 0 ∧ hasY.getD u 0 ≠ 0 ∧ ctx.lastNbr1.getD u 0 = t + 1) :=
            fun h => hdrop_orig h.2
          rw [List.filter_cons, decide_eq_true heu, List.filter_cons, decide_eq_false hnot_all]
          simp only [List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.length_singleton, List.length_nil]
          rw [hops]; wr_omega
    · have hcond : ¬ (exposed.getD u 0 ≠ 0 ∧ u < (folioApexExpLoop ctx s t v exposed hasY nbrs j).1.n ∧
          v < (folioApexExpLoop ctx s t v exposed hasY nbrs j).1.n ∧ u ≠ v) := fun h => heu h.1
      rw [dite_eq_right hcond]
      refine ⟨hn, hcol, hlen, hbin, fun w hw => ?_, hstar, fun ed => ?_, ?_⟩
      · rw [hhy w hw]
        constructor
        · rintro ⟨hy, hall⟩; refine ⟨hy, fun i hi heq => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hall i hlt heq
          · subst heq; rintro ⟨he1, _⟩; exact heu he1
        · rintro ⟨hy, hall⟩; exact ⟨hy, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩
      · rw [hed ed]
        constructor
        · rintro (⟨hes, hall⟩ | ⟨i, hi, heui, rfl⟩)
          · refine Or.inl ⟨hes, fun i hi he1 he2 hl => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact hall i hlt he1 he2 hl
            · exact absurd he1 heu
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, heui, rfl⟩
        · rintro (⟨hes, hall⟩ | ⟨i, hi, heui, rfl⟩)
          · exact Or.inl ⟨hes, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact Or.inr ⟨i, hlt, heui, rfl⟩
            · exact absurd heui heu
      · rw [List.take_succ_eq_append_getElem hj_lt, List.filter_append, List.filter_append,
          List.length_append, List.length_append, hget_j]
        simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, heu, false_and,
          ↓reduceIte, List.length_nil]
        wr_omega

/-- Total pure output of `folioApexSweepExpose`. -/
noncomputable def folioApexExpOut (ctx : FolioApexCompCtx) (s : ColoredGraph (ctx.a + 1)) (t v : ℕ)
    (exposed hasY nbrs : List ℕ) : ColoredGraph (ctx.a + 1) × List ℕ × ℕ :=
  let r := folioApexExpLoop ctx s t v exposed hasY nbrs nbrs.length
  if h : t + 1 < ctx.lastNbr1.getD v 0 ∧ v < r.1.n ∧ ctx.n₀ < r.1.n ∧ v ≠ ctx.n₀ then
    (r.1.addEdge h.2.1 h.2.2.1 h.2.2.2, r.2.1.set v 1, r.2.2 + 1)
  else (r.1, r.2.1, r.2.2)

/-- Correctness and potential-drop theorem for `folioApexSweepExpose` under the miss treewidth
bound. -/
theorem folioApexExpOut_preserves {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)}
    (hI : FolioApexSweepInv ctx t alive exposed hasY s) (ht : t < ctx.c - 1)
    (htw_miss : s.HasTreewidthAtMost (ctx.kDyn - 1)) :
    let v := ctx.expOrd.getD t 0
    let nbrs := incNbrList ctx.H v
    let out := folioApexExpOut ctx s t v exposed hasY nbrs
    let exposed' := exposed.set v 1
    FolioApexSweepInv ctx (t + 1) alive exposed' out.2.1 out.1 ∧
    folioApexOpPot ctx (t + 1) alive out.1 + out.2.2 + 1 ≤ folioApexOpPot ctx t alive s ∧
    folioApexDegPot ctx (t + 1) alive + nbrs.length = folioApexDegPot ctx t alive := by
  intro v nbrs out exposed'
  have hv_lt : v < ctx.n₀ := (ctx.expOrd_getD_lt_notX (by wr_omega)).1
  have hss := ctx.suffixSet_succ (by wr_omega : t < ctx.c)
  have hv_inS : v ∈ suffixSet ctx.expOrd t := hss.1 ▸ Finset.mem_insert_self ..
  have hv_notS1 : v ∉ suffixSet ctx.expOrd (t + 1) := hss.2
  have hv_alive : v ∈ folioApexAliveSet alive ctx.n₀ := hI.suffix_sub hv_inS
  have hv_exp0 : exposed.getD v 0 = 0 := by
    rcases hI.exposed_bin v hv_lt with h0 | h1
    · exact h0
    · exact absurd hv_inS ((hI.exposed_iff v hv_lt).mp h1).2
  have hv_hy0 : hasY.getD v 0 = 0 := by
    rcases hI.hasY_bin v hv_lt with h0 | h1
    · exact h0
    · have := ((hI.hasY_iff v hv_lt).mp h1).1; wr_omega
  have hloop := folioApexExpLoop_spec hI ht nbrs.length le_rfl
  wr_set r := folioApexExpLoop ctx s t v exposed hasY nbrs nbrs.length
  have hr_n : r.1.n = ctx.n₀ + 1 := hloop.1
  have hr_col : r.1.color = s.color := hloop.2.1
  have hr_len : r.2.1.length = ctx.n₀ := hloop.2.2.1
  have hstar_out : ∀ ed ∈ out.1.edges, v ∈ ed ∨ ed ∈ s.edges := by
    intro ed hed
    dsimp only [out, folioApexExpOut] at hed
    split_ifs at hed with hadd
    · simp only [ColoredGraph.addEdge, Finset.mem_insert] at hed
      rcases hed with rfl | hr
      · exact Or.inl (Sym2.mem_mk_left v ctx.n₀)
      · exact hloop.2.2.2.2.2.1 ed hr
    · exact hloop.2.2.2.2.2.1 ed hed
  have hout_n : out.1.n = ctx.n₀ + 1 := by
    dsimp only [out, folioApexExpOut]; split_ifs
    · simpa [ColoredGraph.addEdge] using hr_n
    · exact hr_n
  have hout_col : out.1.color = s.color := by
    dsimp only [out, folioApexExpOut]; split_ifs
    · simpa [ColoredGraph.addEdge] using hr_col
    · exact hr_col
  have hout_hy_len : out.2.1.length = ctx.n₀ := by
    dsimp only [out, folioApexExpOut]; split_ifs
    · rw [List.length_set]; exact hr_len
    · exact hr_len
  have hset_ne : ∀ (l : List ℕ) (w : ℕ) (val : ℕ), l.length = ctx.n₀ → w < ctx.n₀ → w ≠ v →
      (l.set v val).getD w 0 = l.getD w 0 := fun l w val hl hw hwv => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hl]; exact hw),
        List.getElem_set_ne (Ne.symm hwv), ← List.getD_eq_getElem _ _ (by rw [hl]; exact hw)]
  have hset_eq : ∀ (l : List ℕ) (val : ℕ), l.length = ctx.n₀ → (l.set v val).getD v 0 = val := fun l val hl => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hl]; exact hv_lt), List.getElem_set_self]
  have hout_hy_iff : ∀ w < ctx.n₀, out.2.1.getD w 0 = 1 ↔
      exposed'.getD w 0 = 1 ∧ t + 1 < ctx.lastNbr1.getD w 0 := by
    intro w hw
    by_cases hwv : w = v
    · subst hwv
      rw [hset_eq exposed 1 hI.exposed_len]
      dsimp only [out, folioApexExpOut]
      split_ifs with hcond
      · change (r.2.1.set v 1).getD v 0 = 1 ↔ _
        rw [hset_eq r.2.1 1 hr_len]
        exact ⟨fun _ => ⟨rfl, hcond.1⟩, fun _ => rfl⟩
      · have hnot : ¬ (t + 1 < ctx.lastNbr1.getD v 0) := fun hgt =>
          hcond ⟨hgt, by change v < r.1.n; wr_omega, by change ctx.n₀ < r.1.n; wr_omega, by wr_omega⟩
        have hr0 : r.2.1.getD v 0 = 0 := by
          rcases hloop.2.2.2.1 v hv_lt with h0 | h1
          · exact h0
          · have := ((hloop.2.2.2.2.1 v hv_lt).mp h1).1; wr_omega
        change r.2.1.getD v 0 = 1 ↔ _
        rw [hr0]
        exact ⟨fun h => by wr_omega, fun h => absurd h.2 hnot⟩
    · have hout_w : out.2.1.getD w 0 = r.2.1.getD w 0 := by
        dsimp only [out, folioApexExpOut]; split_ifs
        · exact hset_ne r.2.1 w 1 hr_len hw hwv
        · rfl
      rw [hout_w, hset_ne exposed w 1 hI.exposed_len hw hwv, hloop.2.2.2.2.1 w hw, hI.hasY_iff w hw]
      constructor
      · rintro ⟨⟨hew, hgt⟩, hall⟩
        refine ⟨hew, ?_⟩
        by_contra hnot
        have heq_t1 : ctx.lastNbr1.getD w 0 = t + 1 := by wr_omega
        have hadj : ctx.H.adj.Adj w v := ((ctx.lastNbr1_eq_succ_iff hw (by wr_omega)).mpr ⟨hgt, heq_t1⟩).1
        have hw_mem : w ∈ nbrs := ((adj_iff_mem_incNbrList (G := ctx.H)).mp hadj.symm).2
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw_mem
        exact hall i hi (List.getD_eq_getElem _ _ hi) ⟨by wr_omega, heq_t1⟩
      · rintro ⟨hew, hgt⟩
        exact ⟨⟨hew, by wr_omega⟩, fun _ _ _ ⟨_, hl⟩ => by wr_omega⟩
  have htw_out : out.1.HasTreewidthAtMost ctx.kDyn := by
    have hk1 : (ctx.kDyn - 1) + 1 = ctx.kDyn := by unfold FolioApexCompCtx.kDyn folioApexWidth; wr_omega
    rw [← hk1]
    exact folioApexColoredGraph_tw_add_star htw_miss (by rw [hout_n, hI.s_n]) (by rw [hI.s_n]; wr_omega) hstar_out
  have hInv' : FolioApexSweepInv ctx (t + 1) alive exposed' out.2.1 out.1 := by
    refine
      { alive_len := hI.alive_len
        exposed_len := by simp [exposed', hI.exposed_len]
        hasY_len := hout_hy_len
        alive_bin := hI.alive_bin
        exposed_bin := fun w hw => by
          by_cases hwv : w = v
          · subst hwv; right; exact hset_eq exposed 1 hI.exposed_len
          · rw [hset_ne exposed w 1 hI.exposed_len hw hwv]; exact hI.exposed_bin w hw
        hasY_bin := fun w hw => by
          dsimp only [out, folioApexExpOut]; split_ifs
          · by_cases hwv : w = v
            · subst hwv; right; exact hset_eq r.2.1 1 hr_len
            · rw [hset_ne r.2.1 w 1 hr_len hw hwv]; exact hloop.2.2.2.1 w hw
          · exact hloop.2.2.2.1 w hw
        t_le := by wr_omega
        x_sub := hI.x_sub
        suffix_sub := fun w hw => hI.suffix_sub (hss.1 ▸ Finset.mem_insert_of_mem hw)
        exposed_iff := fun w hw => by
          by_cases hwv : w = v
          · subst hwv; rw [hset_eq exposed 1 hI.exposed_len]; simp [hv_alive, hv_notS1]
          · rw [hset_ne exposed w 1 hI.exposed_len hw hwv, hI.exposed_iff w hw, hss.1, Finset.mem_insert]
            have hwv' : w ≠ ctx.expOrd.getD t 0 := hwv
            simp only [hwv', false_or]
        hasY_iff := hout_hy_iff
        s_n := hout_n
        s_colX := fun i => by rw [hout_col]; exact hI.s_colX i
        s_colY := by rw [hout_col]; exact hI.s_colY
        s_adj := fun a b => by
          have hout_ed : ∀ ed, ed ∈ out.1.edges ↔
              ed ∈ r.1.edges ∨ (t + 1 < ctx.lastNbr1.getD v 0 ∧ ed = s(v, ctx.n₀)) := fun ed => by
            dsimp only [out, folioApexExpOut]; split_ifs with hcond
            · simp only [ColoredGraph.addEdge, Finset.mem_insert, hcond.1, true_and]; exact or_comm
            · have hnot : ¬ (t + 1 < ctx.lastNbr1.getD v 0) := fun h =>
                hcond ⟨h, by change v < r.1.n; wr_omega, by change ctx.n₀ < r.1.n; wr_omega, by wr_omega⟩
              change ed ∈ r.1.edges ↔ _
              exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h2 => absurd h2.1 hnot)⟩
          simp only [ColoredGraph.adj, hout_ed, hloop.2.2.2.2.2.2.1]
          constructor
          · rintro ⟨hne, (⟨hes, hall⟩ | ⟨i, hi, heui, heq⟩) | ⟨hgt, heq⟩⟩
            · rcases (hI.s_adj a b).mp ⟨hne, hes⟩ with ⟨ha, hb, hea, heb, hadj⟩ | ⟨ha, rfl, hya⟩ | ⟨hb, rfl, hyb⟩
              · have hav : a ≠ v := fun h => by subst h; wr_omega
                have hbv : b ≠ v := fun h => by subst h; wr_omega
                exact Or.inl ⟨ha, hb, by rwa [hset_ne exposed a 1 hI.exposed_len ha hav],
                  by rwa [hset_ne exposed b 1 hI.exposed_len hb hbv], hadj⟩
              · have hav : a ≠ v := fun h => by subst h; wr_omega
                have hya' : out.2.1.getD a 0 = 1 := by
                  have h1 : out.2.1.getD a 0 = r.2.1.getD a 0 := by
                    dsimp only [out, folioApexExpOut]; split_ifs
                    · exact hset_ne r.2.1 a 1 hr_len ha hav
                    · rfl
                  rw [h1, hloop.2.2.2.2.1 a ha]
                  exact ⟨hya, fun i hi heqa ⟨he1, hl⟩ =>
                    hall i hi (by rwa [heqa]) (by rw [heqa]; wr_omega) (by rw [heqa]; exact hl) (by rw [heqa])⟩
                exact Or.inr (Or.inl ⟨ha, rfl, hya'⟩)
              · have hbv : b ≠ v := fun h => by subst h; wr_omega
                have hyb' : out.2.1.getD b 0 = 1 := by
                  have h1 : out.2.1.getD b 0 = r.2.1.getD b 0 := by
                    dsimp only [out, folioApexExpOut]; split_ifs
                    · exact hset_ne r.2.1 b 1 hr_len hb hbv
                    · rfl
                  rw [h1, hloop.2.2.2.2.1 b hb]
                  exact ⟨hyb, fun i hi heqb ⟨he1, hl⟩ =>
                    hall i hi (by rwa [heqb]) (by rw [heqb]; wr_omega) (by rw [heqb]; exact hl) (by rw [heqb, Sym2.eq_swap])⟩
                exact Or.inr (Or.inr ⟨hb, rfl, hyb'⟩)
            · have hu_mem : nbrs.getD i 0 ∈ incNbrList ctx.H v := by
                rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
              have hu_lt := incNbrList_lt ctx.hValid hu_mem
              have heu1 : exposed.getD (nbrs.getD i 0) 0 = 1 := (hI.exposed_bin _ hu_lt).resolve_left heui
              have hne_uv : nbrs.getD i 0 ≠ v := fun h => by rw [h] at heu1; wr_omega
              have hHadj : ctx.H.adj.Adj (nbrs.getD i 0) v :=
                ((adj_iff_mem_incNbrList (G := ctx.H)).mpr ⟨Ne.symm hne_uv, hu_mem⟩).symm
              left
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hu_lt, hv_lt, by rwa [hset_ne exposed _ 1 hI.exposed_len hu_lt hne_uv],
                  hset_eq exposed 1 hI.exposed_len, hHadj⟩
              · exact ⟨hv_lt, hu_lt, hset_eq exposed 1 hI.exposed_len,
                  by rwa [hset_ne exposed _ 1 hI.exposed_len hu_lt hne_uv], hHadj.symm⟩
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨hv_lt, rfl, (hout_hy_iff v hv_lt).mpr ⟨hset_eq exposed 1 hI.exposed_len, hgt⟩⟩)
              · exact Or.inr (Or.inr ⟨hv_lt, rfl, (hout_hy_iff v hv_lt).mpr ⟨hset_eq exposed 1 hI.exposed_len, hgt⟩⟩)
          · rintro (⟨ha, hb, hea, heb, hadj⟩ | ⟨ha, rfl, hya⟩ | ⟨hb, rfl, hyb⟩)
            · refine ⟨hadj.ne, Or.inl ?_⟩
              by_cases hav : a = v
              · subst hav
                have hbv : b ≠ v := Ne.symm hadj.ne
                rw [hset_ne exposed b 1 hI.exposed_len hb hbv] at heb
                have hb_mem : b ∈ nbrs := ((adj_iff_mem_incNbrList (G := ctx.H)).mp hadj).2
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb_mem
                exact Or.inr ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; wr_omega,
                  by rw [List.getD_eq_getElem _ _ hi, Sym2.eq_swap]⟩
              · by_cases hbv : b = v
                · subst hbv
                  rw [hset_ne exposed a 1 hI.exposed_len ha hav] at hea
                  have ha_mem : a ∈ nbrs := ((adj_iff_mem_incNbrList (G := ctx.H)).mp hadj.symm).2
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha_mem
                  exact Or.inr ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; wr_omega,
                    by rw [List.getD_eq_getElem _ _ hi]⟩
                · rw [hset_ne exposed a 1 hI.exposed_len ha hav] at hea
                  rw [hset_ne exposed b 1 hI.exposed_len hb hbv] at heb
                  refine Or.inl ⟨((hI.s_adj a b).mpr (Or.inl ⟨ha, hb, hea, heb, hadj⟩)).2,
                    fun i _ _ _ _ heq => ?_⟩
                  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
            · obtain ⟨hea, hgt⟩ := (hout_hy_iff a ha).mp hya
              by_cases hav : a = v
              · subst hav; exact ⟨by wr_omega, Or.inr ⟨hgt, rfl⟩⟩
              · rw [hset_ne exposed a 1 hI.exposed_len ha hav] at hea
                have hya0 : hasY.getD a 0 = 1 := (hI.hasY_iff a ha).mpr ⟨hea, by wr_omega⟩
                refine ⟨by wr_omega, Or.inl (Or.inl ⟨((hI.s_adj a ctx.n₀).mpr (Or.inr (Or.inl ⟨ha, rfl, hya0⟩))).2,
                  fun i _ _ _ hl heq => ?_⟩)⟩
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
                · rw [← h1] at hl; wr_omega
                · wr_omega
            · obtain ⟨heb, hgt⟩ := (hout_hy_iff b hb).mp hyb
              by_cases hbv : b = v
              · subst hbv; exact ⟨by wr_omega, Or.inr ⟨hgt, Sym2.eq_swap⟩⟩
              · rw [hset_ne exposed b 1 hI.exposed_len hb hbv] at heb
                have hyb0 : hasY.getD b 0 = 1 := (hI.hasY_iff b hb).mpr ⟨heb, by wr_omega⟩
                refine ⟨by wr_omega, Or.inl (Or.inl ⟨((hI.s_adj ctx.n₀ b).mpr (Or.inr (Or.inr ⟨hb, rfl, hyb0⟩))).2,
                  fun i _ _ _ hl heq => ?_⟩)⟩
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
                · wr_omega
                · rw [← h2] at hl; wr_omega
        folio_eq := hI.folio_eq
        s_tw := htw_out }
  -- 2. Potential drop
  let addList := nbrs.filter fun u => exposed.getD u 0 ≠ 0
  let delYList := nbrs.filter fun u => exposed.getD u 0 ≠ 0 ∧ hasY.getD u 0 ≠ 0 ∧ ctx.lastNbr1.getD u 0 = t + 1
  let addY : ℕ := if t + 1 < ctx.lastNbr1.getD v 0 then 1 else 0
  have hout_ops : out.2.2 = addList.length + delYList.length + addY := by
    have hr2 : r.2.2 = addList.length + delYList.length := by
      have h := hloop.2.2.2.2.2.2.2
      rw [List.take_length] at h; exact h
    dsimp only [out, folioApexExpOut, addY]
    by_cases hgt : t + 1 < ctx.lastNbr1.getD v 0
    · have hc : t + 1 < ctx.lastNbr1.getD v 0 ∧ v < r.1.n ∧ ctx.n₀ < r.1.n ∧ v ≠ ctx.n₀ :=
        ⟨hgt, by wr_omega, by wr_omega, by wr_omega⟩
      rw [dite_eq_left hc, ite_eq_left hgt]; change r.2.2 + 1 = _; wr_omega
    · have hc : ¬ (t + 1 < ctx.lastNbr1.getD v 0 ∧ v < r.1.n ∧ ctx.n₀ < r.1.n ∧ v ≠ ctx.n₀) := fun h => hgt h.1
      rw [dite_eq_right hc, ite_eq_right hgt]; change r.2.2 = _; wr_omega
  -- Hidden H-edges drop by at least `addList.length`
  have hHidden_drop :
      (ctx.H.edges.filter fun e => e.1 ∈ suffixSet ctx.expOrd (t + 1) ∨ e.2 ∈ suffixSet ctx.expOrd (t + 1)).length +
      addList.length ≤
      (ctx.H.edges.filter fun e => e.1 ∈ suffixSet ctx.expOrd t ∨ e.2 ∈ suffixSet ctx.expOrd t).length := by
    let P_t : ℕ × ℕ → Bool := fun e => decide (e.1 ∈ suffixSet ctx.expOrd t ∨ e.2 ∈ suffixSet ctx.expOrd t)
    let P_t1 : ℕ × ℕ → Bool := fun e => decide (e.1 ∈ suffixSet ctx.expOrd (t + 1) ∨ e.2 ∈ suffixSet ctx.expOrd (t + 1))
    let S_t := (ctx.H.edges.filter P_t).map fun e => s(e.1, e.2)
    let S_t1 := (ctx.H.edges.filter P_t1).map fun e => s(e.1, e.2)
    have hnd_t : S_t.Nodup := by
      have hsub : List.Sublist (ctx.H.edges.filter P_t) ctx.H.edges := List.filter_sublist
      exact ctx.hSimple.2.2.sublist (hsub.map _)
    have hnd_t1 : S_t1.Nodup := by
      have hsub : List.Sublist (ctx.H.edges.filter P_t1) ctx.H.edges := List.filter_sublist
      exact ctx.hSimple.2.2.sublist (hsub.map _)
    let Aset : Finset (Sym2 ℕ) := addList.toFinset.image fun u => s(u, v)
    have hsub_u : S_t1.toFinset ∪ Aset ⊆ S_t.toFinset := by
      intro ed hed
      rcases Finset.mem_union.mp hed with h1 | h2
      · rw [List.mem_toFinset] at h1 ⊢
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
        obtain ⟨heH, hP1⟩ := List.mem_filter.mp he
        refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨heH, ?_⟩, rfl⟩
        simp only [P_t, P_t1, decide_eq_true_eq] at hP1 ⊢
        exact hP1.elim (fun h => Or.inl (hss.1 ▸ Finset.mem_insert_of_mem h))
                       (fun h => Or.inr (hss.1 ▸ Finset.mem_insert_of_mem h))
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hu_n, hue⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
        have hu_lt := incNbrList_lt ctx.hValid hu_n
        have huv : u ≠ v := fun h => by rw [h] at hue; simp only [hv_exp0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true] at hue
        have hHadj : ctx.H.adj.Adj u v := ((adj_iff_mem_incNbrList (G := ctx.H)).mpr ⟨Ne.symm huv, hu_n⟩).symm
        obtain ⟨_, e, heH, hJ⟩ := hHadj
        rw [List.mem_toFinset]
        refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨heH, ?_⟩, ?_⟩
        · simp only [P_t, decide_eq_true_eq]
          rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr (h2.symm ▸ hv_inS)
          · exact Or.inl (h1.symm ▸ hv_inS)
        · rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
    have hdisj : Disjoint S_t1.toFinset Aset := by
      rw [Finset.disjoint_left]; intro ed h1 h2
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      obtain ⟨_, hP1⟩ := List.mem_filter.mp he
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h2
      obtain ⟨hu_n, hue⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
      have hu_lt := incNbrList_lt ctx.hValid hu_n
      have hue1 : exposed.getD u 0 = 1 := (hI.exposed_bin u hu_lt).resolve_left (by simpa using hue)
      have hu_notS : u ∉ suffixSet ctx.expOrd t := ((hI.exposed_iff u hu_lt).mp hue1).2
      have hu_notS1 : u ∉ suffixSet ctx.expOrd (t + 1) := fun h => hu_notS (hss.1 ▸ Finset.mem_insert_of_mem h)
      simp only [P_t1, decide_eq_true_eq] at hP1
      rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rcases hP1 with h | h; exact hu_notS1 (h1' ▸ h); exact hv_notS1 (h2' ▸ h)
      · rcases hP1 with h | h; exact hv_notS1 (h2' ▸ h); exact hu_notS1 (h1' ▸ h)
    have hcardA : Aset.card = addList.length := by
      have hinj : Set.InjOn (fun u => s(u, v)) (addList.toFinset : Set ℕ) := by
        intro a _ b _ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩; exact h1; exact h1.trans h2
      rw [Finset.card_image_of_injOn hinj,
        List.toFinset_card_of_nodup ((incNbrList_nodup_of_simple ctx.hSimple v).filter _)]
    have hle := Finset.card_le_card hsub_u
    rw [Finset.card_union_of_disjoint hdisj, hcardA,
      List.toFinset_card_of_nodup hnd_t, List.toFinset_card_of_nodup hnd_t1] at hle
    simpa [S_t, S_t1, P_t, P_t1] using hle
  -- Non-y edges rise by at most `addList.length`
  have hNonY_rise : (out.1.edges.filter fun ed => ctx.n₀ ∉ ed).card ≤
      (s.edges.filter fun ed => ctx.n₀ ∉ ed).card + addList.length := by
    let Aset : Finset (Sym2 ℕ) := addList.toFinset.image fun u => s(u, v)
    have hsub : (out.1.edges.filter fun ed => ctx.n₀ ∉ ed) ⊆
        (s.edges.filter fun ed => ctx.n₀ ∉ ed) ∪ Aset := by
      intro ed hed
      obtain ⟨h1, hn⟩ := Finset.mem_filter.mp hed
      dsimp only [out, folioApexExpOut] at h1
      have hr1 : ed ∈ r.1.edges := by
        split_ifs at h1
        · simp only [ColoredGraph.addEdge, Finset.mem_insert] at h1
          rcases h1 with rfl | hr; exact absurd (Sym2.mem_mk_right v ctx.n₀) hn; exact hr
        · exact h1
      rcases (hloop.2.2.2.2.2.2.1 ed).mp hr1 with ⟨hes, _⟩ | ⟨i, hi, heui, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hes, hn⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨nbrs.getD i 0,
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi,
            decide_eq_true heui⟩), rfl⟩)
    have hcardA : Aset.card ≤ addList.length :=
      Finset.card_image_le.trans (List.toFinset_card_le _)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by wr_omega))
  -- y-edges change by `addY - delYList.length`
  have hY_change : (out.1.edges.filter fun ed => ctx.n₀ ∈ ed).card + delYList.length ≤
      (s.edges.filter fun ed => ctx.n₀ ∈ ed).card + addY := by
    let Dset : Finset (Sym2 ℕ) := delYList.toFinset.image fun u => s(u, ctx.n₀)
    have hD_sub : Dset ⊆ s.edges.filter fun ed => ctx.n₀ ∈ ed := by
      intro ed hed
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hed
      obtain ⟨hu_n, hc⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
      simp only [decide_eq_true_eq] at hc
      have hu_lt := incNbrList_lt ctx.hValid hu_n
      have hyu1 : hasY.getD u 0 = 1 := (hI.hasY_bin u hu_lt).resolve_left hc.2.1
      exact Finset.mem_filter.mpr ⟨((hI.s_adj u ctx.n₀).mpr (Or.inr (Or.inl ⟨hu_lt, rfl, hyu1⟩))).2, by simp⟩
    have hrY_sub : (r.1.edges.filter fun ed => ctx.n₀ ∈ ed) ⊆
        (s.edges.filter fun ed => ctx.n₀ ∈ ed) \ Dset := by
      intro ed hed
      obtain ⟨h1, hn⟩ := Finset.mem_filter.mp hed
      rcases (hloop.2.2.2.2.2.2.1 ed).mp h1 with ⟨hes, hall⟩ | ⟨i, hi, _, rfl⟩
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hes, hn⟩, fun hD => ?_⟩
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hD
        obtain ⟨hu_n, hc⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
        simp only [decide_eq_true_eq] at hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu_n
        have hg : nbrs.getD i 0 = nbrs[i]'hi := List.getD_eq_getElem _ _ hi
        exact hall i hi (hg ▸ hc.1) (hg ▸ hc.2.1) (hg ▸ hc.2.2) (hg ▸ heq.symm)
      · have hu_mem : nbrs.getD i 0 ∈ incNbrList ctx.H v := by
          rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
        have hu_lt := incNbrList_lt ctx.hValid hu_mem
        dsimp only [nbrs, v, FolioApexCompCtx.n₀] at hu_lt hv_lt hn
        simp only [Sym2.mem_iff] at hn; wr_omega
    have hcardD : Dset.card = delYList.length := by
      have hinj : Set.InjOn (fun u => s(u, ctx.n₀)) (delYList.toFinset : Set ℕ) := by
        intro a _ b _ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩; exact h1; exact h1.trans h2
      rw [Finset.card_image_of_injOn hinj,
        List.toFinset_card_of_nodup ((incNbrList_nodup_of_simple ctx.hSimple v).filter _)]
    have hr_le : (r.1.edges.filter fun ed => ctx.n₀ ∈ ed).card + delYList.length ≤
        (s.edges.filter fun ed => ctx.n₀ ∈ ed).card := by
      have h1 := Finset.card_le_card hrY_sub
      rw [Finset.card_sdiff_of_subset hD_sub, hcardD] at h1
      have h2 := Finset.card_le_card hD_sub; rw [hcardD] at h2; wr_omega
    have hout_le : (out.1.edges.filter fun ed => ctx.n₀ ∈ ed).card ≤
        (r.1.edges.filter fun ed => ctx.n₀ ∈ ed).card + addY := by
      dsimp only [out, folioApexExpOut, addY]
      by_cases hgt : t + 1 < ctx.lastNbr1.getD v 0
      · have hc : t + 1 < ctx.lastNbr1.getD v 0 ∧ v < r.1.n ∧ ctx.n₀ < r.1.n ∧ v ≠ ctx.n₀ :=
          ⟨hgt, by wr_omega, by wr_omega, by wr_omega⟩
        rw [dite_eq_left hc, ite_eq_left hgt]
        have hsub : ((r.1.addEdge hc.2.1 hc.2.2.1 hc.2.2.2).edges.filter fun ed => ctx.n₀ ∈ ed) ⊆
            insert s(v, ctx.n₀) (r.1.edges.filter fun ed => ctx.n₀ ∈ ed) := by
          intro ed hed
          obtain ⟨he, hn⟩ := Finset.mem_filter.mp hed
          simp only [ColoredGraph.addEdge, Finset.mem_insert] at he
          rcases he with rfl | hr
          · exact Finset.mem_insert_self ..
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr, hn⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · have hc : ¬ (t + 1 < ctx.lastNbr1.getD v 0 ∧ v < r.1.n ∧ ctx.n₀ < r.1.n ∧ v ≠ ctx.n₀) := fun h => hgt h.1
        rw [dite_eq_right hc, ite_eq_right hgt]; exact Nat.le_add_right _ _
    wr_omega
  have hop_drop : folioApexOpPot ctx (t + 1) alive out.1 + out.2.2 + 1 ≤ folioApexOpPot ctx t alive s := by
    have haddY_le : addY ≤ 1 := by dsimp [addY]; split_ifs <;> wr_omega
    unfold folioApexOpPot
    wr_omega
  have hdeg_drop : folioApexDegPot ctx (t + 1) alive + nbrs.length = folioApexDegPot ctx t alive := by
    unfold folioApexDegPot
    rw [hss.1, Finset.sum_insert hss.2]
    dsimp only [nbrs, v]; wr_omega
  exact ⟨hInv', hop_drop, hdeg_drop⟩

/-! ## Section 3: Word-RAM procedures of the single-component sweep (`folioApexSweepMod`) -/

/-- Total maximum number of dynamic operations executed during one component sweep. -/
def folioApexSweepMaxOps (n₀ m₀ : ℕ) : ℕ :=
  4 * m₀ + 9 * n₀ + 2

/-- Total workspace (in words) required by `folioApexSweepLoop`. -/
noncomputable def folioApexSweepSpace (c₀ n₀ m₀ : ℕ) : ℕ :=
  2 + 3 * n₀ + 1 + dynTotalSpace c₀ (n₀ + 1) (folioApexSweepMaxOps n₀ m₀)

/-- Total time-credit budget of `folioApexSweepLoop`. -/
noncomputable def folioApexSweepCost (c₀ n₀ m₀ : ℕ) : ℕ :=
  c₀ * (n₀ + 2) +
  folioApexSweepMaxOps n₀ m₀ * (dynAmortizedCost c₀ (n₀ + 1) + c₀ + 150) +
  600 * m₀ + 400 * n₀ + 400

/-- Add all `X`-internal edges `(u, v)` (`u < v`, `inX[v] = 1`) for one `u ∈ X_loc`. -/
wram_def folioApexInitXEdgesVert (pAdd : ℕ) (oS, nbS, inX, b, u) {
  lo := mem[oS + u]
  hi := mem[oS + u + 1]
  for idx in lo .. hi {
    v := mem[nbS + idx]
    if u < v {
      iv := mem[inX + v]
      if iv {
        z := pAdd(b, u, v)
      }
    }
    skip
  }
  return 0
}

/-- Initialize `alive := 1`, `exposed := inX`, `hasY := 0`, initialize the dynamic MSO₂ structure,
flip the `a + 1` vertex colors, add `X`-internal edges, and add initial `(u, n₀)` edges.
Leaves `alive, exposed, hasY, b` at `h + 2, h + 2 + n0, h + 2 + 2*n0, h + 2 + 3*n0`, returning `dynEnd`. -/
wram_def folioApexSweepInit (pInit pFlip pAdd pXVert : ℕ)
    (oS, nbS, inX, xLoc, lastNbr1, n0, a, kDyn, phiAddr, phiLen, h) {
  alive := h + 2
  exposed := alive + n0
  hasY := exposed + n0
  dynHp := hasY + n0
  for i in 0 .. n0 {
    mem[alive + i] := 1
    ix := mem[inX + i]
    mem[exposed + i] := ix
    mem[hasY + i] := 0
  }
  twoM := mem[oS + n0]
  mOps := 2 * twoM + 9 * n0 + 2
  dynEnd := pInit(n0 + 1, mOps, kDyn, a + 1, phiAddr, phiLen, dynHp)
  b := mem[dynHp]
  for i in 0 .. a {
    u := mem[xLoc + i]
    z := pFlip(b, u, i)
  }
  z := pFlip(b, n0, a)
  for i in 0 .. a {
    u := mem[xLoc + i]
    z := pXVert(oS, nbS, inX, b, u)
  }
  for i in 0 .. a {
    u := mem[xLoc + i]
    lnu := mem[lastNbr1 + u]
    if 0 < lnu {
      mem[hasY + u] := 1
      z := pAdd(b, u, n0)
    }
    skip
  }
  return dynEnd
}

/-- Delete a hit exposed vertex `x < n0` and its active incident edges from the dynamic graph. -/
wram_def folioApexSweepDelete (pDel : ℕ) (oS, nbS, alive, exposed, hasY, n0, b, x) {
  mem[alive + x] := 0
  mem[exposed + x] := 0
  hy := mem[hasY + x]
  if hy {
    mem[hasY + x] := 0
    z := pDel(b, x, n0)
  }
  lo := mem[oS + x]
  hi := mem[oS + x + 1]
  for idx in lo .. hi {
    u := mem[nbS + idx]
    eu := mem[exposed + u]
    if eu {
      z := pDel(b, x, u)
    }
    skip
  }
  return 0
}

/-- Expose `v = expOrd[t]` from the hidden suffix `U_t`: add active edges `(u, v)` to exposed
neighbours, drop expired `(u, n0)` edges (`lastNbr1[u] == t + 1`), add `(v, n0)` when
`t + 1 < lastNbr1[v]`, and mark `exposed[v] := 1`. -/
wram_def folioApexSweepExpose (pAdd pDel : ℕ) (oS, nbS, exposed, hasY, lastNbr1, n0, b, t, v) {
  lo := mem[oS + v]
  hi := mem[oS + v + 1]
  t1 := t + 1
  for idx in lo .. hi {
    u := mem[nbS + idx]
    eu := mem[exposed + u]
    if eu {
      z := pAdd(b, u, v)
      hyu := mem[hasY + u]
      if hyu {
        lnu := mem[lastNbr1 + u]
        if lnu == t1 {
          mem[hasY + u] := 0
          z := pDel(b, u, n0)
        }
      }
    }
    skip
  }
  lnv := mem[lastNbr1 + v]
  if t1 < lnv {
    mem[hasY + v] := 1
    z := pAdd(b, v, n0)
  }
  mem[exposed + v] := 1
  return 0
}

/-- Full single-component suffix-quotient sweep (the apex-or-folio step of Lemma 14.1 & Lemma 11.4):
initializes the dynamic structure, runs `while t < c - 1` querying `folioApexFormula p a d`,
stops on marker hit (`x == n0`, setting `hitY := 1`), deletes irrelevant exposed hits (`x < n0`),
and exposes `expOrd[t]` on misses (`x == n0 + 1`).
Writes `(hitY, t)` at `(h, h + 1)`, leaves `alive, exposed, hasY` at `h + 2, h + 2 + n0, h + 2 + 2*n0`,
and returns the bump-allocator end pointer `dynEnd`. -/
wram_def folioApexSweepLoop (pInitStep pQuery pDelStep pExpStep : ℕ)
    (oS, nbS, inX, xLoc, expOrd, lastNbr1, n0, a, c, kDyn, phiAddr, phiLen, h) {
  dynEnd := pInitStep(oS, nbS, inX, xLoc, lastNbr1, n0, a, kDyn, phiAddr, phiLen, h)
  alive := h + 2
  exposed := alive + n0
  hasY := exposed + n0
  b := mem[hasY + n0]
  t := 0
  lim := c - 1
  hitY := 0
  while t < lim {
    x := pQuery(b)
    if x == n0 {
      hitY := 1
      lim := 0
    } else {
      if x < n0 {
        z := pDelStep(oS, nbS, alive, exposed, hasY, n0, b, x)
      } else {
        v := mem[expOrd + t]
        z := pExpStep(oS, nbS, exposed, hasY, lastNbr1, n0, b, t, v)
        t := t + 1
      }
    }
    skip
  }
  mem[h] := hitY
  mem[h + 1] := t
  return dynEnd
}

/-! ### Specifications for every procedure in `folioApexSweepMod` -/

/-- Named argument bundle for `folioApexInitXEdgesVert`. -/
structure FolioApexInitXVertArg (ctx : FolioApexCompCtx) where
  hp : ℕ
  cap : ℕ
  handle : ℕ
  state : ColoredGraph (ctx.a + 1)
  remOps : ℕ
  u : ℕ

noncomputable def folioApexInitXEdgesVertSpec (w : ℕ) (ctx : FolioApexCompCtx) (c₀ : ℕ)
    (Rep : ℕ → ℕ → ℕ → ColoredGraph (ctx.a + 1) → ℕ → Assn) :
    Spec (FolioApexInitXVertArg ctx) where
  pre := fun arg args => ⨆ (oS : ℕ) (nbS : ℕ) (inXP : ℕ),
    let nbrs := incNbrList ctx.H arg.u
    let r := initXEdgeLoop ctx arg.state arg.u nbrs nbrs.length
    ⌜args = [oS, nbS, inXP, arg.handle, arg.u] ∧
      10 < 2 ^ w ∧ arg.u < ctx.n₀ ∧ arg.u ∈ ctx.xSet ∧
      arg.state.n = ctx.n₀ + 1 ∧
      (∀ ed ∈ arg.state.edges, ∀ v ∈ ed, v ∈ ctx.xSet) ∧
      (∀ v, arg.u < v → s(arg.u, v) ∉ arg.state.edges) ∧
      r.2 ≤ arg.remOps ∧
      oS + ctx.n₀ + 1 < 2 ^ w ∧ nbS + start (incNbrList ctx.H) ctx.n₀ < 2 ^ w ∧
      inXP + ctx.n₀ < 2 ^ w⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list inXP ctx.inX *
    Rep arg.hp arg.cap arg.handle arg.state arg.remOps *
    $ ((r.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) + 65 * nbrs.length + 40 : ℕ) : ℤ)
  post := fun arg args _ => ⨆ (oS : ℕ) (nbS : ℕ) (inXP : ℕ),
    let nbrs := incNbrList ctx.H arg.u
    let r := initXEdgeLoop ctx arg.state arg.u nbrs nbrs.length
    ⌜args = [oS, nbS, inXP, arg.handle, arg.u]⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list inXP ctx.inX *
    Rep arg.hp arg.cap arg.handle r.1 (arg.remOps - r.2)

noncomputable def folioApexSweepInitSpec (w : ℕ) (ctx : FolioApexCompCtx) (c₀ : ℕ)
    (Rep : ℕ → ℕ → ℕ → ColoredGraph (ctx.a + 1) → ℕ → Assn) :
    Spec ℕ where
  pre := fun r args =>
    ⨆ (oS : ℕ) (nbS : ℕ) (inXP : ℕ) (xLocP : ℕ) (lnP : ℕ) (phiAddr : ℕ) (h : ℕ),
    let φ := folioApexFormula ctx.p ctx.a ctx.d
    let initR := folioApexInitOut ctx
    let _maxOps := folioApexSweepMaxOps ctx.n₀ ctx.m₀
    ⌜args = [oS, nbS, inXP, xLocP, lnP, ctx.n₀, ctx.a, ctx.kDyn, phiAddr, φ.encode.length, h] ∧
      10 < 2 ^ w ∧
      oS + ctx.n₀ + 1 < 2 ^ w ∧ nbS + start (incNbrList ctx.H) ctx.n₀ < 2 ^ w ∧
      inXP + ctx.n₀ < 2 ^ w ∧ xLocP + ctx.a < 2 ^ w ∧ lnP + ctx.n₀ < 2 ^ w ∧
      phiAddr + φ.encode.length < 2 ^ w ∧
      h + folioApexSweepSpace c₀ ctx.n₀ ctx.m₀ + r < 2 ^ w⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list inXP ctx.inX *
    Assn.list xLocP ctx.xLocal *
    Assn.list lnP ctx.lastNbr1 *
    Assn.list phiAddr φ.encode *
    Assn.free h (folioApexSweepSpace c₀ ctx.n₀ ctx.m₀ + r) *
    $ ((c₀ * (ctx.n₀ + 2) + initR.2.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) +
        65 * start (incNbrList ctx.H) ctx.n₀ + 160 * ctx.n₀ + 180 * ctx.a + 240 : ℕ) : ℤ)
  post := fun r args dynEnd =>
    ⨆ (oS : ℕ) (nbS : ℕ) (inXP : ℕ) (xLocP : ℕ) (lnP : ℕ) (phiAddr : ℕ) (h : ℕ) (b : ℕ),
    let φ := folioApexFormula ctx.p ctx.a ctx.d
    let initR := folioApexInitOut ctx
    let maxOps := folioApexSweepMaxOps ctx.n₀ ctx.m₀
    let dynHp := h + 2 + 3 * ctx.n₀
    ⌜args = [oS, nbS, inXP, xLocP, lnP, ctx.n₀, ctx.a, ctx.kDyn, phiAddr, φ.encode.length, h] ∧
      dynHp + 1 ≤ dynEnd ∧ dynEnd ≤ h + folioApexSweepSpace c₀ ctx.n₀ ctx.m₀⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list inXP ctx.inX *
    Assn.list xLocP ctx.xLocal *
    Assn.list lnP ctx.lastNbr1 *
    Assn.list phiAddr φ.encode *
    Assn.free h 2 *
    Assn.list (h + 2) (List.replicate ctx.n₀ 1) *
    Assn.list (h + 2 + ctx.n₀) ctx.inX *
    Assn.list (h + 2 + 2 * ctx.n₀) initR.2.1 *
    (dynHp ↦ b) *
    Rep (dynHp + 1) (dynEnd - (dynHp + 1)) b initR.1 (maxOps - initR.2.2) *
    Assn.free dynEnd r

/-- Named argument bundle for `folioApexSweepDelete`. -/
structure FolioApexDelArg (ctx : FolioApexCompCtx) where
  hp : ℕ
  cap : ℕ
  handle : ℕ
  t : ℕ
  alive : List ℕ
  exposed : List ℕ
  hasY : List ℕ
  state : ColoredGraph (ctx.a + 1)
  remOps : ℕ
  x : ℕ

noncomputable def folioApexSweepDeleteSpec (w : ℕ) (ctx : FolioApexCompCtx) (c₀ : ℕ)
    (Rep : ℕ → ℕ → ℕ → ColoredGraph (ctx.a + 1) → ℕ → Assn) :
    Spec (FolioApexDelArg ctx) where
  pre := fun arg args => ⨆ (oS : ℕ) (nbS : ℕ) (aP : ℕ) (eP : ℕ) (yP : ℕ),
    let nbrs := incNbrList ctx.H arg.x
    let out := folioApexDelOut arg.state ctx.n₀ arg.x arg.exposed arg.hasY nbrs
    ⌜args = [oS, nbS, aP, eP, yP, ctx.n₀, arg.handle, arg.x] ∧
      10 < 2 ^ w ∧
      FolioApexSweepInv ctx arg.t arg.alive arg.exposed arg.hasY arg.state ∧
      arg.x < ctx.n₀ ∧ arg.exposed.getD arg.x 0 = 1 ∧ arg.x ∉ ctx.xSet ∧
      out.2 ≤ arg.remOps ∧
      oS + ctx.n₀ + 1 < 2 ^ w ∧ nbS + start (incNbrList ctx.H) ctx.n₀ < 2 ^ w ∧
      aP + ctx.n₀ < 2 ^ w ∧ eP + ctx.n₀ < 2 ^ w ∧ yP + ctx.n₀ < 2 ^ w⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list aP arg.alive * Assn.list eP arg.exposed * Assn.list yP arg.hasY *
    Rep arg.hp arg.cap arg.handle arg.state arg.remOps *
    $ ((out.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) + 65 * nbrs.length + 80 : ℕ) : ℤ)
  post := fun arg args _ => ⨆ (oS : ℕ) (nbS : ℕ) (aP : ℕ) (eP : ℕ) (yP : ℕ),
    let nbrs := incNbrList ctx.H arg.x
    let out := folioApexDelOut arg.state ctx.n₀ arg.x arg.exposed arg.hasY nbrs
    ⌜args = [oS, nbS, aP, eP, yP, ctx.n₀, arg.handle, arg.x]⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list aP (arg.alive.set arg.x 0) *
    Assn.list eP (arg.exposed.set arg.x 0) *
    Assn.list yP (arg.hasY.set arg.x 0) *
    Rep arg.hp arg.cap arg.handle out.1 (arg.remOps - out.2)

/-- Named argument bundle for `folioApexSweepExpose`. -/
structure FolioApexExpArg (ctx : FolioApexCompCtx) where
  hp : ℕ
  cap : ℕ
  handle : ℕ
  t : ℕ
  alive : List ℕ
  exposed : List ℕ
  hasY : List ℕ
  state : ColoredGraph (ctx.a + 1)
  remOps : ℕ

noncomputable def folioApexSweepExposeSpec (w : ℕ) (ctx : FolioApexCompCtx) (c₀ : ℕ)
    (Rep : ℕ → ℕ → ℕ → ColoredGraph (ctx.a + 1) → ℕ → Assn) :
    Spec (FolioApexExpArg ctx) where
  pre := fun arg args => ⨆ (oS : ℕ) (nbS : ℕ) (eP : ℕ) (yP : ℕ) (lnP : ℕ),
    let v := ctx.expOrd.getD arg.t 0
    let nbrs := incNbrList ctx.H v
    let out := folioApexExpOut ctx arg.state arg.t v arg.exposed arg.hasY nbrs
    ⌜args = [oS, nbS, eP, yP, lnP, ctx.n₀, arg.handle, arg.t, v] ∧
      10 < 2 ^ w ∧
      FolioApexSweepInv ctx arg.t arg.alive arg.exposed arg.hasY arg.state ∧
      arg.t < ctx.c - 1 ∧
      arg.state.HasTreewidthAtMost (ctx.kDyn - 1) ∧
      out.2.2 ≤ arg.remOps ∧
      oS + ctx.n₀ + 1 < 2 ^ w ∧ nbS + start (incNbrList ctx.H) ctx.n₀ < 2 ^ w ∧
      eP + ctx.n₀ < 2 ^ w ∧ yP + ctx.n₀ < 2 ^ w ∧ lnP + ctx.n₀ < 2 ^ w⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list eP arg.exposed * Assn.list yP arg.hasY * Assn.list lnP ctx.lastNbr1 *
    Rep arg.hp arg.cap arg.handle arg.state arg.remOps *
    $ ((out.2.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) + 85 * nbrs.length + 90 : ℕ) : ℤ)
  post := fun arg args _ => ⨆ (oS : ℕ) (nbS : ℕ) (eP : ℕ) (yP : ℕ) (lnP : ℕ),
    let v := ctx.expOrd.getD arg.t 0
    let nbrs := incNbrList ctx.H v
    let out := folioApexExpOut ctx arg.state arg.t v arg.exposed arg.hasY nbrs
    ⌜args = [oS, nbS, eP, yP, lnP, ctx.n₀, arg.handle, arg.t, v]⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list eP (arg.exposed.set v 1) * Assn.list yP out.2.1 * Assn.list lnP ctx.lastNbr1 *
    Rep arg.hp arg.cap arg.handle out.1 (arg.remOps - out.2.2)

/-- Complete top-level specification of `folioApexSweepLoop` for a single component `ctx`. -/
public noncomputable def folioApexSweepLoopSpec (w : ℕ) (ctx : FolioApexCompCtx) (c₀ : ℕ) : Spec ℕ where
  pre := fun r args =>
    ⨆ (oS : ℕ) (nbS : ℕ) (inXP : ℕ) (xLocP : ℕ) (expOrdP : ℕ) (lnP : ℕ) (phiAddr : ℕ) (h : ℕ),
    let φ := folioApexFormula ctx.p ctx.a ctx.d
    ⌜args = [oS, nbS, inXP, xLocP, expOrdP, lnP, ctx.n₀, ctx.a, ctx.c, ctx.kDyn,
        phiAddr, φ.encode.length, h] ∧
      10 < 2 ^ w ∧
      oS + ctx.n₀ + 1 < 2 ^ w ∧ nbS + start (incNbrList ctx.H) ctx.n₀ < 2 ^ w ∧
      inXP + ctx.n₀ < 2 ^ w ∧ xLocP + ctx.a < 2 ^ w ∧
      expOrdP + ctx.n₀ < 2 ^ w ∧ lnP + ctx.n₀ < 2 ^ w ∧
      phiAddr + φ.encode.length < 2 ^ w ∧
      h + folioApexSweepSpace c₀ ctx.n₀ ctx.m₀ + r < 2 ^ w⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list inXP ctx.inX *
    Assn.list xLocP ctx.xLocal *
    Assn.list expOrdP (padList ctx.n₀ ctx.expOrd) *
    Assn.list lnP ctx.lastNbr1 *
    Assn.list phiAddr φ.encode *
    Assn.free h (folioApexSweepSpace c₀ ctx.n₀ ctx.m₀ + r) *
    $ (folioApexSweepCost c₀ ctx.n₀ ctx.m₀ : ℤ)
  post := fun r args dynEnd =>
    ⨆ (oS : ℕ) (nbS : ℕ) (inXP : ℕ) (xLocP : ℕ) (expOrdP : ℕ) (lnP : ℕ) (phiAddr : ℕ) (h : ℕ)
      (hitY : ℕ) (t : ℕ) (alive : List ℕ) (exposed : List ℕ) (hasY : List ℕ)
      (s : ColoredGraph (ctx.a + 1)),
    let φ := folioApexFormula ctx.p ctx.a ctx.d
    let dynHp := h + 2 + 3 * ctx.n₀
    ⌜args = [oS, nbS, inXP, xLocP, expOrdP, lnP, ctx.n₀, ctx.a, ctx.c, ctx.kDyn,
        phiAddr, φ.encode.length, h] ∧
      dynHp + 1 ≤ dynEnd ∧ dynEnd ≤ h + folioApexSweepSpace c₀ ctx.n₀ ctx.m₀ ∧
      FolioApexSweepInv ctx t alive exposed hasY s ∧
      ((hitY = 1 ∧ t < ctx.c - 1 ∧ HasApexGridMinorOff (folioApexGraphOfColored s) ctx.xSet ctx.p) ∨
       (hitY = 0 ∧ t = ctx.c - 1))⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list inXP ctx.inX *
    Assn.list xLocP ctx.xLocal *
    Assn.list expOrdP (padList ctx.n₀ ctx.expOrd) *
    Assn.list lnP ctx.lastNbr1 *
    Assn.list phiAddr φ.encode *
    (h ↦ hitY) * (h + 1 ↦ t) *
    Assn.list (h + 2) alive *
    Assn.list (h + 2 + ctx.n₀) exposed *
    Assn.list (h + 2 + 2 * ctx.n₀) hasY *
    Assn.block dynHp (dynEnd - dynHp) *
    Assn.free dynEnd r

/-! ### Verification of every procedure in `folioApexSweepMod` -/

theorem folioApexInitXEdgesVert_meets {w : ℕ} {prog : Program} {f fAdd : ℕ}
    {ctx : FolioApexCompCtx} {c₀ : ℕ} {Rep : ℕ → ℕ → ℕ → ColoredGraph (ctx.a + 1) → ℕ → Assn}
    (hp : prog.procs[f]? = some (folioApexInitXEdgesVert fAdd))
    (hAdd : Meets w prog fAdd (dynAddEdgeSpec ctx.kDyn (ctx.a + 1) c₀ Rep)) :
    Meets w prog f (folioApexInitXEdgesVertSpec w ctx c₀ Rep) := by
  sep_enter arg with h10 hu_lt hu_X hs_n hEin hno_u hrem hoS hnbS hinXP
  wr_set nbrs := incNbrList ctx.H arg.u
  wr_set lo0 := start (incNbrList ctx.H) arg.u
  sep_apply (adj_eq oS nbS ctx.n₀ (incNbrList ctx.H)).symm
  have hlo_len := length_offsets ctx.n₀ (incNbrList ctx.H)
  have hnb_len := length_targets ctx.n₀ (incNbrList ctx.H)
  have hO0 : (offsets ctx.n₀ (incNbrList ctx.H))[arg.u]'(by wr_omega) = lo0 := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets ctx.n₀ (incNbrList ctx.H))[arg.u + 1]'(by wr_omega) = lo0 + nbrs.length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
  sep_step -- lo := mem[oS + u]
  sep_step -- hi := mem[oS + u + 1]
  rw [hO0] at hlo; rw [hO1] at hhi; subst hlo hhi
  have htot_mono : ∀ j ≤ nbrs.length,
      (initXEdgeLoop ctx arg.state arg.u nbrs j).2 ≤
      (initXEdgeLoop ctx arg.state arg.u nbrs nbrs.length).2 := by
    have hstep : ∀ k, (initXEdgeLoop ctx arg.state arg.u nbrs k).2 ≤
        (initXEdgeLoop ctx arg.state arg.u nbrs (k + 1)).2 := fun k => by
      simp only [initXEdgeLoop]; split_ifs <;> dsimp <;> wr_omega
    have hle : ∀ a b, a ≤ b →
        (initXEdgeLoop ctx arg.state arg.u nbrs a).2 ≤
        (initXEdgeLoop ctx arg.state arg.u nbrs b).2 := fun a b hab => by
      induction hab with
      | refl => exact le_rfl
      | @step m _ ih => exact ih.trans (hstep m)
    exact fun j hj => hle j nbrs.length hj
  sep_for (fun idx (t : ℕ × ℕ × ℕ) =>
    let rj := initXEdgeLoop ctx arg.state arg.u nbrs (idx - lo0)
    let rtot := initXEdgeLoop ctx arg.state arg.u nbrs nbrs.length
    ⟨[oS, nbS, inXP, arg.handle, arg.u, lo0, lo0 + nbrs.length, idx, t.1, t.2.1, t.2.2],
      lo0 ≤ idx,
      (rtot.2 - rj.2) * dynAmortizedCost c₀ (ctx.n₀ + 1) + 50 * (lo0 + nbrs.length - idx) + 10,
      [Assn.list oS (offsets ctx.n₀ (incNbrList ctx.H)),
       Assn.list nbS (targets ctx.n₀ (incNbrList ctx.H)),
       Assn.list inXP ctx.inX,
       Rep arg.hp arg.cap arg.handle rj.1 (arg.remOps - rj.2)]⟩)
    with ⟨v_t, iv_t, z_t⟩
  · obtain ⟨j, rfl⟩ : ∃ j, idx = lo0 + j := ⟨idx - lo0, by wr_omega⟩
    have hj_lt : j < nbrs.length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show lo0 + j + 1 - lo0 = j + 1 by wr_omega]
    have hnbrs_len : nbrs.length = (incNbrList ctx.H arg.u).length := rfl
    have hspec := initXEdgeLoop_spec ctx arg.state arg.u hs_n hu_lt hu_X hEin hno_u j (by wr_omega)
    have hspec1 := initXEdgeLoop_spec ctx arg.state arg.u hs_n hu_lt hu_X hEin hno_u (j + 1) (by wr_omega)
    have hmono1 := htot_mono (j + 1) (by wr_omega)
    have hsu := start_succ (incNbrList ctx.H) arg.u
    have hsn := start_mono (incNbrList ctx.H) (show arg.u + 1 ≤ ctx.n₀ by wr_omega)
    have hlo_j_lt : lo0 + j < (targets ctx.n₀ (incNbrList ctx.H)).length := by
      rw [hnb_len]; dsimp only [lo0, nbrs] at *; wr_omega
    have hNB : (targets ctx.n₀ (incNbrList ctx.H))[lo0 + j]'hlo_j_lt = nbrs.getD j 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu_lt hj_lt]
    wr_set v0 := nbrs.getD j 0
    have hv_mem : v0 ∈ nbrs := by dsimp only [v0]; rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    have hv_lt : v0 < ctx.n₀ := incNbrList_lt ctx.hValid hv_mem
    sep_step -- v := mem[nbS + idx]
    rw [hNB] at hv; subst hv
    sep_step -- if u < v
    · have hinX_len : ctx.inX.length = ctx.n₀ := ctx.hInX_len
      have hinX_get : ctx.inX[v0]'(by rw [ctx.hInX_len]; exact hv_lt) = ctx.inX.getD v0 0 :=
        (List.getD_eq_getElem _ _ _).symm
      sep_step -- seq_assoc
      sep_step -- iv := mem[inX + v]
      rw [hinX_get] at hiv; subst hiv
      sep_step -- if iv
      · have hiv1 : ctx.inX.getD v0 0 = 1 := (ctx.hInX_bin v0 hv_lt).resolve_left hcond_1
        have hsj_n : (initXEdgeLoop ctx arg.state arg.u nbrs j).1.n = ctx.n₀ + 1 := hspec.1
        have hcond_d : arg.u < v0 ∧ ctx.inX.getD v0 0 = 1 ∧
            arg.u < (initXEdgeLoop ctx arg.state arg.u nbrs j).1.n ∧
            v0 < (initXEdgeLoop ctx arg.state arg.u nbrs j).1.n := ⟨hcond, hiv1, by wr_omega, by wr_omega⟩
        have hstep_eq : initXEdgeLoop ctx arg.state arg.u nbrs (j + 1) =
            ((initXEdgeLoop ctx arg.state arg.u nbrs j).1.addEdge hcond_d.2.2.1 hcond_d.2.2.2 (by wr_omega),
             (initXEdgeLoop ctx arg.state arg.u nbrs j).2 + 1) :=
          initXEdgeLoop_succ_pos ctx arg.state arg.u nbrs j hcond_d
        have hnot_mem : s(arg.u, v0) ∉ (initXEdgeLoop ctx arg.state arg.u nbrs j).1.edges := by
          intro hm
          rcases (hspec.2.2.2.1 _).mp hm with hs' | ⟨i, hi, _, _, heq⟩
          · exact hno_u v0 hcond hs'
          · have heq' : nbrs[j]'hj_lt = nbrs[i]'(by wr_omega) := by
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · dsimp only [v0] at h2; rwa [List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ (by wr_omega)] at h2
              · wr_omega
            have := (List.Nodup.getElem_inj_iff (incNbrList_nodup_of_simple ctx.hSimple arg.u)).mp heq'; wr_omega
        have htw_cur : (initXEdgeLoop ctx arg.state arg.u nbrs j).1.HasTreewidthAtMost ctx.kDyn := by
          refine folioApexColoredGraph_tw_of_edges_in_finset (S := ctx.xSet) (by wr_omega)
            (fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp (ctx.xSet_sub hx); wr_omega))
            (by rw [ctx.xSet_card]; unfold FolioApexCompCtx.kDyn folioApexWidth; wr_omega) hspec.2.2.1
        have htw_next : ((initXEdgeLoop ctx arg.state arg.u nbrs j).1.addEdge hcond_d.2.2.1 hcond_d.2.2.2 (by wr_omega)).HasTreewidthAtMost ctx.kDyn := by
          have hEin1 := hspec1.2.2.1; rw [hstep_eq] at hEin1
          refine folioApexColoredGraph_tw_of_edges_in_finset (S := ctx.xSet) (by simp [ColoredGraph.addEdge]; wr_omega)
            (fun x hx => Finset.mem_range.mpr (by simp [ColoredGraph.addEdge]; have := Finset.mem_range.mp (ctx.xSet_sub hx); wr_omega))
            (by rw [ctx.xSet_card]; unfold FolioApexCompCtx.kDyn folioApexWidth; wr_omega) hEin1
        have hrem_pos : 0 < arg.remOps - (initXEdgeLoop ctx arg.state arg.u nbrs j).2 := by
          rw [hstep_eq] at hmono1; dsimp at hmono1; wr_omega
        have hmul : ((initXEdgeLoop ctx arg.state arg.u nbrs nbrs.length).2 -
            (initXEdgeLoop ctx arg.state arg.u nbrs j).2) * dynAmortizedCost c₀ (ctx.n₀ + 1) =
          dynAmortizedCost c₀ (ctx.n₀ + 1) +
          ((initXEdgeLoop ctx arg.state arg.u nbrs nbrs.length).2 -
            ((initXEdgeLoop ctx arg.state arg.u nbrs j).2 + 1)) * dynAmortizedCost c₀ (ctx.n₀ + 1) := by
          rw [hstep_eq] at hmono1; dsimp at hmono1
          have : (initXEdgeLoop ctx arg.state arg.u nbrs nbrs.length).2 -
              (initXEdgeLoop ctx arg.state arg.u nbrs j).2 =
            1 + ((initXEdgeLoop ctx arg.state arg.u nbrs nbrs.length).2 -
              ((initXEdgeLoop ctx arg.state arg.u nbrs j).2 + 1)) := by wr_omega
          rw [this, Nat.add_mul, Nat.one_mul]
        have hcost_n : dynAmortizedCost c₀ (initXEdgeLoop ctx arg.state arg.u nbrs j).1.n =
            dynAmortizedCost c₀ (ctx.n₀ + 1) := by rw [hsj_n]
        rw [hstep_eq]
        have hsub_eq : arg.remOps - ((initXEdgeLoop ctx arg.state arg.u nbrs j).2 + 1) =
            (arg.remOps - (initXEdgeLoop ctx arg.state arg.u nbrs j).2) - 1 := by wr_omega
        sep_step from (⟨arg.hp, arg.cap, arg.handle, (initXEdgeLoop ctx arg.state arg.u nbrs j).1,
            arg.remOps - (initXEdgeLoop ctx arg.state arg.u nbrs j).2, arg.u, v0,
            hcond_d.2.2.1, hcond_d.2.2.2, by wr_omega⟩ : Dyn.DynAddArg (ctx.a + 1))
        dsimp only; rw [hsub_eq]; sep_run
        rw [hcost_n]; push_cast; ring_nf; wr_omega
      · have hstep_eq : initXEdgeLoop ctx arg.state arg.u nbrs (j + 1) =
            initXEdgeLoop ctx arg.state arg.u nbrs j :=
          initXEdgeLoop_succ_neg ctx arg.state arg.u nbrs j (fun h => by dsimp only [v0] at hcond_1; wr_omega)
        rw [hstep_eq]; sep_run
    · have hstep_eq : initXEdgeLoop ctx arg.state arg.u nbrs (j + 1) =
          initXEdgeLoop ctx arg.state arg.u nbrs j :=
        initXEdgeLoop_succ_neg ctx arg.state arg.u nbrs j (fun h => by dsimp only [v0] at hcond; wr_omega)
      rw [hstep_eq]; sep_run
  · rw [Nat.add_sub_cancel_left]
    sep_apply (adj_eq oS nbS ctx.n₀ (incNbrList ctx.H))
    sep_run
  all_goals
    simp only [Nat.sub_self, initXEdgeLoop, Nat.sub_zero]
    sep_entail

set_option maxHeartbeats 800000 in
theorem folioApexSweepInit_meets {w : ℕ} {prog : Program} {f fInit fFlip fAdd fXVert : ℕ}
    {ctx : FolioApexCompCtx} {c₀ : ℕ} {Rep : ℕ → ℕ → ℕ → ColoredGraph (ctx.a + 1) → ℕ → Assn}
    (hp : prog.procs[f]? = some (folioApexSweepInit fInit fFlip fAdd fXVert))
    (hInit : Meets w prog fInit (dynInitSpec w ctx.kDyn (ctx.a + 1) (folioApexFormula ctx.p ctx.a ctx.d) c₀ Rep))
    (hFlip : Meets w prog fFlip (dynFlipColorSpec ctx.kDyn (ctx.a + 1) c₀ Rep))
    (hAdd : Meets w prog fAdd (dynAddEdgeSpec ctx.kDyn (ctx.a + 1) c₀ Rep))
    (hXVert : Meets w prog fXVert (folioApexInitXEdgesVertSpec w ctx c₀ Rep)) :
    Meets w prog f (folioApexSweepInitSpec w ctx c₀ Rep) := by
  sep_enter r with h10 hoS hnbS hinXP hxLocP hlnP hphiP hh
  wr_set maxOps := folioApexSweepMaxOps ctx.n₀ ctx.m₀
  wr_set dynSp := 1 + dynTotalSpace c₀ (ctx.n₀ + 1) maxOps
  have hsp_eq : folioApexSweepSpace c₀ ctx.n₀ ctx.m₀ = 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + dynSp := by
    unfold folioApexSweepSpace dynSp maxOps; wr_omega
  rw [hsp_eq]
  have hsp_split : 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + dynSp + r =
      2 + (ctx.n₀ + (ctx.n₀ + (ctx.n₀ + (dynSp + r)))) := by wr_omega
  rw [hsp_split]
  sep_apply (Assn.free_add' h 2 _)
  sep_apply (Assn.free_add' (h + 2) ctx.n₀ _)
  sep_apply (Assn.free_add' (h + 2 + ctx.n₀) ctx.n₀ _)
  sep_apply (Assn.free_add' (h + 2 + ctx.n₀ + ctx.n₀) ctx.n₀ (dynSp + r))
  sep_step -- alive := h + 2
  sep_step -- exposed := alive + n0
  sep_step -- hasY := exposed + n0
  sep_step -- dynHp := hasY + n0
  try subst hexposed
  try subst hhasY
  try subst hdynHp
  -- 1. Init arrays `alive, exposed, hasY`
  let alSt (k : ℕ) : List ℕ := List.replicate k 1 ++ List.replicate (ctx.n₀ - k) 0
  let exSt (k : ℕ) : List ℕ := ctx.inX.take k ++ List.replicate (ctx.n₀ - k) 0
  sep_apply (show Assn.free (h + 2) ctx.n₀ = Assn.list (h + 2) (alSt 0) by simp [alSt, Assn.free])
  sep_apply (show Assn.free (h + 2 + ctx.n₀) ctx.n₀ = Assn.list (h + 2 + ctx.n₀) (exSt 0) by simp [exSt, Assn.free])
  sep_apply (show Assn.free (h + 2 + ctx.n₀ + ctx.n₀) ctx.n₀ = Assn.list (h + 2 + ctx.n₀ + ctx.n₀) (List.replicate ctx.n₀ 0) by rfl)
  wr_set initR := folioApexInitOut ctx
  have hinit_spec := folioApexInitOut_spec ctx
  have hinX_len : ctx.inX.length = ctx.n₀ := ctx.hInX_len
  have ha1_lt : ctx.a + 1 < 2 ^ w := by have := ctx.a_le_n0; wr_omega
  have halive_ptr : h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ = h + 2 + 3 * ctx.n₀ := by wr_omega
  sep_for (fun i (ix_t : ℕ) =>
    ⟨[oS, nbS, inXP, xLocP, lnP, ctx.n₀, ctx.a, ctx.kDyn, phiAddr, (folioApexFormula ctx.p ctx.a ctx.d).encode.length,
      h, h + 2, h + 2 + ctx.n₀, h + 2 + ctx.n₀ + ctx.n₀, h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀, i, ix_t,
      0, 0, 0, 0, 0, 0, 0],
      i ≤ ctx.n₀,
      35 * (ctx.n₀ - i) + c₀ * (ctx.n₀ + 2) + initR.2.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) +
        65 * start (incNbrList ctx.H) ctx.n₀ + 100 * ctx.n₀ + 170 * ctx.a + 170,
      [Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H),
       Assn.list inXP ctx.inX,
       Assn.list xLocP ctx.xLocal,
       Assn.list lnP ctx.lastNbr1,
       Assn.list phiAddr (folioApexFormula ctx.p ctx.a ctx.d).encode,
       Assn.free h 2,
       Assn.list (h + 2) (alSt i),
       Assn.list (h + 2 + ctx.n₀) (exSt i),
       Assn.list (h + 2 + ctx.n₀ + ctx.n₀) (List.replicate ctx.n₀ 0),
       Assn.free (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀) (dynSp + r)]⟩)
    with ix_t
  · have hal_len : (alSt i).length = ctx.n₀ := by simp [alSt]; wr_omega
    have hex_len : (exSt i).length = ctx.n₀ := by simp [exSt, hinX_len]; wr_omega
    have hhy_len : (List.replicate ctx.n₀ 0).length = ctx.n₀ := by simp
    sep_step -- mem[alive + i] := 1
    sep_step -- ix := mem[inX + i]
    subst hix
    sep_step -- mem[exposed + i] := ix
    have h1 : (alSt i).set i 1 = alSt (i + 1) := by
      unfold alSt
      rw [List.set_append, List.length_replicate, show ctx.n₀ - i = (ctx.n₀ - (i + 1)) + 1 by wr_omega,
        List.replicate_succ (n := ctx.n₀ - (i + 1)), List.replicate_succ' (n := i)]; simp
    have h2 : (exSt i).set i (ctx.inX[i]'(by rw [hinX_len]; exact hhi)) = exSt (i + 1) := by
      unfold exSt
      have htl : (ctx.inX.take i).length = i := by simp [hinX_len]; wr_omega
      rw [List.set_append, htl, ite_eq_right (Nat.lt_irrefl i), Nat.sub_self,
        show ctx.n₀ - i = (ctx.n₀ - (i + 1)) + 1 by wr_omega,
        List.replicate_succ (n := ctx.n₀ - (i + 1)), List.set_cons_zero,
        List.take_add_one, List.getElem?_eq_getElem (by rw [hinX_len]; exact hhi),
        Option.toList_some, List.append_assoc, List.cons_append, List.nil_append]
    rw [h1, h2]
    sep_step -- mem[hasY + i] := 0
  · have hal_fin : alSt ctx.n₀ = List.replicate ctx.n₀ 1 := by simp [alSt]
    have hex_fin : exSt ctx.n₀ = ctx.inX := by simp [exSt, hinX_len]
    rw [hal_fin, hex_fin]
    -- 2. Compute `maxOps = 4 * m₀ + 9 * n₀ + 2` from `mem[oS + n₀] = 2 * m₀`, then call `dynInit`
    have hmaxOps_def : maxOps = 4 * ctx.m₀ + 9 * ctx.n₀ + 2 := rfl
    have hmaxOps_le_dyn : maxOps ≤ dynTotalSpace c₀ (ctx.n₀ + 1) maxOps := by
      unfold dynTotalSpace
      have : 1 ≤ dynAmortizedCost c₀ (ctx.n₀ + 1) + c₀ + 1 := by wr_omega
      wr_nlinarith
    have hmaxOps_lt : maxOps < 2 ^ w := by
      have : dynSp = 1 + dynTotalSpace c₀ (ctx.n₀ + 1) maxOps := rfl
      wr_omega
    have htwoM_eq : start (incNbrList ctx.H) ctx.n₀ = 2 * ctx.m₀ := by
      have := start_incNbrList_eq ctx.hValid; dsimp [FolioApexCompCtx.m₀, FolioApexCompCtx.n₀] at *; wr_omega
    sep_apply (adj_eq oS nbS ctx.n₀ (incNbrList ctx.H)).symm
    have hlo_len := length_offsets ctx.n₀ (incNbrList ctx.H)
    have hO_end : (offsets ctx.n₀ (incNbrList ctx.H))[ctx.n₀]'(by wr_omega) = 2 * ctx.m₀ := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), htwoM_eq]
    sep_step -- twoM := mem[oS + n0]
    rw [hO_end] at htwoM; subst htwoM
    sep_apply (adj_eq oS nbS ctx.n₀ (incNbrList ctx.H))
    sep_step -- mOps := 2 * twoM + 9 * n0 + 2
    rw [show 2 * (2 * ctx.m₀) + 9 * ctx.n₀ + 2 = maxOps by wr_omega] at hmOps; subst hmOps
    sep_step from (ctx.n₀ + 1, maxOps, r)
    sep_step -- b := mem[dynHp]
    wr_set s_emp := ColoredGraph.empty (ctx.a + 1) (ctx.n₀ + 1)
    have hfc_all := flipXPrefix_spec ctx s_emp rfl rfl (fun _ => rfl)
    have ha_le : ctx.a ≤ ctx.n₀ := ctx.a_le_n0
    have hrem_ge : initR.2.2 ≤ maxOps := by
      have := hinit_spec.2.2.2; unfold maxOps folioApexSweepMaxOps; dsimp only [initR]; wr_omega
    -- 3. Flip colors `0 .. a - 1` on `xLocal`
    sep_for (fun i (t : ℕ × ℕ) =>
      let si := flipXPrefix ctx s_emp i
      ⟨[oS, nbS, inXP, xLocP, lnP, ctx.n₀, ctx.a, ctx.kDyn, phiAddr,
        (folioApexFormula ctx.p ctx.a ctx.d).encode.length,
        h, h + 2, h + 2 + ctx.n₀, h + 2 + ctx.n₀ + ctx.n₀, h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀,
        i, ix_t, 2 * ctx.m₀, maxOps, dynEnd, b, t.1, t.2, 0],
        i ≤ ctx.a,
        (initR.2.2 - i) * dynAmortizedCost c₀ (ctx.n₀ + 1) +
          65 * start (incNbrList ctx.H) ctx.n₀ + 20 * (ctx.a - i) + 140 * ctx.a + 110,
        [Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H),
         Assn.list inXP ctx.inX,
         Assn.list xLocP ctx.xLocal,
         Assn.list lnP ctx.lastNbr1,
         Assn.list phiAddr (folioApexFormula ctx.p ctx.a ctx.d).encode,
         Assn.free h 2,
         Assn.list (h + 2) (List.replicate ctx.n₀ 1),
         Assn.list (h + 2 + ctx.n₀) ctx.inX,
         Assn.list (h + 2 + ctx.n₀ + ctx.n₀) (List.replicate ctx.n₀ 0),
         (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ ↦ b),
         Rep (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1) (dynEnd - (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1)) b si (maxOps - i),
         Assn.free dynEnd r]⟩)
      with ⟨u_t, z_t⟩
    · have hfi := hfc_all i (by wr_omega)
      have hget : ctx.xLocal[i]'hhi = ctx.xLocal.getD i 0 := (List.getD_eq_getElem _ _ hhi).symm
      have hu_lt : ctx.xLocal.getD i 0 < ctx.n₀ :=
        ((ctx.hXLoc_iff _).mp (by rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi)).1
      have hcond_f : i < ctx.a ∧ ctx.xLocal.getD i 0 < (flipXPrefix ctx s_emp i).n := ⟨hhi, by wr_omega⟩
      have hstep_f : flipXPrefix ctx s_emp (i + 1) =
          (flipXPrefix ctx s_emp i).flipColor hcond_f.2 ⟨i, Nat.lt_succ_of_lt hhi⟩ :=
        flipXPrefix_succ_pos ctx s_emp i hcond_f
      have htw_i : (flipXPrefix ctx s_emp i).HasTreewidthAtMost ctx.kDyn :=
        folioApexColoredGraph_tw_of_edges_in_finset (S := ∅) (by wr_omega) (Finset.empty_subset _) (by simp)
          (fun ed hed => by simp [hfi.2.1] at hed)
      have hinit_ge : i + 1 ≤ initR.2.2 := by dsimp [initR, folioApexInitOut]; wr_omega
      have hcost_n : dynAmortizedCost c₀ (flipXPrefix ctx s_emp i).n =
          dynAmortizedCost c₀ (ctx.n₀ + 1) := by rw [hfi.1]
      sep_step -- u := mem[xLoc + i]
      have hu' : u = ctx.xLocal.getD i 0 := hu.trans hget; subst hu'
      rw [hstep_f, show maxOps - (i + 1) = (maxOps - i) - 1 by wr_omega]
      sep_step from (⟨h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1, dynEnd - (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1),
          b, flipXPrefix ctx s_emp i, maxOps - i, ctx.xLocal.getD i 0, hcond_f.2, ⟨i, Nat.lt_succ_of_lt hhi⟩⟩ :
          Dyn.DynFlipArg (ctx.a + 1))
      all_goals (try rw [hcost_n]; try push_cast; try ring_nf; try wr_omega)
    · -- 4. Flip color `a` on marker `n₀`
      have hfa := hfc_all ctx.a le_rfl
      have htw_a : (flipXPrefix ctx s_emp ctx.a).HasTreewidthAtMost ctx.kDyn :=
        folioApexColoredGraph_tw_of_edges_in_finset (S := ∅) (by wr_omega) (Finset.empty_subset _) (by simp)
          (fun ed hed => by simp [hfa.2.1] at hed)
      have hn0_lt : ctx.n₀ < (flipXPrefix ctx s_emp ctx.a).n := by wr_omega
      wr_set s_col := (flipXPrefix ctx s_emp ctx.a).flipColor hn0_lt ⟨ctx.a, Nat.lt_succ_self ctx.a⟩
      have hsc_n : s_col.n = ctx.n₀ + 1 := by simpa [s_col, ColoredGraph.flipColor] using hfa.1
      have hsc_e : s_col.edges = ∅ := by simpa [s_col, ColoredGraph.flipColor] using hfa.2.1
      have hinit_a1 : ctx.a + 1 ≤ initR.2.2 := by dsimp [initR, folioApexInitOut]; wr_omega
      have hcost_n : dynAmortizedCost c₀ (flipXPrefix ctx s_emp ctx.a).n =
          dynAmortizedCost c₀ (ctx.n₀ + 1) := by rw [hfa.1]
      sep_step from (⟨h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1, dynEnd - (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1),
          b, flipXPrefix ctx s_emp ctx.a, maxOps - ctx.a, ctx.n₀, hn0_lt, ⟨ctx.a, Nat.lt_succ_self ctx.a⟩⟩ :
          Dyn.DynFlipArg (ctx.a + 1))
      -- 5. Add `X`-internal edges via `folioApexInitXEdgesVert`
      rw [show maxOps - ctx.a - 1 = maxOps - (ctx.a + 1) by wr_omega]
      have hX_all := initXEdgesAll_spec ctx s_col hsc_n hsc_e
      let remDeg (k : ℕ) : ℕ :=
        ((ctx.xLocal.drop k).map fun u => (incNbrList ctx.H u).length).sum
      have hremDeg_le : remDeg 0 ≤ start (incNbrList ctx.H) ctx.n₀ := by
        simp only [remDeg, List.drop_zero]
        have hsum : (ctx.xLocal.map fun u => (incNbrList ctx.H u).length).sum =
            ∑ u ∈ ctx.xLocal.toFinset, (incNbrList ctx.H u).length := (List.sum_toFinset _ ctx.hXLoc_nd).symm
        rw [hsum, ← ctx.xSet_eq_xLocal]
        have h1 := sum_incNbrList_sub_le ctx.H ctx.hValid ctx.xSet ctx.xSet_sub
        have hst : start (incNbrList ctx.H) ctx.n₀ = 2 * ctx.H.m := by
          have := start_incNbrList_eq ctx.hValid; dsimp [FolioApexCompCtx.n₀] at *; wr_omega
        wr_omega
      have hX_mono : ∀ k ≤ ctx.a, (initXEdgesAll ctx s_col k).2 ≤ (initXEdgesAll ctx s_col ctx.a).2 := by
        have hstep : ∀ m, (initXEdgesAll ctx s_col m).2 ≤ (initXEdgesAll ctx s_col (m + 1)).2 := fun m => by
          simp only [initXEdgesAll]; wr_omega
        have hle : ∀ a b, a ≤ b → (initXEdgesAll ctx s_col a).2 ≤ (initXEdgesAll ctx s_col b).2 := fun a b hab => by
          induction hab with
          | refl => exact le_rfl
          | @step m _ ih => exact ih.trans (hstep m)
        exact fun k hk => hle k ctx.a hk
      sep_for (fun i (t : ℕ × ℕ) =>
        let rXi := initXEdgesAll ctx s_col i
        ⟨[oS, nbS, inXP, xLocP, lnP, ctx.n₀, ctx.a, ctx.kDyn, phiAddr,
          (folioApexFormula ctx.p ctx.a ctx.d).encode.length,
          h, h + 2, h + 2 + ctx.n₀, h + 2 + ctx.n₀ + ctx.n₀, h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀,
          i, ix_t, 2 * ctx.m₀, maxOps, dynEnd, b, t.1, t.2, 0],
          i ≤ ctx.a,
          (initR.2.2 - (ctx.a + 1 + rXi.2)) * dynAmortizedCost c₀ (ctx.n₀ + 1) +
            65 * remDeg i + 60 * (ctx.a - i) + 60 * ctx.a + 60,
          [Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H),
           Assn.list inXP ctx.inX,
           Assn.list xLocP ctx.xLocal,
           Assn.list lnP ctx.lastNbr1,
           Assn.list phiAddr (folioApexFormula ctx.p ctx.a ctx.d).encode,
           Assn.free h 2,
           Assn.list (h + 2) (List.replicate ctx.n₀ 1),
           Assn.list (h + 2 + ctx.n₀) ctx.inX,
           Assn.list (h + 2 + ctx.n₀ + ctx.n₀) (List.replicate ctx.n₀ 0),
           (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ ↦ b),
           Rep (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1) (dynEnd - (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1)) b
             rXi.1 (maxOps - (ctx.a + 1 + rXi.2)),
           Assn.free dynEnd r]⟩)
        with ⟨u_t, z_t⟩
      · have hXi := hX_all i (by wr_omega)
        have hlen_x : ctx.xLocal.length = ctx.a := rfl
        have hget : ctx.xLocal[i]'hhi = ctx.xLocal.getD i 0 := (List.getD_eq_getElem _ _ hhi).symm
        wr_set u0 := ctx.xLocal.getD i 0
        have hu_mem : u0 ∈ ctx.xLocal := by dsimp only [u0]; rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
        obtain ⟨hu_lt, _⟩ := (ctx.hXLoc_iff u0).mp hu_mem
        have hu_X : u0 ∈ ctx.xSet := by rw [ctx.xSet_eq_xLocal]; exact List.mem_toFinset.mpr hu_mem
        have hno_u : ∀ v, u0 < v → s(u0, v) ∉ (initXEdgesAll ctx s_col i).1.edges := fun v huv hm => by
          obtain ⟨k, hk, w, _, hkw, _, _, heq⟩ := (hXi.2.2.2.1 _).mp hm
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, _⟩
          · have h1' : ctx.xLocal[i]'hhi = ctx.xLocal[k]'(by wr_omega) := by
              dsimp only [u0] at h1; rwa [List.getD_eq_getElem _ _ hhi, List.getD_eq_getElem _ _ (by wr_omega)] at h1
            have := (List.Nodup.getElem_inj_iff ctx.hXLoc_nd).mp h1'; wr_omega
          · wr_omega
        have hdeg_step : remDeg i = (incNbrList ctx.H u0).length + remDeg (i + 1) := by
          unfold remDeg
          rw [List.drop_eq_getElem_cons hhi, List.map_cons, List.sum_cons, hget]
        have hm1 := hX_mono (i + 1) (by wr_omega)
        have hinit_x : ctx.a + 1 + (initXEdgesAll ctx s_col ctx.a).2 ≤ initR.2.2 := by
          dsimp only [initR, folioApexInitOut, s_col, s_emp]; wr_omega
        sep_step -- u := mem[xLoc + i]
        have hu' : u = ctx.xLocal.getD i 0 := hu.trans hget; subst hu'
        simp only [initXEdgesAll]
        rw [show maxOps - (ctx.a + 1 + ((initXEdgesAll ctx s_col i).2 +
            (initXEdgeLoop ctx (initXEdgesAll ctx s_col i).1 u0 (incNbrList ctx.H u0) (incNbrList ctx.H u0).length).2)) =
          (maxOps - (ctx.a + 1 + (initXEdgesAll ctx s_col i).2)) -
            (initXEdgeLoop ctx (initXEdgesAll ctx s_col i).1 u0 (incNbrList ctx.H u0) (incNbrList ctx.H u0).length).2 by wr_omega]
        rw [hdeg_step]
        have hrem_xvert : (initXEdgeLoop ctx (initXEdgesAll ctx s_col i).1 u0 (incNbrList ctx.H u0)
            (incNbrList ctx.H u0).length).2 ≤ maxOps - (ctx.a + 1 + (initXEdgesAll ctx s_col i).2) := by
          simp only [initXEdgesAll] at hm1; dsimp only [u0] at *; wr_omega
        have hXi_edges := hXi.2.2.1
        sep_step from (⟨h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1,
            dynEnd - (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1), b,
            (initXEdgesAll ctx s_col i).1, maxOps - (ctx.a + 1 + (initXEdgesAll ctx s_col i).2), u0⟩ :
            FolioApexInitXVertArg ctx)
        all_goals (dsimp only [u0] at *; try push_cast; try ring_nf; wr_omega)
      · -- 6. Add initial `(u, n₀)` edges for `u ∈ xLocal`
        wr_set rXa := initXEdgesAll ctx s_col ctx.a
        have hXa := hX_all ctx.a le_rfl
        have hY_all := initYEdgesLoop_spec ctx rXa.1 hXa.1 hXa.2.2.1
        have hY_mono : ∀ k ≤ ctx.a,
            (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) k).2.2 ≤
            (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) ctx.a).2.2 := by
          have hstep : ∀ m, (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) m).2.2 ≤
              (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) (m + 1)).2.2 := fun m => by
            simp only [initYEdgesLoop]; split_ifs
            · exact Nat.le_add_right _ 1
            · exact le_rfl
          have hle : ∀ a b, a ≤ b →
              (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) a).2.2 ≤
              (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) b).2.2 := fun a b hab => by
            induction hab with
            | refl => exact le_rfl
            | @step m _ ih => exact ih.trans (hstep m)
          exact fun k hk => hle k ctx.a hk
        have hinit_eq : initR.2.2 = ctx.a + 1 + rXa.2 +
            (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) ctx.a).2.2 := rfl
        have hln_len : ctx.lastNbr1.length = ctx.n₀ := ctx.lastNbr1_len
        sep_for (fun i (t : ℕ × ℕ × ℕ) =>
          let rYi := initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i
          ⟨[oS, nbS, inXP, xLocP, lnP, ctx.n₀, ctx.a, ctx.kDyn, phiAddr,
            (folioApexFormula ctx.p ctx.a ctx.d).encode.length,
            h, h + 2, h + 2 + ctx.n₀, h + 2 + ctx.n₀ + ctx.n₀, h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀,
            i, ix_t, 2 * ctx.m₀, maxOps, dynEnd, b, t.1, t.2.1, t.2.2],
            i ≤ ctx.a,
            (initR.2.2 - (ctx.a + 1 + rXa.2 + rYi.2.2)) * dynAmortizedCost c₀ (ctx.n₀ + 1) +
              45 * (ctx.a - i) + 30,
            [Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H),
             Assn.list inXP ctx.inX,
             Assn.list xLocP ctx.xLocal,
             Assn.list lnP ctx.lastNbr1,
             Assn.list phiAddr (folioApexFormula ctx.p ctx.a ctx.d).encode,
             Assn.free h 2,
             Assn.list (h + 2) (List.replicate ctx.n₀ 1),
             Assn.list (h + 2 + ctx.n₀) ctx.inX,
             Assn.list (h + 2 + ctx.n₀ + ctx.n₀) rYi.2.1,
             (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ ↦ b),
             Rep (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1) (dynEnd - (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1)) b
               rYi.1 (maxOps - (ctx.a + 1 + rXa.2 + rYi.2.2)),
             Assn.free dynEnd r]⟩)
          with ⟨u_t, z_t, lnu_t⟩
        · have hYi := hY_all i (by wr_omega)
          have hYi1 := hY_all (i + 1) (by wr_omega)
          have hlen_x : ctx.xLocal.length = ctx.a := rfl
          have hget : ctx.xLocal[i]'hhi = ctx.xLocal.getD i 0 := (List.getD_eq_getElem _ _ hhi).symm
          wr_set u0 := ctx.xLocal.getD i 0
          have hu_mem : u0 ∈ ctx.xLocal := by dsimp only [u0]; rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
          obtain ⟨hu_lt, _⟩ := (ctx.hXLoc_iff u0).mp hu_mem
          have hu_ln : u0 < ctx.lastNbr1.length := by rw [ctx.lastNbr1_len]; exact hu_lt
          have hln_get : ctx.lastNbr1[u0]'hu_ln = ctx.lastNbr1.getD u0 0 :=
            (List.getD_eq_getElem _ _ _).symm
          sep_step -- u := mem[xLoc + i]
          have hu' : u = ctx.xLocal.getD i 0 := hu.trans hget; subst hu'
          sep_step -- lnu := mem[lastNbr1 + u]
          rw [hln_get] at hlnu; subst hlnu
          sep_step -- if 0 < lnu
          · have hcond_y : 0 < ctx.lastNbr1.getD u0 0 ∧ u0 < (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).1.n ∧
                ctx.n₀ < (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).1.n ∧ u0 ≠ ctx.n₀ :=
              ⟨hcond, by wr_omega, by wr_omega, by wr_omega⟩
            have hstep_y : initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) (i + 1) =
                ((initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).1.addEdge hcond_y.2.1 hcond_y.2.2.1 hcond_y.2.2.2,
                 (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).2.1.set u0 1,
                 (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).2.2 + 1) :=
              initYEdgesLoop_succ_pos ctx rXa.1 (List.replicate ctx.n₀ 0) i hcond_y
            have hnot_mem : s(u0, ctx.n₀) ∉ (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).1.edges := by
              intro hm
              rcases (hYi.2.2.2.2.2.2.1 _).mp hm with h1 | ⟨k, hk, _, heq⟩
              · have := Finset.mem_range.mp (ctx.xSet_sub (hXa.2.2.1 _ h1 ctx.n₀ (by simp))); wr_omega
              · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · have h1' : ctx.xLocal[i]'hhi = ctx.xLocal[k]'(by wr_omega) := by
                    dsimp only [u0] at h1; rwa [List.getD_eq_getElem _ _ hhi, List.getD_eq_getElem _ _ (by wr_omega)] at h1
                  have := (List.Nodup.getElem_inj_iff ctx.hXLoc_nd).mp h1'; wr_omega
                · wr_omega
            have hS_sub : insert ctx.n₀ ctx.xSet ⊆ Finset.range (ctx.n₀ + 1) := by
              intro x hx; rw [Finset.mem_insert] at hx
              rcases hx with rfl | hxX
              · exact Finset.mem_range.mpr (by wr_omega)
              · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (ctx.xSet_sub hxX); wr_omega)
            have hS_card : (insert ctx.n₀ ctx.xSet).card ≤ ctx.kDyn + 1 := by
              have h1 := (Finset.card_insert_le ctx.n₀ ctx.xSet).trans (by rw [ctx.xSet_card])
              unfold FolioApexCompCtx.kDyn folioApexWidth; wr_omega
            have htw_cur : (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).1.HasTreewidthAtMost ctx.kDyn :=
              folioApexColoredGraph_tw_of_edges_in_finset (by wr_omega) (by rwa [hYi.1]) hS_card hYi.2.2.2.2.2.1
            have htw_next : ((initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).1.addEdge
                hcond_y.2.1 hcond_y.2.2.1 hcond_y.2.2.2).HasTreewidthAtMost ctx.kDyn := by
              have hEin1 := hYi1.2.2.2.2.2.1; rw [hstep_y] at hEin1
              exact folioApexColoredGraph_tw_of_edges_in_finset (by simp [ColoredGraph.addEdge]; wr_omega)
                (by simpa [ColoredGraph.addEdge, hYi.1] using hS_sub) hS_card hEin1
            have hm1 := hY_mono (i + 1) (by wr_omega)
            have hcost_n : dynAmortizedCost c₀ (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).1.n =
                dynAmortizedCost c₀ (ctx.n₀ + 1) := by rw [hYi.1]
            have hhy_i_len : (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).2.1.length = ctx.n₀ := hYi.2.2.1
            rw [hstep_y] at hm1 ⊢
            dsimp only at hm1
            have hrem_pos : 0 < maxOps - (ctx.a + 1 + rXa.2 + (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).2.2) := by
              wr_omega
            sep_step -- seq_assoc
            sep_step -- mem[hasY + u] := 1
            sep_step from (⟨h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1,
                dynEnd - (h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ + 1), b,
                (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).1,
                maxOps - (ctx.a + 1 + rXa.2 + (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).2.2),
                u0, ctx.n₀, hcond_y.2.1, hcond_y.2.2.1, hcond_y.2.2.2⟩ : Dyn.DynAddArg (ctx.a + 1))
            dsimp only
            rw [show maxOps - (ctx.a + 1 + rXa.2 + ((initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).2.2 + 1)) =
              (maxOps - (ctx.a + 1 + rXa.2 + (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i).2.2)) - 1 by wr_omega]
            sep_run
            all_goals (try rw [hcost_n]; try push_cast; try ring_nf; try wr_omega)
          · have hstep_y : initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) (i + 1) =
                initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) i :=
              initYEdgesLoop_succ_neg ctx rXa.1 (List.replicate ctx.n₀ 0) i (fun h => by dsimp only [u0] at hcond; wr_omega)
            rw [hstep_y]; sep_run
        · have h2n : h + 2 + ctx.n₀ + ctx.n₀ = h + 2 + 2 * ctx.n₀ := by wr_omega
          have h3n : h + 2 + ctx.n₀ + ctx.n₀ + ctx.n₀ = h + 2 + 3 * ctx.n₀ := by wr_omega
          rw [h3n, h2n]
          unfold folioApexSweepInitSpec; dsimp only
          rw [← hinit_eq]
          sep_run
          have hrep_eq : (initYEdgesLoop ctx rXa.1 (List.replicate ctx.n₀ 0) ctx.a).1 = (folioApexInitOut ctx).1 := rfl
          have hmax_eq : maxOps - initR.2.2 = folioApexSweepMaxOps ctx.n₀ ctx.m₀ - (folioApexInitOut ctx).2.2 := rfl
          rw [hrep_eq, hmax_eq, mul_comm]
          exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by rw [hinit_eq]; push_cast; wr_omega))
        · simp only [initYEdgesLoop, Nat.add_zero]; sep_entail
      · simp only [initXEdgesAll, Nat.add_zero]
        rw [hcost_n]
        sep_entail
    · simp only [flipXPrefix, Nat.sub_zero]
      sep_entail

set_option maxHeartbeats 800000 in
theorem folioApexSweepDelete_meets {w : ℕ} {prog : Program} {f fDel : ℕ}
    {ctx : FolioApexCompCtx} {c₀ : ℕ} {Rep : ℕ → ℕ → ℕ → ColoredGraph (ctx.a + 1) → ℕ → Assn}
    (hp : prog.procs[f]? = some (folioApexSweepDelete fDel))
    (hDel : Meets w prog fDel (dynDelEdgeSpec ctx.kDyn (ctx.a + 1) c₀ Rep)) :
    Meets w prog f (folioApexSweepDeleteSpec w ctx c₀ Rep) := by
  sep_enter arg with h10 hI hx_lt hx_exp hx_notX hrem hoS hnbS haP heP hyP
  wr_set nbrs := incNbrList ctx.H arg.x
  wr_set lo0 := start (incNbrList ctx.H) arg.x
  wr_set exposed' := arg.exposed.set arg.x 0
  wr_set hasY' := arg.hasY.set arg.x 0
  wr_set s1 := if arg.hasY.getD arg.x 0 ≠ 0 then arg.state.delEdge arg.x ctx.n₀ else arg.state
  wr_set o1 := if arg.hasY.getD arg.x 0 ≠ 0 then 1 else 0
  have hal_len : arg.alive.length = ctx.n₀ := hI.alive_len
  have hex_len : arg.exposed.length = ctx.n₀ := hI.exposed_len
  have hex'_len : exposed'.length = ctx.n₀ := by simp [exposed', hex_len]
  have hhy_len : arg.hasY.length = ctx.n₀ := hI.hasY_len
  have hhy_get : arg.hasY[arg.x]'(by rw [hI.hasY_len]; exact hx_lt) = arg.hasY.getD arg.x 0 :=
    (List.getD_eq_getElem _ _ _).symm
  sep_step -- mem[alive + x] := 0
  sep_step -- mem[exposed + x] := 0
  sep_step -- hy := mem[hasY + x]
  rw [hhy_get] at hhy; subst hhy
  have hpost_hy :
      ∀ (P : Assn),
        (⌜arg.hasY.getD arg.x 0 ≠ 0⌝ * P ≤ Assn.pure False → True) → True := fun _ _ => trivial
  -- Branch on `hasY[x] ≠ 0`
  have hDelLoop_run : ∀ (s1_cur : ColoredGraph (ctx.a + 1)) (o1_cur : ℕ),
      s1_cur = s1 → o1_cur = o1 →
      s1_cur.n = ctx.n₀ + 1 →
      s1_cur.HasTreewidthAtMost ctx.kDyn →
      (∀ u < ctx.n₀, exposed'.getD u 0 ≠ 0 → ctx.H.adj.Adj arg.x u → s(arg.x, u) ∈ s1_cur.edges) →
      True := fun _ _ _ _ _ _ _ => trivial
  have hs1_n : s1.n = ctx.n₀ + 1 := by
    dsimp only [s1]; split_ifs <;> simp [ColoredGraph.delEdge, hI.s_n]
  have hs1_tw : s1.HasTreewidthAtMost ctx.kDyn := by
    dsimp only [s1]; split_ifs
    · exact folioApexColoredGraph_tw_delEdge hI.s_tw _ _
    · exact hI.s_tw
  have hs1_edge : ∀ u < ctx.n₀, exposed'.getD u 0 ≠ 0 → ctx.H.adj.Adj arg.x u → s(arg.x, u) ∈ s1.edges := by
    intro u hu hue' hadj
    have hux : u ≠ arg.x := Ne.symm hadj.ne
    have hue : arg.exposed.getD u 0 ≠ 0 := by
      rwa [List.getD_eq_getElem _ _ (by simp [exposed', hI.exposed_len, hu]),
        List.getElem_set_ne (Ne.symm hux), ← List.getD_eq_getElem _ _ (by rw [hI.exposed_len]; exact hu)] at hue'
    have hue1 : arg.exposed.getD u 0 = 1 := (hI.exposed_bin u hu).resolve_left hue
    have hs_in : s(arg.x, u) ∈ arg.state.edges :=
      ((hI.s_adj arg.x u).mpr (Or.inl ⟨hx_lt, hu, hx_exp, hue1, hadj⟩)).2
    dsimp only [s1]; split_ifs
    · refine Finset.mem_erase.mpr ⟨fun heq => ?_, hs_in⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
    · exact hs_in
  have hhy_set0 : arg.hasY.getD arg.x 0 = 0 → arg.hasY = hasY' := fun h0 => by
    apply List.ext_getElem (by simp [hasY'])
    intro j hj1 _
    by_cases hjx : j = arg.x
    · subst hjx; rw [List.getElem_set_self, hhy_get, h0]
    · rw [List.getElem_set_ne (Ne.symm hjx)]
  have htot_mono : ∀ j ≤ nbrs.length,
      (folioApexDelLoop s1 arg.x exposed' nbrs j).2 ≤ (folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length).2 := by
    have hstep : ∀ k, (folioApexDelLoop s1 arg.x exposed' nbrs k).2 ≤ (folioApexDelLoop s1 arg.x exposed' nbrs (k + 1)).2 := fun k => by
      simp only [folioApexDelLoop]; split_ifs <;> dsimp <;> wr_omega
    have hle : ∀ a b, a ≤ b →
        (folioApexDelLoop s1 arg.x exposed' nbrs a).2 ≤ (folioApexDelLoop s1 arg.x exposed' nbrs b).2 := fun a b hab => by
      induction hab with
      | refl => exact le_rfl
      | @step m _ ih => exact ih.trans (hstep m)
    exact fun j hj => hle j nbrs.length hj
  sep_step -- if hy
  · -- Branch `hasY[x] ≠ 0`: delete `(x, n₀)`
    have hy1 : arg.hasY.getD arg.x 0 = 1 := (hI.hasY_bin arg.x hx_lt).resolve_left hcond
    have hs1_eq : s1 = arg.state.delEdge arg.x ctx.n₀ := by dsimp only [s1]; rw [ite_eq_left hcond]
    have ho1_eq : o1 = 1 := by dsimp only [o1]; rw [ite_eq_left hcond]
    have hmemY : s(arg.x, ctx.n₀) ∈ arg.state.edges :=
      ((hI.s_adj arg.x ctx.n₀).mpr (Or.inr (Or.inl ⟨hx_lt, rfl, hy1⟩))).2
    have hrem_pos : 0 < arg.remOps := by
      have : (folioApexDelOut arg.state ctx.n₀ arg.x arg.exposed arg.hasY nbrs).2 =
          o1 + (folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length).2 := rfl
      wr_omega
    have hcost_n : dynAmortizedCost c₀ arg.state.n = dynAmortizedCost c₀ (ctx.n₀ + 1) := by rw [hI.s_n]
    have hn0_lt_s : ctx.n₀ < arg.state.n := by rw [hI.s_n]; wr_omega
    have hout2 : (folioApexDelOut arg.state ctx.n₀ arg.x arg.exposed arg.hasY nbrs).2 =
        1 + (folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length).2 := by
      dsimp only [folioApexDelOut, s1]; rw [ite_eq_left hcond]
    sep_step -- seq_assoc
    sep_step -- mem[hasY + x] := 0
    sep_step from (⟨arg.hp, arg.cap, arg.handle, arg.state, arg.remOps, arg.x, ctx.n₀⟩ :
        Dyn.DynDelArg (ctx.a + 1))
    -- Run the `for` loop
    rw [← hs1_eq]
    sep_apply (adj_eq oS nbS ctx.n₀ (incNbrList ctx.H)).symm
    have hlo_len := length_offsets ctx.n₀ (incNbrList ctx.H)
    have hnb_len := length_targets ctx.n₀ (incNbrList ctx.H)
    have hO0 : (offsets ctx.n₀ (incNbrList ctx.H))[arg.x]'(by wr_omega) = lo0 := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hO1 : (offsets ctx.n₀ (incNbrList ctx.H))[arg.x + 1]'(by wr_omega) = lo0 + nbrs.length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
    sep_step -- lo := mem[oS + x]
    sep_step -- hi := mem[oS + x + 1]
    rw [hO0] at hlo; rw [hO1] at hhi; subst hlo hhi
    sep_for (fun idx (t : ℕ × ℕ × ℕ) =>
      let rj := folioApexDelLoop s1 arg.x exposed' nbrs (idx - lo0)
      let rtot := folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length
      ⟨[oS, nbS, aP, eP, yP, ctx.n₀, arg.handle, arg.x, arg.hasY.getD arg.x 0, t.1,
        lo0, lo0 + nbrs.length, idx, t.2.1, t.2.2],
        lo0 ≤ idx,
        (rtot.2 - rj.2) * dynAmortizedCost c₀ (ctx.n₀ + 1) + 50 * (lo0 + nbrs.length - idx) + 10,
        [Assn.list oS (offsets ctx.n₀ (incNbrList ctx.H)),
         Assn.list nbS (targets ctx.n₀ (incNbrList ctx.H)),
         Assn.list aP (arg.alive.set arg.x 0),
         Assn.list eP exposed',
         Assn.list yP hasY',
         Rep arg.hp arg.cap arg.handle rj.1 (arg.remOps - 1 - rj.2)]⟩)
      with ⟨z_t, u_t, eu_t⟩
    · obtain ⟨j, rfl⟩ : ∃ j, idx = lo0 + j := ⟨idx - lo0, by wr_omega⟩
      have hj_lt : j < nbrs.length := by wr_omega
      rw [Nat.add_sub_cancel_left, show lo0 + j + 1 - lo0 = j + 1 by wr_omega]
      have hspec := folioApexDelLoop_spec s1 arg.x exposed' nbrs j (by wr_omega)
      have hm1 := htot_mono (j + 1) (by wr_omega)
      have hsu := start_succ (incNbrList ctx.H) arg.x
      have hsn := start_mono (incNbrList ctx.H) (show arg.x + 1 ≤ ctx.n₀ by wr_omega)
      have hlo_j_lt : lo0 + j < (targets ctx.n₀ (incNbrList ctx.H)).length := by
        rw [hnb_len]; dsimp only [lo0, nbrs] at *; wr_omega
      have hNB : (targets ctx.n₀ (incNbrList ctx.H))[lo0 + j]'hlo_j_lt = nbrs.getD j 0 := by
        rw [← List.getD_eq_getElem _ 0, targets_getD hx_lt hj_lt]
      wr_set u0 := nbrs.getD j 0
      have hu_mem : u0 ∈ nbrs := by dsimp only [u0]; rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
      have hu_lt : u0 < ctx.n₀ := incNbrList_lt ctx.hValid hu_mem
      have hex_get : exposed'[u0]'(by simp [exposed', hI.exposed_len, hu_lt]) = exposed'.getD u0 0 :=
        (List.getD_eq_getElem _ _ _).symm
      sep_step -- u := mem[nbS + idx]
      rw [hNB] at hu; subst hu
      sep_step -- eu := mem[exposed + u]
      rw [hex_get]
      sep_step -- if eu
      · have hstep_d : folioApexDelLoop s1 arg.x exposed' nbrs (j + 1) =
            ((folioApexDelLoop s1 arg.x exposed' nbrs j).1.delEdge arg.x u0,
             (folioApexDelLoop s1 arg.x exposed' nbrs j).2 + 1) := by
          change (match ((folioApexDelLoop s1 arg.x exposed' nbrs j).1, (folioApexDelLoop s1 arg.x exposed' nbrs j).2) with
            | (sj, oj) => if exposed'.getD u0 0 ≠ 0 then (sj.delEdge arg.x u0, oj + 1) else (sj, oj)) = _
          dsimp only; rw [ite_eq_left hcond_1]
        have hux : u0 ≠ arg.x := fun h => by
          rw [h] at hcond_1
          have : exposed'.getD arg.x 0 = 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [exposed', hI.exposed_len, hx_lt]), List.getElem_set_self]
          wr_omega
        have hadj : ctx.H.adj.Adj arg.x u0 := (adj_iff_mem_incNbrList (G := ctx.H)).mpr ⟨Ne.symm hux, hu_mem⟩
        have hed_in : s(arg.x, u0) ∈ (folioApexDelLoop s1 arg.x exposed' nbrs j).1.edges := by
          rw [hspec.2.2.2.1]
          refine ⟨hs1_edge u0 hu_lt hcond_1 hadj, fun i hi _ heq => ?_⟩
          have heq' : nbrs[j]'hj_lt = nbrs[i]'(by wr_omega) := by
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
            · dsimp only [u0] at h2; rwa [List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ (by wr_omega)] at h2
            · exact absurd h2 hux
          have := (List.Nodup.getElem_inj_iff (incNbrList_nodup_of_simple ctx.hSimple arg.x)).mp heq'; wr_omega
        have htw_j := folioApexColoredGraph_tw_mono hs1_tw hspec.1 hspec.2.2.1
        have hcost_j : dynAmortizedCost c₀ (folioApexDelLoop s1 arg.x exposed' nbrs j).1.n =
            dynAmortizedCost c₀ (ctx.n₀ + 1) := by rw [hspec.1, hs1_n]
        rw [hstep_d] at hm1 ⊢
        sep_step from (⟨arg.hp, arg.cap, arg.handle, (folioApexDelLoop s1 arg.x exposed' nbrs j).1,
            arg.remOps - 1 - (folioApexDelLoop s1 arg.x exposed' nbrs j).2, arg.x, u0⟩ :
            Dyn.DynDelArg (ctx.a + 1))
        dsimp only
        rw [show arg.remOps - 1 - ((folioApexDelLoop s1 arg.x exposed' nbrs j).2 + 1) =
            (arg.remOps - 1 - (folioApexDelLoop s1 arg.x exposed' nbrs j).2) - 1 by wr_omega]
        sep_run
        all_goals (try rw [hcost_j]; try push_cast; try ring_nf; try wr_omega)
      · have hstep_d : folioApexDelLoop s1 arg.x exposed' nbrs (j + 1) = folioApexDelLoop s1 arg.x exposed' nbrs j := by
          change (match ((folioApexDelLoop s1 arg.x exposed' nbrs j).1, (folioApexDelLoop s1 arg.x exposed' nbrs j).2) with
            | (sj, oj) => if exposed'.getD u0 0 ≠ 0 then (sj.delEdge arg.x u0, oj + 1) else (sj, oj)) = _
          dsimp only; rw [ite_eq_right (by wr_omega : ¬ exposed'.getD u0 0 ≠ 0)]
        rw [hstep_d]; sep_run
    · rw [Nat.add_sub_cancel_left]
      have hout_eq : folioApexDelOut arg.state ctx.n₀ arg.x arg.exposed arg.hasY nbrs =
          ((folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length).1,
           1 + (folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length).2) := by
        dsimp only [folioApexDelOut, s1, exposed']; simp only [ite_eq_left hcond]
      unfold folioApexSweepDeleteSpec; dsimp only
      rw [hout_eq, show arg.remOps - (1 + (folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length).2) =
          arg.remOps - 1 - (folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length).2 by wr_omega]
      sep_apply (adj_eq oS nbS ctx.n₀ (incNbrList ctx.H))
      sep_run
    · simp only [Nat.sub_self, folioApexDelLoop, Nat.sub_zero]
      sep_entail
      rw [hout2, hcost_n]; push_cast; ring_nf; wr_omega
    · exact hI.s_tw
  · -- Branch `hasY[x] = 0`: skip `(x, n₀)` deletion
    have h0 : arg.hasY.getD arg.x 0 = 0 := by wr_omega
    have hnot0 : ¬ arg.hasY.getD arg.x 0 ≠ 0 := by wr_omega
    have hs1_eq : s1 = arg.state := by dsimp only [s1]; rw [ite_eq_right hnot0]
    have hout_eq : folioApexDelOut arg.state ctx.n₀ arg.x arg.exposed arg.hasY nbrs =
        ((folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length).1,
         (folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length).2) := by
      dsimp only [folioApexDelOut, s1, exposed']; simp only [ite_eq_right hnot0, Nat.zero_add]
    have hrem_b2 : (folioApexDelOut s1 ctx.n₀ arg.x arg.exposed hasY' nbrs).2 =
        (folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length).2 := by
      rw [← hhy_set0 h0, hs1_eq, hout_eq, hs1_eq]
    rw [hhy_set0 h0, ← hs1_eq]
    sep_apply (adj_eq oS nbS ctx.n₀ (incNbrList ctx.H)).symm
    have hlo_len := length_offsets ctx.n₀ (incNbrList ctx.H)
    have hnb_len := length_targets ctx.n₀ (incNbrList ctx.H)
    have hO0 : (offsets ctx.n₀ (incNbrList ctx.H))[arg.x]'(by wr_omega) = lo0 := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hO1 : (offsets ctx.n₀ (incNbrList ctx.H))[arg.x + 1]'(by wr_omega) = lo0 + nbrs.length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
    sep_step -- skip
    sep_step -- lo := mem[oS + x]
    sep_step -- hi := mem[oS + x + 1]
    rw [hO0] at hlo; subst hlo
    rw [hO1] at hhi; subst hhi
    sep_for (fun idx (t : ℕ × ℕ × ℕ) =>
      let rj := folioApexDelLoop s1 arg.x exposed' nbrs (idx - lo0)
      let rtot := folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length
      ⟨[oS, nbS, aP, eP, yP, ctx.n₀, arg.handle, arg.x, arg.hasY.getD arg.x 0, t.1,
        lo0, lo0 + nbrs.length, idx, t.2.1, t.2.2],
        lo0 ≤ idx,
        (rtot.2 - rj.2) * dynAmortizedCost c₀ (ctx.n₀ + 1) + 50 * (lo0 + nbrs.length - idx) + 10,
        [Assn.list oS (offsets ctx.n₀ (incNbrList ctx.H)),
         Assn.list nbS (targets ctx.n₀ (incNbrList ctx.H)),
         Assn.list aP (arg.alive.set arg.x 0),
         Assn.list eP exposed',
         Assn.list yP hasY',
         Rep arg.hp arg.cap arg.handle rj.1 (arg.remOps - rj.2)]⟩)
      with ⟨z_t, u_t, eu_t⟩
    · obtain ⟨j, rfl⟩ : ∃ j, idx = lo0 + j := ⟨idx - lo0, by wr_omega⟩
      have hj_lt : j < nbrs.length := by wr_omega
      rw [Nat.add_sub_cancel_left, show lo0 + j + 1 - lo0 = j + 1 by wr_omega]
      have hspec := folioApexDelLoop_spec s1 arg.x exposed' nbrs j (by wr_omega)
      have hm1 := htot_mono (j + 1) (by wr_omega)
      have hsu := start_succ (incNbrList ctx.H) arg.x
      have hsn := start_mono (incNbrList ctx.H) (show arg.x + 1 ≤ ctx.n₀ by wr_omega)
      have hlo_j_lt : lo0 + j < (targets ctx.n₀ (incNbrList ctx.H)).length := by
        rw [hnb_len]; dsimp only [lo0, nbrs] at *; wr_omega
      have hNB : (targets ctx.n₀ (incNbrList ctx.H))[lo0 + j]'hlo_j_lt = nbrs.getD j 0 := by
        rw [← List.getD_eq_getElem _ 0, targets_getD hx_lt hj_lt]
      wr_set u0 := nbrs.getD j 0
      have hu_mem : u0 ∈ nbrs := by dsimp only [u0]; rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
      have hu_lt : u0 < ctx.n₀ := incNbrList_lt ctx.hValid hu_mem
      have hex_get : exposed'[u0]'(by simp [exposed', hI.exposed_len, hu_lt]) = exposed'.getD u0 0 :=
        (List.getD_eq_getElem _ _ _).symm
      sep_step -- u := mem[nbS + idx]
      rw [hNB] at hu; subst hu
      sep_step -- eu := mem[exposed + u]
      rw [hex_get]
      sep_step -- if eu
      · have hstep_d : folioApexDelLoop s1 arg.x exposed' nbrs (j + 1) =
            ((folioApexDelLoop s1 arg.x exposed' nbrs j).1.delEdge arg.x u0,
             (folioApexDelLoop s1 arg.x exposed' nbrs j).2 + 1) := by
          change (match ((folioApexDelLoop s1 arg.x exposed' nbrs j).1, (folioApexDelLoop s1 arg.x exposed' nbrs j).2) with
            | (sj, oj) => if exposed'.getD u0 0 ≠ 0 then (sj.delEdge arg.x u0, oj + 1) else (sj, oj)) = _
          dsimp only; rw [ite_eq_left hcond_1]
        have hux : u0 ≠ arg.x := fun h => by
          rw [h] at hcond_1
          have : exposed'.getD arg.x 0 = 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [exposed', hI.exposed_len, hx_lt]), List.getElem_set_self]
          wr_omega
        have hadj : ctx.H.adj.Adj arg.x u0 := (adj_iff_mem_incNbrList (G := ctx.H)).mpr ⟨Ne.symm hux, hu_mem⟩
        have hed_in : s(arg.x, u0) ∈ (folioApexDelLoop s1 arg.x exposed' nbrs j).1.edges := by
          rw [hspec.2.2.2.1]
          refine ⟨hs1_edge u0 hu_lt hcond_1 hadj, fun i hi _ heq => ?_⟩
          have heq' : nbrs[j]'hj_lt = nbrs[i]'(by wr_omega) := by
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
            · dsimp only [u0] at h2; rwa [List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ (by wr_omega)] at h2
            · exact absurd h2 hux
          have := (List.Nodup.getElem_inj_iff (incNbrList_nodup_of_simple ctx.hSimple arg.x)).mp heq'; wr_omega
        have htw_j := folioApexColoredGraph_tw_mono hs1_tw hspec.1 hspec.2.2.1
        have hcost_j : dynAmortizedCost c₀ (folioApexDelLoop s1 arg.x exposed' nbrs j).1.n =
            dynAmortizedCost c₀ (ctx.n₀ + 1) := by rw [hspec.1, hs1_n]
        have hrem' : (folioApexDelOut arg.state ctx.n₀ arg.x arg.exposed arg.hasY nbrs).2 =
            (folioApexDelLoop s1 arg.x exposed' nbrs nbrs.length).2 := by rw [hout_eq]
        rw [hstep_d] at hm1 ⊢
        sep_step from (⟨arg.hp, arg.cap, arg.handle, (folioApexDelLoop s1 arg.x exposed' nbrs j).1,
            arg.remOps - (folioApexDelLoop s1 arg.x exposed' nbrs j).2, arg.x, u0⟩ :
            Dyn.DynDelArg (ctx.a + 1))
        dsimp only
        rw [show arg.remOps - ((folioApexDelLoop s1 arg.x exposed' nbrs j).2 + 1) =
            (arg.remOps - (folioApexDelLoop s1 arg.x exposed' nbrs j).2) - 1 by wr_omega]
        sep_run
        all_goals (try rw [hcost_j]; try push_cast; try ring_nf; try wr_omega)
      · have hstep_d : folioApexDelLoop s1 arg.x exposed' nbrs (j + 1) = folioApexDelLoop s1 arg.x exposed' nbrs j := by
          change (match ((folioApexDelLoop s1 arg.x exposed' nbrs j).1, (folioApexDelLoop s1 arg.x exposed' nbrs j).2) with
            | (sj, oj) => if exposed'.getD u0 0 ≠ 0 then (sj.delEdge arg.x u0, oj + 1) else (sj, oj)) = _
          dsimp only; rw [ite_eq_right (by wr_omega : ¬ exposed'.getD u0 0 ≠ 0)]
        rw [hstep_d]; sep_run
    · rw [Nat.add_sub_cancel_left]
      unfold folioApexSweepDeleteSpec; dsimp only
      rw [hout_eq]
      sep_apply (adj_eq oS nbS ctx.n₀ (incNbrList ctx.H))
      sep_run
    · simp only [Nat.sub_self, folioApexDelLoop, Nat.sub_zero]
      sep_entail
      rw [hrem_b2]; push_cast; ring_nf; wr_omega
    · rw [← hhy_set0 h0]

set_option maxHeartbeats 800000 in
theorem folioApexSweepExpose_meets {w : ℕ} {prog : Program} {f fAdd fDel : ℕ}
    {ctx : FolioApexCompCtx} {c₀ : ℕ} {Rep : ℕ → ℕ → ℕ → ColoredGraph (ctx.a + 1) → ℕ → Assn}
    (hp : prog.procs[f]? = some (folioApexSweepExpose fAdd fDel))
    (hAdd : Meets w prog fAdd (dynAddEdgeSpec ctx.kDyn (ctx.a + 1) c₀ Rep))
    (hDel : Meets w prog fDel (dynDelEdgeSpec ctx.kDyn (ctx.a + 1) c₀ Rep)) :
    Meets w prog f (folioApexSweepExposeSpec w ctx c₀ Rep) := by
  sep_enter arg with h10 hI ht htw_miss hrem hoS hnbS heP hyP hlnP
  wr_set v := ctx.expOrd.getD arg.t 0
  wr_set nbrs := incNbrList ctx.H v
  wr_set lo0 := start (incNbrList ctx.H) v
  have hv_lt : v < ctx.n₀ := (ctx.expOrd_getD_lt_notX (by wr_omega)).1
  have hv_inS : v ∈ suffixSet ctx.expOrd arg.t := (ctx.suffixSet_succ (t := arg.t) (by wr_omega)).1 ▸ Finset.mem_insert_self ..
  have hv_exp0 : arg.exposed.getD v 0 = 0 := by
    rcases hI.exposed_bin v hv_lt with h0 | h1
    · exact h0
    · exact absurd hv_inS ((hI.exposed_iff v hv_lt).mp h1).2
  have hv_hy0 : arg.hasY.getD v 0 = 0 := by
    rcases hI.hasY_bin v hv_lt with h0 | h1
    · exact h0
    · have := ((hI.hasY_iff v hv_lt).mp h1).1; wr_omega
  have hk1 : (ctx.kDyn - 1) + 1 = ctx.kDyn := by unfold FolioApexCompCtx.kDyn folioApexWidth; wr_omega
  sep_apply (adj_eq oS nbS ctx.n₀ (incNbrList ctx.H)).symm
  have hlo_len := length_offsets ctx.n₀ (incNbrList ctx.H)
  have hnb_len := length_targets ctx.n₀ (incNbrList ctx.H)
  have hO0 : (offsets ctx.n₀ (incNbrList ctx.H))[v]'(by wr_omega) = lo0 := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets ctx.n₀ (incNbrList ctx.H))[v + 1]'(by wr_omega) = lo0 + nbrs.length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
  have hln_len : ctx.lastNbr1.length = ctx.n₀ := ctx.lastNbr1_len
  have hex_len : arg.exposed.length = ctx.n₀ := hI.exposed_len
  have ht1_lt : arg.t + 1 < 2 ^ w := by have := ctx.c_le_n0; wr_omega
  sep_step -- lo := mem[oS + v]
  sep_step -- hi := mem[oS + v + 1]
  sep_step -- t1 := t + 1
  rw [hO0] at hlo; rw [hO1] at hhi; subst hlo hhi ht1
  wr_set out := folioApexExpOut ctx arg.state arg.t v arg.exposed arg.hasY nbrs
  have hloop_mono : ∀ j ≤ nbrs.length,
      (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 ≤ out.2.2 := by
    have hstep : ∀ k, (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs k).2.2 ≤
        (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs (k + 1)).2.2 := fun k => by
      simp only [folioApexExpLoop]; split_ifs
      · exact Nat.le_add_right _ 2
      · exact Nat.le_add_right _ 1
      · exact le_rfl
    have hle : ∀ a b, a ≤ b →
        (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs a).2.2 ≤
        (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs b).2.2 := fun a b hab => by
      induction hab with
      | refl => exact le_rfl
      | @step m _ ih => exact ih.trans (hstep m)
    have hend_out : (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs nbrs.length).2.2 ≤ out.2.2 := by
      dsimp only [out, folioApexExpOut]; split_ifs
      · exact Nat.le_add_right _ 1
      · exact le_rfl
    exact fun j hj => (hle j nbrs.length hj).trans hend_out
  sep_for (fun idx (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let rj := folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs (idx - lo0)
    ⟨[oS, nbS, eP, yP, lnP, ctx.n₀, arg.handle, arg.t, v, lo0, lo0 + nbrs.length, arg.t + 1, idx,
      t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, 0],
      lo0 ≤ idx,
      (out.2.2 - rj.2.2) * dynAmortizedCost c₀ (ctx.n₀ + 1) + 70 * (lo0 + nbrs.length - idx) + 45,
      [Assn.list oS (offsets ctx.n₀ (incNbrList ctx.H)),
       Assn.list nbS (targets ctx.n₀ (incNbrList ctx.H)),
       Assn.list eP arg.exposed,
       Assn.list yP rj.2.1,
       Assn.list lnP ctx.lastNbr1,
       Rep arg.hp arg.cap arg.handle rj.1 (arg.remOps - rj.2.2)]⟩)
    with ⟨u_t, eu_t, z_t, hyu_t, lnu_t⟩
  · obtain ⟨j, rfl⟩ : ∃ j, idx = lo0 + j := ⟨idx - lo0, by wr_omega⟩
    have hj_lt : j < nbrs.length := by wr_omega
    rw [Nat.add_sub_cancel_left, show lo0 + j + 1 - lo0 = j + 1 by wr_omega]
    have hnbrs_len : nbrs.length = (incNbrList ctx.H (ctx.expOrd.getD arg.t 0)).length := rfl
    have hspec := folioApexExpLoop_spec hI ht j (by wr_omega)
    have hm1 := hloop_mono (j + 1) (by wr_omega)
    have hsu := start_succ (incNbrList ctx.H) v
    have hsn := start_mono (incNbrList ctx.H) (show v + 1 ≤ ctx.n₀ by wr_omega)
    have hlo_j_lt : lo0 + j < (targets ctx.n₀ (incNbrList ctx.H)).length := by
      rw [hnb_len]; dsimp only [lo0, nbrs] at *; wr_omega
    have hNB : (targets ctx.n₀ (incNbrList ctx.H))[lo0 + j]'hlo_j_lt = nbrs.getD j 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hv_lt hj_lt]
    wr_set u0 := nbrs.getD j 0
    have hu_mem : u0 ∈ nbrs := by dsimp only [u0]; rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    have hu_lt : u0 < ctx.n₀ := incNbrList_lt ctx.hValid hu_mem
    have hex_get : arg.exposed[u0]'(by rw [hI.exposed_len]; exact hu_lt) = arg.exposed.getD u0 0 :=
      (List.getD_eq_getElem _ _ _).symm
    sep_step -- u := mem[nbS + idx]
    rw [hNB] at hu; subst hu
    sep_step -- eu := mem[exposed + u]
    rw [hex_get] at heu; subst heu
    sep_step -- if eu
    · have huv : u0 ≠ v := fun h => by rw [h] at hcond; wr_omega
      have hsj_n : (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).1.n = ctx.n₀ + 1 := hspec.1
      have hsj_len : (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.1.length = ctx.n₀ := hspec.2.2.1
      have hcond_e : arg.exposed.getD u0 0 ≠ 0 ∧
          u0 < (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).1.n ∧
          v < (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).1.n ∧ u0 ≠ v :=
        ⟨hcond, by wr_omega, by wr_omega, huv⟩
      have hnot_mem : s(u0, v) ∉ (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).1.edges := by
        intro hm
        rcases (hspec.2.2.2.2.2.2.1 _).mp hm with ⟨hes, _⟩ | ⟨i, hi, _, heq⟩
        · rcases (hI.s_adj u0 v).mp ⟨huv, hes⟩ with ⟨_, _, _, hev, _⟩ | ⟨_, hvn, _⟩ | ⟨_, hun, _⟩ <;> wr_omega
        · have heq' : nbrs[j]'hj_lt = nbrs[i]'(by wr_omega) := by
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · dsimp only [u0] at h1; rwa [List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ (by wr_omega)] at h1
            · exact absurd h1 huv
          have := (List.Nodup.getElem_inj_iff (incNbrList_nodup_of_simple ctx.hSimple v)).mp heq'; wr_omega
      have htw_cur : (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).1.HasTreewidthAtMost ctx.kDyn := by
        rw [← hk1]
        exact folioApexColoredGraph_tw_add_star htw_miss (by rw [hsj_n, hI.s_n]) (by rw [hI.s_n]; exact Nat.lt_succ_of_lt hv_lt) hspec.2.2.2.2.2.1
      wr_set s_added := (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).1.addEdge hcond_e.2.1 hcond_e.2.2.1 huv
      have htw_added : s_added.HasTreewidthAtMost ctx.kDyn := by
        rw [← hk1]
        refine folioApexColoredGraph_tw_add_star htw_miss (by simp [s_added, ColoredGraph.addEdge, hsj_n, hI.s_n])
          (by rw [hI.s_n]; exact Nat.lt_succ_of_lt hv_lt) fun ed hed => ?_
        simp only [s_added, ColoredGraph.addEdge, Finset.mem_insert] at hed
        rcases hed with rfl | hprev
        · exact Or.inl (Sym2.mem_mk_right u0 v)
        · exact hspec.2.2.2.2.2.1 ed hprev
      have hrem1 : (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 1 ≤ out.2.2 := by
        have hstep1 := folioApexExpLoop_succ_ops_pos ctx arg.state arg.t v arg.exposed arg.hasY nbrs j hcond_e
        wr_omega
      have hcost_j : dynAmortizedCost c₀ (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).1.n =
          dynAmortizedCost c₀ (ctx.n₀ + 1) := by rw [hsj_n]
      have hmul_1 : (out.2.2 - (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2) *
          dynAmortizedCost c₀ (ctx.n₀ + 1) =
        dynAmortizedCost c₀ (ctx.n₀ + 1) +
        (out.2.2 - ((folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 1)) *
          dynAmortizedCost c₀ (ctx.n₀ + 1) := by
        rw [show out.2.2 - (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 =
          1 + (out.2.2 - ((folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 1)) by wr_omega,
          Nat.add_mul, Nat.one_mul]
      sep_step -- seq_assoc
      sep_step from (⟨arg.hp, arg.cap, arg.handle,
          (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).1,
          arg.remOps - (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2,
          u0, v, hcond_e.2.1, hcond_e.2.2.1, huv⟩ : Dyn.DynAddArg (ctx.a + 1))
      have hhy_get : (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.1[u0]'(by rw [hsj_len]; exact hu_lt) =
          (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.1.getD u0 0 :=
        (List.getD_eq_getElem _ _ _).symm
      sep_step -- seq_assoc
      sep_step -- hyu := mem[hasY + u]
      rw [hhy_get] at hhyu; subst hhyu
      sep_step -- if hyu
      · have hln_get : ctx.lastNbr1[u0]'(by rw [ctx.lastNbr1_len]; exact hu_lt) = ctx.lastNbr1.getD u0 0 :=
          (List.getD_eq_getElem _ _ _).symm
        sep_step -- seq_assoc
        sep_step -- lnu := mem[lastNbr1 + u]
        rw [hln_get] at hlnu; subst hlnu
        sep_step -- if lnu == t1
        · have hstep_2 : folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs (j + 1) =
              (s_added.delEdge u0 ctx.n₀,
               (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.1.set u0 0,
               (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 2) :=
            folioApexExpLoop_succ_hit2 ctx arg.state arg.t v arg.exposed arg.hasY nbrs j hcond_e ⟨hcond_1, hcond_2⟩
          have hhyu1 : (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.1.getD u0 0 = 1 :=
            (hspec.2.2.2.1 u0 hu_lt).resolve_left hcond_1
          have hhyu_orig : arg.hasY.getD u0 0 = 1 := ((hspec.2.2.2.2.1 u0 hu_lt).mp hhyu1).1
          have hmemY : s(u0, ctx.n₀) ∈ s_added.edges := by
            simp only [s_added, ColoredGraph.addEdge, Finset.mem_insert]
            right
            rw [hspec.2.2.2.2.2.2.1]
            left
            refine ⟨((hI.s_adj u0 ctx.n₀).mpr (Or.inr (Or.inl ⟨hu_lt, rfl, hhyu_orig⟩))).2,
              fun i hi _ _ _ heq => ?_⟩
            have heq' : nbrs[j]'hj_lt = nbrs[i]'(by wr_omega) := by
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · dsimp only [u0] at h1; rwa [List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ (by wr_omega)] at h1
              · wr_omega
            have := (List.Nodup.getElem_inj_iff (incNbrList_nodup_of_simple ctx.hSimple v)).mp heq'; wr_omega
          have hcost_a : dynAmortizedCost c₀ s_added.n = dynAmortizedCost c₀ (ctx.n₀ + 1) := by
            simp only [s_added, ColoredGraph.addEdge, hsj_n]
          have hn0_lt_sa : ctx.n₀ < s_added.n := by
            simp only [s_added, ColoredGraph.addEdge, hsj_n]; wr_omega
          rw [hstep_2] at hm1 ⊢
          dsimp only at hm1
          have hmul_2 : (out.2.2 - ((folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 1)) *
              dynAmortizedCost c₀ (ctx.n₀ + 1) =
            dynAmortizedCost c₀ (ctx.n₀ + 1) +
            (out.2.2 - ((folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 2)) *
              dynAmortizedCost c₀ (ctx.n₀ + 1) := by
            rw [show out.2.2 - ((folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 1) =
              1 + (out.2.2 - ((folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 2)) by wr_omega,
              Nat.add_mul, Nat.one_mul]
          sep_step -- seq_assoc
          sep_step -- mem[hasY + u] := 0
          sep_step from (⟨arg.hp, arg.cap, arg.handle, s_added,
              arg.remOps - (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 - 1, u0, ctx.n₀⟩ :
              Dyn.DynDelArg (ctx.a + 1))
          dsimp only
          rw [show arg.remOps - ((folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 2) =
              (arg.remOps - (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 - 1) - 1 by wr_omega]
          sep_run
          all_goals (try rw [hcost_j]; try rw [hcost_a]; try push_cast; try ring_nf; try wr_omega)
        · have hstep_1 : folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs (j + 1) =
              (s_added, (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.1,
               (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 1) :=
            folioApexExpLoop_succ_hit1 ctx arg.state arg.t v arg.exposed arg.hasY nbrs j hcond_e (fun h => hcond_2 h.2)
          rw [hstep_1]; dsimp only
          rw [show arg.remOps - ((folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 1) =
              arg.remOps - (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 - 1 by wr_omega]
          sep_run
          all_goals (try rw [hcost_j]; try push_cast; try ring_nf; try wr_omega)
      · have hstep_1 : folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs (j + 1) =
            (s_added, (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.1,
             (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 1) :=
          folioApexExpLoop_succ_hit1 ctx arg.state arg.t v arg.exposed arg.hasY nbrs j hcond_e (fun h => h.1 hcond_1)
        rw [hstep_1]; dsimp only
        rw [show arg.remOps - ((folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 + 1) =
            arg.remOps - (folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j).2.2 - 1 by wr_omega]
        sep_run
        all_goals (try rw [hcost_j]; try push_cast; try ring_nf; try wr_omega)
    · have hstep_0 : folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs (j + 1) =
          folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs j :=
        folioApexExpLoop_succ_miss ctx arg.state arg.t v arg.exposed arg.hasY nbrs j (fun h => h.1 hcond)
      rw [hstep_0]; sep_run
  · -- Post-loop: optionally add `(v, n₀)` and set `exposed[v] := 1`
    rw [Nat.add_sub_cancel_left]
    wr_set r := folioApexExpLoop ctx arg.state arg.t v arg.exposed arg.hasY nbrs nbrs.length
    have hrend := folioApexExpLoop_spec hI ht nbrs.length le_rfl
    have hr_n : r.1.n = ctx.n₀ + 1 := hrend.1
    have hr_len : r.2.1.length = ctx.n₀ := hrend.2.2.1
    have hln_get : ctx.lastNbr1[v]'(by rw [ctx.lastNbr1_len]; exact hv_lt) = ctx.lastNbr1.getD v 0 :=
      (List.getD_eq_getElem _ _ _).symm
    sep_step -- lnv := mem[lastNbr1 + v]
    rw [hln_get] at hlnv; subst hlnv
    sep_step -- if t1 < lnv
    · have hcond_y : arg.t + 1 < ctx.lastNbr1.getD v 0 ∧ v < r.1.n ∧ ctx.n₀ < r.1.n ∧ v ≠ ctx.n₀ :=
        ⟨hcond, by wr_omega, by wr_omega, by wr_omega⟩
      have hout_eq : out = (r.1.addEdge hcond_y.2.1 hcond_y.2.2.1 hcond_y.2.2.2, r.2.1.set v 1, r.2.2 + 1) := by
        dsimp only [out, folioApexExpOut, r]; rw [dite_eq_left hcond_y]
      have hnot_mem : s(v, ctx.n₀) ∉ r.1.edges := by
        intro hm
        rcases (hrend.2.2.2.2.2.2.1 _).mp hm with ⟨hes, _⟩ | ⟨i, hi, _, heq⟩
        · rcases (hI.s_adj v ctx.n₀).mp ⟨by wr_omega, hes⟩ with ⟨_, hlt, _, _, _⟩ | ⟨_, _, hyv⟩ | ⟨hlt, _, _⟩ <;> wr_omega
        · have hu_mem : (incNbrList ctx.H (ctx.expOrd.getD arg.t 0)).getD i 0 ∈ incNbrList ctx.H v := by
            rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
          have hu_lt : (incNbrList ctx.H (ctx.expOrd.getD arg.t 0)).getD i 0 < ctx.n₀ := incNbrList_lt ctx.hValid hu_mem
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
      have htw_r : r.1.HasTreewidthAtMost ctx.kDyn := by
        rw [← hk1]
        exact folioApexColoredGraph_tw_add_star htw_miss (by rw [hr_n, hI.s_n]) (by rw [hI.s_n]; exact Nat.lt_succ_of_lt hv_lt) hrend.2.2.2.2.2.1
      have htw_out : (r.1.addEdge hcond_y.2.1 hcond_y.2.2.1 hcond_y.2.2.2).HasTreewidthAtMost ctx.kDyn := by
        rw [← hk1]
        refine folioApexColoredGraph_tw_add_star htw_miss (by simp [ColoredGraph.addEdge, hr_n, hI.s_n])
          (by rw [hI.s_n]; exact Nat.lt_succ_of_lt hv_lt) fun ed hed => ?_
        simp only [ColoredGraph.addEdge, Finset.mem_insert] at hed
        rcases hed with rfl | hr
        · exact Or.inl (Sym2.mem_mk_left v ctx.n₀)
        · exact hrend.2.2.2.2.2.1 ed hr
      have hcost_r : dynAmortizedCost c₀ r.1.n = dynAmortizedCost c₀ (ctx.n₀ + 1) := by rw [hr_n]
      have hout_eq' : folioApexExpOut ctx arg.state arg.t (ctx.expOrd.getD arg.t 0) arg.exposed arg.hasY
          (incNbrList ctx.H (ctx.expOrd.getD arg.t 0)) =
          (r.1.addEdge hcond_y.2.1 hcond_y.2.2.1 hcond_y.2.2.2, r.2.1.set v 1, r.2.2 + 1) := hout_eq
      unfold folioApexSweepExposeSpec; dsimp only
      rw [hout_eq] at hrem
      rw [hout_eq']
      dsimp only at hrem ⊢
      have hrem_pos : 0 < arg.remOps - r.2.2 := by wr_omega
      have hout_r : out.2.2 = r.2.2 + 1 := by rw [hout_eq]
      sep_step -- seq_assoc
      sep_step -- mem[hasY + v] := 1
      sep_step from (⟨arg.hp, arg.cap, arg.handle, r.1, arg.remOps - r.2.2, v, ctx.n₀,
          hcond_y.2.1, hcond_y.2.2.1, hcond_y.2.2.2⟩ : Dyn.DynAddArg (ctx.a + 1))
      sep_step -- mem[exposed + v] := 1
      sep_apply (adj_eq oS nbS ctx.n₀ (incNbrList ctx.H))
      rw [show arg.remOps - (r.2.2 + 1) = arg.remOps - r.2.2 - 1 by wr_omega]
      sep_run
      all_goals (try rw [hcost_r, hout_r]; try push_cast; try ring_nf; try wr_omega)
    · have hout_eq' : folioApexExpOut ctx arg.state arg.t (ctx.expOrd.getD arg.t 0) arg.exposed arg.hasY
          (incNbrList ctx.H (ctx.expOrd.getD arg.t 0)) = (r.1, r.2.1, r.2.2) := by
        dsimp only [folioApexExpOut, r]; rw [dite_eq_right (fun h => by dsimp only [v] at hcond; wr_omega)]
      have hout_r : out.2.2 = r.2.2 := by dsimp only [out]; rw [hout_eq']
      unfold folioApexSweepExposeSpec; dsimp only
      rw [hout_eq']
      sep_step -- skip
      sep_step -- mem[exposed + v] := 1
      sep_apply (adj_eq oS nbS ctx.n₀ (incNbrList ctx.H))
      sep_run
      rw [hout_r]; push_cast; ring_nf; wr_omega
  all_goals
    simp only [Nat.sub_self, folioApexExpLoop, Nat.sub_zero]
    try sep_entail

set_option maxHeartbeats 800000 in
theorem folioApexSweepLoop_meets {w : ℕ} {prog : Program} {f fInitStep fQuery fDelStep fExpStep : ℕ}
    {ctx : FolioApexCompCtx} {c₀ : ℕ} {Rep : ℕ → ℕ → ℕ → ColoredGraph (ctx.a + 1) → ℕ → Assn}
    (hp : prog.procs[f]? = some (folioApexSweepLoop fInitStep fQuery fDelStep fExpStep))
    (hRepBlk : ∀ hp cap b s rem, Rep hp cap b s rem ≤ Assn.block hp cap * Assn.gc)
    (hInitStep : Meets w prog fInitStep (folioApexSweepInitSpec w ctx c₀ Rep))
    (hQuery : Meets w prog fQuery (dynQuerySpec ctx.kDyn (ctx.a + 1) (folioApexFormula ctx.p ctx.a ctx.d) c₀ Rep))
    (hDelStep : Meets w prog fDelStep (folioApexSweepDeleteSpec w ctx c₀ Rep))
    (hExpStep : Meets w prog fExpStep (folioApexSweepExposeSpec w ctx c₀ Rep)) :
    Meets w prog f (folioApexSweepLoopSpec w ctx c₀) := by
  sep_enter r with h10 hoS hnbS hinXP hxLocP hexpOrdP hlnP hphiP hh
  wr_set maxOps := folioApexSweepMaxOps ctx.n₀ ctx.m₀
  wr_set initR := folioApexInitOut ctx
  have hinit := folioApexInitOut_spec ctx
  have ha_le : ctx.a ≤ ctx.n₀ := ctx.a_le_n0
  have hstart_eq : start (incNbrList ctx.H) ctx.n₀ = 2 * ctx.m₀ := by
    have := start_incNbrList_eq ctx.hValid; dsimp [FolioApexCompCtx.m₀, FolioApexCompCtx.n₀] at *; wr_omega
  have hinit_le_max : initR.2.2 + (folioApexOpPot ctx 0 (List.replicate ctx.n₀ 1) initR.1 + 1) ≤ maxOps := by
    have h1 := hinit.2.1; have h2 := hinit.2.2.2; unfold maxOps folioApexSweepMaxOps; dsimp only [initR]; wr_omega
  let stepUnit := dynAmortizedCost c₀ (ctx.n₀ + 1) + c₀ + 150
  have hcost_init :
      c₀ * (ctx.n₀ + 2) + initR.2.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) +
        65 * start (incNbrList ctx.H) ctx.n₀ + 160 * ctx.n₀ + 180 * ctx.a + 240 +
      ((folioApexOpPot ctx 0 (List.replicate ctx.n₀ 1) initR.1 + 1) * stepUnit +
        95 * folioApexDegPot ctx 0 (List.replicate ctx.n₀ 1) + 25) + 50 ≤
      folioApexSweepCost c₀ ctx.n₀ ctx.m₀ := by
    have h1 := hinit.2.1; have h2 := hinit.2.2.1; have h3 := hinit.2.2.2
    have hmul1 : initR.2.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) +
        (folioApexOpPot ctx 0 (List.replicate ctx.n₀ 1) initR.1 + 1) * stepUnit ≤
        maxOps * stepUnit := by
      have hstep_ge : dynAmortizedCost c₀ (ctx.n₀ + 1) ≤ stepUnit := by dsimp [stepUnit]; wr_omega
      calc _ ≤ initR.2.2 * stepUnit + (folioApexOpPot ctx 0 (List.replicate ctx.n₀ 1) initR.1 + 1) * stepUnit :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hstep_ge) _
        _ = (initR.2.2 + (folioApexOpPot ctx 0 (List.replicate ctx.n₀ 1) initR.1 + 1)) * stepUnit := by ring
        _ ≤ maxOps * stepUnit := Nat.mul_le_mul_right _ hinit_le_max
    unfold folioApexSweepCost; dsimp only [stepUnit, maxOps, initR] at hmul1 ⊢; wr_omega
  sep_step from r
  sep_step -- alive := h + 2
  sep_step -- exposed := alive + n0
  sep_step -- hasY := exposed + n0
  sep_step -- b := mem[hasY + n0]
  sep_step -- t := 0
  sep_step -- lim := c - 1
  sep_step -- hitY := 0
  subst hexposed hhasY hlim
  wr_set dynHp := h + 2 + 3 * ctx.n₀
  have h2n : h + 2 + ctx.n₀ + ctx.n₀ = h + 2 + 2 * ctx.n₀ := by wr_omega
  rw [h2n]
  sep_while (fun (st : ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × ColoredGraph (ctx.a + 1) × ℕ × ℕ × ℕ × ℕ) =>
    let (t, lim, hitY, alive, exposed, hasY, s, remOps, x_t, z_t, v_t) := st
    let pot := folioApexOpPot ctx t alive s
    let dpot := folioApexDegPot ctx t alive
    (⟨[oS, nbS, inXP, xLocP, expOrdP, lnP, ctx.n₀, ctx.a, ctx.c, ctx.kDyn,
      phiAddr, (folioApexFormula ctx.p ctx.a ctx.d).encode.length, h,
      dynEnd, h + 2, h + 2 + ctx.n₀, h + 2 + 2 * ctx.n₀, b, t, lim, hitY, x_t, z_t, v_t],
      FolioApexSweepInv ctx t alive exposed hasY s ∧
      ((hitY = 0 ∧ lim = ctx.c - 1 ∧ pot + 1 ≤ remOps) ∨
       (hitY = 1 ∧ lim = 0 ∧ t < ctx.c - 1 ∧ HasApexGridMinorOff (folioApexGraphOfColored s) ctx.xSet ctx.p)),
      (if hitY = 0 then (pot + 1) * stepUnit + 95 * dpot else 0) + 25,
      [Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H),
       Assn.list inXP ctx.inX,
       Assn.list xLocP ctx.xLocal,
       Assn.list expOrdP (padList ctx.n₀ ctx.expOrd),
       Assn.list lnP ctx.lastNbr1,
       Assn.list phiAddr (folioApexFormula ctx.p ctx.a ctx.d).encode,
       Assn.free h 2,
       Assn.list (h + 2) alive,
       Assn.list (h + 2 + ctx.n₀) exposed,
       Assn.list (h + 2 + 2 * ctx.n₀) hasY,
       (dynHp ↦ b),
       Rep (dynHp + 1) (dynEnd - (dynHp + 1)) b s remOps,
       Assn.free dynEnd r]⟩ : SInv))
    (fun st => if st.2.2.1 = 0 then folioApexOpPot ctx st.1 st.2.2.2.1 st.2.2.2.2.2.2.1 + 1 else 0)
    from (0, ctx.c - 1, 0, List.replicate ctx.n₀ 1, ctx.inX, initR.2.1, initR.1,
        maxOps - initR.2.2, 0, 0, 0)
    with ⟨t, lim, hitY, alive, exposed, hasY, s, remOps, x_t, z_t, v_t⟩
  · -- Loop body (`t < lim`, hence `hitY = 0 ∧ lim = c - 1 ∧ t < c - 1`)
    rcases hinv_1 with ⟨rfl, rfl, hrem_pot⟩ | ⟨rfl, rfl, _, _⟩
    · simp only [↓reduceIte]
      have hrem_pos : 0 < remOps := by wr_omega
      have htw_s : s.HasTreewidthAtMost ctx.kDyn := hinv.s_tw
      have hcost_q : dynAmortizedCost c₀ s.n = dynAmortizedCost c₀ (ctx.n₀ + 1) := by rw [hinv.s_n]
      sep_step from (⟨dynHp + 1, dynEnd - (dynHp + 1), b, s, remOps⟩ : Dyn.DynQueryArg (ctx.a + 1))
        with hx_le hsat hmiss_q
      sep_step -- if x == n0
      · -- Marker hit!
        have hx_lt_sn : x < s.n := by rw [hinv.s_n]; wr_omega
        have hApex := d4_hitY_apex hinv (by have h1 := hsat hx_lt_sn; rwa [hcond_1] at h1)
        sep_step -- seq_assoc
        sep_step -- hitY := 1
        sep_step -- lim := 0
        sep_step -- skip
        exact Or.inr ⟨rfl, rfl, hcond, hApex⟩
      · sep_step -- if x < n0
        · -- Irrelevant exposed vertex hit!
          have hx_lt_sn : x < s.n := by rw [hinv.s_n]; wr_omega
          obtain ⟨hx_exp, hx_notX, hfol⟩ := d4_hitX_sound hinv hcond_2 (hsat hx_lt_sn)
          obtain ⟨hdelInv, hdelOp, hdelDeg⟩ := folioApexDelOut_preserves hinv hcond_2 hx_exp hx_notX hfol
          wr_set nbrs := incNbrList ctx.H x
          wr_set out := folioApexDelOut s ctx.n₀ x exposed hasY nbrs
          have hout_rem : out.2 ≤ remOps - 1 := by dsimp only [out, nbrs] at *; wr_omega
          have hpot_mul : (folioApexOpPot ctx t (alive.set x 0) out.1 + 1) * stepUnit +
              out.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) + c₀ + 150 ≤
              (folioApexOpPot ctx t alive s + 1) * stepUnit := by
            have h1 : (folioApexOpPot ctx t (alive.set x 0) out.1 + 1 + (out.2 + 1)) * stepUnit ≤
                (folioApexOpPot ctx t alive s + 1) * stepUnit := Nat.mul_le_mul_right _ (by dsimp only [out, nbrs] at *; wr_omega)
            have h2 : out.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) + c₀ + 150 ≤ (out.2 + 1) * stepUnit := by
              have hge : dynAmortizedCost c₀ (ctx.n₀ + 1) ≤ stepUnit := by dsimp [stepUnit]; wr_omega
              have h3 : out.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) ≤ out.2 * stepUnit := Nat.mul_le_mul_left _ hge
              have h4 : c₀ + 150 ≤ stepUnit := by dsimp [stepUnit]; wr_omega
              rw [Nat.add_mul, Nat.one_mul]; wr_omega
            rw [Nat.add_mul] at h1; wr_omega
          sep_step from (⟨dynHp + 1, dynEnd - (dynHp + 1), b, t, alive, exposed, hasY, s, remOps - 1, x⟩ :
              FolioApexDelArg ctx)
          sep_step -- skip
          · simp only [↓reduceIte]; dsimp only [out, nbrs] at hpot_mul hdelDeg ⊢; wr_omega
          · simp only [↓reduceIte]; dsimp only [out, nbrs] at hdelOp ⊢; wr_omega
          · exact Or.inl ⟨rfl, rfl, by dsimp only [out, nbrs] at hdelOp ⊢; wr_omega⟩
        · -- Query miss: expose `v = expOrd[t]`
          have hs_n := hinv.s_n
          have hx_eq : x = s.n := by wr_omega
          have hmiss : ∀ z < s.n, ¬ (folioApexFormula ctx.p ctx.a ctx.d).HoldsOne s z := hmiss_q hx_eq
          have htw_miss := d4_miss_tw hinv hmiss
          obtain ⟨hexpInv, hexpOp, hexpDeg⟩ := folioApexExpOut_preserves hinv hcond htw_miss
          wr_set v := ctx.expOrd.getD t 0
          wr_set nbrs := incNbrList ctx.H v
          wr_set out := folioApexExpOut ctx s t v exposed hasY nbrs
          have hout_rem : out.2.2 ≤ remOps - 1 := by dsimp only [out, nbrs, v] at *; wr_omega
          have hpad_len : (padList ctx.n₀ ctx.expOrd).length = ctx.n₀ :=
            length_padList (by rw [ctx.expOrd_len]; exact ctx.c_le_n0)
          have ht_n0 : t < ctx.n₀ := by have := ctx.c_le_n0; wr_omega
          have hpad_get : (padList ctx.n₀ ctx.expOrd)[t]'(by rw [hpad_len]; exact ht_n0) = v := by
            have ht_c : t < ctx.expOrd.length := by rw [ctx.expOrd_len]; wr_omega
            unfold padList
            rw [List.getElem_append_left ht_c, ← List.getD_eq_getElem _ _ ht_c]
          have hpot_mul : (folioApexOpPot ctx (t + 1) alive out.1 + 1) * stepUnit +
              out.2.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) + c₀ + 150 ≤
              (folioApexOpPot ctx t alive s + 1) * stepUnit := by
            have h1 : (folioApexOpPot ctx (t + 1) alive out.1 + 1 + (out.2.2 + 1)) * stepUnit ≤
                (folioApexOpPot ctx t alive s + 1) * stepUnit := Nat.mul_le_mul_right _ (by dsimp only [out, nbrs, v] at *; wr_omega)
            have h2 : out.2.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) + c₀ + 150 ≤ (out.2.2 + 1) * stepUnit := by
              have hge : dynAmortizedCost c₀ (ctx.n₀ + 1) ≤ stepUnit := by dsimp [stepUnit]; wr_omega
              have h3 : out.2.2 * dynAmortizedCost c₀ (ctx.n₀ + 1) ≤ out.2.2 * stepUnit := Nat.mul_le_mul_left _ hge
              have h4 : c₀ + 150 ≤ stepUnit := by dsimp [stepUnit]; wr_omega
              rw [Nat.add_mul, Nat.one_mul]; wr_omega
            rw [Nat.add_mul] at h1; wr_omega
          sep_step -- seq_assoc
          sep_step -- v := mem[expOrd + t]
          sep_step -- seq_assoc
          sep_step from (⟨dynHp + 1, dynEnd - (dynHp + 1), b, t, alive, exposed, hasY, s, remOps - 1⟩ :
              FolioApexExpArg ctx)
          sep_step -- t := t + 1
          sep_step -- skip
          · simp only [↓reduceIte]; dsimp only [out, nbrs, v] at hpot_mul hexpDeg ⊢; wr_omega
          · simp only [↓reduceIte]; dsimp only [out, nbrs, v] at hexpOp ⊢; wr_omega
          · exact Or.inl ⟨rfl, rfl, by dsimp only [out, nbrs, v] at hexpOp ⊢; wr_omega⟩
    · wr_omega
  · -- Loop exit (`¬ t < lim`): write `(hitY, t)` at `(h, h + 1)` and fold `Rep` into `Assn.block`
    sep_apply (Assn.free_add h 1 1)
    sep_step -- mem[h] := hitY
    sep_step -- mem[h + 1] := t
    have hpt_blk : (dynHp ↦ b) ≤ Assn.block dynHp 1 := by
      simpa [Assn.list] using Assn.list_le_block (a := dynHp) (l := [b]) rfl
    have hbranch :
        (hitY = 1 ∧ t < ctx.c - 1 ∧ HasApexGridMinorOff (folioApexGraphOfColored s) ctx.xSet ctx.p) ∨
        (hitY = 0 ∧ t = ctx.c - 1) := by
      rcases hinv_1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, htlt, hApex⟩
      · right; exact ⟨rfl, by have := hinv.t_le; wr_omega⟩
      · left; exact ⟨rfl, htlt, hApex⟩
    sep_apply hpt_blk
    sep_run
    sep_exists oS, nbS, inXP, xLocP, expOrdP, lnP, phiAddr, h, hitY, t, alive, exposed, hasY, s
    have hblk_comb : Assn.block dynHp 1 * Rep (dynHp + 1) (dynEnd - (dynHp + 1)) b s remOps ≤
        Assn.block dynHp (dynEnd - dynHp) * Assn.gc := by
      calc _ ≤ Assn.block dynHp 1 * (Assn.block (dynHp + 1) (dynEnd - (dynHp + 1)) * Assn.gc) :=
            Assn.mul_le_mul_of_le le_rfl (hRepBlk _ _ _ _ _)
        _ = (Assn.block dynHp 1 * Assn.block (dynHp + 1) (dynEnd - (dynHp + 1))) * Assn.gc := by ac_rfl
        _ = Assn.block dynHp (dynEnd - dynHp) * Assn.gc := by
            rw [← Assn.block_add, show 1 + (dynEnd - (dynHp + 1)) = dynEnd - dynHp by wr_omega]
    have hpt1 : Assn.list h ((List.replicate 1 0).set 0 hitY) = (h ↦ hitY) := by simp [Assn.list]
    have hpt2 : Assn.list (h + 1) ((List.replicate 1 0).set 0 t) = (h + 1 ↦ t) := by simp [Assn.list]
    rw [hpt1, hpt2]
    sep_entail
    exact le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) hblk_comb)
      (by rw [mul_comm, Assn.mul_gc_mul_gc])
  · simp only [↓reduceIte]; dsimp only [initR] at hcost_init ⊢; wr_omega
  · exact hinit.1

/-- Deterministic linkable module exporting the apex-or-folio single-component suffix-quotient sweep
(`"folioApexSweepLoop"`), parameterized by the `DynMSO2Contract` procedure names under prefix
`"dyn:"`. -/
public def folioApexSweepMod (dynInitName dynAddName dynDelName dynFlipName dynQueryName : String) :
    Module String :=
  ⟨[("folioApexInitXEdgesVert", fun idx => folioApexInitXEdgesVert (idx dynAddName)),
    ("folioApexSweepInit", fun idx =>
      folioApexSweepInit (idx dynInitName) (idx dynFlipName) (idx dynAddName) (idx "folioApexInitXEdgesVert")),
    ("folioApexSweepDelete", fun idx => folioApexSweepDelete (idx dynDelName)),
    ("folioApexSweepExpose", fun idx => folioApexSweepExpose (idx dynAddName) (idx dynDelName)),
    ("folioApexSweepLoop", fun idx =>
      folioApexSweepLoop (idx "folioApexSweepInit") (idx dynQueryName)
        (idx "folioApexSweepDelete") (idx "folioApexSweepExpose"))]⟩

public theorem folioApexSweepMod_noRand (s1 s2 s3 s4 s5 : String) :
    (folioApexSweepMod s1 s2 s3 s4 s5).NoRand := by
  unfold folioApexSweepMod; wram_no_rand

/-- Every program placing `folioApexSweepMod` and a `DynMSO2Contract` implementation meets
`folioApexSweepLoopSpec` at `"folioApexSweepLoop"`. -/
public theorem folioApexSweepMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    {sInit sAdd sDel sFlip sQuery : String}
    {ctx : FolioApexCompCtx} {c₀ : ℕ} {Rep : ℕ → ℕ → ℕ → ColoredGraph (ctx.a + 1) → ℕ → Assn}
    (h : (folioApexSweepMod sInit sAdd sDel sFlip sQuery).Placed prog idx)
    (hRepBlk : ∀ hp cap b s rem, Rep hp cap b s rem ≤ Assn.block hp cap * Assn.gc)
    (hInit : Meets w prog (idx sInit) (dynInitSpec w ctx.kDyn (ctx.a + 1) (folioApexFormula ctx.p ctx.a ctx.d) c₀ Rep))
    (hAdd : Meets w prog (idx sAdd) (dynAddEdgeSpec ctx.kDyn (ctx.a + 1) c₀ Rep))
    (hDel : Meets w prog (idx sDel) (dynDelEdgeSpec ctx.kDyn (ctx.a + 1) c₀ Rep))
    (hFlip : Meets w prog (idx sFlip) (dynFlipColorSpec ctx.kDyn (ctx.a + 1) c₀ Rep))
    (hQuery : Meets w prog (idx sQuery) (dynQuerySpec ctx.kDyn (ctx.a + 1) (folioApexFormula ctx.p ctx.a ctx.d) c₀ Rep)) :
    Meets w prog (idx "folioApexSweepLoop") (folioApexSweepLoopSpec w ctx c₀) := by
  have hXV := folioApexInitXEdgesVert_meets (w := w)
    (h "folioApexInitXEdgesVert" (fun idx => folioApexInitXEdgesVert (idx sAdd)) (by first | mem_step | simp [folioApexSweepMod])) hAdd
  have hSI := folioApexSweepInit_meets (w := w)
    (h "folioApexSweepInit" (fun idx => folioApexSweepInit (idx sInit) (idx sFlip) (idx sAdd) (idx "folioApexInitXEdgesVert"))
      (by first | mem_step | simp [folioApexSweepMod])) hInit hFlip hAdd hXV
  have hSD := folioApexSweepDelete_meets (w := w)
    (h "folioApexSweepDelete" (fun idx => folioApexSweepDelete (idx sDel)) (by first | mem_step | simp [folioApexSweepMod])) hDel
  have hSE := folioApexSweepExpose_meets (w := w)
    (h "folioApexSweepExpose" (fun idx => folioApexSweepExpose (idx sAdd) (idx sDel)) (by first | mem_step | simp [folioApexSweepMod])) hAdd hDel
  exact folioApexSweepLoop_meets (w := w)
    (h "folioApexSweepLoop" (fun idx => folioApexSweepLoop (idx "folioApexSweepInit") (idx sQuery) (idx "folioApexSweepDelete") (idx "folioApexSweepExpose"))
      (by first | mem_step | simp [folioApexSweepMod])) hRepBlk hSI hQuery hSD hSE

end FolioApexSweep

end

end MinorDecomp
