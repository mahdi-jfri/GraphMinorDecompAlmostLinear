module

public import MinorDecomp.Rim.SweepPrep
public import MinorDecomp.Rim.SquareDyn
public import MinorDecomp.Rim.Theorem91
public import MinorDecomp.Dyn.Contract
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 9.1 clearing sweep on the Word RAM

This file implements and verifies `sweepLoopMod : Module String`, the clearing-sweep phase of
Theorem 9.1 (Section 9 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time*):

1. **Treewidth preservation lemmas** (`coloredGraph_tw_add_star`,
   `residual_tw_of_final_suffix`): adding a star of edges
   incident to one newly exposed vertex `v` increases `tw` by at most `1` (inserting `v` into every
   bag of the pre-expose decomposition of width `≤ k_miss`), and at `t = n₀ - 1` (when
   `U_{n₀ - 1} = {outerHub J}`) the final suffix quotient's treewidth bound transfers directly to
   any simple shadow `F_simp` of the residual graph `F = (rimAugGraph J Ω)[V_F]`.
2. **Word-RAM procedures:**
   * `sweepDelete`: deletes a hit centre vertex `x` and its incident active edges from the dynamic
     structure.
   * `sweepExpose`: exposes `v = ord[t]`, adding edges to exposed neighbours, dropping expired
     `y`-edges (`lastPos[u] = t`), and adding `(v, y)` when `t < lastPos[v]`.
   * `clearingSweep`: runs the `while t < n₀ - 1` loop using `DynMSO2Contract` and certifies
     `IsClearingSequence J Ω d b xs V_F` and `∃ D, D.IsTreeDecomposition F_simp ∧ D.WidthAtMost (k_miss + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.Dyn

namespace MinorDecomp

/-! ## Treewidth preservation lemmas -/

private def treeIsoOfSameEdges {D D' : TreeDecomp} (hk : D'.k = D.k)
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

private lemma induce_connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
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

/-- Insert vertex `v` into every bag of a tree decomposition `D`. -/
def TreeDecomp.addVertexAll (D : TreeDecomp) (v : ℕ) : TreeDecomp where
  bags := D.bags.map fun b => v :: b
  treeEdges := D.treeEdges

theorem TreeDecomp.addVertexAll_width {D : TreeDecomp} {k : ℕ} (v : ℕ)
    (hw : D.WidthAtMost k) : (D.addVertexAll v).WidthAtMost (k + 1) := by
  intro t
  have hk : (D.addVertexAll v).k = D.k := by simp [TreeDecomp.addVertexAll, TreeDecomp.k]
  have ht : t.1 < D.bags.length := by have := t.2; simp [TreeDecomp.addVertexAll, TreeDecomp.k] at this; exact this
  have hbag : (D.addVertexAll v).bag t.1 = insert v (D.bag t.1) := by
    unfold TreeDecomp.bag TreeDecomp.addVertexAll
    rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map, List.getD_eq_getElem _ _ ht,
      List.toFinset_cons]
  rw [hbag]
  have hcard : (D.bag t.1).card ≤ k + 1 := hw ⟨t.1, by rw [← hk]; exact t.2⟩
  exact (Finset.card_insert_le v (D.bag t.1)).trans (by wr_omega)

/-- Inserting `v` into every bag of `D` turns a tree decomposition of `G` into a tree decomposition
of any graph `G'` on the same vertex count whose edges are either incident to `v` or already
adjacent in `G`. -/
theorem TreeDecomp.addVertexAll_isTreeDecomp {G G' : Graph} {D : TreeDecomp} {v : ℕ}
    (hD : D.IsTreeDecomposition G) (hG' : G'.IsValid) (hn : G'.n = G.n) (hv : v < G.n)
    (hedge : ∀ e ∈ G'.edges, (e.1 = v ∨ e.2 = v) ∨ e.1 = e.2 ∨ G.adj.Adj e.1 e.2) :
    (D.addVertexAll v).IsTreeDecomposition G' := by
  have hk : (D.addVertexAll v).k = D.k := by simp [TreeDecomp.addVertexAll, TreeDecomp.k]
  have hbag : ∀ i < D.k, (D.addVertexAll v).bag i = insert v (D.bag i) := fun i hi => by
    have hi' : i < D.bags.length := hi
    unfold TreeDecomp.bag TreeDecomp.addVertexAll
    rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_map, List.getD_eq_getElem _ _ hi',
      List.toFinset_cons]
  let iso : (D.addVertexAll v).tree ≃g D.tree := treeIsoOfSameEdges hk rfl
  refine ⟨fun e he => by simpa [hk] using hD.1 e he, hD.2.1, isTree_of_iso iso hD.2.2.1,
    fun h0 => by rw [hk]; exact hD.2.2.2.1 (by wr_omega), ?_, ?_, ?_, ?_⟩
  · intro t u hu
    have ht : t.1 < D.k := by rw [← hk]; exact t.2
    rw [hbag t.1 ht, Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · wr_omega
    · have := hD.2.2.2.2.1 ⟨t.1, ht⟩ u hu; wr_omega
  · intro u hu
    obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 u (by wr_omega)
    refine ⟨⟨t.1, by rw [hk]; exact t.2⟩, ?_⟩
    rw [hbag t.1 t.2]; exact Finset.mem_insert_of_mem ht
  · intro e he
    rcases hedge e he with (h1 | h2) | heq | hadj
    · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 e.2 (by have := (hG' e he).2; wr_omega)
      exact ⟨⟨t.1, by rw [hk]; exact t.2⟩, by rw [hbag t.1 t.2, h1]; exact Finset.mem_insert_self ..,
        by rw [hbag t.1 t.2]; exact Finset.mem_insert_of_mem ht⟩
    · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 e.1 (by have := (hG' e he).1; wr_omega)
      exact ⟨⟨t.1, by rw [hk]; exact t.2⟩, by rw [hbag t.1 t.2]; exact Finset.mem_insert_of_mem ht,
        by rw [hbag t.1 t.2, h2]; exact Finset.mem_insert_self ..⟩
    · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 e.1 (by have := (hG' e he).1; wr_omega)
      exact ⟨⟨t.1, by rw [hk]; exact t.2⟩, by rw [hbag t.1 t.2]; exact Finset.mem_insert_of_mem ht,
        by rw [hbag t.1 t.2, ← heq]; exact Finset.mem_insert_of_mem ht⟩
    · obtain ⟨_, e', he', hJ⟩ := hadj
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
      have htree' : (D.addVertexAll u).tree.IsTree := isTree_of_iso iso hD.2.2.1
      obtain ⟨t0⟩ := htree'.connected.nonempty
      refine { nonempty := ⟨⟨t0, by
                  have hlt : t0.1 < D.k := by rw [← hk]; exact t0.2
                  change u ∈ (D.addVertexAll u).bag t0.1
                  rw [hbag t0.1 hlt]; exact Finset.mem_insert_self ..⟩⟩,
               preconnected := fun a b => ?_ }
      obtain ⟨p⟩ := htree'.connected.preconnected a.1 b.1
      let f : (D.addVertexAll u).tree →g
          (D.addVertexAll u).tree.induce {t : Fin (D.addVertexAll u).k | u ∈ (D.addVertexAll u).bag t.1} :=
        ⟨fun t => ⟨t, by
            change u ∈ (D.addVertexAll u).bag t.1
            rw [hbag t.1 (by rw [← hk]; exact t.2)]; exact Finset.mem_insert_self ..⟩,
          fun h => h⟩
      exact ⟨(p.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
    · refine induce_connected_of_iso iso (T := {t : Fin D.k | u ∈ D.bag t.1}) (fun t => ?_)
        (hD.2.2.2.2.2.2.2 u (by wr_omega))
      have ht : t.1 < D.k := by rw [← hk]; exact t.2
      change u ∈ (D.addVertexAll v).bag t.1 ↔ u ∈ D.bag t.1
      rw [hbag t.1 ht, Finset.mem_insert]
      exact ⟨fun h => h.resolve_left huv, Or.inr⟩

/-- Build a canonical valid `Graph` realizing a `ColoredGraph`. -/
noncomputable def graphOfColored {c : ℕ} (G : ColoredGraph c) : Graph where
  n := G.n
  edges := (List.range G.n).flatMap fun a =>
    (List.range G.n).filterMap fun b =>
      if a < b ∧ s(a, b) ∈ G.edges then some (a, b) else none

theorem graphOfColored_isValid {c : ℕ} (G : ColoredGraph c) : (graphOfColored G).IsValid := by
  intro e he
  simp only [graphOfColored, List.mem_flatMap, List.mem_filterMap, List.mem_range] at he
  obtain ⟨a, ha, b, hb, h⟩ := he
  split_ifs at h with hc
  simp only [Option.some.injEq] at h; subst h; exact ⟨ha, hb⟩

theorem graphOfColored_adj {c : ℕ} (G : ColoredGraph c) : (graphOfColored G).adj = G.adj := by
  ext u v
  simp only [Graph.adj, ColoredGraph.adj, graphOfColored, List.mem_flatMap, List.mem_filterMap,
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
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨hne, (u, v), ⟨u, hu, v, hv, by simp [hlt, hed]⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (v, u), ⟨v, hv, u, hu, by simp [hgt, Sym2.eq_swap ▸ hed]⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Passing to any subgraph on the same vertex count preserves `HasTreewidthAtMost k`. -/
theorem coloredGraph_tw_mono {c k : ℕ} {G G' : ColoredGraph c}
    (h : G.HasTreewidthAtMost k) (hn' : G'.n = G.n) (hsub : G'.edges ⊆ G.edges) :
    G'.HasTreewidthAtMost k := by
  obtain ⟨G₀, D, hn, hadj, hD, hw⟩ := h
  refine ⟨graphOfColored G', D, rfl, graphOfColored_adj _, ?_, hw⟩
  refine ⟨hD.1, hD.2.1, hD.2.2.1, fun h0 => hD.2.2.2.1 (by simpa [graphOfColored, hn', hn] using h0),
    fun t x hx => by have := hD.2.2.2.2.1 t x hx; simpa [graphOfColored, hn', hn] using this,
    fun x hx => hD.2.2.2.2.2.1 x (by simpa [graphOfColored, hn', hn] using hx), ?_,
    fun x hx => hD.2.2.2.2.2.2.2 x (by simpa [graphOfColored, hn', hn] using hx)⟩
  intro e he
  have hne : e.1 ≠ e.2 := by
    simp only [graphOfColored, List.mem_flatMap, List.mem_filterMap, List.mem_range] at he
    obtain ⟨a, _, b, _, h⟩ := he; split_ifs at h with hc; simp at h; subst h; wr_omega
  have hG'_adj : G'.adj.Adj e.1 e.2 := by
    rw [← graphOfColored_adj]; exact ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
  have hG_adj : G₀.adj.Adj e.1 e.2 := by
    rw [hadj]; exact ⟨hG'_adj.1, hsub hG'_adj.2⟩
  obtain ⟨_, e', he', hJ⟩ := hG_adj
  obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e' he'
  rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨t, h1 ▸ ht1, h2 ▸ ht2⟩
  · exact ⟨t, h2 ▸ ht2, h1 ▸ ht1⟩

/-- Adding any subset of edges incident to a single vertex `v` increases `HasTreewidthAtMost` by at
most `1`. -/
theorem coloredGraph_tw_add_star {c k : ℕ} {s s' : ColoredGraph c} {v : ℕ}
    (hs : s.HasTreewidthAtMost k) (hn : s'.n = s.n) (hv : v < s.n)
    (hsub : ∀ ed ∈ s'.edges, v ∈ ed ∨ ed ∈ s.edges) :
    s'.HasTreewidthAtMost (k + 1) := by
  obtain ⟨G₀, D, hn₀, hadj₀, hD, hw⟩ := hs
  refine ⟨graphOfColored s', D.addVertexAll v, rfl, graphOfColored_adj _, ?_,
    D.addVertexAll_width v hw⟩
  refine D.addVertexAll_isTreeDecomp hD (graphOfColored_isValid s') (by simp [graphOfColored, hn, hn₀])
    (by wr_omega) fun e he => ?_
  simp only [graphOfColored, List.mem_flatMap, List.mem_filterMap, List.mem_range] at he
  obtain ⟨a, _, b, _, h⟩ := he
  split_ifs at h with hc
  simp only [Option.some.injEq] at h; subst h
  rcases hsub s(a, b) hc.2 with hvmem | hsmem
  · left; simpa [Sym2.mem_iff, eq_comm] using hvmem
  · right; right; rw [hadj₀]; exact ⟨by wr_omega, hsmem⟩

/-- At the end of the clearing sweep (`U = {s}`, with `s ∈ V_F`), any tree decomposition of width
`≤ k` of `suffixQuotient F {s}` transfers to any simple shadow `F_simp` of `F`: remove isolated
`s` from all bags and rename the hub copy `F.n ↦ s`. -/
theorem suffixQuotient_singleton_tw {F F_simp : Graph} {s k : ℕ}
    (_hF : F.IsValid) (hs : s < F.n)
    (hSimp_val : F_simp.IsValid) (hSimp_n : F_simp.n = F.n) (hSimp_adj : F_simp.adj = F.adj)
    (hQ : ∃ D : TreeDecomp, D.IsTreeDecomposition (suffixQuotient F {s}) ∧ D.WidthAtMost k) :
    ∃ D : TreeDecomp, D.IsTreeDecomposition F_simp ∧ D.WidthAtMost k := by
  obtain ⟨D, hD, hw⟩ := hQ
  let mapBag (b : List ℕ) : List ℕ := (b.filter (· ≠ s)).map fun x => if x = F.n then s else x
  let D' : TreeDecomp := ⟨D.bags.map mapBag, D.treeEdges⟩
  have hk : D'.k = D.k := by simp [D', TreeDecomp.k]
  let iso : D'.tree ≃g D.tree := treeIsoOfSameEdges hk rfl
  have hbag_iff : ∀ t < D.k, ∀ u : ℕ, u ∈ D'.bag t ↔
      (u = s ∧ F.n ∈ D.bag t) ∨ (u ≠ s ∧ u ≠ F.n ∧ u ∈ D.bag t) := by
    intro t ht u
    have hget : D'.bag t = (mapBag (D.bags[t]'ht)).toFinset := by
      have ht' : t < D.bags.length := ht
      unfold TreeDecomp.bag; dsimp only [D']
      rw [List.getD_eq_getElem _ _ (by simp [ht']), List.getElem_map]
      rfl
    have hDbag : D.bag t = (D.bags[t]'ht).toFinset := by
      have ht' : t < D.bags.length := ht
      unfold TreeDecomp.bag; rw [List.getD_eq_getElem _ _ ht']
      rfl
    rw [hget, hDbag]
    simp only [mapBag, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨x, ⟨hx, hxs⟩, hux⟩
      split_ifs at hux with hxn
      · subst hxn; exact Or.inl ⟨hux.symm, hx⟩
      · subst hux; exact Or.inr ⟨hxs, hxn, hx⟩
    · rintro (⟨rfl, hmem⟩ | ⟨hns, hnn, hmem⟩)
      · exact ⟨F.n, ⟨hmem, by wr_omega⟩, by simp⟩
      · exact ⟨u, ⟨hmem, hns⟩, by simp [hnn]⟩
  refine ⟨D', ⟨fun e he => by simpa [hk] using hD.1 e he, hD.2.1, isTree_of_iso iso hD.2.2.1,
    fun h0 => by exfalso; wr_omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- bags ⊆ range F_simp.n
    intro t u hu
    have ht : t.1 < D.k := by rw [← hk]; exact t.2
    rcases (hbag_iff t.1 ht u).mp hu with ⟨rfl, _⟩ | ⟨_, hnn, hmem⟩
    · wr_omega
    · have := hD.2.2.2.2.1 ⟨t.1, ht⟩ u hmem; simp [suffixQuotient] at this; wr_omega
  · -- every vertex covered
    intro u hu
    by_cases hus : u = s
    · subst hus
      obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 F.n (by simp [suffixQuotient])
      exact ⟨⟨t.1, by rw [hk]; exact t.2⟩, (hbag_iff t.1 t.2 u).mpr (Or.inl ⟨rfl, ht⟩)⟩
    · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 u (by simp [suffixQuotient]; wr_omega)
      exact ⟨⟨t.1, by rw [hk]; exact t.2⟩, (hbag_iff t.1 t.2 u).mpr (Or.inr ⟨hus, by wr_omega, ht⟩)⟩
  · -- every edge covered
    intro e he
    have hev := hSimp_val e he
    by_cases heq : e.1 = e.2
    · obtain ⟨t, ht⟩ := (by
        by_cases h1s : e.1 = s
        · subst h1s; obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 F.n (by simp [suffixQuotient])
          exact ⟨⟨t.1, by rw [hk]; exact t.2⟩, (hbag_iff t.1 t.2 e.1).mpr (Or.inl ⟨rfl, ht⟩)⟩
        · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 e.1 (by simp [suffixQuotient]; wr_omega)
          exact ⟨⟨t.1, by rw [hk]; exact t.2⟩, (hbag_iff t.1 t.2 e.1).mpr (Or.inr ⟨h1s, by wr_omega, ht⟩)⟩
        : ∃ t : Fin D'.k, e.1 ∈ D'.bag t.1)
      exact ⟨t, ht, heq ▸ ht⟩
    · have hFadj : F.adj.Adj e.1 e.2 := by rw [← hSimp_adj]; exact ⟨heq, e, he, Or.inl ⟨rfl, rfl⟩⟩
      let a' := if e.1 = s then F.n else e.1
      let b' := if e.2 = s then F.n else e.2
      have hQadj : (suffixQuotient F {s}).adj.Adj a' b' := by
        rw [suffixQuotient_adj_iff]
        by_cases h1 : e.1 = s <;> by_cases h2 : e.2 = s
        · exfalso; exact heq (h1.trans h2.symm)
        · simp only [a', b', h1, h2, ↓reduceIte]
          exact Or.inr (Or.inr ⟨by wr_omega, by simp [h2], by simp, s, Finset.mem_singleton_self s,
            h1 ▸ hFadj.symm⟩)
        · simp only [a', b', h1, h2, ↓reduceIte]
          exact Or.inr (Or.inl ⟨by wr_omega, by simp [h1], by simp, s, Finset.mem_singleton_self s,
            h2 ▸ hFadj⟩)
        · simp only [a', b', h1, h2, ↓reduceIte]
          exact Or.inl ⟨by wr_omega, by wr_omega, by simp [h1], by simp [h2], hFadj⟩
      obtain ⟨_, e', he', hJ⟩ := hQadj
      obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e' he'
      have ha_bag : a' ∈ D.bag t.1 := by rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ ht1; exact h2 ▸ ht2
      have hb_bag : b' ∈ D.bag t.1 := by rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ ht2; exact h1 ▸ ht1
      refine ⟨⟨t.1, by rw [hk]; exact t.2⟩, ?_, ?_⟩
      · rw [hbag_iff t.1 t.2 e.1]
        by_cases h1 : e.1 = s
        · exact Or.inl ⟨h1, by simpa [a', h1] using ha_bag⟩
        · exact Or.inr ⟨h1, by wr_omega, by simpa [a', h1] using ha_bag⟩
      · rw [hbag_iff t.1 t.2 e.2]
        by_cases h2 : e.2 = s
        · exact Or.inl ⟨h2, by simpa [b', h2] using hb_bag⟩
        · exact Or.inr ⟨h2, by wr_omega, by simpa [b', h2] using hb_bag⟩
  · -- running intersection
    intro u hu
    by_cases hus : u = s
    · subst hus
      refine induce_connected_of_iso iso (T := {t : Fin D.k | F.n ∈ D.bag t.1}) (fun t => ?_)
        (hD.2.2.2.2.2.2.2 F.n (by simp [suffixQuotient]))
      have ht : t.1 < D.k := by rw [← hk]; exact t.2
      change u ∈ D'.bag t.1 ↔ F.n ∈ D.bag t.1
      rw [hbag_iff t.1 ht u]
      exact ⟨fun h => (h.resolve_right fun h' => h'.1 rfl).2, fun h => Or.inl ⟨rfl, h⟩⟩
    · refine induce_connected_of_iso iso (T := {t : Fin D.k | u ∈ D.bag t.1}) (fun t => ?_)
        (hD.2.2.2.2.2.2.2 u (by simp [suffixQuotient]; wr_omega))
      have ht : t.1 < D.k := by rw [← hk]; exact t.2
      change u ∈ D'.bag t.1 ↔ u ∈ D.bag t.1
      rw [hbag_iff t.1 ht u]
      exact ⟨fun h => (h.resolve_left fun h' => hus h'.1).2.2, fun h => Or.inr ⟨hus, by wr_omega, h⟩⟩
  · -- width ≤ k
    intro t
    have ht : t.1 < D.k := by rw [← hk]; exact t.2
    have hcard : (D'.bag t.1).card ≤ (D.bag t.1).card := by
      have hget : D'.bag t.1 = (mapBag (D.bags[t.1]'ht)).toFinset := by
        have ht' : t.1 < D.bags.length := ht
        unfold TreeDecomp.bag; dsimp only [D']
        rw [List.getD_eq_getElem _ _ (by simp [ht']), List.getElem_map]
        rfl
      have hDbag : D.bag t.1 = (D.bags[t.1]'ht).toFinset := by
        have ht' : t.1 < D.bags.length := ht
        unfold TreeDecomp.bag; rw [List.getD_eq_getElem _ _ ht']
        rfl
      rw [hget, hDbag]
      calc ((mapBag (D.bags[t.1]'ht)).toFinset).card
          ≤ (((D.bags[t.1]'ht).filter (· ≠ s)).toFinset.image fun x => if x = F.n then s else x).card := by
            refine Finset.card_le_card fun y hy => ?_
            simp only [mapBag, List.mem_toFinset, List.mem_map, Finset.mem_image] at hy ⊢
            exact hy
        _ ≤ ((D.bags[t.1]'ht).filter (· ≠ s)).toFinset.card := Finset.card_image_le
        _ ≤ (D.bags[t.1]'ht).toFinset.card :=
            Finset.card_le_card fun x hx => by simp at hx ⊢; exact hx.1
    exact hcard.trans (hw ⟨t.1, ht⟩)

/-! ## Sweep invariant and amortized potential -/

/-- Surviving vertex set `V_F = {v < n₀ | alive[v] = 1}` represented by a 0/1 array. -/
def aliveFinset (alive : List ℕ) (n₀ : ℕ) : Finset ℕ :=
  (Finset.range n₀).filter fun v => alive.getD v 0 = 1

/-- Invariant maintained at the top of every iteration of the clearing loop. -/
structure SweepInv (J : Graph) (Ω : List ℕ) (d b : ℕ) (F₀_simp : Graph)
    (ord pos lastPos : List ℕ) (k_miss t : ℕ)
    (alive exposed hasY : List ℕ) (s : ColoredGraph 1) : Prop where
  alive_len : alive.length = F₀_simp.n
  exposed_len : exposed.length = F₀_simp.n
  hasY_len : hasY.length = F₀_simp.n
  alive_bin : ∀ v < F₀_simp.n, alive.getD v 0 = 0 ∨ alive.getD v 0 = 1
  exposed_bin : ∀ v < F₀_simp.n, exposed.getD v 0 = 0 ∨ exposed.getD v 0 = 1
  hasY_bin : ∀ v < F₀_simp.n, hasY.getD v 0 = 0 ∨ hasY.getD v 0 = 1
  t_le : t ≤ F₀_simp.n - 1
  suffix_sub : suffixFinset pos F₀_simp.n t ⊆ aliveFinset alive F₀_simp.n
  exposed_iff : ∀ v < F₀_simp.n,
    exposed.getD v 0 = 1 ↔ (v ∈ aliveFinset alive F₀_simp.n ∧ pos.getD v 0 < t)
  hasY_iff : ∀ v < F₀_simp.n,
    hasY.getD v 0 = 1 ↔ (v ∈ aliveFinset alive F₀_simp.n ∧ pos.getD v 0 < t ∧ t ≤ lastPos.getD v 0)
  clearing : ∃ xs : List ℕ, IsClearingSequence J Ω d b xs (aliveFinset alive F₀_simp.n)
  s_n : s.n = F₀_simp.n + 1
  s_col : s.color ⟨0, Nat.zero_lt_one⟩ = {F₀_simp.n}
  s_adj : s.adj = (suffixQuotient (residualGraph (rimAugGraph J Ω) (aliveFinset alive F₀_simp.n))
    (suffixFinset pos F₀_simp.n t)).adj
  s_tw : s.HasTreewidthAtMost (k_miss + 1)

/-- Amortized operation potential bounding all remaining dynamic MSO₂ operations. -/
noncomputable def sweepOpPot (F₀_simp : Graph) (pos : List ℕ) (t : ℕ)
    (alive : List ℕ) (s : ColoredGraph 1) : ℕ :=
  let n₀ := F₀_simp.n
  let V_F := aliveFinset alive n₀
  let E_unexp := (F₀_simp.edges.filter fun e => t ≤ max (pos.getD e.1 0) (pos.getD e.2 0)).length
  let E_nonY := (s.edges.filter fun ed => n₀ ∉ ed).card
  let E_Y := (s.edges.filter fun ed => n₀ ∈ ed).card
  2 * E_unexp + E_nonY + E_Y + 3 * (n₀ - 1 - t) + V_F.card

/-- Unscanned degree potential paying for adjacency scans in `sweepDelete` and `sweepExpose`. -/
def sweepDegPot (F₀_simp : Graph) (pos : List ℕ) (t : ℕ) (alive : List ℕ) : ℕ :=
  let n₀ := F₀_simp.n
  (aliveFinset alive n₀).sum (fun v => (incNbrList F₀_simp v).length) +
  (suffixFinset pos n₀ t).sum (fun v => (incNbrList F₀_simp v).length)

/-- Helper: every vertex `x` returned by a `SquareGridHit` on `Q = suffixQuotient F U_t` has
degree `≥ 1` in `Q`, hence lies in `V_F \ U_t`. -/
theorem hit_mem_exposed {F : Graph} {U : Finset ℕ} {p x : ℕ}
    (_hF : F.IsValid) (hhit : SquareGridHit p (suffixQuotient F U) F.n x) :
    x < F.n ∧ x ∉ U ∧ ∃ u, (suffixQuotient F U).adj.Adj x u := by
  have hx_lt : x < F.n + 1 := by
    have := hhit.hB_sub (hhit.hB_center x hhit.hx_center)
    exact Finset.mem_range.mp this
  have hx_ne : x ≠ F.n := fun h => hhit.hno_y.1 (h ▸ hhit.hB_center x hhit.hx_center)
  have hx_F : x < F.n := by wr_omega
  -- `x` belongs to the centre branch of a `grid h h` minor model (`h ≥ 5`), which has an adjacent branch.
  have hh5 : 5 ≤ hParam p := hParam_ge_five p
  have hh_eq : hParam p = 8 * (p * p) + 2 * p + 5 := by simp [hParam]; ring
  have hc_eq : gridCenterRow p = 4 * (p * p) + p + 2 := by simp [gridCenterRow]; ring
  have hc_lt : gridCenterRow p < hParam p := by wr_omega
  have hc1_lt : gridCenterRow p + 1 < hParam p := by wr_omega
  let cIdx := gridVertex (hParam p) (gridCenterRow p) (gridCenterRow p)
  let nIdx := gridVertex (hParam p) (gridCenterRow p) (gridCenterRow p + 1)
  have hcedge : (cIdx, nIdx) ∈ (grid (hParam p) (hParam p)).edges := by
    rw [mem_grid_edges_iff]
    exact Or.inl ⟨gridCenterRow p, hc_lt, gridCenterRow p, by wr_omega, rfl⟩
  have hM := hhit.hM
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hcedge
  obtain ⟨he_lt, u, hu, v, hv, hJ⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
  have hge_eq : (grid (hParam p) (hParam p)).edge ⟨j, hj⟩ = (cIdx, nIdx) := hje
  rw [hge_eq] at hu hv
  have huv : (suffixQuotient F U).adj.Adj u v := by
    have hne : u ≠ v := by
      intro heq; subst heq
      have hdisj := hM.2.2.2.2.1 cIdx (gridVertex_lt hc_lt hc_lt) nIdx (gridVertex_lt hc_lt hc1_lt)
        (by simp [cIdx, nIdx, gridVertex])
      exact Set.disjoint_left.mp hdisj hu hv
    have hed_mem : (suffixQuotient F U).edge ⟨_, he_lt⟩ ∈ (suffixQuotient F U).edges :=
      List.getElem_mem he_lt
    exact ⟨hne, _, hed_mem, hJ⟩
  have hconn := hM.2.2.2.1 cIdx (gridVertex_lt hc_lt hc_lt)
  have hx_adj : ∃ w, (suffixQuotient F U).adj.Adj x w := by
    by_cases hxu : x = u
    · exact ⟨v, hxu ▸ huv⟩
    · obtain ⟨p_walk⟩ := hconn.preconnected ⟨x, hhit.hx_center⟩ ⟨u, hu⟩
      cases p_walk with
      | nil => exact (hxu rfl).elim
      | @cons _ b _ hxb _ => exact ⟨b.1, hxb⟩
  obtain ⟨w, hxw⟩ := hx_adj
  have hx_notU : x ∉ U := by
    rw [suffixQuotient_adj_iff] at hxw
    rcases hxw with ⟨_, _, h1, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, h1, _⟩
    · exact h1
    · exact h1
    · wr_omega
  exact ⟨hx_F, hx_notU, w, hxw⟩

/-- Helper: under `SweepInv`, `s(u, v) ∈ s.edges` for `u, v < n₀` iff `exposed[u] = 1`, `exposed[v] = 1`,
and `F₀_simp.adj.Adj u v`. -/
theorem SweepInv.mem_edges_iff_inner {J : Graph} {Ω : List ℕ} {d b : ℕ} {F₀_simp : Graph}
    {ord pos lastPos : List ℕ} {k_miss t : ℕ} {alive exposed hasY : List ℕ} {s : ColoredGraph 1}
    (_hS : (Society.mk J Ω).IsValid) (hSh_n : F₀_simp.n = (rimAugGraph J Ω).n)
    (hSh_adj : F₀_simp.adj = (rimAugGraph J Ω).adj)
    (hI : SweepInv J Ω d b F₀_simp ord pos lastPos k_miss t alive exposed hasY s)
    {u v : ℕ} (hu : u < F₀_simp.n) (hv : v < F₀_simp.n) :
    s(u, v) ∈ s.edges ↔ exposed.getD u 0 = 1 ∧ exposed.getD v 0 = 1 ∧ F₀_simp.adj.Adj u v := by
  constructor
  · intro hed
    have hne : u ≠ v := by
      have := (s.edges_valid s(u, v) hed).1; simpa [Sym2.mk_isDiag_iff] using this
    have hadj : s.adj.Adj u v := ⟨hne, hed⟩
    rw [hI.s_adj, suffixQuotient_adj_iff] at hadj
    rcases hadj with ⟨_, _, huU, hvU, hradj⟩ | ⟨_, _, hvn, _⟩ | ⟨_, _, hun, _⟩
    · rw [residualGraph_adj_iff] at hradj
      have huP : pos.getD u 0 < t := by
        by_contra hge; exact huU (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, by wr_omega⟩)
      have hvP : pos.getD v 0 < t := by
        by_contra hge; exact hvU (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, by wr_omega⟩)
      exact ⟨(hI.exposed_iff u hu).mpr ⟨hradj.1, huP⟩, (hI.exposed_iff v hv).mpr ⟨hradj.2.1, hvP⟩,
        hSh_adj ▸ hradj.2.2⟩
    · have : (residualGraph (rimAugGraph J Ω) (aliveFinset alive F₀_simp.n)).n = F₀_simp.n := by
        simp [residualGraph, hSh_n]
      wr_omega
    · have : (residualGraph (rimAugGraph J Ω) (aliveFinset alive F₀_simp.n)).n = F₀_simp.n := by
        simp [residualGraph, hSh_n]
      wr_omega
  · rintro ⟨heu, hev, hadj⟩
    have ⟨huV, huP⟩ := (hI.exposed_iff u hu).mp heu
    have ⟨hvV, hvP⟩ := (hI.exposed_iff v hv).mp hev
    have huU : u ∉ suffixFinset pos F₀_simp.n t := by
      simp only [suffixFinset, Finset.mem_filter, Finset.mem_range, not_and]; intro _; wr_omega
    have hvU : v ∉ suffixFinset pos F₀_simp.n t := by
      simp only [suffixFinset, Finset.mem_filter, Finset.mem_range, not_and]; intro _; wr_omega
    have hQadj : (suffixQuotient (residualGraph (rimAugGraph J Ω) (aliveFinset alive F₀_simp.n))
        (suffixFinset pos F₀_simp.n t)).adj.Adj u v := by
      have hres_n : (residualGraph (rimAugGraph J Ω) (aliveFinset alive F₀_simp.n)).n = F₀_simp.n := by
        simp [residualGraph, hSh_n]
      rw [suffixQuotient_adj_iff]
      refine Or.inl ⟨by wr_omega, by wr_omega, huU, hvU, ?_⟩
      exact residualGraph_adj_iff.mpr ⟨huV, hvV, hSh_adj ▸ hadj⟩
    rw [← hI.s_adj] at hQadj
    exact hQadj.2

/-- Helper: under `SweepInv`, `s(u, n₀) ∈ s.edges` for `u < n₀` iff `hasY[u] = 1`. -/
theorem SweepInv.mem_edges_iff_hub {J : Graph} {Ω : List ℕ} {d b : ℕ} {F₀_simp : Graph}
    {ord pos lastPos : List ℕ} {k_miss t : ℕ} {alive exposed hasY : List ℕ} {s : ColoredGraph 1}
    (_hS : (Society.mk J Ω).IsValid) (hSh_n : F₀_simp.n = (rimAugGraph J Ω).n)
    (hSh_adj : F₀_simp.adj = (rimAugGraph J Ω).adj)
    (hO : RevDistOrder F₀_simp (outerHub J) ord pos lastPos)
    (hI : SweepInv J Ω d b F₀_simp ord pos lastPos k_miss t alive exposed hasY s)
    {u : ℕ} (hu : u < F₀_simp.n) :
    s(u, F₀_simp.n) ∈ s.edges ↔ hasY.getD u 0 = 1 := by
  have ht_lt : t < F₀_simp.n := by have := hI.t_le; wr_omega
  have hres_n : (residualGraph (rimAugGraph J Ω) (aliveFinset alive F₀_simp.n)).n = F₀_simp.n := by
    simp [residualGraph, hSh_n]
  rw [hI.hasY_iff u hu]
  constructor
  · intro hed
    have hadj : s.adj.Adj u F₀_simp.n := ⟨by wr_omega, hed⟩
    rw [hI.s_adj, suffixQuotient_adj_iff] at hadj
    rcases hadj with ⟨_, hlt, _⟩ | ⟨_, huU, _, w, hwU, hradj⟩ | ⟨_, _, hun, _⟩
    · wr_omega
    · rw [residualGraph_adj_iff] at hradj
      have huP : pos.getD u 0 < t := by
        by_contra hge; exact huU (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, by wr_omega⟩)
      have hwF : w < F₀_simp.n := Finset.mem_range.mp (Finset.mem_filter.mp hwU).1
      have hwP : t ≤ pos.getD w 0 := (Finset.mem_filter.mp hwU).2
      have hlp : t ≤ lastPos.getD u 0 :=
        (hO.lastPos_iff t ht_lt u hu huP).mp ⟨w, hwF, hwP, hSh_adj ▸ hradj.2.2⟩
      exact ⟨hradj.1, huP, hlp⟩
    · wr_omega
  · rintro ⟨huV, huP, hlp⟩
    obtain ⟨w, hwF, hwP, hadj⟩ := (hO.lastPos_iff t ht_lt u hu huP).mpr hlp
    have hwU : w ∈ suffixFinset pos F₀_simp.n t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hwF, hwP⟩
    have hwV : w ∈ aliveFinset alive F₀_simp.n := hI.suffix_sub hwU
    have huU : u ∉ suffixFinset pos F₀_simp.n t := by
      simp only [suffixFinset, Finset.mem_filter, Finset.mem_range, not_and]; intro _; wr_omega
    have hQadj : (suffixQuotient (residualGraph (rimAugGraph J Ω) (aliveFinset alive F₀_simp.n))
        (suffixFinset pos F₀_simp.n t)).adj.Adj u F₀_simp.n := by
      rw [suffixQuotient_adj_iff]
      exact Or.inr (Or.inl ⟨by wr_omega, huU, hres_n.symm,
        w, hwU, residualGraph_adj_iff.mpr ⟨huV, hwV, hSh_adj ▸ hadj⟩⟩)
    rw [← hI.s_adj] at hQadj
    exact hQadj.2

/-! ## Pure graph, incidence, and potential helpers for the sweep -/

/-- For a simple graph `G`, every edge `j < G.m` has distinct endpoints, so `u ∉ incNbrList G u`. -/
theorem not_mem_incNbrList_self_of_isSimple {G : Graph} (hS : G.IsSimple) (u : ℕ) :
    u ∉ incNbrList G u := by
  intro hmem
  simp only [incNbrList, incidences, dirIncidences, List.mem_map, List.mem_filter,
    List.mem_flatMap, List.mem_range, decide_eq_true_eq] at hmem
  obtain ⟨⟨v, j⟩, ⟨⟨t, ⟨⟨k, hk, ht⟩, htu⟩, hvj⟩, hvu⟩⟩ := hmem
  have hne : (G.edges.getD k (0, 0)).1 ≠ (G.edges.getD k (0, 0)).2 := by
    rw [List.getD_eq_getElem _ _ hk]
    exact hS.2.1 _ (List.getElem_mem hk)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · simp only [Prod.mk.injEq] at hvj; exact hne (htu.trans (hvj.1.trans hvu).symm)
  · simp only [Prod.mk.injEq] at hvj; exact hne ((hvj.1.trans hvu).trans htu.symm)

/-- For a simple graph `G`, `incNbrList G u` has no duplicates. -/
theorem incNbrList_nodup_of_isSimple {G : Graph} (hS : G.IsSimple) (u : ℕ) :
    (incNbrList G u).Nodup := by
  have hsub : ∀ k ≤ G.m,
      ((((List.range k).flatMap fun j =>
          let e := G.edges.getD j (0, 0)
          [(e.1, e.2, j), (e.2, e.1, j)]).filter fun t => t.1 = u).map fun t => t.2.1).Nodup := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < G.m := by wr_omega
      have hne : (G.edges.getD k (0, 0)).1 ≠ (G.edges.getD k (0, 0)).2 := by
        rw [List.getD_eq_getElem _ _ hk_lt]; exact hS.2.1 _ (List.getElem_mem hk_lt)
      have hprev_nodup := ih (by wr_omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.filter_append, List.map_append]
      -- Helper: if `(G.edges.getD k (0, 0))` joins `u` and `v`, then `v` did not appear for `j < k`.
      have hnot_prev : ∀ v, Joins (G.edges.getD k (0, 0)) u v →
          v ∉ ((((List.range k).flatMap fun j =>
            let e := G.edges.getD j (0, 0)
            [(e.1, e.2, j), (e.2, e.1, j)]).filter fun t => t.1 = u).map fun t => t.2.1) := by
        intro v hJk hmem
        simp only [List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range,
          decide_eq_true_eq] at hmem
        obtain ⟨t, ⟨⟨j, hj, ht⟩, htu⟩, htv⟩ := hmem
        have hj_lt : j < G.m := by wr_omega
        have hJj : Joins (G.edges.getD j (0, 0)) u v := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact Or.inl ⟨htu, htv⟩
          · exact Or.inr ⟨htv, htu⟩
        have hsym_eq : s((G.edges[j]'hj_lt).1, (G.edges[j]'hj_lt).2) =
            s((G.edges[k]'hk_lt).1, (G.edges[k]'hk_lt).2) := by
          rw [List.getD_eq_getElem _ _ hj_lt] at hJj
          rw [List.getD_eq_getElem _ _ hk_lt] at hJk
          rcases hJj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJk with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · rw [h1, h2, h3, h4]
          · rw [h1, h2, h3, h4, Sym2.eq_swap]
          · rw [h1, h2, h3, h4, Sym2.eq_swap]
          · rw [h1, h2, h3, h4]
        have hnd := List.nodup_iff_injective_getElem.mp hS.2.2
        have hidx : (⟨j, by simp [Graph.m] at hj_lt; simp [hj_lt]⟩ : Fin (G.edges.map fun e => s(e.1, e.2)).length) =
            ⟨k, by simp [Graph.m] at hk_lt; simp [hk_lt]⟩ :=
          hnd (by simp only [List.getElem_map]; exact hsym_eq)
        have hjk : j = k := congrArg Fin.val hidx
        wr_omega
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
      by_cases h1 : (G.edges.getD k (0, 0)).1 = u
      · have h2 : ¬ (G.edges.getD k (0, 0)).2 = u := by wr_omega
        simp only [h1, h2, ↓reduceIte, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨hprev_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        intro hxy; subst hxy
        exact hnot_prev _ (Or.inl ⟨h1, rfl⟩) hx
      · by_cases h2 : (G.edges.getD k (0, 0)).2 = u
        · simp only [h1, h2, ↓reduceIte, List.map_cons, List.map_nil]
          rw [List.nodup_append]
          refine ⟨hprev_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
          rw [List.mem_singleton.mp hy]
          intro hxy; subst hxy
          exact hnot_prev _ (Or.inr ⟨rfl, h2⟩) hx
        · simp only [h1, h2, ↓reduceIte, List.map_nil, List.append_nil]
          exact hprev_nodup
  simpa [incNbrList, incidences, dirIncidences, List.map_map, Function.comp_def] using
    hsub G.m le_rfl

/-- Sum of `incNbrList` lengths over all vertices of a valid graph `G` is `2 * G.m`. -/
theorem sum_incNbrList_length {G : Graph} (hV : G.IsValid) :
    (Finset.range G.n).sum (fun v => (incNbrList G v).length) = 2 * G.m := by
  have h1 : ∀ k, (Finset.range k).sum (fun v => (incNbrList G v).length) = start (incNbrList G) k := by
    intro k; induction k with
    | zero => simp [start]
    | succ k ih => rw [Finset.sum_range_succ, ih, start_succ]
  rw [h1 G.n]
  have htot := start_incNbrList_eq hV
  wr_omega

/-- Any edgeless `ColoredGraph numColors` on `n > 0` vertices has treewidth `0` (and hence `≤ k`). -/
theorem coloredGraph_tw_of_edges_empty {numColors k : ℕ} (G : ColoredGraph numColors)
    (hn : 0 < G.n) (he : G.edges = ∅) : G.HasTreewidthAtMost k := by
  let D : TreeDecomp :=
    ⟨List.ofFn fun i : Fin G.n => [i.1], List.ofFn fun i : Fin (G.n - 1) => (0, i.1 + 1)⟩
  have hDk : D.k = G.n := by simp [D, TreeDecomp.k]
  have hbag : ∀ i (hi : i < G.n), D.bag i = {i} := fun i hi => by
    unfold TreeDecomp.bag; dsimp only [D]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]; simp
  have htree_adj : ∀ a b : Fin D.k, D.tree.Adj a b ↔
      (a.1 = 0 ∧ b.1 ≠ 0) ∨ (b.1 = 0 ∧ a.1 ≠ 0) := by
    intro a b
    simp only [TreeDecomp.tree, D, Joins, List.mem_ofFn]
    constructor
    · rintro ⟨hne, e, ⟨i, rfl⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · left; exact ⟨h1.symm, by dsimp at h2; wr_omega⟩
      · right; exact ⟨h1.symm, by dsimp at h2; wr_omega⟩
    · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · refine ⟨fun h => hb (by rw [← h, ha]), (0, b.1), ⟨⟨b.1 - 1, by have := b.2; simp [D, TreeDecomp.k] at this; wr_omega⟩, ?_⟩, Or.inl ⟨ha.symm, rfl⟩⟩
        ext <;> simp; wr_omega
      · refine ⟨fun h => ha (by rw [h, hb]), (0, a.1), ⟨⟨a.1 - 1, by have := a.2; simp [D, TreeDecomp.k] at this; wr_omega⟩, ?_⟩, Or.inr ⟨hb.symm, rfl⟩⟩
        ext <;> simp; wr_omega
  have htree : D.tree.IsTree := by
    have : Nonempty (Fin D.k) := ⟨⟨0, by rw [hDk]; exact hn⟩⟩
    refine ⟨⟨fun a b => ?_⟩, ?_⟩
    · let z : Fin D.k := ⟨0, by rw [hDk]; exact hn⟩
      have hreach : ∀ x : Fin D.k, D.tree.Reachable z x := fun x => by
        by_cases hx : x.1 = 0
        · have : z = x := Fin.ext hx.symm; rw [this]
        · exact SimpleGraph.Adj.reachable ((htree_adj z x).mpr (Or.inl ⟨rfl, hx⟩))
      exact (hreach a).symm.trans (hreach b)
    · intro u c hc
      have hlen : 3 ≤ c.length := hc.three_le_length
      have hnd := hc.support_nodup
      cases c with
      | nil => simp at hlen
      | cons h1 w1 =>
        rename_i v1
        cases w1 with
        | nil => simp at hlen
        | cons h2 w2 =>
          rename_i v2
          cases w2 with
          | nil => simp at hlen
          | cons h3 w3 =>
            rename_i v3
            have h1' := (htree_adj u v1).mp h1
            have h2' := (htree_adj v1 v2).mp h2
            have h3' := (htree_adj v2 v3).mp h3
            have hsup : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 w3))).support.tail.Nodup := hnd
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
                have hv2_in : v2 ∈ (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4 w4)).support.tail := by
                  have hlast : u ∈ (SimpleGraph.Walk.cons h4 w4).support := SimpleGraph.Walk.end_mem_support _
                  simp [hv2_eq]
                exact hsup.2.1 hv2_in
            · have hv2 : v2.1 ≠ 0 := by rcases h2' with ⟨_, h⟩ | ⟨_, h⟩; exact h; exact absurd h1b h
              have hv3 : v3.1 = 0 := by rcases h3' with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hv2; exact h
              have hv3_eq : v3 = v1 := Fin.ext (hv3.trans h1b.symm)
              exact hsup.1 (Or.inr (by rw [← hv3_eq]; exact SimpleGraph.Walk.start_mem_support w3))
  have hed_nodup : (D.treeEdges.map fun e => s(e.1, e.2)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [D, List.getElem_map, List.getElem_ofFn] at hij
    rcases Sym2.eq_iff.mp hij with ⟨_, h⟩ | ⟨h, _⟩
    · exact Fin.ext (by wr_omega)
    · wr_omega
  refine ⟨graphOfColored G, D, rfl, graphOfColored_adj G, ⟨fun e he => by
    simp only [D, List.mem_ofFn] at he; obtain ⟨i, rfl⟩ := he
    simp [hDk]; wr_omega,
    hed_nodup, htree, fun h0 => by exfalso; simp [graphOfColored] at h0; wr_omega,
    fun t u hu => by
      have ht : t.1 < G.n := by rw [← hDk]; exact t.2
      rw [hbag t.1 ht, Finset.mem_singleton] at hu; subst hu; simp [graphOfColored, ht],
    fun u hu => ⟨⟨u, by rw [hDk]; exact hu⟩, by rw [hbag u hu]; exact Finset.mem_singleton_self u⟩,
    fun e he' => by simp [graphOfColored, he] at he',
    fun u hu => by
      have hu_lt : u < G.n := by simpa [graphOfColored] using hu
      refine { nonempty := ⟨⟨⟨u, by rw [hDk]; exact hu_lt⟩, by change u ∈ D.bag u; rw [hbag u hu_lt]; exact Finset.mem_singleton_self u⟩⟩,
               preconnected := fun a b => ?_ }
      have ha : a.1.1 = u := by
        have hlt : a.1.1 < G.n := by rw [← hDk]; exact a.1.2
        have hmem : u ∈ D.bag a.1.1 := a.2
        rw [hbag a.1.1 hlt, Finset.mem_singleton] at hmem; exact hmem.symm
      have hb : b.1.1 = u := by
        have hlt : b.1.1 < G.n := by rw [← hDk]; exact b.1.2
        have hmem : u ∈ D.bag b.1.1 := b.2
        rw [hbag b.1.1 hlt, Finset.mem_singleton] at hmem; exact hmem.symm
      rw [Subtype.ext (Fin.ext (ha.trans hb.symm))]⟩,
    fun t => by
      have ht : t.1 < G.n := by rw [← hDk]; exact t.2
      rw [hbag t.1 ht, Finset.card_singleton]; wr_omega⟩

/-- Initial `SweepInv` at `t = 0` with `alive = [1, …, 1]`, `exposed = hasY = [0, …, 0]`,
and `s = (ColoredGraph.empty 1 (n₀ + 1)).flipColor n₀ 0`. -/
theorem sweepInv_init {J : Graph} {Ω : List ℕ} {d b k_miss : ℕ} {F₀_simp : Graph}
    {ord pos lastPos : List ℕ}
    (hS : (Society.mk J Ω).IsValid) (hSh_n : F₀_simp.n = (rimAugGraph J Ω).n)
    (_hO : RevDistOrder F₀_simp (outerHub J) ord pos lastPos) :
    let n₀ := F₀_simp.n
    let s₀ := (ColoredGraph.empty 1 (n₀ + 1)).flipColor (u := n₀) (by simp [ColoredGraph.empty]) ⟨0, Nat.zero_lt_one⟩
    SweepInv J Ω d b F₀_simp ord pos lastPos k_miss 0
      (List.replicate n₀ 1) (List.replicate n₀ 0) (List.replicate n₀ 0) s₀ := by
  intro n₀ s₀
  have hn0 : 0 < n₀ := by rw [show n₀ = F₀_simp.n from rfl, hSh_n, rimAugGraph_n]; wr_omega
  have halive_eq : aliveFinset (List.replicate n₀ 1) n₀ = Finset.range n₀ := by
    ext v; simp only [aliveFinset, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hv; rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hv), List.getElem_replicate]
  refine ⟨by simp [n₀], by simp [n₀], by simp [n₀],
    fun v hv => Or.inr (by rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hv), List.getElem_replicate]),
    fun v hv => Or.inl (by rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hv), List.getElem_replicate]),
    fun v hv => Or.inl (by rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hv), List.getElem_replicate]),
    Nat.zero_le _, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [halive_eq]; exact Finset.filter_subset _ _
  · intro v hv
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hv), List.getElem_replicate]
    simp
  · intro v hv
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hv), List.getElem_replicate]
    simp
  · refine ⟨[], ?_⟩
    rw [halive_eq]; change IsClearingSequence J Ω d b [] (Finset.range F₀_simp.n)
    rw [hSh_n]; exact IsClearingSequence.nil
  · ext v
    simp [s₀, n₀, ColoredGraph.flipColor, ColoredGraph.empty, Finset.mem_singleton]
  · ext u v
    have hF0_val := rimAugGraph_isValid hS
    have hres_n : (residualGraph (rimAugGraph J Ω) (aliveFinset (List.replicate n₀ 1) F₀_simp.n)).n = n₀ := by
      simp [residualGraph, n₀, hSh_n]
    have hU : suffixFinset pos n₀ 0 = Finset.range n₀ := by
      ext x; simp [suffixFinset]
    rw [suffixQuotient_adj_iff, hU]
    simp only [ColoredGraph.adj, s₀, ColoredGraph.flipColor, ColoredGraph.empty,
      Finset.notMem_empty, and_false, false_iff, not_or]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hu, _, huU, _⟩; exact huU (Finset.mem_range.mpr (by wr_omega))
    · rintro ⟨hu, huU, _⟩; exact huU (Finset.mem_range.mpr (by wr_omega))
    · rintro ⟨hv, hvU, _⟩; exact hvU (Finset.mem_range.mpr (by wr_omega))
  · exact coloredGraph_tw_of_edges_empty s₀ (by simp [s₀, ColoredGraph.flipColor, ColoredGraph.empty]) rfl

/-- Initial potential bounds at `t = 0`: `sweepOpPot ≤ 2 * F₀_simp.m + 4 * n₀` and
`sweepDegPot = 4 * F₀_simp.m`. -/
theorem sweep_init_pots {F₀_simp : Graph} {pos : List ℕ} (hV : F₀_simp.IsValid) :
    let n₀ := F₀_simp.n
    let s₀ := (ColoredGraph.empty 1 (n₀ + 1)).flipColor (u := n₀) (by simp [ColoredGraph.empty]) ⟨0, Nat.zero_lt_one⟩
    sweepOpPot F₀_simp pos 0 (List.replicate n₀ 1) s₀ ≤ 2 * F₀_simp.m + 4 * n₀ ∧
    sweepDegPot F₀_simp pos 0 (List.replicate n₀ 1) = 4 * F₀_simp.m := by
  intro n₀ s₀
  have halive : aliveFinset (List.replicate n₀ 1) n₀ = Finset.range n₀ := by
    ext v; simp only [aliveFinset, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hv; rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hv), List.getElem_replicate]
  have hsuff : suffixFinset pos n₀ 0 = Finset.range n₀ := by ext v; simp [suffixFinset]
  constructor
  · unfold sweepOpPot; dsimp only
    have h1 : (F₀_simp.edges.filter fun e => 0 ≤ max (pos.getD e.1 0) (pos.getD e.2 0)).length ≤ F₀_simp.m :=
      List.length_filter_le _ _
    have h2 : s₀.edges = ∅ := rfl
    rw [h2, halive, Finset.card_range]
    simp only [Finset.filter_empty, Finset.card_empty]
    wr_omega
  · unfold sweepDegPot; dsimp only
    rw [halive, hsuff, sum_incNbrList_length hV]
    wr_omega

/-- At the end of the sweep (`t = n₀ - 1`), `outerHub J ∈ V_F` and `residualGraph F₀ V_F` has
treewidth at most `k_miss + 1` (and so does any simple shadow of it). -/
theorem sweep_end_residual {J : Graph} {Ω : List ℕ} {d b k_miss : ℕ} {F₀_simp : Graph}
    {ord pos lastPos alive exposed hasY : List ℕ} {s : ColoredGraph 1}
    (hS : (Society.mk J Ω).IsValid) (hSh_n : F₀_simp.n = (rimAugGraph J Ω).n)
    (hO : RevDistOrder F₀_simp (outerHub J) ord pos lastPos)
    (hI : SweepInv J Ω d b F₀_simp ord pos lastPos k_miss (F₀_simp.n - 1) alive exposed hasY s) :
    let V_F := aliveFinset alive F₀_simp.n
    outerHub J ∈ V_F ∧
    (∀ F_simp : Graph, F_simp.n = (rimAugGraph J Ω).n → F_simp.IsValid →
      F_simp.adj = (residualGraph (rimAugGraph J Ω) V_F).adj →
      ∃ D : TreeDecomp, D.IsTreeDecomposition F_simp ∧ D.WidthAtMost (k_miss + 1)) := by
  intro V_F
  have hn0 : 0 < F₀_simp.n := by rw [hSh_n, rimAugGraph_n]; wr_omega
  have hU_last : suffixFinset pos F₀_simp.n (F₀_simp.n - 1) = {outerHub J} :=
    suffixFinset_last hO hn0
  have hhub_in : outerHub J ∈ V_F := by
    have := hI.suffix_sub; rw [hU_last] at this
    exact this (Finset.mem_singleton_self _)
  refine ⟨hhub_in, fun F_simp hFn hFval hFadj => ?_⟩
  have hF_val : (residualGraph (rimAugGraph J Ω) V_F).IsValid :=
    residualGraph_isValid (rimAugGraph_isValid hS) V_F
  have hQ_tw : ∃ D : TreeDecomp,
      D.IsTreeDecomposition (suffixQuotient (residualGraph (rimAugGraph J Ω) V_F) {outerHub J}) ∧
      D.WidthAtMost (k_miss + 1) := by
    obtain ⟨G₀, D, hG₀n, hG₀adj, hD, hw⟩ := hI.s_tw
    refine ⟨D, ?_, hw⟩
    have hD_adj := hI.s_adj
    rw [hU_last] at hD_adj
    have hQn : (suffixQuotient (residualGraph (rimAugGraph J Ω) V_F) {outerHub J}).n = s.n := by
      simp [suffixQuotient, residualGraph, hI.s_n, hSh_n]
    have hQval := (suffixQuotient_isSimple (residualGraph (rimAugGraph J Ω) V_F) {outerHub J}).1
    refine ⟨hD.1, hD.2.1, hD.2.2.1, fun h0 => hD.2.2.2.1 (by wr_omega),
      fun t u hu => by have := hD.2.2.2.2.1 t u hu; wr_omega,
      fun u hu => hD.2.2.2.2.2.1 u (by wr_omega),
      fun e he => ?_, fun u hu => hD.2.2.2.2.2.2.2 u (by wr_omega)⟩
    have hev := hQval e he
    by_cases heq : e.1 = e.2
    · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 e.1 (by wr_omega)
      exact ⟨t, ht, heq ▸ ht⟩
    · have hQadj : (suffixQuotient (residualGraph (rimAugGraph J Ω) V_F) {outerHub J}).adj.Adj e.1 e.2 :=
        ⟨heq, e, he, Or.inl ⟨rfl, rfl⟩⟩
      rw [← hD_adj, ← hG₀adj] at hQadj
      obtain ⟨_, e', he', hJ⟩ := hQadj
      obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e' he'
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨t, h1 ▸ ht1, h2 ▸ ht2⟩
      · exact ⟨t, h2 ▸ ht2, h1 ▸ ht1⟩
  exact suffixQuotient_singleton_tw hF_val (by simp [residualGraph, outerHub, rimAugGraph_n])
    hFval (by simp [residualGraph, hFn]) hFadj hQ_tw

/-! ## Word-RAM procedures of the clearing sweep -/

/-- Delete a hit centre vertex `x` and all its incident active edges from the dynamic graph. -/
wram_def sweepDelete (pDel : ℕ) (oS, nbS, alive, exposed, hasY, n0, b, x) {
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

/-- Expose `v = ord[t]` from the hidden suffix `U_t`: add active edges `(u, v)` to exposed
neighbours, remove expired `(u, n0)` edges (`lastPos[u] = t`), add `(v, n0)` if `t < lastPos[v]`,
and mark `exposed[v] := 1`. -/
wram_def sweepExpose (pAdd pDel : ℕ) (oS, nbS, exposed, hasY, lastPos, n0, b, t, v) {
  lo := mem[oS + v]
  hi := mem[oS + v + 1]
  for idx in lo .. hi {
    u := mem[nbS + idx]
    eu := mem[exposed + u]
    if eu {
      skip
      z := pAdd(b, u, v)
      hyu := mem[hasY + u]
      if hyu {
        lpu := mem[lastPos + u]
        if lpu == t {
          mem[hasY + u] := 0
          z := pDel(b, u, n0)
        }
      }
    }
    skip
  }
  lpv := mem[lastPos + v]
  if t < lpv {
    mem[hasY + v] := 1
    z := pAdd(b, v, n0)
  }
  mem[exposed + v] := 1
  return 0
}

/-- Full clearing sweep of Theorem 9.1: initializes the dynamic MSO₂ structure on
`n0 + 1` vertices with `kDyn = k_miss + 1` and formula `squareGridDynFormula p` at `phiAddr`,
marks `y = n0` with colour `0`, and sweeps `t = 0 .. n0 - 2`, leaving `alive[0 .. n0 - 1]` at `h`
and returning the bump-allocator end pointer `dynEnd`. -/
wram_def clearingSweep (pInit pFlip pQuery pDelStep pExpStep : ℕ)
    (oS, nbS, ord, lastPos, n0, kDyn, phiAddr, phiLen, h) {
  for i in 0 .. n0 {
    mem[h + i] := 1
  }
  exposed := h + n0
  hasY := exposed + n0
  dynHp := hasY + n0
  twoM := mem[oS + n0]
  mOps := twoM + 4 * n0 + 2
  dynEnd := pInit(n0 + 1, mOps, kDyn, 1, phiAddr, phiLen, dynHp)
  b := mem[dynHp]
  z := pFlip(b, n0, 0)
  t := 0
  lim := n0 - 1
  while t < lim {
    x := pQuery(b)
    if x < n0 + 1 {
      z := pDelStep(oS, nbS, h, exposed, hasY, n0, b, x)
    } else {
      v := mem[ord + t]
      z := pExpStep(oS, nbS, exposed, hasY, lastPos, n0, b, t, v)
      t := t + 1
    }
    skip
  }
  return dynEnd
}

/-! ## Functional models and verified specs for `sweepDelete` and `sweepExpose` -/

/-- Pure model of the `for` loop in `sweepDelete`: starting from dynamic state `s`, deletes
`s(x, u)` for each `u` in `nbrs.take j` with `exposed[u] ≠ 0`, returning `(s', opsUsed)`. -/
noncomputable def delLoopModel (s : ColoredGraph 1) (x : ℕ) (exposed nbrs : List ℕ) :
    ℕ → ColoredGraph 1 × ℕ
  | 0 => (s, 0)
  | j + 1 =>
    let (sj, oj) := delLoopModel s x exposed nbrs j
    let u := nbrs.getD j 0
    if exposed.getD u 0 ≠ 0 then (sj.delEdge x u, oj + 1) else (sj, oj)

/-- Version of `delLoopModel_inv` with explicit `j ≤ nbrs.length` so `ops` matches cleanly. -/
theorem delLoopModel_spec (s : ColoredGraph 1) (x : ℕ) (exposed nbrs : List ℕ) :
    ∀ j ≤ nbrs.length,
      let r := delLoopModel s x exposed nbrs j
      r.1.n = s.n ∧ r.1.color = s.color ∧ r.1.edges ⊆ s.edges ∧
      (∀ ed, ed ∈ r.1.edges ↔ ed ∈ s.edges ∧
        ∀ i < j, exposed.getD (nbrs.getD i 0) 0 ≠ 0 → ed ≠ s(x, nbrs.getD i 0)) ∧
      r.2 = ((nbrs.take j).filter fun u => exposed.getD u 0 ≠ 0).length
  | 0, _ => by simp [delLoopModel]
  | j + 1, hj => by
    obtain ⟨hn, hcol, hsub, hed, hops⟩ := delLoopModel_spec s x exposed nbrs j (by wr_omega)
    have hj_lt : j < nbrs.length := by wr_omega
    simp only [delLoopModel]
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
        simp only [List.getD_eq_getElem?_getD] at heu
        simp [heu]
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
        simp only [List.getD_eq_getElem?_getD] at heu
        simp [heu]

private lemma sym2_eq_of_mem {a b : ℕ} {ed : Sym2 ℕ} (hab : a ≠ b) (ha : a ∈ ed) (hb : b ∈ ed) :
    ed = s(a, b) := by
  induction ed using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab

/-- Total output of `sweepDelete` on `(s, alive, exposed, hasY, x)`. -/
noncomputable def delStepOut (s : ColoredGraph 1) (n₀ x : ℕ)
    (exposed hasY nbrs : List ℕ) : ColoredGraph 1 × ℕ :=
  let s1 := if hasY.getD x 0 ≠ 0 then s.delEdge x n₀ else s
  let o1 := if hasY.getD x 0 ≠ 0 then 1 else 0
  let r := delLoopModel s1 x (exposed.set x 0) nbrs nbrs.length
  (r.1, o1 + r.2)

/-- Pure correctness and potential-drop theorem for `sweepDelete`. -/
theorem delStepOut_preserves {J : Graph} {Ω : List ℕ} {d b k_miss t x : ℕ}
    {F₀_simp : Graph} {ord pos lastPos alive exposed hasY : List ℕ} {s : ColoredGraph 1}
    (hS : (Society.mk J Ω).IsValid) (hSh_s : F₀_simp.IsSimple)
    (hSh_n : F₀_simp.n = (rimAugGraph J Ω).n)
    (hSh_adj : F₀_simp.adj = (rimAugGraph J Ω).adj)
    (hO : RevDistOrder F₀_simp (outerHub J) ord pos lastPos)
    (hI : SweepInv J Ω d b F₀_simp ord pos lastPos k_miss t alive exposed hasY s)
    (hx_lt : x < F₀_simp.n) (hx_exp : exposed.getD x 0 = 1)
    (hclear : ∃ xs, IsClearingSequence J Ω d b xs ((aliveFinset alive F₀_simp.n).erase x)) :
    let n₀ := F₀_simp.n
    let nbrs := incNbrList F₀_simp x
    let out := delStepOut s n₀ x exposed hasY nbrs
    let alive' := alive.set x 0
    let exposed' := exposed.set x 0
    let hasY' := hasY.set x 0
    SweepInv J Ω d b F₀_simp ord pos lastPos k_miss t alive' exposed' hasY' out.1 ∧
    sweepOpPot F₀_simp pos t alive' out.1 + out.2 + 1 = sweepOpPot F₀_simp pos t alive s ∧
    sweepDegPot F₀_simp pos t alive' + nbrs.length = sweepDegPot F₀_simp pos t alive := by
  intro n₀ nbrs out alive' exposed' hasY'
  have hF0_val := rimAugGraph_isValid hS
  have ⟨hx_V, hx_pos⟩ := (hI.exposed_iff x hx_lt).mp hx_exp
  have halive'_eq : aliveFinset alive' n₀ = (aliveFinset alive n₀).erase x := by
    ext v; simp only [aliveFinset, alive', Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    by_cases hvx : v = x
    · subst hvx
      have h0 : (alive.set v 0).getD v 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hI.alive_len]; exact hx_lt),
            List.getElem_set_self]
      simp only [List.getD_eq_getElem?_getD] at h0
      simp [h0]
    · simp only [hvx, ne_eq, not_false_eq_true, true_and]
      have : (alive.set x 0).getD v 0 = alive.getD v 0 := by
        by_cases hv : v < n₀
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hI.alive_len]; exact hv),
              List.getElem_set_ne (Ne.symm hvx), List.getD_eq_getElem _ _ (by rw [hI.alive_len]; exact hv)]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_set, hI.alive_len]; wr_omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hI.alive_len]; wr_omega)]
      rw [this]
  have hget_set_ne : ∀ (l : List ℕ) (v : ℕ), l.length = n₀ → v < n₀ → v ≠ x →
      (l.set x 0).getD v 0 = l.getD v 0 := fun l v hl hv hvx => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hl]; exact hv), List.getElem_set_ne (Ne.symm hvx),
        List.getD_eq_getElem _ _ (by rw [hl]; exact hv)]
  have hget_set_eq : ∀ (l : List ℕ), l.length = n₀ → (l.set x 0).getD x 0 = 0 := fun l hl => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hl]; exact hx_lt), List.getElem_set_self]
  let s1 := if hasY.getD x 0 ≠ 0 then s.delEdge x n₀ else s
  let o1 := if hasY.getD x 0 ≠ 0 then 1 else 0
  obtain ⟨hn1, hcol1, hsub1, hed1, hops1⟩ :=
    delLoopModel_spec s1 x exposed' nbrs nbrs.length le_rfl
  -- Exact characterization of `out.1.edges`: `s.edges` minus all edges incident to `x`!
  have hs1_edges : ∀ ed, ed ∈ s1.edges ↔ ed ∈ s.edges ∧ ed ≠ s(x, n₀) := by
    intro ed; simp only [s1]
    split_ifs with hhy
    · simp [ColoredGraph.delEdge, Finset.mem_erase, and_comm]
    · have hhy0 : hasY.getD x 0 = 0 := not_ne_iff.mp hhy
      have hnot : s(x, n₀) ∉ s.edges := by
        rw [hI.mem_edges_iff_hub hS hSh_n hSh_adj hO hx_lt, hhy0]; decide
      exact ⟨fun h => ⟨h, fun heq => hnot (heq ▸ h)⟩, fun h => h.1⟩
  have hout_edges : ∀ ed, ed ∈ out.1.edges ↔ ed ∈ s.edges ∧ x ∉ ed := by
    intro ed
    change ed ∈ (delLoopModel s1 x exposed' nbrs nbrs.length).1.edges ↔ _
    rw [hed1 ed, hs1_edges ed]
    constructor
    · rintro ⟨⟨hes, hnen0⟩, hall⟩
      refine ⟨hes, fun hxmem => ?_⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hxmem
      have hvalid := s.edges_valid s(x, w) hes
      have hxw_ne : x ≠ w := by simpa [Sym2.mk_isDiag_iff] using hvalid.1
      have hw_lt : w < n₀ + 1 := by
        have := hvalid.2 w (Sym2.mem_mk_right x w); have := hI.s_n; wr_omega
      by_cases hwn : w = n₀
      · subst hwn; exact hnen0 rfl
      · have hw_n0 : w < n₀ := by wr_omega
        have ⟨_, hew, hadj⟩ := (hI.mem_edges_iff_inner hS hSh_n hSh_adj hx_lt hw_n0).mp hes
        have hw_mem : w ∈ nbrs := by
          obtain ⟨_, e, he, hJ⟩ := hadj
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
          simp only [nbrs, incNbrList, incidences, dirIncidences, List.mem_map, List.mem_filter,
            List.mem_flatMap, List.mem_range, decide_eq_true_eq]
          refine ⟨(w, j), ⟨(x, w, j), ⟨⟨j, hj, ?_⟩, rfl⟩, rfl⟩, rfl⟩
          rw [List.getD_eq_getElem _ _ hj]
          rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · simp [h1, h2]
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hw_mem
        have hi_getD : nbrs.getD i 0 = w := by rw [List.getD_eq_getElem _ _ hi, hget]
        have hew' : exposed'.getD (nbrs.getD i 0) 0 ≠ 0 := by
          rw [hi_getD, hget_set_ne exposed w hI.exposed_len hw_n0 (Ne.symm hxw_ne), hew]; decide
        exact hall i hi hew' (by rw [hi_getD])
    · rintro ⟨hes, hxnot⟩
      refine ⟨⟨hes, fun heq => hxnot (heq ▸ Sym2.mem_mk_left x n₀)⟩,
        fun i _ _ heq => hxnot (heq ▸ Sym2.mem_mk_left x _)⟩
  -- `out.1.edges = s.edges.filter (· ∉ {ed | x ∈ ed})`
  have hout_edges_eq : out.1.edges = s.edges.filter fun ed => x ∉ ed := by
    ext ed; simp only [hout_edges, Finset.mem_filter]
  have hs1_n : s1.n = n₀ + 1 := by simp only [s1]; split_ifs <;> simp [ColoredGraph.delEdge, hI.s_n, n₀]
  have hs1_col : s1.color ⟨0, Nat.zero_lt_one⟩ = {n₀} := by
    simp only [s1]; split_ifs <;> simpa [ColoredGraph.delEdge, n₀] using hI.s_col
  -- Count `out.2`: equals `(s.edges.filter fun ed => x ∈ ed).card`!
  have hout_ops_eq : out.2 = (s.edges.filter fun ed => x ∈ ed).card := by
    change o1 + (delLoopModel s1 x exposed' nbrs nbrs.length).2 = _
    rw [hops1, List.take_length]
    have hnd_nbrs : nbrs.Nodup := incNbrList_nodup_of_isSimple hSh_s x
    have hnd_filt : (nbrs.filter fun u => exposed'.getD u 0 ≠ 0).Nodup := hnd_nbrs.filter _
    have hlen_card : (nbrs.filter fun u => exposed'.getD u 0 ≠ 0).length =
        ((nbrs.filter fun u => exposed'.getD u 0 ≠ 0).toFinset).card :=
      (List.toFinset_card_of_nodup hnd_filt).symm
    -- Split `s.edges.filter (x ∈ ·)` into `{s(x, n₀)}` (if `hasY[x] ≠ 0`) and `image (s(x, ·)) filt`!
    let filt := (nbrs.filter fun u => exposed'.getD u 0 ≠ 0).toFinset
    have himg_eq : filt.image (fun u => s(x, u)) =
        (s.edges.filter fun ed => x ∈ ed ∧ n₀ ∉ ed) := by
      ext ed; simp only [Finset.mem_image, filt, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨hu_nbr, hue⟩, rfl⟩
        have hux : u ≠ x := by intro h; subst h; exact not_mem_incNbrList_self_of_isSimple hSh_s u hu_nbr
        have hadj : F₀_simp.adj.Adj x u := by
          simp only [nbrs, incNbrList, incidences, dirIncidences, List.mem_map, List.mem_filter,
            List.mem_flatMap, List.mem_range, decide_eq_true_eq] at hu_nbr
          obtain ⟨⟨w, j⟩, ⟨⟨t, ⟨⟨k, hk, ht⟩, htx⟩, hwj⟩, hwu⟩⟩ := hu_nbr
          refine ⟨Ne.symm hux, F₀_simp.edges[k]'hk, List.getElem_mem hk, ?_⟩
          rw [List.getD_eq_getElem _ _ hk] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;>
            (simp only [Prod.mk.injEq] at hwj; subst htx; subst hwu;
              first | exact Or.inl ⟨rfl, hwj.1⟩ | exact Or.inr ⟨hwj.1, rfl⟩)
        have hu_lt : u < n₀ := by
          obtain ⟨_, e, he, hJ⟩ := hadj; have := hSh_s.1 e he
          rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact this.2; exact this.1]
        have heu1 : exposed.getD u 0 = 1 := by
          rw [hget_set_ne exposed u hI.exposed_len hu_lt hux] at hue
          rcases hI.exposed_bin u hu_lt with h0 | h1; exact absurd h0 hue; exact h1
        exact ⟨(hI.mem_edges_iff_inner hS hSh_n hSh_adj hx_lt hu_lt).mpr ⟨hx_exp, heu1, hadj⟩,
          Sym2.mem_mk_left x u, by simp [Sym2.mem_iff]; wr_omega⟩
      · rintro ⟨hes, hxmem, hn0not⟩
        obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hxmem
        have hvalid := s.edges_valid s(x, u) hes
        have hxu : x ≠ u := by simpa [Sym2.mk_isDiag_iff] using hvalid.1
        have hu_lt : u < n₀ := by
          have := hvalid.2 u (Sym2.mem_mk_right x u)
          have := hI.s_n
          have hne_n0 : u ≠ n₀ := fun h => hn0not (h ▸ Sym2.mem_mk_right x u)
          wr_omega
        have ⟨_, heu, hadj⟩ := (hI.mem_edges_iff_inner hS hSh_n hSh_adj hx_lt hu_lt).mp hes
        have hu_nbr : u ∈ nbrs := by
          obtain ⟨_, e, he, hJ⟩ := hadj
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
          simp only [nbrs, incNbrList, incidences, dirIncidences, List.mem_map, List.mem_filter,
            List.mem_flatMap, List.mem_range, decide_eq_true_eq]
          refine ⟨(u, j), ⟨(x, u, j), ⟨⟨j, hj, ?_⟩, rfl⟩, rfl⟩, rfl⟩
          rw [List.getD_eq_getElem _ _ hj]
          rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · simp [h1, h2]
        refine ⟨u, ⟨hu_nbr, ?_⟩, rfl⟩
        rw [hget_set_ne exposed u hI.exposed_len hu_lt (Ne.symm hxu), heu]; decide
    have hinj : Set.InjOn (fun u => s(x, u)) (filt : Set ℕ) := fun a _ b _ hab => by
      rcases Sym2.eq_iff.mp hab with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    have hcard_inner : (s.edges.filter fun ed => x ∈ ed ∧ n₀ ∉ ed).card = filt.card := by
      rw [← himg_eq, Finset.card_image_of_injOn hinj]
    have hcard_hub : (s.edges.filter fun ed => x ∈ ed ∧ n₀ ∈ ed).card = o1 := by
      have hset : (s.edges.filter fun ed => x ∈ ed ∧ n₀ ∈ ed) =
          if hasY.getD x 0 ≠ 0 then {s(x, n₀)} else ∅ := by
        ext ed; simp only [Finset.mem_filter]
        split_ifs with hhy
        · have hhy1 : hasY.getD x 0 = 1 := (hI.hasY_bin x hx_lt).resolve_left hhy
          have hmem : s(x, n₀) ∈ s.edges := (hI.mem_edges_iff_hub hS hSh_n hSh_adj hO hx_lt).mpr hhy1
          simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨_, hx1, hn1⟩
            exact sym2_eq_of_mem (by wr_omega) hx1 hn1
          · rintro rfl; exact ⟨hmem, Sym2.mem_mk_left x n₀, Sym2.mem_mk_right x n₀⟩
        · simp only [Finset.notMem_empty, iff_false]
          rintro ⟨hes, hx1, hn1⟩
          have heq : ed = s(x, n₀) := sym2_eq_of_mem (by wr_omega) hx1 hn1
          subst heq
          have hhy1 := (hI.mem_edges_iff_hub hS hSh_n hSh_adj hO hx_lt).mp hes
          exact hhy (by wr_omega)
      rw [hset]; simp only [o1]; split_ifs <;> simp
    have hsplit_card : (s.edges.filter fun ed => x ∈ ed).card =
        (s.edges.filter fun ed => x ∈ ed ∧ n₀ ∈ ed).card +
        (s.edges.filter fun ed => x ∈ ed ∧ n₀ ∉ ed).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext ed; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro ed h1 h2; simp at h1 h2; exact h2.2.2 h1.2.2
    rw [hsplit_card, hcard_hub, hcard_inner, hlen_card]
  -- Now prove the 3 conclusions!
  refine ⟨?_, ?_, ?_⟩
  · -- `SweepInv`
    refine ⟨by simp [alive', hI.alive_len], by simp [exposed', hI.exposed_len],
      by simp [hasY', hI.hasY_len], ?_, ?_, ?_,
      hI.t_le, ?_, ?_, ?_, by rw [halive'_eq]; exact hclear,
      by change (delLoopModel s1 x exposed' nbrs nbrs.length).1.n = n₀ + 1; rw [hn1, hs1_n],
      by change (delLoopModel s1 x exposed' nbrs nbrs.length).1.color ⟨0, _⟩ = {n₀}; rw [hcol1, hs1_col],
      ?_, ?_⟩
    · intro v hv; by_cases hvx : v = x
      · subst hvx; left; exact hget_set_eq alive hI.alive_len
      · rw [hget_set_ne alive v hI.alive_len hv hvx]; exact hI.alive_bin v hv
    · intro v hv; by_cases hvx : v = x
      · subst hvx; left; exact hget_set_eq exposed hI.exposed_len
      · rw [hget_set_ne exposed v hI.exposed_len hv hvx]; exact hI.exposed_bin v hv
    · intro v hv; by_cases hvx : v = x
      · subst hvx; left; exact hget_set_eq hasY hI.hasY_len
      · rw [hget_set_ne hasY v hI.hasY_len hv hvx]; exact hI.hasY_bin v hv
    · -- `suffix_sub`
      rw [halive'_eq]; intro v hv
      refine Finset.mem_erase.mpr ⟨?_, hI.suffix_sub hv⟩
      intro hvx; subst hvx
      have := (Finset.mem_filter.mp hv).2; wr_omega
    · -- `exposed_iff`
      intro v hv; rw [halive'_eq, Finset.mem_erase]
      by_cases hvx : v = x
      · subst hvx; rw [hget_set_eq exposed hI.exposed_len]; simp
      · rw [hget_set_ne exposed v hI.exposed_len hv hvx, hI.exposed_iff v hv]; simp [hvx, n₀]
    · -- `hasY_iff`
      intro v hv; rw [halive'_eq, Finset.mem_erase]
      by_cases hvx : v = x
      · subst hvx; rw [hget_set_eq hasY hI.hasY_len]; simp
      · rw [hget_set_ne hasY v hI.hasY_len hv hvx, hI.hasY_iff v hv]; simp [hvx, n₀]
    · -- `s_adj`
      ext u v
      have hres_val := residualGraph_isValid hF0_val (aliveFinset alive n₀)
      have hres'_val := residualGraph_isValid hF0_val (aliveFinset alive' n₀)
      change (u ≠ v ∧ s(u, v) ∈ out.1.edges) ↔ _
      rw [hout_edges, Sym2.mem_iff, not_or]
      have hs_iff : (u ≠ v ∧ s(u, v) ∈ s.edges) ↔
          (suffixQuotient (residualGraph (rimAugGraph J Ω) (aliveFinset alive n₀))
            (suffixFinset pos n₀ t)).adj.Adj u v := by
        simpa [ColoredGraph.adj] using congrFun (congrFun (congrArg SimpleGraph.Adj hI.s_adj) u) v
      have hlhs : (u ≠ v ∧ s(u, v) ∈ s.edges ∧ ¬x = u ∧ ¬x = v) ↔
          (u ≠ v ∧ s(u, v) ∈ s.edges) ∧ ¬x = u ∧ ¬x = v := by tauto
      rw [hlhs, hs_iff, suffixQuotient_adj_iff, suffixQuotient_adj_iff]
      simp only [residualGraph_adj_iff, halive'_eq, Finset.mem_erase, n₀]
      have hx_notU : x ∉ suffixFinset pos n₀ t := by
        simp only [suffixFinset, Finset.mem_filter, Finset.mem_range, not_and]; intro _; wr_omega
      constructor
      · rintro ⟨(⟨hu, hv, huU, hvU, huV, hvV, hadj⟩ | ⟨hu, huU, hvn, w, hwU, huV, hwV, hadj⟩ |
            ⟨hv, hvU, hun, w, hwU, hvV, hwV, hadj⟩), hux, hvx⟩
        · exact Or.inl ⟨hu, hv, huU, hvU, ⟨Ne.symm hux, huV⟩, ⟨Ne.symm hvx, hvV⟩, hadj⟩
        · exact Or.inr (Or.inl ⟨hu, huU, hvn, w, hwU, ⟨Ne.symm hux, huV⟩,
            ⟨fun h => hx_notU (h ▸ hwU), hwV⟩, hadj⟩)
        · exact Or.inr (Or.inr ⟨hv, hvU, hun, w, hwU, ⟨Ne.symm hvx, hvV⟩,
            ⟨fun h => hx_notU (h ▸ hwU), hwV⟩, hadj⟩)
      · rintro (⟨hu, hv, huU, hvU, ⟨hux, huV⟩, ⟨hvx, hvV⟩, hadj⟩ |
            ⟨hu, huU, hvn, w, hwU, ⟨hux, huV⟩, ⟨_, hwV⟩, hadj⟩ |
            ⟨hv, hvU, hun, w, hwU, ⟨hvx, hvV⟩, ⟨_, hwV⟩, hadj⟩)
        · exact ⟨Or.inl ⟨hu, hv, huU, hvU, huV, hvV, hadj⟩, Ne.symm hux, Ne.symm hvx⟩
        · exact ⟨Or.inr (Or.inl ⟨hu, huU, hvn, w, hwU, huV, hwV, hadj⟩), Ne.symm hux, by
            have hres_n : (residualGraph (rimAugGraph J Ω) ((aliveFinset alive F₀_simp.n).erase x)).n = F₀_simp.n := by
              simp [residualGraph, hSh_n]
            wr_omega⟩
        · exact ⟨Or.inr (Or.inr ⟨hv, hvU, hun, w, hwU, hvV, hwV, hadj⟩), by
            have hres_n : (residualGraph (rimAugGraph J Ω) ((aliveFinset alive F₀_simp.n).erase x)).n = F₀_simp.n := by
              simp [residualGraph, hSh_n]
            wr_omega, Ne.symm hvx⟩
    · -- `s_tw`
      exact coloredGraph_tw_mono hI.s_tw (by change (delLoopModel s1 x exposed' nbrs nbrs.length).1.n = s.n; rw [hn1, hs1_n, hI.s_n])
        (fun e he => ((hout_edges e).mp he).1)
  · -- `sweepOpPot` exact drop
    unfold sweepOpPot; dsimp only
    have hx_V' : x ∈ aliveFinset alive n₀ := hx_V
    change (2 * (F₀_simp.edges.filter fun e => t ≤ max (pos.getD e.1 0) (pos.getD e.2 0)).length +
      (out.1.edges.filter fun ed => n₀ ∉ ed).card + (out.1.edges.filter fun ed => n₀ ∈ ed).card +
      3 * (n₀ - 1 - t) + (aliveFinset alive' n₀).card) + out.2 + 1 =
      2 * (F₀_simp.edges.filter fun e => t ≤ max (pos.getD e.1 0) (pos.getD e.2 0)).length +
      (s.edges.filter fun ed => n₀ ∉ ed).card + (s.edges.filter fun ed => n₀ ∈ ed).card +
      3 * (n₀ - 1 - t) + (aliveFinset alive n₀).card
    rw [halive'_eq, Finset.card_erase_of_mem hx_V', hout_edges_eq, hout_ops_eq]
    have hcard_s : (s.edges.filter fun ed => x ∉ ed).card + (s.edges.filter fun ed => x ∈ ed).card = s.edges.card := by
      simpa [add_comm] using Finset.card_filter_add_card_filter_not (s := s.edges) (p := fun ed => x ∈ ed)
    have hpart_s : (s.edges.filter fun ed => n₀ ∉ ed).card + (s.edges.filter fun ed => n₀ ∈ ed).card = s.edges.card := by
      simpa [add_comm] using Finset.card_filter_add_card_filter_not (s := s.edges) (p := fun ed => n₀ ∈ ed)
    have hpart_out : ((s.edges.filter fun ed => x ∉ ed).filter fun ed => n₀ ∉ ed).card +
        ((s.edges.filter fun ed => x ∉ ed).filter fun ed => n₀ ∈ ed).card =
        (s.edges.filter fun ed => x ∉ ed).card := by
      simpa [add_comm] using Finset.card_filter_add_card_filter_not
        (s := s.edges.filter fun ed => x ∉ ed) (p := fun ed => n₀ ∈ ed)
    have hx_pos_card : 0 < (aliveFinset alive n₀).card := Finset.card_pos.mpr ⟨x, hx_V'⟩
    wr_omega
  · -- `sweepDegPot` exact drop
    unfold sweepDegPot; dsimp only
    have hx_V' : x ∈ aliveFinset alive n₀ := hx_V
    change ((aliveFinset alive' n₀).sum (fun v => (incNbrList F₀_simp v).length) +
      (suffixFinset pos n₀ t).sum (fun v => (incNbrList F₀_simp v).length)) + nbrs.length =
      (aliveFinset alive n₀).sum (fun v => (incNbrList F₀_simp v).length) +
      (suffixFinset pos n₀ t).sum (fun v => (incNbrList F₀_simp v).length)
    rw [halive'_eq]
    have hsum := Finset.add_sum_erase (aliveFinset alive n₀) (fun v => (incNbrList F₀_simp v).length) hx_V'
    dsimp only [nbrs]; wr_omega

/-- Named argument bundle for `sweepDeleteSpec`. -/
structure SweepDelArg where
  J : Graph
  Ω : List ℕ
  d : ℕ
  b : ℕ
  F₀_simp : Graph
  ord : List ℕ
  pos : List ℕ
  lastPos : List ℕ
  k_miss : ℕ
  t : ℕ
  alive : List ℕ
  exposed : List ℕ
  hasY : List ℕ
  s : ColoredGraph 1
  hp : ℕ
  cap : ℕ
  handle : ℕ
  remOps : ℕ
  x : ℕ
  oS : ℕ
  nbS : ℕ
  aliveA : ℕ
  exposedA : ℕ
  hasYA : ℕ

/-- Specification of `sweepDelete` parameterized by `k_miss`, `c₀`, and `Rep`. -/
noncomputable def sweepDeleteSpec (w k_miss c₀ : ℕ)
    (Rep : ℕ → ℕ → ℕ → ColoredGraph 1 → ℕ → Assn) : Spec SweepDelArg where
  pre := fun a args =>
    let n₀ := a.F₀_simp.n
    let nbrs := incNbrList a.F₀_simp a.x
    let out := delStepOut a.s n₀ a.x a.exposed a.hasY nbrs
    ⌜args = [a.oS, a.nbS, a.aliveA, a.exposedA, a.hasYA, n₀, a.handle, a.x] ∧
      a.k_miss = k_miss ∧
      (Society.mk a.J a.Ω).IsValid ∧ a.F₀_simp.IsSimple ∧
      a.F₀_simp.n = (rimAugGraph a.J a.Ω).n ∧ a.F₀_simp.adj = (rimAugGraph a.J a.Ω).adj ∧
      RevDistOrder a.F₀_simp (outerHub a.J) a.ord a.pos a.lastPos ∧
      SweepInv a.J a.Ω a.d a.b a.F₀_simp a.ord a.pos a.lastPos k_miss a.t a.alive a.exposed a.hasY a.s ∧
      a.x < n₀ ∧ a.exposed.getD a.x 0 = 1 ∧
      out.2 ≤ a.remOps ∧
      a.oS + n₀ + 1 < 2 ^ w ∧ a.nbS + 2 * a.F₀_simp.m < 2 ^ w ∧
      a.aliveA + n₀ < 2 ^ w ∧ a.exposedA + n₀ < 2 ^ w ∧ a.hasYA + n₀ < 2 ^ w ∧
      n₀ + 1 < 2 ^ w ∧ 2 * a.F₀_simp.m + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj a.oS a.nbS n₀ (incNbrList a.F₀_simp) *
    Assn.list a.aliveA a.alive * Assn.list a.exposedA a.exposed * Assn.list a.hasYA a.hasY *
    Rep a.hp a.cap a.handle a.s a.remOps *
    $ ((out.2 * dynAmortizedCost c₀ (n₀ + 1) + 60 * nbrs.length + 150 : ℕ) : ℤ)
  post := fun a args v =>
    let n₀ := a.F₀_simp.n
    let nbrs := incNbrList a.F₀_simp a.x
    let out := delStepOut a.s n₀ a.x a.exposed a.hasY nbrs
    ⌜args = [a.oS, a.nbS, a.aliveA, a.exposedA, a.hasYA, n₀, a.handle, a.x] ∧ v = 0⌝ *
    Assn.adj a.oS a.nbS n₀ (incNbrList a.F₀_simp) *
    Assn.list a.aliveA (a.alive.set a.x 0) *
    Assn.list a.exposedA (a.exposed.set a.x 0) *
    Assn.list a.hasYA (a.hasY.set a.x 0) *
    Rep a.hp a.cap a.handle out.1 (a.remOps - out.2)

private lemma se_mono_credits {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c₁ c₂ : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hc : c₂ ≤ c₁) (h : SE w p names l c₂ Hs s Q) :
    SE w p names l c₁ Hs s Q := by
  unfold SE at h ⊢
  refine Tri.conseq h (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)
  have hcr : $ c₁ ≤ $ c₂ * Assn.gc := by
    rw [show c₁ = c₂ + (c₁ - c₂) by wr_omega, Assn.credits_add]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
  calc ⌜ρ = argRegs l⌝ * $ c₁ * Hs.prod
      ≤ ⌜ρ = argRegs l⌝ * ($ c₂ * Assn.gc) * Hs.prod :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hcr) le_rfl
    _ = ⌜ρ = argRegs l⌝ * $ c₂ * Hs.prod * Assn.gc := by ac_rfl

theorem sweepDelete_meets {w k_miss c₀ : ℕ}
    {Rep : ℕ → ℕ → ℕ → ColoredGraph 1 → ℕ → Assn}
    {P : Program} {f pDel : ℕ}
    (hp : P.procs[f]? = some (sweepDelete pDel))
    (hDel : Meets w P pDel (dynDelEdgeSpec (k_miss + 1) 1 c₀ Rep)) :
    Meets w P f (sweepDeleteSpec w k_miss c₀ Rep) := by
  sep_enter a with hk_eq hS hSh_s hSh_n hSh_adj hO hI hx_lt hx_exp hrem_le hoF hnbF haF heF hyF hnF hmF hw1
  wr_set n₀ := a.F₀_simp.n
  wr_set nbrs := incNbrList a.F₀_simp a.x
  wr_set out := delStepOut a.s n₀ a.x a.exposed a.hasY nbrs
  wr_set alive' := a.alive.set a.x 0
  wr_set exposed' := a.exposed.set a.x 0
  wr_set hasY' := a.hasY.set a.x 0
  have hlo_eq : (offsets n₀ (incNbrList a.F₀_simp)).getD a.x 0 = start (incNbrList a.F₀_simp) a.x :=
    offsets_getD (incNbrList a.F₀_simp) (by wr_omega)
  have hhi_eq : (offsets n₀ (incNbrList a.F₀_simp)).getD (a.x + 1) 0 =
      start (incNbrList a.F₀_simp) (a.x + 1) :=
    offsets_getD (incNbrList a.F₀_simp) (by wr_omega)
  have hhi_succ : start (incNbrList a.F₀_simp) (a.x + 1) =
      start (incNbrList a.F₀_simp) a.x + nbrs.length := start_succ (incNbrList a.F₀_simp) a.x
  have htot : start (incNbrList a.F₀_simp) n₀ = 2 * a.F₀_simp.m := by
    simpa [n₀, Nat.two_mul] using start_incNbrList_eq hSh_s.1
  have hhi_le : start (incNbrList a.F₀_simp) (a.x + 1) ≤ 2 * a.F₀_simp.m := by
    rw [← htot]; exact start_mono (incNbrList a.F₀_simp) (by wr_omega)
  have hal_len : a.alive.length = n₀ := hI.alive_len
  have hex_len : a.exposed.length = n₀ := hI.exposed_len
  have hhy_len : a.hasY.length = n₀ := hI.hasY_len
  have hoffs_len : (offsets n₀ (incNbrList a.F₀_simp)).length = n₀ + 1 := length_offsets ..
  have htargs_len : (targets n₀ (incNbrList a.F₀_simp)).length = 2 * a.F₀_simp.m := by
    rw [length_targets, htot]
  sep_apply (adj_eq a.oS a.nbS n₀ (incNbrList a.F₀_simp)).symm
  sep_step; sep_step; sep_step
  -- Now at `if hy { z := pDel(b, x, n0); mem[hasY + x] := 0 }`
  -- Define `s1, o1` after the `if hy` statement.
  let s1 := if a.hasY.getD a.x 0 ≠ 0 then a.s.delEdge a.x n₀ else a.s
  let o1 := if a.hasY.getD a.x 0 ≠ 0 then 1 else 0
  have hloop_ops : (delLoopModel s1 a.x exposed' nbrs nbrs.length).2 =
      (nbrs.filter fun u => exposed'.getD u 0 ≠ 0).length := by
    simpa using (delLoopModel_spec s1 a.x exposed' nbrs nbrs.length le_rfl).2.2.2.2
  have hout_ops_split : out.2 = o1 + (delLoopModel s1 a.x exposed' nbrs nbrs.length).2 := rfl
  -- Shared continuation proof after `if hy` (starting at `lo := mem[oS + x]`)
  have hcont : ∀ (hyv zv : ℕ),
      SE w P ["oS", "nbS", "alive", "exposed", "hasY", "n0", "b", "x", "hy", "z", "lo", "hi", "idx", "u", "eu"]
        [a.oS, a.nbS, a.aliveA, a.exposedA, a.hasYA, n₀, a.handle, a.x, hyv, zv, 0, 0, 0, 0, 0]
        (((delLoopModel s1 a.x exposed' nbrs nbrs.length).2 * dynAmortizedCost c₀ (n₀ + 1) +
          60 * nbrs.length + 90 : ℕ) : ℤ)
        [Assn.list a.oS (offsets n₀ (incNbrList a.F₀_simp)),
         Assn.list a.nbS (targets n₀ (incNbrList a.F₀_simp)),
         Assn.list a.aliveA alive', Assn.list a.exposedA exposed', Assn.list a.hasYA hasY',
         Rep a.hp a.cap a.handle s1 (a.remOps - o1)]
        (Stmt.assign 10 (Expr.load (Expr.bin BinOp.add (Expr.reg 0) (Expr.reg 7))) ;;
         Stmt.assign 11 (Expr.load (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 0) (Expr.reg 7)) (Expr.const 1))) ;;
         forRange 12 (Expr.reg 10) (Expr.reg 11)
           (Stmt.assign 13 (Expr.load (Expr.bin BinOp.add (Expr.reg 1) (Expr.reg 12))) ;;
            Stmt.assign 14 (Expr.load (Expr.bin BinOp.add (Expr.reg 3) (Expr.reg 13))) ;;
            Stmt.cond (Expr.reg 14)
              (Stmt.call 9 pDel [Expr.reg 6, Expr.reg 7, Expr.reg 13])
              Stmt.nop ;;
            Stmt.nop) ;;
         Stmt.ret (Expr.const 0))
        (fun o _ => (sweepDeleteSpec w k_miss c₀ Rep).post a
          [a.oS, a.nbS, a.aliveA, a.exposedA, a.hasYA, n₀, a.handle, a.x] o.value) := by
    intro hyv zv
    have hs1_n : s1.n = n₀ + 1 := by simp only [s1]; split_ifs <;> simp [ColoredGraph.delEdge, hI.s_n, n₀]
    have hs1_sub : s1.edges ⊆ a.s.edges := by
      simp only [s1]; split_ifs
      · exact fun e he => (Finset.mem_erase.mp he).2
      · exact Finset.Subset.refl _
    have hs1_tw : s1.HasTreewidthAtMost (k_miss + 1) :=
      coloredGraph_tw_mono hI.s_tw (by rw [hs1_n, hI.s_n]) hs1_sub
    sep_step; sep_step
    have hlo_val : (offsets n₀ (incNbrList a.F₀_simp))[a.x]'(by wr_omega) = start (incNbrList a.F₀_simp) a.x := by
      rw [← List.getD_eq_getElem _ 0, hlo_eq]
    have hhi_val : (offsets n₀ (incNbrList a.F₀_simp))[a.x + 1]'(by wr_omega) =
        start (incNbrList a.F₀_simp) a.x + nbrs.length := by
      rw [← List.getD_eq_getElem _ 0, hhi_eq, hhi_succ]
    wr_set lo0 := start (incNbrList a.F₀_simp) a.x
    wr_set hi0 := lo0 + nbrs.length
    have hlo0_eq : lo = lo0 := by rw [hlo, hlo_val]
    have hhi0_eq : hi = hi0 := by rw [hhi, hhi_val]
    subst hlo0_eq; subst hhi0_eq
    have hrep0 : Rep a.hp a.cap a.handle s1 (a.remOps - o1) =
        Rep a.hp a.cap a.handle (delLoopModel s1 a.x exposed' nbrs (lo0 - lo0)).1
          (a.remOps - o1 - (delLoopModel s1 a.x exposed' nbrs (lo0 - lo0)).2) := by
      simp [delLoopModel]
    rw [hrep0]
    have hcr0 : (delLoopModel s1 a.x exposed' nbrs (lo0 - lo0)).2 = 0 := by simp [delLoopModel]
    sep_for (fun idx (tmp : ℕ × ℕ × ℕ) =>
      let j := idx - lo0
      let rj := delLoopModel s1 a.x exposed' nbrs j
      let rem_ops := (delLoopModel s1 a.x exposed' nbrs nbrs.length).2 - rj.2
      (⟨[a.oS, a.nbS, a.aliveA, a.exposedA, a.hasYA, n₀, a.handle, a.x, hyv, tmp.1, lo0, hi0, idx, tmp.2.1, tmp.2.2],
        lo0 ≤ idx ∧ idx ≤ hi0,
        rem_ops * dynAmortizedCost c₀ (n₀ + 1) + 45 * (hi0 - idx) + 45,
        [Assn.list a.oS (offsets n₀ (incNbrList a.F₀_simp)),
         Assn.list a.nbS (targets n₀ (incNbrList a.F₀_simp)),
         Assn.list a.aliveA alive', Assn.list a.exposedA exposed', Assn.list a.hasYA hasY',
         Rep a.hp a.cap a.handle rj.1 (a.remOps - o1 - rj.2)]⟩ : SInv))
      with ⟨zv', uv', euv'⟩
    · wr_set j := idx - lo0
      have hj_lt : j < nbrs.length := by wr_omega
      have hidx_eq : idx = lo0 + j := by wr_omega
      have hj1 : idx + 1 - lo0 = j + 1 := by wr_omega
      have hget_nb : (targets n₀ (incNbrList a.F₀_simp))[idx]'(by wr_omega) = nbrs.getD j 0 := by
        rw [← List.getD_eq_getElem _ 0, hidx_eq]
        exact targets_getD (n := n₀) (G := incNbrList a.F₀_simp) hx_lt hj_lt
      have hu_nbr : nbrs.getD j 0 ∈ nbrs := by
        rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
      have hnbr_lt : ∀ v ∈ nbrs, v < n₀ := by
        intro v hmem
        simp only [nbrs, incNbrList, incidences, dirIncidences, List.mem_map, List.mem_filter,
          List.mem_flatMap, List.mem_range, decide_eq_true_eq] at hmem
        obtain ⟨⟨w, eid⟩, ⟨⟨t, ⟨⟨k, hk, ht⟩, _⟩, hwj⟩, hwu⟩⟩ := hmem
        have hv := hSh_s.1 _ (List.getElem_mem hk)
        rw [List.getD_eq_getElem _ _ hk] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;>
          (simp only [Prod.mk.injEq] at hwj; subst hwu; rw [← hwj.1]; first | exact hv.2 | exact hv.1)
      have hu_lt : nbrs.getD j 0 < n₀ := hnbr_lt _ hu_nbr
      obtain ⟨hnj, hcolj, hsubj, hedj, hopsj⟩ := delLoopModel_spec s1 a.x exposed' nbrs j (by wr_omega)
      obtain ⟨_, _, _, _, hopsj1⟩ := delLoopModel_spec s1 a.x exposed' nbrs (j + 1) (by wr_omega)
      have hops_le : (delLoopModel s1 a.x exposed' nbrs (j + 1)).2 ≤
          (delLoopModel s1 a.x exposed' nbrs nbrs.length).2 := by
        rw [hopsj1, hloop_ops]
        have : nbrs.take (j + 1) <+: nbrs := List.take_prefix _ _
        obtain ⟨tl, htl⟩ := this
        conv_rhs => rw [← htl]
        rw [List.filter_append, List.length_append]; wr_omega
      sep_step
      have hu_eq : u = nbrs.getD j 0 := by rw [hu, hget_nb]
      have hu_exp_lt : u < exposed'.length := by rw [hu_eq, List.length_set, hex_len]; exact hu_lt
      sep_step
      sep_step
      · -- `eu ≠ 0` -> call `pDel(b, x, u)`
        have heu_ne : exposed'.getD (nbrs.getD j 0) 0 ≠ 0 := by
          rw [← hu_eq, List.getD_eq_getElem _ _ hu_exp_lt]; exact hcond
        have heu_ne' : exposed'[nbrs[j]?.getD 0]?.getD 0 ≠ 0 := by
          simpa [List.getD_eq_getElem?_getD] using heu_ne
        have hstep_r : delLoopModel s1 a.x exposed' nbrs (j + 1) =
            ((delLoopModel s1 a.x exposed' nbrs j).1.delEdge a.x (nbrs.getD j 0),
             (delLoopModel s1 a.x exposed' nbrs j).2 + 1) := by
          simp [delLoopModel, List.getD_eq_getElem?_getD, heu_ne']
        have hux : nbrs.getD j 0 ≠ a.x := fun h => by
          have h1 : a.x ∈ nbrs := by rwa [← h]
          exact not_mem_incNbrList_self_of_isSimple hSh_s a.x h1
        have hed_mem : s(a.x, nbrs.getD j 0) ∈ (delLoopModel s1 a.x exposed' nbrs j).1.edges := by
          rw [hedj]
          have heu1 : a.exposed.getD (nbrs.getD j 0) 0 = 1 := by
            have hne' : exposed'.getD (nbrs.getD j 0) 0 = a.exposed.getD (nbrs.getD j 0) 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hex_len]; exact hu_lt),
                  List.getElem_set_ne (Ne.symm hux)]
              exact (List.getD_eq_getElem a.exposed 0 (by rw [hex_len]; exact hu_lt)).symm
            rw [hne'] at heu_ne
            exact (hI.exposed_bin _ hu_lt).resolve_left heu_ne
          have hnbr_adj : ∀ v ∈ nbrs, a.F₀_simp.adj.Adj a.x v := by
            intro v hmem
            have hvx : v ≠ a.x := by
              intro h; subst h; exact not_mem_incNbrList_self_of_isSimple hSh_s a.x hmem
            simp only [nbrs, incNbrList, incidences, dirIncidences, List.mem_map, List.mem_filter,
              List.mem_flatMap, List.mem_range, decide_eq_true_eq] at hmem
            obtain ⟨⟨w, eid⟩, ⟨⟨t, ⟨⟨k, hk, ht⟩, htx⟩, hwj⟩, hwu⟩⟩ := hmem
            refine ⟨Ne.symm hvx, a.F₀_simp.edges[k]'hk, List.getElem_mem hk, ?_⟩
            rw [List.getD_eq_getElem _ _ hk] at ht
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl <;>
              (simp only [Prod.mk.injEq] at hwj; dsimp only at htx; subst hwu;
                first | exact Or.inl ⟨htx, hwj.1⟩ | exact Or.inr ⟨hwj.1, htx⟩)
          have hadj_xu : a.F₀_simp.adj.Adj a.x (nbrs.getD j 0) := hnbr_adj _ hu_nbr
          have hin_s : s(a.x, nbrs.getD j 0) ∈ a.s.edges :=
            (hI.mem_edges_iff_inner hS hSh_n hSh_adj hx_lt hu_lt).mpr ⟨hx_exp, heu1, hadj_xu⟩
          have hin_s1 : s(a.x, nbrs.getD j 0) ∈ s1.edges := by
            simp only [s1]; split_ifs
            · exact Finset.mem_erase.mpr ⟨by intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> wr_omega, hin_s⟩
            · exact hin_s
          refine ⟨hin_s1, fun i hi _ heq => ?_⟩
          have hnd := List.nodup_iff_injective_getElem.mp (incNbrList_nodup_of_isSimple hSh_s a.x)
          have hvu : nbrs.getD j 0 = nbrs.getD i 0 := by
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
            · exact h
            · exact absurd h2 hux
          rw [List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ (by wr_omega)] at hvu
          have : (⟨j, hj_lt⟩ : Fin nbrs.length) = ⟨i, by wr_omega⟩ := hnd hvu
          have hji : j = i := congrArg Fin.val this
          wr_omega
        have htw_j : (delLoopModel s1 a.x exposed' nbrs j).1.HasTreewidthAtMost (k_miss + 1) :=
          coloredGraph_tw_mono hs1_tw hnj hsubj
        have hops_inc : (delLoopModel s1 a.x exposed' nbrs (j + 1)).2 =
            (delLoopModel s1 a.x exposed' nbrs j).2 + 1 := by simp only [hstep_r]
        have hj1_ops : (delLoopModel s1 a.x exposed' nbrs (idx + 1 - lo0)).2 =
            (delLoopModel s1 a.x exposed' nbrs (j + 1)).2 := by rw [hj1]
        have hrem_pos : 0 < a.remOps - o1 - (delLoopModel s1 a.x exposed' nbrs j).2 := by wr_omega
        have hrem_step : a.remOps - o1 - (delLoopModel s1 a.x exposed' nbrs j).2 - 1 =
            a.remOps - o1 - (delLoopModel s1 a.x exposed' nbrs (j + 1)).2 := by wr_omega
        have hsn_j : (delLoopModel s1 a.x exposed' nbrs j).1.n = n₀ + 1 := by rw [hnj, hs1_n]
        have hcr_step : ((delLoopModel s1 a.x exposed' nbrs nbrs.length).2 -
            (delLoopModel s1 a.x exposed' nbrs j).2) * dynAmortizedCost c₀ (n₀ + 1) =
            ((delLoopModel s1 a.x exposed' nbrs nbrs.length).2 -
              (delLoopModel s1 a.x exposed' nbrs (idx + 1 - lo0)).2) * dynAmortizedCost c₀ (n₀ + 1) +
            dynAmortizedCost c₀ (n₀ + 1) := by
          rw [hj1_ops, show (delLoopModel s1 a.x exposed' nbrs nbrs.length).2 -
              (delLoopModel s1 a.x exposed' nbrs j).2 =
              ((delLoopModel s1 a.x exposed' nbrs nbrs.length).2 -
                (delLoopModel s1 a.x exposed' nbrs (j + 1)).2) + 1 by wr_omega, Nat.succ_mul]
        have hcr_stepZ : (((delLoopModel s1 a.x exposed' nbrs nbrs.length).2 -
            (delLoopModel s1 a.x exposed' nbrs j).2 : ℕ) : ℤ) * (dynAmortizedCost c₀ (n₀ + 1) : ℤ) =
            (((delLoopModel s1 a.x exposed' nbrs nbrs.length).2 -
              (delLoopModel s1 a.x exposed' nbrs (idx + 1 - lo0)).2 : ℕ) : ℤ) * (dynAmortizedCost c₀ (n₀ + 1) : ℤ) +
            (dynAmortizedCost c₀ (n₀ + 1) : ℤ) := by exact_mod_cast hcr_step
        sep_step from (⟨a.hp, a.cap, a.handle, (delLoopModel s1 a.x exposed' nbrs j).1,
          a.remOps - o1 - (delLoopModel s1 a.x exposed' nbrs j).2, a.x, nbrs.getD j 0⟩ : DynDelArg 1)
        have hrep_eq : Rep a.hp a.cap a.handle
            ((delLoopModel s1 a.x exposed' nbrs j).1.delEdge a.x (nbrs.getD j 0))
            (a.remOps - o1 - (delLoopModel s1 a.x exposed' nbrs j).2 - 1) =
            Rep a.hp a.cap a.handle (delLoopModel s1 a.x exposed' nbrs (idx + 1 - lo0)).1
              (a.remOps - o1 - (delLoopModel s1 a.x exposed' nbrs (idx + 1 - lo0)).2) := by
          rw [hj1, hrem_step, hstep_r]
        rw [hrep_eq]
        sep_step
        rw [hsn_j]; wr_omega
      · -- `eu = 0` -> skip
        have heu_z : exposed'.getD (nbrs.getD j 0) 0 = 0 := by
          rw [← hu_eq, List.getD_eq_getElem _ _ hu_exp_lt]; exact hcond
        have heu_z' : exposed'[nbrs[j]?.getD 0]?.getD 0 = 0 := by
          simpa [List.getD_eq_getElem?_getD] using heu_z
        have hstep_r : delLoopModel s1 a.x exposed' nbrs (j + 1) =
            delLoopModel s1 a.x exposed' nbrs j := by
          simp [delLoopModel, List.getD_eq_getElem?_getD, heu_z']
        have hj1_ops : (delLoopModel s1 a.x exposed' nbrs (idx + 1 - lo0)).2 =
            (delLoopModel s1 a.x exposed' nbrs j).2 := by rw [hj1, hstep_r]
        sep_step
        have hrep_eq : Rep a.hp a.cap a.handle (delLoopModel s1 a.x exposed' nbrs j).1
            (a.remOps - o1 - (delLoopModel s1 a.x exposed' nbrs j).2) =
            Rep a.hp a.cap a.handle (delLoopModel s1 a.x exposed' nbrs (idx + 1 - lo0)).1
              (a.remOps - o1 - (delLoopModel s1 a.x exposed' nbrs (idx + 1 - lo0)).2) := by
          rw [hj1, hstep_r]
        rw [hrep_eq]
        sep_step
        rw [hj1_ops]; wr_omega
    · -- Loop exit (`idx = hi0`, so `j = nbrs.length`)
      have hsub_len : hi0 - lo0 = nbrs.length := by wr_omega
      have hrem_fin : a.remOps - o1 - (delLoopModel s1 a.x exposed' nbrs nbrs.length).2 =
          a.remOps - out.2 := by wr_omega
      have hrep_fin : Rep a.hp a.cap a.handle (delLoopModel s1 a.x exposed' nbrs (hi0 - lo0)).1
          (a.remOps - o1 - (delLoopModel s1 a.x exposed' nbrs (hi0 - lo0)).2) =
          Rep a.hp a.cap a.handle out.1 (a.remOps - out.2) := by
        rw [hsub_len, hrem_fin]; rfl
      rw [hrep_fin]
      sep_apply adj_eq a.oS a.nbS n₀ (incNbrList a.F₀_simp)
      sep_run
  -- Now branch on `if hy`!
  have hhy_eq : hy = a.hasY.getD a.x 0 := by rw [hhy, ← List.getD_eq_getElem _ 0]
  sep_step
  · -- `hy ≠ 0` -> `mem[hasY + x] := 0; z := pDel(b, x, n0)`
    have hhy_ne : a.hasY.getD a.x 0 ≠ 0 := by rw [← hhy_eq]; exact hcond
    have hhy1 : a.hasY.getD a.x 0 = 1 := (hI.hasY_bin a.x hx_lt).resolve_left hhy_ne
    have hed_hub : s(a.x, n₀) ∈ a.s.edges :=
      (hI.mem_edges_iff_hub hS hSh_n hSh_adj hO hx_lt).mpr hhy1
    have hhy_ne' : a.hasY[a.x]?.getD 0 ≠ 0 := by rwa [← List.getD_eq_getElem?_getD]
    have hs1_eq : s1 = a.s.delEdge a.x n₀ := by simp [s1, List.getD_eq_getElem?_getD, hhy_ne']
    have ho1_eq : o1 = 1 := by simp [o1, List.getD_eq_getElem?_getD, hhy_ne']
    have hrem_pos : 0 < a.remOps := by wr_omega
    have hcr_split : out.2 * dynAmortizedCost c₀ (n₀ + 1) =
        (delLoopModel s1 a.x exposed' nbrs nbrs.length).2 * dynAmortizedCost c₀ (n₀ + 1) +
        dynAmortizedCost c₀ (n₀ + 1) := by
      rw [hout_ops_split, ho1_eq, Nat.add_comm 1, Nat.succ_mul]
    have hcr_splitZ : ((out.2 * dynAmortizedCost c₀ (n₀ + 1) : ℕ) : ℤ) =
        (((delLoopModel s1 a.x exposed' nbrs nbrs.length).2 * dynAmortizedCost c₀ (n₀ + 1) : ℕ) : ℤ) +
        (dynAmortizedCost c₀ (n₀ + 1) : ℤ) := by exact_mod_cast hcr_split
    have hstw : a.s.HasTreewidthAtMost (k_miss + 1) := hI.s_tw
    have hsn_n0 : a.s.n = n₀ + 1 := hI.s_n
    sep_step; sep_step
    sep_step from (⟨a.hp, a.cap, a.handle, a.s, a.remOps, a.x, n₀⟩ : DynDelArg 1)
    have hrep1 : Rep a.hp a.cap a.handle (a.s.delEdge a.x n₀) (a.remOps - 1) =
        Rep a.hp a.cap a.handle s1 (a.remOps - o1) := by rw [hs1_eq, ho1_eq]
    rw [hrep1]
    exact se_mono_credits (by rw [hsn_n0]; push_cast; wr_omega) (hcont hy z)
  · -- `hy = 0` -> `hasY' = hasY`, `s1 = s`, `o1 = 0`
    have hhy_z : a.hasY.getD a.x 0 = 0 := by rw [← hhy_eq]; exact hcond
    have hhy_z' : a.hasY[a.x]?.getD 0 = 0 := by rwa [← List.getD_eq_getElem?_getD]
    have hs1_eq : s1 = a.s := by simp [s1, List.getD_eq_getElem?_getD, hhy_z']
    have ho1_eq : o1 = 0 := by simp [o1, List.getD_eq_getElem?_getD, hhy_z']
    have hhasY_eq : a.hasY = hasY' := by
      apply List.ext_getElem (by simp [hasY'])
      intro idx h1 h2
      rw [List.getElem_set]
      by_cases hxi : a.x = idx
      · subst hxi; rw [ite_eq_left rfl, ← List.getD_eq_getElem _ 0, hhy_z]
      · rw [ite_eq_right hxi]
    sep_step
    have hrep1 : Rep a.hp a.cap a.handle a.s a.remOps =
        Rep a.hp a.cap a.handle s1 (a.remOps - o1) := by rw [hs1_eq, ho1_eq, Nat.sub_zero]
    rw [hrep1, hhasY_eq]
    exact se_mono_credits (by rw [hout_ops_split, ho1_eq, Nat.zero_add]; push_cast; wr_omega)
      (hcont hy 0)

/-! ## Functional model and verified spec for `sweepExpose` -/

/-- Total helper for edge insertion in functional loop models. -/
noncomputable def Dyn.ColoredGraph.addEdgeOrSame {c : ℕ} (G : ColoredGraph c) (u v : ℕ) :
    ColoredGraph c :=
  if h : u < G.n ∧ v < G.n ∧ u ≠ v then G.addEdge h.1 h.2.1 h.2.2 else G

theorem Dyn.ColoredGraph.addEdgeOrSame_eq {c : ℕ} (G : ColoredGraph c) {u v : ℕ}
    (hu : u < G.n) (hv : v < G.n) (hne : u ≠ v) :
    G.addEdgeOrSame u v = G.addEdge hu hv hne := by
  simp [Dyn.ColoredGraph.addEdgeOrSame, hu, hv, hne]

/-- For a simple graph `G`, `v ∈ incNbrList G u ↔ G.adj.Adj u v`. -/
theorem mem_incNbrList_iff_adj_simple {G : Graph} (hS : G.IsSimple) {u v : ℕ} :
    v ∈ incNbrList G u ↔ G.adj.Adj u v := by
  constructor
  · intro hmem
    have hne : u ≠ v := fun h => not_mem_incNbrList_self_of_isSimple hS u (h ▸ hmem)
    simp only [incNbrList, incidences, dirIncidences, List.mem_map, List.mem_filter,
      List.mem_flatMap, List.mem_range, decide_eq_true_eq] at hmem
    obtain ⟨⟨w, eid⟩, ⟨⟨t, ⟨⟨k, hk, ht⟩, htu⟩, hwj⟩, hwu⟩⟩ := hmem
    refine ⟨hne, G.edges[k]'hk, List.getElem_mem hk, ?_⟩
    rw [List.getD_eq_getElem _ _ hk] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      (simp only [Prod.mk.injEq] at hwj; dsimp only at htu; subst hwu;
        first | exact Or.inl ⟨htu, hwj.1⟩ | exact Or.inr ⟨hwj.1, htu⟩)
  · rintro ⟨_, e, he, hJ⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    simp only [incNbrList, incidences, dirIncidences, List.mem_map, List.mem_filter,
      List.mem_flatMap, List.mem_range, decide_eq_true_eq]
    refine ⟨(v, j), ⟨(u, v, j), ⟨⟨j, hj, ?_⟩, rfl⟩, rfl⟩, rfl⟩
    rw [List.getD_eq_getElem _ _ hj]
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- Pure functional model of the `for` loop inside `sweepExpose` after `j` iterations:
returns `(state, hasY', opCount)`. -/
noncomputable def expLoopModel (s : ColoredGraph 1) (v t n₀ : ℕ)
    (exposed hasY lastPos nbrs : List ℕ) : ℕ → ColoredGraph 1 × List ℕ × ℕ
  | 0 => (s, hasY, 0)
  | j + 1 =>
    let r := expLoopModel s v t n₀ exposed hasY lastPos nbrs j
    let u := nbrs.getD j 0
    if exposed.getD u 0 ≠ 0 then
      let s1 := r.1.addEdgeOrSame u v
      if r.2.1.getD u 0 ≠ 0 ∧ lastPos.getD u 0 = t then
        (s1.delEdge u n₀, r.2.1.set u 0, r.2.2 + 2)
      else
        (s1, r.2.1, r.2.2 + 1)
    else r

/-- Exact inductive specification of `expLoopModel`. -/
theorem expLoopModel_spec (s : ColoredGraph 1) (v t n₀ : ℕ)
    (exposed hasY lastPos nbrs : List ℕ)
    (hs_n : s.n = n₀ + 1) (hhy_len : hasY.length = n₀) (hv_lt : v < n₀)
    (hnbr_lt : ∀ u ∈ nbrs, u < n₀) (hnbr_ne : v ∉ nbrs) (hnbr_nd : nbrs.Nodup) :
    ∀ j ≤ nbrs.length,
      let r := expLoopModel s v t n₀ exposed hasY lastPos nbrs j
      r.1.n = n₀ + 1 ∧
      r.1.color = s.color ∧
      r.2.1.length = n₀ ∧
      (∀ w < n₀, r.2.1.getD w 0 =
        if ∃ i < j, nbrs.getD i 0 = w ∧ exposed.getD w 0 ≠ 0 ∧
            hasY.getD w 0 ≠ 0 ∧ lastPos.getD w 0 = t
        then 0 else hasY.getD w 0) ∧
      (∀ ed : Sym2 ℕ, ed ∈ r.1.edges ↔
        (ed ∈ s.edges ∧ ∀ i < j, exposed.getD (nbrs.getD i 0) 0 ≠ 0 →
            hasY.getD (nbrs.getD i 0) 0 ≠ 0 → lastPos.getD (nbrs.getD i 0) 0 = t →
            ed ≠ s(nbrs.getD i 0, n₀)) ∨
        (∃ i < j, exposed.getD (nbrs.getD i 0) 0 ≠ 0 ∧ ed = s(nbrs.getD i 0, v))) ∧
      r.2.2 =
        ((nbrs.take j).filter fun u => exposed.getD u 0 ≠ 0).length +
        ((nbrs.take j).filter fun u =>
          exposed.getD u 0 ≠ 0 ∧ hasY.getD u 0 ≠ 0 ∧ lastPos.getD u 0 = t).length
  | 0, _ => by
    simp [expLoopModel, hs_n, hhy_len]
  | j + 1, hj => by
    obtain ⟨hn, hcol, hlen, hhy, hed, hops⟩ :=
      expLoopModel_spec s v t n₀ exposed hasY lastPos nbrs hs_n hhy_len hv_lt hnbr_lt hnbr_ne hnbr_nd j (by wr_omega)
    have hj_lt : j < nbrs.length := by wr_omega
    wr_set r := expLoopModel s v t n₀ exposed hasY lastPos nbrs j
    wr_set u := nbrs.getD j 0
    have hu_mem : u ∈ nbrs := by rw [show u = nbrs[j]'hj_lt from List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    have hu_lt : u < n₀ := hnbr_lt u hu_mem
    have huv : u ≠ v := fun h => hnbr_ne (h ▸ hu_mem)
    have hu_fresh : ∀ i < j, nbrs.getD i 0 ≠ u := fun i hi heq => by
      have hi_lt : i < nbrs.length := by wr_omega
      rw [List.getD_eq_getElem _ _ hi_lt] at heq
      have hu_eq : u = nbrs[j]'hj_lt := List.getD_eq_getElem _ _ hj_lt
      rw [hu_eq] at heq
      have hinj := List.nodup_iff_injective_getElem.mp hnbr_nd
      have : (⟨i, hi_lt⟩ : Fin nbrs.length) = ⟨j, hj_lt⟩ := hinj heq
      have hji : i = j := congrArg Fin.val this
      wr_omega
    have hru_hy : r.2.1.getD u 0 = hasY.getD u 0 := by
      rw [hhy u hu_lt, ite_eq_right]
      rintro ⟨i, hi, hiu, _⟩
      exact hu_fresh i hi hiu
    have hu_sn : u < r.1.n := by wr_omega
    have hv_sn : v < r.1.n := by wr_omega
    have hadd_eq : r.1.addEdgeOrSame u v = r.1.addEdge hu_sn hv_sn huv :=
      Dyn.ColoredGraph.addEdgeOrSame_eq r.1 hu_sn hv_sn huv
    have htake_eq : nbrs.take (j + 1) = nbrs.take j ++ [u] := by
      rw [List.take_succ_eq_append_getElem hj_lt, show u = nbrs[j]'hj_lt from List.getD_eq_getElem _ _ hj_lt]
    have hstep_def : expLoopModel s v t n₀ exposed hasY lastPos nbrs (j + 1) =
        if exposed.getD u 0 ≠ 0 then
          let s1 := r.1.addEdgeOrSame u v
          if r.2.1.getD u 0 ≠ 0 ∧ lastPos.getD u 0 = t then
            (s1.delEdge u n₀, r.2.1.set u 0, r.2.2 + 2)
          else (s1, r.2.1, r.2.2 + 1)
        else r := rfl
    rw [hstep_def]
    by_cases heu : exposed.getD u 0 ≠ 0
    · rw [ite_eq_left heu, hru_hy, hadd_eq]
      by_cases hdel : hasY.getD u 0 ≠ 0 ∧ lastPos.getD u 0 = t
      · rw [ite_eq_left hdel]
        refine ⟨by simpa [ColoredGraph.delEdge, ColoredGraph.addEdge] using hn,
          by simpa [ColoredGraph.delEdge, ColoredGraph.addEdge] using hcol,
          by simp [hlen], ?_, ?_, ?_⟩
        · intro w hw
          by_cases hwu : w = u
          · subst w
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hu_lt),
                List.getElem_set_self, ite_eq_left ⟨j, Nat.lt_succ_self j, rfl, heu, hdel.1, hdel.2⟩]
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hw),
                List.getElem_set_ne (Ne.symm hwu),
                ← List.getD_eq_getElem _ 0 (by rw [hlen]; exact hw), hhy w hw]
            congr 1; apply propext; constructor
            · rintro ⟨i, hi, h1, h2, h3, h4⟩; exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2, h3, h4⟩
            · rintro ⟨i, hi, h1, h2, h3, h4⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact ⟨i, hlt, h1, h2, h3, h4⟩
              · exact absurd h1.symm hwu
        · intro ed
          simp only [ColoredGraph.delEdge, ColoredGraph.addEdge, Finset.mem_erase, Finset.mem_insert, hed ed]
          have hne_uv_un0 : s(u, v) ≠ s(u, n₀) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
          constructor
          · rintro ⟨hne_un0, rfl | (⟨hes, hall⟩ | ⟨i, hi, hiu, rfl⟩)⟩
            · exact Or.inr ⟨j, Nat.lt_succ_self j, heu, rfl⟩
            · refine Or.inl ⟨hes, fun i hi h1 h2 h3 => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact hall i hlt h1 h2 h3
              · exact hne_un0
            · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hiu, rfl⟩
          · rintro (⟨hes, hall⟩ | ⟨i, hi, hiu, rfl⟩)
            · refine ⟨hall j (Nat.lt_succ_self j) heu hdel.1 hdel.2,
                Or.inr (Or.inl ⟨hes, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩)⟩
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · have hni_lt : nbrs.getD i 0 < n₀ := by
                  rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hnbr_lt _ (List.getElem_mem _)
                have hne_iv : s(nbrs.getD i 0, v) ≠ s(u, n₀) := by
                  intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> wr_omega
                exact ⟨hne_iv, Or.inr (Or.inr ⟨i, hlt, hiu, rfl⟩)⟩
              · exact ⟨hne_uv_un0, Or.inl rfl⟩
        · rw [htake_eq, List.filter_append, List.filter_append, List.length_append, List.length_append, hops]
          have h1 : ([u].filter fun x => decide (exposed.getD x 0 ≠ 0)).length = 1 := by
            rw [List.filter_cons, List.filter_nil, decide_eq_true heu]; rfl
          have h2 : ([u].filter fun x => decide (exposed.getD x 0 ≠ 0 ∧ hasY.getD x 0 ≠ 0 ∧ lastPos.getD x 0 = t)).length = 1 := by
            rw [List.filter_cons, List.filter_nil, decide_eq_true ⟨heu, hdel.1, hdel.2⟩]; rfl
          dsimp only; wr_omega
      · rw [ite_eq_right hdel]
        refine ⟨by simpa [ColoredGraph.addEdge] using hn,
          by simpa [ColoredGraph.addEdge] using hcol, hlen, ?_, ?_, ?_⟩
        · intro w hw
          rw [hhy w hw]
          congr 1; apply propext; constructor
          · rintro ⟨i, hi, h1, h2, h3, h4⟩; exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2, h3, h4⟩
          · rintro ⟨i, hi, h1, h2, h3, h4⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact ⟨i, hlt, h1, h2, h3, h4⟩
            · rw [← h1] at h3 h4; exact absurd ⟨h3, h4⟩ hdel
        · intro ed
          simp only [ColoredGraph.addEdge, Finset.mem_insert, hed ed]
          constructor
          · rintro (rfl | (⟨hes, hall⟩ | ⟨i, hi, hiu, rfl⟩))
            · exact Or.inr ⟨j, Nat.lt_succ_self j, heu, rfl⟩
            · refine Or.inl ⟨hes, fun i hi h1 h2 h3 => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact hall i hlt h1 h2 h3
              · exact absurd ⟨h2, h3⟩ hdel
            · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hiu, rfl⟩
          · rintro (⟨hes, hall⟩ | ⟨i, hi, hiu, rfl⟩)
            · exact Or.inr (Or.inl ⟨hes, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact Or.inr (Or.inr ⟨i, hlt, hiu, rfl⟩)
              · exact Or.inl rfl
        · rw [htake_eq, List.filter_append, List.filter_append, List.length_append, List.length_append, hops]
          have h1 : ([u].filter fun x => decide (exposed.getD x 0 ≠ 0)).length = 1 := by
            rw [List.filter_cons, List.filter_nil, decide_eq_true heu]; rfl
          have h2 : ([u].filter fun x => decide (exposed.getD x 0 ≠ 0 ∧ hasY.getD x 0 ≠ 0 ∧ lastPos.getD x 0 = t)).length = 0 := by
            rw [List.filter_cons, List.filter_nil, decide_eq_false (fun h => hdel h.2)]; rfl
          dsimp only; wr_omega
    · rw [ite_eq_right heu]
      refine ⟨hn, hcol, hlen, ?_, ?_, ?_⟩
      · intro w hw
        rw [hhy w hw]
        congr 1; apply propext; constructor
        · rintro ⟨i, hi, h1, h2, h3, h4⟩; exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2, h3, h4⟩
        · rintro ⟨i, hi, h1, h2, h3, h4⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact ⟨i, hlt, h1, h2, h3, h4⟩
          · rw [← h1] at h2; exact absurd h2 heu
      · intro ed
        rw [hed ed]
        constructor
        · rintro (⟨hes, hall⟩ | ⟨i, hi, hiu, rfl⟩)
          · refine Or.inl ⟨hes, fun i hi h1 h2 h3 => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact hall i hlt h1 h2 h3
            · exact absurd h1 heu
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hiu, rfl⟩
        · rintro (⟨hes, hall⟩ | ⟨i, hi, hiu, rfl⟩)
          · exact Or.inl ⟨hes, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact Or.inr ⟨i, hlt, hiu, rfl⟩
            · exact absurd hiu heu
      · rw [htake_eq, List.filter_append, List.filter_append, List.length_append, List.length_append, hops]
        have h1 : ([u].filter fun x => decide (exposed.getD x 0 ≠ 0)).length = 0 := by
          rw [List.filter_cons, List.filter_nil, decide_eq_false heu]; rfl
        have h2 : ([u].filter fun x => decide (exposed.getD x 0 ≠ 0 ∧ hasY.getD x 0 ≠ 0 ∧ lastPos.getD x 0 = t)).length = 0 := by
          rw [List.filter_cons, List.filter_nil, decide_eq_false (fun h => heu h.1)]; rfl
        wr_omega

/-- Total output `(s', exposed', hasY', opCount)` of `sweepExpose` on `(s, exposed, hasY, t, v)`. -/
noncomputable def expStepOut (s : ColoredGraph 1) (v t n₀ : ℕ)
    (exposed hasY lastPos nbrs : List ℕ) : ColoredGraph 1 × List ℕ × List ℕ × ℕ :=
  let r := expLoopModel s v t n₀ exposed hasY lastPos nbrs nbrs.length
  let s2 := if t < lastPos.getD v 0 then r.1.addEdgeOrSame v n₀ else r.1
  let hy2 := if t < lastPos.getD v 0 then r.2.1.set v 1 else r.2.1
  let o2 := if t < lastPos.getD v 0 then 1 else 0
  (s2, exposed.set v 1, hy2, r.2.2 + o2)

set_option maxHeartbeats 800000 in
/-- Pure correctness and potential-drop theorem for `sweepExpose` (miss step advancing `t` to `t + 1`). -/
theorem expStepOut_preserves {J : Graph} {Ω : List ℕ} {d b k_miss t v : ℕ}
    {F₀_simp : Graph} {ord pos lastPos alive exposed hasY : List ℕ} {s : ColoredGraph 1}
    (hS : (Society.mk J Ω).IsValid) (hSh_s : F₀_simp.IsSimple)
    (hSh_n : F₀_simp.n = (rimAugGraph J Ω).n)
    (hSh_adj : F₀_simp.adj = (rimAugGraph J Ω).adj)
    (hO : RevDistOrder F₀_simp (outerHub J) ord pos lastPos)
    (hI : SweepInv J Ω d b F₀_simp ord pos lastPos k_miss t alive exposed hasY s)
    (ht_lt : t < F₀_simp.n - 1) (hv_eq : v = ord.getD t 0)
    (htw_miss : s.HasTreewidthAtMost k_miss) :
    let n₀ := F₀_simp.n
    let nbrs := incNbrList F₀_simp v
    let out := expStepOut s v t n₀ exposed hasY lastPos nbrs
    SweepInv J Ω d b F₀_simp ord pos lastPos k_miss (t + 1) alive out.2.1 out.2.2.1 out.1 ∧
    sweepOpPot F₀_simp pos (t + 1) alive out.1 + out.2.2.2 + 1 ≤ sweepOpPot F₀_simp pos t alive s ∧
    sweepDegPot F₀_simp pos (t + 1) alive + nbrs.length = sweepDegPot F₀_simp pos t alive := by
  intro n₀ nbrs out
  have ht_n0 : t < n₀ := by wr_omega
  have hv_lt : v < n₀ := by rw [hv_eq]; exact hO.ord_lt t ht_n0
  have hpos_v : pos.getD v 0 = t := by rw [hv_eq]; exact hO.pos_ord t ht_n0
  have hv_U : v ∈ suffixFinset pos n₀ t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, by wr_omega⟩
  have hv_V : v ∈ aliveFinset alive n₀ := hI.suffix_sub hv_U
  have hv_exp0 : exposed.getD v 0 = 0 := by
    rcases hI.exposed_bin v hv_lt with h0 | h1
    · exact h0
    · have := (hI.exposed_iff v hv_lt).mp h1; wr_omega
  have hv_hasY0 : hasY.getD v 0 = 0 := by
    rcases hI.hasY_bin v hv_lt with h0 | h1
    · exact h0
    · have := (hI.hasY_iff v hv_lt).mp h1; wr_omega
  have hnbr_lt : ∀ u ∈ nbrs, u < n₀ := fun u hu => by
    have hadj := (mem_incNbrList_iff_adj_simple hSh_s).mp hu
    obtain ⟨_, e, he, hJ⟩ := hadj
    have hlt := hSh_s.1 e he
    rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hlt.2; exact hlt.1]
  have hnbr_ne : v ∉ nbrs := not_mem_incNbrList_self_of_isSimple hSh_s v
  have hnbr_nd : nbrs.Nodup := incNbrList_nodup_of_isSimple hSh_s v
  wr_set r := expLoopModel s v t n₀ exposed hasY lastPos nbrs nbrs.length
  obtain ⟨hr_n, hr_col, hr_len, hr_hy, hr_ed, hr_ops⟩ :=
    expLoopModel_spec s v t n₀ exposed hasY lastPos nbrs hI.s_n hI.hasY_len hv_lt hnbr_lt hnbr_ne hnbr_nd nbrs.length le_rfl
  rw [List.take_length] at hr_ops
  have hr_def : expLoopModel s v t n₀ exposed hasY lastPos nbrs nbrs.length = r := rfl
  rw [hr_def] at hr_n hr_col hr_len hr_hy hr_ed hr_ops
  have hr_n' : r.1.n = n₀ + 1 := hr_n
  have hv_rn : v < r.1.n := by wr_omega
  have hn0_rn : n₀ < r.1.n := by wr_omega
  have hvn0_ne : v ≠ n₀ := by wr_omega
  have hadd_v_eq : r.1.addEdgeOrSame v n₀ = r.1.addEdge hv_rn hn0_rn hvn0_ne :=
    Dyn.ColoredGraph.addEdgeOrSame_eq r.1 hv_rn hn0_rn hvn0_ne
  have hout_n : out.1.n = n₀ + 1 := by
    change (if t < lastPos.getD v 0 then r.1.addEdgeOrSame v n₀ else r.1).n = n₀ + 1
    split_ifs <;> simp [hadd_v_eq, ColoredGraph.addEdge, hr_n]
  have hout_col : out.1.color ⟨0, Nat.zero_lt_one⟩ = {n₀} := by
    change (if t < lastPos.getD v 0 then r.1.addEdgeOrSame v n₀ else r.1).color ⟨0, Nat.zero_lt_one⟩ = {n₀}
    split_ifs <;> simpa [hadd_v_eq, ColoredGraph.addEdge, hr_col, n₀] using hI.s_col
  -- Helper: `w < n₀, w ≠ v, hasY[w] = 1, lastPos[w] = t` implies `w ∈ nbrs`!
  have hlast_in_nbrs : ∀ w < n₀, hasY.getD w 0 ≠ 0 → lastPos.getD w 0 = t → w ∈ nbrs := by
    intro w hw hhyw hlpw
    have hhy1 : hasY.getD w 0 = 1 := (hI.hasY_bin w hw).resolve_left hhyw
    obtain ⟨_, hpw, _⟩ := (hI.hasY_iff w hw).mp hhy1
    obtain ⟨u, hu_lt, hpu, hadj⟩ := (hO.lastPos_iff t ht_n0 w hw hpw).mpr (by wr_omega)
    have hpu_eq : pos.getD u 0 = t := by
      by_contra hne
      have hge : t + 1 ≤ pos.getD u 0 := by wr_omega
      have hge_lp := (hO.lastPos_iff (t + 1) (by wr_omega) w hw (by wr_omega)).mp ⟨u, hu_lt, hge, hadj⟩
      wr_omega
    have huv : u = v := by
      have := hO.ord_pos u hu_lt
      rw [hpu_eq, ← hv_eq] at this; exact this.symm
    subst u
    exact (mem_incNbrList_iff_adj_simple hSh_s).mpr hadj.symm
  -- Helper: `hasY'` exact characterization (`hasY_iff` at `t + 1`)
  have hhy'_len : out.2.2.1.length = n₀ := by
    change (if t < lastPos.getD v 0 then r.2.1.set v 1 else r.2.1).length = n₀
    split_ifs <;> simp [hr_len]
  have hhy'_iff : ∀ w < n₀, out.2.2.1.getD w 0 = 1 ↔
      (w ∈ aliveFinset alive n₀ ∧ pos.getD w 0 < t + 1 ∧ t + 1 ≤ lastPos.getD w 0) := by
    intro w hw
    change (if t < lastPos.getD v 0 then r.2.1.set v 1 else r.2.1).getD w 0 = 1 ↔ _
    by_cases hwv : w = v
    · subst w
      have hrv0 : r.2.1.getD v 0 = 0 := by
        rw [hr_hy v hv_lt, ite_eq_right (fun ⟨i, hi, h1, _⟩ => hnbr_ne (by
          rw [← h1, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)), hv_hasY0]
      by_cases htlp : t < lastPos.getD v 0
      · rw [ite_eq_left htlp, List.getD_eq_getElem _ _ (by rw [List.length_set, hr_len]; exact hv_lt),
            List.getElem_set_self]
        exact ⟨fun _ => ⟨hv_V, by wr_omega, by wr_omega⟩, fun _ => rfl⟩
      · rw [ite_eq_right htlp, hrv0]
        exact ⟨fun h => absurd h (by decide), fun ⟨_, _, h⟩ => absurd (by wr_omega) htlp⟩
    · have hget_r : (if t < lastPos.getD v 0 then r.2.1.set v 1 else r.2.1).getD w 0 = r.2.1.getD w 0 := by
        split_ifs
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_len]; exact hw),
              List.getElem_set_ne (Ne.symm hwv), ← List.getD_eq_getElem _ 0 (by rw [hr_len]; exact hw)]
        · rfl
      rw [hget_r, hr_hy w hw]
      have hpw_ne : pos.getD w 0 ≠ t := fun h => hwv (by
        have := hO.ord_pos w hw; rw [h, ← hv_eq] at this; exact this.symm)
      split_ifs with hclr
      · obtain ⟨_, _, _, _, _, hlpw⟩ := hclr
        exact ⟨fun h => absurd h (by decide), fun ⟨_, _, h⟩ => by wr_omega⟩
      · rw [hI.hasY_iff w hw]
        constructor
        · rintro ⟨hwV, hpw, hlpw⟩
          refine ⟨hwV, by wr_omega, ?_⟩
          by_contra hlt
          have hlp_eq : lastPos.getD w 0 = t := by wr_omega
          have hhy1 : hasY.getD w 0 = 1 := (hI.hasY_iff w hw).mpr ⟨hwV, hpw, hlpw⟩
          have hexp1 : exposed.getD w 0 = 1 := (hI.exposed_iff w hw).mpr ⟨hwV, hpw⟩
          have hwn : w ∈ nbrs := hlast_in_nbrs w hw (by wr_omega) hlp_eq
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hwn
          exact hclr ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, hget], by wr_omega, by wr_omega, hlp_eq⟩
        · rintro ⟨hwV, hpw, hlpw⟩
          exact ⟨hwV, by wr_omega, by wr_omega⟩
  have hhy'_bin : ∀ w < n₀, out.2.2.1.getD w 0 = 0 ∨ out.2.2.1.getD w 0 = 1 := by
    intro w hw
    change (if t < lastPos.getD v 0 then r.2.1.set v 1 else r.2.1).getD w 0 = 0 ∨
      (if t < lastPos.getD v 0 then r.2.1.set v 1 else r.2.1).getD w 0 = 1
    by_cases hwv : w = v
    · subst w
      split_ifs
      · right; rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_len]; exact hv_lt), List.getElem_set_self]
      · left; rw [hr_hy v hv_lt, ite_eq_right (fun ⟨i, hi, h1, _⟩ => hnbr_ne (by
          rw [← h1, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)), hv_hasY0]
    · have hget_r : (if t < lastPos.getD v 0 then r.2.1.set v 1 else r.2.1).getD w 0 = r.2.1.getD w 0 := by
        split_ifs
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_len]; exact hw),
              List.getElem_set_ne (Ne.symm hwv), ← List.getD_eq_getElem _ 0 (by rw [hr_len]; exact hw)]
        · rfl
      rw [hget_r, hr_hy w hw]; split_ifs
      · exact Or.inl rfl
      · exact hI.hasY_bin w hw
  -- Helper: `out.1.edges` exact characterization!
  have hout_ed_iff : ∀ ed : Sym2 ℕ, ed ∈ out.1.edges ↔
      (ed ∈ s.edges ∧ ∀ u ∈ nbrs, exposed.getD u 0 ≠ 0 → hasY.getD u 0 ≠ 0 →
        lastPos.getD u 0 = t → ed ≠ s(u, n₀)) ∨
      (∃ u ∈ nbrs, exposed.getD u 0 ≠ 0 ∧ ed = s(u, v)) ∨
      (t < lastPos.getD v 0 ∧ ed = s(v, n₀)) := by
    intro ed
    have hmem_idx : ∀ P : ℕ → Prop, (∃ i < nbrs.length, P (nbrs.getD i 0)) ↔ ∃ u ∈ nbrs, P u := fun P => by
      constructor
      · rintro ⟨i, hi, hP⟩; exact ⟨nbrs.getD i 0, by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi, hP⟩
      · rintro ⟨u, hu, hP⟩; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; exact hP⟩
    have hall_idx : ∀ P : ℕ → Prop, (∀ i < nbrs.length, P (nbrs.getD i 0)) ↔ ∀ u ∈ nbrs, P u := fun P => by
      constructor
      · intro h u hu; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        have := h i hi; rwa [List.getD_eq_getElem _ _ hi] at this
      · intro h i hi; exact h _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    change ed ∈ (if t < lastPos.getD v 0 then r.1.addEdgeOrSame v n₀ else r.1).edges ↔ _
    split_ifs with htlp
    · rw [hadd_v_eq]; simp only [ColoredGraph.addEdge, Finset.mem_insert, hr_ed ed, htlp, true_and]
      rw [hall_idx (fun u => exposed.getD u 0 ≠ 0 → hasY.getD u 0 ≠ 0 → lastPos.getD u 0 = t → ed ≠ s(u, n₀)),
          hmem_idx (fun u => exposed.getD u 0 ≠ 0 ∧ ed = s(u, v))]
      exact ⟨fun h => by rcases h with rfl | h1 | h2; exact Or.inr (Or.inr rfl); exact Or.inl h1; exact Or.inr (Or.inl h2),
        fun h => by rcases h with h1 | h2 | rfl; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr h2); exact Or.inl rfl⟩
    · simp only [hr_ed ed, htlp, false_and, or_false]
      rw [hall_idx (fun u => exposed.getD u 0 ≠ 0 → hasY.getD u 0 ≠ 0 → lastPos.getD u 0 = t → ed ≠ s(u, n₀)),
          hmem_idx (fun u => exposed.getD u 0 ≠ 0 ∧ ed = s(u, v))]
  -- Also note: `s.edges` has NO edge incident to `v` (because `v ∈ U_t`)!
  have hs_no_v : ∀ ed ∈ s.edges, v ∉ ed := by
    intro ed hed hv_in
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv_in
    have hval := s.edges_valid s(v, w) hed
    have hvw : v ≠ w := by simpa [Sym2.mk_isDiag_iff] using hval.1
    have hw_lt : w < n₀ + 1 := by have := hval.2 w (Sym2.mem_mk_right v w); have := hI.s_n; wr_omega
    by_cases hwn : w = n₀
    · subst hwn
      have := (hI.mem_edges_iff_hub hS hSh_n hSh_adj hO hv_lt).mp hed
      wr_omega
    · have := (hI.mem_edges_iff_inner hS hSh_n hSh_adj hv_lt (by wr_omega)).mp hed
      wr_omega
  -- Now prove the 3 conclusions!
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `SweepInv` at `t + 1`
    have hU_succ : suffixFinset pos n₀ (t + 1) = (suffixFinset pos n₀ t).erase v := by
      rw [hv_eq]; exact suffixFinset_succ hO ht_n0
    refine ⟨hI.alive_len, by simp [out, expStepOut, hI.exposed_len], hhy'_len,
      hI.alive_bin, ?_, hhy'_bin, by wr_omega, ?_, ?_, hhy'_iff, hI.clearing, hout_n, hout_col, ?_, ?_⟩
    · -- `exposed'_bin`
      intro w hw
      change (exposed.set v 1).getD w 0 = 0 ∨ (exposed.set v 1).getD w 0 = 1
      by_cases hwv : w = v
      · subst w; right
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hI.exposed_len]; exact hv_lt), List.getElem_set_self]
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hI.exposed_len]; exact hw),
            List.getElem_set_ne (Ne.symm hwv), ← List.getD_eq_getElem _ 0 (by rw [hI.exposed_len]; exact hw)]
        exact hI.exposed_bin w hw
    · -- `suffix_sub`
      exact Finset.Subset.trans (by rw [show suffixFinset pos F₀_simp.n (t + 1) = (suffixFinset pos n₀ t).erase v from hU_succ]; exact Finset.erase_subset _ _) hI.suffix_sub
    · -- `exposed_iff`
      intro w hw
      change (exposed.set v 1).getD w 0 = 1 ↔ _
      by_cases hwv : w = v
      · subst w
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hI.exposed_len]; exact hv_lt), List.getElem_set_self]
        exact ⟨fun _ => ⟨hv_V, by wr_omega⟩, fun _ => rfl⟩
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hI.exposed_len]; exact hw),
            List.getElem_set_ne (Ne.symm hwv), ← List.getD_eq_getElem _ 0 (by rw [hI.exposed_len]; exact hw),
            hI.exposed_iff w hw]
        have hpw_ne : pos.getD w 0 ≠ t := fun h => hwv (by
          have := hO.ord_pos w hw; rw [h, ← hv_eq] at this; exact this.symm)
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by wr_omega⟩
    · -- `s_adj` at `t + 1`
      ext x y
      change (x ≠ y ∧ s(x, y) ∈ out.1.edges) ↔ _
      have hres_n : (residualGraph (rimAugGraph J Ω) (aliveFinset alive F₀_simp.n)).n = n₀ := by
        simp [residualGraph, n₀, hSh_n]
      rw [suffixQuotient_adj_iff]
      -- Helper for hub edge `(a, n₀)` with `a < n₀`
      have hhub_iff : ∀ a < n₀, s(a, n₀) ∈ out.1.edges ↔ out.2.2.1.getD a 0 = 1 := fun a ha => by
        rw [hout_ed_iff s(a, n₀)]
        by_cases hav : a = v
        · subst a
          constructor
          · rintro (⟨hes, _⟩ | ⟨u, hu, _, heq⟩ | ⟨htlp, _⟩)
            · exact absurd (Sym2.mem_mk_left v n₀) (hs_no_v _ hes)
            · have := hnbr_lt u hu
              rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> wr_omega
            · exact (hhy'_iff v hv_lt).mpr ⟨hv_V, by wr_omega, by wr_omega⟩
          · intro h1
            have ⟨_, _, hlp⟩ := (hhy'_iff v hv_lt).mp h1
            exact Or.inr (Or.inr ⟨by wr_omega, rfl⟩)
        · have hne_vn0 : s(a, n₀) ≠ s(v, n₀) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> wr_omega
          have hne_uv : ∀ u ∈ nbrs, s(a, n₀) ≠ s(u, v) := fun u hu h => by
            have := hnbr_lt u hu; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> wr_omega
          rw [hI.mem_edges_iff_hub hS hSh_n hSh_adj hO ha, hhy'_iff a ha, hI.hasY_iff a ha]
          have hpa_ne : pos.getD a 0 ≠ t := fun h => hav (by
            have := hO.ord_pos a ha; rw [h, ← hv_eq] at this; exact this.symm)
          constructor
          · rintro (⟨⟨haV, hpa, hlpa⟩, hall⟩ | ⟨u, hu, _, heq⟩ | ⟨_, heq⟩)
            · refine ⟨haV, by wr_omega, ?_⟩
              by_contra hlt
              have hlp_eq : lastPos.getD a 0 = t := by wr_omega
              have hhy1 : hasY.getD a 0 = 1 := (hI.hasY_iff a ha).mpr ⟨haV, hpa, hlpa⟩
              have hexp1 : exposed.getD a 0 = 1 := (hI.exposed_iff a ha).mpr ⟨haV, hpa⟩
              exact hall a (hlast_in_nbrs a ha (by wr_omega) hlp_eq) (by wr_omega) (by wr_omega) hlp_eq rfl
            · exact absurd heq (hne_uv u hu)
            · exact absurd heq hne_vn0
          · rintro ⟨haV, hpa, hlpa⟩
            refine Or.inl ⟨⟨haV, by wr_omega, by wr_omega⟩, fun u hu _ _ hlpu heq => ?_⟩
            have hau : a = u := by
              have := hnbr_lt u hu
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact h1
              · wr_omega
            subst hau; wr_omega
      have hhub_rhs : ∀ a < n₀, out.2.2.1.getD a 0 = 1 ↔
          (a < (residualGraph (rimAugGraph J Ω) (aliveFinset alive F₀_simp.n)).n ∧
           a ∉ suffixFinset pos F₀_simp.n (t + 1) ∧
           ∃ w ∈ suffixFinset pos F₀_simp.n (t + 1),
             (residualGraph (rimAugGraph J Ω) (aliveFinset alive F₀_simp.n)).adj.Adj a w) := fun a ha => by
        rw [hhy'_iff a ha]
        constructor
        · rintro ⟨haV, hpa, hlpa⟩
          obtain ⟨w, hw_lt, hpw, hadj⟩ := (hO.lastPos_iff (t + 1) (by wr_omega) a ha hpa).mpr hlpa
          have hwU : w ∈ suffixFinset pos F₀_simp.n (t + 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt, hpw⟩
          have hwV : w ∈ aliveFinset alive F₀_simp.n := by
            have := hI.suffix_sub (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt, by wr_omega⟩); exact this
          refine ⟨by wr_omega, fun h => by have := (Finset.mem_filter.mp h).2; wr_omega, w, hwU,
            residualGraph_adj_iff.mpr ⟨haV, hwV, hSh_adj ▸ hadj⟩⟩
        · rintro ⟨_, haU, w, hwU, hradj⟩
          rw [residualGraph_adj_iff] at hradj
          have hpa : pos.getD a 0 < t + 1 := by
            by_contra hge; exact haU (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, by wr_omega⟩)
          have hw_lt : w < n₀ := Finset.mem_range.mp (Finset.mem_filter.mp hwU).1
          have hpw : t + 1 ≤ pos.getD w 0 := (Finset.mem_filter.mp hwU).2
          exact ⟨hradj.1, hpa, (hO.lastPos_iff (t + 1) (by wr_omega) a ha hpa).mp ⟨w, hw_lt, hpw, hSh_adj ▸ hradj.2.2⟩⟩
      by_cases hx_lt : x < n₀
      · by_cases hy_lt : y < n₀
        · -- Both `x, y < n₀`
          simp only [show ¬(y = (residualGraph (rimAugGraph J Ω) (aliveFinset alive F₀_simp.n)).n) by wr_omega,
            show ¬(x = (residualGraph (rimAugGraph J Ω) (aliveFinset alive F₀_simp.n)).n) by wr_omega,
            false_and, and_false, or_false, residualGraph_adj_iff]
          by_cases hxv : x = v
          · subst x
            by_cases hyv : y = v
            · subst y; simp
            · rw [hout_ed_iff s(v, y)]
              constructor
              · rintro ⟨_, hes | ⟨u, hu, heu, heq⟩ | ⟨_, heq⟩⟩
                · exact absurd (Sym2.mem_mk_left v y) (hs_no_v _ hes.1)
                · have huy : u = y := by
                    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact absurd h1.symm (fun h => hnbr_ne (h ▸ hu))
                    · exact h2.symm
                  subst huy
                  have heu1 : exposed.getD u 0 = 1 := (hI.exposed_bin u hy_lt).resolve_left heu
                  obtain ⟨huV, hpu⟩ := (hI.exposed_iff u hy_lt).mp heu1
                  have hadj := (mem_incNbrList_iff_adj_simple hSh_s).mp hu
                  exact ⟨by wr_omega, by wr_omega, fun h => by have := (Finset.mem_filter.mp h).2; wr_omega,
                    fun h => by have := (Finset.mem_filter.mp h).2; wr_omega, hv_V, huV, hSh_adj ▸ hadj⟩
                · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
              · rintro ⟨_, _, _, hyU, _, hyV, hadj⟩
                have hpy : pos.getD y 0 < t + 1 := by
                  by_contra hge; exact hyU (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, by wr_omega⟩)
                have hpy_ne : pos.getD y 0 ≠ t := fun h => hyv (by
                  have := hO.ord_pos y hy_lt; rw [h, ← hv_eq] at this; exact this.symm)
                have hy_exp : exposed.getD y 0 = 1 := (hI.exposed_iff y hy_lt).mpr ⟨hyV, by wr_omega⟩
                have hy_nbr : y ∈ nbrs := (mem_incNbrList_iff_adj_simple hSh_s).mpr (hSh_adj.symm ▸ hadj)
                exact ⟨Ne.symm hyv, Or.inr (Or.inl ⟨y, hy_nbr, by wr_omega, Sym2.eq_swap⟩)⟩
          · by_cases hyv : y = v
            · subst y
              rw [hout_ed_iff s(x, v)]
              constructor
              · rintro ⟨_, hes | ⟨u, hu, heu, heq⟩ | ⟨_, heq⟩⟩
                · exact absurd (Sym2.mem_mk_right x v) (hs_no_v _ hes.1)
                · have hux : u = x := by
                    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact h1.symm
                    · exact absurd h2 (fun h => hnbr_ne (h ▸ hu))
                  subst hux
                  have heu1 : exposed.getD u 0 = 1 := (hI.exposed_bin u hx_lt).resolve_left heu
                  obtain ⟨huV, hpu⟩ := (hI.exposed_iff u hx_lt).mp heu1
                  have hadj := (mem_incNbrList_iff_adj_simple hSh_s).mp hu
                  exact ⟨by wr_omega, by wr_omega, fun h => by have := (Finset.mem_filter.mp h).2; wr_omega,
                    fun h => by have := (Finset.mem_filter.mp h).2; wr_omega, huV, hv_V, hSh_adj ▸ hadj.symm⟩
                · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> wr_omega
              · rintro ⟨_, _, hxU, _, hxV, _, hadj⟩
                have hpx : pos.getD x 0 < t + 1 := by
                  by_contra hge; exact hxU (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, by wr_omega⟩)
                have hpx_ne : pos.getD x 0 ≠ t := fun h => hxv (by
                  have := hO.ord_pos x hx_lt; rw [h, ← hv_eq] at this; exact this.symm)
                have hx_exp : exposed.getD x 0 = 1 := (hI.exposed_iff x hx_lt).mpr ⟨hxV, by wr_omega⟩
                have hx_nbr : x ∈ nbrs := (mem_incNbrList_iff_adj_simple hSh_s).mpr (hSh_adj.symm ▸ hadj.symm)
                exact ⟨hxv, Or.inr (Or.inl ⟨x, hx_nbr, by wr_omega, rfl⟩)⟩
            · -- Neither `x` nor `y` is `v` (nor `n₀`)
              have hxy_iff : s(x, y) ∈ out.1.edges ↔ s(x, y) ∈ s.edges := by
                rw [hout_ed_iff s(x, y)]
                constructor
                · rintro (⟨h, _⟩ | ⟨u, _, _, heq⟩ | ⟨_, heq⟩)
                  · exact h
                  · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact absurd h2 hyv
                    · exact absurd h1 hxv
                  · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> wr_omega
                · intro h
                  refine Or.inl ⟨h, fun u _ _ _ _ heq => ?_⟩
                  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
              rw [hxy_iff]
              have hpx_ne : pos.getD x 0 ≠ t := fun h => hxv (by
                have := hO.ord_pos x hx_lt; rw [h, ← hv_eq] at this; exact this.symm)
              have hpy_ne : pos.getD y 0 ≠ t := fun h => hyv (by
                have := hO.ord_pos y hy_lt; rw [h, ← hv_eq] at this; exact this.symm)
              constructor
              · rintro ⟨_, hed⟩
                obtain ⟨hx_e, hy_e, hadj⟩ := (hI.mem_edges_iff_inner hS hSh_n hSh_adj hx_lt hy_lt).mp hed
                obtain ⟨hxV, hpx⟩ := (hI.exposed_iff x hx_lt).mp hx_e
                obtain ⟨hyV, hpy⟩ := (hI.exposed_iff y hy_lt).mp hy_e
                exact ⟨by wr_omega, by wr_omega, fun h => by have := (Finset.mem_filter.mp h).2; wr_omega,
                  fun h => by have := (Finset.mem_filter.mp h).2; wr_omega, hxV, hyV, hSh_adj ▸ hadj⟩
              · rintro ⟨_, _, hxU, hyU, hxV, hyV, hadj⟩
                have hpx : pos.getD x 0 < t := by
                  by_contra hge
                  have : t + 1 ≤ pos.getD x 0 := by wr_omega
                  exact hxU (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, this⟩)
                have hpy : pos.getD y 0 < t := by
                  by_contra hge
                  have : t + 1 ≤ pos.getD y 0 := by wr_omega
                  exact hyU (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, this⟩)
                have hne : x ≠ y := hadj.ne
                exact ⟨hne, (hI.mem_edges_iff_inner hS hSh_n hSh_adj hx_lt hy_lt).mpr
                  ⟨(hI.exposed_iff x hx_lt).mpr ⟨hxV, hpx⟩, (hI.exposed_iff y hy_lt).mpr ⟨hyV, hpy⟩,
                    hSh_adj.symm ▸ hadj⟩⟩
        · -- `x < n₀`, `y ≥ n₀`
          by_cases hyn : y = n₀
          · subst y
            have h1 := hhub_iff x hx_lt
            have h2 := hhub_rhs x hx_lt
            constructor
            · rintro ⟨_, hed⟩
              have ⟨ha1, ha2, w, hw, hadj⟩ := h2.mp (h1.mp hed)
              exact Or.inr (Or.inl ⟨ha1, ha2, hres_n.symm, w, hw, hadj⟩)
            · rintro (⟨_, h, _⟩ | ⟨ha1, ha2, _, w, hw, hadj⟩ | ⟨_, _, h, _⟩)
              · wr_omega
              · exact ⟨by wr_omega, h1.mpr (h2.mpr ⟨ha1, ha2, w, hw, hadj⟩)⟩
              · wr_omega
          · constructor
            · rintro ⟨_, hed⟩; have := out.1.edges_valid s(x, y) hed
              have := this.2 y (Sym2.mem_mk_right x y); wr_omega
            · rintro (⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩) <;> wr_omega
      · -- `x ≥ n₀`
        by_cases hxn : x = n₀
        · subst x
          by_cases hy_lt : y < n₀
          · have h1 := hhub_iff y hy_lt
            have h2 := hhub_rhs y hy_lt
            constructor
            · rintro ⟨_, hed⟩
              rw [Sym2.eq_swap] at hed
              have ⟨ha1, ha2, w, hw, hadj⟩ := h2.mp (h1.mp hed)
              exact Or.inr (Or.inr ⟨ha1, ha2, hres_n.symm, w, hw, hadj⟩)
            · rintro (⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨ha1, ha2, _, w, hw, hadj⟩)
              · wr_omega
              · wr_omega
              · exact ⟨by wr_omega, by rw [Sym2.eq_swap]; exact h1.mpr (h2.mpr ⟨ha1, ha2, w, hw, hadj⟩)⟩
          · constructor
            · rintro ⟨hne, hed⟩; have := out.1.edges_valid s(n₀, y) hed
              have := this.2 y (Sym2.mem_mk_right n₀ y); wr_omega
            · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> wr_omega
        · constructor
          · rintro ⟨_, hed⟩; have := out.1.edges_valid s(x, y) hed
            have := this.2 x (Sym2.mem_mk_left x y); wr_omega
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩) <;> wr_omega
    · -- `s_tw` at `t + 1`: every new edge is incident to `v`, so `tw(out.1) ≤ tw(s) + 1 ≤ k_miss + 1`!
      refine coloredGraph_tw_add_star htw_miss (by rw [hout_n, hI.s_n]) (v := v) (by rw [hI.s_n]; wr_omega) ?_
      intro ed hed
      rcases (hout_ed_iff ed).mp hed with ⟨hes, _⟩ | ⟨u, _, _, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr hes
      · exact Or.inl (Sym2.mem_mk_right u v)
      · exact Or.inl (Sym2.mem_mk_left v n₀)
  · -- 2. `sweepOpPot` drop
    let nAdd := (nbrs.filter fun u => exposed.getD u 0 ≠ 0).length
    let nDelY := (nbrs.filter fun u => exposed.getD u 0 ≠ 0 ∧ hasY.getD u 0 ≠ 0 ∧ lastPos.getD u 0 = t).length
    let nAddY := if t < lastPos.getD v 0 then 1 else 0
    have hops_eq : out.2.2.2 = nAdd + nDelY + nAddY := by
      change r.2.2 + nAddY = nAdd + nDelY + nAddY; rw [hr_ops]
    -- `E_unexp(t) ≥ E_unexp(t + 1) + nAdd`
    have hE_unexp : (F₀_simp.edges.filter fun e => t + 1 ≤ max (pos.getD e.1 0) (pos.getD e.2 0)).length + nAdd ≤
        (F₀_simp.edges.filter fun e => t ≤ max (pos.getD e.1 0) (pos.getD e.2 0)).length := by
      have hsplit_len : ∀ l : List (ℕ × ℕ),
          (l.filter fun e => t ≤ max (pos.getD e.1 0) (pos.getD e.2 0)).length =
          (l.filter fun e => t + 1 ≤ max (pos.getD e.1 0) (pos.getD e.2 0)).length +
          (l.filter fun e => max (pos.getD e.1 0) (pos.getD e.2 0) = t).length := fun l => by
        induction l with
        | nil => simp
        | cons e tl ih =>
          simp only [List.filter_cons]
          by_cases h1 : t + 1 ≤ max (pos.getD e.1 0) (pos.getD e.2 0)
          · have h2 : t ≤ max (pos.getD e.1 0) (pos.getD e.2 0) := by wr_omega
            have h3 : ¬ (max (pos.getD e.1 0) (pos.getD e.2 0) = t) := by wr_omega
            rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3]
            simp only [ite_true, ite_false, Bool.false_eq_true, List.length_cons]; wr_omega
          · by_cases h3 : max (pos.getD e.1 0) (pos.getD e.2 0) = t
            · have h2 : t ≤ max (pos.getD e.1 0) (pos.getD e.2 0) := by wr_omega
              rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3]
              simp only [ite_true, ite_false, Bool.false_eq_true, List.length_cons]; wr_omega
            · have h2 : ¬ (t ≤ max (pos.getD e.1 0) (pos.getD e.2 0)) := by wr_omega
              rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
              simp only [ite_false, Bool.false_eq_true]; wr_omega
      rw [hsplit_len F₀_simp.edges]
      suffices hle : nAdd ≤ (F₀_simp.edges.filter fun e => max (pos.getD e.1 0) (pos.getD e.2 0) = t).length by wr_omega
      let filt := (nbrs.filter fun u => exposed.getD u 0 ≠ 0).toFinset
      let eqEd := ((F₀_simp.edges.filter fun e => max (pos.getD e.1 0) (pos.getD e.2 0) = t).map fun e => s(e.1, e.2)).toFinset
      have hcard_filt : nAdd = filt.card :=
        (List.toFinset_card_of_nodup (hnbr_nd.filter _)).symm
      have hcard_eqEd : eqEd.card ≤ (F₀_simp.edges.filter fun e => max (pos.getD e.1 0) (pos.getD e.2 0) = t).length :=
        (List.toFinset_card_le _).trans (by rw [List.length_map])
      have himg_sub : filt.image (fun u => s(u, v)) ⊆ eqEd := by
        intro ed hed
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hed
        simp only [filt, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
        have hu_lt := hnbr_lt u hu.1
        have heu1 : exposed.getD u 0 = 1 := (hI.exposed_bin u hu_lt).resolve_left hu.2
        have hpu : pos.getD u 0 < t := ((hI.exposed_iff u hu_lt).mp heu1).2
        have hadj := (mem_incNbrList_iff_adj_simple hSh_s).mp hu.1
        obtain ⟨_, e, he, hJ⟩ := hadj
        simp only [eqEd, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
        refine ⟨e, ⟨he, ?_⟩, ?_⟩
        · rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hpos_v] <;> wr_omega
        · rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, Sym2.eq_swap]
          · rw [h1, h2]
      have hinj : Set.InjOn (fun u => s(u, v)) (filt : Set ℕ) := fun a _ b _ h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1
        · exact h1.trans h2
      calc nAdd = filt.card := hcard_filt
        _ = (filt.image (fun u => s(u, v))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ eqEd.card := Finset.card_le_card himg_sub
        _ ≤ _ := hcard_eqEd
    -- `E_nonY(t+1) = E_nonY(t) + nAdd`
    have hE_nonY : (out.1.edges.filter fun ed => n₀ ∉ ed).card =
        (s.edges.filter fun ed => n₀ ∉ ed).card + nAdd := by
      let filt := (nbrs.filter fun u => exposed.getD u 0 ≠ 0).toFinset
      have hset : out.1.edges.filter (fun ed => n₀ ∉ ed) =
          (s.edges.filter fun ed => n₀ ∉ ed) ∪ filt.image (fun u => s(u, v)) := by
        ext ed; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, filt,
          List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hout_ed_iff ed]
        constructor
        · rintro ⟨(⟨hes, _⟩ | ⟨u, hu, heu, rfl⟩ | ⟨_, rfl⟩), hn0⟩
          · exact Or.inl ⟨hes, hn0⟩
          · exact Or.inr ⟨u, ⟨hu, heu⟩, rfl⟩
          · exact absurd (Sym2.mem_mk_right v n₀) hn0
        · rintro (⟨hes, hn0⟩ | ⟨u, ⟨hu, heu⟩, rfl⟩)
          · refine ⟨Or.inl ⟨hes, fun u _ _ _ _ heq => hn0 (heq ▸ Sym2.mem_mk_right u n₀)⟩, hn0⟩
          · have := hnbr_lt u hu
            exact ⟨Or.inr (Or.inl ⟨u, hu, heu, rfl⟩), by simp [Sym2.mem_iff]; wr_omega⟩
      have hdisj : Disjoint (s.edges.filter fun ed => n₀ ∉ ed) (filt.image fun u => s(u, v)) := by
        rw [Finset.disjoint_left]; intro ed h1 h2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
        exact hs_no_v _ (Finset.mem_filter.mp h1).1 (Sym2.mem_mk_right u v)
      have hinj : Set.InjOn (fun u => s(u, v)) (filt : Set ℕ) := fun a _ b _ h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1
        · exact h1.trans h2
      rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
      dsimp only [filt, nAdd]
      rw [← List.toFinset_card_of_nodup (hnbr_nd.filter _)]
    -- `E_Y(t+1) + nDelY = E_Y(t) + nAddY`
    have hE_Y : (out.1.edges.filter fun ed => n₀ ∈ ed).card + nDelY =
        (s.edges.filter fun ed => n₀ ∈ ed).card + nAddY := by
      let delF := (nbrs.filter fun u => exposed.getD u 0 ≠ 0 ∧ hasY.getD u 0 ≠ 0 ∧ lastPos.getD u 0 = t).toFinset
      let delE := delF.image fun u => s(u, n₀)
      let addE : Finset (Sym2 ℕ) := if t < lastPos.getD v 0 then {s(v, n₀)} else ∅
      have hdel_sub : delE ⊆ s.edges.filter fun ed => n₀ ∈ ed := by
        intro ed hed
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hed
        simp only [delF, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
        have hu_lt := hnbr_lt u hu.1
        have hhy1 : hasY.getD u 0 = 1 := (hI.hasY_bin u hu_lt).resolve_left hu.2.2.1
        exact Finset.mem_filter.mpr ⟨(hI.mem_edges_iff_hub hS hSh_n hSh_adj hO hu_lt).mpr hhy1, Sym2.mem_mk_right u n₀⟩
      have hdisj_add : Disjoint ((s.edges.filter fun ed => n₀ ∈ ed) \ delE) addE := by
        rw [Finset.disjoint_left]; intro ed h1 h2
        simp only [addE] at h2; split_ifs at h2
        · rw [Finset.mem_singleton.mp h2] at h1
          exact hs_no_v _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1 (Sym2.mem_mk_left v n₀)
        · simp at h2
      have hset : out.1.edges.filter (fun ed => n₀ ∈ ed) =
          ((s.edges.filter fun ed => n₀ ∈ ed) \ delE) ∪ addE := by
        ext ed; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
          delE, delF, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hout_ed_iff ed]
        constructor
        · rintro ⟨(⟨hes, hall⟩ | ⟨u, hu, _, rfl⟩ | ⟨htlp, rfl⟩), hn0⟩
          · refine Or.inl ⟨⟨hes, hn0⟩, ?_⟩
            rintro ⟨u, ⟨hu, h1, h2, h3⟩, heq⟩; exact hall u hu h1 h2 h3 heq.symm
          · have := hnbr_lt u hu; simp [Sym2.mem_iff] at hn0; wr_omega
          · exact Or.inr (by dsimp only [addE]; rw [ite_eq_left htlp]; exact Finset.mem_singleton_self _)
        · rintro (⟨⟨hes, hn0⟩, hnot⟩ | hadd)
          · refine ⟨Or.inl ⟨hes, fun u hu h1 h2 h3 heq => hnot ⟨u, ⟨hu, h1, h2, h3⟩, heq.symm⟩⟩, hn0⟩
          · simp only [addE] at hadd; split_ifs at hadd with htlp
            · rw [Finset.mem_singleton.mp hadd]
              exact ⟨Or.inr (Or.inr ⟨htlp, rfl⟩), Sym2.mem_mk_right v n₀⟩
            · simp at hadd
      have hinj_del : Set.InjOn (fun u => s(u, n₀)) (delF : Set ℕ) := fun a ha b hb h => by
        have ha' := hnbr_lt a (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
        have hb' := hnbr_lt b (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · wr_omega
      have hcard_del : delE.card = nDelY := by
        rw [Finset.card_image_of_injOn hinj_del]
        dsimp only [delF, nDelY]
        rw [← List.toFinset_card_of_nodup (hnbr_nd.filter _)]
      have hcard_add : addE.card = nAddY := by simp only [addE, nAddY]; split_ifs <;> simp
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hdel_sub
      rw [hset, Finset.card_union_of_disjoint hdisj_add, hcard_add]
      wr_omega
    unfold sweepOpPot; dsimp only
    change 2 * (F₀_simp.edges.filter fun e => t + 1 ≤ max (pos.getD e.1 0) (pos.getD e.2 0)).length +
        (out.1.edges.filter fun ed => n₀ ∉ ed).card + (out.1.edges.filter fun ed => n₀ ∈ ed).card +
        3 * (n₀ - 1 - (t + 1)) + (aliveFinset alive n₀).card + out.2.2.2 + 1 ≤
      2 * (F₀_simp.edges.filter fun e => t ≤ max (pos.getD e.1 0) (pos.getD e.2 0)).length +
        (s.edges.filter fun ed => n₀ ∉ ed).card + (s.edges.filter fun ed => n₀ ∈ ed).card +
        3 * (n₀ - 1 - t) + (aliveFinset alive n₀).card
    have hnAddY_le : nAddY ≤ 1 := by simp only [nAddY]; split_ifs <;> wr_omega
    wr_omega
  · -- 3. `sweepDegPot` exact drop
    unfold sweepDegPot; dsimp only
    change (aliveFinset alive n₀).sum (fun u => (incNbrList F₀_simp u).length) +
        (suffixFinset pos n₀ (t + 1)).sum (fun u => (incNbrList F₀_simp u).length) + nbrs.length =
      (aliveFinset alive n₀).sum (fun u => (incNbrList F₀_simp u).length) +
        (suffixFinset pos n₀ t).sum (fun u => (incNbrList F₀_simp u).length)
    rw [show suffixFinset pos n₀ (t + 1) = (suffixFinset pos n₀ t).erase v from by rw [hv_eq]; exact suffixFinset_succ hO ht_n0]
    have hsum := Finset.add_sum_erase (suffixFinset pos n₀ t) (fun u => (incNbrList F₀_simp u).length) hv_U
    dsimp only [nbrs]; wr_omega

/-- Named argument bundle for `sweepExposeSpec`. -/
structure SweepExpArg where
  J : Graph
  Ω : List ℕ
  d : ℕ
  b : ℕ
  F₀_simp : Graph
  ord : List ℕ
  pos : List ℕ
  lastPos : List ℕ
  k_miss : ℕ
  t : ℕ
  alive : List ℕ
  exposed : List ℕ
  hasY : List ℕ
  s : ColoredGraph 1
  hp : ℕ
  cap : ℕ
  handle : ℕ
  remOps : ℕ
  v : ℕ
  oS : ℕ
  nbS : ℕ
  exposedA : ℕ
  hasYA : ℕ
  lastPosA : ℕ

/-- Specification of `sweepExpose` parameterized by `k_miss`, `c₀`, and `Rep`. -/
noncomputable def sweepExposeSpec (w k_miss c₀ : ℕ)
    (Rep : ℕ → ℕ → ℕ → ColoredGraph 1 → ℕ → Assn) : Spec SweepExpArg where
  pre := fun a args =>
    let n₀ := a.F₀_simp.n
    let nbrs := incNbrList a.F₀_simp a.v
    let out := expStepOut a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs
    ⌜args = [a.oS, a.nbS, a.exposedA, a.hasYA, a.lastPosA, n₀, a.handle, a.t, a.v] ∧
      a.k_miss = k_miss ∧
      (Society.mk a.J a.Ω).IsValid ∧ a.F₀_simp.IsSimple ∧
      a.F₀_simp.n = (rimAugGraph a.J a.Ω).n ∧ a.F₀_simp.adj = (rimAugGraph a.J a.Ω).adj ∧
      RevDistOrder a.F₀_simp (outerHub a.J) a.ord a.pos a.lastPos ∧
      SweepInv a.J a.Ω a.d a.b a.F₀_simp a.ord a.pos a.lastPos k_miss a.t a.alive a.exposed a.hasY a.s ∧
      a.t < n₀ - 1 ∧ a.v = a.ord.getD a.t 0 ∧
      a.s.HasTreewidthAtMost k_miss ∧
      out.2.2.2 ≤ a.remOps ∧
      a.oS + n₀ + 1 < 2 ^ w ∧ a.nbS + 2 * a.F₀_simp.m < 2 ^ w ∧
      a.exposedA + n₀ < 2 ^ w ∧ a.hasYA + n₀ < 2 ^ w ∧ a.lastPosA + n₀ < 2 ^ w ∧
      n₀ + 1 < 2 ^ w ∧ 2 * a.F₀_simp.m + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj a.oS a.nbS n₀ (incNbrList a.F₀_simp) *
    Assn.list a.exposedA a.exposed * Assn.list a.hasYA a.hasY * Assn.list a.lastPosA a.lastPos *
    Rep a.hp a.cap a.handle a.s a.remOps *
    $ ((out.2.2.2 * dynAmortizedCost c₀ (n₀ + 1) + 95 * nbrs.length + 180 : ℕ) : ℤ)
  post := fun a args _ =>
    let n₀ := a.F₀_simp.n
    let nbrs := incNbrList a.F₀_simp a.v
    let out := expStepOut a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs
    ⌜args = [a.oS, a.nbS, a.exposedA, a.hasYA, a.lastPosA, n₀, a.handle, a.t, a.v]⌝ *
    Assn.adj a.oS a.nbS n₀ (incNbrList a.F₀_simp) *
    Assn.list a.exposedA out.2.1 * Assn.list a.hasYA out.2.2.1 * Assn.list a.lastPosA a.lastPos *
    Rep a.hp a.cap a.handle out.1 (a.remOps - out.2.2.2)

set_option maxHeartbeats 1600000 in
theorem sweepExpose_meets {w k_miss c₀ : ℕ}
    {Rep : ℕ → ℕ → ℕ → ColoredGraph 1 → ℕ → Assn}
    {P : Program} {f pAdd pDel : ℕ}
    (hp : P.procs[f]? = some (sweepExpose pAdd pDel))
    (hAdd : Meets w P pAdd (dynAddEdgeSpec (k_miss + 1) 1 c₀ Rep))
    (hDel : Meets w P pDel (dynDelEdgeSpec (k_miss + 1) 1 c₀ Rep)) :
    Meets w P f (sweepExposeSpec w k_miss c₀ Rep) := by
  sep_enter a with hk_eq hS hSh_s hSh_n hSh_adj hO hI ht_lt hv_eq htw_miss hrem_le hoF hnbF heF hyF hlpF hnF hmF hw1
  wr_set n₀ := a.F₀_simp.n
  wr_set nbrs := incNbrList a.F₀_simp a.v
  wr_set out := expStepOut a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs
  have ht_n0 : a.t < n₀ := by wr_omega
  have hv_lt : a.v < n₀ := by rw [hv_eq]; exact hO.ord_lt a.t ht_n0
  have hpos_v : a.pos.getD a.v 0 = a.t := by rw [hv_eq]; exact hO.pos_ord a.t ht_n0
  have hnbr_lt : ∀ u ∈ nbrs, u < n₀ := fun u hu => by
    have hadj := (mem_incNbrList_iff_adj_simple hSh_s).mp hu
    obtain ⟨_, e, he, hJ⟩ := hadj; have hlt := hSh_s.1 e he
    rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hlt.2; exact hlt.1]
  have hnbr_ne : a.v ∉ nbrs := not_mem_incNbrList_self_of_isSimple hSh_s a.v
  have hnbr_nd : nbrs.Nodup := incNbrList_nodup_of_isSimple hSh_s a.v
  have hlo_eq : (offsets n₀ (incNbrList a.F₀_simp)).getD a.v 0 = start (incNbrList a.F₀_simp) a.v :=
    offsets_getD (incNbrList a.F₀_simp) (by wr_omega)
  have hhi_eq : (offsets n₀ (incNbrList a.F₀_simp)).getD (a.v + 1) 0 =
      start (incNbrList a.F₀_simp) (a.v + 1) :=
    offsets_getD (incNbrList a.F₀_simp) (by wr_omega)
  have hhi_succ : start (incNbrList a.F₀_simp) (a.v + 1) =
      start (incNbrList a.F₀_simp) a.v + nbrs.length := start_succ (incNbrList a.F₀_simp) a.v
  have htot : start (incNbrList a.F₀_simp) n₀ = 2 * a.F₀_simp.m := by
    simpa [n₀, Nat.two_mul] using start_incNbrList_eq hSh_s.1
  have hhi_le : start (incNbrList a.F₀_simp) (a.v + 1) ≤ 2 * a.F₀_simp.m := by
    rw [← htot]; exact start_mono (incNbrList a.F₀_simp) (by wr_omega)
  have hex_len : a.exposed.length = n₀ := hI.exposed_len
  have hhy_len : a.hasY.length = n₀ := hI.hasY_len
  have hlp_len : a.lastPos.length = n₀ := hO.lastPos_len
  have hoffs_len : (offsets n₀ (incNbrList a.F₀_simp)).length = n₀ + 1 := length_offsets ..
  have htargs_len : (targets n₀ (incNbrList a.F₀_simp)).length = 2 * a.F₀_simp.m := by
    rw [length_targets, htot]
  wr_set rFin := expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs nbrs.length
  let o2 := if a.t < a.lastPos.getD a.v 0 then 1 else 0
  have hout_ops_split : out.2.2.2 = rFin.2.2 + o2 := rfl
  -- Helper: any intermediate graph `s'` whose edges lie in `a.s.edges ∪ {ed | a.v ∈ ed}` has `tw ≤ k_miss + 1`!
  have htw_star : ∀ s' : ColoredGraph 1, s'.n = n₀ + 1 →
      (∀ ed ∈ s'.edges, ed ∈ a.s.edges ∨ a.v ∈ ed) → s'.HasTreewidthAtMost (k_miss + 1) :=
    fun s' hn' hed' => coloredGraph_tw_add_star htw_miss (by rw [hn', hI.s_n]) (v := a.v)
      (by rw [hI.s_n]; wr_omega) (fun ed hed => (hed' ed hed).symm)
  have hs_no_v : ∀ ed ∈ a.s.edges, a.v ∉ ed := by
    intro ed hed hv_in
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv_in
    have hval := a.s.edges_valid s(a.v, w) hed
    have hw_lt : w < n₀ + 1 := by have := hval.2 w (Sym2.mem_mk_right a.v w); have := hI.s_n; wr_omega
    by_cases hwn : w = n₀
    · subst hwn; have := (hI.mem_edges_iff_hub hS hSh_n hSh_adj hO hv_lt).mp hed
      have := (hI.hasY_iff a.v hv_lt).mp this; wr_omega
    · have := (hI.mem_edges_iff_inner hS hSh_n hSh_adj hv_lt (by wr_omega)).mp hed
      have := (hI.exposed_iff a.v hv_lt).mp this.1; wr_omega
  sep_apply (adj_eq a.oS a.nbS n₀ (incNbrList a.F₀_simp)).symm
  sep_step; sep_step
  have hlo_val : (offsets n₀ (incNbrList a.F₀_simp))[a.v]'(by wr_omega) = start (incNbrList a.F₀_simp) a.v := by
    rw [← List.getD_eq_getElem _ 0, hlo_eq]
  have hhi_val : (offsets n₀ (incNbrList a.F₀_simp))[a.v + 1]'(by wr_omega) =
      start (incNbrList a.F₀_simp) a.v + nbrs.length := by
    rw [← List.getD_eq_getElem _ 0, hhi_eq, hhi_succ]
  wr_set lo0 := start (incNbrList a.F₀_simp) a.v
  wr_set hi0 := lo0 + nbrs.length
  have hlo0_eq : lo = lo0 := by rw [hlo, hlo_val]
  have hhi0_eq : hi = hi0 := by rw [hhi, hhi_val]
  subst hlo0_eq; subst hhi0_eq
  have hrep0 : Rep a.hp a.cap a.handle a.s a.remOps =
      Rep a.hp a.cap a.handle (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (lo0 - lo0)).1
        (a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (lo0 - lo0)).2.2) := by
    simp [expLoopModel]
  have hhy0 : Assn.list a.hasYA a.hasY =
      Assn.list a.hasYA (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (lo0 - lo0)).2.1 := by
    simp [expLoopModel]
  have hcr0 : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (lo0 - lo0)).2.2 = 0 := by
    simp [expLoopModel]
  rw [hrep0, hhy0]
  sep_for (fun idx (tmp : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let j := idx - lo0
    let rj := expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j
    let rem_ops := rFin.2.2 - rj.2.2 + o2
    (⟨[a.oS, a.nbS, a.exposedA, a.hasYA, a.lastPosA, n₀, a.handle, a.t, a.v,
       lo0, hi0, idx, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2, 0],
      lo0 ≤ idx ∧ idx ≤ hi0,
      rem_ops * dynAmortizedCost c₀ (n₀ + 1) + 75 * (hi0 - idx) + 95,
      [Assn.list a.oS (offsets n₀ (incNbrList a.F₀_simp)),
       Assn.list a.nbS (targets n₀ (incNbrList a.F₀_simp)),
       Assn.list a.exposedA a.exposed, Assn.list a.hasYA rj.2.1, Assn.list a.lastPosA a.lastPos,
       Rep a.hp a.cap a.handle rj.1 (a.remOps - rj.2.2)]⟩ : SInv))
    with ⟨uv', euv', zv', hyuv', lpuv'⟩
  · wr_set j := idx - lo0
    have hj_lt : j < nbrs.length := by wr_omega
    have hidx_eq : idx = lo0 + j := by wr_omega
    have hj1 : idx + 1 - lo0 = j + 1 := by wr_omega
    have hget_nb : (targets n₀ (incNbrList a.F₀_simp))[idx]'(by wr_omega) = nbrs.getD j 0 := by
      rw [← List.getD_eq_getElem _ 0, hidx_eq]
      exact targets_getD (n := n₀) (G := incNbrList a.F₀_simp) hv_lt hj_lt
    wr_set u0 := nbrs.getD j 0
    have hu0_mem : u0 ∈ nbrs := by rw [show u0 = nbrs[j]'hj_lt from List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    have hu0_lt : u0 < n₀ := hnbr_lt u0 hu0_mem
    have hu0_ne : u0 ≠ a.v := fun h => hnbr_ne (h ▸ hu0_mem)
    have hu0_fresh : ∀ i < j, nbrs.getD i 0 ≠ u0 := fun i hi heq => by
      have hi_lt : i < nbrs.length := by wr_omega
      rw [List.getD_eq_getElem _ _ hi_lt, show u0 = nbrs[j]'hj_lt from List.getD_eq_getElem _ _ hj_lt] at heq
      have : (⟨i, hi_lt⟩ : Fin nbrs.length) = ⟨j, hj_lt⟩ := (List.nodup_iff_injective_getElem.mp hnbr_nd) heq
      have hji : i = j := congrArg Fin.val this; wr_omega
    obtain ⟨hnj, hcolj, hlenj, hhyj, hedj, hopsj⟩ :=
      expLoopModel_spec a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs hI.s_n hhy_len hv_lt hnbr_lt hnbr_ne hnbr_nd j (by wr_omega)
    obtain ⟨_, _, _, _, _, hopsj1⟩ :=
      expLoopModel_spec a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs hI.s_n hhy_len hv_lt hnbr_lt hnbr_ne hnbr_nd (j + 1) (by wr_omega)
    obtain ⟨_, _, _, _, _, hopsFin⟩ :=
      expLoopModel_spec a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs hI.s_n hhy_len hv_lt hnbr_lt hnbr_ne hnbr_nd nbrs.length le_rfl
    have hops_le : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (j + 1)).2.2 ≤ rFin.2.2 := by
      rw [hopsj1, show rFin.2.2 = _ from hopsFin]
      have : nbrs.take (j + 1) <+: nbrs := List.take_prefix _ _
      obtain ⟨tl, htl⟩ := this
      rw [List.take_length]
      have hle_f : ∀ p : ℕ → Bool, (List.filter p (nbrs.take (j + 1))).length ≤ (List.filter p nbrs).length := fun p => by
        conv_rhs => rw [← htl]
        rw [List.filter_append, List.length_append]; wr_omega
      have h1 := hle_f (fun u => decide (a.exposed.getD u 0 ≠ 0))
      have h2 := hle_f (fun u => decide (a.exposed.getD u 0 ≠ 0 ∧ a.hasY.getD u 0 ≠ 0 ∧ a.lastPos.getD u 0 = a.t))
      wr_omega
    have htw_j : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).1.HasTreewidthAtMost (k_miss + 1) :=
      htw_star _ hnj fun ed hed => by
        rcases (hedj ed).mp hed with ⟨hes, _⟩ | ⟨_, _, _, rfl⟩
        · exact Or.inl hes
        · exact Or.inr (Sym2.mem_mk_right _ a.v)
    sep_step
    have hu_eq : u = u0 := by rw [hu, hget_nb]
    have hu_ex_lt : u < a.exposed.length := by rw [hu_eq, hex_len]; exact hu0_lt
    sep_step
    sep_step
    · -- `eu ≠ 0`: `skip; z := pAdd(b, u, v); ...`
      have heu_ne : a.exposed.getD u0 0 ≠ 0 := by
        rw [← hu_eq, List.getD_eq_getElem _ _ hu_ex_lt, ← heu]; exact hcond
      have hru_hy : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.getD u0 0 =
          a.hasY.getD u0 0 := by
        rw [hhyj u0 hu0_lt, ite_eq_right]
        rintro ⟨i, hi, hiu, _⟩; exact hu0_fresh i hi hiu
      have hu0_sn : u0 < (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).1.n := by wr_omega
      have hv_sn : a.v < (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).1.n := by wr_omega
      wr_set s1 := (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).1.addEdge hu0_sn hv_sn hu0_ne
      have hs1_eq : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).1.addEdgeOrSame u0 a.v = s1 :=
        Dyn.ColoredGraph.addEdgeOrSame_eq _ hu0_sn hv_sn hu0_ne
      have hnot_ed : s(u0, a.v) ∉ (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).1.edges := by
        rw [hedj]
        rintro (⟨hes, _⟩ | ⟨i, hi, _, heq⟩)
        · exact hs_no_v _ hes (Sym2.mem_mk_right u0 a.v)
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu0_fresh i hi h1.symm
          · exact hu0_ne h1
      have hs1_n : s1.n = n₀ + 1 := by simp [s1, ColoredGraph.addEdge, hnj]
      have hs1_tw : s1.HasTreewidthAtMost (k_miss + 1) :=
        htw_star s1 hs1_n fun ed hed => by
          simp only [s1, ColoredGraph.addEdge, Finset.mem_insert] at hed
          rcases hed with rfl | hed'
          · exact Or.inr (Sym2.mem_mk_right u0 a.v)
          · rcases (hedj ed).mp hed' with ⟨hes, _⟩ | ⟨_, _, _, rfl⟩
            · exact Or.inl hes
            · exact Or.inr (Sym2.mem_mk_right _ a.v)
      have hrem_pos1 : 0 < a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 := by
        have hinc : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 1 ≤
            (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (j + 1)).2.2 := by
          have : expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (j + 1) =
              if (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.getD u0 0 ≠ 0 ∧
                  a.lastPos.getD u0 0 = a.t
              then (s1.delEdge u0 n₀, (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.set u0 0,
                    (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 2)
              else (s1, (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1,
                    (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 1) := by
            change (if a.exposed.getD u0 0 ≠ 0 then
                let s1' := (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).1.addEdgeOrSame u0 a.v
                if (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.getD u0 0 ≠ 0 ∧
                    a.lastPos.getD u0 0 = a.t
                then (s1'.delEdge u0 n₀, (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.set u0 0,
                      (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 2)
                else (s1', (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1,
                      (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 1)
              else expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j) = _
            rw [ite_eq_left heu_ne, hs1_eq]
          rw [this]; split_ifs <;> dsimp only <;> wr_omega
        wr_omega
      sep_step; sep_step; sep_step
      sep_step from (⟨a.hp, a.cap, a.handle, (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).1,
        a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2,
        u0, a.v, hu0_sn, hv_sn, hu0_ne⟩ : DynAddArg 1)
      have hu_hy_lt : u < (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.length := by
        rw [hu_eq, hlenj]; exact hu0_lt
      sep_step; sep_step
      -- Now at `if hyu`!
      sep_step
      · -- `hyu ≠ 0`
        have hhyu_ne : a.hasY.getD u0 0 ≠ 0 := by
          rw [← hru_hy, ← hu_eq, List.getD_eq_getElem _ _ hu_hy_lt, ← hhyu]; exact hcond_1
        have hu_lp_lt : u < a.lastPos.length := by rw [hu_eq, hlp_len]; exact hu0_lt
        sep_step; sep_step
        sep_step
        · -- `lpu == t` -> `mem[hasY + u] := 0; z := pDel(b, u, n0)`
          have hlpu_eq : a.lastPos.getD u0 0 = a.t := by
            rw [← hu_eq, List.getD_eq_getElem _ _ hu_lp_lt, ← hlpu]; exact hcond_2
          have hstep_r : expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (j + 1) =
              (s1.delEdge u0 n₀,
               (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.set u0 0,
               (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 2) := by
            change (if a.exposed.getD u0 0 ≠ 0 then
                let s1' := (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).1.addEdgeOrSame u0 a.v
                if (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.getD u0 0 ≠ 0 ∧
                    a.lastPos.getD u0 0 = a.t
                then (s1'.delEdge u0 n₀, (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.set u0 0,
                      (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 2)
                else (s1', (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1,
                      (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 1)
              else expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j) = _
            rw [ite_eq_left heu_ne, hs1_eq, hru_hy, ite_eq_left ⟨hhyu_ne, hlpu_eq⟩]
          have hops_inc2 : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 =
              (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 2 := by
            rw [hj1]; simp only [hstep_r]
          have hops_le' : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 ≤ rFin.2.2 := by
            rw [hj1]; exact hops_le
          have hed_hub : s(u0, n₀) ∈ s1.edges := by
            simp only [s1, ColoredGraph.addEdge, Finset.mem_insert]
            right; rw [hedj]; left
            have hhy1 : a.hasY.getD u0 0 = 1 := (hI.hasY_bin u0 hu0_lt).resolve_left hhyu_ne
            refine ⟨(hI.mem_edges_iff_hub hS hSh_n hSh_adj hO hu0_lt).mpr hhy1, fun i hi _ _ _ heq => ?_⟩
            have hni_lt : nbrs.getD i 0 < n₀ := hnbr_lt _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hu0_fresh i hi h1.symm
            · wr_omega
          have hu0_s1 : u0 < s1.n := by wr_omega
          have hn0_s1 : n₀ < s1.n := by wr_omega
          have hrem_pos2 : 0 < a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 - 1 := by
            wr_omega
          have hcr_step : (rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + o2) *
              dynAmortizedCost c₀ (n₀ + 1) =
              (rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 + o2) *
                dynAmortizedCost c₀ (n₀ + 1) + 2 * dynAmortizedCost c₀ (n₀ + 1) := by
            rw [show rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + o2 =
              (rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 + o2) + 2 by
                wr_omega, Nat.add_mul]
          have hcr_stepZ : (((rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + o2 : ℕ) : ℤ) *
              (dynAmortizedCost c₀ (n₀ + 1) : ℤ)) =
              (((rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 + o2 : ℕ) : ℤ) *
                (dynAmortizedCost c₀ (n₀ + 1) : ℤ)) + 2 * (dynAmortizedCost c₀ (n₀ + 1) : ℤ) := by
            exact_mod_cast hcr_step
          sep_step; sep_step
          sep_step from (⟨a.hp, a.cap, a.handle, s1,
            a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 - 1,
            u0, n₀⟩ : DynDelArg 1)
          have hrep_eq : Rep a.hp a.cap a.handle (s1.delEdge u0 n₀)
              (a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 - 1 - 1) =
              Rep a.hp a.cap a.handle (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).1
                (a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2) := by
            rw [hj1, hstep_r]; rfl
          have hhy_eq : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.set u 0 =
              (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.1 := by
            rw [hu_eq, hj1, hstep_r]
          rw [hrep_eq, hhy_eq]
          sep_step
          rw [hnj, hs1_n]; wr_omega
        · -- `lpu ≠ t` -> skip
          have hlpu_ne : a.lastPos.getD u0 0 ≠ a.t := by
            rw [← hu_eq, List.getD_eq_getElem _ _ hu_lp_lt, ← hlpu]; exact hcond_2
          have hstep_r : expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (j + 1) =
              (s1, (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1,
               (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 1) := by
            change (if a.exposed.getD u0 0 ≠ 0 then
                let s1' := (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).1.addEdgeOrSame u0 a.v
                if (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.getD u0 0 ≠ 0 ∧
                    a.lastPos.getD u0 0 = a.t
                then (s1'.delEdge u0 n₀, (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.set u0 0,
                      (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 2)
                else (s1', (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1,
                      (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 1)
              else expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j) = _
            rw [ite_eq_left heu_ne, hs1_eq, hru_hy, ite_eq_right (fun h => hlpu_ne h.2)]
          have hops_inc1 : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 =
              (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 1 := by
            rw [hj1]; simp only [hstep_r]
          have hops_le' : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 ≤ rFin.2.2 := by
            rw [hj1]; exact hops_le
          have hcr_step : (rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + o2) *
              dynAmortizedCost c₀ (n₀ + 1) =
              (rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 + o2) *
                dynAmortizedCost c₀ (n₀ + 1) + dynAmortizedCost c₀ (n₀ + 1) := by
            rw [show rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + o2 =
              (rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 + o2) + 1 by
                wr_omega, Nat.succ_mul]
          have hcr_stepZ : (((rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + o2 : ℕ) : ℤ) *
              (dynAmortizedCost c₀ (n₀ + 1) : ℤ)) =
              (((rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 + o2 : ℕ) : ℤ) *
                (dynAmortizedCost c₀ (n₀ + 1) : ℤ)) + (dynAmortizedCost c₀ (n₀ + 1) : ℤ) := by
            exact_mod_cast hcr_step
          sep_step
          have hrep_eq : Rep a.hp a.cap a.handle s1
              (a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 - 1) =
              Rep a.hp a.cap a.handle (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).1
                (a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2) := by
            rw [hj1, hstep_r]; rfl
          have hhy_eq : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1 =
              (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.1 := by
            rw [hj1, hstep_r]
          rw [hrep_eq, hhy_eq]
          sep_step
          rw [hnj]; wr_omega
      · -- `hyu = 0` -> skip
        have hhyu_z : a.hasY.getD u0 0 = 0 := by
          rw [← hru_hy, ← hu_eq, List.getD_eq_getElem _ _ hu_hy_lt, ← hhyu]; exact hcond_1
        have hstep_r : expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (j + 1) =
            (s1, (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1,
             (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 1) := by
          change (if a.exposed.getD u0 0 ≠ 0 then
              let s1' := (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).1.addEdgeOrSame u0 a.v
              if (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.getD u0 0 ≠ 0 ∧
                  a.lastPos.getD u0 0 = a.t
              then (s1'.delEdge u0 n₀, (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1.set u0 0,
                    (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 2)
              else (s1', (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1,
                    (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 1)
            else expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j) = _
          rw [ite_eq_left heu_ne, hs1_eq, hru_hy, ite_eq_right (fun h => h.1 hhyu_z)]
        have hops_inc1 : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 =
            (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + 1 := by
          rw [hj1]; simp only [hstep_r]
        have hops_le' : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 ≤ rFin.2.2 := by
          rw [hj1]; exact hops_le
        have hcr_step : (rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + o2) *
            dynAmortizedCost c₀ (n₀ + 1) =
            (rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 + o2) *
              dynAmortizedCost c₀ (n₀ + 1) + dynAmortizedCost c₀ (n₀ + 1) := by
          rw [show rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + o2 =
            (rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 + o2) + 1 by
              wr_omega, Nat.succ_mul]
        have hcr_stepZ : (((rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 + o2 : ℕ) : ℤ) *
            (dynAmortizedCost c₀ (n₀ + 1) : ℤ)) =
            (((rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 + o2 : ℕ) : ℤ) *
              (dynAmortizedCost c₀ (n₀ + 1) : ℤ)) + (dynAmortizedCost c₀ (n₀ + 1) : ℤ) := by
          exact_mod_cast hcr_step
        sep_step
        have hrep_eq : Rep a.hp a.cap a.handle s1
            (a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 - 1) =
            Rep a.hp a.cap a.handle (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).1
              (a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2) := by
          rw [hj1, hstep_r]; rfl
        have hhy_eq : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1 =
            (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.1 := by
          rw [hj1, hstep_r]
        rw [hrep_eq, hhy_eq]
        sep_step
        rw [hnj]; wr_omega
    · -- `eu = 0` -> skip
      have heu_z : a.exposed.getD u0 0 = 0 := by
        rw [← hu_eq, List.getD_eq_getElem _ _ hu_ex_lt, ← heu]; exact hcond
      have hstep_r : expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (j + 1) =
          expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j := by
        change (if a.exposed.getD u0 0 ≠ 0 then _ else _) = _
        rw [ite_eq_right (not_not.mpr heu_z)]
      have hj1_ops : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2 =
          (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2 := by
        rw [hj1, hstep_r]
      sep_step
      have hrep_eq : Rep a.hp a.cap a.handle (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).1
          (a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.2) =
          Rep a.hp a.cap a.handle (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).1
            (a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.2) := by
        rw [hj1, hstep_r]
      have hhy_eq : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs j).2.1 =
          (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (idx + 1 - lo0)).2.1 := by
        rw [hj1, hstep_r]
      rw [hrep_eq, hhy_eq]
      sep_step
      rw [hj1_ops]; wr_omega
  · -- Loop exit (`idx = hi0`, so `hi0 - lo0 = nbrs.length`)
    have hsub_len : hi0 - lo0 = nbrs.length := by wr_omega
    obtain ⟨hr_n, _, hr_len, _, hr_ed, _⟩ :=
      expLoopModel_spec a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs hI.s_n hhy_len hv_lt hnbr_lt hnbr_ne hnbr_nd nbrs.length le_rfl
    have hrep_fin : Rep a.hp a.cap a.handle (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (hi0 - lo0)).1
        (a.remOps - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (hi0 - lo0)).2.2) =
        Rep a.hp a.cap a.handle rFin.1 (a.remOps - rFin.2.2) := by
      rw [hsub_len]
    have hhy_fin : (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (hi0 - lo0)).2.1 = rFin.2.1 := by
      rw [hsub_len]
    have hcr_fin : rFin.2.2 - (expLoopModel a.s a.v a.t n₀ a.exposed a.hasY a.lastPos nbrs (hi0 - lo0)).2.2 = 0 := by
      rw [hsub_len]; exact Nat.sub_self _
    rw [hrep_fin, hhy_fin, hcr_fin]
    sep_apply adj_eq a.oS a.nbS n₀ (incNbrList a.F₀_simp)
    have hv_lp_lt : a.v < a.lastPos.length := by rw [hlp_len]; exact hv_lt
    have hv_rhy : a.v < rFin.2.1.length := by rw [show rFin.2.1.length = n₀ from hr_len]; exact hv_lt
    sep_step
    have hlpv_eq : lpv = a.lastPos.getD a.v 0 := by rw [hlpv, ← List.getD_eq_getElem _ 0]
    sep_step
    · -- `t < lpv` -> `mem[hasY + v] := 1; z := pAdd(b, v, n0); mem[exposed + v] := 1; return 0`
      have htlp : a.t < a.lastPos.getD a.v 0 := by rw [← hlpv_eq]; exact hcond
      have ho2_eq : o2 = 1 := ite_eq_left htlp
      have hv_sn : a.v < rFin.1.n := by rw [show rFin.1.n = n₀ + 1 from hr_n]; wr_omega
      have hn0_sn : n₀ < rFin.1.n := by rw [show rFin.1.n = n₀ + 1 from hr_n]; wr_omega
      have hvn0_ne : a.v ≠ n₀ := by wr_omega
      have hadd_v_eq : rFin.1.addEdgeOrSame a.v n₀ = rFin.1.addEdge hv_sn hn0_sn hvn0_ne :=
        Dyn.ColoredGraph.addEdgeOrSame_eq rFin.1 hv_sn hn0_sn hvn0_ne
      have hr_tw : rFin.1.HasTreewidthAtMost (k_miss + 1) :=
        htw_star rFin.1 hr_n fun ed hed => by
          rcases (hr_ed ed).mp hed with ⟨hes, _⟩ | ⟨_, _, _, rfl⟩
          · exact Or.inl hes
          · exact Or.inr (Sym2.mem_mk_right _ a.v)
      have hout_tw : (rFin.1.addEdge hv_sn hn0_sn hvn0_ne).HasTreewidthAtMost (k_miss + 1) :=
        htw_star _ (by simp [ColoredGraph.addEdge, show rFin.1.n = n₀ + 1 from hr_n]) fun ed hed => by
          simp only [ColoredGraph.addEdge, Finset.mem_insert] at hed
          rcases hed with rfl | hed'
          · exact Or.inr (Sym2.mem_mk_left a.v n₀)
          · rcases (hr_ed ed).mp hed' with ⟨hes, _⟩ | ⟨_, _, _, rfl⟩
            · exact Or.inl hes
            · exact Or.inr (Sym2.mem_mk_right _ a.v)
      have hnot_vn0 : s(a.v, n₀) ∉ rFin.1.edges := by
        rw [hr_ed]
        rintro (⟨hes, _⟩ | ⟨i, hi, _, heq⟩)
        · exact hs_no_v _ hes (Sym2.mem_mk_left a.v n₀)
        · have hni_mem : nbrs.getD i 0 ∈ nbrs := by
            rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
          have := hnbr_lt _ hni_mem
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
      have hrem_pos : 0 < a.remOps - rFin.2.2 := by wr_omega
      have hcr_one : (0 + o2) * dynAmortizedCost c₀ (n₀ + 1) = dynAmortizedCost c₀ (n₀ + 1) := by
        rw [ho2_eq]; simp
      sep_step; sep_step
      sep_step from (⟨a.hp, a.cap, a.handle, rFin.1, a.remOps - rFin.2.2, a.v, n₀,
        hv_sn, hn0_sn, hvn0_ne⟩ : DynAddArg 1)
      have hrep_out : Rep a.hp a.cap a.handle (rFin.1.addEdge hv_sn hn0_sn hvn0_ne) (a.remOps - rFin.2.2 - 1) =
          Rep a.hp a.cap a.handle out.1 (a.remOps - out.2.2.2) := by
        have hs_out : out.1 = rFin.1.addEdge hv_sn hn0_sn hvn0_ne := by
          change (if a.t < a.lastPos.getD a.v 0 then rFin.1.addEdgeOrSame a.v n₀ else rFin.1) = _
          rw [ite_eq_left htlp, hadd_v_eq]
        rw [hs_out]; congr 1; wr_omega
      have hhy_out : rFin.2.1.set a.v 1 = out.2.2.1 := by
        change _ = if a.t < a.lastPos.getD a.v 0 then rFin.2.1.set a.v 1 else rFin.2.1
        rw [ite_eq_left htlp]
      rw [hrep_out, hhy_out]
      sep_step
      sep_run
      rw [show rFin.1.n = n₀ + 1 from hr_n, ho2_eq]; wr_omega
    · -- `¬ t < lpv` -> `mem[exposed + v] := 1; return 0`
      have htlp : ¬ a.t < a.lastPos.getD a.v 0 := by wr_omega
      have ho2_eq : o2 = 0 := ite_eq_right htlp
      sep_step
      have hrep_out : Rep a.hp a.cap a.handle rFin.1 (a.remOps - rFin.2.2) =
          Rep a.hp a.cap a.handle out.1 (a.remOps - out.2.2.2) := by
        have hs_out : out.1 = rFin.1 := by
          change (if a.t < a.lastPos.getD a.v 0 then rFin.1.addEdgeOrSame a.v n₀ else rFin.1) = rFin.1
          rw [ite_eq_right htlp]
        rw [hs_out]; congr 1; wr_omega
      have hhy_out : Assn.list a.hasYA rFin.2.1 = Assn.list a.hasYA out.2.2.1 := by
        congr 1
        change _ = if a.t < a.lastPos.getD a.v 0 then rFin.2.1.set a.v 1 else rFin.2.1
        rw [ite_eq_right htlp]
      rw [hrep_out, hhy_out, ho2_eq]
      sep_step
      sep_run
  · have hsub : hi0 - lo0 = nbrs.length := by wr_omega
    rw [hcr0, hout_ops_split, Nat.sub_zero, hsub]
    push_cast
    rw [show (hi0 : ℤ) - (lo0 : ℤ) = (nbrs.length : ℤ) by wr_omega]
    wr_linarith

/-! ## Top-level `clearingSweep` specification, proof, and module -/

@[expose] public section

/-- Maximum number of dynamic MSO₂ operations issued during `clearingSweep` (initial `flipColor`
plus all queries, deletions, and exposures). -/
def sweepMaxOps (n₀ mS : ℕ) : ℕ :=
  2 * mS + 4 * n₀ + 2

/-- Scratch space (in words) required by `clearingSweep` starting at `h`:
`n₀` words for `alive`, `n₀` for `exposed`, `n₀` for `hasY`, `1` word for the dynamic handle,
plus the dynamic MSO₂ workspace. -/
noncomputable def clearingSweepSpace (c₀ n₀ mS : ℕ) : ℕ :=
  3 * n₀ + 1 + dynTotalSpace c₀ (n₀ + 1) (sweepMaxOps n₀ mS)

/-- Total credit budget (time bound) for `clearingSweep`. -/
noncomputable def clearingSweepCost (c₀ n₀ mS : ℕ) : ℕ :=
  c₀ * (n₀ + 2) +
  (2 * mS + 4 * n₀ + 2) * (dynAmortizedCost c₀ (n₀ + 1) + c₀ + 260) +
  420 * mS + 80 * n₀ + 200

/-- Named argument bundle for `clearingSweep`. -/
structure SweepArg where
  J : Graph
  Ω : List ℕ
  d : ℕ
  b : ℕ
  F₀_simp : Graph
  ord : List ℕ
  pos : List ℕ
  lastPos : List ℕ
  oS : ℕ
  nbS : ℕ
  ordA : ℕ
  lastPosA : ℕ
  phiAddr : ℕ
  h : ℕ
  r : ℕ

/-- Specification of `clearingSweep` (Theorem 9.1 clearing loop):
starting from the simple shadow `F₀_simp` of `rimAugGraph J Ω`, reverse-BFS order
`(ord, pos, lastPos)`, and the encoded dynamic formula `squareGridDynFormula (rimParam d b)` at
`phiAddr`, produces the `0`/`1` array `alive[0 .. n₀ - 1]` at `h` representing a residual vertex
set `V_F = aliveFinset alive n₀` reached by a clearing sequence such that `outerHub J ∈ V_F` and
every simple shadow of `residualGraph (rimAugGraph J Ω) V_F` has treewidth at most `k_miss + 1`,
returning the bump-allocator end pointer `v ≤ a.h + clearingSweepSpace ...` leaving `Assn.free v a.r`
intact. -/
noncomputable def clearingSweepSpec (w d b c₀ : ℕ) : Spec SweepArg where
  pre := fun a args =>
    let p := rimParam d b
    let k_miss := planarForcingBound ((2 * p * (hParam p + 2)) ^ 2)
    let φ := squareGridDynFormula p
    let n₀ := a.F₀_simp.n
    ⌜a.d = d ∧ a.b = b ∧
      RimHypotheses a.J a.Ω d b ∧
      a.F₀_simp.IsSimple ∧
      a.F₀_simp.n = (rimAugGraph a.J a.Ω).n ∧
      a.F₀_simp.adj = (rimAugGraph a.J a.Ω).adj ∧
      RevDistOrder a.F₀_simp (outerHub a.J) a.ord a.pos a.lastPos ∧
      args = [a.oS, a.nbS, a.ordA, a.lastPosA, n₀, k_miss + 1, a.phiAddr, φ.encode.length, a.h] ∧
      a.oS + n₀ + 1 < 2 ^ w ∧
      a.nbS + 2 * a.F₀_simp.m < 2 ^ w ∧
      a.ordA + n₀ < 2 ^ w ∧
      a.lastPosA + n₀ < 2 ^ w ∧
      a.phiAddr + φ.encode.length < 2 ^ w ∧
      a.h + clearingSweepSpace c₀ n₀ a.F₀_simp.m + a.r < 2 ^ w ∧
      k_miss + 1 < 2 ^ w ∧
      2 * a.F₀_simp.m + 1 < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.adj a.oS a.nbS n₀ (incNbrList a.F₀_simp) *
    Assn.list a.ordA a.ord *
    Assn.list a.lastPosA a.lastPos *
    Assn.list a.phiAddr φ.encode *
    Assn.free a.h (clearingSweepSpace c₀ n₀ a.F₀_simp.m + a.r) *
    $ (clearingSweepCost c₀ n₀ a.F₀_simp.m : ℤ)
  post := fun a args v =>
    let p := rimParam d b
    let k_miss := planarForcingBound ((2 * p * (hParam p + 2)) ^ 2)
    let φ := squareGridDynFormula p
    let n₀ := a.F₀_simp.n
    ⨆ (alive : List ℕ),
      ⌜args = [a.oS, a.nbS, a.ordA, a.lastPosA, n₀, k_miss + 1, a.phiAddr, φ.encode.length, a.h] ∧
        a.h + n₀ ≤ v ∧ v ≤ a.h + clearingSweepSpace c₀ n₀ a.F₀_simp.m ∧
        alive.length = n₀ ∧
        (∀ x < n₀, alive.getD x 0 = 0 ∨ alive.getD x 0 = 1) ∧
        (∃ xs : List ℕ, IsClearingSequence a.J a.Ω d b xs (aliveFinset alive n₀)) ∧
        outerHub a.J ∈ aliveFinset alive n₀ ∧
        (∀ F_simp : Graph, F_simp.n = (rimAugGraph a.J a.Ω).n → F_simp.IsValid →
          F_simp.adj = (residualGraph (rimAugGraph a.J a.Ω) (aliveFinset alive n₀)).adj →
          ∃ D : TreeDecomp, D.IsTreeDecomposition F_simp ∧ D.WidthAtMost (k_miss + 1))⌝ *
      Assn.adj a.oS a.nbS n₀ (incNbrList a.F₀_simp) *
      Assn.list a.ordA a.ord *
      Assn.list a.lastPosA a.lastPos *
      Assn.list a.phiAddr φ.encode *
      Assn.list a.h alive *
      Assn.block (a.h + n₀) (v - (a.h + n₀)) *
      Assn.free v a.r

end

private lemma replicate_set_prefix (n₀ idx : ℕ) (hidx : idx < n₀) :
    (List.replicate idx 1 ++ List.replicate (n₀ - idx) 0).set idx 1 =
      List.replicate (idx + 1) 1 ++ List.replicate (n₀ - (idx + 1)) 0 := by
  have hsub : n₀ - idx = (n₀ - (idx + 1)) + 1 := by wr_omega
  rw [hsub, List.replicate_succ, List.set_append]
  simp [List.replicate_succ']

private lemma se_replace_last {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {A B : Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hAB : A ≤ B * Assn.gc) (h : SE w p names l c (Hs ++ [B]) s Q) :
    SE w p names l c (Hs ++ [A]) s Q := by
  unfold SE at h ⊢
  refine Tri.conseq h (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)
  simp only [List.prod_append, List.prod_singleton]
  calc ⌜ρ = argRegs l⌝ * $ c * (Hs.prod * A)
      ≤ ⌜ρ = argRegs l⌝ * $ c * (Hs.prod * (B * Assn.gc)) :=
        Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl hAB)
    _ = ⌜ρ = argRegs l⌝ * $ c * (Hs.prod * B) * Assn.gc := by ac_rfl

private lemma block_merge_four {a n₀ dynEnd : ℕ} (h : a + n₀ + n₀ + 1 ≤ dynEnd) :
    Assn.block a n₀ * Assn.block (a + n₀) n₀ *
      Assn.block (a + n₀ + n₀) 1 * Assn.block (a + n₀ + n₀ + 1) (dynEnd - (a + n₀ + n₀ + 1)) ≤
      Assn.block a (dynEnd - a) := by
  have h1 := Assn.block_add a n₀ n₀
  have h2 := Assn.block_add a (n₀ + n₀) 1
  have h3 := Assn.block_add a (n₀ + n₀ + 1) (dynEnd - (a + n₀ + n₀ + 1))
  rw [show a + (n₀ + n₀) = a + n₀ + n₀ by wr_omega] at h2
  rw [show a + (n₀ + n₀ + 1) = a + n₀ + n₀ + 1 by wr_omega] at h3
  rw [show dynEnd - a = n₀ + n₀ + 1 + (dynEnd - (a + n₀ + n₀ + 1)) by wr_omega, h3, h2, h1]

set_option maxHeartbeats 1600000 in
/-- Verification of `clearingSweep` (Theorem 9.1 clearing loop), parameterized
by the dynamic MSO₂ operations. -/
theorem clearingSweep_meets {w d b c₀ : ℕ}
    {Rep : ℕ → ℕ → ℕ → ColoredGraph 1 → ℕ → Assn}
    (hRep_block : ∀ hp cap b s rem, Rep hp cap b s rem ≤ Assn.block hp cap * Assn.gc)
    {P : Program} {f pInit pFlip pQuery pDelStep pExpStep : ℕ}
    (hp : P.procs[f]? = some (clearingSweep pInit pFlip pQuery pDelStep pExpStep))
    (hInit : Meets w P pInit (dynInitSpec w
      (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1) 1
      (squareGridDynFormula (rimParam d b)) c₀ Rep))
    (hFlip : Meets w P pFlip (dynFlipColorSpec
      (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1) 1 c₀ Rep))
    (hQuery : Meets w P pQuery (dynQuerySpec
      (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1) 1
      (squareGridDynFormula (rimParam d b)) c₀ Rep))
    (hDelStep : Meets w P pDelStep (sweepDeleteSpec w
      (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2)) c₀ Rep))
    (hExpStep : Meets w P pExpStep (sweepExposeSpec w
      (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2)) c₀ Rep)) :
    Meets w P f (clearingSweepSpec w d b c₀) := by
  sep_enter a with hd_eq hb_eq hH hSh_s hSh_n hSh_adj hO hoF hnbF hordF hlpF hphiF hhF hkF hmF hw1
  wr_set p := rimParam d b
  wr_set k_miss := planarForcingBound ((2 * p * (hParam p + 2)) ^ 2)
  wr_set φ := squareGridDynFormula p
  wr_set n₀ := a.F₀_simp.n
  wr_set maxOps := sweepMaxOps n₀ a.F₀_simp.m
  wr_set dynCap := dynTotalSpace c₀ (n₀ + 1) maxOps
  wr_set dac := dynAmortizedCost c₀ (n₀ + 1)
  have hS : (Society.mk a.J a.Ω).IsValid := hH.1
  have hn0_pos : 0 < n₀ := by rw [hSh_n, rimAugGraph_n]; wr_omega
  have hsp_eq : clearingSweepSpace c₀ n₀ a.F₀_simp.m + a.r = n₀ + (n₀ + (n₀ + (1 + dynCap + a.r))) := by
    unfold clearingSweepSpace dynCap maxOps; wr_omega
  rw [hsp_eq]
  sep_apply Assn.free_add' a.h n₀ (n₀ + (n₀ + (1 + dynCap + a.r)))
  sep_apply Assn.free_add' (a.h + n₀) n₀ (n₀ + (1 + dynCap + a.r))
  sep_apply Assn.free_add' (a.h + n₀ + n₀) n₀ (1 + dynCap + a.r)
  -- Convert `Assn.free a.h n₀` into `Assn.list a.h (List.replicate 0 1 ++ List.replicate (n₀ - 0) 0)`.
  have hfree_al : Assn.free a.h n₀ = Assn.list a.h (List.replicate 0 1 ++ List.replicate (n₀ - 0) 0) := by
    simp [Assn.free]
  have hfree_ex : Assn.free (a.h + n₀) n₀ = Assn.list (a.h + n₀) (List.replicate n₀ 0) := rfl
  have hfree_hy : Assn.free (a.h + n₀ + n₀) n₀ = Assn.list (a.h + n₀ + n₀) (List.replicate n₀ 0) := rfl
  rw [hfree_al, hfree_ex, hfree_hy]
  -- 1. `for i in 0 .. n0 { mem[h + i] := 1 }`
  have hcost_ge30 : 30 * n₀ + 40 ≤ clearingSweepCost c₀ n₀ a.F₀_simp.m := by
    unfold clearingSweepCost; wr_omega
  sep_for (fun i =>
    (⟨[a.oS, a.nbS, a.ordA, a.lastPosA, n₀, k_miss + 1, a.phiAddr, φ.encode.length, a.h,
       i, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      i ≤ n₀,
      clearingSweepCost c₀ n₀ a.F₀_simp.m - 30 * n₀ - 40 + 15 * (n₀ - i),
      [Assn.adj a.oS a.nbS n₀ (incNbrList a.F₀_simp),
       Assn.list a.ordA a.ord, Assn.list a.lastPosA a.lastPos, Assn.list a.phiAddr φ.encode,
       Assn.list a.h (List.replicate i 1 ++ List.replicate (n₀ - i) 0),
       Assn.list (a.h + n₀) (List.replicate n₀ 0),
       Assn.list (a.h + n₀ + n₀) (List.replicate n₀ 0),
       Assn.free (a.h + n₀ + n₀ + n₀) (1 + dynCap + a.r)]⟩ : SInv))
  · have hlen_al : (List.replicate i 1 ++ List.replicate (n₀ - i) 0).length = n₀ := by
      simp; wr_omega
    sep_step
    rw [replicate_set_prefix n₀ i hhi]
  · have hal_fin : List.replicate n₀ 1 ++ List.replicate (n₀ - n₀) 0 = List.replicate n₀ 1 := by simp
    rw [hal_fin]
    -- 2. `exposed := h + n0; hasY := exposed + n0; dynHp := hasY + n0`
    sep_step; sep_step; sep_step
    subst dynHp; subst exposed
    -- 3. Compute `maxOps = 2 * mS + 4 * n₀ + 2` from `mem[oS + n₀] = 2 * mS`, then call `pInit`
    have hmaxOps_def : maxOps = 2 * a.F₀_simp.m + 4 * n₀ + 2 := rfl
    have hmaxOps_le_dyn : maxOps ≤ dynCap := by
      dsimp only [dynCap]; unfold dynTotalSpace
      have : 1 ≤ dynAmortizedCost c₀ (n₀ + 1) + c₀ + 1 := by wr_omega
      wr_nlinarith
    have hdyn_fit : a.h + n₀ + n₀ + n₀ + (1 + dynCap) + a.r < 2 ^ w := by
      have : clearingSweepSpace c₀ n₀ a.F₀_simp.m + a.r = n₀ + (n₀ + (n₀ + (1 + dynCap + a.r))) := hsp_eq
      wr_omega
    have hmaxOps_lt : maxOps < 2 ^ w := by wr_omega
    have htot_eq : start (incNbrList a.F₀_simp) n₀ = 2 * a.F₀_simp.m := by
      simpa [n₀, Nat.two_mul] using start_incNbrList_eq hSh_s.1
    sep_apply (adj_eq a.oS a.nbS n₀ (incNbrList a.F₀_simp)).symm
    have hoffs_len : (offsets n₀ (incNbrList a.F₀_simp)).length = n₀ + 1 := length_offsets ..
    have hO_end : (offsets n₀ (incNbrList a.F₀_simp))[n₀]'(by wr_omega) = 2 * a.F₀_simp.m := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), htot_eq]
    sep_step -- twoM := mem[oS + n0]
    rw [hO_end] at htwoM; subst htwoM
    sep_apply (adj_eq a.oS a.nbS n₀ (incNbrList a.F₀_simp))
    sep_step -- mOps := twoM + 4 * n0 + 2
    rw [show 2 * a.F₀_simp.m + 4 * n₀ + 2 = maxOps from hmaxOps_def.symm] at hmOps; subst hmOps
    sep_step from (n₀ + 1, maxOps, a.r)
    sep_step
    wr_set dynUsed := dynEnd - (a.h + n₀ + n₀ + n₀ + 1)
    -- 4. `z := pFlip(b, n0, 0)`
    have hempty_tw : (ColoredGraph.empty 1 (n₀ + 1)).HasTreewidthAtMost (k_miss + 1) :=
      coloredGraph_tw_of_edges_empty _ (by simp [ColoredGraph.empty]) rfl
    have hmaxOps_pos : 0 < maxOps := by unfold maxOps sweepMaxOps; wr_omega
    have hn0_empty : n₀ < (ColoredGraph.empty 1 (n₀ + 1)).n := by simp [ColoredGraph.empty]
    sep_step from (⟨a.h + n₀ + n₀ + n₀ + 1, dynUsed, b_1, ColoredGraph.empty 1 (n₀ + 1), maxOps,
      n₀, hn0_empty, ⟨0, Nat.zero_lt_one⟩⟩ : DynFlipArg 1)
    -- 5. `t := 0; lim := n0 - 1`
    sep_step; sep_step
    wr_set s₀ := (ColoredGraph.empty 1 (n₀ + 1)).flipColor hn0_empty ⟨0, Nat.zero_lt_one⟩
    have hI0 : SweepInv a.J a.Ω d b a.F₀_simp a.ord a.pos a.lastPos k_miss 0
        (List.replicate n₀ 1) (List.replicate n₀ 0) (List.replicate n₀ 0) s₀ :=
      sweepInv_init hS hSh_n hO
    obtain ⟨hPop0, hPdeg0⟩ := sweep_init_pots (pos := a.pos) hSh_s.1
    change sweepOpPot a.F₀_simp a.pos 0 (List.replicate n₀ 1) s₀ ≤ 2 * a.F₀_simp.m + 4 * n₀ at hPop0
    change sweepDegPot a.F₀_simp a.pos 0 (List.replicate n₀ 1) = 4 * a.F₀_simp.m at hPdeg0
    have hrem0 : sweepOpPot a.F₀_simp a.pos 0 (List.replicate n₀ 1) s₀ ≤ maxOps - 1 := by
      unfold maxOps sweepMaxOps; wr_omega
    have hcr_init :
        sweepOpPot a.F₀_simp a.pos 0 (List.replicate n₀ 1) s₀ * (dac + c₀ + 260) +
        95 * sweepDegPot a.F₀_simp a.pos 0 (List.replicate n₀ 1) + 40 +
        c₀ * (n₀ + 2) + dac + 30 * n₀ + 155 ≤
        clearingSweepCost c₀ n₀ a.F₀_simp.m := by
      have hmul : sweepOpPot a.F₀_simp a.pos 0 (List.replicate n₀ 1) s₀ * (dac + c₀ + 260) ≤
          (2 * a.F₀_simp.m + 4 * n₀) * (dac + c₀ + 260) :=
        Nat.mul_le_mul_right _ hPop0
      have hmul2 : (2 * a.F₀_simp.m + 4 * n₀) * (dac + c₀ + 260) + (dac + c₀ + 260) =
          (2 * a.F₀_simp.m + 4 * n₀ + 1) * (dac + c₀ + 260) := by ring
      have hmul3 : (2 * a.F₀_simp.m + 4 * n₀ + 1) * (dac + c₀ + 260) ≤
          (2 * a.F₀_simp.m + 4 * n₀ + 2) * (dac + c₀ + 260) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      unfold clearingSweepCost
      wr_linarith
    -- 6. Main clearing loop `while t < lim`
    sep_while (fun (st : ℕ × List ℕ × List ℕ × List ℕ × ColoredGraph 1 × ℕ × ℕ × ℕ × ℕ) =>
      let t_c := st.1
      let al_c := st.2.1
      let ex_c := st.2.2.1
      let hy_c := st.2.2.2.1
      let s_c := st.2.2.2.2.1
      let rem_c := st.2.2.2.2.2.1
      let z_c := st.2.2.2.2.2.2.1
      let x_c := st.2.2.2.2.2.2.2.1
      let v_c := st.2.2.2.2.2.2.2.2
      (⟨[a.oS, a.nbS, a.ordA, a.lastPosA, n₀, k_miss + 1, a.phiAddr, φ.encode.length, a.h,
         n₀, a.h + n₀, a.h + n₀ + n₀, a.h + n₀ + n₀ + n₀, 2 * a.F₀_simp.m, maxOps, dynEnd, b_1, z_c, t_c, n₀ - 1, x_c, v_c],
        SweepInv a.J a.Ω d b a.F₀_simp a.ord a.pos a.lastPos k_miss t_c al_c ex_c hy_c s_c ∧
          sweepOpPot a.F₀_simp a.pos t_c al_c s_c ≤ rem_c,
        sweepOpPot a.F₀_simp a.pos t_c al_c s_c * (dac + c₀ + 260) +
          95 * sweepDegPot a.F₀_simp a.pos t_c al_c + 40,
        [Assn.adj a.oS a.nbS n₀ (incNbrList a.F₀_simp),
         Assn.list a.ordA a.ord, Assn.list a.lastPosA a.lastPos, Assn.list a.phiAddr φ.encode,
         Assn.list a.h al_c, Assn.list (a.h + n₀) ex_c, Assn.list (a.h + n₀ + n₀) hy_c,
         a.h + n₀ + n₀ + n₀ ↦ b_1, Assn.free dynEnd a.r,
         Rep (a.h + n₀ + n₀ + n₀ + 1) dynUsed b_1 s_c rem_c]⟩ : SInv))
      (fun st => sweepOpPot a.F₀_simp a.pos st.1 st.2.1 st.2.2.2.2.1)
      from (0, List.replicate n₀ 1, List.replicate n₀ 0, List.replicate n₀ 0, s₀, maxOps - 1, z, 0, 0)
      with ⟨t_c, al_c, ex_c, hy_c, s_c, rem_c, z_c, x_c, v_c⟩
    · -- Loop body: `t_c < n₀ - 1`
      have hI : SweepInv a.J a.Ω d b a.F₀_simp a.ord a.pos a.lastPos k_miss t_c al_c ex_c hy_c s_c := hinv_1
      have hrem_ge : sweepOpPot a.F₀_simp a.pos t_c al_c s_c ≤ rem_c := hinv_1_1
      have hPop_pos : 0 < sweepOpPot a.F₀_simp a.pos t_c al_c s_c := by
        unfold sweepOpPot; dsimp only; wr_omega
      have hrem_pos : 0 < rem_c := by wr_omega
      have hs_tw : s_c.HasTreewidthAtMost (k_miss + 1) := hI.s_tw
      -- `x := pQuery(b)`
      sep_step from (⟨a.h + n₀ + n₀ + n₀ + 1, dynUsed, b_1, s_c, rem_c⟩ : DynQueryArg 1)
      -- Setup `squareGridDynFormula_holdsOne_iff` parameters
      wr_set V_F := aliveFinset al_c n₀
      wr_set U := suffixFinset a.pos n₀ t_c
      wr_set F_res := residualGraph (rimAugGraph a.J a.Ω) V_F
      have hFres_n : F_res.n = n₀ := by simp [F_res, residualGraph, n₀, hSh_n]
      have hQn : s_c.n = (suffixQuotient F_res U).n := by
        simp [suffixQuotient, hFres_n, hI.s_n]; rfl
      have hQadj : s_c.adj = (suffixQuotient F_res U).adj := hI.s_adj
      have hQcol : s_c.color ⟨0, Nat.zero_lt_one⟩ = {F_res.n} := by
        rw [hFres_n]; exact hI.s_col
      -- Branch on `if x < n0 + 1`
      sep_step
      · -- Hit branch: `x < n₀ + 1`
        have hx_sn : x < s_c.n := by rw [hI.s_n]; exact hcond_1
        have hholds : φ.HoldsOne s_c x := h_3 hx_sn
        have hhit_ne : Nonempty (SquareGridHit p (suffixQuotient F_res U) F_res.n x) :=
          (squareGridDynFormula_holdsOne_iff p hQn hQadj hQcol hx_sn).mp hholds
        obtain ⟨hit⟩ := hhit_ne
        have hFres_val : F_res.IsValid := residualGraph_isValid (rimAugGraph_isValid hS) V_F
        obtain ⟨hx_Fn, hx_notU, w_adj, hxw⟩ := hit_mem_exposed hFres_val hit
        have hx_lt : x < n₀ := by wr_omega
        have hx_V : x ∈ V_F := by
          rw [suffixQuotient_adj_iff] at hxw
          rcases hxw with ⟨_, _, _, _, hFadj⟩ | ⟨_, _, _, u_adj, _, hFadj⟩ | ⟨_, _, _, _⟩
          · exact (residualGraph_adj_iff.mp hFadj).1
          · exact (residualGraph_adj_iff.mp hFadj).1
          · wr_omega
        have hx_pos : a.pos.getD x 0 < t_c := by
          by_contra hge
          exact hx_notU (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, by wr_omega⟩)
        have hx_exp : ex_c.getD x 0 = 1 := (hI.exposed_iff x hx_lt).mpr ⟨hx_V, hx_pos⟩
        have hclear : ∃ xs, IsClearingSequence a.J a.Ω d b xs (V_F.erase x) := by
          obtain ⟨xs, hseq⟩ := hI.clearing
          have hhit' : Nonempty (SquareGridHit (rimParam d b)
              (suffixQuotient (residualGraph (rimAugGraph a.J a.Ω) V_F) U) (rimAugGraph a.J a.Ω).n x) := by
            have hFn_eq : F_res.n = (rimAugGraph a.J a.Ω).n := by simp [F_res, residualGraph]
            exact ⟨hFn_eq ▸ hit⟩
          exact ⟨x :: xs, IsClearingSequence.cons hseq hI.suffix_sub hhit'⟩
        have hdel_pres := delStepOut_preserves hS hSh_s hSh_n hSh_adj hO hI hx_lt hx_exp hclear
        dsimp only at hdel_pres
        obtain ⟨hI', hPop_eq, hPdeg_eq⟩ := hdel_pres
        wr_set nbrs := incNbrList a.F₀_simp x
        wr_set out := delStepOut s_c n₀ x ex_c hy_c nbrs
        have hout_rem : out.2 ≤ rem_c - 1 := by wr_omega
        have hcr_drop :
            (out.2 * dac + 60 * nbrs.length + 150) +
            (sweepOpPot a.F₀_simp a.pos t_c (al_c.set x 0) out.1 * (dac + c₀ + 260) +
              95 * sweepDegPot a.F₀_simp a.pos t_c (al_c.set x 0) + 40) + c₀ + 45 ≤
            sweepOpPot a.F₀_simp a.pos t_c al_c s_c * (dac + c₀ + 260) +
              95 * sweepDegPot a.F₀_simp a.pos t_c al_c + 40 := by
          have h1 : sweepOpPot a.F₀_simp a.pos t_c al_c s_c * (dac + c₀ + 260) =
              sweepOpPot a.F₀_simp a.pos t_c (al_c.set x 0) out.1 * (dac + c₀ + 260) +
              out.2 * (dac + c₀ + 260) + (dac + c₀ + 260) := by
            rw [← hPop_eq]; ring
          have h2 : out.2 * dac ≤ out.2 * (dac + c₀ + 260) :=
            Nat.mul_le_mul_left out.2 (by wr_omega)
          have h3 : 95 * sweepDegPot a.F₀_simp a.pos t_c al_c =
              95 * sweepDegPot a.F₀_simp a.pos t_c (al_c.set x 0) + 95 * nbrs.length := by
            rw [← hPdeg_eq]; ring
          wr_omega
        let delArg : SweepDelArg :=
          { J := a.J, Ω := a.Ω, d := d, b := b, k_miss := k_miss, F₀_simp := a.F₀_simp,
            ord := a.ord, pos := a.pos, lastPos := a.lastPos,
            t := t_c, alive := al_c, exposed := ex_c, hasY := hy_c, s := s_c,
            hp := a.h + n₀ + n₀ + n₀ + 1, cap := dynUsed, handle := b_1, remOps := rem_c - 1,
            oS := a.oS, nbS := a.nbS, aliveA := a.h, exposedA := a.h + n₀, hasYA := a.h + n₀ + n₀,
            x := x }
        have hdel_hF : a.h + n₀ < 2 ^ w := by wr_omega
        have hdel_eF : a.h + n₀ + n₀ < 2 ^ w := by wr_omega
        have hdel_yF : a.h + n₀ + n₀ + n₀ < 2 ^ w := by wr_omega
        have hdel_nF : n₀ + 1 < 2 ^ w := by wr_omega
        sep_step from delArg
        sep_step
        · dsimp only [delArg]
          have hcr_dropZ :
              ((out.2 * dac + 60 * nbrs.length + 150 : ℕ) : ℤ) +
              ((sweepOpPot a.F₀_simp a.pos t_c (al_c.set x 0) out.1 : ℤ) * ((dac : ℤ) + (c₀ : ℤ) + 260) +
                95 * (sweepDegPot a.F₀_simp a.pos t_c (al_c.set x 0) : ℤ) + 40) + (c₀ : ℤ) + 45 ≤
              (sweepOpPot a.F₀_simp a.pos t_c al_c s_c : ℤ) * ((dac : ℤ) + (c₀ : ℤ) + 260) +
                95 * (sweepDegPot a.F₀_simp a.pos t_c al_c : ℤ) + 40 := by
            exact_mod_cast hcr_drop
          change 0 ≤ _
          wr_linarith
        all_goals (
          dsimp only [delArg]
          have hdel_eq : delStepOut s_c a.F₀_simp.n x ex_c hy_c (incNbrList a.F₀_simp x) = out := rfl
          rw [hdel_eq]; wr_omega)
      · -- Miss branch: `x = n₀ + 1`
        have hx_eq : x = s_c.n := by rw [hI.s_n] at h_2 ⊢; change x = n₀ + 1; wr_omega
        have hno_holds : ∀ u < s_c.n, ¬ φ.HoldsOne s_c u := h_4 hx_eq
        have hno_hit : ¬ ∃ u : ℕ, Nonempty (SquareGridHit p
            (suffixQuotient F_res U) (rimAugGraph a.J a.Ω).n u) := by
          rintro ⟨u, ⟨hit⟩⟩
          have hFres_val : F_res.IsValid := residualGraph_isValid (rimAugGraph_isValid hS) V_F
          have hFn_eq : (rimAugGraph a.J a.Ω).n = F_res.n := by simp [F_res, residualGraph]
          have hit' : SquareGridHit p (suffixQuotient F_res U) F_res.n u := hFn_eq ▸ hit
          have ⟨hu_Fn, _, _, _⟩ := hit_mem_exposed hFres_val hit'
          have hu_sn : u < s_c.n := by rw [hI.s_n]; wr_omega
          exact hno_holds u hu_sn ((squareGridDynFormula_holdsOne_iff p hQn hQadj hQcol hu_sn).mpr ⟨hit'⟩)
        obtain ⟨xs, hseq⟩ := hI.clearing
        have hU_conn_simp : (residualGraph a.F₀_simp V_F).IsConnectedSet (U : Set ℕ) :=
          suffixFinset_connected_residual hO (by wr_omega) hI.suffix_sub
        have hU_conn : F_res.IsConnectedSet (U : Set ℕ) := by
          have hadj_res : (residualGraph a.F₀_simp V_F).adj = F_res.adj := by
            ext u v; simp only [F_res, residualGraph_adj_iff, hSh_adj]
          unfold Graph.IsConnectedSet; rw [← hadj_res]; exact hU_conn_simp
        obtain ⟨D_m, hD_m, hDw_m⟩ :=
          (theorem_9_1_clearing_sequence hH hseq).2.2.2.2.1 U hI.suffix_sub (Or.inr hU_conn) hno_hit
        have htw_miss : s_c.HasTreewidthAtMost k_miss :=
          ⟨suffixQuotient F_res U, D_m, hQn.symm, hQadj.symm, hD_m, hDw_m⟩
        have ht_ord : t_c < a.ord.length := by rw [hO.ord_len]; wr_omega
        sep_step; sep_step
        wr_set v0 := a.ord.getD t_c 0
        have hv_val : v = v0 := by rw [hv, ← List.getD_eq_getElem _ 0]
        subst hv_val
        have hexp_pres := expStepOut_preserves hS hSh_s hSh_n hSh_adj hO hI hcond rfl htw_miss
        dsimp only at hexp_pres
        obtain ⟨hI', hPop_le, hPdeg_eq⟩ := hexp_pres
        wr_set nbrs := incNbrList a.F₀_simp v0
        wr_set out := expStepOut s_c v0 t_c n₀ ex_c hy_c a.lastPos nbrs
        have hout_rem : out.2.2.2 ≤ rem_c - 1 := by wr_omega
        have hcr_drop :
            (out.2.2.2 * dac + 95 * nbrs.length + 180) +
            (sweepOpPot a.F₀_simp a.pos (t_c + 1) al_c out.1 * (dac + c₀ + 260) +
              95 * sweepDegPot a.F₀_simp a.pos (t_c + 1) al_c + 40) + c₀ + 45 ≤
            sweepOpPot a.F₀_simp a.pos t_c al_c s_c * (dac + c₀ + 260) +
              95 * sweepDegPot a.F₀_simp a.pos t_c al_c + 40 := by
          have h1 : (sweepOpPot a.F₀_simp a.pos (t_c + 1) al_c out.1 + out.2.2.2 + 1) * (dac + c₀ + 260) ≤
              sweepOpPot a.F₀_simp a.pos t_c al_c s_c * (dac + c₀ + 260) :=
            Nat.mul_le_mul_right _ hPop_le
          have h1' : (sweepOpPot a.F₀_simp a.pos (t_c + 1) al_c out.1 + out.2.2.2 + 1) * (dac + c₀ + 260) =
              sweepOpPot a.F₀_simp a.pos (t_c + 1) al_c out.1 * (dac + c₀ + 260) +
              out.2.2.2 * (dac + c₀ + 260) + (dac + c₀ + 260) := by ring
          have h2 : out.2.2.2 * dac ≤ out.2.2.2 * (dac + c₀ + 260) :=
            Nat.mul_le_mul_left out.2.2.2 (by wr_omega)
          have h3 : 95 * sweepDegPot a.F₀_simp a.pos t_c al_c =
              95 * sweepDegPot a.F₀_simp a.pos (t_c + 1) al_c + 95 * nbrs.length := by
            rw [← hPdeg_eq]; ring
          wr_omega
        let expArg : SweepExpArg :=
          { J := a.J, Ω := a.Ω, d := d, b := b, k_miss := k_miss, F₀_simp := a.F₀_simp,
            ord := a.ord, pos := a.pos, lastPos := a.lastPos,
            t := t_c, alive := al_c, exposed := ex_c, hasY := hy_c, s := s_c,
            hp := a.h + n₀ + n₀ + n₀ + 1, cap := dynUsed, handle := b_1, remOps := rem_c - 1,
            oS := a.oS, nbS := a.nbS, exposedA := a.h + n₀, hasYA := a.h + n₀ + n₀,
            lastPosA := a.lastPosA, v := v0 }
        have hexp_eF : a.h + n₀ + n₀ < 2 ^ w := by wr_omega
        have hexp_yF : a.h + n₀ + n₀ + n₀ < 2 ^ w := by wr_omega
        have hexp_nF : n₀ + 1 < 2 ^ w := by wr_omega
        sep_step
        sep_step from expArg
        sep_step; sep_step
        · dsimp only [expArg]
          have hcr_dropZ :
              ((out.2.2.2 * dac + 95 * nbrs.length + 180 : ℕ) : ℤ) +
              ((sweepOpPot a.F₀_simp a.pos (t_c + 1) al_c out.1 : ℤ) * ((dac : ℤ) + (c₀ : ℤ) + 260) +
                95 * (sweepDegPot a.F₀_simp a.pos (t_c + 1) al_c : ℤ) + 40) + (c₀ : ℤ) + 45 ≤
              (sweepOpPot a.F₀_simp a.pos t_c al_c s_c : ℤ) * ((dac : ℤ) + (c₀ : ℤ) + 260) +
                95 * (sweepDegPot a.F₀_simp a.pos t_c al_c : ℤ) + 40 := by
            exact_mod_cast hcr_drop
          change 0 ≤ _
          wr_linarith
        all_goals (
          dsimp only [expArg]
          have hexp_eq : expStepOut s_c v0 t_c a.F₀_simp.n ex_c hy_c a.lastPos (incNbrList a.F₀_simp v0) = out := rfl
          rw [hexp_eq]; wr_omega)
    · -- Loop exit: `t_c = n₀ - 1`
      have hI : SweepInv a.J a.Ω d b a.F₀_simp a.ord a.pos a.lastPos k_miss t_c al_c ex_c hy_c s_c := hinv_1
      have ht_eq : t_c = n₀ - 1 := by have := hI.t_le; wr_omega
      have hI_end : SweepInv a.J a.Ω d b a.F₀_simp a.ord a.pos a.lastPos k_miss (n₀ - 1) al_c ex_c hy_c s_c :=
        ht_eq ▸ hI
      obtain ⟨hhub_in, htw_end⟩ := sweep_end_residual hS hSh_n hO hI_end
      apply se_replace_last (Hs := [Assn.adj a.oS a.nbS n₀ (incNbrList a.F₀_simp),
        Assn.list a.ordA a.ord, Assn.list a.lastPosA a.lastPos, Assn.list a.phiAddr φ.encode,
        Assn.list a.h al_c, Assn.list (a.h + n₀) ex_c, Assn.list (a.h + n₀ + n₀) hy_c,
        a.h + n₀ + n₀ + n₀ ↦ b_1, Assn.free dynEnd a.r])
        (hRep_block _ _ _ _ _)
      sep_apply Assn.list_le_block (a := a.h + n₀) hI.exposed_len
      sep_apply Assn.list_le_block (a := a.h + n₀ + n₀) hI.hasY_len
      have hpt_blk : (a.h + n₀ + n₀ + n₀ ↦ b_1) ≤ Assn.block (a.h + n₀ + n₀ + n₀) 1 := by
        rw [← Assn.list_singleton]; exact Assn.list_le_block rfl
      sep_apply hpt_blk
      have hdyn_ge : a.h + n₀ + n₀ + n₀ + 1 ≤ dynEnd := by wr_omega
      have hdyn_le : dynEnd ≤ a.h + clearingSweepSpace c₀ n₀ a.F₀_simp.m := by
        unfold clearingSweepSpace; dsimp only [dynCap, maxOps] at *; wr_omega
      sep_apply block_merge_four (a := a.h + n₀) (n₀ := n₀) (dynEnd := dynEnd) (by wr_omega)
      sep_run
      all_goals first | exact hI.alive_len | exact hI.alive_bin | exact hI.clearing
    · -- Entry credits for `sep_while`
      have hcr_initZ :
          (sweepOpPot a.F₀_simp a.pos 0 (List.replicate n₀ 1) s₀ : ℤ) * ((dac : ℤ) + (c₀ : ℤ) + 260) +
          95 * (sweepDegPot a.F₀_simp a.pos 0 (List.replicate n₀ 1) : ℤ) + 40 +
          (c₀ : ℤ) * ((n₀ : ℤ) + 2) + (dac : ℤ) + 30 * (n₀ : ℤ) + 155 ≤
          (clearingSweepCost c₀ n₀ a.F₀_simp.m : ℤ) := by
        exact_mod_cast hcr_init
      have hdac_eq : dynAmortizedCost c₀ (ColoredGraph.empty 1 (n₀ + 1)).n = dac := rfl
      rw [hdac_eq]
      push_cast
      wr_linarith

@[expose] public section

/-- The clearing-sweep module: `sweepDelete`, `sweepExpose`, and `clearingSweep`, parameterized
by the procedure names of the dynamic MSO₂ operations. -/
def sweepLoopMod (initName addName delName flipName queryName : String) : Module String :=
  ⟨[("sweepDelete", fun idx => sweepDelete (idx delName)),
    ("sweepExpose", fun idx => sweepExpose (idx addName) (idx delName)),
    ("clearingSweep", fun idx => clearingSweep (idx initName) (idx flipName) (idx queryName)
      (idx "sweepDelete") (idx "sweepExpose"))]⟩

end

public section

theorem sweepLoopMod_noRand (initName addName delName flipName queryName : String) :
    (sweepLoopMod initName addName delName flipName queryName).NoRand := by
  unfold sweepLoopMod; wram_no_rand

/-- In any program placing `sweepLoopMod` together with dynamic MSO₂ operations meeting their
`DynMSO2Contract` specs, `clearingSweep` meets `clearingSweepSpec`. -/
theorem sweepLoopMod_meets
    {initName addName delName flipName queryName : String}
    {w d b c₀ : ℕ}
    {Rep : ℕ → ℕ → ℕ → ColoredGraph 1 → ℕ → Assn}
    (hRep_block : ∀ hp cap b s rem, Rep hp cap b s rem ≤ Assn.block hp cap * Assn.gc)
    {P : Program} {idx : String → ℕ}
    (hp : (sweepLoopMod initName addName delName flipName queryName).Placed P idx)
    (hInit : Meets w P (idx initName) (dynInitSpec w
      (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1) 1
      (squareGridDynFormula (rimParam d b)) c₀ Rep))
    (hAdd : Meets w P (idx addName) (dynAddEdgeSpec
      (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1) 1 c₀ Rep))
    (hDel : Meets w P (idx delName) (dynDelEdgeSpec
      (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1) 1 c₀ Rep))
    (hFlip : Meets w P (idx flipName) (dynFlipColorSpec
      (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1) 1 c₀ Rep))
    (hQuery : Meets w P (idx queryName) (dynQuerySpec
      (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2) + 1) 1
      (squareGridDynFormula (rimParam d b)) c₀ Rep)) :
    Meets w P (idx "clearingSweep") (clearingSweepSpec w d b c₀) := by
  have hDelStep : Meets w P (idx "sweepDelete")
      (sweepDeleteSpec w (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2)) c₀ Rep) :=
    sweepDelete_meets (hp "sweepDelete" (fun idx => sweepDelete (idx delName)) (by first | mem_step | simp [sweepLoopMod])) hDel
  have hExpStep : Meets w P (idx "sweepExpose")
      (sweepExposeSpec w (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2)) c₀ Rep) :=
    sweepExpose_meets (hp "sweepExpose" (fun idx => sweepExpose (idx addName) (idx delName))
      (by first | mem_step | simp [sweepLoopMod])) hAdd hDel
  exact clearingSweep_meets hRep_block
    (hp "clearingSweep" (fun idx => clearingSweep (idx initName) (idx flipName) (idx queryName)
      (idx "sweepDelete") (idx "sweepExpose")) (by first | mem_step | simp [sweepLoopMod]))
    hInit hFlip hQuery hDelStep hExpStep

end

end MinorDecomp
