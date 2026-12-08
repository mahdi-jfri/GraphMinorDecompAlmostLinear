module

public import MinorDecomp.Planarity.DfsMath
import MinorDecomp.Wram.FastArithHook

/-!
# Left-right partitions and conflict pairs

This file defines the left-right planarity criterion of de Fraysseix–Rosenstiehl (1982) in the
form of U. Brandes, *The Left-Right Planarity Test* (2009, Section 3), together with the
conflict-pair structures of Section 4:

* `DfsForest.IsLRPartition D side`: a 2-coloring `side : ℕ → Bool` of the back edges of `D`
  satisfying the two fork constraints at every vertex `v` and every pair of distinct outgoing
  edges `e₁ ≠ e₂` from `v`:
  - **Alike (same-side)**: any two return edges `b₁, b₂ ∈ returnEdges e₁` whose target heights
    both exceed `lowpt e₂` must have `side b₁ = side b₂`.
  - **Opposite (different-side)**: any `b₁ ∈ returnEdges e₁` and `b₂ ∈ returnEdges e₂` with
    `lowpt e₂ < height (dst b₁)` and `lowpt e₁ < height (dst b₂)` must have `side b₁ ≠ side b₂`.
* `DfsForest.HasLRPartition D`: existence of an LR partition.
-/

@[expose] public section

namespace MinorDecomp.Planarity

namespace DfsForest

variable {G : Graph}

/-- A 2-coloring `side : ℕ → Bool` (`false` = Left, `true` = Right) of the back edges of `D`
is a **left-right partition** (Brandes 2009, Section 3) if for every vertex `v < G.n` and every
pair of distinct outgoing edges `e₁ ≠ e₂` of `v`:
1. (**Alike**) all return edges of `e₁` with target height strictly above `lowpt e₂` receive the
   same side;
2. (**Opposite**) any return edge `b₁` of `e₁` with target height strictly above `lowpt e₂` and
   any return edge `b₂` of `e₂` with target height strictly above `lowpt e₁` receive opposite
   sides. -/
def IsLRPartition (D : DfsForest G) (side : ℕ → Bool) : Prop :=
  (∀ v < G.n, ∀ e₁ < G.m, ∀ e₂ < G.m,
    D.edgeSrc e₁ = v → D.edgeSrc e₂ = v → e₁ ≠ e₂ →
    ∀ b₁ ∈ D.returnEdges e₁, ∀ b₂ ∈ D.returnEdges e₁,
      D.lowpt e₂ < D.height (D.edgeDst b₁) →
      D.lowpt e₂ < D.height (D.edgeDst b₂) →
      side b₁ = side b₂) ∧
  (∀ v < G.n, ∀ e₁ < G.m, ∀ e₂ < G.m,
    D.edgeSrc e₁ = v → D.edgeSrc e₂ = v → e₁ ≠ e₂ →
    ∀ b₁ ∈ D.returnEdges e₁, ∀ b₂ ∈ D.returnEdges e₂,
      D.lowpt e₂ < D.height (D.edgeDst b₁) →
      D.lowpt e₁ < D.height (D.edgeDst b₂) →
      side b₁ ≠ side b₂)

/-- `D` admits a left-right partition of its back edges. -/
def HasLRPartition (D : DfsForest G) : Prop :=
  ∃ side : ℕ → Bool, D.IsLRPartition side

theorem IsLRPartition.alike {D : DfsForest G} {side : ℕ → Bool} (h : D.IsLRPartition side)
    {v e₁ e₂ b₁ b₂ : ℕ} (hv : v < G.n) (he₁ : e₁ < G.m) (he₂ : e₂ < G.m)
    (hs₁ : D.edgeSrc e₁ = v) (hs₂ : D.edgeSrc e₂ = v) (hne : e₁ ≠ e₂)
    (hb₁ : b₁ ∈ D.returnEdges e₁) (hb₂ : b₂ ∈ D.returnEdges e₁)
    (h1 : D.lowpt e₂ < D.height (D.edgeDst b₁)) (h2 : D.lowpt e₂ < D.height (D.edgeDst b₂)) :
    side b₁ = side b₂ :=
  h.1 v hv e₁ he₁ e₂ he₂ hs₁ hs₂ hne b₁ hb₁ b₂ hb₂ h1 h2

theorem IsLRPartition.opposite {D : DfsForest G} {side : ℕ → Bool} (h : D.IsLRPartition side)
    {v e₁ e₂ b₁ b₂ : ℕ} (hv : v < G.n) (he₁ : e₁ < G.m) (he₂ : e₂ < G.m)
    (hs₁ : D.edgeSrc e₁ = v) (hs₂ : D.edgeSrc e₂ = v) (hne : e₁ ≠ e₂)
    (hb₁ : b₁ ∈ D.returnEdges e₁) (hb₂ : b₂ ∈ D.returnEdges e₂)
    (h1 : D.lowpt e₂ < D.height (D.edgeDst b₁)) (h2 : D.lowpt e₁ < D.height (D.edgeDst b₂)) :
    side b₁ ≠ side b₂ :=
  h.2 v hv e₁ he₁ e₂ he₂ hs₁ hs₂ hne b₁ hb₁ b₂ hb₂ h1 h2

/-- Basic facts about a return edge `b ∈ D.returnEdges e`. -/
theorem mem_returnEdges_props (D : DfsForest G) (hG : G.IsSimple) {e b : ℕ}
    (hb : b ∈ D.returnEdges e) :
    e < G.m ∧ b < G.m ∧ D.isTree b = false ∧
      D.lowpt e ≤ D.height (D.edgeDst b) ∧
      D.height (D.edgeDst b) < D.height (D.edgeSrc e) := by
  simp only [returnEdges] at hb
  split_ifs at hb with he htree
  · simp only [Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨hb_lt, hb_back, hb_anc, hbh⟩ := hb
    have hmem_h : D.height (D.edgeDst b) ∈ D.returnHeights e := by
      simp only [returnHeights, Finset.mem_image, returnEdges, he, htree, ↓reduceIte,
        Finset.mem_filter, Finset.mem_range]
      exact ⟨b, ⟨hb_lt, hb_back, hb_anc, hbh⟩, rfl⟩
    exact ⟨he, hb_lt, hb_back, min1_le_mem hmem_h, hbh⟩
  · simp only [Finset.mem_singleton] at hb
    subst hb
    have hback : D.isTree b = false := Bool.eq_false_iff.mpr htree
    have hlp := (D.lowpt_back hG he hback).1
    exact ⟨he, he, hback, by wr_omega, D.back_height_lt hG he hback⟩
  · simp at hb

/-- If `D.lowpt e < D.height (D.edgeSrc e)`, then some return edge of `e` achieves `D.lowpt e`. -/
theorem exists_returnEdge_lowpt (D : DfsForest G) {e : ℕ}
    (hlt : D.lowpt e < D.height (D.edgeSrc e)) :
    ∃ b ∈ D.returnEdges e, D.height (D.edgeDst b) = D.lowpt e := by
  rcases min1_mem_or_eq (D.height (D.edgeSrc e)) (D.returnHeights e) with heq | hmem
  · exact absurd heq (ne_of_lt hlt)
  · simp only [returnHeights, Finset.mem_image] at hmem
    obtain ⟨b, hb, hbh⟩ := hmem
    exact ⟨b, hb, hbh⟩

/-- If `D.lowpt2 e < D.height (D.edgeSrc e)`, then some return edge of `e` achieves `D.lowpt2 e`
(which is strictly greater than `D.lowpt e`). -/
theorem exists_returnEdge_lowpt2 (D : DfsForest G) {e : ℕ}
    (hlt : D.lowpt2 e < D.height (D.edgeSrc e)) :
    ∃ b ∈ D.returnEdges e, D.height (D.edgeDst b) = D.lowpt2 e ∧ D.lowpt e < D.lowpt2 e := by
  rcases min2_mem_or_eq (D.height (D.edgeSrc e)) (D.returnHeights e) with heq | ⟨hmem, hne⟩
  · exact absurd heq (ne_of_lt hlt)
  · simp only [returnHeights, Finset.mem_image] at hmem
    obtain ⟨b, hb, hbh⟩ := hmem
    have hle : D.lowpt e ≤ D.lowpt2 e := D.lowpt_le_lowpt2 e
    have hne' : D.lowpt2 e ≠ D.lowpt e := hne
    exact ⟨b, hb, hbh, by wr_omega⟩

/-- Ordering by `nestingDepth`: `nestingDepth e₁ ≤ nestingDepth e₂` implies `lowpt e₁ ≤ lowpt e₂`,
and when `lowpt e₁ = lowpt e₂`, if `e₁` is chordal (`lowpt2 e₁ < height (src e₁)`) then so is
`e₂`. -/
theorem nestingDepth_le_props (D : DfsForest G) {e₁ e₂ : ℕ}
    (hnd : D.nestingDepth e₁ ≤ D.nestingDepth e₂) :
    D.lowpt e₁ ≤ D.lowpt e₂ ∧
      (D.lowpt e₁ = D.lowpt e₂ →
        D.lowpt2 e₁ < D.height (D.edgeSrc e₁) →
        D.lowpt2 e₂ < D.height (D.edgeSrc e₂)) := by
  unfold nestingDepth at hnd
  split_ifs at hnd with h1 h2 h2
  · exact ⟨by wr_omega, fun _ _ => h2⟩
  · exact ⟨by wr_omega, fun heq _ => by wr_omega⟩
  · exact ⟨by wr_omega, fun _ _ => h2⟩
  · exact ⟨by wr_omega, fun _ hc => absurd hc h1⟩

/-- If `e` is a tree edge `(u, v)` and `e'` is an outgoing edge of `v`, then every return edge of
`e'` whose target is strictly above `u` (`height (dst b) < height u`) is a return edge of `e`. -/
theorem returnEdges_mono_tree (D : DfsForest G) (hG : G.IsSimple) {e e' b : ℕ}
    (he : e < G.m) (htree : D.isTree e = true) (he' : e' < G.m) (hsrc' : D.edgeSrc e' = D.edgeDst e)
    (hb : b ∈ D.returnEdges e') (hlt : D.height (D.edgeDst b) < D.height (D.edgeSrc e)) :
    b ∈ D.returnEdges e := by
  have ⟨_, hb_lt, hb_back, _, _⟩ := D.mem_returnEdges_props hG hb
  simp only [returnEdges, he, htree, ↓reduceIte, Finset.mem_filter, Finset.mem_range]
  refine ⟨hb_lt, hb_back, ?_, hlt⟩
  simp only [returnEdges, he', ↓reduceIte] at hb
  cases ht' : D.isTree e'
  · rw [ht'] at hb
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hb
    subst hb
    rw [hsrc']; exact Relation.ReflTransGen.refl
  · rw [ht'] at hb
    simp only [↓reduceIte, Finset.mem_filter, Finset.mem_range] at hb
    have hpe' := D.tree_parent e' he' ht'
    exact Relation.ReflTransGen.head ⟨e', hpe', hsrc'⟩ hb.2.2.1

/-- Conversely, every return edge `b ∈ D.returnEdges e` of a tree edge `e = (u, v)` belongs to
`D.returnEdges e'` for a unique outgoing edge `e'` of `v`. -/
theorem exists_unique_out_of_mem_returnEdges (D : DfsForest G) (hG : G.IsSimple) {e b : ℕ}
    (he : e < G.m) (htree : D.isTree e = true) (hb : b ∈ D.returnEdges e) :
    ∃ e' < G.m, D.edgeSrc e' = D.edgeDst e ∧ b ∈ D.returnEdges e' := by
  simp only [returnEdges, he, htree, ↓reduceIte, Finset.mem_filter, Finset.mem_range] at hb
  obtain ⟨hb_lt, hb_back, hanc, hbh⟩ := hb
  by_cases heq : D.edgeDst e = D.edgeSrc b
  · exact ⟨b, hb_lt, heq.symm, by simp [returnEdges, hb_lt, hb_back]⟩
  · obtain ⟨e', he'_lt, he'_tree, he'_src, he'_anc⟩ :=
      D.exists_child_anc hG (D.edge_lt hG hb_lt).1 hanc heq
    have hhv := D.tree_height_succ hG he htree
    refine ⟨e', he'_lt, he'_src, ?_⟩
    simp only [returnEdges, he'_lt, he'_tree, ↓reduceIte, Finset.mem_filter, Finset.mem_range]
    exact ⟨hb_lt, hb_back, he'_anc, by rw [he'_src, hhv]; wr_omega⟩

end DfsForest

end MinorDecomp.Planarity
