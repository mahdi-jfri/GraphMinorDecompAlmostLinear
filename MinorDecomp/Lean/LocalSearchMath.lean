module

public import MinorDecomp.Lean.Linkedness
public import MinorDecomp.Flow.Corollaries
public import MinorDecomp.Lean.HGraphClosed
import Mathlib.Data.Nat.Choose.Sum
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical foundations for Section 7

This file proves the pure mathematics supporting Section 7 of Korhonen, *Linear-Time Algorithms for
`k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*, arXiv:2411.02658v1:

* **Lemma 7.1 (`lem:algffwlpre`) mathematics**:
  reduction of bounded-order bipartition search `(B₁, B₂)` of `A ⊆ E(G)` with `λ(B₁) ≤ b₁` and
  `λ(B₂) ≤ b₂` to `3^{λ(A)}` calls to unweighted `MinorDecomp.Flow.disjointPaths` on the primal
  graph `G*` of `A` (enumerating 3-way partitions `(Y₁, Y₂, Y₀)` of `bd(A)`, deleting `Y₀`, and
  finding a minimum `(Y₁, Y₂)`-separator in `G* - Y₀`).
* **Lemma 7.2 (`lem:algffwl`) mathematics**:
  characterization of `k`-well-linkedness via Lemma 7.1 over `b₁ < min(λ(A), k)` and `b₂ < λ(A)`,
  and linkedness of both complements `B̄₁, B̄₂` into `Ā` for a minimum-`b₁ + b₂` witness (via
  Korhonen Lemma 6.13, `HGraph.IsMinNonKWLWitness.compl_isLinkedInto`).
* **Lemma 7.3 (`lem:localchipalgo`) mathematics**:
  - `HGraph.eq_of_bd_subset_of_internalComponent_meets`: if `I ⊆ A ⊆ E(G)`, `bd(I) ⊆ bd(A)`, and
    every internal component of `A` intersects `I`, then `A = I`.
  - `HGraph.localChipTree_nodes_le` and `HGraph.localChipTree_leaves_le`: exact recursion-tree
    bounds `≤ 2 * Nat.choose (s + k + 1) (k + 1) ≤ 2 * (s + 1) ^ (k + 1)` and
    `≤ Nat.choose (s + k) k ≤ (s + 1) ^ k`, generalized to pre-seeded boundary `X₀` and forbidden
    vertices `F`.
* **Lemma 7.4 (`lem:kwlubalg`) mathematics**:
  - **Claim 7.5 (`lem:kwlubalg:claim1`)** (`HGraph.minNonKWL_internalComponent_meets_diff`):
    for a non-`k`-well-linkedness witness `(B₁, B₂)` of `Ā` minimizing `(λ(B₁) + λ(B₂), |V(B₁)|, |B₁|)`,
    every internal component of `B₁` has boundary intersecting `X = bd(A) \ bd(B₂)`, `|V(B₁)| < s`,
    `|bd(B₁) \ Z| < k` for `Z = bd(B₁) ∩ bd(A)` (even when `λ(A) > k`), `Disjoint (V(B₁)) (bd(A) \ Z)`,
    and both `B̄₁, B̄₂` are linked into `A`.
-/

@[expose] public section

namespace MinorDecomp

namespace HGraph

/-! ## Lemma 7.1 (`lem:algffwlpre`): 3-way boundary partition and `Flow.disjointPaths` -/

section Lemma71

/-- A valid graph `H` on `n` vertices represents the primal graph of `A ⊆ E(G)` via a vertex
bijection `vertOf : Fin H.n → ℕ` (mapping `0 .. H.n - 1` onto `G.edgeVerts A`). -/
structure PrimalGraphOf (G : HGraph ℕ ℕ) (A : Finset ℕ) (H : Graph)
    (vertOf : ℕ → ℕ) (idxOf : ℕ → ℕ) : Prop where
  valid : H.IsValid
  vert_mem : ∀ i < H.n, vertOf i ∈ G.edgeVerts A
  idx_lt : ∀ v ∈ G.edgeVerts A, idxOf v < H.n
  vert_idx : ∀ v ∈ G.edgeVerts A, vertOf (idxOf v) = v
  idx_vert : ∀ i < H.n, idxOf (vertOf i) = i
  adj_iff : ∀ i < H.n, ∀ j < H.n, H.adj.Adj i j ↔
    i ≠ j ∧ ∃ e ∈ A, vertOf i ∈ G.inc e ∧ vertOf j ∈ G.inc e

/-- Given a `PrimalGraphOf G A H vertOf idxOf` and a 3-way partition `(Y₁, Y₂, Y₀)` of `bd(A)`
(in `H`-vertex indices), if `Flow.disjointPaths` on `(H, V = range H.n \ Y₀, Y₁, Y₂, k)` returns a
separator `S'` and reachable side `A_side` with `|Y₁| + |Y₀| + |S'| ≤ b₁` and
`|Y₂| + |Y₀| + |S'| ≤ b₂`, then `A` admits a bipartition `(B₁, B₂)` with `λ(B₁) ≤ b₁` and
`λ(B₂) ≤ b₂`. -/
theorem bipartition_of_disjointPaths_sep {G : HGraph ℕ ℕ} {A : Finset ℕ} (hA : A ⊆ G.edges)
    {H : Graph} {vertOf idxOf : ℕ → ℕ} (hP : PrimalGraphOf G A H vertOf idxOf)
    {Y₁ Y₂ Y₀ : Finset ℕ}
    (hYsub : Y₁ ∪ Y₂ ∪ Y₀ = (G.bd A).image idxOf)
    (_hY12 : Disjoint Y₁ Y₂) (_hY10 : Disjoint Y₁ Y₀) (_hY20 : Disjoint Y₂ Y₀)
    {S' A_side : Finset ℕ}
    (hReach : Flow.IsReachableSide H ((Finset.range H.n \ Y₀ : Finset ℕ) : Set ℕ)
      (Y₁ : Set ℕ) (Y₂ : Set ℕ) (S' : Set ℕ) (A_side : Set ℕ))
    {b₁ b₂ : ℕ}
    (hb₁ : Y₁.card + Y₀.card + S'.card ≤ b₁)
    (hb₂ : Y₂.card + Y₀.card + S'.card ≤ b₂) :
    let C₁ := A_side ∪ Y₀
    let B₁ := A.filter fun e => (G.inc e).image idxOf ⊆ C₁
    let B₂ := A \ B₁
    B₁ ∪ B₂ = A ∧ Disjoint B₁ B₂ ∧ G.lam B₁ ≤ b₁ ∧ G.lam B₂ ≤ b₂ := by
  intro C₁ B₁ B₂
  have hB₁_sub : B₁ ⊆ A := Finset.filter_subset _ _
  have hB_union : B₁ ∪ B₂ = A := Finset.union_sdiff_of_subset hB₁_sub
  have hB_disj : Disjoint B₁ B₂ := Finset.disjoint_sdiff
  rcases hReach with ⟨hSA, hAV, hY1A, hY2S, hNoEdge⟩
  -- Every index in `C₂ := (range H.n \ A_side) ∪ S' ∪ Y₀` covers `V(B₂)`.
  let C₂ : Finset ℕ := (Finset.range H.n \ A_side) ∪ S' ∪ Y₀
  have hS_sub_V : ∀ i ∈ S', i < H.n ∧ i ∉ Y₀ := fun i hi => by
    have := hAV (hSA hi)
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range] at this
    exact this
  have hA_sub_V : ∀ i ∈ A_side, i < H.n ∧ i ∉ Y₀ := fun i hi => by
    have := hAV hi
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range] at this
    exact this
  have hB1_verts : (G.edgeVerts B₁).image idxOf ⊆ C₁ := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨e, he, hve⟩ := mem_edgeVerts.mp hv
    exact (Finset.mem_filter.mp he).2 (Finset.mem_image_of_mem idxOf hve)
  have hB2_verts : (G.edgeVerts B₂).image idxOf ⊆ C₂ := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨e, he, hve⟩ := mem_edgeVerts.mp hv
    have heA : e ∈ A := (Finset.mem_sdiff.mp he).1
    have henot : ¬ (G.inc e).image idxOf ⊆ C₁ := fun h =>
      (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨heA, h⟩)
    obtain ⟨j, hj_img, hj_notC1⟩ := Finset.not_subset.mp henot
    obtain ⟨u, hue, rfl⟩ := Finset.mem_image.mp hj_img
    have huA : u ∈ G.edgeVerts A := mem_edgeVerts.mpr ⟨e, heA, hue⟩
    have hvA : v ∈ G.edgeVerts A := mem_edgeVerts.mpr ⟨e, heA, hve⟩
    have hj_lt : idxOf u < H.n := hP.idx_lt u huA
    have hi_lt : idxOf v < H.n := hP.idx_lt v hvA
    have hj_notA : idxOf u ∉ A_side := fun h => hj_notC1 (Finset.mem_union_left _ h)
    have hj_notY0 : idxOf u ∉ Y₀ := fun h => hj_notC1 (Finset.mem_union_right _ h)
    by_cases hiY0 : idxOf v ∈ Y₀
    · exact Finset.mem_union_right _ hiY0
    · by_cases hiA : idxOf v ∈ A_side
      · by_cases hiS : idxOf v ∈ S'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hiS)
        · exfalso
          have hne : idxOf v ≠ idxOf u := fun heq => hj_notA (heq ▸ hiA)
          have hadj : H.adj.Adj (idxOf v) (idxOf u) :=
            (hP.adj_iff _ hi_lt _ hj_lt).mpr
              ⟨hne, e, heA, by rwa [hP.vert_idx v hvA], by rwa [hP.vert_idx u huA]⟩
          exact hNoEdge (idxOf v) ⟨hiA, hiS⟩ (idxOf u)
            ⟨by simp [hj_lt, hj_notY0], hj_notA⟩ hadj
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi_lt, hiA⟩))
  -- Show `(G.bd B₁).image idxOf ⊆ Y₁ ∪ Y₀ ∪ S'` and `(G.bd B₂).image idxOf ⊆ Y₂ ∪ Y₀ ∪ S'`.
  have hbd1_sub : (G.bd B₁).image idxOf ⊆ Y₁ ∪ Y₀ ∪ S' := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    have hv_B1 : v ∈ G.edgeVerts B₁ := G.bd_subset_edgeVerts (hB₁_sub.trans hA) hv
    have hi_C1 : idxOf v ∈ C₁ := hB1_verts (Finset.mem_image_of_mem idxOf hv_B1)
    by_cases hiY0 : idxOf v ∈ Y₀
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hiY0)
    · have hiA : idxOf v ∈ A_side := (Finset.mem_union.mp hi_C1).resolve_right hiY0
      obtain ⟨_, ⟨e₂, he₂G, he₂notB1, hv₂⟩⟩ := mem_bd.mp hv
      by_cases he₂A : e₂ ∈ A
      · have he₂B2 : e₂ ∈ B₂ := Finset.mem_sdiff.mpr ⟨he₂A, he₂notB1⟩
        have hi_C2 : idxOf v ∈ C₂ :=
          hB2_verts (Finset.mem_image_of_mem idxOf (mem_edgeVerts.mpr ⟨e₂, he₂B2, hv₂⟩))
        rcases Finset.mem_union.mp hi_C2 with h1 | h2
        · rcases Finset.mem_union.mp h1 with hnot | hiS
          · exact ((Finset.mem_sdiff.mp hnot).2 hiA).elim
          · exact Finset.mem_union_right _ hiS
        · exact (hiY0 h2).elim
      · -- `v ∈ bd(A)`, so `idxOf v ∈ Y₁ ∪ Y₂ ∪ Y₀`.
        have hv_bdA : v ∈ G.bd A :=
          mem_bd.mpr ⟨⟨(mem_edgeVerts.mp hv_B1).choose,
            hB₁_sub (mem_edgeVerts.mp hv_B1).choose_spec.1,
            hA (hB₁_sub (mem_edgeVerts.mp hv_B1).choose_spec.1),
            (mem_edgeVerts.mp hv_B1).choose_spec.2⟩, ⟨e₂, he₂G, he₂A, hv₂⟩⟩
        have hi_Y : idxOf v ∈ Y₁ ∪ Y₂ ∪ Y₀ := hYsub ▸ Finset.mem_image_of_mem idxOf hv_bdA
        rcases Finset.mem_union.mp hi_Y with h12 | h0
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
          · have hiS : idxOf v ∈ S' := hY2S (idxOf v) (hAV hiA) h2 hiA
            exact Finset.mem_union_right _ hiS
        · exact (hiY0 h0).elim
  have hbd2_sub : (G.bd B₂).image idxOf ⊆ Y₂ ∪ Y₀ ∪ S' := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    have hB₂_sub : B₂ ⊆ A := Finset.sdiff_subset
    have hv_B2 : v ∈ G.edgeVerts B₂ := G.bd_subset_edgeVerts (hB₂_sub.trans hA) hv
    have hi_C2 : idxOf v ∈ C₂ := hB2_verts (Finset.mem_image_of_mem idxOf hv_B2)
    by_cases hiY0 : idxOf v ∈ Y₀
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hiY0)
    · by_cases hiS : idxOf v ∈ S'
      · exact Finset.mem_union_right _ hiS
      · have hi_notA : idxOf v ∉ A_side := by
          rcases Finset.mem_union.mp hi_C2 with h1 | h0
          · rcases Finset.mem_union.mp h1 with hnot | hs
            · exact (Finset.mem_sdiff.mp hnot).2
            · exact (hiS hs).elim
          · exact (hiY0 h0).elim
        obtain ⟨_, ⟨e₁, he₁G, he₁notB2, hv₁⟩⟩ := mem_bd.mp hv
        by_cases he₁A : e₁ ∈ A
        · have he₁B1 : e₁ ∈ B₁ := by
            by_contra hnot; exact he₁notB2 (Finset.mem_sdiff.mpr ⟨he₁A, hnot⟩)
          have hi_C1 : idxOf v ∈ C₁ :=
            hB1_verts (Finset.mem_image_of_mem idxOf (mem_edgeVerts.mpr ⟨e₁, he₁B1, hv₁⟩))
          rcases Finset.mem_union.mp hi_C1 with hA' | h0
          · exact (hi_notA hA').elim
          · exact (hiY0 h0).elim
        · have hv_bdA : v ∈ G.bd A :=
            mem_bd.mpr ⟨⟨(mem_edgeVerts.mp hv_B2).choose,
              hB₂_sub (mem_edgeVerts.mp hv_B2).choose_spec.1,
              hA (hB₂_sub (mem_edgeVerts.mp hv_B2).choose_spec.1),
              (mem_edgeVerts.mp hv_B2).choose_spec.2⟩, ⟨e₁, he₁G, he₁A, hv₁⟩⟩
          have hi_Y : idxOf v ∈ Y₁ ∪ Y₂ ∪ Y₀ := hYsub ▸ Finset.mem_image_of_mem idxOf hv_bdA
          rcases Finset.mem_union.mp hi_Y with h12 | h0
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exfalso
              have hi_lt : idxOf v < H.n :=
                hP.idx_lt v (G.edgeVerts_mono hB₂_sub hv_B2)
              have hiA : idxOf v ∈ A_side :=
                hY1A ⟨by simp [hi_lt, hiY0], h1⟩
              exact hi_notA hiA
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2)
          · exact (hiY0 h0).elim
  -- `idxOf` is injective on `G.edgeVerts A`, hence on `G.bd B₁` and `G.bd B₂`.
  have hinj : Set.InjOn idxOf (G.edgeVerts A : Set ℕ) := fun x hx y hy hxy => by
    rw [← hP.vert_idx x hx, ← hP.vert_idx y hy, hxy]
  have hbd1_card : (G.bd B₁).card ≤ Y₁.card + Y₀.card + S'.card := by
    have hsubA : (G.bd B₁ : Set ℕ) ⊆ (G.edgeVerts A : Set ℕ) :=
      Finset.coe_subset.mpr ((G.bd_subset_edgeVerts (hB₁_sub.trans hA)).trans (G.edgeVerts_mono hB₁_sub))
    rw [← Finset.card_image_of_injOn (hinj.mono hsubA)]
    exact (Finset.card_le_card hbd1_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hbd2_card : (G.bd B₂).card ≤ Y₂.card + Y₀.card + S'.card := by
    have hB₂_sub : B₂ ⊆ A := Finset.sdiff_subset
    have hsubA : (G.bd B₂ : Set ℕ) ⊆ (G.edgeVerts A : Set ℕ) :=
      Finset.coe_subset.mpr ((G.bd_subset_edgeVerts (hB₂_sub.trans hA)).trans (G.edgeVerts_mono hB₂_sub))
    rw [← Finset.card_image_of_injOn (hinj.mono hsubA)]
    exact (Finset.card_le_card hbd2_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  exact ⟨hB_union, hB_disj, le_trans hbd1_card hb₁, le_trans hbd2_card hb₂⟩

/-- Completeness of the 3-way boundary partition reduction (Korhonen, Lemma 7.1):
if `A` has a bipartition `(B₁, B₂)` with `λ(B₁) ≤ b₁` and `λ(B₂) ≤ b₂`, then for the induced
3-way partition `(Y₁, Y₂, Y₀)` of `(bd(A)).image idxOf`:
* `Y₀ = (bd(A) ∩ V(B₁) ∩ V(B₂)).image idxOf`,
* `Y₁ = (bd(A) ∩ V(B₁) \ V(B₂)).image idxOf`,
* `Y₂ = (bd(A) ∩ V(B₂) \ V(B₁)).image idxOf`,
the set `S₀ = ((V(B₁) ∩ V(B₂)) \ bd(A)).image idxOf` is a `(Y₁, Y₂)`-separator in
`H[range H.n \ Y₀]` with `|Y₁| + |Y₀| + |S₀| = λ(B₁) ≤ b₁` and
`|Y₂| + |Y₀| + |S₀| = λ(B₂) ≤ b₂`. In particular, any minimum `(Y₁, Y₂)`-separator `S'` in
`H[range H.n \ Y₀]` satisfies `|S'| ≤ |S₀|`, hence `|Y₁| + |Y₀| + |S'| ≤ b₁` and
`|Y₂| + |Y₀| + |S'| ≤ b₂`. -/
theorem exists_threeWayPartition_of_bipartition {G : HGraph ℕ ℕ} {A B₁ B₂ : Finset ℕ}
    (hA : A ⊆ G.edges) (hu : B₁ ∪ B₂ = A) (hdisj : Disjoint B₁ B₂)
    {H : Graph} {vertOf idxOf : ℕ → ℕ} (hP : PrimalGraphOf G A H vertOf idxOf) :
    ∃ (Y₁ Y₂ Y₀ S₀ : Finset ℕ),
      Y₁ ∪ Y₂ ∪ Y₀ = (G.bd A).image idxOf ∧
      Disjoint Y₁ Y₂ ∧ Disjoint Y₁ Y₀ ∧ Disjoint Y₂ Y₀ ∧
      H.IsSeparatorIn (Finset.range H.n \ Y₀) Y₁ Y₂ S₀ ∧
      Y₁.card + Y₀.card + S₀.card = G.lam B₁ ∧
      Y₂.card + Y₀.card + S₀.card = G.lam B₂ := by
  have hB₁_sub : B₁ ⊆ A := hu ▸ Finset.subset_union_left
  have hB₂_sub : B₂ ⊆ A := hu ▸ Finset.subset_union_right
  let V₁ := G.edgeVerts B₁
  let V₂ := G.edgeVerts B₂
  let X₀ := G.bd A ∩ (V₁ ∩ V₂)
  let X₁ := (G.bd A ∩ V₁) \ V₂
  let X₂ := (G.bd A ∩ V₂) \ V₁
  let R₀ := (V₁ ∩ V₂) \ G.bd A
  have hVA : V₁ ∪ V₂ = G.edgeVerts A := by rw [← G.edgeVerts_union, hu]
  have hbdA_sub : G.bd A ⊆ G.edgeVerts A := G.bd_subset_edgeVerts hA
  have hX_union : X₁ ∪ X₂ ∪ X₀ = G.bd A := by
    ext v
    simp only [X₁, X₂, X₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ((⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hv
      have hv12 : v ∈ V₁ ∨ v ∈ V₂ := Finset.mem_union.mp (hVA.symm ▸ hbdA_sub hv)
      by_cases h1 : v ∈ V₁ <;> by_cases h2 : v ∈ V₂ <;> simp_all
  have hbdB1_eq : G.bd B₁ = X₁ ∪ X₀ ∪ R₀ := by
    ext v
    rw [G.mem_bd_of_subset (hB₁_sub.trans hA)]
    simp only [X₁, X₀, R₀, V₁, V₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
      mem_edgeVerts, mem_compl]
    constructor
    · rintro ⟨⟨e₁, he₁, hv₁⟩, ⟨e₂, ⟨he₂G, he₂notB1⟩, hv₂⟩⟩
      by_cases he₂A : e₂ ∈ A
      · have he₂B2 : e₂ ∈ B₂ := (Finset.mem_union.mp (hu.symm ▸ he₂A)).resolve_left he₂notB1
        by_cases hvbd : v ∈ G.bd A
        · exact Or.inl (Or.inr ⟨hvbd, ⟨e₁, he₁, hv₁⟩, ⟨e₂, he₂B2, hv₂⟩⟩)
        · exact Or.inr ⟨⟨⟨e₁, he₁, hv₁⟩, ⟨e₂, he₂B2, hv₂⟩⟩, hvbd⟩
      · have hvbd : v ∈ G.bd A :=
          mem_bd.mpr ⟨⟨e₁, hB₁_sub he₁, hA (hB₁_sub he₁), hv₁⟩, ⟨e₂, he₂G, he₂A, hv₂⟩⟩
        by_cases hv2 : ∃ e ∈ B₂, v ∈ G.inc e
        · exact Or.inl (Or.inr ⟨hvbd, ⟨e₁, he₁, hv₁⟩, hv2⟩)
        · exact Or.inl (Or.inl ⟨⟨hvbd, ⟨e₁, he₁, hv₁⟩⟩, hv2⟩)
    · rintro ((⟨⟨hvbd, hv1⟩, _⟩ | ⟨_, hv1, ⟨e₂, he₂, hv₂⟩⟩) | ⟨⟨hv1, ⟨e₂, he₂, hv₂⟩⟩, _⟩)
      · obtain ⟨_, ⟨e₂, he₂G, he₂notA, hv₂⟩⟩ := mem_bd.mp hvbd
        exact ⟨hv1, ⟨e₂, ⟨he₂G, fun h => he₂notA (hB₁_sub h)⟩, hv₂⟩⟩
      · exact ⟨hv1, ⟨e₂, ⟨hA (hB₂_sub he₂), Finset.disjoint_right.mp hdisj he₂⟩, hv₂⟩⟩
      · exact ⟨hv1, ⟨e₂, ⟨hA (hB₂_sub he₂), Finset.disjoint_right.mp hdisj he₂⟩, hv₂⟩⟩
  have hbdB2_eq : G.bd B₂ = X₂ ∪ X₀ ∪ R₀ := by
    ext v
    rw [G.mem_bd_of_subset (hB₂_sub.trans hA)]
    simp only [X₂, X₀, R₀, V₁, V₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
      mem_edgeVerts, mem_compl]
    constructor
    · rintro ⟨⟨e₂, he₂, hv₂⟩, ⟨e₁, ⟨he₁G, he₁notB2⟩, hv₁⟩⟩
      by_cases he₁A : e₁ ∈ A
      · have he₁B1 : e₁ ∈ B₁ := (Finset.mem_union.mp (hu.symm ▸ he₁A)).resolve_right he₁notB2
        by_cases hvbd : v ∈ G.bd A
        · exact Or.inl (Or.inr ⟨hvbd, ⟨e₁, he₁B1, hv₁⟩, ⟨e₂, he₂, hv₂⟩⟩)
        · exact Or.inr ⟨⟨⟨e₁, he₁B1, hv₁⟩, ⟨e₂, he₂, hv₂⟩⟩, hvbd⟩
      · have hvbd : v ∈ G.bd A :=
          mem_bd.mpr ⟨⟨e₂, hB₂_sub he₂, hA (hB₂_sub he₂), hv₂⟩, ⟨e₁, he₁G, he₁A, hv₁⟩⟩
        by_cases hv1 : ∃ e ∈ B₁, v ∈ G.inc e
        · exact Or.inl (Or.inr ⟨hvbd, hv1, ⟨e₂, he₂, hv₂⟩⟩)
        · exact Or.inl (Or.inl ⟨⟨hvbd, ⟨e₂, he₂, hv₂⟩⟩, hv1⟩)
    · rintro ((⟨⟨hvbd, hv2⟩, _⟩ | ⟨_, ⟨e₁, he₁, hv₁⟩, hv2⟩) | ⟨⟨⟨e₁, he₁, hv₁⟩, hv2⟩, _⟩)
      · obtain ⟨_, ⟨e₁, he₁G, he₁notA, hv₁⟩⟩ := mem_bd.mp hvbd
        exact ⟨hv2, ⟨e₁, ⟨he₁G, fun h => he₁notA (hB₂_sub h)⟩, hv₁⟩⟩
      · exact ⟨hv2, ⟨e₁, ⟨hA (hB₁_sub he₁), Finset.disjoint_left.mp hdisj he₁⟩, hv₁⟩⟩
      · exact ⟨hv2, ⟨e₁, ⟨hA (hB₁_sub he₁), Finset.disjoint_left.mp hdisj he₁⟩, hv₁⟩⟩
  have hinj : Set.InjOn idxOf (G.edgeVerts A : Set ℕ) := fun x hx y hy hxy => by
    rw [← hP.vert_idx x hx, ← hP.vert_idx y hy, hxy]
  have hX0_sub : X₀ ⊆ G.edgeVerts A := Finset.inter_subset_left.trans hbdA_sub
  have hX1_sub : X₁ ⊆ G.edgeVerts A := (Finset.sdiff_subset.trans Finset.inter_subset_left).trans hbdA_sub
  have hX2_sub : X₂ ⊆ G.edgeVerts A := (Finset.sdiff_subset.trans Finset.inter_subset_left).trans hbdA_sub
  have hR0_sub : R₀ ⊆ G.edgeVerts A :=
    Finset.sdiff_subset.trans (Finset.inter_subset_left.trans (G.edgeVerts_mono hB₁_sub))
  have hdisj_img : ∀ {P Q : Finset ℕ}, P ⊆ G.edgeVerts A → Q ⊆ G.edgeVerts A →
      Disjoint P Q → Disjoint (P.image idxOf) (Q.image idxOf) := by
    intro P Q hPA hQA hd
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hiP
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hiQ
    have hxy : y = x := hinj (hQA hy) (hPA hx) hyx
    exact Finset.disjoint_left.mp hd hx (hxy ▸ hy)
  refine ⟨X₁.image idxOf, X₂.image idxOf, X₀.image idxOf, R₀.image idxOf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.image_union, ← Finset.image_union, hX_union]
  · exact hdisj_img hX1_sub hX2_sub (Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2)
  · exact hdisj_img hX1_sub hX0_sub (Finset.disjoint_left.mpr fun v h1 h0 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h0).2).2)
  · exact hdisj_img hX2_sub hX0_sub (Finset.disjoint_left.mpr fun v h2 h0 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h0).2).1)
  · -- `R₀.image idxOf` separates `X₁.image idxOf` from `X₂.image idxOf` in `H[range H.n \ X₀.image idxOf]`.
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hP.idx_lt v (hR0_sub hv)), ?_⟩
      intro hmem
      obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hmem
      have heq : u = v := hinj (hX0_sub hu) (hR0_sub hv) hux
      exact (Finset.mem_sdiff.mp hv).2 (heq ▸ (Finset.mem_inter.mp hu).1)
    · intro a ha b hb p _ hpV
      -- Every vertex on `p` maps via `vertOf` into `V₁ ∪ V₂`, starting in `V₁ \ V₂` and ending
      -- in `V₂ \ V₁`, never visiting `X₀`, so it must visit `V₁ ∩ V₂ \ bd(A) = R₀`.
      have hwalk : ∀ {x y : ℕ} (q : H.adj.Walk x y),
          (∀ z ∈ q.support, z ∈ Finset.range H.n \ X₀.image idxOf) →
          vertOf x ∈ V₁ → vertOf y ∉ V₁ →
          ∃ w ∈ q.support, w ∈ R₀.image idxOf := by
        intro x y q
        induction q with
        | nil => intro _ hx hy; exact (hy hx).elim
        | @cons x' y' z' hxy' r ih =>
          intro hsup hx' hz'
          have hx'_V := hsup x' (by simp)
          have hy'_V := hsup y' (by simp)
          have hx'_lt : x' < H.n := Finset.mem_range.mp (Finset.mem_sdiff.mp hx'_V).1
          have hy'_lt : y' < H.n := Finset.mem_range.mp (Finset.mem_sdiff.mp hy'_V).1
          by_cases hy'1 : vertOf y' ∈ V₁
          · obtain ⟨w, hw, hwR⟩ := ih (fun z hz => hsup z (List.mem_cons_of_mem _ hz)) hy'1 hz'
            exact ⟨w, List.mem_cons_of_mem _ hw, hwR⟩
          · -- Edge `x' ~ y'` comes from some `e ∈ A`; since `vertOf y' ∉ V₁`, `e ∈ B₂`,
            -- so `vertOf x' ∈ V₁ ∩ V₂` and since `x' ∉ X₀.image idxOf`, `vertOf x' ∉ bd(A)`.
            obtain ⟨_, e, heA, hxe, hye⟩ := (hP.adj_iff x' hx'_lt y' hy'_lt).mp hxy'
            have heB2 : e ∈ B₂ := by
              rcases Finset.mem_union.mp (hu.symm ▸ heA) with h1 | h2
              · exact (hy'1 (mem_edgeVerts.mpr ⟨e, h1, hye⟩)).elim
              · exact h2
            have hx'_V2 : vertOf x' ∈ V₂ := mem_edgeVerts.mpr ⟨e, heB2, hxe⟩
            have hx'_notbd : vertOf x' ∉ G.bd A := fun hbd =>
              (Finset.mem_sdiff.mp hx'_V).2 (by
                rw [← hP.idx_vert x' hx'_lt]
                exact Finset.mem_image_of_mem idxOf
                  (Finset.mem_inter.mpr ⟨hbd, Finset.mem_inter.mpr ⟨hx', hx'_V2⟩⟩))
            refine ⟨x', by simp, ?_⟩
            rw [← hP.idx_vert x' hx'_lt]
            exact Finset.mem_image_of_mem idxOf
              (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx', hx'_V2⟩, hx'_notbd⟩)
      obtain ⟨va, hva, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨vb, hvb, rfl⟩ := Finset.mem_image.mp hb
      have hva1 : vertOf (idxOf va) ∈ V₁ := by
        rw [hP.vert_idx va (hX1_sub hva)]
        exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hva).1).2
      have hvb1 : vertOf (idxOf vb) ∉ V₁ := by
        rw [hP.vert_idx vb (hX2_sub hvb)]
        exact (Finset.mem_sdiff.mp hvb).2
      exact hwalk p hpV hva1 hvb1
  · -- `|Y₁| + |Y₀| + |S₀| = λ(B₁)`.
    rw [lam, hbdB1_eq]
    have hd10 : Disjoint X₁ X₀ := Finset.disjoint_left.mpr fun v h1 h0 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h0).2).2
    have hd10R : Disjoint (X₁ ∪ X₀) R₀ := Finset.disjoint_left.mpr fun v h10 hR => by
      rcases Finset.mem_union.mp h10 with h1 | h0
      · exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1
      · exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_inter.mp h0).1
    rw [Finset.card_union_of_disjoint hd10R, Finset.card_union_of_disjoint hd10,
      Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hX1_sub)),
      Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hX0_sub)),
      Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hR0_sub))]
  · -- `|Y₂| + |Y₀| + |S₀| = λ(B₂)`.
    rw [lam, hbdB2_eq]
    have hd20 : Disjoint X₂ X₀ := Finset.disjoint_left.mpr fun v h2 h0 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h0).2).1
    have hd20R : Disjoint (X₂ ∪ X₀) R₀ := Finset.disjoint_left.mpr fun v h20 hR => by
      rcases Finset.mem_union.mp h20 with h2 | h0
      · exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).1
      · exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_inter.mp h0).1
    rw [Finset.card_union_of_disjoint hd20R, Finset.card_union_of_disjoint hd20,
      Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hX2_sub)),
      Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hX0_sub)),
      Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hR0_sub))]

end Lemma71

/-! ## Lemma 7.2 (`lem:algffwl`): `k`-well-linkedness via Lemma 7.1 -/

section Lemma72

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- `A` is `k`-well-linked iff no non-`k`-well-linkedness witness exists (Korhonen, Lemma 7.2). -/
theorem isKWellLinked_iff_no_nonKWLWitness (G : HGraph V E) (k : ℕ) (A : Finset E) :
    G.IsKWellLinked k A ↔ ¬ ∃ B₁ B₂ : Finset E, G.IsNonKWLWitness k A B₁ B₂ := by
  constructor
  · rintro hkwl ⟨B₁, B₂, hu, hd, h1, h2⟩
    rcases hkwl B₁ B₂ hu hd with ha | hb | ⟨hc1, _⟩ <;> wr_omega
  · intro hno B₁ B₂ hu hd
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    by_cases hk1 : G.lam B₁ < k
    · exact hno ⟨B₁, B₂, hu, hd, lt_min h1 hk1, h2⟩
    · have hk2 : G.lam B₂ < k := h3 (Nat.le_of_not_lt hk1)
      exact hno ⟨B₂, B₁, by rw [Finset.union_comm, hu], hd.symm, lt_min h2 hk2, h1⟩

/-- If `(B₁, B₂)` is a non-`k`-well-linkedness witness for `A` minimizing `λ(B₁) + λ(B₂)`,
then both `B̄₁` and `B̄₂` are linked into `Ā` (Korhonen, Lemma 7.2 via Lemma 6.13). -/
theorem nonKWLWitness_minSum_linked {G : HGraph V E} {k : ℕ} {A B₁ B₂ : Finset E}
    (hA : A ⊆ G.edges) (hw : G.IsNonKWLWitness k A B₁ B₂)
    (hmin : ∀ b₁ < min (G.lam A) k, ∀ b₂ < G.lam A,
      (∃ C₁ C₂ : Finset E, C₁ ∪ C₂ = A ∧ Disjoint C₁ C₂ ∧ G.lam C₁ ≤ b₁ ∧ G.lam C₂ ≤ b₂) →
      G.lam B₁ + G.lam B₂ ≤ b₁ + b₂) :
    G.IsLinkedInto (G.compl B₁) (G.compl A) ∧ G.IsLinkedInto (G.compl B₂) (G.compl A) := by
  have hminW : G.IsMinNonKWLWitness k A B₁ B₂ :=
    ⟨hw, fun C₁ C₂ ⟨hu, hd, hl1, hl2⟩ => hmin (G.lam C₁) hl1 (G.lam C₂) hl2 ⟨C₁, C₂, hu, hd, le_rfl, le_rfl⟩⟩
  exact hminW.compl_isLinkedInto hA

end Lemma72

/-! ## Lemma 7.3 (`lem:localchipalgo`): Internal components, pigeonhole, and branching tree bounds -/

section Lemma73

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Every element of `A ⊆ E(G)` belongs to an internal component of `A`. -/
theorem exists_internalComponent_mem (G : HGraph V E) {A : Finset E} {e : E} (he : e ∈ A) :
    ∃ C : Finset E, G.IsInternalComponent A C ∧ e ∈ C := by
  classical
  -- Maximize `C.card` among internally connected subsets `C ⊆ A` containing `e`.
  let ℱ := A.powerset.filter fun C => e ∈ C ∧ G.IsInternallyConnected C
  have hsing : {e} ∈ ℱ := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he),
     Finset.mem_singleton_self e, G.isInternallyConnected_singleton e⟩
  obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨{e}, hsing⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hCmem
  refine ⟨C, ⟨hCmem.1, hCmem.2.2, fun C' hC'A hCC' hC'ic => ?_⟩, hCmem.2.1⟩
  have hC'mem : C' ∈ ℱ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC'A, hCC' hCmem.2.1, hC'ic⟩
  have hle := hCmax C' hC'mem
  exact (Finset.eq_of_subset_of_card_le hCC' hle).symm

/-- **Stopping criterion of Korhonen, Lemma 7.3**:
If `I ⊆ A ⊆ E(G)`, `bd(I) ⊆ bd(A)`, and every internal component of `A` intersects `I`, then
`A = I`. -/
theorem eq_of_bd_subset_of_internalComponent_meets {G : HGraph V E} {I A : Finset E}
    (hIA : I ⊆ A) (hA : A ⊆ G.edges) (hbd : G.bd I ⊆ G.bd A)
    (hcomp : ∀ C : Finset E, G.IsInternalComponent A C → (C ∩ I).Nonempty) :
    A = I := by
  apply Finset.Subset.antisymm _ hIA
  intro e heA
  obtain ⟨C, hC, heC⟩ := G.exists_internalComponent_mem heA
  by_contra henotI
  have hC1_ne : (C ∩ I).Nonempty := hcomp C hC
  have hC2_ne : (C \ I).Nonempty := ⟨e, Finset.mem_sdiff.mpr ⟨heC, henotI⟩⟩
  have hC_bd : G.bd C ⊆ G.bd A := hC.bd_subset hA
  have hpart : (C ∩ I) ∪ (C \ I) = C := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : x ∈ I <;> simp [hx]
  have hdisj : Disjoint (C ∩ I) (C \ I) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hbd1 : G.bd (C ∩ I) ⊆ G.bd C := by
    intro v hv
    obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
    rw [Finset.mem_inter] at he₁
    by_cases he₂C : e₂ ∈ C
    · have he₂notI : e₂ ∉ I := fun h => he₂not (Finset.mem_inter.mpr ⟨he₂C, h⟩)
      have hvI : v ∈ G.bd I := mem_bd.mpr ⟨⟨e₁, he₁.2, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notI, hv₂⟩⟩
      obtain ⟨_, ⟨e₃, he₃G, he₃notA, hv₃⟩⟩ := mem_bd.mp (hbd hvI)
      exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₃, he₃G, fun h => he₃notA (hC.1 h), hv₃⟩⟩
    · exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂C, hv₂⟩⟩
  have hbd2 : G.bd (C \ I) ⊆ G.bd C := by
    intro v hv
    obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
    rw [Finset.mem_sdiff] at he₁
    by_cases he₂C : e₂ ∈ C
    · have he₂I : e₂ ∈ I := by
        by_contra h; exact he₂not (Finset.mem_sdiff.mpr ⟨he₂C, h⟩)
      have hvI : v ∈ G.bd I := mem_bd.mpr ⟨⟨e₂, he₂I, he₂G, hv₂⟩, ⟨e₁, he₁G, he₁.2, hv₁⟩⟩
      obtain ⟨_, ⟨e₃, he₃G, he₃notA, hv₃⟩⟩ := mem_bd.mp (hbd hvI)
      exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₃, he₃G, fun h => he₃notA (hC.1 h), hv₃⟩⟩
    · exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂C, hv₂⟩⟩
  exact hC.2.1.2 (C ∩ I) (C \ I) hpart hdisj hC1_ne hC2_ne ⟨hbd1, hbd2⟩

/-- Standard binomial bound `Nat.choose (s + k) k ≤ (s + 1) ^ k` for all `s, k : ℕ`. -/
theorem choose_add_le_pow (s k : ℕ) : Nat.choose (s + k) k ≤ (s + 1) ^ k := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    induction s with
    | zero => simp
    | succ s ihs =>
      have h1 : Nat.choose (s + 1 + (k + 1)) (k + 1) =
          Nat.choose (s + (k + 1)) (k + 1) + Nat.choose (s + 1 + k) k := by
        have heq : s + 1 + (k + 1) = (s + 1 + k) + 1 := by wr_omega
        rw [heq, Nat.choose_succ_succ]
        have h2 : s + 1 + k = s + (k + 1) := by wr_omega
        rw [h2, Nat.succ_eq_add_one, Nat.add_comm]
      rw [h1]
      have ha : Nat.choose (s + (k + 1)) (k + 1) ≤ (s + 1) ^ (k + 1) := ihs
      have hb : Nat.choose (s + 1 + k) k ≤ (s + 2) ^ k := ih (s + 1)
      have hc : (s + 1) ^ (k + 1) + (s + 2) ^ k ≤ (s + 2) ^ (k + 1) := by
        have hpow : (s + 1) ^ k ≤ (s + 2) ^ k := Nat.pow_le_pow_left (by wr_omega) k
        calc (s + 1) ^ (k + 1) + (s + 2) ^ k
            = (s + 1) * (s + 1) ^ k + (s + 2) ^ k := by ring
          _ ≤ (s + 1) * (s + 2) ^ k + (s + 2) ^ k := Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow) _
          _ = (s + 2) ^ (k + 1) := by ring
      have hsucc : s + 1 + 1 = s + 2 := by wr_omega
      rw [hsucc]
      wr_omega

/-- Exact node-count recurrence for Korhonen's Lemma 7.3 branching tree:
when remaining internal-vertex budget is `a` (initially `s`) and remaining boundary-vertex budget
is `b` (initially `k`), the total number of recursive calls is at most
`2 * Nat.choose (a + b + 1) (b + 1) - 1 ≤ 2 * (a + 1) ^ (b + 1)`. -/
def chipTreeMaxNodes (a b : ℕ) : ℕ :=
  2 * Nat.choose (a + b + 1) (b + 1) - 1

theorem chipTreeMaxNodes_step (a b : ℕ) :
    1 + chipTreeMaxNodes a (b + 1) + chipTreeMaxNodes (a + 1) b =
      chipTreeMaxNodes (a + 1) (b + 1) := by
  unfold chipTreeMaxNodes
  have hpos1 : 1 ≤ Nat.choose (a + (b + 1) + 1) (b + 1 + 1) :=
    Nat.choose_pos (by wr_omega)
  have hpos2 : 1 ≤ Nat.choose (a + 1 + b + 1) (b + 1) :=
    Nat.choose_pos (by wr_omega)
  have hpas : Nat.choose (a + 1 + (b + 1) + 1) (b + 1 + 1) =
      Nat.choose (a + (b + 1) + 1) (b + 1 + 1) + Nat.choose (a + 1 + b + 1) (b + 1) := by
    have h1 : a + 1 + (b + 1) + 1 = (a + b + 2) + 1 := by wr_omega
    have h2 : a + (b + 1) + 1 = a + b + 2 := by wr_omega
    have h3 : a + 1 + b + 1 = a + b + 2 := by wr_omega
    rw [h1, h2, h3, Nat.choose_succ_succ, Nat.add_comm]
  wr_omega

theorem chipTreeMaxNodes_le_pow (s k : ℕ) :
    chipTreeMaxNodes s k ≤ 2 * (s + 1) ^ (k + 1) := by
  unfold chipTreeMaxNodes
  have h := choose_add_le_pow s (k + 1)
  have heq : s + (k + 1) = s + k + 1 := by wr_omega
  rw [heq] at h
  wr_omega

/-- Soundness of the branching step in Korhonen's Lemma 7.3 (generalized with pre-seeded
`X₀ ⊆ bd(B)` and forbidden vertex set `F` disjoint from `V(B)`):
if `I ⊆ B ⊆ G.edges`, `X ⊆ bd(B)`, `v ∈ bd(I) \ X`, then EITHER
1. `v ∈ bd(B)` (so `X ∪ {v} ⊆ bd(B)` and `|(X ∪ {v}) \ X₀| = |X \ X₀| + 1`), OR
2. `v ∈ V(B) \ bd(B)` (so `I ∪ inc(v) ⊆ B` and `|V(I) \ bd(I)| < |V(I ∪ inc(v)) \ bd(I ∪ inc(v))|`). -/
theorem localChip_branch_sound {G : HGraph V E} {I B : Finset E} {X X₀ : Finset V} {v : V}
    (hIB : I ⊆ B) (hB : B ⊆ G.edges) (hX : X ⊆ G.bd B) (hX0 : X₀ ⊆ X)
    (hv : v ∈ G.bd I \ X) :
    (v ∈ G.bd B ∧ insert v X ⊆ G.bd B ∧ (insert v X \ X₀).card = (X \ X₀).card + 1) ∨
    (I ∪ G.incEdges v ⊆ B ∧
      (G.edgeVerts I \ G.bd I).card <
        (G.edgeVerts (I ∪ G.incEdges v) \ G.bd (I ∪ G.incEdges v)).card) := by
  have hv_bdI : v ∈ G.bd I := (Finset.mem_sdiff.mp hv).1
  have hv_notX : v ∉ X := (Finset.mem_sdiff.mp hv).2
  by_cases hv_bdB : v ∈ G.bd B
  · left
    refine ⟨hv_bdB, Finset.insert_subset_iff.mpr ⟨hv_bdB, hX⟩, ?_⟩
    have hv_notX0 : v ∉ X₀ := fun h => hv_notX (hX0 h)
    have heq : insert v X \ X₀ = insert v (X \ X₀) := by
      ext u; simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases huv : u = v <;> simp_all
    rw [heq, Finset.card_insert_of_notMem (fun h => hv_notX (Finset.mem_sdiff.mp h).1)]
  · right
    have hinc_sub : G.incEdges v ⊆ B := by
      intro e he
      rw [incEdges, Finset.mem_filter] at he
      by_contra henotB
      have hv_VI : v ∈ G.edgeVerts I := G.bd_subset_edgeVerts (hIB.trans hB) hv_bdI
      obtain ⟨e₁, he₁I, hv₁⟩ := mem_edgeVerts.mp hv_VI
      exact hv_bdB (mem_bd.mpr ⟨⟨e₁, hIB he₁I, hB (hIB he₁I), hv₁⟩, ⟨e, he.1, henotB, he.2⟩⟩)
    refine ⟨Finset.union_subset hIB hinc_sub, ?_⟩
    have hsub_int : G.edgeVerts I \ G.bd I ⊆
        G.edgeVerts (I ∪ G.incEdges v) \ G.bd (I ∪ G.incEdges v) := by
      intro u hu
      rw [Finset.mem_sdiff] at hu ⊢
      refine ⟨G.edgeVerts_mono Finset.subset_union_left hu.1, fun hubd => hu.2 ?_⟩
      obtain ⟨_, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hubd
      obtain ⟨e₁, he₁I, hv₁⟩ := mem_edgeVerts.mp hu.1
      exact mem_bd.mpr ⟨⟨e₁, he₁I, hB (hIB he₁I), hv₁⟩,
        ⟨e₂, he₂G, fun h => he₂not (Finset.mem_union_left _ h), hv₂⟩⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub_int |>.mpr ⟨v, ?_, ?_⟩)
    · refine Finset.mem_sdiff.mpr
        ⟨G.edgeVerts_mono Finset.subset_union_left (G.bd_subset_edgeVerts (hIB.trans hB) hv_bdI), ?_⟩
      intro hvbd'
      obtain ⟨_, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hvbd'
      exact he₂not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he₂G, hv₂⟩))
    · exact fun h => (Finset.mem_sdiff.mp h).2 hv_bdI

end Lemma73

/-! ## Lemma 7.4 (`lem:kwlubalg`) and Claim 7.5 (`lem:kwlubalg:claim1`) -/

section Lemma74

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- A *symmetric non-`k`-well-linkedness witness* of `A`: a bipartition `(B₁, B₂)` of `A` with
`λ(B₁) < λ(A)`, `λ(B₂) < λ(A)`, and `λ(B₁) < k` or `λ(B₂) < k`. Either side may be the one of
order `< k`. Korhonen's proof of Lemma 7.4 minimizes `|V(B₁)|` over
these witnesses. This gives `|V(B₁)| < s` in an `(s, k)`-unbreakable hypergraph: then
`|V(B₁)| ≤ |V(B₂)|`, and if `|V(B₁)| ≥ s`, the side of order `< k` and its complement both have
at least `s` vertices. -/
def IsSymNonKWLWitness (G : HGraph V E) (k : ℕ) (A B₁ B₂ : Finset E) : Prop :=
  B₁ ∪ B₂ = A ∧ Disjoint B₁ B₂ ∧
  G.lam B₁ < G.lam A ∧ G.lam B₂ < G.lam A ∧ (G.lam B₁ < k ∨ G.lam B₂ < k)

theorem isSymNonKWLWitness_iff {G : HGraph V E} {k : ℕ} {A B₁ B₂ : Finset E} :
    G.IsSymNonKWLWitness k A B₁ B₂ ↔
      G.IsNonKWLWitness k A B₁ B₂ ∨ G.IsNonKWLWitness k A B₂ B₁ := by
  unfold IsSymNonKWLWitness IsNonKWLWitness
  constructor
  · rintro ⟨hu, hd, h1, h2, hk1 | hk2⟩
    · exact Or.inl ⟨hu, hd, lt_min h1 hk1, h2⟩
    · exact Or.inr ⟨by rw [Finset.union_comm, hu], hd.symm, lt_min h2 hk2, h1⟩
  · rintro (⟨hu, hd, h1, h2⟩ | ⟨hu, hd, h2, h1⟩)
    · exact ⟨hu, hd, lt_of_lt_of_le h1 (min_le_left _ _), h2,
        Or.inl (lt_of_lt_of_le h1 (min_le_right _ _))⟩
    · exact ⟨by rw [Finset.union_comm, hu], hd.symm, h1, lt_of_lt_of_le h2 (min_le_left _ _),
        Or.inr (lt_of_lt_of_le h2 (min_le_right _ _))⟩

theorem exists_lexMin_symNonKWLWitness {G : HGraph V E} {k : ℕ} {A : Finset E}
    (_hA : A ⊆ G.edges) (hnot : ¬ G.IsKWellLinked k (G.compl A)) :
    ∃ B₁ B₂ : Finset E,
      G.IsSymNonKWLWitness k (G.compl A) B₁ B₂ ∧
      (∀ C₁ C₂ : Finset E, G.IsSymNonKWLWitness k (G.compl A) C₁ C₂ →
        G.lam B₁ + G.lam B₂ ≤ G.lam C₁ + G.lam C₂) ∧
      (∀ C₁ C₂ : Finset E, G.IsSymNonKWLWitness k (G.compl A) C₁ C₂ →
        G.lam B₁ + G.lam B₂ = G.lam C₁ + G.lam C₂ →
        (G.edgeVerts B₁).card < (G.edgeVerts C₁).card ∨
        ((G.edgeVerts B₁).card = (G.edgeVerts C₁).card ∧ B₁.card ≤ C₁.card)) := by
  classical
  have hex : ∃ B₁ B₂ : Finset E, G.IsSymNonKWLWitness k (G.compl A) B₁ B₂ := by
    by_contra h
    apply hnot
    rw [G.isKWellLinked_iff_no_nonKWLWitness]
    rintro ⟨B₁, B₂, hw⟩
    exact h ⟨B₁, B₂, isSymNonKWLWitness_iff.mpr (Or.inl hw)⟩
  let W := (G.compl A).powerset.filter fun B₁ =>
    G.IsSymNonKWLWitness k (G.compl A) B₁ (G.compl A \ B₁)
  have hW_ne : W.Nonempty := by
    obtain ⟨B₁, B₂, hw⟩ := hex
    have hB₁_sub : B₁ ⊆ G.compl A := hw.1 ▸ Finset.subset_union_left
    have hB₂_eq : B₂ = G.compl A \ B₁ := by
      rw [← hw.1, Finset.union_sdiff_cancel_left hw.2.1]
    exact ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB₁_sub, hB₂_eq ▸ hw⟩⟩
  let M1 := G.verts.card + 1
  let M2 := G.edges.card + 1
  let key (B₁ : Finset E) : ℕ :=
    (G.lam B₁ + G.lam (G.compl A \ B₁)) * (M1 * M2) + (G.edgeVerts B₁).card * M2 + B₁.card
  obtain ⟨B₁, hB₁W, hB₁min⟩ := Finset.exists_min_image W key hW_ne
  rw [Finset.mem_filter, Finset.mem_powerset] at hB₁W
  have hkey_le : ∀ C₁ C₂ : Finset E, G.IsSymNonKWLWitness k (G.compl A) C₁ C₂ →
      key B₁ ≤ key C₁ ∧ C₂ = G.compl A \ C₁ := by
    intro C₁ C₂ hC
    have hC₁_sub : C₁ ⊆ G.compl A := hC.1 ▸ Finset.subset_union_left
    have hC₂_eq : C₂ = G.compl A \ C₁ := by
      rw [← hC.1, Finset.union_sdiff_cancel_left hC.2.1]
    have hC₁W : C₁ ∈ W :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC₁_sub, hC₂_eq ▸ hC⟩
    exact ⟨hB₁min C₁ hC₁W, hC₂_eq⟩
  have hlt_M1 : ∀ C ⊆ G.compl A, (G.edgeVerts C).card < M1 := fun C hC =>
    Nat.lt_succ_of_le (Finset.card_le_card (G.edgeVerts_subset_verts (hC.trans (G.compl_subset A))))
  have hlt_M2 : ∀ C ⊆ G.compl A, C.card < M2 := fun C hC =>
    Nat.lt_succ_of_le (Finset.card_le_card (hC.trans (G.compl_subset A)))
  refine ⟨B₁, G.compl A \ B₁, hB₁W.2, fun C₁ C₂ hC => ?_, fun C₁ C₂ hC hsum => ?_⟩
  · obtain ⟨hk, hC₂⟩ := hkey_le C₁ C₂ hC
    have hC₁_sub : C₁ ⊆ G.compl A := hC.1 ▸ Finset.subset_union_left
    have h1 := hlt_M1 B₁ hB₁W.1; have h2 := hlt_M2 B₁ hB₁W.1
    have h3 := hlt_M1 C₁ hC₁_sub; have h4 := hlt_M2 C₁ hC₁_sub
    have hlt_low : (G.edgeVerts C₁).card * M2 + C₁.card < M1 * M2 := by wr_nlinarith
    have hlt_lowB : (G.edgeVerts B₁).card * M2 + B₁.card < M1 * M2 := by wr_nlinarith
    simp only [key] at hk; rw [hC₂]
    by_contra hgt; push Not at hgt
    have : (G.lam C₁ + G.lam (G.compl A \ C₁) + 1) * (M1 * M2) ≤
        (G.lam B₁ + G.lam (G.compl A \ B₁)) * (M1 * M2) := Nat.mul_le_mul_right _ hgt
    wr_nlinarith
  · obtain ⟨hk, hC₂⟩ := hkey_le C₁ C₂ hC
    have hC₁_sub : C₁ ⊆ G.compl A := hC.1 ▸ Finset.subset_union_left
    have h2 := hlt_M2 B₁ hB₁W.1; have h4 := hlt_M2 C₁ hC₁_sub
    simp only [key] at hk; rw [hC₂] at hsum; rw [hsum] at hk
    by_cases hlt : (G.edgeVerts B₁).card < (G.edgeVerts C₁).card
    · exact Or.inl hlt
    · right
      have hge : (G.edgeVerts C₁).card ≤ (G.edgeVerts B₁).card := Nat.le_of_not_lt hlt
      have heq : (G.edgeVerts B₁).card = (G.edgeVerts C₁).card := by wr_nlinarith
      exact ⟨heq, by wr_nlinarith⟩

/-- For a bipartition `(D₁, D₂)` of `Ā` with `A` in a closed set `R`, moving the part of `D₁`
outside `R` to the other side does not raise the order of the other side: all hyperedges outside
`R` lie in `Ā`, and together they have no boundary. -/
lemma lam_compl_sdiff_inter_le {G : HGraph V E} {R : Set E} (hR : G.IsClosedSet R)
    {A D₁ D₂ : Finset E} (hAR : A ⊆ G.edgesIn R) (hu : D₁ ∪ D₂ = G.compl A)
    (hd : Disjoint D₁ D₂) :
    G.lam (G.compl A \ (D₁ ∩ G.edgesIn R)) ≤ G.lam D₂ := by
  wr_set X := G.compl A \ (D₁ ∩ G.edgesIn R)
  have h1 : X ∩ G.edgesIn R = D₂ ∩ G.edgesIn R := by
    ext e
    simp only [X, Finset.mem_inter, Finset.mem_sdiff, ← hu, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1 | h2, hn⟩, he⟩
      · exact absurd ⟨h1, he⟩ hn
      · exact ⟨h2, he⟩
    · rintro ⟨h2, he⟩
      exact ⟨⟨Or.inr h2, fun ⟨h1, _⟩ => Finset.disjoint_left.mp hd h1 h2⟩, he⟩
  have h2 : X \ G.edgesIn R = G.edges \ G.edgesIn R := by
    ext e
    simp only [X, Finset.mem_sdiff, Finset.mem_inter, mem_compl]
    constructor
    · rintro ⟨⟨⟨heG, -⟩, -⟩, he⟩; exact ⟨heG, he⟩
    · rintro ⟨heG, he⟩; exact ⟨⟨⟨heG, fun heA => he (hAR heA)⟩, fun ⟨_, h⟩ => he h⟩, he⟩
  rw [hR.lam_add X, h1, h2, hR.lam_out, add_zero]
  exact hR.lam_inter_le D₂

/-- **Complete structural theorem for Korhonen, Lemma 7.4 (`lem:kwlubalg`) & Claim 7.5
(`lem:kwlubalg:claim1`)**:
Let `R` be a closed set of hyperedges of `G` such that the hyperedges of `G` in `R` form an
`(s, k)`-unbreakable hypergraph, and let `A ⊆ E(G)` lie in `R`. If `Ā` is NOT `k`-well-linked,
there exists a symmetric witness `(B₁, B₂)` of `Ā` such that, setting `X = bd(A) \ bd(B₂)`,
`Z = bd(B₁) ∩ bd(A)`, and `I = (X.biUnion G.incEdges) \ A`:
1. `B₁ ⊆ Ā`, `B₂ = Ā \ B₁`, `|V(B₁)| < s`, `λ(B₁) < λ(A)`, `λ(B₂) < λ(A)`, `λ(B₁) < k ∨ λ(B₂) < k`,
2. both `B̄₁` and `B̄₂` are linked into `A`,
3. `X ⊆ Z ⊆ bd(A)`, `Z ⊆ bd(B₁)`, `Disjoint (V(B₁)) (bd(A) \ Z)`,
4. `|bd(B₁) \ Z| < k` (holds even when `λ(A) > k`!),
5. `I ⊆ B₁`, and every internal component `C` of `B₁` intersects `I` (via Claim 7.5:
   `(bd(C) ∩ X).Nonempty`),
6. `λ(B₁) + λ(B₂)` is the least over all symmetric witnesses of `Ā`.

For `R = E(G)` this is the statement for an `(s, k)`-unbreakable `G`. -/
theorem kwlub_witness_structure_on {G : HGraph V E} {s k : ℕ} {A : Finset E} {R : Set E}
    (hA : A ⊆ G.edges) (hR : G.IsClosedSet R) (hAR : A ⊆ G.edgesIn R)
    (hunbr : G.IsUnbreakableOn R s k)
    (hnot : ¬ G.IsKWellLinked k (G.compl A)) :
    ∃ B₁ B₂ : Finset E,
      let X := G.bd A \ G.bd B₂
      let Z := G.bd B₁ ∩ G.bd A
      let I := X.biUnion G.incEdges \ A
      B₁ ∪ B₂ = G.compl A ∧ Disjoint B₁ B₂ ∧
      (G.edgeVerts B₁).card < s ∧
      G.lam B₁ < G.lam A ∧ G.lam B₂ < G.lam A ∧ (G.lam B₁ < k ∨ G.lam B₂ < k) ∧
      G.IsLinkedInto (G.compl B₁) A ∧ G.IsLinkedInto (G.compl B₂) A ∧
      X ⊆ Z ∧ Z ⊆ G.bd A ∧ Z ⊆ G.bd B₁ ∧
      Disjoint (G.edgeVerts B₁) (G.bd A \ Z) ∧
      (G.bd B₁ \ Z).card < k ∧
      I ⊆ B₁ ∧
      (∀ C : Finset E, G.IsInternalComponent B₁ C → (C ∩ I).Nonempty) ∧
      (∀ C₁ C₂ : Finset E, G.IsSymNonKWLWitness k (G.compl A) C₁ C₂ →
        G.lam B₁ + G.lam B₂ ≤ G.lam C₁ + G.lam C₂) := by
  obtain ⟨B₁, B₂, hw, hminSum, hminLex⟩ := exists_lexMin_symNonKWLWitness hA hnot
  rcases hw with ⟨hu, hd, hl1', hl2', hkor⟩
  have hl1 : G.lam B₁ < G.lam A := by rwa [G.lam_compl] at hl1'
  have hl2 : G.lam B₂ < G.lam A := by rwa [G.lam_compl] at hl2'
  have hB₁_sub : B₁ ⊆ G.compl A := hu ▸ Finset.subset_union_left
  have hB₂_sub : B₂ ⊆ G.compl A := hu ▸ Finset.subset_union_right
  have hB₁_G : B₁ ⊆ G.edges := hB₁_sub.trans (G.compl_subset A)
  have hB₂_G : B₂ ⊆ G.edges := hB₂_sub.trans (G.compl_subset A)
  -- (1) `|V(B₁)| < s`: by unbreakability on `R` and minimization of `|V(B₁)|`.
  wr_set ER := G.edgesIn R with hER
  -- A witness that keeps the sum: the part of one side in `R` against the rest of `Ā`.
  have hmove : ∀ D₁ D₂ : Finset E, D₁ ∪ D₂ = G.compl A → Disjoint D₁ D₂ →
      G.lam D₁ < G.lam (G.compl A) → G.lam D₂ < G.lam (G.compl A) →
      (G.lam D₁ < k ∨ G.lam D₂ < k) →
      G.IsSymNonKWLWitness k (G.compl A) (D₁ ∩ ER) (G.compl A \ (D₁ ∩ ER)) ∧
        G.lam (D₁ ∩ ER) ≤ G.lam D₁ ∧ G.lam (G.compl A \ (D₁ ∩ ER)) ≤ G.lam D₂ := by
    intro D₁ D₂ hDu hDd h1 h2 hk
    have hD₁ : D₁ ∩ ER ⊆ G.compl A := Finset.inter_subset_left.trans (hDu ▸ Finset.subset_union_left)
    have e1 := hR.lam_inter_le D₁
    have e2 := lam_compl_sdiff_inter_le hR hAR hDu hDd
    rw [← hER] at e1 e2
    exact ⟨⟨Finset.union_sdiff_of_subset hD₁, Finset.disjoint_sdiff, by wr_omega, by wr_omega,
      hk.imp (fun h => by wr_omega) (fun h => by wr_omega)⟩, e1, e2⟩
  -- `B₁` lies in `R`: otherwise its part in `R` gives a witness with the same sum and fewer
  -- hyperedges.
  have hB₁R : B₁ ⊆ ER := by
    by_contra hnot
    obtain ⟨hw', e1, e2⟩ := hmove B₁ B₂ hu hd hl1' hl2' hkor
    have hsum := hminSum _ _ hw'
    have hlex := hminLex _ _ hw' (by wr_omega)
    have hV : (G.edgeVerts (B₁ ∩ ER)).card ≤ (G.edgeVerts B₁).card :=
      Finset.card_le_card (G.edgeVerts_mono Finset.inter_subset_left)
    have hc : (B₁ ∩ ER).card < B₁.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
        fun h => hnot (h ▸ Finset.inter_subset_right)⟩)
    rcases hlex with h | ⟨-, h⟩ <;> wr_omega
  -- `|V(B₁)| ≤ |V(B₂ ∩ R)|`: the part of `B₂` in `R` against the rest is a witness with the same
  -- sum.
  have hV1_le : (G.edgeVerts B₁).card ≤ (G.edgeVerts (B₂ ∩ ER)).card := by
    obtain ⟨hw', e1, e2⟩ := hmove B₂ B₁ (by rw [Finset.union_comm, hu]) hd.symm hl2' hl1'
      hkor.symm
    have hsum := hminSum _ _ hw'
    rcases hminLex _ _ hw' (by wr_omega) with h | ⟨h, -⟩ <;> wr_omega
  have hB₂ER : B₂ ∩ ER ⊆ ER := Finset.inter_subset_right
  have hVB1_lt : (G.edgeVerts B₁).card < s := by
    rcases hkor with hk1 | hk2
    · rcases hunbr B₁ hB₁R hk1 with ha | hb
      · exact ha
      · rw [← hER] at hb
        have hsub : B₂ ∩ ER ⊆ ER \ B₁ := fun e he =>
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp he).2,
            fun h1 => Finset.disjoint_left.mp hd h1 (Finset.mem_inter.mp he).1⟩
        have := Finset.card_le_card (G.edgeVerts_mono hsub)
        wr_omega
    · have hk2' : G.lam (B₂ ∩ ER) < k := lt_of_le_of_lt (hR.lam_inter_le B₂) hk2
      rcases hunbr (B₂ ∩ ER) hB₂ER hk2' with ha | hb
      · wr_omega
      · rw [← hER] at hb
        have hsub : B₁ ⊆ ER \ (B₂ ∩ ER) := fun e he =>
          Finset.mem_sdiff.mpr ⟨hB₁R he,
            fun h2 => Finset.disjoint_left.mp hd he (Finset.mem_inter.mp h2).1⟩
        have := Finset.card_le_card (G.edgeVerts_mono hsub)
        wr_omega
  -- (2) Linkedness of `B̄₁` and `B̄₂` into `A` (by Lemma 6.13).
  have hlink : G.IsLinkedInto (G.compl B₁) A ∧ G.IsLinkedInto (G.compl B₂) A := by
    rcases isSymNonKWLWitness_iff.mp ⟨hu, hd, hl1', hl2', hkor⟩ with hw1 | hw2
    · have hmin1 : G.IsMinNonKWLWitness k (G.compl A) B₁ B₂ :=
        ⟨hw1, fun C₁ C₂ hC => hminSum C₁ C₂ (isSymNonKWLWitness_iff.mpr (Or.inl hC))⟩
      simpa [G.compl_compl hA] using hmin1.compl_isLinkedInto (G.compl_subset A)
    · have hmin2 : G.IsMinNonKWLWitness k (G.compl A) B₂ B₁ :=
        ⟨hw2, fun C₁ C₂ hC => by
          have := hminSum C₁ C₂ (isSymNonKWLWitness_iff.mpr (Or.inl hC))
          wr_omega⟩
      have hres := hmin2.compl_isLinkedInto (G.compl_subset A)
      rw [G.compl_compl hA] at hres
      exact ⟨hres.2, hres.1⟩
  -- (3) Boundary inclusions `bd(B₁) ⊆ bd(A) ∪ bd(B₂)` and `X ⊆ Z`.
  let X := G.bd A \ G.bd B₂
  let Z := G.bd B₁ ∩ G.bd A
  let I := X.biUnion G.incEdges \ A
  have hbd1_sub : G.bd B₁ ⊆ G.bd A ∪ G.bd B₂ := by
    intro v hv
    obtain ⟨⟨e₁, he₁B1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notB1, hv₂⟩⟩ := mem_bd.mp hv
    by_cases he₂A : e₂ ∈ A
    · exact Finset.mem_union_left _
        (mem_bd.mpr ⟨⟨e₂, he₂A, he₂G, hv₂⟩, ⟨e₁, he₁G, (mem_compl.mp (hB₁_sub he₁B1)).2, hv₁⟩⟩)
    · have he₂B2 : e₂ ∈ B₂ :=
        (Finset.mem_union.mp (hu.symm ▸ mem_compl.mpr ⟨he₂G, he₂A⟩)).resolve_left he₂notB1
      exact Finset.mem_union_right _
        (mem_bd.mpr ⟨⟨e₂, he₂B2, he₂G, hv₂⟩, ⟨e₁, he₁G, Finset.disjoint_left.mp hd he₁B1, hv₁⟩⟩)
  have hXZ : X ⊆ Z := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    refine Finset.mem_inter.mpr ⟨?_, hv.1⟩
    obtain ⟨⟨e₁, he₁A, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notA, hv₂⟩⟩ := mem_bd.mp hv.1
    have he₂_cA : e₂ ∈ G.compl A := mem_compl.mpr ⟨he₂G, he₂notA⟩
    rcases Finset.mem_union.mp (hu.symm ▸ he₂_cA) with he₂B1 | he₂B2
    · exact mem_bd.mpr ⟨⟨e₂, he₂B1, he₂G, hv₂⟩, ⟨e₁, he₁G, fun h => (mem_compl.mp (hB₁_sub h)).2 he₁A, hv₁⟩⟩
    · exfalso
      exact hv.2 (mem_bd.mpr ⟨⟨e₂, he₂B2, he₂G, hv₂⟩,
        ⟨e₁, he₁G, fun h => (mem_compl.mp (hB₂_sub h)).2 he₁A, hv₁⟩⟩)
  -- `Disjoint (V(B₁)) (bd(A) \ Z)`
  have hdisj_VB1 : Disjoint (G.edgeVerts B₁) (G.bd A \ Z) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_sdiff] at hv2
    obtain ⟨e₁, he₁B1, hv₁⟩ := mem_edgeVerts.mp hv1
    obtain ⟨⟨e₂, he₂A, he₂G, hv₂⟩, _⟩ := mem_bd.mp hv2.1
    have hv_bdB1 : v ∈ G.bd B₁ :=
      mem_bd.mpr ⟨⟨e₁, he₁B1, hB₁_G he₁B1, hv₁⟩,
        ⟨e₂, he₂G, fun h => (mem_compl.mp (hB₁_sub h)).2 he₂A, hv₂⟩⟩
    exact hv2.2 (Finset.mem_inter.mpr ⟨hv_bdB1, hv2.1⟩)
  -- (4) `|bd(B₁) \ Z| < k` (works even when `λ(A) > k`!).
  have hbd_diff_lt : (G.bd B₁ \ Z).card < k := by
    rcases hkor with hk1 | hk2
    · exact lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) hk1
    · have hsub : G.bd B₁ \ Z ⊆ G.bd B₂ := by
        intro v hv
        rw [Finset.mem_sdiff] at hv
        have hvnotA : v ∉ G.bd A := fun h => hv.2 (Finset.mem_inter.mpr ⟨hv.1, h⟩)
        exact (Finset.mem_union.mp (hbd1_sub hv.1)).resolve_left hvnotA
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hk2
  -- (5) `I ⊆ B₁` and Claim 7.5 (`every internal component of B₁ intersects I`).
  have hI_sub : I ⊆ B₁ := by
    intro e he
    rw [Finset.mem_sdiff, Finset.mem_biUnion] at he
    obtain ⟨⟨v, hvX, heinc⟩, henotA⟩ := he
    rw [incEdges, Finset.mem_filter] at heinc
    have he_cA : e ∈ G.compl A := mem_compl.mpr ⟨heinc.1, henotA⟩
    rcases Finset.mem_union.mp (hu.symm ▸ he_cA) with heB1 | heB2
    · exact heB1
    · exfalso
      rw [Finset.mem_sdiff] at hvX
      obtain ⟨⟨e₁, he₁A, he₁G, hv₁⟩, _⟩ := mem_bd.mp hvX.1
      exact hvX.2 (mem_bd.mpr ⟨⟨e, heB2, heinc.1, heinc.2⟩,
        ⟨e₁, he₁G, fun h => (mem_compl.mp (hB₂_sub h)).2 he₁A, hv₁⟩⟩)
  have hclaim75 : ∀ C : Finset E, G.IsInternalComponent B₁ C → (C ∩ I).Nonempty := by
    intro C hC
    -- First show `(G.bd C ∩ X).Nonempty` (Claim 7.5).
    have hbdC_X : (G.bd C ∩ X).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hbdC_sub_B2 : G.bd C ⊆ G.bd B₂ := by
        intro v hv
        have hv1 : v ∈ G.bd B₁ := hC.bd_subset hB₁_G hv
        rcases Finset.mem_union.mp (hbd1_sub hv1) with hvA | hvB2
        · by_contra hvnotB2
          have : v ∈ G.bd C ∩ X :=
            Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hvA, hvnotB2⟩⟩
          rw [hempty] at this; exact Finset.notMem_empty v this
        · exact hvB2
      -- Then `(B₁ \ C, B₂ ∪ C)` contradicts the lex-minimality of `(B₁, B₂)`!
      let B₁' := B₁ \ C
      let B₂' := B₂ ∪ C
      have hu' : B₁' ∪ B₂' = G.compl A := by
        ext e
        simp only [B₁', B₂', Finset.mem_union, Finset.mem_sdiff]
        rw [← hu, Finset.mem_union]
        by_cases heC : e ∈ C
        · simp [heC, hC.1 heC]
        · simp [heC]
      have hd' : Disjoint B₁' B₂' := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        rw [Finset.mem_sdiff] at h1
        rcases Finset.mem_union.mp h2 with hB2 | hC'
        · exact Finset.disjoint_left.mp hd h1.1 hB2
        · exact h1.2 hC'
      have hbd1' : G.bd B₁' ⊆ G.bd B₁ := by
        intro v hv
        obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
        rw [Finset.mem_sdiff] at he₁
        by_cases he₂B1 : e₂ ∈ B₁
        · have he₂C : e₂ ∈ C := by
            by_contra h; exact he₂not (Finset.mem_sdiff.mpr ⟨he₂B1, h⟩)
          have hvC : v ∈ G.bd C := mem_bd.mpr ⟨⟨e₂, he₂C, he₂G, hv₂⟩, ⟨e₁, he₁G, he₁.2, hv₁⟩⟩
          exact hC.bd_subset hB₁_G hvC
        · exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂B1, hv₂⟩⟩
      have hbd2' : G.bd B₂' ⊆ G.bd B₂ := by
        intro v hv
        obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
        rcases Finset.mem_union.mp he₁ with he₁B2 | he₁C
        · exact mem_bd.mpr ⟨⟨e₁, he₁B2, he₁G, hv₁⟩,
            ⟨e₂, he₂G, fun h => he₂not (Finset.mem_union_left _ h), hv₂⟩⟩
        · have he₂notC : e₂ ∉ C := fun h => he₂not (Finset.mem_union_right _ h)
          have hvC : v ∈ G.bd C := mem_bd.mpr ⟨⟨e₁, he₁C, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notC, hv₂⟩⟩
          exact hbdC_sub_B2 hvC
      have hl1_le : G.lam B₁' ≤ G.lam B₁ := Finset.card_le_card hbd1'
      have hl2_le : G.lam B₂' ≤ G.lam B₂ := Finset.card_le_card hbd2'
      have hw' : G.IsSymNonKWLWitness k (G.compl A) B₁' B₂' :=
        ⟨hu', hd', lt_of_le_of_lt hl1_le hl1', lt_of_le_of_lt hl2_le hl2',
          hkor.imp (lt_of_le_of_lt hl1_le) (lt_of_le_of_lt hl2_le)⟩
      have hsum_le := hminSum B₁' B₂' hw'
      have hsum_eq : G.lam B₁ + G.lam B₂ = G.lam B₁' + G.lam B₂' := by wr_omega
      have hV_le : (G.edgeVerts B₁').card ≤ (G.edgeVerts B₁).card :=
        Finset.card_le_card (G.edgeVerts_mono Finset.sdiff_subset)
      have hcard_lt : B₁'.card < B₁.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hC.1 hC.2.1.1)
      rcases hminLex B₁' B₂' hw' hsum_eq with hlt | ⟨_, hle⟩ <;> wr_omega
    obtain ⟨v, hv⟩ := hbdC_X
    rw [Finset.mem_inter] at hv
    obtain ⟨⟨e, heC, heG, hve⟩, _⟩ := mem_bd.mp hv.1
    refine ⟨e, Finset.mem_inter.mpr ⟨heC, Finset.mem_sdiff.mpr ⟨?_, (mem_compl.mp (hB₁_sub (hC.1 heC))).2⟩⟩⟩
    exact Finset.mem_biUnion.mpr ⟨v, hv.2, Finset.mem_filter.mpr ⟨heG, hve⟩⟩
  exact ⟨B₁, B₂, hu, hd, hVB1_lt, hl1, hl2, hkor, hlink.1, hlink.2, hXZ,
    Finset.inter_subset_right, Finset.inter_subset_left, hdisj_VB1, hbd_diff_lt, hI_sub, hclaim75,
    hminSum⟩

/-- **The linkedness in Lemma 7.4** (by Lemma 6.13): a symmetric
witness of `Ā` with the least `λ(C₁) + λ(C₂)` has both complements linked into `A`. -/
theorem symNonKWLWitness_minSum_linked {G : HGraph V E} {k : ℕ} {A C₁ C₂ : Finset E}
    (hA : A ⊆ G.edges) (hC : G.IsSymNonKWLWitness k (G.compl A) C₁ C₂)
    (hmin : ∀ D₁ D₂ : Finset E, G.IsSymNonKWLWitness k (G.compl A) D₁ D₂ →
      G.lam C₁ + G.lam C₂ ≤ G.lam D₁ + G.lam D₂) :
    G.IsLinkedInto (G.compl C₁) A ∧ G.IsLinkedInto (G.compl C₂) A := by
  rcases isSymNonKWLWitness_iff.mp hC with hw1 | hw2
  · have hmin1 : G.IsMinNonKWLWitness k (G.compl A) C₁ C₂ :=
      ⟨hw1, fun D₁ D₂ hD => hmin D₁ D₂ (isSymNonKWLWitness_iff.mpr (Or.inl hD))⟩
    simpa [G.compl_compl hA] using hmin1.compl_isLinkedInto (G.compl_subset A)
  · have hmin2 : G.IsMinNonKWLWitness k (G.compl A) C₂ C₁ :=
      ⟨hw2, fun D₁ D₂ hD => by
        have := hmin D₁ D₂ (isSymNonKWLWitness_iff.mpr (Or.inl hD))
        wr_omega⟩
    have hres := hmin2.compl_isLinkedInto (G.compl_subset A)
    rw [G.compl_compl hA] at hres
    exact ⟨hres.2, hres.1⟩

end Lemma74

end HGraph

end MinorDecomp
