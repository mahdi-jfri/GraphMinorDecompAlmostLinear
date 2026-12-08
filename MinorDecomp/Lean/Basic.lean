module

public import MinorDecomp.Lean.TreeBranch
import MinorDecomp.Wram.FastArithHook

/-!
# Inequality `(1)` (`lean_side`) and the weighted centroid (`exists_centroid`)

This file proves the first two structural results of Section 5 ("A linkage condition on the bags")
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026):

* `lean_side`: inequality `(1)` (`eq:lean-side`), stating that for one bag `B` of an `h`-lean
  decomposition and a separation `(X, Y)` of order `s < h`, `min(|B ∩ X|, |B ∩ Y|) ≤ s`.
* `exists_centroid_induced`, `exists_centroid`, and `exists_owner_and_centroid`: the weighted
  centroid walk ("move into a branch carrying more than half the total weight while one exists.
  Such a move cannot reverse"), guaranteeing that every graph component outside the centroid bag
  occurs in one tree branch and carries at most half the total weight.
-/

public section

namespace MinorDecomp

/-! ## Minimum separators on tree paths and inequality `(1)` (`lean_side`) -/

/-- Case `t₁ = t₂` of `h`-leanness: subsets `X₁, X₂` of a single bag `B_t` have no
`(X₁, X₂)`-separator of size `< min(h, |X₁|, |X₂|)`. -/
lemma TreeDecomp.IsLean.no_small_separator_same_bag {G : Graph} {h : ℕ} {D : TreeDecomp}
    (hlean : D.IsLean G h) (t : Fin D.k) {X₁ X₂ S : Finset ℕ}
    (h₁ : X₁ ⊆ D.bag t) (h₂ : X₂ ⊆ D.bag t) (hS : G.IsSeparator X₁ X₂ S) :
    min h (min X₁.card X₂.card) ≤ S.card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨A, hA, _⟩ := hlean.2.2 t t X₁ X₂ h₁ h₂ S hS hlt
  exact D.not_isPathAdhesion_self t A hA

/-- Inequality `(1)` (`eq:lean-side`, Section 5, "A linkage condition on the bags"):
for one bag `B = D.bag t` of an `h`-lean tree decomposition `D` of `G` and a separation `(X, Y)`
of `G` of order `s = (X ∩ Y).card < h`, we have `min (|B ∩ X|) (|B ∩ Y|) ≤ s`.

From Korhonen's separator definition (`TreeDecomp.IsLean`), `X ∩ Y` separates `B ∩ X` from `B ∩ Y`,
so leanness at `t` directly gives `min(h, |B ∩ X|, |B ∩ Y|) ≤ |X ∩ Y|`. -/
theorem lean_side {G : Graph} {h : ℕ} {D : TreeDecomp} (hlean : D.IsLean G h)
    (t : Fin D.k) {X Y : Finset ℕ} (hsep : G.IsSeparation X Y)
    (hs : (X ∩ Y).card < h) :
    min (D.bag t ∩ X).card (D.bag t ∩ Y).card ≤ (X ∩ Y).card := by
  have hXY : G.IsSeparator (D.bag t ∩ X) (D.bag t ∩ Y) (X ∩ Y) :=
    hsep.isSeparator hlean.1.graph_isValid Finset.inter_subset_right Finset.inter_subset_right
  have hbound :=
    hlean.no_small_separator_same_bag t Finset.inter_subset_left Finset.inter_subset_left hXY
  omega

/-! ## The weighted centroid (`exists_centroid`) -/

/-- Branch weights across the two orientations of a tree edge sum to the total weight. -/
lemma TreeDecomp.branchWeightOn_add_symm {U : Finset ℕ} {D : TreeDecomp}
    (hT : D.tree.IsTree) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    {c u : Fin D.k} (hcu : D.tree.Adj c u) :
    D.branchWeightOn U owner wt c u + D.branchWeightOn U owner wt u c = ∑ v ∈ U, wt v := by
  classical
  unfold TreeDecomp.branchWeightOn
  have hfilt :
      U.filter (fun v => owner v ∈ treeBranch D.tree u c) =
        U.filter (fun v => ¬ owner v ∈ treeBranch D.tree c u) := by
    ext v
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => mem_treeBranch_symm_iff_notMem hT hcu (owner v)
  rw [hfilt]
  exact Finset.sum_filter_add_sum_filter_not U (fun v => owner v ∈ treeBranch D.tree c u) wt

/-- Existence of a weighted centroid by the paper's walk (Section 5):
"From any tree node move into a branch carrying more than half the total weight while one exists.
Such a move cannot reverse." -/
lemma exists_centroidOn_of_isTree {U : Finset ℕ} {D : TreeDecomp}
    (hT : D.tree.IsTree) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ) :
    ∃ c : Fin D.k, D.IsCentroidOn U owner wt c := by
  classical
  -- Helper: from any heavy oriented edge `c → u`, walking into strictly smaller heavy branches
  -- terminates at a centroid.
  have hwalk : ∀ m : ℕ, ∀ c u : Fin D.k, D.tree.Adj c u →
      ∑ v ∈ U, wt v < 2 * D.branchWeightOn U owner wt c u →
      (Finset.univ.filter (fun x : Fin D.k => x ∈ treeBranch D.tree c u)).card = m →
      ∃ c' : Fin D.k, D.IsCentroidOn U owner wt c' := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro c u hcu hheavy hcard
      by_cases hu : D.IsCentroidOn U owner wt u
      · exact ⟨u, hu⟩
      · unfold TreeDecomp.IsCentroidOn at hu
        push Not at hu
        obtain ⟨v, huv, hheavy_v⟩ := hu
        -- The walk cannot reverse: the backward branch `u → c` has strictly less than half weight.
        have hne : v ≠ c := by
          rintro rfl
          have hsum := D.branchWeightOn_add_symm (U := U) hT owner wt hcu
          omega
        -- Moving from `c → u` to `u → v` enters a strictly smaller branch (missing `u`).
        have hsub :
            Finset.univ.filter (fun x : Fin D.k => x ∈ treeBranch D.tree u v) ⊂
            Finset.univ.filter (fun x : Fin D.k => x ∈ treeBranch D.tree c u) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨u, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, adj_mem_treeBranch hT hcu⟩
            · intro hu_mem
              exact self_notMem_treeBranch D.tree u v (Finset.mem_filter.mp hu_mem).2
          · intro x hx
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ x, treeBranch_subset_of_adj_ne hT hcu huv hne (Finset.mem_filter.mp hx).2⟩
        have hlt :
            (Finset.univ.filter (fun x : Fin D.k => x ∈ treeBranch D.tree u v)).card < m :=
          hcard ▸ Finset.card_lt_card hsub
        exact ih _ hlt u v huv hheavy_v rfl
  -- Start at any node `c₀` of the tree.
  obtain ⟨c₀⟩ := hT.connected.nonempty
  by_cases hc₀ : D.IsCentroidOn U owner wt c₀
  · exact ⟨c₀, hc₀⟩
  · unfold TreeDecomp.IsCentroidOn at hc₀
    push Not at hc₀
    obtain ⟨u₀, hcu₀, hheavy₀⟩ := hc₀
    exact hwalk _ c₀ u₀ hcu₀ hheavy₀ rfl

/-- At a weighted centroid `c`, every nonempty `H`-connected subset `C ⊆ U \ D.bag c` (where `D`
covers every edge of `H` inside `U`) occurs in one tree branch at `c` and has weight at most half
the total weight on `U`. -/
lemma TreeDecomp.IsCentroidOn.connected_outside_bag_weight_le {U : Finset ℕ} {D : TreeDecomp}
    {H : SimpleGraph ℕ}
    (hT : D.tree.IsTree)
    (hcover : ∀ v ∈ U, ∃ t : Fin D.k, v ∈ D.bag t)
    (hedge : ∀ a ∈ U, ∀ b ∈ U, H.Adj a b → ∃ t : Fin D.k, a ∈ D.bag t ∧ b ∈ D.bag t)
    (hconn : ∀ v ∈ U, (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Connected)
    {owner : ℕ → Fin D.k} {wt : ℕ → ℕ} {c : Fin D.k}
    (hown : D.IsWeightOwnerOn U owner) (hc : D.IsCentroidOn U owner wt c)
    {C : Finset ℕ} (hCU : C ⊆ U) (hdisj : Disjoint C (D.bag c))
    (hne : C.Nonempty) (hCconn : (H.induce (C : Set ℕ)).Connected) :
    ∃ u : Fin D.k, D.tree.Adj c u ∧
      (∀ v ∈ C, ∀ t : Fin D.k, v ∈ D.bag t → t ∈ treeBranch D.tree c u) ∧
      2 * ∑ v ∈ C, wt v ≤ ∑ v ∈ U, wt v := by
  classical
  obtain ⟨u, hcu, hbr⟩ :=
    exists_branch_of_connected_outside_bag hT hcover hedge hconn c hCU hdisj hne hCconn
  refine ⟨u, hcu, hbr, ?_⟩
  have hCsub : C ⊆ U.filter (fun v => owner v ∈ treeBranch D.tree c u) := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨hCU hv, hbr v hv (owner v) (hown v (hCU hv))⟩
  have hsum_le : ∑ v ∈ C, wt v ≤ D.branchWeightOn U owner wt c u := by
    unfold TreeDecomp.branchWeightOn
    exact Finset.sum_le_sum_of_subset hCsub
  have hcent := hc u hcu
  omega

/-- Weighted centroid for a tree decomposition of an induced subgraph `G[U]`: given any vertex
weight assignment `owner` into bags containing each vertex of `U`, there is a centroid node `c`
whose branches each carry at most half the total weight, and every nonempty connected subset
`C ⊆ U \ D.bag c` occurs in one tree branch at `c` and has at most half the total weight. -/
theorem exists_centroid_induced {G : Graph} {U : Finset ℕ} {D : TreeDecomp}
    (hD : D.IsInducedTreeDecomp G U) (owner : ℕ → Fin D.k) (hown : D.IsWeightOwnerOn U owner)
    (wt : ℕ → ℕ) :
    ∃ c : Fin D.k, D.IsCentroidOn U owner wt c ∧
      ∀ C : Finset ℕ, C ⊆ U → Disjoint C (D.bag c) → C.Nonempty →
        (G.adj.induce (C : Set ℕ)).Connected →
        ∃ u : Fin D.k, D.tree.Adj c u ∧
          (∀ v ∈ C, ∀ t : Fin D.k, v ∈ D.bag t → t ∈ treeBranch D.tree c u) ∧
          2 * ∑ v ∈ C, wt v ≤ ∑ v ∈ U, wt v := by
  obtain ⟨c, hc⟩ := exists_centroidOn_of_isTree hD.2.2.1 owner wt
  refine ⟨c, hc, fun C hCU hdisj hne hCconn => ?_⟩
  exact hc.connected_outside_bag_weight_le
    hD.2.2.1 hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2 hown hCU hdisj hne hCconn

/-- Weighted centroid (Section 5, "A linkage condition on the bags"):
assign each vertex's weight to one bag containing it (`owner`); walking into branches carrying
more than half the total weight yields a centroid node `c` such that every connected component
(indeed every nonempty connected vertex set) outside `D.bag c` occurs in one tree branch at `c`
and has at most half the total weight. -/
theorem exists_centroid {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) (owner : ℕ → Fin D.k) (hown : D.IsWeightOwner G owner)
    (wt : ℕ → ℕ) :
    ∃ c : Fin D.k, D.IsCentroid G owner wt c ∧
      ∀ C : Finset ℕ, C ⊆ Finset.range G.n → Disjoint C (D.bag c) → C.Nonempty →
        (G.adj.induce (C : Set ℕ)).Connected →
        ∃ u : Fin D.k, D.tree.Adj c u ∧
          (∀ v ∈ C, ∀ t : Fin D.k, v ∈ D.bag t → t ∈ treeBranch D.tree c u) ∧
          2 * ∑ v ∈ C, wt v ≤ ∑ v ∈ Finset.range G.n, wt v :=
  exists_centroid_induced hD.toInduced owner hown wt

/-- Convenience form of `exists_centroid` that also constructs a bag-owner assignment `owner`
directly from the vertex-cover property of `D.IsTreeDecomposition G`. -/
theorem exists_owner_and_centroid {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) (wt : ℕ → ℕ) :
    ∃ (owner : ℕ → Fin D.k) (c : Fin D.k),
      D.IsWeightOwner G owner ∧ D.IsCentroid G owner wt c ∧
      ∀ C : Finset ℕ, C ⊆ Finset.range G.n → Disjoint C (D.bag c) → C.Nonempty →
        (G.adj.induce (C : Set ℕ)).Connected →
        ∃ u : Fin D.k, D.tree.Adj c u ∧
          (∀ v ∈ C, ∀ t : Fin D.k, v ∈ D.bag t → t ∈ treeBranch D.tree c u) ∧
          2 * ∑ v ∈ C, wt v ≤ ∑ v ∈ Finset.range G.n, wt v := by
  classical
  have hne : Nonempty (Fin D.k) := hD.2.2.1.connected.nonempty
  let owner : ℕ → Fin D.k := fun v =>
    if hv : v < G.n then (hD.2.2.2.2.2.1 v hv).choose else hne.some
  have hown : D.IsWeightOwner G owner := by
    intro v hv
    have hv' : v < G.n := Finset.mem_range.mp hv
    simp only [owner, hv', ↓reduceDIte]
    exact (hD.2.2.2.2.2.1 v hv').choose_spec
  obtain ⟨c, hc, hcomp⟩ := exists_centroid hD owner hown wt
  exact ⟨owner, c, hown, hc, hcomp⟩

end MinorDecomp
