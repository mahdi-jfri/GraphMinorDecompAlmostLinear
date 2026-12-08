module

public import MinorDecomp.Grid.Basic
public import MinorDecomp.TreeDecomp.Basic
public import MinorDecomp.Statement.Graph
import MinorDecomp.TreeDecomp.BagOwnership
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Grid blocks, subtree Helly, and grid bag-order lower bound (Claim 9.A)

This file formalizes and proves the "Grid blocks and bag size" paragraph from Section 9 of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026):

> Say that a vertex set roots a minor model if it meets every branch set. In a grid model, a
> rectangular array of disjoint blocks is itself a grid model: unite each block's branches using
> their grid joins and retain one join across each shared side. If each block meets a set `W`, the
> resulting grid is rooted in `W`. Any host of a `p`-by-`p` grid minor needs a bag of order at
> least `p`. In the host, the union of the branch sets of a row and a column is connected because
> adjacent branches are joined, and every two such crosses meet in their shared branch. Their bag
> subtrees in any tree decomposition of the host are connected and meet pairwise, so they have a
> common node by subtree Helly. Its bag meets every row or every column, since a row and a column
> both missed by the bag would give a cross missed by the bag. Because distinct branch sets are
> disjoint, this bag has at least `p` vertices.

## Main definitions and results
* `MinorModel.IsRootedIn`: a minor model `M` is rooted in `W` when every branch meets `W`.
* `tree_helly`: Helly property for pairwise intersecting connected subtrees of a finite tree.
* `clique_subset_bag_on`: every clique in a subgraph tree decomposition `IsTreeDecompositionOn`
  lies in some bag.
* `grid_minor_bag_card_ge`: any tree decomposition of a host graph containing a `p × p` grid
  minor has a bag of cardinality at least `p`.
-/

namespace MinorDecomp

@[expose] public section

/-- A minor model `M` of `H` in `G` is *rooted in `W`* if every branch meets `W`
(Lemma 9.2). -/
def MinorModel.IsRootedIn (H : Graph) (M : MinorModel) (W : Set ℕ) : Prop :=
  ∀ x < H.n, ∃ v ∈ M.branchSet x, v ∈ W

end

/-! ## Helper: union of connected branches along a connected index set -/

private lemma union_branches_connected {H G : Graph} {M : MinorModel}
    (hM : M.IsModel H G) {I : Finset ℕ} (hI_sub : ∀ x ∈ I, x < H.n)
    (hI_conn : H.IsConnectedSet (I : Set ℕ)) :
    G.IsConnectedSet {v | ∃ x ∈ I, v ∈ M.branchSet x} := by
  let U : Set ℕ := {v | ∃ x ∈ I, v ∈ M.branchSet x}
  obtain ⟨⟨x₀, hx₀⟩⟩ := hI_conn.nonempty
  obtain ⟨⟨v₀, hv₀⟩⟩ := (hM.2.2.2.1 x₀ (hI_sub x₀ hx₀)).nonempty
  refine { nonempty := ⟨⟨v₀, x₀, hx₀, hv₀⟩⟩, preconnected := ?_ }
  -- Helper: any two vertices in the same branch `x ∈ I` are reachable in `G[U]`.
  have hsame : ∀ x (hx : x ∈ I) (a b : ℕ) (ha : a ∈ M.branchSet x) (hb : b ∈ M.branchSet x),
      (G.adj.induce U).Reachable ⟨a, x, hx, ha⟩ ⟨b, x, hx, hb⟩ := by
    intro x hx a b ha hb
    obtain ⟨w⟩ := (hM.2.2.2.1 x (hI_sub x hx)).preconnected ⟨a, ha⟩ ⟨b, hb⟩
    let f : M.branchSet x → U := fun z => ⟨z.1, x, hx, z.2⟩
    exact ⟨w.map ⟨f, fun h => h⟩⟩
  -- Helper: adjacent indices `x, y ∈ I` in `H` have a joining edge in `G[U]`.
  have hadj_step : ∀ {x y : (I : Set ℕ)}, (H.adj.induce (I : Set ℕ)).Adj x y →
      ∀ (a : ℕ) (ha : a ∈ M.branchSet x.1) (b : ℕ) (hb : b ∈ M.branchSet y.1),
      (G.adj.induce U).Reachable ⟨a, x.1, x.2, ha⟩ ⟨b, y.1, y.2, hb⟩ := by
    intro x y hxy a ha b hb
    obtain ⟨hne, e, he, hJ⟩ := hxy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hgm, p, hp, q, hq, hjoin⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
    have hdisj : Disjoint (M.branchSet x.1) (M.branchSet y.1) :=
      hM.2.2.2.2.1 x.1 (hI_sub x.1 x.2) y.1 (hI_sub y.1 y.2) hne
    change p ∈ M.branchSet (H.edges[j]'hj).1 at hp
    change q ∈ M.branchSet (H.edges[j]'hj).2 at hq
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp' : p ∈ M.branchSet x.1 := by simpa [h1] using hp
      have hq' : q ∈ M.branchSet y.1 := by simpa [h2] using hq
      have hpq_ne : p ≠ q := fun h => Set.disjoint_left.mp hdisj hp' (h ▸ hq')
      have hpq : (G.adj.induce U).Adj ⟨p, x.1, x.2, hp'⟩ ⟨q, y.1, y.2, hq'⟩ :=
        ⟨hpq_ne, G.edge ⟨M.edge.getD j 0, hgm⟩, List.getElem_mem hgm, hjoin⟩
      exact (hsame x.1 x.2 a p ha hp').trans (hpq.reachable.trans (hsame y.1 y.2 q b hq' hb))
    · have hp' : p ∈ M.branchSet y.1 := by simpa [h1] using hp
      have hq' : q ∈ M.branchSet x.1 := by simpa [h2] using hq
      have hqp_ne : q ≠ p := fun h => Set.disjoint_left.mp hdisj hq' (h ▸ hp')
      have hqp : (G.adj.induce U).Adj ⟨q, x.1, x.2, hq'⟩ ⟨p, y.1, y.2, hp'⟩ :=
        ⟨hqp_ne, G.edge ⟨M.edge.getD j 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩
      exact (hsame x.1 x.2 a q ha hq').trans (hqp.reachable.trans (hsame y.1 y.2 p b hp' hb))
  -- Induct along a walk in `H[I]`.
  intro ⟨u, xu, hxu, hu⟩ ⟨v, xv, hxv, hv⟩
  obtain ⟨p⟩ := hI_conn.preconnected ⟨xu, hxu⟩ ⟨xv, hxv⟩
  have hwalk : ∀ {a b : (I : Set ℕ)} (q : (H.adj.induce (I : Set ℕ)).Walk a b)
      (u₀ : ℕ) (hu₀ : u₀ ∈ M.branchSet a.1) (v₀ : ℕ) (hv₀ : v₀ ∈ M.branchSet b.1),
      (G.adj.induce U).Reachable ⟨u₀, a.1, a.2, hu₀⟩ ⟨v₀, b.1, b.2, hv₀⟩ := by
    intro a b q
    induction q with
    | @nil a => intro u₀ hu₀ v₀ hv₀; exact hsame a.1 a.2 u₀ v₀ hu₀ hv₀
    | @cons a b c hab rest ih =>
      intro u₀ hu₀ v₀ hv₀
      obtain ⟨⟨w, hw⟩⟩ := (hM.2.2.2.1 b.1 (hI_sub b.1 b.2)).nonempty
      exact (hadj_step hab u₀ hu₀ w hw).trans (ih w hw v₀ hv₀)
  exact hwalk p u hu v hv

public section

/-! ## Subtree Helly and clique-in-bag lemma -/

/-- **Subtree Helly property** (Claim 9.A): in any finite tree `T`, a nonempty finite
family of pairwise intersecting connected subtrees has a common node. -/
theorem tree_helly {V α : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {I : Finset α} (hI : I.Nonempty) (S : α → Set V)
    (hconn : ∀ i ∈ I, (T.induce (S i)).Connected)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, (S i ∩ S j).Nonempty) :
    ∃ t : V, ∀ i ∈ I, t ∈ S i := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  -- For each `i ∈ I`, choose its unique highest node `h i ∈ S i` minimizing `T.dist r`.
  have hex : ∀ i ∈ I, ∃ h ∈ S i, ∀ s ∈ S i, T.dist r h ≤ T.dist r s := fun i hi =>
    let ⟨h, hh, _⟩ := exists_unique_highest_of_connected_induce hT r (hconn i hi)
    ⟨h, hh⟩
  let hiNode (i : α) : V := if h : i ∈ I then (hex i h).choose else r
  have hi_mem : ∀ i ∈ I, hiNode i ∈ S i := fun i hi => by
    simp only [hiNode, hi, ↓reduceDIte]; exact (hex i hi).choose_spec.1
  have hi_min : ∀ i ∈ I, ∀ s ∈ S i, T.dist r (hiNode i) ≤ T.dist r s := fun i hi => by
    simp only [hiNode, hi, ↓reduceDIte]; exact (hex i hi).choose_spec.2
  obtain ⟨iStar, hiStar, hmax⟩ := I.exists_max_image (fun i => T.dist r (hiNode i)) hI
  refine ⟨hiNode iStar, fun j hj => ?_⟩
  obtain ⟨w, hwStar, hwj⟩ := hpair iStar hiStar j hj
  have hancStar : hiNode iStar ∈ (treePath hT r w).support :=
    highest_isAncestor hT r (hconn iStar hiStar) (hi_mem iStar hiStar) (hi_min iStar hiStar) hwStar
  have hancj : hiNode j ∈ (treePath hT r w).support :=
    highest_isAncestor hT r (hconn j hj) (hi_mem j hj) (hi_min j hj) hwj
  have hon : hiNode iStar ∈ (treePath hT (hiNode j) w).support :=
    mem_treePath_of_ancestors hT hancj hancStar (hmax j hj)
  exact treePath_subset_of_connected_induce hT (hconn j hj) (hi_mem j hj) hwj _ hon

/-- Any clique `S ⊆ V` whose pairwise edges all appear in `E` is contained in some bag of any
subgraph tree decomposition `D.IsTreeDecompositionOn V E`. -/
theorem clique_subset_bag_on {V : Finset ℕ} {E : List (ℕ × ℕ)} {D : TreeDecomp}
    (hD : D.IsTreeDecompositionOn V E) {S : Finset ℕ} (hS : S ⊆ V)
    (hclq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∃ e ∈ E, Joins e u v) :
    ∃ t : Fin D.k, S ⊆ D.bag t.1 := by
  by_cases hSe : S.Nonempty
  · have hconn : ∀ u ∈ S, (D.tree.induce {t : Fin D.k | u ∈ D.bag t.1}).Connected :=
      fun u hu => hD.1.2.2.2.2.2.2 u (hS hu)
    have hpair : ∀ u ∈ S, ∀ v ∈ S,
        ({t : Fin D.k | u ∈ D.bag t.1} ∩ {t : Fin D.k | v ∈ D.bag t.1}).Nonempty := by
      intro u hu v hv
      by_cases huv : u = v
      · subst huv
        obtain ⟨t, ht⟩ := hD.1.2.2.2.2.1 u (hS hu)
        exact ⟨t, ht, ht⟩
      · obtain ⟨e, he, hJ⟩ := hclq u hu v hv huv
        obtain ⟨t, ht1, ht2⟩ := hD.1.2.2.2.2.2.1 e he
        rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t, ht1, ht2⟩
        · exact ⟨t, ht2, ht1⟩
    obtain ⟨t, ht⟩ := tree_helly hD.1.2.2.1 hSe (fun u => {t : Fin D.k | u ∈ D.bag t.1}) hconn hpair
    exact ⟨t, fun u hu => ht u hu⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hSe
    subst hSe
    exact ⟨⟨0, TreeDecomp.k_pos_of_isTree hD.1.2.2.1⟩, Finset.empty_subset _⟩

/-! ## Claim 9.A, Part 2: Grid bag-order lower bound -/

/-- The occurrence set of a connected vertex set `X ⊆ V(G)` in a tree decomposition `D` induces
a connected subgraph of `D.tree`. -/
theorem occSet_connected_of_isConnectedSet {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {X : Set ℕ} (hX_sub : ∀ v ∈ X, v < G.n)
    (hX_conn : G.IsConnectedSet X) :
    (D.tree.induce {t : Fin D.k | ∃ v ∈ X, v ∈ D.bag t.1}).Connected := by
  let occ : Set (Fin D.k) := {t : Fin D.k | ∃ v ∈ X, v ∈ D.bag t.1}
  obtain ⟨⟨v₀, hv₀⟩⟩ := hX_conn.nonempty
  obtain ⟨t₀, ht₀⟩ := hD.2.2.2.2.2.1 v₀ (hX_sub v₀ hv₀)
  refine { nonempty := ⟨⟨t₀, v₀, hv₀, ht₀⟩⟩, preconnected := ?_ }
  have hsame : ∀ v (hv : v ∈ X) (s t : Fin D.k) (hs : v ∈ D.bag s.1) (ht : v ∈ D.bag t.1),
      (D.tree.induce occ).Reachable ⟨s, v, hv, hs⟩ ⟨t, v, hv, ht⟩ := by
    intro v hv s t hs ht
    obtain ⟨w⟩ := (hD.2.2.2.2.2.2.2 v (hX_sub v hv)).preconnected ⟨s, hs⟩ ⟨t, ht⟩
    let f : {u : Fin D.k | v ∈ D.bag u.1} → occ := fun z => ⟨z.1, v, hv, z.2⟩
    exact ⟨w.map ⟨f, fun h => h⟩⟩
  intro ⟨s, u, hu, hsu⟩ ⟨t, v, hv, htv⟩
  obtain ⟨p⟩ := hX_conn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have hwalk : ∀ {a b : X} (q : (G.adj.induce X).Walk a b) (s₀ : Fin D.k) (hs₀ : a.1 ∈ D.bag s₀.1)
      (t₀ : Fin D.k) (ht₀ : b.1 ∈ D.bag t₀.1),
      (D.tree.induce occ).Reachable ⟨s₀, a.1, a.2, hs₀⟩ ⟨t₀, b.1, b.2, ht₀⟩ := by
    intro a b q
    induction q with
    | @nil a => intro s₀ hs₀ t₀ ht₀; exact hsame a.1 a.2 s₀ t₀ hs₀ ht₀
    | @cons a b c hab rest ih =>
      intro s₀ hs₀ t₀ ht₀
      obtain ⟨_, e, he, hJ⟩ := hab
      obtain ⟨tMid, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e he
      have hma : a.1 ∈ D.bag tMid.1 := by
        rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
        · simpa [h1] using ht1
        · simpa [h2] using ht2
      have hmb : b.1 ∈ D.bag tMid.1 := by
        rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
        · simpa [h2] using ht2
        · simpa [h1] using ht1
      have hstep : (D.tree.induce occ).Reachable ⟨s₀, a.1, a.2, hs₀⟩ ⟨tMid, a.1, a.2, hma⟩ :=
        hsame a.1 a.2 s₀ tMid hs₀ hma
      have hsame_node : (⟨tMid, a.1, a.2, hma⟩ : occ) = ⟨tMid, b.1, b.2, hmb⟩ := rfl
      exact hstep.trans (hsame_node ▸ ih tMid hmb t₀ ht₀)
  exact hwalk p s hsu t htv

/-- **Claim 9.A (Grid bag-order lower bound)** (Section 9):
Any tree decomposition `D` of a graph `G` containing a `p × p` grid minor (`(grid p p).HasMinor G`)
has a bag of cardinality at least `p`. -/
theorem grid_minor_bag_card_ge {p : ℕ} {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) (hminor : (grid p p).HasMinor G) :
    ∃ t : Fin D.k, p ≤ (D.bag t.1).card := by
  classical
  by_cases hp : p = 0
  · subst hp
    exact ⟨⟨0, TreeDecomp.k_pos_of_isTree hD.2.2.1⟩, Nat.zero_le _⟩
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  obtain ⟨M, hM⟩ := hminor
  -- Row `i`, column `j`, and cross `X_{i, j} = row_i ∪ col_j` in `grid p p`.
  let crossIdx (ij : Fin p × Fin p) : Finset ℕ :=
    ((Finset.range p).image fun c => gridVertex p ij.1.1 c) ∪
    ((Finset.range p).image fun r => gridVertex p r ij.2.1)
  have hcross_sub : ∀ ij : Fin p × Fin p, ∀ x ∈ crossIdx ij, x < (grid p p).n := by
    intro ij x hx
    simp only [crossIdx, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨c, hc, rfl⟩ | ⟨r, hr, rfl⟩
    · exact gridVertex_lt ij.1.2 hc
    · exact gridVertex_lt hr ij.2.2
  have hcross_conn : ∀ ij : Fin p × Fin p, (grid p p).IsConnectedSet (crossIdx ij : Set ℕ) := by
    intro ij
    have hcenter : gridVertex p ij.1.1 ij.2.1 ∈ crossIdx ij :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ij.2.1, Finset.mem_range.mpr ij.2.2, rfl⟩)
    refine { nonempty := ⟨⟨_, hcenter⟩⟩, preconnected := ?_ }
    have hrow_reach : ∀ c (hc : c < p),
        ((grid p p).adj.induce (crossIdx ij : Set ℕ)).Reachable
          ⟨gridVertex p ij.1.1 0, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp_pos, rfl⟩)⟩
          ⟨gridVertex p ij.1.1 c, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, rfl⟩)⟩ := by
      intro c
      induction c with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ c ih =>
        intro hc
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (grid_adj_horiz ij.1.2 hc))
    have hcol_reach : ∀ r (hr : r < p),
        ((grid p p).adj.induce (crossIdx ij : Set ℕ)).Reachable
          ⟨gridVertex p 0 ij.2.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp_pos, rfl⟩)⟩
          ⟨gridVertex p r ij.2.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩)⟩ := by
      intro r
      induction r with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ r ih =>
        intro hr
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (grid_adj_vert hr ij.2.2))
    have hto_center : ∀ u (hu : u ∈ crossIdx ij),
        ((grid p p).adj.induce (crossIdx ij : Set ℕ)).Reachable ⟨u, hu⟩ ⟨_, hcenter⟩ := by
      intro u hu
      simp only [crossIdx, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hu
      rcases hu with ⟨c, hc, rfl⟩ | ⟨r, hr, rfl⟩
      · exact (hrow_reach c hc).symm.trans (hrow_reach ij.2.1 ij.2.2)
      · exact (hcol_reach r hr).symm.trans (hcol_reach ij.1.1 ij.1.2)
    intro ⟨u, hu⟩ ⟨v, hv⟩
    exact (hto_center u hu).trans (hto_center v hv).symm
  -- Lift each cross to `G` via `M`, and take its occurrence subtree in `D`.
  let crossG (ij : Fin p × Fin p) : Set ℕ := {v | ∃ x ∈ crossIdx ij, v ∈ M.branchSet x}
  let occCross (ij : Fin p × Fin p) : Set (Fin D.k) := {t : Fin D.k | ∃ v ∈ crossG ij, v ∈ D.bag t.1}
  have hocc_conn : ∀ ij ∈ (Finset.univ : Finset (Fin p × Fin p)),
      (D.tree.induce (occCross ij)).Connected := by
    intro ij _
    refine occSet_connected_of_isConnectedSet hD ?_ (union_branches_connected hM (hcross_sub ij) (hcross_conn ij))
    rintro v ⟨x, hx, hv⟩
    exact hM.2.2.1 x (hcross_sub ij x hx) v hv
  have hocc_pair : ∀ ij₁ ∈ (Finset.univ : Finset (Fin p × Fin p)),
      ∀ ij₂ ∈ (Finset.univ : Finset (Fin p × Fin p)),
      (occCross ij₁ ∩ occCross ij₂).Nonempty := by
    intro ij₁ _ ij₂ _
    -- Cross `ij₁` and cross `ij₂` meet at branch `(ij₁.1, ij₂.2)`.
    have hpt : gridVertex p ij₁.1.1 ij₂.2.1 < (grid p p).n := gridVertex_lt ij₁.1.2 ij₂.2.2
    obtain ⟨⟨v, hv⟩⟩ := (hM.2.2.2.1 _ hpt).nonempty
    obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 v (hM.2.2.1 _ hpt v hv)
    refine ⟨t, ⟨v, ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ij₂.2.1, Finset.mem_range.mpr ij₂.2.2, rfl⟩), hv⟩, ht⟩,
      ⟨v, ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ij₁.1.1, Finset.mem_range.mpr ij₁.1.2, rfl⟩), hv⟩, ht⟩⟩
  have huniv_ne : (Finset.univ : Finset (Fin p × Fin p)).Nonempty := ⟨(⟨0, hp_pos⟩, ⟨0, hp_pos⟩), Finset.mem_univ _⟩
  obtain ⟨t, ht⟩ := tree_helly hD.2.2.1 huniv_ne occCross hocc_conn hocc_pair
  refine ⟨t, ?_⟩
  -- `D.bag t` meets every row or every column (otherwise a missed row and missed column miss their cross).
  let rowSet (i : Fin p) : Set ℕ := {v | ∃ c < p, v ∈ M.branchSet (gridVertex p i.1 c)}
  let colSet (j : Fin p) : Set ℕ := {v | ∃ r < p, v ∈ M.branchSet (gridVertex p r j.1)}
  have hrow_or_col : (∀ i : Fin p, ∃ v ∈ D.bag t.1, v ∈ rowSet i) ∨
      (∀ j : Fin p, ∃ v ∈ D.bag t.1, v ∈ colSet j) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hnot
    obtain ⟨v, ⟨x, hx, hvx⟩, hvt⟩ := ht (i₀, j₀) (Finset.mem_univ _)
    simp only [crossIdx, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨c, hc, rfl⟩ | ⟨r, hr, rfl⟩
    · exact hi₀ v hvt ⟨c, hc, hvx⟩
    · exact hj₀ v hvt ⟨r, hr, hvx⟩
  rcases hrow_or_col with hrows | hcols
  · choose f hf_bag hf_row using hrows
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hEq
      obtain ⟨c₁, hc₁, hv₁⟩ := hf_row i₁
      obtain ⟨c₂, hc₂, hv₂⟩ := hf_row i₂
      rw [← hEq] at hv₂
      by_contra hne
      have hne_g : gridVertex p i₁.1 c₁ ≠ gridVertex p i₂.1 c₂ := fun h =>
        hne (Fin.ext (gridVertex_inj hc₁ hc₂ h).1)
      exact Set.disjoint_left.mp
        (hM.2.2.2.2.1 _ (gridVertex_lt i₁.2 hc₁) _ (gridVertex_lt i₂.2 hc₂) hne_g) hv₁ hv₂
    calc p = (Finset.univ : Finset (Fin p)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (D.bag t.1).card := Finset.card_le_card (fun v hv => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hf_bag i)
  · choose f hf_bag hf_col using hcols
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hEq
      obtain ⟨r₁, hr₁, hv₁⟩ := hf_col j₁
      obtain ⟨r₂, hr₂, hv₂⟩ := hf_col j₂
      rw [← hEq] at hv₂
      by_contra hne
      have hne_g : gridVertex p r₁ j₁.1 ≠ gridVertex p r₂ j₂.1 := fun h =>
        hne (Fin.ext (gridVertex_inj j₁.2 j₂.2 h).2)
      exact Set.disjoint_left.mp
        (hM.2.2.2.2.1 _ (gridVertex_lt hr₁ j₁.2) _ (gridVertex_lt hr₂ j₂.2) hne_g) hv₁ hv₂
    calc p = (Finset.univ : Finset (Fin p)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (D.bag t.1).card := Finset.card_le_card (fun v hv => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hf_bag j)

end

end MinorDecomp
