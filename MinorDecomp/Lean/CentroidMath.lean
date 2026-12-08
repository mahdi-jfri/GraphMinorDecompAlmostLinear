module

public import MinorDecomp.Lean.Basic
public import WordRAM.Std.Bfs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical invariants for linear-time weighted centroid computation

This file establishes the graph-theoretic and list-level invariants used by the linear-time
Word RAM centroid algorithm in `MinorDecomp/Lean/Centroid.lean`, formalizing Section 5
("A linkage condition on the bags") of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

> Assign each vertex's weight to one bag containing it. From any tree node move into a branch
> carrying more than half the total weight while one exists. Such a move cannot reverse. […]
> Subtree sums find a centroid in linear time.

Contents:
* `TreeAdj`: relates an adjacency-list function `Tadj : ℕ → List ℕ` (in the format of
  `WordRAM.Std.Adjacency`) to `D.tree`, and proves `TreeAdj.start_le` (`start Tadj D.k ≤ 2 * D.k`)
  via the handshaking lemma on trees.
* `RootedOrder`: topological discovery order `ord` and parent array `par` produced by BFS from
  node `0`, proving that `par u` is the unique neighbour of `u` toward `0`, that children's
  branches partition `treeBranch D.tree (par u) u \ {u}`, and that subtree weights satisfy the
  bottom-up recurrence `subWt_eq_bagWt_add_children`.
* `isCentroid_of_heavy_par_and_no_heavy_child`: termination criterion proving `D.IsCentroid`.
* List-level step functions and invariants for the four linear-time passes (`bagWtList`,
  `trelax`/`tscan`/`TbfsInv`, `subAt`, `degTail`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM.Std

/-! ## Tree adjacency representation and degree-sum bound -/

/-- `Tadj : ℕ → List ℕ` represents the tree `D.tree` without duplicate neighbours. -/
def TreeAdj (D : TreeDecomp) (Tadj : ℕ → List ℕ) : Prop :=
  (∀ u < D.k, ∀ v ∈ Tadj u, v < D.k) ∧
  (∀ u v : Fin D.k, D.tree.Adj u v ↔ v.1 ∈ Tadj u.1) ∧
  (∀ u < D.k, (Tadj u).Nodup)

lemma TreeAdj.start_le {D : TreeDecomp} {Tadj : ℕ → List ℕ}
    (hT : D.tree.IsTree) (hadj : TreeAdj D Tadj) :
    start Tadj D.k ≤ 2 * D.k := by
  classical
  have hlen : ∀ u : Fin D.k, (Tadj u.1).length = D.tree.degree u := by
    intro u
    rw [← List.toFinset_card_of_nodup (hadj.2.2 u.1 u.2), SimpleGraph.degree]
    refine Finset.card_bij (fun v hv => ⟨v, hadj.1 u.1 u.2 v (List.mem_toFinset.mp hv)⟩)
      (fun v hv => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun v hv => ?_)
    · rw [SimpleGraph.mem_neighborFinset]
      exact (hadj.2.1 u ⟨v, hadj.1 u.1 u.2 v (List.mem_toFinset.mp hv)⟩).mpr
        (List.mem_toFinset.mp hv)
    · rw [SimpleGraph.mem_neighborFinset] at hv
      exact ⟨v.1, List.mem_toFinset.mpr ((hadj.2.1 u v).mp hv), Fin.ext rfl⟩
  have hsum_start : start Tadj D.k = ∑ u : Fin D.k, D.tree.degree u := by
    unfold start
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rw [← Fin.sum_univ_eq_sum_range (fun u => (Tadj u).length) D.k]
    exact Finset.sum_congr rfl fun u _ => hlen u
  have hshake := SimpleGraph.sum_degrees_eq_twice_card_edges D.tree
  have hcard_E : D.tree.edgeFinset.card + 1 = D.k := by
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    rw [Nat.card_fin, Nat.card_eq_fintype_card, ← Set.toFinset_card D.tree.edgeSet] at hcard
    simpa [SimpleGraph.edgeFinset] using hcard
  wr_omega

/-! ## Rooted tree order and parent array -/

/-- `ord` is a topological ordering of `Fin D.k` rooted at `0` and `par` maps every non-root node
to an adjacent node occurring strictly earlier in `ord`. -/
structure RootedOrder (D : TreeDecomp) (ord par : List ℕ) : Prop where
  ord_len : ord.length = D.k
  par_len : par.length = D.k
  ord_nodup : ord.Nodup
  ord_lt : ∀ x ∈ ord, x < D.k
  ord_zero : ord.getD 0 0 = 0
  par_zero : par.getD 0 0 = 0
  par_step : ∀ i, 0 < i → i < D.k →
    ∃ j < i, ord.getD j 0 = par.getD (ord.getD i 0) 0 ∧
      ∃ (hu : ord.getD i 0 < D.k) (hp : par.getD (ord.getD i 0) 0 < D.k),
        D.tree.Adj ⟨ord.getD i 0, hu⟩ ⟨par.getD (ord.getD i 0) 0, hp⟩

namespace RootedOrder

lemma k_pos {D : TreeDecomp} (hT : D.tree.IsTree) : 0 < D.k := by
  obtain ⟨u⟩ := hT.connected.nonempty
  exact Nat.pos_of_ne_zero (fun h0 => by have := u.2; wr_omega)

lemma mem_ord {D : TreeDecomp} {ord par : List ℕ} (hR : RootedOrder D ord par)
    (u : Fin D.k) : u.1 ∈ ord := by
  have hsub : ord.toFinset ⊆ Finset.range D.k := fun x hx =>
    Finset.mem_range.mpr (hR.ord_lt x (List.mem_toFinset.mp hx))
  have hcard : ord.toFinset.card = (Finset.range D.k).card := by
    rw [List.toFinset_card_of_nodup hR.ord_nodup, hR.ord_len, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  exact List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr u.2)

lemma idxOf_lt {D : TreeDecomp} {ord par : List ℕ} (hR : RootedOrder D ord par)
    (u : Fin D.k) : ord.idxOf u.1 < D.k := by
  have := List.idxOf_lt_length_of_mem (hR.mem_ord u)
  have := hR.ord_len
  wr_omega

lemma getD_idxOf {D : TreeDecomp} {ord par : List ℕ} (hR : RootedOrder D ord par)
    (u : Fin D.k) : ord.getD (ord.idxOf u.1) 0 = u.1 := by
  have hlt : ord.idxOf u.1 < ord.length := List.idxOf_lt_length_of_mem (hR.mem_ord u)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_idxOf hlt

lemma idxOf_getD {D : TreeDecomp} {ord par : List ℕ} (hR : RootedOrder D ord par)
    {i : ℕ} (hi : i < D.k) : ord.idxOf (ord.getD i 0) = i := by
  have hlt : i < ord.length := hR.ord_len ▸ hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact hR.ord_nodup.idxOf_getElem i hlt

lemma idxOf_zero {D : TreeDecomp} {ord par : List ℕ} (hR : RootedOrder D ord par)
    (hk : 0 < D.k) : ord.idxOf 0 = 0 := by
  have := hR.idxOf_getD hk
  rwa [hR.ord_zero] at this

lemma idxOf_pos_of_ne_zero {D : TreeDecomp} {ord par : List ℕ} (hR : RootedOrder D ord par)
    {u : Fin D.k} (hu : u.1 ≠ 0) : 0 < ord.idxOf u.1 := by
  by_contra h0
  have hidx : ord.idxOf u.1 = 0 := by wr_omega
  have := hR.getD_idxOf u
  rw [hidx, hR.ord_zero] at this
  exact hu this.symm

lemma par_lt {D : TreeDecomp} {ord par : List ℕ} (hR : RootedOrder D ord par)
    (u : Fin D.k) : par.getD u.1 0 < D.k := by
  by_cases hu : u.1 = 0
  · rw [hu, hR.par_zero]; exact Nat.pos_of_ne_zero (fun h0 => by have := u.2; wr_omega)
  · have hpos := hR.idxOf_pos_of_ne_zero hu
    have hlt := hR.idxOf_lt u
    obtain ⟨_, _, _, _, hp, _⟩ := hR.par_step (ord.idxOf u.1) hpos hlt
    rwa [hR.getD_idxOf u] at hp

def parFin {D : TreeDecomp} {ord par : List ℕ} (hR : RootedOrder D ord par)
    (u : Fin D.k) : Fin D.k :=
  ⟨par.getD u.1 0, hR.par_lt u⟩

lemma idxOf_par_lt {D : TreeDecomp} {ord par : List ℕ} (hR : RootedOrder D ord par)
    {u : Fin D.k} (hu : u.1 ≠ 0) :
    ord.idxOf (hR.parFin u).1 < ord.idxOf u.1 := by
  have hpos := hR.idxOf_pos_of_ne_zero hu
  have hlt := hR.idxOf_lt u
  obtain ⟨j, hji, hordj, _, _, _⟩ := hR.par_step (ord.idxOf u.1) hpos hlt
  rw [hR.getD_idxOf u] at hordj
  have hj_lt : j < D.k := by wr_omega
  have hidx := hR.idxOf_getD hj_lt
  rw [hordj] at hidx
  change ord.idxOf (par.getD u.1 0) < ord.idxOf u.1
  wr_omega

lemma adj_parFin {D : TreeDecomp} {ord par : List ℕ} (hR : RootedOrder D ord par)
    {u : Fin D.k} (hu : u.1 ≠ 0) :
    D.tree.Adj u (hR.parFin u) := by
  have hpos := hR.idxOf_pos_of_ne_zero hu
  have hlt := hR.idxOf_lt u
  obtain ⟨_, _, _, hu', hp', hadj⟩ := hR.par_step (ord.idxOf u.1) hpos hlt
  have heq : (⟨ord.getD (ord.idxOf u.1) 0, hu'⟩ : Fin D.k) = u := Fin.ext (hR.getD_idxOf u)
  have hpeq : (⟨par.getD (ord.getD (ord.idxOf u.1) 0) 0, hp'⟩ : Fin D.k) = hR.parFin u :=
    Fin.ext (by dsimp [parFin]; rw [hR.getD_idxOf u])
  rwa [heq, hpeq] at hadj

/-- Every non-root node `u` has root `0` in the tree branch across the edge `(u, par u)`. -/
lemma zero_mem_treeBranch_par {D : TreeDecomp} {ord par : List ℕ}
    (hT : D.tree.IsTree) (hR : RootedOrder D ord par)
    {u : Fin D.k} (hu : u.1 ≠ 0) :
    (⟨0, k_pos hT⟩ : Fin D.k) ∈ treeBranch D.tree u (hR.parFin u) := by
  suffices hgen : ∀ m : ℕ, ∀ u : Fin D.k, ord.idxOf u.1 = m → u.1 ≠ 0 →
      (⟨0, k_pos hT⟩ : Fin D.k) ∈ treeBranch D.tree u (hR.parFin u) by
    exact hgen (ord.idxOf u.1) u rfl hu
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u hm hu
    wr_set p := hR.parFin u
    have hup : D.tree.Adj u p := hR.adj_parFin hu
    by_cases hp0 : p.1 = 0
    · have hp_eq : p = ⟨0, k_pos hT⟩ := Fin.ext hp0
      rw [← hp_eq]
      exact adj_mem_treeBranch hT hup
    · have hlt := hR.idxOf_par_lt hu
      have h0_p := ih (ord.idxOf p.1) (hm ▸ hlt) p rfl hp0
      have hpp_ne : hR.parFin p ≠ u := by
        intro heq
        have hlt2 := hR.idxOf_par_lt hp0
        have hp_def : (hR.parFin u).1 = p.1 := rfl
        rw [heq] at hlt2
        rw [hp_def] at hlt
        wr_omega
      exact treeBranch_subset_of_adj_ne hT hup (hR.adj_parFin hp0) hpp_ne h0_p

/-- Any neighbour `v` of `u` other than `par u` is a child of `u` (i.e., `v ≠ 0` and `par v = u`). -/
lemma parFin_eq_of_adj_ne {D : TreeDecomp} {ord par : List ℕ}
    (hT : D.tree.IsTree) (hR : RootedOrder D ord par)
    {u v : Fin D.k} (huv : D.tree.Adj u v) (hne : v.1 ≠ par.getD u.1 0) :
    v.1 ≠ 0 ∧ par.getD v.1 0 = u.1 := by
  have h0_in_vu : (⟨0, k_pos hT⟩ : Fin D.k) ∈ treeBranch D.tree v u := by
    by_cases hu0 : u.1 = 0
    · have hu_eq : u = ⟨0, k_pos hT⟩ := Fin.ext hu0
      rw [← hu_eq]
      exact adj_mem_treeBranch hT huv.symm
    · have h0_u := hR.zero_mem_treeBranch_par hT hu0
      have hne_fin : hR.parFin u ≠ v := fun h => hne (by rw [← h]; rfl)
      exact treeBranch_subset_of_adj_ne hT huv.symm (hR.adj_parFin hu0) hne_fin h0_u
  have hv0 : v.1 ≠ 0 := by
    intro h0
    have hv_eq : v = ⟨0, k_pos hT⟩ := Fin.ext h0
    rw [← hv_eq] at h0_in_vu
    exact self_notMem_treeBranch D.tree v u h0_in_vu
  refine ⟨hv0, ?_⟩
  by_contra hne_par
  have hp_ne : hR.parFin v ≠ u := fun h => hne_par (by rw [← h]; rfl)
  have h0_vp := hR.zero_mem_treeBranch_par hT hv0
  have h0_uv := treeBranch_subset_of_adj_ne hT huv (hR.adj_parFin hv0) hp_ne h0_vp
  exact notMem_treeBranch_symm h0_in_vu h0_uv

/-- The tree branch of `u` (away from `par u`) is `{u}` plus the disjoint union of the branches of
the children of `u`. -/
lemma mem_subtree_iff {D : TreeDecomp} {ord par : List ℕ}
    (hT : D.tree.IsTree) (hR : RootedOrder D ord par) (u x : Fin D.k) :
    (u.1 = 0 ∨ x ∈ treeBranch D.tree (hR.parFin u) u) ↔
      x = u ∨ ∃ c : Fin D.k, c.1 ≠ 0 ∧ par.getD c.1 0 = u.1 ∧ x ∈ treeBranch D.tree u c := by
  constructor
  · intro hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · right
      obtain ⟨c, huc, hxc⟩ := exists_adj_mem_treeBranch_of_ne hT hxu
      have hc_ne : c.1 ≠ par.getD u.1 0 := by
        intro hc_eq
        rcases hx with hu0 | hx_br
        · rw [hu0, hR.par_zero] at hc_eq
          exact huc.ne (Fin.ext (hu0.trans hc_eq.symm))
        · have hc_fin : c = hR.parFin u := Fin.ext hc_eq
          rw [hc_fin] at hxc
          exact notMem_treeBranch_symm hx_br hxc
      obtain ⟨hc0, hpc⟩ := hR.parFin_eq_of_adj_ne hT huc hc_ne
      exact ⟨c, hc0, hpc, hxc⟩
  · rintro (hxu | ⟨c, hc0, hpc, hxc⟩)
    · subst hxu
      by_cases hu0 : x.1 = 0
      · exact Or.inl hu0
      · exact Or.inr (adj_mem_treeBranch hT (hR.adj_parFin hu0).symm)
    · by_cases hu0 : u.1 = 0
      · exact Or.inl hu0
      · right
        have huc : D.tree.Adj u c := by
          have := hR.adj_parFin hc0
          have hpu : hR.parFin c = u := Fin.ext hpc
          exact (hpu ▸ this).symm
        have hc_ne_par : c ≠ hR.parFin u := by
          intro heq
          have h1 := hR.idxOf_par_lt hc0
          have h2 := hR.idxOf_par_lt hu0
          have hpc' : hR.parFin c = u := Fin.ext hpc
          rw [hpc'] at h1
          rw [← heq] at h2
          wr_omega
        exact treeBranch_subset_of_adj_ne hT (hR.adj_parFin hu0).symm huc hc_ne_par hxc

end RootedOrder

/-! ## Bag weights, subtree weights, and the centroid termination theorem -/

/-- Sum of weights of vertices in `Finset.range n` assigned to bag `t`. -/
def bagWt (n : ℕ) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ v ∈ (Finset.range n).filter (fun v => (owner v).1 = t), wt v

/-- Total weight of all vertices of `G`. -/
def totalWt (G : Graph) (wt : ℕ → ℕ) : ℕ :=
  ∑ v ∈ Finset.range G.n, wt v

/-- Subtree weight rooted at `u`: total weight for `u = 0`, and `branchWeight (par u) u` for
`u ≠ 0`. -/
noncomputable def subWt (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    {ord par : List ℕ} (hR : RootedOrder D ord par) (u : Fin D.k) : ℕ :=
  if u.1 = 0 then totalWt G wt else D.branchWeight G owner wt (hR.parFin u) u

lemma subWt_le_total (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    {ord par : List ℕ} (hR : RootedOrder D ord par) (u : Fin D.k) :
    subWt G D owner wt hR u ≤ totalWt G wt := by
  classical
  unfold subWt totalWt TreeDecomp.branchWeight TreeDecomp.branchWeightOn
  split_ifs
  · exact le_rfl
  · exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma bagWt_le_total (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    (t : ℕ) : bagWt G.n D owner wt t ≤ totalWt G wt :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Bottom-up subtree sum recurrence: `subWt u = bagWt u + ∑_{c child of u} subWt c`. -/
lemma subWt_eq_bagWt_add_children (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    {ord par : List ℕ} (hT : D.tree.IsTree) (hR : RootedOrder D ord par) (u : Fin D.k) :
    subWt G D owner wt hR u =
      bagWt G.n D owner wt u.1 +
        ∑ c ∈ Finset.univ.filter (fun c : Fin D.k => c.1 ≠ 0 ∧ par.getD c.1 0 = u.1),
          subWt G D owner wt hR c := by
  classical
  let children : Finset (Fin D.k) :=
    Finset.univ.filter (fun c : Fin D.k => c.1 ≠ 0 ∧ par.getD c.1 0 = u.1)
  let S_sub : Finset ℕ :=
    (Finset.range G.n).filter (fun v => u.1 = 0 ∨ owner v ∈ treeBranch D.tree (hR.parFin u) u)
  let S_self : Finset ℕ := (Finset.range G.n).filter (fun v => (owner v).1 = u.1)
  let S_ch : Fin D.k → Finset ℕ := fun c =>
    (Finset.range G.n).filter (fun v => owner v ∈ treeBranch D.tree u c)
  have hLHS : subWt G D owner wt hR u = ∑ v ∈ S_sub, wt v := by
    unfold subWt totalWt TreeDecomp.branchWeight TreeDecomp.branchWeightOn
    by_cases hu0 : u.1 = 0
    · simp only [hu0, ↓reduceIte, S_sub, true_or, Finset.filter_true]
    · simp only [hu0, ↓reduceIte, S_sub, false_or]
  have hch_eq : ∀ c ∈ children, subWt G D owner wt hR c = ∑ v ∈ S_ch c, wt v := by
    intro c hc
    obtain ⟨hc0, hpc⟩ := (Finset.mem_filter.mp hc).2
    have hpc_fin : hR.parFin c = u := Fin.ext hpc
    unfold subWt TreeDecomp.branchWeight TreeDecomp.branchWeightOn
    simp only [hc0, ↓reduceIte, hpc_fin, S_ch]
  have hpart : S_sub = S_self ∪ children.biUnion S_ch := by
    ext v
    simp only [S_sub, S_self, S_ch, children, Finset.mem_filter, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv, hmem⟩
      rcases (hR.mem_subtree_iff hT u (owner v)).mp hmem with heq | ⟨c, hc0, hpc, hbr⟩
      · exact Or.inl ⟨hv, congrArg Fin.val heq⟩
      · exact Or.inr ⟨c, ⟨hc0, hpc⟩, hv, hbr⟩
    · rintro (⟨hv, heq⟩ | ⟨c, ⟨hc0, hpc⟩, hv, hbr⟩)
      · exact ⟨hv, (hR.mem_subtree_iff hT u (owner v)).mpr (Or.inl (Fin.ext heq))⟩
      · exact ⟨hv, (hR.mem_subtree_iff hT u (owner v)).mpr (Or.inr ⟨c, hc0, hpc, hbr⟩)⟩
  have hdisj_self : Disjoint S_self (children.biUnion S_ch) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have heq : owner v = u := Fin.ext (Finset.mem_filter.mp hv1).2
    rcases Finset.mem_biUnion.mp hv2 with ⟨c, _, hvc⟩
    have hbr := (Finset.mem_filter.mp hvc).2
    rw [heq] at hbr
    exact self_notMem_treeBranch D.tree u c hbr
  have hdisj_ch : Set.PairwiseDisjoint (children : Set (Fin D.k)) S_ch := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨hc₁0, hpc₁⟩ := (Finset.mem_filter.mp hc₁).2
    obtain ⟨hc₂0, hpc₂⟩ := (Finset.mem_filter.mp hc₂).2
    have huc₁ : D.tree.Adj u c₁ := ((Fin.ext hpc₁ : hR.parFin c₁ = u) ▸ hR.adj_parFin hc₁0).symm
    have huc₂ : D.tree.Adj u c₂ := ((Fin.ext hpc₂ : hR.parFin c₂ = u) ▸ hR.adj_parFin hc₂0).symm
    exact treeBranch_disjoint_of_ne hT huc₁ huc₂ hne
      (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
  rw [hLHS, hpart, Finset.sum_union hdisj_self, Finset.sum_biUnion hdisj_ch]
  exact congrArg (bagWt G.n D owner wt u.1 + ·)
    (Finset.sum_congr rfl fun c hc => (hch_eq c hc).symm)

/-- Termination criterion for the top-down walk: if `c = 0` or `2 * subWt c > total` (so the
upward branch has weight `< total / 2`), and every child `v` of `c` satisfies `2 * subWt v ≤ total`,
then `c` is a weighted centroid of `D` on `G`. -/
lemma isCentroid_of_heavy_par_and_no_heavy_child {G : Graph} {D : TreeDecomp}
    {owner : ℕ → Fin D.k} {wt : ℕ → ℕ} {ord par : List ℕ}
    (hT : D.tree.IsTree) (hR : RootedOrder D ord par) {c : Fin D.k}
    (hup : c.1 = 0 ∨ totalWt G wt < 2 * subWt G D owner wt hR c)
    (hdown : ∀ v : Fin D.k, D.tree.Adj c v → v.1 ≠ par.getD c.1 0 →
      2 * subWt G D owner wt hR v ≤ totalWt G wt) :
    D.IsCentroid G owner wt c := by
  intro v hcv
  by_cases hvpar : v.1 = par.getD c.1 0
  · have hc0 : c.1 ≠ 0 := by
      intro h0
      rw [h0, hR.par_zero] at hvpar
      exact hcv.ne (Fin.ext (h0.trans hvpar.symm))
    have hgt := hup.resolve_left hc0
    have hv_eq : hR.parFin c = v := Fin.ext hvpar.symm
    have hsub_c : subWt G D owner wt hR c = D.branchWeight G owner wt v c := by
      unfold subWt; rw [if_neg hc0, hv_eq]
    have hadd := D.branchWeightOn_add_symm (U := Finset.range G.n) hT owner wt hcv
    change D.branchWeight G owner wt c v + D.branchWeight G owner wt v c = totalWt G wt at hadd
    rw [hsub_c] at hgt
    change 2 * D.branchWeight G owner wt c v ≤ totalWt G wt
    wr_omega
  · obtain ⟨hv0, hpv⟩ := hR.parFin_eq_of_adj_ne hT hcv hvpar
    have hle := hdown v hcv hvpar
    have hpc_eq : hR.parFin v = c := Fin.ext hpv
    have hsub_v : subWt G D owner wt hR v = D.branchWeight G owner wt c v := by
      unfold subWt; rw [if_neg hv0, hpc_eq]
    rw [hsub_v] at hle
    exact hle

/-! ## List invariants for Pass 1 (`bagWtList`) -/

/-- The `k` bag-weight accumulators after processing vertices `0, …, i - 1`. -/
def bagWtList (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range D.k).map fun t => bagWt i D owner wt t

lemma length_bagWtList (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ) (i : ℕ) :
    (bagWtList D owner wt i).length = D.k := by
  simp [bagWtList]

lemma bagWtList_zero (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ) :
    bagWtList D owner wt 0 = List.replicate D.k 0 := by
  refine List.ext_getElem (by simp [bagWtList]) fun t _ _ => ?_
  simp [bagWtList, bagWt]

lemma bagWtList_getElem (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ) (i : ℕ)
    {t : ℕ} (ht : t < (bagWtList D owner wt i).length) :
    (bagWtList D owner wt i)[t] = bagWt i D owner wt t := by
  simp [bagWtList]

lemma bagWt_succ (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ) (i t : ℕ) :
    bagWt (i + 1) D owner wt t =
      bagWt i D owner wt t + if (owner i).1 = t then wt i else 0 := by
  unfold bagWt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp), add_comm]
  · simp

lemma bagWtList_succ (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ) (i : ℕ) :
    (bagWtList D owner wt i).set (owner i).1 (bagWt i D owner wt (owner i).1 + wt i) =
      bagWtList D owner wt (i + 1) := by
  refine List.ext_getElem (by simp [bagWtList]) fun t ht _ => ?_
  simp only [List.length_set, length_bagWtList] at ht
  simp only [bagWtList, List.getElem_set, List.getElem_map, List.getElem_range, bagWt_succ]
  by_cases heq : (owner i).1 = t
  · subst heq; simp
  · simp [heq]

lemma bagWt_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (D : TreeDecomp) (owner : ℕ → Fin D.k)
    (wt : ℕ → ℕ) (t : ℕ) :
    bagWt n₁ D owner wt t ≤ bagWt n₂ D owner wt t :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (Finset.range_mono h))

/-! ## List invariants for Pass 2 (tree BFS producing `RootedOrder`) -/

/-- Relax one edge `u → v` during tree BFS: if `P[v] = k` (unvisited), set `P[v] := u` and push
`v` onto `Qs`. -/
def trelax (k u : ℕ) (st : List ℕ × List ℕ) (v : ℕ) : List ℕ × List ℕ :=
  if st.1.getD v 0 = k then (st.1.set v u, st.2 ++ [v]) else st

/-- Scan a neighbour list `vs` of `u`. -/
def tscan (k u : ℕ) (st : List ℕ × List ℕ) (vs : List ℕ) : List ℕ × List ℕ :=
  vs.foldl (trelax k u) st

/-- Basic well-formedness of parent array `P` and discovery queue `Qs`. -/
structure TGood (k : ℕ) (P Qs : List ℕ) : Prop where
  len : P.length = k
  nodup : Qs.Nodup
  lt : ∀ x ∈ Qs, x < k
  mem_iff : ∀ x < k, x ∈ Qs ↔ P.getD x 0 ≠ k

lemma TGood.length_le {k : ℕ} {P Qs : List ℕ} (hg : TGood k P Qs) : Qs.length ≤ k := by
  have hsub : Qs.toFinset ⊆ Finset.range k := fun x hx =>
    Finset.mem_range.mpr (hg.lt x (List.mem_toFinset.mp hx))
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hg.nodup, Finset.card_range] at this

lemma TGood.length_lt {k v : ℕ} {P Qs : List ℕ} (hg : TGood k P Qs) (hv : v < k)
    (hP : P.getD v 0 = k) : Qs.length < k := by
  have hnot : v ∉ Qs := fun h => (hg.mem_iff v hv).mp h hP
  have hsub : (v :: Qs).toFinset ⊆ Finset.range k := fun x hx => by
    rw [List.mem_toFinset, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Finset.mem_range.mpr hv
    · exact Finset.mem_range.mpr (hg.lt x hx)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hnot, hg.nodup⟩), Finset.card_range,
    List.length_cons] at this
  wr_omega

lemma TGood.relax {k u v : ℕ} {P Qs : List ℕ} (hg : TGood k P Qs) (hu : u < k) (hv : v < k) :
    TGood k (trelax k u (P, Qs) v).1 (trelax k u (P, Qs) v).2 := by
  unfold trelax
  split_ifs with hP
  · have hnot : v ∉ Qs := fun h => (hg.mem_iff v hv).mp h hP
    have hvP : v < P.length := hg.len ▸ hv
    refine ⟨by simp [hg.len],
      List.nodup_append.mpr ⟨hg.nodup, List.nodup_singleton v, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hnot (h ▸ ha)⟩,
      fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hg.lt x hx
      · simp only [List.mem_singleton] at hx; wr_omega
    · by_cases hxv : x = v
      · subst hxv
        have hget : (P.set x u).getD x 0 = u := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; wr_omega),
            Option.getD_some, List.getElem_set_self]
        simp only [List.mem_append, List.mem_singleton, or_true, hget, ne_eq, true_iff]
        exact Nat.ne_of_lt hu
      · have hget : (P.set v u).getD x 0 = P.getD x 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne (Ne.symm hxv)]
        simp only [List.mem_append, List.mem_singleton, hxv, or_false, hget]
        exact hg.mem_iff x hx
  · exact hg

lemma tscan_spec {k u : ℕ} {vs : List ℕ} (hu : u < k) (hvs : ∀ v ∈ vs, v < k) :
    ∀ {P Qs : List ℕ}, TGood k P Qs →
      TGood k (tscan k u (P, Qs) vs).1 (tscan k u (P, Qs) vs).2 ∧
      (∃ new, (tscan k u (P, Qs) vs).2 = Qs ++ new ∧
        (∀ x ∈ new, x ∈ vs ∧ x ∉ Qs) ∧
        (∀ x ∈ new, (tscan k u (P, Qs) vs).1.getD x 0 = u) ∧
        (∀ x, x ∉ new → (tscan k u (P, Qs) vs).1.getD x 0 = P.getD x 0)) ∧
      ∀ y ∈ vs, y ∈ (tscan k u (P, Qs) vs).2 := by
  induction vs with
  | nil =>
    intro P Qs hg
    exact ⟨hg, ⟨[], by simp [tscan], by simp, by simp, fun _ _ => rfl⟩, by simp⟩
  | cons v vs ih =>
    intro P Qs hg
    have hv : v < k := hvs v (by simp)
    have hvs' : ∀ y ∈ vs, y < k := fun y hy => hvs y (by simp [hy])
    have hg1 := hg.relax hu hv
    obtain ⟨hg2, ⟨new, hnew, hnewG, hnewP, hold⟩, hall⟩ := ih hvs' hg1
    have hsc : tscan k u (P, Qs) (v :: vs) = tscan k u (trelax k u (P, Qs) v) vs := rfl
    rw [hsc]
    refine ⟨hg2, ?_, ?_⟩
    · unfold trelax at hnew hnewG hnewP hold ⊢
      split_ifs at hnew hnewG hnewP hold ⊢ with hP
      · have hnot : v ∉ Qs := fun h => (hg.mem_iff v hv).mp h hP
        have hvP : v < P.length := hg.len ▸ hv
        refine ⟨v :: new, by simp [hnew], ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨by simp, hnot⟩
          · obtain ⟨h1, h2⟩ := hnewG x hx
            exact ⟨by simp [h1], fun h => h2 (List.mem_append_left _ h)⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · have : x ∉ new := fun h => (hnewG x h).2 (by simp)
            rw [hold x this, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp; wr_omega), Option.getD_some, List.getElem_set_self]
          · exact hnewP x hx
        · intro x hx
          simp only [List.mem_cons, not_or] at hx
          rw [hold x hx.2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne (Ne.symm hx.1)]
      · refine ⟨new, hnew, fun x hx => ?_, hnewP, hold⟩
        obtain ⟨h1, h2⟩ := hnewG x hx
        exact ⟨by simp [h1], h2⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨new, hnew, -⟩ := (ih hvs' hg1).2.1
        rw [hnew]
        apply List.mem_append_left
        unfold trelax; split_ifs with hP
        · simp
        · exact (hg.mem_iff y hv).mpr hP
      · exact hall y hy

lemma tscan_take_succ {k u : ℕ} {st : List ℕ × List ℕ} {vs : List ℕ} {r : ℕ}
    (hr : r < vs.length) :
    tscan k u st (vs.take (r + 1)) = trelax k u (tscan k u st (vs.take r)) (vs.getD r 0) := by
  simp only [tscan, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getD_eq_getElem?_getD, Option.getD_some]

lemma trelax_pos {k u v : ℕ} {P Qs : List ℕ} (h : P.getD v 0 = k) :
    trelax k u (P, Qs) v = (P.set v u, Qs ++ [v]) := by
  simp only [trelax]; rw [if_pos h]

lemma trelax_neg {k u v : ℕ} {P Qs : List ℕ} (h : P.getD v 0 ≠ k) :
    trelax k u (P, Qs) v = (P, Qs) := by
  simp only [trelax]; rw [if_neg h]

/-- Invariant of tree BFS after scanning `hd` vertices of `Qs`. -/
structure TbfsInv (D : TreeDecomp) (Tadj : ℕ → List ℕ) (hd : ℕ) (Qs P : List ℕ) : Prop where
  good : TGood D.k P Qs
  hd_le : hd ≤ Qs.length
  pos_len : 0 < Qs.length
  ord_zero : Qs.getD 0 0 = 0
  par_zero : P.getD 0 0 = 0
  par_step : ∀ i, 0 < i → i < Qs.length →
    ∃ j < i, Qs.getD j 0 = P.getD (Qs.getD i 0) 0 ∧
      ∃ (hu : Qs.getD i 0 < D.k) (hp : P.getD (Qs.getD i 0) 0 < D.k),
        D.tree.Adj ⟨Qs.getD i 0, hu⟩ ⟨P.getD (Qs.getD i 0) 0, hp⟩
  closed : ∀ x ∈ Qs.take hd, ∀ y ∈ Tadj x, y ∈ Qs

lemma tbfsInv_init {D : TreeDecomp} (Tadj : ℕ → List ℕ) (hk : 0 < D.k) :
    TbfsInv D Tadj 0 [0] (bfsInitD D.k 0) := by
  have h0P : (bfsInitD D.k 0).getD 0 0 = 0 := by
    simp [bfsInitD, List.getD_eq_getElem?_getD, hk]
  refine ⟨⟨by simp [bfsInitD], List.nodup_singleton 0, by simpa using hk, ?_⟩,
    by simp, by simp, rfl, h0P, fun i h1 h2 => by simp at h2; wr_omega, by simp⟩
  intro x hx
  simp only [List.mem_singleton, bfsInitD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hx, Option.map_some, Option.getD_some]
  split_ifs with h <;> wr_omega

lemma TbfsInv.step {D : TreeDecomp} {Tadj : ℕ → List ℕ} {hd : ℕ} {Qs P : List ℕ}
    (hadj : TreeAdj D Tadj) (hi : TbfsInv D Tadj hd Qs P) (hhd : hd < Qs.length) :
    TbfsInv D Tadj (hd + 1)
      (tscan D.k (Qs.getD hd 0) (P, Qs) (Tadj (Qs.getD hd 0))).2
      (tscan D.k (Qs.getD hd 0) (P, Qs) (Tadj (Qs.getD hd 0))).1 := by
  generalize hu : Qs.getD hd 0 = u
  have huQ : u ∈ Qs := by
    rw [← hu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhd, Option.getD_some]
    exact List.getElem_mem hhd
  have huk : u < D.k := hi.good.lt u huQ
  have htake : Qs.take (hd + 1) = Qs.take hd ++ [u] := by
    rw [← hu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhd, Option.getD_some,
      List.take_add_one, List.getElem?_eq_getElem hhd]
    rfl
  obtain ⟨hg', ⟨new, hnew, hnewG, hnewP, hold⟩, hall⟩ :=
    tscan_spec huk (hadj.1 u huk) hi.good
  generalize hS : tscan D.k u (P, Qs) (Tadj u) = S at hg' hnew hnewP hold hall
  obtain ⟨P', Q'⟩ := S
  simp only at hg' hnew hnewP hold hall ⊢
  subst hnew
  have hkeep : ∀ v ∈ Qs, P'.getD v 0 = P.getD v 0 := fun v hv =>
    hold v fun h => (hnewG v h).2 hv
  have h0Q : 0 ∈ Qs := by
    rw [← hi.ord_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.pos_len,
      Option.getD_some]
    exact List.getElem_mem hi.pos_len
  refine ⟨hg', by simp; wr_omega, by simp; wr_omega, ?_, by rw [hkeep 0 h0Q, hi.par_zero], ?_, ?_⟩
  · rw [List.getD_append _ _ _ _ hi.pos_len, hi.ord_zero]
  · intro i hi1 hi2
    by_cases hlt : i < Qs.length
    · rw [List.getD_append _ _ _ _ hlt]
      have hqiQ : Qs.getD i 0 ∈ Qs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      rw [hkeep _ hqiQ]
      obtain ⟨j, hji, hj_eq, hu', hp', hadj'⟩ := hi.par_step i hi1 hlt
      exact ⟨j, hji, by rw [List.getD_append _ _ _ _ (by wr_omega), hj_eq], hu', hp', hadj'⟩
    · have hge : Qs.length ≤ i := by wr_omega
      have hnew_lt : i - Qs.length < new.length := by simp at hi2; wr_omega
      rw [List.getD_append_right _ _ _ _ hge]
      wr_set v := new.getD (i - Qs.length) 0
      have hv_new : v ∈ new := by
        dsimp only [v]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnew_lt, Option.getD_some]
        exact List.getElem_mem hnew_lt
      have hPv : P'.getD v 0 = u := hnewP v hv_new
      have hvk : v < D.k := hadj.1 u huk v (hnewG v hv_new).1
      have huv : D.tree.Adj ⟨v, hvk⟩ ⟨u, huk⟩ :=
        ((hadj.2.1 ⟨u, huk⟩ ⟨v, hvk⟩).mpr (hnewG v hv_new).1).symm
      refine ⟨hd, by wr_omega, ?_, hvk, by rw [hPv]; exact huk, ?_⟩
      · rw [List.getD_append _ _ _ _ hhd, hu, hPv]
      · have hpeq : (⟨P'.getD v 0, by rw [hPv]; exact huk⟩ : Fin D.k) = ⟨u, huk⟩ := Fin.ext hPv
        rwa [hpeq]
  · intro x hx y hy
    rw [List.take_append_of_le_length (by wr_omega), htake] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (hi.closed x hx y hy)
    · simp only [List.mem_singleton] at hx; subst hx
      exact hall y hy

/-- When BFS finishes on a tree, every node was discovered and `(Qs, P)` is a `RootedOrder`. -/
lemma TbfsInv.toRootedOrder {D : TreeDecomp} {Tadj : ℕ → List ℕ} {Qs P : List ℕ}
    (hT : D.tree.IsTree) (hadj : TreeAdj D Tadj)
    (hi : TbfsInv D Tadj Qs.length Qs P) :
    Qs.length = D.k ∧ RootedOrder D Qs P := by
  have hall : ∀ u : Fin D.k, u.1 ∈ Qs := by
    intro u
    have h0Q : (⟨0, RootedOrder.k_pos hT⟩ : Fin D.k).1 ∈ Qs := by
      change 0 ∈ Qs
      rw [← hi.ord_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.pos_len,
        Option.getD_some]
      exact List.getElem_mem hi.pos_len
    obtain ⟨w⟩ := hT.connected ⟨0, RootedOrder.k_pos hT⟩ u
    have hpush : ∀ {a b : Fin D.k} (w : D.tree.Walk a b), a.1 ∈ Qs → b.1 ∈ Qs := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons x y d hxy _ ih =>
        intro hx
        have hy : y.1 ∈ Qs := hi.closed x.1 (by rwa [List.take_length]) y.1 ((hadj.2.1 x y).mp hxy)
        exact ih hy
    exact hpush w h0Q
  have hlen : Qs.length = D.k := by
    have hsub : Finset.range D.k ⊆ Qs.toFinset := fun x hx =>
      List.mem_toFinset.mpr (hall ⟨x, Finset.mem_range.mp hx⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup hi.good.nodup] at hle
    have hge := hi.good.length_le
    wr_omega
  refine ⟨hlen, ⟨hlen, hi.good.len, hi.good.nodup, hi.good.lt, hi.ord_zero, hi.par_zero, ?_⟩⟩
  intro i h1 h2
  exact hi.par_step i h1 (by wr_omega)

lemma qcells_eq_of_length {k : ℕ} {Qs : List ℕ} (h : Qs.length = k) :
    qcells k Qs = Qs := by
  refine List.ext_getElem (by simp [qcells, h]) fun i hi _ => ?_
  simp only [qcells, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega), Option.getD_some]

/-! ## List invariants for Pass 3 (bottom-up subtree sums `subAt`) -/

/-- Partial subtree sums after processing `ord[i], ord[i + 1], …, ord[k - 1]` bottom-up. -/
noncomputable def subAt (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    {ord par : List ℕ} (hR : RootedOrder D ord par) (i : ℕ) : List ℕ :=
  (List.range D.k).map fun t =>
    bagWt G.n D owner wt t +
      ∑ c ∈ Finset.univ.filter (fun c : Fin D.k =>
        c.1 ≠ 0 ∧ par.getD c.1 0 = t ∧ i ≤ ord.idxOf c.1),
        subWt G D owner wt hR c

lemma length_subAt (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    {ord par : List ℕ} (hR : RootedOrder D ord par) (i : ℕ) :
    (subAt G D owner wt hR i).length = D.k := by
  simp [subAt]

lemma subAt_getElem (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    {ord par : List ℕ} (hR : RootedOrder D ord par) (i : ℕ)
    {t : ℕ} (ht : t < (subAt G D owner wt hR i).length) :
    (subAt G D owner wt hR i)[t] =
      bagWt G.n D owner wt t +
        ∑ c ∈ Finset.univ.filter (fun c : Fin D.k =>
          c.1 ≠ 0 ∧ par.getD c.1 0 = t ∧ i ≤ ord.idxOf c.1),
          subWt G D owner wt hR c := by
  simp [subAt]

lemma subAt_k (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    {ord par : List ℕ} (hR : RootedOrder D ord par) :
    subAt G D owner wt hR D.k = bagWtList D owner wt G.n := by
  refine List.ext_getElem (by simp [subAt, bagWtList]) fun t ht _ => ?_
  simp only [subAt, bagWtList, List.getElem_map, List.getElem_range]
  have hempty : Finset.univ.filter (fun c : Fin D.k =>
      c.1 ≠ 0 ∧ par.getD c.1 0 = t ∧ D.k ≤ ord.idxOf c.1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro c _ ⟨_, _, hge⟩
    have := hR.idxOf_lt c
    wr_omega
  rw [hempty, Finset.sum_empty, add_zero]

lemma subAt_getElem_le_subWt (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    {ord par : List ℕ} (hT : D.tree.IsTree) (hR : RootedOrder D ord par) (i : ℕ)
    (u : Fin D.k) :
    (subAt G D owner wt hR i).getD u.1 0 ≤ subWt G D owner wt hR u := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_subAt]; exact u.2),
    Option.getD_some, subAt_getElem, subWt_eq_bagWt_add_children G D owner wt hT hR u]
  apply Nat.add_le_add_left
  exact Finset.sum_le_sum_of_subset fun c hc => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨hc.1, hc.2.1⟩

lemma subAt_getElem_eq_subWt_of_le (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    {ord par : List ℕ} (hT : D.tree.IsTree) (hR : RootedOrder D ord par) {i : ℕ}
    {u : Fin D.k} (hle : i ≤ ord.idxOf u.1 + 1) :
    (subAt G D owner wt hR i).getD u.1 0 = subWt G D owner wt hR u := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_subAt]; exact u.2),
    Option.getD_some, subAt_getElem, subWt_eq_bagWt_add_children G D owner wt hT hR u]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩
  · rintro ⟨hc0, hpc⟩
    have hlt := hR.idxOf_par_lt hc0
    change ord.idxOf (par.getD c.1 0) < ord.idxOf c.1 at hlt
    rw [hpc] at hlt
    exact ⟨hc0, hpc, by wr_omega⟩

lemma subAt_one_getElem (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    {ord par : List ℕ} (hT : D.tree.IsTree) (hR : RootedOrder D ord par) (u : Fin D.k) :
    (subAt G D owner wt hR 1).getD u.1 0 = subWt G D owner wt hR u :=
  subAt_getElem_eq_subWt_of_le G D owner wt hT hR (by wr_omega)

lemma subAt_step (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) (wt : ℕ → ℕ)
    {ord par : List ℕ} (hT : D.tree.IsTree) (hR : RootedOrder D ord par)
    {j : ℕ} (hj1 : 0 < j) (hj2 : j < D.k) :
    let u := ord.getD j 0
    let p := par.getD u 0
    (subAt G D owner wt hR (j + 1)).set p
      ((subAt G D owner wt hR (j + 1)).getD p 0 + (subAt G D owner wt hR (j + 1)).getD u 0) =
      subAt G D owner wt hR j := by
  intro u p
  have hu_lt : u < D.k := by
    dsimp only [u]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hR.ord_len]; exact hj2),
      Option.getD_some]
    exact hR.ord_lt _ (List.getElem_mem _)
  let uF : Fin D.k := ⟨u, hu_lt⟩
  have hidx_u : ord.idxOf uF.1 = j := hR.idxOf_getD hj2
  have hu0 : uF.1 ≠ 0 := by
    intro h0
    have := hR.idxOf_zero (RootedOrder.k_pos hT)
    rw [← h0, hidx_u] at this
    wr_omega
  have hp_lt : p < D.k := hR.par_lt uF
  have hu_val : (subAt G D owner wt hR (j + 1)).getD u 0 = subWt G D owner wt hR uF :=
    subAt_getElem_eq_subWt_of_le G D owner wt hT hR (i := j + 1) (u := uF) (by wr_omega)
  refine List.ext_getElem (by simp [subAt]) fun t ht _ => ?_
  simp only [List.length_set, length_subAt] at ht
  simp only [List.getElem_set]
  by_cases hpt : p = t
  · subst hpt
    rw [if_pos rfl, hu_val, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_subAt]; exact hp_lt), Option.getD_some,
      subAt_getElem, subAt_getElem]
    let S₁ := Finset.univ.filter (fun c : Fin D.k =>
      c.1 ≠ 0 ∧ par.getD c.1 0 = p ∧ j + 1 ≤ ord.idxOf c.1)
    let S₂ := Finset.univ.filter (fun c : Fin D.k =>
      c.1 ≠ 0 ∧ par.getD c.1 0 = p ∧ j ≤ ord.idxOf c.1)
    have hnot : uF ∉ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, hidx_u]
      wr_omega
    have hins : insert uF S₁ = S₂ := by
      ext c
      simp only [S₁, S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨hu0, rfl, by wr_omega⟩
        · exact ⟨h1, h2, by wr_omega⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hcj : ord.idxOf c.1 = j
        · left
          have h1' := hR.getD_idxOf c
          rw [hcj] at h1'
          exact Fin.ext h1'.symm
        · right; exact ⟨h1, h2, by wr_omega⟩
    change bagWt G.n D owner wt p + ∑ c ∈ S₁, subWt G D owner wt hR c + subWt G D owner wt hR uF =
      bagWt G.n D owner wt p + ∑ c ∈ S₂, subWt G D owner wt hR c
    rw [← hins, Finset.sum_insert hnot]
    ring
  · rw [if_neg hpt, subAt_getElem, subAt_getElem]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by wr_omega⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      by_contra hlt
      have hcj : ord.idxOf c.1 = j := by wr_omega
      have hce : c.1 = u := by
        have := hR.getD_idxOf c
        rw [hcj] at this
        exact this.symm
      exact hpt (by dsimp only [p]; rw [← hce, h2])

/-! ## Degree-tail potential for Pass 4 (`degTail`) -/

/-- Sum of degrees of nodes from position `idx` onward in `ord`. -/
def degTail (Tadj : ℕ → List ℕ) (ord : List ℕ) (idx : ℕ) : ℕ :=
  degsum Tadj (ord.drop idx)

lemma degTail_zero_le {D : TreeDecomp} {Tadj : ℕ → List ℕ} {ord par : List ℕ}
    (hR : RootedOrder D ord par) :
    degTail Tadj ord 0 ≤ start Tadj D.k := by
  unfold degTail
  rw [List.drop_zero]
  exact degsum_le hR.ord_nodup hR.ord_lt

lemma degTail_step_le (Tadj : ℕ → List ℕ) {ord : List ℕ} {idx idx' : ℕ}
    (h1 : idx < idx') (h2 : idx' < ord.length) :
    (Tadj (ord.getD idx 0)).length + degTail Tadj ord idx' ≤ degTail Tadj ord idx := by
  have hlt : idx < ord.length := by wr_omega
  unfold degTail degsum
  rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  apply Nat.add_le_add_left
  have hdd : (ord.drop (idx + 1)).drop (idx' - (idx + 1)) = ord.drop idx' := by
    rw [List.drop_drop]; congr 1; wr_omega
  have hdrop : ord.drop (idx + 1) = (ord.drop (idx + 1)).take (idx' - (idx + 1)) ++
      ord.drop idx' := by
    rw [← hdd, List.take_append_drop]
  rw [hdrop, List.map_append, List.sum_append]
  wr_omega

lemma deg_le_degTail (Tadj : ℕ → List ℕ) {ord : List ℕ} {idx : ℕ} (hlt : idx < ord.length) :
    (Tadj (ord.getD idx 0)).length ≤ degTail Tadj ord idx := by
  unfold degTail degsum
  rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  wr_omega

end MinorDecomp
