module

public import MinorDecomp.TreeDecomp.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 11.2 (Bag ownership) — mathematical part

This file formalizes and proves the structural part of **Lemma 11.2 (Bag ownership)** from
Section 11 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

> In a rooted tree decomposition, a clique is contained in the deepest of its vertices' highest
> bags. An empty clique can use the root. Assign each original edge to any one bag containing its
> ends. The exact torso at a bag consists of its assigned edges and the cliques on its incident
> adhesions.

Following the paper's proof step by step:

1. In any tree rooted at `r`, every nonempty connected induced subtree has a unique highest node
   (minimizing tree distance to `r`), which is an ancestor of every node in the subtree.
2. For any clique `K` (or more generally, any set of vertices whose occurrence subtrees meet
   pairwise), the occurrence subtrees have a common node; all their highest nodes lie on its path
   to `r`, and the deepest of those highest nodes lies in every occurrence subtree (the Helly
   property of subtrees of a tree). An empty clique uses the root `r`.
3. For any assignment of each original edge to a bag containing its ends, if the ends of an edge
   occur together in a bag `t` other than its assigned bag `b`, then both ends lie in the first
   adhesion on the tree path from `t` towards `b`. Thus `TreeDecomp.torso G D t` consists
   precisely of the edges assigned to `t` and the cliques on the adhesions incident with `t`.
4. We also characterize parent adhesions via highest bags: for any non-root node `t` with parent
   `p`, `B_t ∩ B_p = {v ∈ B_t | highestBag v ≠ t}`. This connects the mathematical statement to
   the linear-time WordRAM algorithm in `MinorDecomp/TreeDecomp/BagOwnershipAlgo.lean`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Paths, depths, and highest nodes in rooted trees -/

section RootedTree

variable {V : Type*} {T : SimpleGraph V}

/-- The unique path between `u` and `v` in a tree `T`. -/
noncomputable def treePath (hT : T.IsTree) (u v : V) : T.Walk u v :=
  Classical.choose (hT.existsUnique_path u v)

lemma treePath_isPath (hT : T.IsTree) (u v : V) : (treePath hT u v).IsPath :=
  (Classical.choose_spec (hT.existsUnique_path u v)).1

lemma treePath_unique (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    p = treePath hT u v :=
  (Classical.choose_spec (hT.existsUnique_path u v)).2 p hp

lemma treePath_self (hT : T.IsTree) (u : V) : treePath hT u u = .nil :=
  (treePath_unique hT SimpleGraph.Walk.IsPath.nil).symm

/-- In a tree, the unique path length equals the graph distance `T.dist u v`. -/
lemma treePath_length_eq_dist (hT : T.IsTree) (u v : V) :
    (treePath hT u v).length = T.dist u v := by
  classical
  have hreach : T.Reachable u v := hT.connected u v
  obtain ⟨q, hq_len⟩ := hreach.exists_walk_length_eq_dist
  have hpath : q.bypass = treePath hT u v := treePath_unique hT q.bypass_isPath
  have hle : (treePath hT u v).length ≤ T.dist u v := by
    rw [← hpath, ← hq_len]
    exact q.length_bypass_le_length
  have hge : T.dist u v ≤ (treePath hT u v).length := SimpleGraph.dist_le (treePath hT u v)
  omega

lemma treePath_takeUntil (hT : T.IsTree) [DecidableEq V] {a b x : V}
    (hx : x ∈ (treePath hT a b).support) :
    (treePath hT a b).takeUntil x hx = treePath hT a x :=
  treePath_unique hT ((treePath_isPath hT a b).takeUntil hx)

lemma treePath_dropUntil (hT : T.IsTree) [DecidableEq V] {a b x : V}
    (hx : x ∈ (treePath hT a b).support) :
    (treePath hT a b).dropUntil x hx = treePath hT x b :=
  treePath_unique hT ((treePath_isPath hT a b).dropUntil hx)

lemma treePath_split (hT : T.IsTree) [DecidableEq V] {a b x : V}
    (hx : x ∈ (treePath hT a b).support) :
    (treePath hT a x).append (treePath hT x b) = treePath hT a b := by
  rw [← treePath_takeUntil hT hx, ← treePath_dropUntil hT hx]
  exact SimpleGraph.Walk.take_spec (treePath hT a b) hx

lemma dist_add_dist_of_mem_treePath (hT : T.IsTree) {a b x : V}
    (hx : x ∈ (treePath hT a b).support) :
    T.dist a x + T.dist x b = T.dist a b := by
  classical
  rw [← treePath_length_eq_dist hT a x, ← treePath_length_eq_dist hT x b,
      ← treePath_length_eq_dist hT a b, ← SimpleGraph.Walk.length_append, treePath_split hT hx]

lemma dist_le_of_mem_treePath (hT : T.IsTree) {a b x : V}
    (hx : x ∈ (treePath hT a b).support) :
    T.dist a x ≤ T.dist a b := by
  have := dist_add_dist_of_mem_treePath hT hx; omega

lemma eq_of_mem_treePath_of_dist_eq (hT : T.IsTree) {a b x : V}
    (hx : x ∈ (treePath hT a b).support) (hdist : T.dist a x = T.dist a b) :
    x = b := by
  have hadd := dist_add_dist_of_mem_treePath hT hx
  have h0 : T.dist x b = 0 := by omega
  exact (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
    (fun h => h (hT.connected x b))

lemma eq_of_mem_treePath_of_dist_ge (hT : T.IsTree) {a b x : V}
    (hx : x ∈ (treePath hT a b).support) (hdist : T.dist a b ≤ T.dist a x) :
    x = b :=
  eq_of_mem_treePath_of_dist_eq hT hx (le_antisymm (dist_le_of_mem_treePath hT hx) hdist)

/-- Every vertex on the unique tree path between two nodes of a connected induced subgraph `S`
belongs to `S`. -/
lemma treePath_subset_of_connected_induce (hT : T.IsTree) {S : Set V}
    (hS : (T.induce S).Connected) {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ∀ x ∈ (treePath hT a b).support, x ∈ S := by
  classical
  obtain ⟨w⟩ := hS.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let q := w.bypass
  let emb := @SimpleGraph.Embedding.induce V T S
  have hmap_path : (q.map emb.toHom).IsPath :=
    w.bypass_isPath.map emb.injective
  have heq : q.map emb.toHom = treePath hT a b :=
    treePath_unique hT hmap_path
  intro x hx
  have hsupp : (treePath hT a b).support = q.support.map emb.toHom := by
    rw [← heq]
    exact SimpleGraph.Walk.support_map emb.toHom q
  rw [hsupp, List.mem_map] at hx
  rcases hx with ⟨⟨y, hy⟩, _, rfl⟩
  exact hy

/-- Find the first vertex along a path `p : T.Walk r h` that lies in `q.support`. -/
private lemma exists_first_common_on_path [DecidableEq V] {r h t : V}
    (p : T.Walk r h) (q : T.Walk h t) :
    ∃ (c : V) (hcp : c ∈ p.support), c ∈ q.support ∧
      ∀ z ∈ (p.takeUntil c hcp).support, z ∈ q.support → z = c := by
  induction p with
  | @nil a =>
    exact ⟨a, by simp, q.start_mem_support, fun z hz _ => by simpa using hz⟩
  | @cons a x b hadj p' ih =>
    by_cases ha : a ∈ q.support
    · refine ⟨a, by simp, ha, fun z hz _ => ?_⟩
      simpa using hz
    · obtain ⟨c, hcp', hcq, hmin⟩ := ih q
      have hac : a ≠ c := fun h => ha (h ▸ hcq)
      have hcp : c ∈ (SimpleGraph.Walk.cons hadj p').support := by simp [hcp']
      refine ⟨c, hcp, hcq, fun z hz hzq => ?_⟩
      simp only [SimpleGraph.Walk.takeUntil, hac, ↓reduceDIte, SimpleGraph.Walk.support_cons,
        List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact absurd hzq ha
      · exact hmin z hz' hzq

/-- In a tree, for any three vertices `r, h, t`, there is a vertex `c` lying simultaneously on
`treePath r h`, `treePath h t`, and `treePath r t`. -/
private lemma exists_common_on_three_paths (hT : T.IsTree) (r h t : V) :
    ∃ c : V, c ∈ (treePath hT r h).support ∧ c ∈ (treePath hT h t).support ∧
      c ∈ (treePath hT r t).support := by
  classical
  let p := treePath hT r h
  let q := treePath hT h t
  obtain ⟨c, hcp, hcq, hmin⟩ := exists_first_common_on_path p q
  let p₁ := p.takeUntil c hcp
  let q₁ := q.dropUntil c hcq
  have hp₁ : p₁.IsPath := (treePath_isPath hT r h).takeUntil hcp
  have hq₁ : q₁.IsPath := (treePath_isPath hT h t).dropUntil hcq
  have hpath : (p₁.append q₁).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
    rw [List.nodup_append]
    refine ⟨hp₁.support_nodup, hq₁.support_nodup.tail, ?_⟩
    intro x hx₁ y hy₁ hxy
    subst hxy
    have hyq : x ∈ q₁.support := List.mem_of_mem_tail hy₁
    have hxq : x ∈ q.support := SimpleGraph.Walk.support_dropUntil_subset_support q hcq hyq
    have hxc : x = c := hmin x hx₁ hxq
    subst hxc
    have hhead : q₁.support = x :: q₁.support.tail := by
      cases q₁ <;> rfl
    have hnd := hq₁.support_nodup
    rw [hhead, List.nodup_cons] at hnd
    exact hnd.1 hy₁
  have heq : p₁.append q₁ = treePath hT r t := treePath_unique hT hpath
  refine ⟨c, hcp, hcq, ?_⟩
  rw [← heq, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl p₁.end_mem_support

/-- Every minimum-depth node `h` of a connected induced subtree `S` in a rooted tree is an ancestor
of every node `t ∈ S` (lies on `treePath r t`). -/
lemma highest_isAncestor (hT : T.IsTree) (r : V) {S : Set V} (hS : (T.induce S).Connected)
    {h : V} (hh : h ∈ S) (hmin : ∀ t ∈ S, T.dist r h ≤ T.dist r t)
    {t : V} (ht : t ∈ S) :
    h ∈ (treePath hT r t).support := by
  obtain ⟨c, hcp, hcq, hcrt⟩ := exists_common_on_three_paths hT r h t
  have hcS : c ∈ S := treePath_subset_of_connected_induce hT hS hh ht c hcq
  have hle : T.dist r h ≤ T.dist r c := hmin c hcS
  have hch : c = h := eq_of_mem_treePath_of_dist_ge hT hcp hle
  rwa [← hch]

/-- Every nonempty connected induced subtree `S` in a rooted tree has a unique highest node
(minimizing distance to the root `r`). -/
theorem exists_unique_highest_of_connected_induce (hT : T.IsTree) (r : V) {S : Set V}
    (hS : (T.induce S).Connected) :
    ∃! h : V, h ∈ S ∧ ∀ t ∈ S, T.dist r h ≤ T.dist r t := by
  classical
  obtain ⟨⟨t₀, ht₀⟩⟩ := hS.nonempty
  have hex : ∃ d : ℕ, ∃ t ∈ S, T.dist r t = d := ⟨T.dist r t₀, t₀, ht₀, rfl⟩
  let dMin := Nat.find hex
  obtain ⟨h, hhS, hhd⟩ := Nat.find_spec hex
  have hmin : ∀ t ∈ S, T.dist r h ≤ T.dist r t := fun t ht => by
    rw [hhd]
    exact Nat.find_min' hex ⟨t, ht, rfl⟩
  refine ⟨h, ⟨hhS, hmin⟩, ?_⟩
  rintro h' ⟨hh'S, hh'min⟩
  have hanc : h ∈ (treePath hT r h').support := highest_isAncestor hT r hS hhS hmin hh'S
  exact (eq_of_mem_treePath_of_dist_ge hT hanc (hh'min h hhS)).symm

/-- If `a` and `c` both lie on `treePath r b` with `dist r a ≤ dist r c`, then `c` lies on
`treePath a b`. -/
lemma mem_treePath_of_ancestors (hT : T.IsTree) {r a b c : V}
    (ha : a ∈ (treePath hT r b).support) (hc : c ∈ (treePath hT r b).support)
    (hle : T.dist r a ≤ T.dist r c) :
    c ∈ (treePath hT a b).support := by
  classical
  rw [← treePath_split hT ha, SimpleGraph.Walk.mem_support_append_iff] at hc
  rcases hc with hca | hcb
  · have hca_eq : c = a := eq_of_mem_treePath_of_dist_ge hT hca hle
    rw [hca_eq]
    exact (treePath hT a b).start_mem_support
  · exact hcb

/-- If `p` is the parent of `t` (adjacent with `dist r p + 1 = dist r t`), then `p` lies on
`treePath r t`. -/
lemma parent_mem_treePath (hT : T.IsTree) {r p t : V}
    (hadj : T.Adj p t) (hdist : T.dist r p + 1 = T.dist r t) :
    p ∈ (treePath hT r t).support := by
  have ht_not_mem : t ∉ (treePath hT r p).support := by
    intro ht
    have := dist_le_of_mem_treePath hT ht
    omega
  let w : T.Walk r t := (treePath hT r p).append (.cons hadj .nil)
  have hw_path : w.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [w, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.nodup_append, List.nodup_singleton,
      List.mem_singleton, ne_eq, forall_eq]
    exact ⟨(treePath_isPath hT r p).support_nodup, trivial, fun x hx hxt => ht_not_mem (hxt ▸ hx)⟩
  have heq : w = treePath hT r t := treePath_unique hT hw_path
  rw [← heq]
  simp [w, SimpleGraph.Walk.mem_support_append_iff]

/-- For any tree edge `(p, t)` with `p` the parent of `t` (`dist r p + 1 = dist r t`), and any
connected subtree `S` with highest node `h` containing `t`: `p ∈ S ↔ t ≠ h`. -/
lemma parent_mem_iff_ne_highest (hT : T.IsTree) (r : V) {S : Set V} (hS : (T.induce S).Connected)
    {h : V} (hh : h ∈ S) (hmin : ∀ s ∈ S, T.dist r h ≤ T.dist r s)
    {p t : V} (hadj : T.Adj p t) (hdist : T.dist r p + 1 = T.dist r t) (ht : t ∈ S) :
    p ∈ S ↔ t ≠ h := by
  constructor
  · intro hp hEq
    subst hEq
    have := hmin p hp
    omega
  · intro hne
    have hanc : h ∈ (treePath hT r t).support := highest_isAncestor hT r hS hh hmin ht
    have hp_anc : p ∈ (treePath hT r t).support := parent_mem_treePath hT hadj hdist
    have hlt : T.dist r h < T.dist r t := by
      have hle := dist_le_of_mem_treePath hT hanc
      by_contra hnot
      have heq : T.dist r h = T.dist r t := by omega
      exact hne (eq_of_mem_treePath_of_dist_eq hT hanc heq).symm
    have hle : T.dist r h ≤ T.dist r p := by omega
    have hp_on : p ∈ (treePath hT h t).support := mem_treePath_of_ancestors hT hanc hp_anc hle
    exact treePath_subset_of_connected_induce hT hS hh ht p hp_on

end RootedTree

/-! ## Lemma 11.2: Bag ownership -/

section BagOwnership

variable {G : Graph} {D : TreeDecomp}

/-- The unique highest bag (minimizing tree distance to root `r`) containing vertex `v < G.n`. -/
noncomputable def highestBag (hD : D.IsTreeDecomposition G) (r : Fin D.k)
    (v : ℕ) (hv : v < G.n) : Fin D.k :=
  Classical.choose (exists_unique_highest_of_connected_induce hD.2.2.1 r (hD.2.2.2.2.2.2.2 v hv))

lemma highestBag_mem (hD : D.IsTreeDecomposition G) (r : Fin D.k) {v : ℕ} (hv : v < G.n) :
    v ∈ D.bag (highestBag hD r v hv).1 :=
  (Classical.choose_spec
    (exists_unique_highest_of_connected_induce hD.2.2.1 r (hD.2.2.2.2.2.2.2 v hv))).1.1

lemma highestBag_min_dist (hD : D.IsTreeDecomposition G) (r : Fin D.k) {v : ℕ} (hv : v < G.n)
    {t : Fin D.k} (ht : v ∈ D.bag t.1) :
    D.tree.dist r (highestBag hD r v hv) ≤ D.tree.dist r t :=
  (Classical.choose_spec
    (exists_unique_highest_of_connected_induce hD.2.2.1 r (hD.2.2.2.2.2.2.2 v hv))).1.2 t ht

lemma highestBag_eq_iff (hD : D.IsTreeDecomposition G) (r : Fin D.k) {v : ℕ} (hv : v < G.n)
    {t : Fin D.k} :
    t = highestBag hD r v hv ↔
      v ∈ D.bag t.1 ∧ ∀ s : Fin D.k, v ∈ D.bag s.1 → D.tree.dist r t ≤ D.tree.dist r s := by
  constructor
  · rintro rfl
    exact ⟨highestBag_mem hD r hv, fun s hs => highestBag_min_dist hD r hv hs⟩
  · intro ht
    exact (Classical.choose_spec
      (exists_unique_highest_of_connected_induce hD.2.2.1 r (hD.2.2.2.2.2.2.2 v hv))).2 t ht

lemma highestBag_isAncestor (hD : D.IsTreeDecomposition G) (r : Fin D.k) {v : ℕ} (hv : v < G.n)
    {t : Fin D.k} (ht : v ∈ D.bag t.1) :
    highestBag hD r v hv ∈ (treePath hD.2.2.1 r t).support :=
  highest_isAncestor hD.2.2.1 r (hD.2.2.2.2.2.2.2 v hv)
    (highestBag_mem hD r hv) (fun _ hs => highestBag_min_dist hD r hv hs) ht

/-- **Helly / deepest highest bag** (Lemma 11.2):
if `K ⊆ V(G)` is a nonempty set of vertices whose occurrence subtrees meet pairwise, then any
vertex `u* ∈ K` whose highest bag has maximum depth among `{highestBag v | v ∈ K}` has
`K ⊆ D.bag (highestBag u*)`. -/
theorem subset_bag_of_deepest_highestBag (hD : D.IsTreeDecomposition G) (r : Fin D.k)
    {K : Finset ℕ} (hK : ∀ v ∈ K, v < G.n)
    (hpair : ∀ u ∈ K, ∀ v ∈ K, ∃ t : Fin D.k, u ∈ D.bag t.1 ∧ v ∈ D.bag t.1)
    {uStar : ℕ} (huStar : uStar ∈ K)
    (hmax : ∀ v (hv : v ∈ K),
      D.tree.dist r (highestBag hD r v (hK v hv)) ≤
        D.tree.dist r (highestBag hD r uStar (hK uStar huStar))) :
    K ⊆ D.bag (highestBag hD r uStar (hK uStar huStar)).1 := by
  intro v hv
  obtain ⟨t, htu, htv⟩ := hpair uStar huStar v hv
  have hanc_u : highestBag hD r uStar (hK uStar huStar) ∈ (treePath hD.2.2.1 r t).support :=
    highestBag_isAncestor hD r (hK uStar huStar) htu
  have hanc_v : highestBag hD r v (hK v hv) ∈ (treePath hD.2.2.1 r t).support :=
    highestBag_isAncestor hD r (hK v hv) htv
  have hon : highestBag hD r uStar (hK uStar huStar) ∈
      (treePath hD.2.2.1 (highestBag hD r v (hK v hv)) t).support :=
    mem_treePath_of_ancestors hD.2.2.1 hanc_v hanc_u (hmax v hv)
  exact treePath_subset_of_connected_induce hD.2.2.1 (hD.2.2.2.2.2.2.2 v (hK v hv))
    (highestBag_mem hD r (hK v hv)) htv _ hon

/-- Uniqueness of the deepest highest bag for a pairwise-intersecting family `K`: any two vertices
of `K` achieving the maximum highest-bag depth have the exact same highest bag. -/
lemma deepest_highestBag_unique (hD : D.IsTreeDecomposition G) (r : Fin D.k)
    {K : Finset ℕ} (hK : ∀ v ∈ K, v < G.n)
    (hpair : ∀ u ∈ K, ∀ v ∈ K, ∃ t : Fin D.k, u ∈ D.bag t.1 ∧ v ∈ D.bag t.1)
    {u₁ u₂ : ℕ} (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    (hmax₁ : ∀ v (hv : v ∈ K),
      D.tree.dist r (highestBag hD r v (hK v hv)) ≤
        D.tree.dist r (highestBag hD r u₁ (hK u₁ hu₁)))
    (hmax₂ : ∀ v (hv : v ∈ K),
      D.tree.dist r (highestBag hD r v (hK v hv)) ≤
        D.tree.dist r (highestBag hD r u₂ (hK u₂ hu₂))) :
    highestBag hD r u₁ (hK u₁ hu₁) = highestBag hD r u₂ (hK u₂ hu₂) := by
  obtain ⟨t, ht₁, ht₂⟩ := hpair u₁ hu₁ u₂ hu₂
  have hanc₁ := highestBag_isAncestor hD r (hK u₁ hu₁) ht₁
  have hanc₂ := highestBag_isAncestor hD r (hK u₂ hu₂) ht₂
  have hdist_eq : D.tree.dist r (highestBag hD r u₁ (hK u₁ hu₁)) =
      D.tree.dist r (highestBag hD r u₂ (hK u₂ hu₂)) :=
    le_antisymm (hmax₂ u₁ hu₁) (hmax₁ u₂ hu₂)
  have hon := mem_treePath_of_ancestors hD.2.2.1 hanc₁ hanc₂ (le_of_eq hdist_eq)
  have h1 := dist_add_dist_of_mem_treePath hD.2.2.1 hanc₁
  have h2 := dist_add_dist_of_mem_treePath hD.2.2.1 hanc₂
  have h3 := dist_add_dist_of_mem_treePath hD.2.2.1 hon
  have h0 : D.tree.dist (highestBag hD r u₁ (hK u₁ hu₁)) (highestBag hD r u₂ (hK u₂ hu₂)) = 0 := by
    omega
  exact (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
    (fun h => h (hD.2.2.1.connected _ _))

/-- The owner bag of a set `K ⊆ V(G)` in a rooted tree decomposition: the root `r` if `K = ∅`,
and otherwise the deepest of `K`'s vertices' highest bags. -/
noncomputable def cliqueOwner (hD : D.IsTreeDecomposition G) (r : Fin D.k)
    (K : Finset ℕ) (hK : ∀ v ∈ K, v < G.n) : Fin D.k :=
  if hne : K.Nonempty then
    let depthOf : ℕ → ℕ := fun v =>
      if hv : v < G.n then D.tree.dist r (highestBag hD r v hv) else 0
    let uStar := Classical.choose (K.exists_max_image depthOf hne)
    have huStar : uStar ∈ K := (Classical.choose_spec (K.exists_max_image depthOf hne)).1
    highestBag hD r uStar (hK uStar huStar)
  else r

lemma cliqueOwner_empty (hD : D.IsTreeDecomposition G) (r : Fin D.k)
    (hK : ∀ v ∈ (∅ : Finset ℕ), v < G.n) :
    cliqueOwner hD r ∅ hK = r := by
  simp [cliqueOwner]

/-- For a clique `K` of `G` (possibly empty), `K ⊆ D.bag (cliqueOwner hD r K hK)`, and when `K` is
nonempty, `cliqueOwner` is the deepest of its vertices' highest bags. -/
theorem clique_subset_cliqueOwner (hD : D.IsTreeDecomposition G) (r : Fin D.k)
    {K : Finset ℕ} (hK : ∀ v ∈ K, v < G.n)
    (hclq : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.adj.Adj u v) :
    K ⊆ D.bag (cliqueOwner hD r K hK).1 ∧
    (K = ∅ → cliqueOwner hD r K hK = r) ∧
    (∀ u (hu : u ∈ K),
      (∀ v (hv : v ∈ K),
        D.tree.dist r (highestBag hD r v (hK v hv)) ≤
          D.tree.dist r (highestBag hD r u (hK u hu))) →
      cliqueOwner hD r K hK = highestBag hD r u (hK u hu)) := by
  have hpair : ∀ u ∈ K, ∀ v ∈ K, ∃ t : Fin D.k, u ∈ D.bag t.1 ∧ v ∈ D.bag t.1 := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv
      obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 u (hK u hu)
      exact ⟨t, ht, ht⟩
    · rcases (hclq u hu v hv huv).2 with ⟨e, he, hj⟩
      obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e he
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨t, h1 ▸ ht1, h2 ▸ ht2⟩
      · exact ⟨t, h2 ▸ ht2, h1 ▸ ht1⟩
  by_cases hne : K.Nonempty
  · let depthOf : ℕ → ℕ := fun v =>
      if hv : v < G.n then D.tree.dist r (highestBag hD r v hv) else 0
    have hspec := Classical.choose_spec (K.exists_max_image depthOf hne)
    let uStar := Classical.choose (K.exists_max_image depthOf hne)
    have huStar : uStar ∈ K := hspec.1
    have hmaxStar : ∀ v (hv : v ∈ K),
        D.tree.dist r (highestBag hD r v (hK v hv)) ≤
          D.tree.dist r (highestBag hD r uStar (hK uStar huStar)) := by
      intro v hv
      have h := hspec.2 v hv
      have huStar_lt : Classical.choose (K.exists_max_image depthOf hne) < G.n := hK uStar huStar
      simp only [depthOf, hK v hv, huStar_lt, ↓reduceDIte] at h
      exact h
    have hown : cliqueOwner hD r K hK = highestBag hD r uStar (hK uStar huStar) := by
      simp [cliqueOwner, hne, uStar, depthOf]
    refine ⟨?_, fun hemp => absurd hemp hne.ne_empty, ?_⟩
    · rw [hown]
      exact subset_bag_of_deepest_highestBag hD r hK hpair huStar hmaxStar
    · intro u hu hmaxu
      rw [hown]
      exact deepest_highestBag_unique hD r hK hpair huStar hu hmaxStar hmaxu
  · have hemp : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    refine ⟨Finset.empty_subset _, fun _ => cliqueOwner_empty hD r hK, fun u hu => by simp at hu⟩

/-- Characterization of parent adhesions via highest bags: for a tree edge `(p, t)` with
`dist r p + 1 = dist r t`, a vertex `v` lies in `B_t ∩ B_p` iff `v ∈ B_t` and `highestBag v ≠ t`. -/
theorem mem_parent_adhesion_iff (hD : D.IsTreeDecomposition G) (r : Fin D.k)
    {p t : Fin D.k} (hadj : D.tree.Adj p t)
    (hdist : D.tree.dist r p + 1 = D.tree.dist r t) (v : ℕ) :
    v ∈ D.bag t.1 ∩ D.bag p.1 ↔
      ∃ hv : v < G.n, v ∈ D.bag t.1 ∧ highestBag hD r v hv ≠ t := by
  rw [Finset.mem_inter]
  constructor
  · rintro ⟨ht, hp⟩
    have hv : v < G.n := hD.2.2.2.2.1 t v ht
    refine ⟨hv, ht, ?_⟩
    have hiff := parent_mem_iff_ne_highest hD.2.2.1 r (hD.2.2.2.2.2.2.2 v hv)
      (highestBag_mem hD r hv) (fun _ hs => highestBag_min_dist hD r hv hs) hadj hdist ht
    exact (hiff.mp hp).symm
  · rintro ⟨hv, ht, hne⟩
    refine ⟨ht, ?_⟩
    have hiff := parent_mem_iff_ne_highest hD.2.2.1 r (hD.2.2.2.2.2.2.2 v hv)
      (highestBag_mem hD r hv) (fun _ hs => highestBag_min_dist hD r hv hs) hadj hdist ht
    exact hiff.mpr hne.symm

end BagOwnership

end MinorDecomp
