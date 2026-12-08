module

public import MinorDecomp.Lean.CliqTD
public import MinorDecomp.Lean.BodlTree
public import MinorDecomp.Lean.SmallLeanTree
import MinorDecomp.Wram.FastArithHook

/-!
# The decomposition of Lemma 5.11

**Korhonen, Lemma 5.11** (`lem:leantdreducetotalsize`): from a `k`-lean tree
decomposition `D` of `G` one gets in `O(‖G‖ + ‖D‖)` time a `k`-lean tree decomposition `D'` of
`G` with `‖D'‖ = O(k |V(G)|)`.

Root the tree at node `0`, with parents `par`. A node `t ≠ 0` is *unnecessary* when its bag lies
inside the bag of its parent. The paper contracts unnecessary nodes into their parents as long as
there is one. This gives the same result as keeping the necessary nodes and joining each
necessary node `t ≠ 0` to the nearest necessary node above it, which is the node `rep(par t)`.

`shrinkTD D ord par rid bo` is this decomposition. Its nodes are the necessary nodes in the order
`ord`, node `i` has the bag `bo (N[i])`, and node `t` is joined to node `rid (par t)`, where
`rid t` is the number of `rep t` (`ShrinkOk` lists what `rid` and `bo` must satisfy). The paper
roots the tree at a node with a non-empty bag. Here the root is node `0` in all cases: the proofs
below do not need the root bag to be non-empty.

* `ShrinkOk.isLean`: `shrinkTD` is a `k`-lean tree decomposition of `G`. The adhesion of the edge
  at a necessary node `t` is `B_t ∩ B_{par t}` (`ShrinkOk.adh_eq`). For leanness, an edge `c`
  of `D` on the `(t₁, t₂)`-path gives a necessary node `y` below `c` on the side of `t₁`
  (`ShrinkOk.exists_low`), and the edge at `y` lies on the path of the new tree.
* `ShrinkOk.encode_le`: the new decomposition has at most `(k + 4)(|V(G)| + 1)` words. Each
  necessary node `t ≠ 0` has a vertex of `B_t` outside `B_{par t}`, and these sets are disjoint.
-/

@[expose] public section

namespace MinorDecomp

open SimpleGraph

/-! ## Subtrees of a rooted tree -/

section Subtree

variable {D : TreeDecomp} {ord par : List ℕ}

lemma RootedOrder.parFin_of_zero (hR : RootedOrder D ord par) {z : Fin D.k} (hz : z.1 = 0) :
    hR.parFin z = z :=
  Fin.ext (show par.getD z.1 0 = z.1 by rw [hz, hR.par_zero])

/-- A node lies in the subtree of its parent. -/
lemma RootedOrder.inSubtree_par (hT : D.tree.IsTree) (hR : RootedOrder D ord par) {u : Fin D.k}
    (hu : u.1 ≠ 0) : hR.InSubtree (hR.parFin u) u :=
  (hR.mem_subtree_iff hT (hR.parFin u) u).mpr
    (Or.inr ⟨u, hu, rfl, adj_mem_treeBranch hT (hR.adj_parFin hu).symm⟩)

/-- Going up from a node `z ≠ y` of the subtree of `y` stays in the subtree of `y`. -/
lemma RootedOrder.inSubtree_parFin_of_ne (hT : D.tree.IsTree) (hR : RootedOrder D ord par)
    {y z : Fin D.k} (hyz : hR.InSubtree y z) (hne : z ≠ y) : hR.InSubtree y (hR.parFin z) := by
  by_cases hz0 : z.1 = 0
  · rw [hR.parFin_of_zero hz0]; exact hyz
  by_contra h
  have hw := hR.mem_support_of_exit hT hyz h (Walk.cons (hR.adj_parFin hz0) Walk.nil)
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw.1 with h1 | h1
  · exact hne h1.symm
  · rw [← h1] at h; exact h (hR.inSubtree_self hT y)

/-- A child `z ≠ x` of a node of the subtree of `x` lies in the subtree of `x`. -/
lemma RootedOrder.inSubtree_of_parFin (hT : D.tree.IsTree) (hR : RootedOrder D ord par)
    {x z : Fin D.k} (hxz : hR.InSubtree x (hR.parFin z)) (hne : z ≠ x) (hz0 : z.1 ≠ 0) :
    hR.InSubtree x z := by
  by_contra h
  have hw := hR.mem_support_of_exit hT hxz h (Walk.cons (hR.adj_parFin hz0).symm Walk.nil)
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  have hx0 : x.1 ≠ 0 := fun h0 => h (Or.inl h0)
  have h3 := hR.idxOf_par_lt hx0
  have h4 := hR.idxOf_par_lt hz0
  rcases hw.1 with h1 | h1
  · rcases hw.2 with h2 | h2
    · rw [h2, ← h1] at h3; wr_omega
    · rw [h2] at h3; rw [← h1] at h4; wr_omega
  · exact hne h1.symm

/-- Subtrees are nested. -/
lemma RootedOrder.inSubtree_trans (hT : D.tree.IsTree) (hR : RootedOrder D ord par)
    {x y z : Fin D.k} (hxy : hR.InSubtree x y) (hyz : hR.InSubtree y z) : hR.InSubtree x z := by
  suffices h : ∀ m, ∀ z : Fin D.k, ord.idxOf z.1 = m → hR.InSubtree y z → hR.InSubtree x z from
    h _ z rfl hyz
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro z hm hyz
    by_cases hzy : z = y
    · rw [hzy]; exact hxy
    have hz0 : z.1 ≠ 0 := by
      intro hz0
      have hy0 : y.1 ≠ 0 := fun hy0 => hzy (Fin.ext (by wr_omega))
      have h1 := hyz.resolve_left hy0
      have h2 := hR.zero_mem_treeBranch_par hT hy0
      rw [show z = ⟨0, RootedOrder.k_pos hT⟩ from Fin.ext hz0] at h1
      exact notMem_treeBranch_symm h2 h1
    have hp := hR.inSubtree_parFin_of_ne hT hyz hzy
    have hlt := hR.idxOf_par_lt hz0
    have h2 := ih _ (by wr_omega) _ rfl hp
    by_cases hzx : z = x
    · rw [hzx]; exact hR.inSubtree_self hT x
    · exact hR.inSubtree_of_parFin hT h2 hzx hz0

/-- A node of the subtree of `x` comes at or after `x` in `ord`. -/
lemma RootedOrder.idxOf_le_of_inSubtree (hT : D.tree.IsTree) (hR : RootedOrder D ord par)
    {x y : Fin D.k} (hxy : hR.InSubtree x y) : ord.idxOf x.1 ≤ ord.idxOf y.1 := by
  by_cases h : y = x
  · rw [h]
  · exact (hR.idxOf_lt_of_inSubtree hT hxy h).le

/-- The root lies only in its own subtree. -/
lemma RootedOrder.eq_zero_of_inSubtree_zero (hT : D.tree.IsTree) (hR : RootedOrder D ord par)
    {x z : Fin D.k} (hz0 : z.1 = 0) (hxz : hR.InSubtree x z) : x.1 = 0 := by
  by_contra hx0
  have h1 := hxz.resolve_left hx0
  have h2 := hR.zero_mem_treeBranch_par hT hx0
  rw [show z = ⟨0, RootedOrder.k_pos hT⟩ from Fin.ext hz0] at h1
  exact notMem_treeBranch_symm h2 h1

end Subtree

/-! ## The necessary nodes -/

lemma sh_idxOf_filter_lt {l : List ℕ} {p : ℕ → Bool} (hnd : l.Nodup) {a b : ℕ} (ha : a ∈ l)
    (hb : b ∈ l) (hpa : p a = true) (h : l.idxOf a < l.idxOf b) :
    (l.filter p).idxOf a < (l.filter p).idxOf b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      have hba : b ≠ a := by rintro rfl; wr_omega
      rw [List.filter_cons_of_pos hpa, List.idxOf_cons_self, List.idxOf_cons_ne _ hba.symm]
      wr_omega
    · have hbx : b ≠ x := by rintro rfl; simp at h
      rw [List.idxOf_cons_ne _ (Ne.symm hax), List.idxOf_cons_ne _ (Ne.symm hbx)] at h
      have ha' : a ∈ l := (List.mem_cons.mp ha).resolve_left hax
      have hb' : b ∈ l := (List.mem_cons.mp hb).resolve_left hbx
      by_cases hpx : p x = true
      · rw [List.filter_cons_of_pos hpx, List.idxOf_cons_ne _ (Ne.symm hax),
          List.idxOf_cons_ne _ (Ne.symm hbx)]
        exact Nat.succ_lt_succ (ih hnd.2 ha' hb' (by wr_omega))
      · rw [List.filter_cons_of_neg hpx]
        exact ih hnd.2 ha' hb' (by wr_omega)

/-- Node `t` is necessary: it is the root `0`, or its bag is not inside its parent's bag. -/
def shNec (D : TreeDecomp) (par : List ℕ) (t : ℕ) : Prop :=
  t = 0 ∨ ¬ D.bag t ⊆ D.bag (par.getD t 0)

instance (D : TreeDecomp) (par : List ℕ) : DecidablePred (shNec D par) := fun t => by
  unfold shNec; infer_instance

/-- The necessary nodes, in the order `ord`. -/
def shNodes (D : TreeDecomp) (ord par : List ℕ) : List ℕ :=
  ord.filter fun t => decide (shNec D par t)

/-- The decomposition of Lemma 5.11: the bags `bo t` of the necessary nodes `t`, in the order
`ord`, and for each necessary node `t ≠ 0` the edge `(rid (par t), rid t)`. -/
def shrinkTD (D : TreeDecomp) (ord par : List ℕ) (rid : ℕ → ℕ) (bo : ℕ → List ℕ) :
    TreeDecomp where
  bags := (shNodes D ord par).map bo
  treeEdges := (shNodes D ord par).tail.map fun t => (rid (par.getD t 0), rid t)

/-- What `shrinkTD` needs: a rooted order, the number `rid t` of a necessary node `t` is its place
in the list of necessary nodes, an unnecessary node has the number of its parent, and `bo t` is
the bag of `t` without repeats. -/
structure ShrinkOk (D : TreeDecomp) (ord par : List ℕ) (rid : ℕ → ℕ) (bo : ℕ → List ℕ) :
    Prop where
  rooted : RootedOrder D ord par
  rid_nec : ∀ t ∈ shNodes D ord par, rid t = (shNodes D ord par).idxOf t
  rid_up : ∀ t < D.k, ¬ shNec D par t → rid t = rid (par.getD t 0)
  bag : ∀ t < D.k, (bo t).toFinset = D.bag t
  nodup : ∀ t < D.k, (bo t).Nodup

section Nodes

variable {D : TreeDecomp} {ord par : List ℕ} {rid : ℕ → ℕ} {bo : ℕ → List ℕ}

lemma mem_shNodes (hR : RootedOrder D ord par) {t : ℕ} :
    t ∈ shNodes D ord par ↔ t < D.k ∧ shNec D par t := by
  unfold shNodes
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => ⟨hR.ord_lt t h.1, h.2⟩, fun h => ⟨hR.mem_ord ⟨t, h.1⟩, h.2⟩⟩

lemma shNodes_nodup (hR : RootedOrder D ord par) : (shNodes D ord par).Nodup :=
  hR.ord_nodup.filter _

/-- The first necessary node is the root `0`. -/
lemma shNodes_eq_cons (hT : D.tree.IsTree) (hR : RootedOrder D ord par) :
    shNodes D ord par = 0 :: (shNodes D ord par).tail := by
  have hk := RootedOrder.k_pos hT
  obtain ⟨a, l, hl⟩ : ∃ a l, ord = a :: l :=
    List.exists_cons_of_ne_nil (fun h => by have := hR.ord_len; rw [h] at this; simp at this; wr_omega)
  have ha : a = 0 := by have := hR.ord_zero; rw [hl] at this; simpa using this
  subst ha
  have h0 : shNec D par 0 := Or.inl rfl
  simp only [shNodes, hl, List.filter_cons, decide_eq_true h0, ite_true, List.tail_cons]

lemma shNodes_ne_nil (hT : D.tree.IsTree) (hR : RootedOrder D ord par) :
    shNodes D ord par ≠ [] := by
  rw [shNodes_eq_cons hT hR]; exact List.cons_ne_nil _ _

lemma mem_shNodes_tail (hT : D.tree.IsTree) (hR : RootedOrder D ord par) {t : ℕ} :
    t ∈ (shNodes D ord par).tail ↔ t ∈ shNodes D ord par ∧ t ≠ 0 := by
  have hnd := shNodes_nodup hR
  have hc := shNodes_eq_cons hT hR
  rw [hc, List.nodup_cons] at hnd
  constructor
  · intro ht
    refine ⟨by rw [hc]; exact List.mem_cons_of_mem _ ht, ?_⟩
    rintro rfl; exact hnd.1 ht
  · rintro ⟨ht, ht0⟩
    rw [hc] at ht
    exact (List.mem_cons.mp ht).resolve_left ht0

lemma shNodes_idxOf_lt (hR : RootedOrder D ord par) {a b : ℕ} (ha : a ∈ shNodes D ord par)
    (hb : b ∈ shNodes D ord par) (h : ord.idxOf a < ord.idxOf b) :
    (shNodes D ord par).idxOf a < (shNodes D ord par).idxOf b :=
  sh_idxOf_filter_lt hR.ord_nodup (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1
    (List.mem_filter.mp ha).2 h

lemma shNodes_lt (hR : RootedOrder D ord par) {t : ℕ} (ht : t ∈ shNodes D ord par) : t < D.k :=
  ((mem_shNodes hR).mp ht).1

namespace ShrinkOk

variable (h : ShrinkOk D ord par rid bo)
include h

/-- The number of a node is the number of a necessary node `r` above it, whose bag holds the bag
of the node. -/
lemma exists_rep (hT : D.tree.IsTree) (t : Fin D.k) :
    ∃ r : Fin D.k, r.1 ∈ shNodes D ord par ∧ rid t.1 = (shNodes D ord par).idxOf r.1 ∧
      h.rooted.InSubtree r t ∧ D.bag t.1 ⊆ D.bag r.1 := by
  suffices H : ∀ m, ∀ t : Fin D.k, ord.idxOf t.1 = m → ∃ r : Fin D.k,
      r.1 ∈ shNodes D ord par ∧ rid t.1 = (shNodes D ord par).idxOf r.1 ∧
      h.rooted.InSubtree r t ∧ D.bag t.1 ⊆ D.bag r.1 from H _ t rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm
    by_cases hn : shNec D par t.1
    · have htN := (mem_shNodes h.rooted).mpr ⟨t.2, hn⟩
      exact ⟨t, htN, h.rid_nec _ htN, h.rooted.inSubtree_self hT t, le_refl _⟩
    · have hn' := hn
      simp only [shNec, not_or, not_not] at hn'
      obtain ⟨r, hr1, hr2, hr3, hr4⟩ :=
        ih _ (by have := h.rooted.idxOf_par_lt hn'.1; wr_omega) (h.rooted.parFin t) rfl
      refine ⟨r, hr1, ?_, h.rooted.inSubtree_trans hT hr3 (h.rooted.inSubtree_par hT hn'.1),
        hn'.2.trans hr4⟩
      rw [h.rid_up t.1 t.2 hn]; exact hr2

/-- If a property `P` passes from an unnecessary node to its parent, then each node with `P` has
the number of a necessary node with `P`. -/
lemma exists_rep_of (P : Fin D.k → Prop)
    (hP : ∀ x : Fin D.k, ¬ shNec D par x.1 → P x → P (h.rooted.parFin x)) (t : Fin D.k)
    (ht : P t) : ∃ s : Fin D.k, s.1 ∈ shNodes D ord par ∧ P s ∧
      rid t.1 = (shNodes D ord par).idxOf s.1 := by
  suffices H : ∀ m, ∀ t : Fin D.k, ord.idxOf t.1 = m → P t → ∃ s : Fin D.k,
      s.1 ∈ shNodes D ord par ∧ P s ∧ rid t.1 = (shNodes D ord par).idxOf s.1 from H _ t rfl ht
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm ht
    by_cases hn : shNec D par t.1
    · have htN := (mem_shNodes h.rooted).mpr ⟨t.2, hn⟩
      exact ⟨t, htN, ht, h.rid_nec _ htN⟩
    · have ht0 : t.1 ≠ 0 := fun h0 => hn (Or.inl h0)
      obtain ⟨s, hs1, hs2, hs3⟩ :=
        ih _ (by have := h.rooted.idxOf_par_lt ht0; wr_omega) (h.rooted.parFin t) rfl (hP t hn ht)
      exact ⟨s, hs1, hs2, by rw [h.rid_up t.1 t.2 hn]; exact hs3⟩

lemma rid_lt (hT : D.tree.IsTree) (t : Fin D.k) : rid t.1 < (shNodes D ord par).length := by
  obtain ⟨r, hr1, hr2, -, -⟩ := h.exists_rep hT t
  rw [hr2]; exact List.idxOf_lt_length_of_mem hr1

/-- The edge at a necessary node `t ≠ 0` goes to a smaller number. -/
lemma rid_par_lt (hT : D.tree.IsTree) {t : ℕ} (ht : t ∈ (shNodes D ord par).tail) :
    rid (par.getD t 0) < rid t := by
  obtain ⟨htN, ht0⟩ := (mem_shNodes_tail hT h.rooted).mp ht
  have htk := shNodes_lt h.rooted htN
  obtain ⟨r, hr1, hr2, hr3, -⟩ := h.exists_rep hT (h.rooted.parFin ⟨t, htk⟩)
  have h1 := h.rooted.idxOf_le_of_inSubtree hT hr3
  have h2 : ord.idxOf (h.rooted.parFin ⟨t, htk⟩).1 < ord.idxOf t :=
    h.rooted.idxOf_par_lt (u := ⟨t, htk⟩) ht0
  change rid (h.rooted.parFin ⟨t, htk⟩).1 < rid t
  rw [hr2, h.rid_nec t htN]
  exact shNodes_idxOf_lt h.rooted hr1 htN (by wr_omega)

end ShrinkOk

end Nodes

/-! ## The new tree -/

section Tree

variable {D : TreeDecomp} {ord par : List ℕ} {rid : ℕ → ℕ} {bo : ℕ → List ℕ}

lemma shrinkTD_k : (shrinkTD D ord par rid bo).k = (shNodes D ord par).length := by
  simp [shrinkTD, TreeDecomp.k]

lemma shrinkTD_bag (h : ShrinkOk D ord par rid bo) {i : ℕ}
    (hi : i < (shNodes D ord par).length) :
    (shrinkTD D ord par rid bo).bag i = D.bag ((shNodes D ord par)[i]) := by
  simp only [TreeDecomp.bag, shrinkTD]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  exact h.bag _ (shNodes_lt h.rooted (List.getElem_mem hi))

namespace ShrinkOk

variable (h : ShrinkOk D ord par rid bo)
include h

omit h in
lemma mem_edges {e : ℕ × ℕ} :
    e ∈ (shrinkTD D ord par rid bo).treeEdges ↔
      ∃ t ∈ (shNodes D ord par).tail, e = (rid (par.getD t 0), rid t) := by
  simp only [shrinkTD, List.mem_map]
  exact ⟨fun ⟨t, ht, he⟩ => ⟨t, ht, he.symm⟩, fun ⟨t, ht, he⟩ => ⟨t, ht, he.symm⟩⟩

lemma edges_valid (hT : D.tree.IsTree) :
    ∀ e ∈ (shrinkTD D ord par rid bo).treeEdges,
      e.1 < (shrinkTD D ord par rid bo).k ∧ e.2 < (shrinkTD D ord par rid bo).k ∧ e.1 ≠ e.2 := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := mem_edges.mp he
  have htk := shNodes_lt h.rooted ((mem_shNodes_tail hT h.rooted).mp ht).1
  have h1 := h.rid_par_lt hT ht
  have h2 : rid t < _ := h.rid_lt hT ⟨t, htk⟩
  rw [shrinkTD_k]
  exact ⟨by simp only; wr_omega, h2, by simp only; wr_omega⟩

lemma edges_nodup (hT : D.tree.IsTree) :
    ((shrinkTD D ord par rid bo).treeEdges.map fun e => s(e.1, e.2)).Nodup := by
  simp only [shrinkTD, List.map_map]
  have hnd := (shNodes_nodup h.rooted).sublist (List.tail_sublist _)
  refine hnd.map_on ?_
  intro a ha b hb hab
  simp only [Function.comp_apply, Sym2.eq_iff] at hab
  have ha1 := h.rid_par_lt hT ha
  have hb1 := h.rid_par_lt hT hb
  have hbt : rid a = rid b := by rcases hab with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> wr_omega
  have haN := ((mem_shNodes_tail hT h.rooted).mp ha).1
  have hbN := ((mem_shNodes_tail hT h.rooted).mp hb).1
  rw [h.rid_nec a haN, h.rid_nec b hbN] at hbt
  exact (List.idxOf_inj haN).mp hbt

/-- The node at place `i` of the list of necessary nodes has number `i`. -/
lemma rid_getElem {i : ℕ} (hi : i < (shNodes D ord par).length) :
    rid (shNodes D ord par)[i] = i := by
  rw [h.rid_nec _ (List.getElem_mem hi)]
  exact (shNodes_nodup h.rooted).idxOf_getElem i hi

/-- The edge at a necessary node `t ≠ 0` is an edge of the new tree. -/
lemma adj_of_tail (hT : D.tree.IsTree) {t : ℕ} (ht : t ∈ (shNodes D ord par).tail)
    (ha : rid (par.getD t 0) < (shrinkTD D ord par rid bo).k)
    (hb : rid t < (shrinkTD D ord par rid bo).k) :
    (shrinkTD D ord par rid bo).tree.Adj ⟨rid t, hb⟩ ⟨rid (par.getD t 0), ha⟩ := by
  have h1 := h.rid_par_lt hT ht
  refine ⟨fun he => by simp only [Fin.mk.injEq] at he; wr_omega, _, mem_edges.mpr ⟨t, ht, rfl⟩,
    Or.inr ⟨rfl, rfl⟩⟩

omit h in
/-- An edge of the new tree is the edge at a necessary node `t ≠ 0`. -/
lemma exists_of_adj {a b : Fin (shrinkTD D ord par rid bo).k}
    (hab : (shrinkTD D ord par rid bo).tree.Adj a b) :
    ∃ t ∈ (shNodes D ord par).tail, (a.1 = rid (par.getD t 0) ∧ b.1 = rid t) ∨
      (a.1 = rid t ∧ b.1 = rid (par.getD t 0)) := by
  obtain ⟨-, e, he, hj⟩ := hab
  obtain ⟨t, ht, rfl⟩ := mem_edges.mp he
  refine ⟨t, ht, ?_⟩
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

lemma isTree (hT : D.tree.IsTree) : (shrinkTD D ord par rid bo).tree.IsTree := by
  have hne := shNodes_ne_nil hT h.rooted
  have hk : 0 < (shrinkTD D ord par rid bo).k := by
    rw [shrinkTD_k]; exact List.length_pos_of_ne_nil hne
  refine TreeDecomp.isTree_of_connected (h.edges_valid hT) (h.edges_nodup hT)
    (TreeDecomp.connected_of_down hk fun x hx => ?_) ?_
  · have hxl : x.1 < (shNodes D ord par).length := by rw [← shrinkTD_k]; exact x.2
    wr_set t := (shNodes D ord par)[x.1] with ht_def
    have hrt : rid t = x.1 := h.rid_getElem hxl
    have htN : t ∈ shNodes D ord par := List.getElem_mem hxl
    have ht0 : t ≠ 0 := by
      intro h0
      have h1 := (shNodes_nodup h.rooted).idxOf_getElem x.1 hxl
      rw [← ht_def, h0, shNodes_eq_cons hT h.rooted, List.idxOf_cons_self] at h1
      wr_omega
    have htt := (mem_shNodes_tail hT h.rooted).mpr ⟨htN, ht0⟩
    have h1 := h.rid_par_lt hT htt
    have ha : rid (par.getD t 0) < (shrinkTD D ord par rid bo).k := by wr_omega
    refine ⟨⟨rid (par.getD t 0), ha⟩, by simp only; wr_omega, ?_⟩
    have := h.adj_of_tail hT htt ha (by wr_omega)
    convert this using 1
    exact Fin.ext hrt.symm
  · rw [shrinkTD_k]
    simp only [shrinkTD, List.length_map, List.length_tail]
    have := List.length_pos_of_ne_nil hne
    wr_omega

end ShrinkOk

end Tree

end MinorDecomp
