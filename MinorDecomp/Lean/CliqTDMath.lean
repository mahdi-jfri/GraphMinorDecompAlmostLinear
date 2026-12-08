module

public import MinorDecomp.Lean.CentroidMath
import MinorDecomp.Wram.FastArithHook

/-!
# Finding a bag that contains a given set: the mathematics (Korhonen, Lemma 3.16)

Korhonen, *Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree
Decompositions, and More*, arXiv:2411.02658v1, Lemma 3.16 (`lem:cliqtdds`):
a data structure, built from a tree decomposition `(T, bag)` in time `O(‖T‖)`, that answers the
query "given `W` contained in some bag, return such a bag" in time `O(|W|)`.

Korhonen roots `T`, stores for each vertex `v` the node `t_v` closest to the root whose bag
contains `v`, and answers a query with the `t_v` (`v ∈ W`) farthest from the root. We root `T` at
node `0` by breadth-first search, which gives the order `ord` of `RootedOrder`. A parent comes
before its children in `ord`, so in place of the distance to the root we use the place in `ord`:

* `top[v]` is the first place `i` in `ord` whose bag contains `v` (`IsFirstIdx`). The array is
  built row by row by `cliqTop`.
* A query returns `ord[m]` for the largest `m = top[v]` with `v ∈ W` (`cliqMaxIdx`).

`cliq_query_correct` proves that the answer is right. The reason is Korhonen's. Each `ord[top[v]]`
is an ancestor of every node whose bag contains `v`, so for `W ⊆ bag(t)` all these nodes lie on
the path from `t` to the root, and the last of them in `ord` lies between each of the others and
`t`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## The array of first places -/

/-- Record place `i` for vertex `v`, unless a place is already recorded. The value `k` means that
no place is recorded. -/
def cliqTopStep (k i : ℕ) (top : List ℕ) (v : ℕ) : List ℕ :=
  if top.getD v 0 = k then top.set v i else top

/-- Record place `i` for every vertex of the list `vs`. -/
def cliqTopRow (k i : ℕ) (top vs : List ℕ) : List ℕ :=
  vs.foldl (cliqTopStep k i) top

/-- The array of first places after the first `i` places of `ord`, on the vertices
`0, …, n - 1`. -/
def cliqTop (k n : ℕ) (ord : List ℕ) (bags : ℕ → List ℕ) (i : ℕ) : List ℕ :=
  (List.range i).foldl (fun top j => cliqTopRow k j top (bags (ord.getD j 0)))
    (List.replicate n k)

lemma length_cliqTopStep (k i : ℕ) (top : List ℕ) (v : ℕ) :
    (cliqTopStep k i top v).length = top.length := by
  unfold cliqTopStep; split_ifs <;> simp

lemma length_cliqTopRow (k i : ℕ) (top vs : List ℕ) :
    (cliqTopRow k i top vs).length = top.length := by
  induction vs generalizing top with
  | nil => rfl
  | cons v vs ih =>
    change (cliqTopRow k i (cliqTopStep k i top v) vs).length = _
    rw [ih, length_cliqTopStep]

lemma cliqTopRow_concat (k i : ℕ) (top vs : List ℕ) (v : ℕ) :
    cliqTopRow k i top (vs ++ [v]) = cliqTopStep k i (cliqTopRow k i top vs) v := by
  simp [cliqTopRow, List.foldl_append]

lemma cliqTopStep_getD {k i : ℕ} (top : List ℕ) (x : ℕ) {v : ℕ} (hv : v < top.length) :
    (cliqTopStep k i top x).getD v 0 =
      if top.getD v 0 = k ∧ v = x then i else top.getD v 0 := by
  unfold cliqTopStep
  by_cases hx : top.getD x 0 = k
  · rw [ite_eq_left hx]
    by_cases hvx : v = x
    · subst hvx
      rw [ite_eq_left ⟨hx, rfl⟩, List.getD_eq_getElem?_getD, List.getElem?_set_self hv,
        Option.getD_some]
    · rw [ite_eq_right (fun h => hvx h.2), List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (Ne.symm hvx), ← List.getD_eq_getElem?_getD]
  · rw [ite_eq_right hx]
    by_cases hvx : v = x
    · subst hvx
      rw [ite_eq_right (fun h => hx h.1)]
    · rw [ite_eq_right (fun h => hvx h.2)]

/-- After one row, entry `v` holds `i` if it held `k` and `v` is in the row. Otherwise it is
unchanged. -/
lemma cliqTopRow_getD {k i : ℕ} (hik : i ≠ k) (top vs : List ℕ) {v : ℕ} (hv : v < top.length) :
    (cliqTopRow k i top vs).getD v 0 =
      if top.getD v 0 = k ∧ v ∈ vs then i else top.getD v 0 := by
  induction vs generalizing top with
  | nil => simp [cliqTopRow]
  | cons x vs ih =>
    change (cliqTopRow k i (cliqTopStep k i top x) vs).getD v 0 = _
    rw [ih _ (by rw [length_cliqTopStep]; exact hv), cliqTopStep_getD top x hv]
    by_cases h1 : top.getD v 0 = k
    · by_cases h2 : v = x
      · have hin : (if top.getD v 0 = k ∧ v = x then i else top.getD v 0) = i :=
          ite_eq_left ⟨h1, h2⟩
        rw [hin, ite_eq_right (fun h => hik h.1),
          ite_eq_left ⟨h1, by rw [h2]; exact List.mem_cons_self⟩]
      · have hin : (if top.getD v 0 = k ∧ v = x then i else top.getD v 0) = top.getD v 0 :=
          ite_eq_right (fun h => h2 h.2)
        rw [hin]
        by_cases hm : v ∈ vs
        · rw [ite_eq_left ⟨h1, hm⟩, ite_eq_left ⟨h1, List.mem_cons_of_mem _ hm⟩]
        · rw [ite_eq_right (fun h => hm h.2), ite_eq_right (fun h => ?_)]
          rcases List.mem_cons.mp h.2 with h' | h'
          · exact h2 h'
          · exact hm h'
    · have hin : (if top.getD v 0 = k ∧ v = x then i else top.getD v 0) = top.getD v 0 :=
        ite_eq_right (fun h => h1 h.1)
      rw [hin, ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 h.1)]

lemma length_cliqTop (k n : ℕ) (ord : List ℕ) (bags : ℕ → List ℕ) (i : ℕ) :
    (cliqTop k n ord bags i).length = n := by
  induction i with
  | zero => simp [cliqTop]
  | succ i ih =>
    simp only [cliqTop, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [length_cliqTopRow]; exact ih

lemma cliqTop_zero (k n : ℕ) (ord : List ℕ) (bags : ℕ → List ℕ) :
    cliqTop k n ord bags 0 = List.replicate n k := rfl

lemma cliqTop_succ (k n : ℕ) (ord : List ℕ) (bags : ℕ → List ℕ) (i : ℕ) :
    cliqTop k n ord bags (i + 1) =
      cliqTopRow k i (cliqTop k n ord bags i) (bags (ord.getD i 0)) := by
  simp [cliqTop, List.range_succ, List.foldl_append]

/-- After `i ≤ k` rows, entry `v` is either `k`, and no bag among the first `i` places of `ord`
has `v`, or it is the first place `x < i` whose bag has `v`. -/
lemma cliqTop_getD {k n : ℕ} {ord : List ℕ} {bags : ℕ → List ℕ} {i : ℕ} (hik : i ≤ k) {v : ℕ}
    (hv : v < n) :
    ((cliqTop k n ord bags i).getD v 0 = k ∧ ∀ j < i, v ∉ bags (ord.getD j 0)) ∨
    ((cliqTop k n ord bags i).getD v 0 < i ∧
      v ∈ bags (ord.getD ((cliqTop k n ord bags i).getD v 0) 0) ∧
      ∀ j < (cliqTop k n ord bags i).getD v 0, v ∉ bags (ord.getD j 0)) := by
  induction i with
  | zero =>
    left
    refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    rw [cliqTop_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hv]
  | succ i ih =>
    have hlen : v < (cliqTop k n ord bags i).length := by rw [length_cliqTop]; exact hv
    rw [cliqTop_succ, cliqTopRow_getD (by wr_omega) _ _ hlen]
    rcases ih (by wr_omega) with ⟨hx, hno⟩ | ⟨hx, hmem, hfirst⟩
    · by_cases hb : v ∈ bags (ord.getD i 0)
      · right
        rw [ite_eq_left ⟨hx, hb⟩]
        exact ⟨by wr_omega, hb, hno⟩
      · left
        rw [ite_eq_right (fun h => hb h.2)]
        refine ⟨hx, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact hno j h
        · exact hb
    · right
      rw [ite_eq_right (fun h => by wr_omega)]
      exact ⟨by wr_omega, hmem, hfirst⟩

/-! ## The largest recorded place among the vertices of a query -/

/-- The largest entry `top[v]` over `v ∈ W`, or `0` for empty `W`. -/
def cliqMaxIdx (top W : List ℕ) : ℕ :=
  W.foldl (fun b v => max b (top.getD v 0)) 0

lemma foldl_max_ge (top W : List ℕ) (b : ℕ) :
    b ≤ W.foldl (fun b v => max b (top.getD v 0)) b ∧
      ∀ v ∈ W, top.getD v 0 ≤ W.foldl (fun b v => max b (top.getD v 0)) b := by
  induction W generalizing b with
  | nil => simp
  | cons x W ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max b (top.getD x 0))
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩

lemma foldl_max_eq (top W : List ℕ) (b : ℕ) :
    W.foldl (fun b v => max b (top.getD v 0)) b = b ∨
      ∃ v ∈ W, W.foldl (fun b v => max b (top.getD v 0)) b = top.getD v 0 := by
  induction W generalizing b with
  | nil => simp
  | cons x W ih =>
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rcases ih (max b (top.getD x 0)) with h | ⟨v, hv, h⟩
    · rw [h]
      rcases le_total b (top.getD x 0) with hle | hle
      · exact Or.inr (Or.inl (max_eq_right hle))
      · exact Or.inl (max_eq_left hle)
    · exact Or.inr (Or.inr ⟨v, hv, h⟩)

lemma le_cliqMaxIdx (top W : List ℕ) {v : ℕ} (hv : v ∈ W) : top.getD v 0 ≤ cliqMaxIdx top W :=
  (foldl_max_ge top W 0).2 v hv

lemma cliqMaxIdx_mem {top W : List ℕ} (hW : W ≠ []) :
    ∃ v ∈ W, cliqMaxIdx top W = top.getD v 0 := by
  rcases foldl_max_eq top W 0 with h | h
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil W hW
    refine ⟨v, hv, ?_⟩
    have := le_cliqMaxIdx top W hv
    change W.foldl _ 0 = _ at h
    unfold cliqMaxIdx at this ⊢
    wr_omega
  · exact h

lemma cliqMaxIdx_lt {top W : List ℕ} {k : ℕ} (hk : 0 < k) (hW : ∀ v ∈ W, top.getD v 0 < k) :
    cliqMaxIdx top W < k := by
  by_cases hne : W = []
  · subst hne; simpa [cliqMaxIdx] using hk
  · obtain ⟨v, hv, h⟩ := cliqMaxIdx_mem (top := top) hne
    rw [h]; exact hW v hv

/-! ## Subtrees of the rooted tree -/

section Tree

variable {G : Graph} {D : TreeDecomp} {ord par : List ℕ}

/-- `y` lies in the subtree of `x`: `x` is the root `0`, or `y` is on the side of `x` of the edge
from `x` to its parent. -/
def RootedOrder.InSubtree (hR : RootedOrder D ord par) (x y : Fin D.k) : Prop :=
  x.1 = 0 ∨ y ∈ treeBranch D.tree (hR.parFin x) x

lemma RootedOrder.inSubtree_self (hT : D.tree.IsTree) (hR : RootedOrder D ord par) (x : Fin D.k) :
    hR.InSubtree x x := by
  by_cases hx : x.1 = 0
  · exact Or.inl hx
  · exact Or.inr (adj_mem_treeBranch hT (hR.adj_parFin hx).symm)

/-- The edge from the root to its parent is a loop, so its branch is empty. -/
lemma RootedOrder.ne_zero_of_mem_branch (hR : RootedOrder D ord par) {x y : Fin D.k}
    (h : y ∈ treeBranch D.tree (hR.parFin x) x) : x.1 ≠ 0 := by
  intro hx0
  have hpx : hR.parFin x = x := Fin.ext (by
    change par.getD x.1 0 = x.1
    rw [hx0]; exact hR.par_zero)
  rw [hpx] at h
  exact lt_irrefl _ (mem_treeBranch_iff.mp h)

/-- A node strictly inside the subtree of `x` comes after `x` in `ord`. -/
lemma RootedOrder.idxOf_lt_of_inSubtree (hT : D.tree.IsTree) (hR : RootedOrder D ord par)
    {x y : Fin D.k} (hxy : hR.InSubtree x y) (hne : y ≠ x) :
    ord.idxOf x.1 < ord.idxOf y.1 := by
  suffices h : ∀ m, ∀ y : Fin D.k, ord.idxOf y.1 = m → hR.InSubtree x y → y ≠ x →
      ord.idxOf x.1 < ord.idxOf y.1 from h _ y rfl hxy hne
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro y hm hxy hne
    by_cases hy0 : y.1 = 0
    · exfalso
      rcases hxy with hx0 | hbr
      · exact hne (Fin.ext (by rw [hy0, hx0]))
      · have hx0 : x.1 ≠ 0 := by
          intro hx0; exact hne (Fin.ext (by rw [hy0, hx0]))
        have h0 := hR.zero_mem_treeBranch_par hT hx0
        have hyz : y = ⟨0, RootedOrder.k_pos hT⟩ := Fin.ext hy0
        rw [hyz] at hbr
        exact notMem_treeBranch_symm h0 hbr
    · wr_set p := hR.parFin y
      have hp_lt : ord.idxOf p.1 < ord.idxOf y.1 := hR.idxOf_par_lt hy0
      by_cases hpx : p = x
      · rw [← hpx]; exact hp_lt
      · have hxp : hR.InSubtree x p := by
          rcases hxy with hx0 | hbr
          · exact Or.inl hx0
          · right
            by_contra hpn
            have hadj : D.tree.Adj y p := hR.adj_parFin hy0
            have hx0 : x.1 ≠ 0 := hR.ne_zero_of_mem_branch hbr
            obtain ⟨hyx, -⟩ := treeBranch_adj_eq hT (hR.adj_parFin hx0).symm hbr hpn hadj
            exact hne hyx
        have := ih (ord.idxOf p.1) (by wr_omega) p rfl hxp hpx
        wr_omega

/-- A walk from inside the subtree of `x` to outside of it passes through `x`. -/
lemma RootedOrder.mem_support_of_exit (hT : D.tree.IsTree) (hR : RootedOrder D ord par)
    {x y z : Fin D.k} (hy : hR.InSubtree x y) (hz : ¬ hR.InSubtree x z) (w : D.tree.Walk y z) :
    x ∈ w.support ∧ hR.parFin x ∈ w.support := by
  have hx0 : x.1 ≠ 0 := fun h => hz (Or.inl h)
  have hy' : y ∈ treeBranch D.tree (hR.parFin x) x := hy.resolve_left hx0
  have hadj : D.tree.Adj x (hR.parFin x) := hR.adj_parFin hx0
  have hz' : z ∈ treeBranch D.tree x (hR.parFin x) :=
    (mem_treeBranch_or_symm hT hadj.symm z).resolve_left (fun h => hz (Or.inr h))
  exact mem_support_of_walk_across_edge hT hadj hy' hz' w

end Tree

/-! ## Correctness of the query -/

section Query

variable {G : Graph} {D : TreeDecomp} {ord par : List ℕ}

/-- `i` is the first place of `ord` whose bag contains `v`. -/
def IsFirstIdx (D : TreeDecomp) (ord : List ℕ) (v i : ℕ) : Prop :=
  i < D.k ∧ v ∈ D.bag (ord.getD i 0) ∧ ∀ j < i, v ∉ D.bag (ord.getD j 0)

/-- Two nodes whose bags contain `v` are joined by a walk through bags containing `v`. -/
lemma exists_walk_mem_bag (hD : D.IsTreeDecomposition G) {v : ℕ} (hv : v < G.n)
    {x y : Fin D.k} (hx : v ∈ D.bag x) (hy : v ∈ D.bag y) :
    ∃ w : D.tree.Walk x y, ∀ z ∈ w.support, v ∈ D.bag z := by
  have hconn := hD.2.2.2.2.2.2.2 v hv
  obtain ⟨q⟩ := hconn ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨q.map (SimpleGraph.Embedding.induce _).toHom, fun z hz => ?_⟩
  have hz' : z ∈ (q.map (SimpleGraph.Embedding.induce _).toHom).support := hz
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hz'
  obtain ⟨⟨u, hu⟩, _, rfl⟩ := hz'
  exact hu

lemma RootedOrder.getD_lt (hR : RootedOrder D ord par) {i : ℕ} (hi : i < D.k) :
    ord.getD i 0 < D.k := by
  apply hR.ord_lt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hR.ord_len]; exact hi),
    Option.getD_some]
  exact List.getElem_mem _

/-- The node at the first place of `ord` whose bag contains `v` has in its subtree every node
whose bag contains `v`. -/
lemma RootedOrder.inSubtree_of_isFirstIdx (hD : D.IsTreeDecomposition G)
    (hR : RootedOrder D ord par) {v : ℕ} (hv : v < G.n) {i : ℕ} (hi : IsFirstIdx D ord v i)
    {y : Fin D.k} (hy : v ∈ D.bag y) :
    hR.InSubtree ⟨ord.getD i 0, hR.getD_lt hi.1⟩ y := by
  have hT := hD.2.2.1
  wr_set s : Fin D.k := ⟨ord.getD i 0, hR.getD_lt hi.1⟩
  by_contra hz
  obtain ⟨w, hw⟩ := exists_walk_mem_bag hD hv (x := s) hi.2.1 hy
  have hp := (hR.mem_support_of_exit hT (hR.inSubtree_self hT s) hz w).2
  have hs0 : s.1 ≠ 0 := fun h => hz (Or.inl h)
  have hlt : ord.idxOf (hR.parFin s).1 < ord.idxOf s.1 := hR.idxOf_par_lt hs0
  have hsi : ord.idxOf s.1 = i := hR.idxOf_getD hi.1
  have hno := hi.2.2 (ord.idxOf (hR.parFin s).1) (by wr_omega)
  rw [hR.getD_idxOf] at hno
  exact hno (hw _ hp)

/-- **Korhonen, Lemma 3.16, the query.** If every vertex `v < G.n` has its first place
`top[v]`, and `W` lies in the bag of some node `t`, then `W` lies in the bag of the node at place
`cliqMaxIdx top W` of `ord`. -/
theorem cliq_query_correct (hD : D.IsTreeDecomposition G) (hR : RootedOrder D ord par)
    {top : List ℕ} (htop : ∀ v < G.n, IsFirstIdx D ord v (top.getD v 0)) {W : List ℕ}
    {t : Fin D.k} (hWt : ∀ v ∈ W, v ∈ D.bag t) :
    ∀ v ∈ W, v ∈ D.bag (ord.getD (cliqMaxIdx top W) 0) := by
  have hT := hD.2.2.1
  have hbd : ∀ v ∈ W, v < G.n := fun v hv => hD.2.2.2.2.1 t v (hWt v hv)
  intro v hv
  obtain ⟨u, hu, hm⟩ := cliqMaxIdx_mem (top := top) (List.ne_nil_of_mem hv)
  have hfu := htop u (hbd u hu)
  have hfv := htop v (hbd v hv)
  rw [hm]
  by_cases heq : top.getD v 0 = top.getD u 0
  · rw [← heq]; exact hfv.2.1
  · have hle : top.getD v 0 ≤ top.getD u 0 := hm ▸ le_cliqMaxIdx top W hv
    wr_set sv : Fin D.k := ⟨ord.getD (top.getD v 0) 0, hR.getD_lt hfv.1⟩
    wr_set su : Fin D.k := ⟨ord.getD (top.getD u 0) 0, hR.getD_lt hfu.1⟩
    have hsv_idx : ord.idxOf sv.1 = top.getD v 0 := hR.idxOf_getD hfv.1
    have hsu_idx : ord.idxOf su.1 = top.getD u 0 := hR.idxOf_getD hfu.1
    have hnot : ¬ hR.InSubtree su sv := by
      intro hin
      have hne : sv ≠ su := fun h => heq (by rw [← hsv_idx, ← hsu_idx, h])
      have := hR.idxOf_lt_of_inSubtree hT hin hne
      wr_omega
    have htu : hR.InSubtree su t := hR.inSubtree_of_isFirstIdx hD (hbd u hu) hfu (hWt u hu)
    obtain ⟨w, hw⟩ := exists_walk_mem_bag hD (hbd v hv) (x := t) (y := sv) (hWt v hv) hfv.2.1
    exact hw _ (hR.mem_support_of_exit hT htu hnot w).1

end Query

end MinorDecomp
