module

public import MinorDecomp.Lean.TDToSBDMath
public import MinorDecomp.Lean.Centroid
public import MinorDecomp.Lean.HGraphStore
import MinorDecomp.Wram.FastArithHook

/-!
# The counts and flags behind the pruning of Main Lemma 4.2

Korhonen prunes the leaves of `T*` that are not attached hyperedges and contracts the nodes of
degree `2` (arXiv:2411.02658v1). The builder finds the nodes that survive
by counting: a node is kept with degree at least `3` (it is *branching*) when at least three of
its directions hold an attached hyperedge, and the top `z` holds all of them. These counts are
computed with the bottom-up sums of `Centroid.lean`.

* `getD_bagWtList_one` and `getD_subAt_one`: with weight `1` on each hyperedge, the bag sums
  count `attSet` and the subtree sums count `leafSet`.
* `pkList`: the number of children with a hyperedge below, computed one child at a time.
* `nbVal`: the deepest key node above a node, or `k` when there is none, with the three facts
  the top-down pass uses (`nbVal_of_key`, `nbVal_root`, `nbVal_of_par`).
* `pushes`: pushing slots onto linked lists, one per bucket; `validSLL_pushes` reads a bucket back.
-/

public section

open Finset

namespace MinorDecomp

/-- A graph with `N` vertices and no edges: the centroid sums of `Centroid.lean` count over its
vertices, which here stand for the hyperedges. -/
@[expose] def fakeG (N : ℕ) : Graph := ⟨N, []⟩

namespace LeafCtx

variable (X : LeafCtx)

private lemma bagWt_one (t : Fin X.D.k) : bagWt X.N X.D X.att (fun _ => 1) t.1 = (X.attSet t).card := by
  classical
  unfold bagWt attSet
  rw [card_eq_sum_ones]
  congr 1

lemma getD_bagWtList_one (t : Fin X.D.k) :
    (bagWtList X.D X.att (fun _ => 1) X.N).getD t.1 0 = (X.attSet t).card := by
  rw [List.getD_eq_getElem _ _ (by rw [length_bagWtList]; exact t.2),
    bagWtList_getElem, bagWt_one]

private lemma subWt_one (u : Fin X.D.k) :
    subWt (fakeG X.N) X.D X.att (fun _ => 1) X.hR u = (X.leafSet u).card := by
  classical
  unfold subWt
  split_ifs with h0
  · have : X.leafSet u = range X.N := by
      ext e; simp [leafSet, RootedOrder.InSubtree, h0]
    rw [this, card_range]
    simp [totalWt, fakeG]
  · unfold TreeDecomp.branchWeight TreeDecomp.branchWeightOn leafSet
    rw [card_eq_sum_ones]
    congr 1
    ext e
    simp [RootedOrder.InSubtree, h0, fakeG]

lemma getD_subAt_one (u : Fin X.D.k) :
    (subAt (fakeG X.N) X.D X.att (fun _ => 1) X.hR 1).getD u.1 0 = (X.leafSet u).card := by
  rw [subAt_getElem_eq_subWt_of_le _ _ _ _ X.hT X.hR (by wr_omega), subWt_one]

lemma totalWt_one : totalWt (fakeG X.N) (fun _ => 1) = X.N := by simp [totalWt, fakeG]

/-! ## Children with a hyperedge below -/

/-- After the first `i` nodes `c`, entry `u` counts those with `c ≠ 0`, parent `u` and a positive
count. -/
@[expose] def pkList (k : ℕ) (par cnt : List ℕ) (i : ℕ) : List ℕ :=
  (List.range k).map fun u =>
    ((range i).filter fun c => c ≠ 0 ∧ par.getD c 0 = u ∧ 0 < cnt.getD c 0).card

lemma length_pkList (k : ℕ) (par cnt : List ℕ) (i : ℕ) : (pkList k par cnt i).length = k := by
  simp [pkList]

lemma pkList_zero (k : ℕ) (par cnt : List ℕ) : pkList k par cnt 0 = List.replicate k 0 := by
  simp [pkList, List.map_const']

lemma getD_pkList {k : ℕ} {par cnt : List ℕ} {i u : ℕ} (hu : u < k) :
    (pkList k par cnt i).getD u 0 =
      ((range i).filter fun c => c ≠ 0 ∧ par.getD c 0 = u ∧ 0 < cnt.getD c 0).card := by
  rw [List.getD_eq_getElem _ _ (by rw [length_pkList]; exact hu)]
  simp [pkList]

lemma pkList_succ_pos {k : ℕ} {par cnt : List ℕ} {i : ℕ} (hi0 : i ≠ 0)
    (hp : par.getD i 0 < k) (hc : 0 < cnt.getD i 0) :
    (pkList k par cnt i).set (par.getD i 0) ((pkList k par cnt i).getD (par.getD i 0) 0 + 1) =
      pkList k par cnt (i + 1) := by
  rw [getD_pkList hp]
  apply List.ext_getElem (by simp [length_pkList])
  intro u h1 h2
  rw [List.length_set, length_pkList] at h1
  rw [List.getElem_set]
  simp only [pkList, List.getElem_map, List.getElem_range]
  rw [range_add_one, filter_insert]
  split_ifs with h3 h4 h4
  · subst h3
    rw [card_insert_of_notMem (by simp)]
  · exact absurd ⟨hi0, h3, hc⟩ h4
  · exact absurd h4.2.1 h3
  · rfl

lemma pkList_succ_zero {k : ℕ} {par cnt : List ℕ} {i : ℕ}
    (h : ¬ (i ≠ 0 ∧ 0 < cnt.getD i 0)) : pkList k par cnt i = pkList k par cnt (i + 1) := by
  apply List.ext_getElem (by simp [length_pkList])
  intro u h1 h2
  simp only [pkList, List.getElem_map, List.getElem_range]
  rw [range_add_one, filter_insert, if_neg (fun h' => h ⟨h'.1, h'.2.2⟩)]

private lemma card_posKids_eq {cnt : List ℕ} (hcnt : ∀ c : Fin X.D.k, cnt.getD c.1 0 = (X.leafSet c).card)
    (u : Fin X.D.k) :
    (X.posKids u).card =
      ((range X.D.k).filter fun c => c ≠ 0 ∧ X.par.getD c 0 = u.1 ∧ 0 < cnt.getD c 0).card := by
  classical
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext c
  simp only [posKids, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨c', ⟨⟨hc0, hpc⟩, hne⟩, rfl⟩
    refine ⟨c'.2, hc0, congrArg Fin.val hpc, ?_⟩
    rw [hcnt c']; exact card_pos.mpr hne
  · rintro ⟨hck, hc0, hpc, hpos⟩
    refine ⟨⟨c, hck⟩, ⟨⟨hc0, Fin.ext hpc⟩, ?_⟩, rfl⟩
    have := hcnt ⟨c, hck⟩
    rw [this] at hpos
    exact card_pos.mp hpos

/-- The value `dirs u`, from the three counts. -/
lemma dirs_eq {cnt ac : List ℕ} (hcnt : ∀ c : Fin X.D.k, cnt.getD c.1 0 = (X.leafSet c).card)
    (hac : ∀ c : Fin X.D.k, ac.getD c.1 0 = (X.attSet c).card) (u : Fin X.D.k) :
    X.dirs u = (pkList X.D.k X.par cnt X.D.k).getD u.1 0 + ac.getD u.1 0 +
      if cnt.getD u.1 0 < X.N then 1 else 0 := by
  rw [getD_pkList u.2, ← X.card_posKids_eq hcnt, hac, hcnt]
  rfl

/-! ## The deepest key node above a node -/

open Classical in
/-- The deepest key node above `u`, or `k` when there is none. -/
@[expose] noncomputable def nbVal (u : Fin X.D.k) : ℕ :=
  if h : ∃ x, X.IsNb u x then (Classical.choose h).1 else X.D.k

variable {X}

private lemma nbVal_eq {u x : Fin X.D.k} (h : X.IsNb u x) : X.nbVal u = x.1 := by
  have hex : ∃ x, X.IsNb u x := ⟨x, h⟩
  unfold nbVal
  rw [dif_pos hex, X.isNb_unique (Classical.choose_spec hex) h]

private lemma nbVal_none {u : Fin X.D.k} (h : ¬ ∃ x, X.IsNb u x) : X.nbVal u = X.D.k := by
  unfold nbVal; rw [dif_neg h]

lemma nbVal_eq_iff {u x : Fin X.D.k} : X.nbVal u = x.1 ↔ X.IsNb u x := by
  constructor
  · intro h
    by_cases hex : ∃ y, X.IsNb u y
    · obtain ⟨y, hy⟩ := hex
      rw [nbVal_eq hy] at h
      rw [Fin.ext h] at hy; exact hy
    · rw [nbVal_none hex] at h; exact absurd h (Nat.ne_of_gt x.2)
  · exact nbVal_eq

lemma nbVal_le (u : Fin X.D.k) : X.nbVal u ≤ X.D.k := by
  by_cases hex : ∃ y, X.IsNb u y
  · obtain ⟨y, hy⟩ := hex; rw [nbVal_eq hy]; exact y.2.le
  · rw [nbVal_none hex]

lemma nbVal_of_key {u : Fin X.D.k} (hu : X.IsKey u) : X.nbVal u = u.1 := nbVal_eq (X.isNb_self hu)

private lemma inSubtree_root_eq {x : Fin X.D.k} (h : X.hR.InSubtree x X.root) : x = X.root :=
  X.hR.inSubtree_antisymm X.hT h (Or.inl rfl)

lemma nbVal_root (h : ¬ X.IsKey X.root) : X.nbVal X.root = X.D.k := by
  apply nbVal_none
  rintro ⟨x, hx⟩
  have := inSubtree_root_eq hx.2.1
  subst this
  exact h hx.1

private lemma isNb_parFin_of_isNb {u x : Fin X.D.k} (hu : ¬ X.IsKey u) (h : X.IsNb u x) :
    X.IsNb (X.hR.parFin u) x := by
  have hxu : u ≠ x := fun h' => hu (h' ▸ h.1)
  refine ⟨h.1, X.hR.inSubtree_parFin X.hT h.2.1 hxu, fun y hy hyp => h.2.2 y hy ?_⟩
  have hu0 : u.1 ≠ 0 := by
    intro h0
    have hur : u = X.root := Fin.ext h0
    exact hxu (hur.trans (inSubtree_root_eq (hur ▸ h.2.1)).symm)
  exact X.hR.inSubtree_of_kid X.hT ⟨hu0, rfl⟩ hyp

lemma nbVal_of_par {u : Fin X.D.k} (hu : ¬ X.IsKey u) (hu0 : u.1 ≠ 0) :
    X.nbVal u = X.nbVal (X.hR.parFin u) := by
  by_cases hex : ∃ x, X.IsNb u x
  · obtain ⟨x, hx⟩ := hex
    rw [nbVal_eq hx, nbVal_eq (isNb_parFin_of_isNb hu hx)]
  · rw [nbVal_none hex, nbVal_none]
    rintro ⟨x, hx⟩
    exact hex ⟨x, X.isNb_of_parFin hu hu0 hx⟩

end LeafCtx

/-! ## Buckets as linked lists -/

/-- Push slot `s` onto the list of bucket `o`: `nx[s]` points to the old head, and `s` is the new
head. -/
@[expose] def push1 (hn : List ℕ × List ℕ) (so : ℕ × ℕ) : List ℕ × List ℕ :=
  (hn.1.set so.2 so.1, hn.2.set so.1 (hn.1.getD so.2 0))

/-- Push the slots of `items` in order. -/
@[expose] def pushes (hd nx : List ℕ) (items : List (ℕ × ℕ)) : List ℕ × List ℕ :=
  items.foldl push1 (hd, nx)

lemma pushes_append (hd nx : List ℕ) (items : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    pushes hd nx (items ++ [x]) = push1 (pushes hd nx items) x := by
  simp [pushes, List.foldl_append]

lemma length_pushes (hd nx : List ℕ) (items : List (ℕ × ℕ)) :
    (pushes hd nx items).1.length = hd.length ∧ (pushes hd nx items).2.length = nx.length := by
  induction items using List.reverseRecOn with
  | nil => simp [pushes]
  | append_singleton items x ih => simp [pushes_append, push1, ih.1, ih.2]

/-- The slots of bucket `o`, last pushed first. -/
@[expose] def bucketSlots (items : List (ℕ × ℕ)) (o : ℕ) : List ℕ :=
  ((items.filter fun so => so.2 = o).map Prod.fst).reverse

/-- Each bucket is a valid singly linked list of its slots, when the slots are distinct and in
`[1, cap)`, the buckets are below `hd.length`, and all heads start at `0`. -/
lemma validSLL_pushes {hd nx : List ℕ} {cap : ℕ} {items : List (ℕ × ℕ)}
    (hhd : ∀ o < hd.length, hd.getD o 0 = 0) (hcap : cap ≤ nx.length)
    (hnd : (items.map Prod.fst).Nodup) (hs : ∀ so ∈ items, 1 ≤ so.1 ∧ so.1 < cap)
    (ho : ∀ so ∈ items, so.2 < hd.length) :
    ∀ o < hd.length, ValidSLL ((pushes hd nx items).1.getD o 0) (pushes hd nx items).2 cap
      (bucketSlots items o) := by
  induction items using List.reverseRecOn with
  | nil =>
    intro o ho'
    simp only [pushes, List.foldl_nil, bucketSlots, List.filter_nil, List.map_nil,
      List.reverse_nil]
    rw [hhd o ho']
    exact ValidSLL.nil _ _
  | append_singleton items x ih =>
    have hnd' : (items.map Prod.fst).Nodup := by
      simp only [List.map_append, List.map_cons, List.map_nil] at hnd
      exact (List.nodup_append.mp hnd).1
    have hxn : x.1 ∉ items.map Prod.fst := by
      simp only [List.map_append, List.map_cons, List.map_nil] at hnd
      intro hm
      exact (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_singleton_self _) rfl
    have ih' := ih hnd' (fun so h => hs so (List.mem_append_left _ h))
      (fun so h => ho so (List.mem_append_left _ h))
    have hx1 := hs x (List.mem_append_right _ (List.mem_singleton_self _))
    have hxo := ho x (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨hl1, hl2⟩ := length_pushes hd nx items
    intro o ho'
    rw [pushes_append]
    simp only [push1]
    have hnot : ∀ o', x.1 ∉ bucketSlots items o' := fun o' hm => by
      simp only [bucketSlots, List.mem_reverse, List.mem_map, List.mem_filter] at hm
      obtain ⟨so, ⟨hso, _⟩, hsx⟩ := hm
      exact hxn (List.mem_map.mpr ⟨so, hso, hsx⟩)
    by_cases hox : x.2 = o
    · subst hox
      have hb : bucketSlots (items ++ [x]) x.2 = x.1 :: bucketSlots items x.2 := by
        simp [bucketSlots, List.filter_append]
      rw [hb, List.getD_eq_getElem?_getD, List.getElem?_set_self (by wr_omega), Option.getD_some]
      exact (ih' x.2 ho').cons hx1.1 hx1.2 (by wr_omega) (hnot _)
    · have hb : bucketSlots (items ++ [x]) o = bucketSlots items o := by
        simp [bucketSlots, List.filter_append, hox]
      rw [hb, List.getD_eq_getElem?_getD, List.getElem?_set_ne hox, ← List.getD_eq_getElem?_getD]
      exact (ih' o ho').congr_nxt fun s hs' => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun h => hnot o (by rw [h]; exact hs')),
          ← List.getD_eq_getElem?_getD]

lemma mem_bucketSlots {items : List (ℕ × ℕ)} {o s : ℕ} :
    s ∈ bucketSlots items o ↔ (s, o) ∈ items := by
  simp only [bucketSlots, List.mem_reverse, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨so, ⟨h, h2⟩, rfl⟩; rw [← h2]; exact h
  · intro h; exact ⟨(s, o), ⟨h, rfl⟩, rfl⟩

end MinorDecomp
