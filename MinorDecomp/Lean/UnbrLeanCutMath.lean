module

public import MinorDecomp.Lean.UnbrLeanAlgoMath
public import MinorDecomp.Lean.UnbrLeanEnumMark
public import MinorDecomp.Flow.Corollaries
import MinorDecomp.Wram.FastArithHook

/-!
# The small graph of Korhonen's Lemma 15.18

Korhonen proves Lemma 15.18 (`lem:alinkedwitness`) by building the graph
`G[N[C]]` without the edges inside `N(C)`, and then running the Ford–Fulkerson algorithm on it.
This file gives the mathematics of that step.

The vertices of `N[C]` get numbers from the list `alNumList N Cl r`: first the list `Cl` of `C`,
then the new neighbours of each vertex of `C`, in order. The small graph `alGraph N L r` has an
edge `(i, j)` when `i < r`, `L[j]` is a neighbour of `L[i]`, and `i < j`. Lemma
`alGraph_adj_iff` says that `i` and `j` are adjacent in it exactly when `L[i]` and `L[j]` are
adjacent in `G` and one of `i, j` is below `r`. The edges inside `N(C)` are left out, as Korhonen
says, because they never cross a cut with `N(C)` on one side.

Theorem `alCut_answer` turns the answer of `Flow.disjointPaths` on the small graph, asked for
`|N(C)| + 1` paths from the numbers of `bag(t) ∩ N[C]` to the numbers of `N(C)`, into a minimum
cut of `G[N[C]]` between `bag(t) ∩ N[C]` and `N(C)` (`IsMinLinkCut`). That cut is the input of
Lemma 15.18 (`aLinked_of_minLinkCut`).
-/

@[expose] public section

namespace MinorDecomp

/-! ## The numbering of `N[C]` -/

/-- Append to `L` each element of `ys` that is not yet in it. -/
def alExt (L ys : List ℕ) : List ℕ :=
  ys.foldl (fun L y => if y ∈ L then L else L ++ [y]) L

lemma alExt_nil (L : List ℕ) : alExt L [] = L := rfl

lemma alExt_append (L ys zs : List ℕ) : alExt L (ys ++ zs) = alExt (alExt L ys) zs := by
  simp [alExt, List.foldl_append]

lemma alExt_concat (L ys : List ℕ) (y : ℕ) :
    alExt L (ys ++ [y]) = if y ∈ alExt L ys then alExt L ys else alExt L ys ++ [y] := by
  rw [alExt_append]; rfl

lemma prefix_alExt (L ys : List ℕ) : L <+: alExt L ys := by
  induction ys using List.reverseRecOn with
  | nil => exact List.prefix_refl _
  | append_singleton ys y ih =>
    rw [alExt_concat]
    split_ifs
    · exact ih
    · exact ih.trans (List.prefix_append _ _)

lemma mem_alExt {L ys : List ℕ} {x : ℕ} : x ∈ alExt L ys ↔ x ∈ L ∨ x ∈ ys := by
  induction ys using List.reverseRecOn with
  | nil => simp [alExt_nil]
  | append_singleton ys y ih =>
    rw [alExt_concat, List.mem_append, List.mem_singleton, ← or_assoc, ← ih]
    split_ifs with h
    · exact ⟨Or.inl, fun h' => h'.elim id fun e => e ▸ h⟩
    · rw [List.mem_append, List.mem_singleton]

lemma nodup_alExt {L : List ℕ} (hL : L.Nodup) (ys : List ℕ) : (alExt L ys).Nodup := by
  induction ys using List.reverseRecOn with
  | nil => exact hL
  | append_singleton ys y ih =>
    rw [alExt_concat]
    split_ifs with h
    · exact ih
    · refine List.nodup_append.mpr ⟨ih, List.nodup_singleton y, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      exact fun e => h (hb ▸ e ▸ ha)

/-- The numbering list of `N[C]` after the first `i` vertices of `Cl` have been scanned. -/
def alNumList (N : ℕ → List ℕ) (Cl : List ℕ) (i : ℕ) : List ℕ :=
  (Cl.take i).foldl (fun L c => alExt L (N c)) Cl

lemma alNumList_zero (N : ℕ → List ℕ) (Cl : List ℕ) : alNumList N Cl 0 = Cl := by
  simp [alNumList]

lemma alNumList_succ (N : ℕ → List ℕ) {Cl : List ℕ} {i : ℕ} (hi : i < Cl.length) :
    alNumList N Cl (i + 1) = alExt (alNumList N Cl i) (N Cl[i]) := by
  unfold alNumList
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

private lemma foldl_alExt_prefix (N : ℕ → List ℕ) (cs : List ℕ) (L : List ℕ) :
    L <+: cs.foldl (fun L c => alExt L (N c)) L := by
  induction cs generalizing L with
  | nil => exact List.prefix_refl _
  | cons c cs ih => exact (prefix_alExt L (N c)).trans (ih _)

private lemma foldl_alExt_nodup (N : ℕ → List ℕ) (cs : List ℕ) {L : List ℕ} (hL : L.Nodup) :
    (cs.foldl (fun L c => alExt L (N c)) L).Nodup := by
  induction cs generalizing L with
  | nil => exact hL
  | cons c cs ih => exact ih (nodup_alExt hL _)

private lemma foldl_alExt_mem (N : ℕ → List ℕ) (cs : List ℕ) (L : List ℕ) {x : ℕ} :
    x ∈ cs.foldl (fun L c => alExt L (N c)) L ↔ x ∈ L ∨ ∃ c ∈ cs, x ∈ N c := by
  induction cs generalizing L with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, ih, mem_alExt, List.mem_cons, exists_eq_or_imp]
    tauto

lemma prefix_alNumList (N : ℕ → List ℕ) (Cl : List ℕ) (i : ℕ) : Cl <+: alNumList N Cl i :=
  foldl_alExt_prefix N _ Cl

lemma nodup_alNumList (N : ℕ → List ℕ) {Cl : List ℕ} (hCl : Cl.Nodup) (i : ℕ) :
    (alNumList N Cl i).Nodup :=
  foldl_alExt_nodup N _ hCl

lemma mem_alNumList {N : ℕ → List ℕ} {Cl : List ℕ} {i x : ℕ} :
    x ∈ alNumList N Cl i ↔ x ∈ Cl ∨ ∃ c ∈ Cl.take i, x ∈ N c :=
  foldl_alExt_mem N _ Cl

/-- Each numbering list is a prefix of the next one. -/
lemma alNumList_prefix_succ (N : ℕ → List ℕ) {Cl : List ℕ} {i : ℕ} (hi : i < Cl.length) :
    alNumList N Cl i <+: alNumList N Cl (i + 1) := by
  rw [alNumList_succ N hi]; exact prefix_alExt _ _

private lemma alNumList_prefix_add (N : ℕ → List ℕ) (Cl : List ℕ) (i d : ℕ) :
    alNumList N Cl i <+: alNumList N Cl (i + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    by_cases h : i + d < Cl.length
    · exact ih.trans (alNumList_prefix_succ N h)
    · have e : alNumList N Cl (i + (d + 1)) = alNumList N Cl (i + d) := by
        simp only [alNumList]
        rw [List.take_of_length_le (by wr_omega), List.take_of_length_le (by wr_omega)]
      rw [e]; exact ih

lemma alNumList_prefix_final (N : ℕ → List ℕ) {Cl : List ℕ} {i : ℕ} (hi : i ≤ Cl.length) :
    alNumList N Cl i <+: alNumList N Cl Cl.length := by
  have := alNumList_prefix_add N Cl i (Cl.length - i)
  rwa [Nat.add_sub_cancel' hi] at this

/-- The final numbering list holds exactly the vertices of `N[C]`. -/
lemma mem_alNumList_final {G : Graph} (hG : G.IsValid) {N : ℕ → List ℕ} (hN : G.IsAdjList N)
    {Cl : List ℕ} (hCn : ∀ c ∈ Cl, c < G.n) {x : ℕ} :
    x ∈ alNumList N Cl Cl.length ↔ x ∈ Cl.toFinset ∪ G.setNbr Cl.toFinset := by
  rw [mem_alNumList, List.take_length, Finset.mem_union, Graph.mem_setNbr hG, List.mem_toFinset]
  constructor
  · rintro (h | ⟨c, hc, hx⟩)
    · exact Or.inl h
    · by_cases h : x ∈ Cl
      · exact Or.inl h
      · exact Or.inr ⟨fun h' => h h', c, List.mem_toFinset.mpr hc,
          ((hN c (hCn c hc)).2 x).mp hx⟩
  · rintro (h | ⟨_, c, hc, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, List.mem_toFinset.mp hc, ((hN c (hCn c (List.mem_toFinset.mp hc))).2 x).mpr hx⟩

/-! ## The number array -/

/-- The number array: `v ↦ idx(v) + 1` for `v` in `L.drop i`, and `0` elsewhere. -/
def alIdx (n : ℕ) (L : List ℕ) (i : ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ L.drop i then L.idxOf v + 1 else 0

@[simp] lemma length_alIdx (n : ℕ) (L : List ℕ) (i : ℕ) : (alIdx n L i).length = n := by
  simp [alIdx]

lemma getElem_alIdx {n : ℕ} {L : List ℕ} {i v : ℕ} (hv : v < (alIdx n L i).length) :
    (alIdx n L i)[v] = if v ∈ L.drop i then L.idxOf v + 1 else 0 := by
  simp [alIdx]

lemma alIdx_nil (n : ℕ) : alIdx n [] 0 = wsMarks n ∅ := by
  simp [alIdx, wsMarks]

lemma alIdx_length_eq (n : ℕ) (L : List ℕ) : alIdx n L L.length = wsMarks n ∅ := by
  simp [alIdx, wsMarks]

/-- Giving a new vertex `y` the next number. -/
lemma alIdx_set_new {n : ℕ} {L : List ℕ} {y : ℕ} (hy : y ∉ L) :
    (alIdx n L 0).set y (L.length + 1) = alIdx n (L ++ [y]) 0 := by
  refine List.ext_getElem (by simp) fun v h1 h2 => ?_
  simp only [List.getElem_set, getElem_alIdx, List.drop_zero, List.mem_append, List.mem_singleton]
  by_cases hv : v = y
  · subst hv
    simp [List.idxOf_append_of_notMem hy]
  · simp only [Ne.symm hv, hv, or_false, ite_false]
    by_cases hvL : v ∈ L
    · simp [hvL, List.idxOf_append_of_mem hvL]
    · simp [hvL]

/-- Clearing the number of `L[i]`. -/
lemma alIdx_set_clear {n : ℕ} {L : List ℕ} (hL : L.Nodup) {i : ℕ} (hi : i < L.length) :
    (alIdx n L i).set L[i] 0 = alIdx n L (i + 1) := by
  have hd : L.drop i = L[i] :: L.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hnot : L[i] ∉ L.drop (i + 1) := by
    have hn : (L.drop i).Nodup := hL.sublist (List.drop_sublist i L)
    rw [hd] at hn
    exact (List.nodup_cons.mp hn).1
  refine List.ext_getElem (by simp) fun v h1 h2 => ?_
  simp only [List.getElem_set, getElem_alIdx, hd, List.mem_cons]
  by_cases hv : v = L[i]
  · subst hv; simp [hnot]
  · simp [Ne.symm hv, hv]

/-- The scratch array of the numbering: the list `L`, then the old contents. -/
lemma alPad_set {L vb : List ℕ} (h : L.length < vb.length) (y : ℕ) :
    (L ++ vb.drop L.length).set L.length y = (L ++ [y]) ++ vb.drop (L.length + 1) := by
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.append_assoc]
  congr 1
  rw [List.drop_eq_getElem_cons h, List.set_cons_zero, List.singleton_append]

/-! ## The small graph -/

/-- The edges of the small graph from the number `i`, for the neighbour list `ys`. -/
def alEdgesAt (L : List ℕ) (i : ℕ) (ys : List ℕ) : List (ℕ × ℕ) :=
  (ys.filter fun y => decide (i < L.idxOf y)).map fun y => (i, L.idxOf y)

/-- The edges of the small graph from the numbers below `i`. -/
def alEdges (N : ℕ → List ℕ) (L : List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range i).flatMap fun j => alEdgesAt L j (N (L.getD j 0))

/-- The small graph: `G[N[C]]` without the edges inside `N(C)`, on the numbers of `L`. -/
def alGraph (N : ℕ → List ℕ) (L : List ℕ) (r : ℕ) : Graph :=
  ⟨L.length, alEdges N L r⟩

lemma alEdgesAt_concat (L : List ℕ) (i : ℕ) (ys : List ℕ) (y : ℕ) :
    alEdgesAt L i (ys ++ [y]) =
      alEdgesAt L i ys ++ if i < L.idxOf y then [(i, L.idxOf y)] else [] := by
  unfold alEdgesAt
  rw [List.filter_append, List.map_append]
  congr 1
  by_cases h : i < L.idxOf y <;> simp [h]

lemma alEdges_zero (N : ℕ → List ℕ) (L : List ℕ) : alEdges N L 0 = [] := rfl

lemma alEdges_succ (N : ℕ → List ℕ) (L : List ℕ) (i : ℕ) :
    alEdges N L (i + 1) = alEdges N L i ++ alEdgesAt L i (N (L.getD i 0)) := by
  simp [alEdges, List.range_succ, List.flatMap_append]

lemma length_alEdgesAt_le (L : List ℕ) (i : ℕ) (ys : List ℕ) :
    (alEdgesAt L i ys).length ≤ ys.length := by
  unfold alEdgesAt
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- The number of edges is at most the sum of the degrees of the first `i` vertices. -/
lemma length_alEdges_le (N : ℕ → List ℕ) (L : List ℕ) (i : ℕ) :
    (alEdges N L i).length ≤ ((List.range i).map fun j => (N (L.getD j 0)).length).sum := by
  induction i with
  | zero => simp [alEdges_zero]
  | succ i ih =>
    rw [alEdges_succ, List.length_append, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact Nat.add_le_add ih (length_alEdgesAt_le _ _ _)

lemma mem_alEdges {N : ℕ → List ℕ} {L : List ℕ} {i : ℕ} {e : ℕ × ℕ} :
    e ∈ alEdges N L i ↔ ∃ j < i, ∃ y ∈ N (L.getD j 0), j < L.idxOf y ∧ e = (j, L.idxOf y) := by
  simp only [alEdges, alEdgesAt, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, y, ⟨hy, hlt⟩, rfl⟩
    exact ⟨j, hj, y, hy, hlt, rfl⟩
  · rintro ⟨j, hj, y, hy, hlt, rfl⟩
    exact ⟨j, hj, y, ⟨hy, hlt⟩, rfl⟩

/-- The facts about the numbering list that the small graph needs. -/
structure AlNum (G : Graph) (N : ℕ → List ℕ) (Cl L : List ℕ) : Prop where
  nodup : L.Nodup
  pre : Cl <+: L
  mem : ∀ x, x ∈ L ↔ x ∈ Cl.toFinset ∪ G.setNbr Cl.toFinset
  cn : ∀ c ∈ Cl, c < G.n

lemma alNum_final {G : Graph} (hG : G.IsValid) {N : ℕ → List ℕ} (hN : G.IsAdjList N)
    {Cl : List ℕ} (hCl : Cl.Nodup) (hCn : ∀ c ∈ Cl, c < G.n) :
    AlNum G N Cl (alNumList N Cl Cl.length) :=
  ⟨nodup_alNumList N hCl _, prefix_alNumList N Cl _, fun _ => mem_alNumList_final hG hN hCn, hCn⟩

lemma alGetD_mem {L : List ℕ} {i : ℕ} (hi : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

namespace AlNum

variable {G : Graph} {N : ℕ → List ℕ} {Cl L : List ℕ}

lemma getD_of_lt (h : AlNum G N Cl L) {i : ℕ} (hi : i < Cl.length) :
    L.getD i 0 = Cl.getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (lt_of_lt_of_le hi h.pre.length_le),
    h.pre.getElem hi]


/-- A number is below `|C|` exactly when its vertex is in `C`. -/
lemma mem_C_iff (h : AlNum G N Cl L) {i : ℕ} (hi : i < L.length) :
    L.getD i 0 ∈ Cl ↔ i < Cl.length := by
  constructor
  · intro hc
    obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
    have hjL : j < L.length := lt_of_lt_of_le hj h.pre.length_le
    have e : L[j] = L[i] := by rw [← h.pre.getElem hj, hcj, List.getD_eq_getElem _ _ hi]
    have := (h.nodup.getElem_inj_iff).mp e
    wr_omega
  · intro hr
    rw [h.getD_of_lt hr, List.getD_eq_getElem _ _ hr]
    exact List.getElem_mem hr

lemma idxOf_getD (h : AlNum G N Cl L) {i : ℕ} (hi : i < L.length) : L.idxOf (L.getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ hi]; exact h.nodup.idxOf_getElem i hi

lemma getD_idxOf {x : ℕ} (hx : x ∈ L) : L.getD (L.idxOf x) 0 = x := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hx)]
  exact List.getElem_idxOf _

lemma injOn (h : AlNum G N Cl L) :
    Set.InjOn (fun i => L.getD i 0) (Finset.range L.length : Set ℕ) := by
  intro i hi j hj e
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have := congrArg L.idxOf e
  simp only at this
  rwa [h.idxOf_getD hi, h.idxOf_getD hj] at this

lemma image_range (h : AlNum G N Cl L) :
    (Finset.range L.length).image (fun i => L.getD i 0) = Cl.toFinset ∪ G.setNbr Cl.toFinset := by
  ext x
  rw [Finset.mem_image, ← h.mem x]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact alGetD_mem (Finset.mem_range.mp hi)
  · intro hx
    exact ⟨L.idxOf x, Finset.mem_range.mpr (List.idxOf_lt_length_iff.mpr hx), getD_idxOf hx⟩

end AlNum

/-- A vertex of `C` has all its neighbours in `L`. -/
lemma AlNum.nbr_mem {G : Graph} (hG : G.IsValid) {N : ℕ → List ℕ} (hN : G.IsAdjList N)
    {Cl L : List ℕ} (h : AlNum G N Cl L) {j : ℕ} (hj : j < Cl.length) {y : ℕ}
    (hy : y ∈ N (L.getD j 0)) : y ∈ L := by
  rw [h.getD_of_lt hj, List.getD_eq_getElem _ _ hj] at hy
  have hc := List.getElem_mem hj
  rw [h.mem, Finset.mem_union, Graph.mem_setNbr hG]
  by_cases hyC : y ∈ Cl.toFinset
  · exact Or.inl hyC
  · exact Or.inr ⟨hyC, Cl[j], List.mem_toFinset.mpr hc, ((hN _ (h.cn _ hc)).2 y).mp hy⟩

lemma AlNum.getD_lt_of_lt {G : Graph} {N : ℕ → List ℕ} {Cl L : List ℕ} (h : AlNum G N Cl L)
    {j : ℕ} (hj : j < Cl.length) : L.getD j 0 < G.n := by
  rw [h.getD_of_lt hj, List.getD_eq_getElem _ _ hj]; exact h.cn _ (List.getElem_mem hj)

/-- The adjacency of the small graph. -/
lemma alGraph_adj_iff {G : Graph} (hG : G.IsValid) {N : ℕ → List ℕ} (hN : G.IsAdjList N)
    {Cl L : List ℕ} (h : AlNum G N Cl L) {a b : ℕ} (ha : a < L.length) (hb : b < L.length) :
    (alGraph N L Cl.length).adj.Adj a b ↔
      (a < Cl.length ∨ b < Cl.length) ∧ G.adj.Adj (L.getD a 0) (L.getD b 0) := by
  have hfwd : ∀ j < Cl.length, ∀ y ∈ N (L.getD j 0),
      G.adj.Adj (L.getD j 0) (L.getD (L.idxOf y) 0) := fun j hj y hy => by
    rw [AlNum.getD_idxOf (h.nbr_mem hG hN hj hy)]
    exact ((hN _ (h.getD_lt_of_lt hj)).2 y).mp hy
  have hback : ∀ a b, a < Cl.length → b < L.length → a < b →
      G.adj.Adj (L.getD a 0) (L.getD b 0) → (a, b) ∈ alEdges N L Cl.length :=
    fun a b ha' hb' hab hadj => by
      rw [mem_alEdges]
      have hy : L.getD b 0 ∈ N (L.getD a 0) := ((hN _ (h.getD_lt_of_lt ha')).2 _).mpr hadj
      exact ⟨a, ha', L.getD b 0, hy, by rw [h.idxOf_getD hb']; exact hab,
        by rw [h.idxOf_getD hb']⟩
  constructor
  · rintro ⟨-, e, he, hj⟩
    obtain ⟨j, hj', y, hy, -, rfl⟩ := mem_alEdges.mp he
    rcases hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · simp only at e1 e2; subst e1 e2
      exact ⟨Or.inl hj', hfwd j hj' y hy⟩
    · simp only at e1 e2; subst e1 e2
      exact ⟨Or.inr hj', (hfwd j hj' y hy).symm⟩
  · rintro ⟨hr, hadj⟩
    have hne : a ≠ b := fun e => hadj.ne (by rw [e])
    refine ⟨hne, ?_⟩
    rcases Nat.lt_or_gt_of_ne hne with hab | hab
    · have ha' : a < Cl.length := hr.elim id fun hb' => by wr_omega
      exact ⟨(a, b), hback a b ha' hb hab hadj, Or.inl ⟨rfl, rfl⟩⟩
    · have hb' : b < Cl.length := hr.elim (fun ha' => by wr_omega) id
      exact ⟨(b, a), hback b a hb' ha hab hadj.symm, Or.inr ⟨rfl, rfl⟩⟩

lemma alGraph_isValid {G : Graph} (hG : G.IsValid) {N : ℕ → List ℕ} (hN : G.IsAdjList N)
    {Cl L : List ℕ} (h : AlNum G N Cl L) : (alGraph N L Cl.length).IsValid := by
  intro e he
  obtain ⟨j, hj, y, hy, -, rfl⟩ := mem_alEdges.mp he
  exact ⟨lt_of_lt_of_le hj h.pre.length_le,
    List.idxOf_lt_length_iff.mpr (h.nbr_mem hG hN hj hy)⟩

/-! ## From a cut of the small graph to a cut of `G[N[C]]` -/

/-- The numbers of the vertices of `X₀` in the small graph. -/
def alXH (L : List ℕ) (X₀ : Finset ℕ) : Finset ℕ :=
  (Finset.range L.length).filter fun i => L.getD i 0 ∈ X₀

/-- The numbers of the vertices of `N(C)` in the small graph: those from `r` on. -/
def alZH (L : List ℕ) (r : ℕ) : Finset ℕ :=
  (Finset.range L.length).filter fun i => r ≤ i

lemma card_alZH (L : List ℕ) (r : ℕ) : (alZH L r).card = L.length - r := by
  have : alZH L r = Finset.Ico r L.length := by
    ext i; simp only [alZH, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; wr_omega
  rw [this, Nat.card_Ico]

/-- A cut of the small graph between the numbers of `X₀` and of `N(C)` gives, through the
numbering, a cut of `G[N[C]]` between `X₀ ∩ N[C]` and `N(C)` of the same order. Every cut of
`G[N[C]]` gives back a cut of the small graph, so the minimum is kept. -/
lemma isMinLinkCut_of_cutSplit {G : Graph} (hG : G.IsValid) {N : ℕ → List ℕ}
    (hN : G.IsAdjList N) {Cl L : List ℕ} (h : AlNum G N Cl L) {X₀ A B : Finset ℕ}
    (hs : (alGraph N L Cl.length).IsCutSplit (Finset.range L.length) (alXH L X₀)
      (alZH L Cl.length) A B) :
    IsMinLinkCut G X₀ Cl.toFinset (A.image fun i => L.getD i 0) (B.image fun i => L.getD i 0) ∧
      (A.image fun i => L.getD i 0) ∩ (B.image fun i => L.getD i 0) =
        (A ∩ B).image fun i => L.getD i 0 := by
  obtain ⟨hAB, hXA, hZB, hno, hcard⟩ := hs
  wr_set f : ℕ → ℕ := fun i => L.getD i 0 with hf
  wr_set H := alGraph N L Cl.length
  have hHn : H.n = L.length := rfl
  have hHv : H.IsValid := alGraph_isValid hG hN h
  have hAr : A ⊆ Finset.range L.length := hAB ▸ Finset.subset_union_left
  have hBr : B ⊆ Finset.range L.length := hAB ▸ Finset.subset_union_right
  have hinj : Set.InjOn f ((A ∪ B : Finset ℕ) : Set ℕ) := by rw [hAB]; exact h.injOn
  have hinter : A.image f ∩ B.image f = (A ∩ B).image f :=
    (Finset.image_inter_of_injOn A B (by rw [← Finset.coe_union]; exact hinj)).symm
  have hfC : ∀ i < L.length, f i ∈ Cl.toFinset ↔ i < Cl.length := fun i hi => by
    rw [List.mem_toFinset]; exact h.mem_C_iff hi
  have hU : ∀ v ∈ Cl.toFinset ∪ G.setNbr Cl.toFinset, ∃ i < L.length, f i = v := fun v hv => by
    have hvL := (h.mem v).mpr hv
    exact ⟨L.idxOf v, List.idxOf_lt_length_iff.mpr hvL, AlNum.getD_idxOf hvL⟩
  have hNC : ∀ i < L.length, f i ∈ G.setNbr Cl.toFinset ↔ Cl.length ≤ i := fun i hi => by
    have hfU := (h.mem (f i)).mp (alGetD_mem hi)
    constructor
    · intro hn
      by_contra hlt
      push Not at hlt
      exact (Finset.mem_sdiff.mp hn).2 ((hfC i hi).mpr hlt)
    · intro hle
      rcases Finset.mem_union.mp hfU with h1 | h1
      · exact absurd ((hfC i hi).mp h1) (by wr_omega)
      · exact h1
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, hinter⟩
  · rw [← Finset.image_union, hAB, h.image_range]
  · intro a ha b hb hadj
    obtain ⟨haX, haY⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbY, hbX⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp haX
    obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hbY
    have hiB : i ∉ B := fun hi => haY (Finset.mem_image_of_mem f hi)
    have hjA : j ∉ A := fun hj => hbX (Finset.mem_image_of_mem f hj)
    have hi := Finset.mem_range.mp (hAr hiA)
    have hj := Finset.mem_range.mp (hBr hjB)
    by_cases hr : i < Cl.length ∨ j < Cl.length
    · exact hno i (Finset.mem_sdiff.mpr ⟨hiA, hiB⟩) j (Finset.mem_sdiff.mpr ⟨hjB, hjA⟩)
        ((alGraph_adj_iff hG hN h hi hj).mpr ⟨hr, hadj⟩)
    · push Not at hr
      exact hiB (hZB (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hr.1⟩))
  · intro v hv
    obtain ⟨hv0, hvU⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, hi, rfl⟩ := hU v hvU
    exact Finset.mem_image_of_mem f
      (hXA (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hv0⟩))
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := hU v (Finset.mem_union_right _ hv)
    exact Finset.mem_image_of_mem f
      (hZB (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, (hNC i hi).mp hv⟩))
  · intro X' Y' hsep hX' hY'
    obtain ⟨hXY', hno'⟩ := hsep
    wr_set P := (Finset.range L.length).filter fun i => f i ∈ X' with hP
    wr_set Q := (Finset.range L.length).filter fun i => f i ∈ Y' with hQ
    have hPQ : H.IsSeparation P Q := by
      refine ⟨?_, fun i hi j hj hadj => ?_⟩
      · ext i
        simp only [P, Q, Finset.mem_union, Finset.mem_filter, hHn]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
        · intro hi
          have : f i ∈ X' ∪ Y' :=
            hXY' ▸ (h.mem (f i)).mp (alGetD_mem (Finset.mem_range.mp hi))
          rcases Finset.mem_union.mp this with h1 | h1
          · exact Or.inl ⟨hi, h1⟩
          · exact Or.inr ⟨hi, h1⟩
      · simp only [P, Q, Finset.mem_sdiff, Finset.mem_filter, not_and] at hi hj
        have hi' := Finset.mem_range.mp hi.1.1
        have hj' := Finset.mem_range.mp hj.1.1
        have hG' := ((alGraph_adj_iff hG hN h hi' hj').mp hadj).2
        exact hno' (f i) (Finset.mem_sdiff.mpr ⟨hi.1.2, hi.2 hi.1.1⟩) (f j)
          (Finset.mem_sdiff.mpr ⟨hj.1.2, hj.2 hj.1.1⟩) hG'
    have hXP : alXH L X₀ ⊆ P := fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi1, hX' (Finset.mem_inter.mpr
        ⟨hi2, (h.mem _).mp (alGetD_mem (Finset.mem_range.mp hi1))⟩)⟩
    have hZQ : alZH L Cl.length ⊆ Q := fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi1, hY' ((hNC i (Finset.mem_range.mp hi1)).mpr hi2)⟩
    have hXr : alXH L X₀ ⊆ Finset.range H.n := Finset.filter_subset _ _
    have hZr : alZH L Cl.length ⊆ Finset.range H.n := Finset.filter_subset _ _
    have hsepH := (H.separatesComponents_iff_isSeparator hHv hXr hZr).mpr
      (hPQ.isSeparator hHv hXP hZQ)
    have hle := H.minCut_le_of_separatesComponents hsepH
    have hPQinj : ((P ∩ Q).image f).card = (P ∩ Q).card := by
      refine Finset.card_image_of_injOn (h.injOn.mono fun i hi => ?_)
      simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, P, Finset.mem_filter] at hi
      exact hi.1.1
    have hsub : (P ∩ Q).image f ⊆ X' ∩ Y' := fun v hv => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      simp only [P, Q, Finset.mem_inter, Finset.mem_filter] at hi
      exact Finset.mem_inter.mpr ⟨hi.1.2, hi.2.2⟩
    have hcardAB : ((A ∩ B).image f).card = (A ∩ B).card := by
      refine Finset.card_image_of_injOn (hinj.mono fun i hi => ?_)
      simp only [Finset.coe_inter, Finset.coe_union, Set.mem_inter_iff, Set.mem_union] at hi ⊢
      exact Or.inl hi.1
    rw [hinter, hcardAB, hcard]
    calc H.minCut (alXH L X₀) (alZH L Cl.length) ≤ (P ∩ Q).card := hle
      _ = ((P ∩ Q).image f).card := hPQinj.symm
      _ ≤ (X' ∩ Y').card := Finset.card_le_card hsub

lemma al_toFinset_map (f : ℕ → ℕ) (l : List ℕ) : (l.map f).toFinset = l.toFinset.image f := by
  ext; simp

/-- The answer of `Flow.disjointPaths` on the small graph, asked for `|N(C)| + 1` paths from the
numbers of `X₀` to the numbers of `N(C)`, is a minimum cut, because `N(C)` itself is a cut of
order `|N(C)|`. Its side `A_side` and its separator `S`, mapped back by the numbering, give a
minimum cut `(X, Y)` of `G[N[C]]` between `X₀ ∩ N[C]` and `N(C)` with `X ∩ Y` the image of
`S`. -/
theorem alCut_answer {G : Graph} (hG : G.IsValid) {N : ℕ → List ℕ} (hN : G.IsAdjList N)
    {Cl L : List ℕ} (h : AlNum G N Cl L) {X₀ : Finset ℕ} {out : List ℕ}
    (hout : Flow.IsDisjointPathsAnswer (alGraph N L Cl.length)
      ((Finset.range L.length : Finset ℕ) : Set ℕ) ((alXH L X₀ : Finset ℕ) : Set ℕ)
      ((alZH L Cl.length : Finset ℕ) : Set ℕ) (L.length - Cl.length + 1) out) :
    ∃ S As : List ℕ, out = 1 :: encList S ++ encList As ∧ S.Nodup ∧ As.Nodup ∧
      (∀ i ∈ As, i < L.length) ∧ (∀ i ∈ S, i ∈ As) ∧ S.length ≤ L.length - Cl.length ∧
      ∃ Y, IsMinLinkCut G X₀ Cl.toFinset (As.map fun i => L.getD i 0).toFinset Y ∧
        (As.map fun i => L.getD i 0).toFinset ∩ Y = (S.map fun i => L.getD i 0).toFinset := by
  wr_set H := alGraph N L Cl.length
  have hHv : H.IsValid := alGraph_isValid hG hN h
  have hXr : alXH L X₀ ⊆ Finset.range H.n := Finset.filter_subset _ _
  have hZr : alZH L Cl.length ⊆ Finset.range H.n := Finset.filter_subset _ _
  rcases Flow.isDisjointPathsAnswer_minCut_ordered hHv hXr hZr hout with
    ⟨-, hle, -⟩ | ⟨S, As, hSn, hAn, hlt, -, -, -, hsplit, hAB, hout'⟩
  · exfalso
    have hZsep : H.IsSeparator (alXH L X₀) (alZH L Cl.length) (alZH L Cl.length) :=
      ⟨hZr, fun u _ v hv p _ => ⟨v, p.end_mem_support, hv⟩⟩
    have h2 := H.minCut_le_of_separatesComponents
      ((H.separatesComponents_iff_isSeparator hHv hXr hZr).mpr hZsep)
    rw [card_alZH] at h2
    wr_omega
  · obtain ⟨hcut, hinter⟩ := isMinLinkCut_of_cutSplit hG hN h hsplit
    have hAr : As.toFinset ⊆ Finset.range L.length := hsplit.1 ▸ Finset.subset_union_left
    refine ⟨S, As, hout', hSn, hAn, fun i hi => Finset.mem_range.mp (hAr (List.mem_toFinset.mpr hi)),
      fun i hi => ?_, ?_, (Finset.range H.n \ As.toFinset ∪ S.toFinset).image fun i => L.getD i 0,
      ?_, ?_⟩
    · have : i ∈ S.toFinset := List.mem_toFinset.mpr hi
      rw [← hAB] at this
      exact List.mem_toFinset.mp (Finset.mem_inter.mp this).1
    · rw [List.toFinset_card_of_nodup hSn] at hlt; wr_omega
    · rw [al_toFinset_map]; exact hcut
    · rw [al_toFinset_map, al_toFinset_map, hinter, hAB]

end MinorDecomp
