module

public import MinorDecomp.TreeDecomp.BagOwnership
public import WordRAM.Std.Bfs
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 11.2 algorithm — Part 1: tree rooting, highest bags, and clique location

This file implements and verifies the first part of the linear-time WordRAM algorithm for
**Lemma 11.2 (Bag ownership)** (Section 11), in the second layer of `wordram`:

* `doubleEdges`: duplicates undirected tree edges `(s, t)` into directed edges `(s, t), (t, s)` for
  `WordRAM.Std.adjBuild` and `WordRAM.Std.bfs`, in `O(teLen + 1)` time.
* `bfsDist_eq_tree_dist`: bridges `WordRAM.Std.BfsDist` on the doubled tree edges to Mathlib's
  `D.tree.dist r t`.
* `findParents`: computes the parent array of the rooted tree in `O(teLen + 1)` time, proved to
  identify the unique parent of every non-root node (`computeParents_isParent`).
* `findHighestBag` and `findHighest`: computes `highest[v] = (highestBag hD r v hv).1` for all
  `v < G.n` in `O(k + B_tot + 1)` time (`computeHighest_eq_highestBag`).
* `locateClique`: locates a clique in time `O(len + 1)` ("Locating each clique then takes time
  proportional to its list size plus one"), returning `cliqueOwner hD r K hK`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Bag CSR representation -/

/-- The vertex list of bag `t` of `D`, as a function `ℕ → List ℕ` compatible with `Assn.adj`. -/
def bagFun (D : TreeDecomp) (t : ℕ) : List ℕ := D.bags.getD t []

/-- Total number of bag entries `∑_{t < D.k} |bags[t]|`. -/
def totalBagSize (D : TreeDecomp) : ℕ := start (bagFun D) D.k

lemma mem_bag_iff_mem_bagFun (D : TreeDecomp) (t v : ℕ) :
    v ∈ D.bag t ↔ v ∈ bagFun D t := by
  simp [TreeDecomp.bag, bagFun]

/-! ## Step 1a: Doubling tree edges (`doubleEdges`) -/

/-- Double each undirected edge `(s, t)` into `(s, t)` and `(t, s)`. -/
def doubleEdgeList (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.flatMap fun e => [e, (e.2, e.1)]

@[simp] lemma length_doubleEdgeList (E : List (ℕ × ℕ)) :
    (doubleEdgeList E).length = 2 * E.length := by
  induction E with
  | nil => simp [doubleEdgeList]
  | cons e E ih => simp [doubleEdgeList] at ih ⊢; wr_omega

lemma length_edgeCells_double (E : List (ℕ × ℕ)) :
    (edgeCells (doubleEdgeList E)).length = 4 * E.length := by
  rw [length_edgeCells, length_doubleEdgeList]; wr_omega

lemma doubleEdgeList_take_succ {E : List (ℕ × ℕ)} {i : ℕ} (hi : i < E.length) :
    edgeCells (doubleEdgeList (E.take (i + 1))) =
      edgeCells (doubleEdgeList (E.take i)) ++ [E[i].1, E[i].2, E[i].2, E[i].1] := by
  simp only [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, doubleEdgeList,
    List.flatMap_append, edgeCells]
  simp

/-- Write both directions `(s, t)` and `(t, s)` of each edge at `te` into `dst`. -/
wram_def doubleEdges (te, teLen, dst) {
  si := 0
  di := 0
  for i in 0 .. teLen {
    s := mem[te + si]
    t := mem[te + si + 1]
    mem[dst + di] := s
    mem[dst + di + 1] := t
    mem[dst + di + 2] := t
    mem[dst + di + 3] := s
    si := si + 2
    di := di + 4
  }
  return 0
}

def doubleEdgesSpec (w : ℕ) : Spec (List (ℕ × ℕ) × List ℕ) where
  pre := fun (E, ys) args => ⨆ (te : ℕ) (dst : ℕ),
    ⌜args = [te, E.length, dst] ∧ ys.length = 4 * E.length ∧
      4 * E.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list te (edgeCells E) * Assn.list dst ys
  post := fun (E, _) args v => ⨆ (te : ℕ) (dst : ℕ),
    ⌜args = [te, E.length, dst] ∧ v = 0⌝ *
      Assn.list te (edgeCells E) * Assn.list dst (edgeCells (doubleEdgeList E))

private lemma list_set_four {xs ys : List ℕ} {a b c d : ℕ}
    (hlen : ys.length ≥ 4) :
    ((((xs ++ ys).set xs.length a).set (xs.length + 1) b).set (xs.length + 2) c).set
      (xs.length + 3) d = (xs ++ [a, b, c, d]) ++ ys.drop 4 := by
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, yr⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp [List.set_append_right]

theorem doubleEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some doubleEdges) :
    Meets w p f ((doubleEdgesSpec w).withCost fun x _ => 80 * x.1.length + 25) := by
  sep_enter ⟨E, ys⟩ with hys hfit hw4
  have hl := length_edgeCells E
  sep_run
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[te, E.length, dst, 2 * i, 4 * i, i, st.1, st.2], i ≤ E.length,
     70 * (E.length - i) + 5,
     [Assn.list te (edgeCells E),
      Assn.list dst (edgeCells (doubleEdgeList (E.take i)) ++ ys.drop (4 * i))]⟩) with ⟨sv, tv⟩
  · have hlen_pref : (edgeCells (doubleEdgeList (E.take i))).length = 4 * i := by
      rw [length_edgeCells_double, List.length_take, Nat.min_eq_left (by wr_omega)]
    have hdrop_len : (ys.drop (4 * i)).length ≥ 4 := by simp [hys]; wr_omega
    have h1 : (edgeCells E)[2 * i]'(by wr_omega) = E[i].1 := by
      have := (edgeCells_getD (E := E) hhi).1
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hhi] at this
      simpa [show i + i = 2 * i by wr_omega] using this
    have h2 : (edgeCells E)[2 * i + 1]'(by wr_omega) = E[i].2 := by
      have := (edgeCells_getD (E := E) hhi).2
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hhi] at this
      simpa [show i + i = 2 * i by wr_omega] using this
    sep_words
    sep_run
    rw [doubleEdgeList_take_succ hhi]
    have h4 : 4 * (i + 1) = 4 * i + 4 := by wr_omega
    rw [h4, ← List.drop_drop, hs, ht, h1, h2]
    have hset := list_set_four (xs := edgeCells (doubleEdgeList (E.take i)))
      (ys := ys.drop (4 * i)) (a := E[i].1) (b := E[i].2) (c := E[i].2) (d := E[i].1) hdrop_len
    simpa only [hlen_pref, List.drop_drop, Nat.add_comm 4 (4 * i)] using hset
  · sep_run

/-! ## Bridge: `BfsDist` on `doubleEdgeList D.treeEdges` equals `D.tree.dist` -/

lemma mem_adjOf_doubleEdgeList {D : TreeDecomp}
    (he : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2)
    (u v : Fin D.k) :
    v.1 ∈ adjOf (doubleEdgeList D.treeEdges) u.1 ↔ D.tree.Adj u v := by
  simp only [adjOf, doubleEdgeList, List.mem_map, List.mem_filter, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, TreeDecomp.tree, Joins]
  constructor
  · rintro ⟨p, ⟨⟨e, he', hp⟩, ha⟩, hb⟩
    rcases hp with hp | hp
    · rw [hp] at ha hb
      obtain ⟨_, _, hne⟩ := he e he'
      exact ⟨fun hEq => hne (ha.trans ((congrArg Fin.val hEq).trans hb.symm)),
        e, he', Or.inl ⟨ha, hb⟩⟩
    · rw [hp] at ha hb
      obtain ⟨_, _, hne⟩ := he e he'
      exact ⟨fun hEq => hne (hb.trans ((congrArg Fin.val hEq).symm.trans ha.symm)),
        e, he', Or.inr ⟨hb, ha⟩⟩
  · rintro ⟨_, e, he', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, ⟨⟨e, he', Or.inl rfl⟩, h1⟩, h2⟩
    · exact ⟨(e.2, e.1), ⟨⟨e, he', Or.inr rfl⟩, h2⟩, h1⟩

lemma adjOf_doubleEdgeList_lt {D : TreeDecomp}
    (he : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2)
    (u : ℕ) (v : ℕ) (hv : v ∈ adjOf (doubleEdgeList D.treeEdges) u) : v < D.k := by
  simp only [adjOf, doubleEdgeList, List.mem_map, List.mem_filter, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hv
  rcases hv with ⟨p, ⟨⟨e, he', hp⟩, _⟩, rfl⟩
  rcases hp with hp | hp
  · rw [hp]; exact (he e he').2.1
  · rw [hp]; exact (he e he').1

private lemma bfsPath_cons {G : ℕ → List ℕ} {s u t k : ℕ}
    (hsu : u ∈ G s) (hp : WordRAM.Std.Path G u t k) :
    WordRAM.Std.Path G s t (k + 1) := by
  induction hp with
  | refl => exact WordRAM.Std.Path.step WordRAM.Std.Path.refl hsu
  | step _ hadj ih => exact WordRAM.Std.Path.step ih hadj

/-- A `WordRAM.Std.Path` of length `d` in `adjOf (doubleEdgeList D.treeEdges)` corresponds to a
`SimpleGraph.Walk` of length `d` in `D.tree`. -/
lemma bfsPath_iff_exists_walk {D : TreeDecomp}
    (he : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2)
    (r t : Fin D.k) (d : ℕ) :
    WordRAM.Std.Path (adjOf (doubleEdgeList D.treeEdges)) r.1 t.1 d ↔
      ∃ w : D.tree.Walk r t, w.length = d := by
  constructor
  · intro hp
    generalize htv : t.1 = tv at hp
    induction hp generalizing t with
    | refl =>
      have : r = t := Fin.ext htv.symm
      subst this; exact ⟨.nil, rfl⟩
    | @step u v k hp' hmem ih =>
      subst htv
      have hu : u < D.k := by
        cases hp' with
        | refl => exact r.2
        | step _ hmem' => exact adjOf_doubleEdgeList_lt he _ _ hmem'
      obtain ⟨w, hw⟩ := ih ⟨u, hu⟩ rfl
      have hadj : D.tree.Adj ⟨u, hu⟩ t := (mem_adjOf_doubleEdgeList he ⟨u, hu⟩ t).mp hmem
      exact ⟨w.concat hadj, by simp [hw]⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | nil => exact WordRAM.Std.Path.refl
    | @cons a b c hadj q ih =>
      rw [SimpleGraph.Walk.length_cons]
      exact bfsPath_cons ((mem_adjOf_doubleEdgeList he a b).mpr hadj) ih

/-- **BFS distance bridge**: if `dist` satisfies `BfsDist D.k (adjOf (doubleEdgeList D.treeEdges)) r.1 dist`
for a tree decomposition `D` (`D.tree.IsTree`), then `dist.getD t.1 0 = D.tree.dist r t` (and `< D.k`)
for every node `t : Fin D.k`. -/
theorem bfsDist_eq_tree_dist {D : TreeDecomp}
    (he : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2)
    (hT : D.tree.IsTree) (r : Fin D.k) {dist : List ℕ}
    (hbfs : BfsDist D.k (adjOf (doubleEdgeList D.treeEdges)) r.1 dist) :
    dist.length = D.k ∧ ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t ∧ D.tree.dist r t < D.k := by
  refine ⟨hbfs.1, fun t => ?_⟩
  rcases hbfs.2 t.1 t.2 with ⟨_, hno⟩ | ⟨hlt, hpath, hmin⟩
  · exfalso
    obtain ⟨w⟩ := hT.connected r t
    exact hno w.length ((bfsPath_iff_exists_walk he r t w.length).mpr ⟨w, rfl⟩)
  · obtain ⟨w, hw⟩ := (bfsPath_iff_exists_walk he r t (dist.getD t.1 0)).mp hpath
    have hge : D.tree.dist r t ≤ dist.getD t.1 0 := by
      rw [← hw]; exact SimpleGraph.dist_le w
    obtain ⟨w₀, hw₀⟩ := (hT.connected r t).exists_walk_length_eq_dist
    have hle : dist.getD t.1 0 ≤ D.tree.dist r t := by
      by_contra hlt'
      exact hmin (D.tree.dist r t) (by wr_omega)
        ((bfsPath_iff_exists_walk he r t (D.tree.dist r t)).mpr ⟨w₀, hw₀⟩)
    exact ⟨by wr_omega, by wr_omega⟩

/-! ## Step 1b: Computing the parent array (`findParents`) -/

/-- One edge update of the parent array. -/
def parentStep (dist par : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  if dist.getD e.1 0 < dist.getD e.2 0 then par.set e.2 e.1 else par.set e.1 e.2

/-- Pure specification of `findParents`: folds `parentStep` over the tree edges. -/
def computeParents (TE : List (ℕ × ℕ)) (dist par₀ : List ℕ) : List ℕ :=
  TE.foldl (parentStep dist) par₀

@[simp] lemma length_parentStep (dist par : List ℕ) (e : ℕ × ℕ) :
    (parentStep dist par e).length = par.length := by
  unfold parentStep; split_ifs <;> simp

@[simp] lemma length_computeParents (TE : List (ℕ × ℕ)) (dist par₀ : List ℕ) :
    (computeParents TE dist par₀).length = par₀.length := by
  induction TE generalizing par₀ with
  | nil => rfl
  | cons e rest ih =>
    unfold computeParents
    rw [List.foldl_cons]
    exact (ih (parentStep dist par₀ e)).trans (length_parentStep dist par₀ e)

/-- Parent-array correctness predicate for a tree decomposition `D` rooted at `r`. -/
def IsParentArray (D : TreeDecomp) (r : Fin D.k) (par : List ℕ) : Prop :=
  par.length = D.k ∧
  ∀ t : Fin D.k, t ≠ r →
    ∃ hp : par.getD t.1 0 < D.k,
      D.tree.Adj ⟨par.getD t.1 0, hp⟩ t ∧
      D.tree.dist r ⟨par.getD t.1 0, hp⟩ + 1 = D.tree.dist r t

/-- Every non-root node in a tree has a unique parent (adjacent node with smaller distance to `r`). -/
lemma exists_unique_parent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r t : V) (hne : t ≠ r) :
    ∃! p : V, T.Adj p t ∧ T.dist r p < T.dist r t := by
  -- Use the penultimate vertex of `treePath hT r t` (i.e., first step of `(treePath hT r t).reverse`).
  have hrev_isPath : (treePath hT r t).reverse.IsPath := (treePath_isPath hT r t).reverse
  have hrev_eq : (treePath hT r t).reverse = treePath hT t r := treePath_unique hT hrev_isPath
  cases hp : treePath hT t r with
  | nil => exact absurd rfl hne
  | @cons _ p _ hadj q =>
    have hp_mem : p ∈ (treePath hT r t).support := by
      have : p ∈ (treePath hT t r).support := by rw [hp]; simp
      rw [← hrev_eq, SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
      exact this
    have hdist_add := dist_add_dist_of_mem_treePath hT hp_mem
    have hpt1 : T.dist p t = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
    have hlt : T.dist r p < T.dist r t := by wr_omega
    refine ⟨p, ⟨hadj.symm, hlt⟩, ?_⟩
    rintro p' ⟨hadj', hlt'⟩
    have hstep := hT.dist_eq_dist_add_one_of_adj r hadj'
    have hd' : T.dist r p' + 1 = T.dist r t := by wr_omega
    have hp'_mem : p' ∈ (treePath hT r t).support := parent_mem_treePath hT hadj' hd'
    have hp'_on : p' ∈ (treePath hT r p).support ∨ p' ∈ (treePath hT p t).support := by
      classical
      rw [← treePath_split hT hp_mem, SimpleGraph.Walk.mem_support_append_iff] at hp'_mem
      exact hp'_mem
    rcases hp'_on with h1 | h2
    · exact eq_of_mem_treePath_of_dist_ge hT h1 (by wr_omega)
    · have hpt_eq : treePath hT p t = .cons hadj.symm .nil :=
        (treePath_unique hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by simp; exact hadj.ne.symm))).symm
      rw [hpt_eq] at h2
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · rfl
      · wr_omega

private lemma computeParents_getD_of_unique {TE : List (ℕ × ℕ)} {dist par₀ : List ℕ}
    {t p : ℕ} (ht : t < par₀.length)
    (hex : ∃ e ∈ TE, (e.1 = p ∧ e.2 = t ∧ dist.getD e.1 0 < dist.getD e.2 0) ∨
                     (e.2 = p ∧ e.1 = t ∧ dist.getD e.2 0 < dist.getD e.1 0))
    (huniq : ∀ e ∈ TE,
      (e.2 = t ∧ dist.getD e.1 0 < dist.getD e.2 0 → e.1 = p) ∧
      (e.1 = t ∧ ¬ dist.getD e.1 0 < dist.getD e.2 0 → e.2 = p)) :
    (computeParents TE dist par₀).getD t 0 = p := by
  induction TE generalizing par₀ with
  | nil => rcases hex with ⟨_, h, _⟩; simp at h
  | cons e rest ih =>
    simp only [computeParents, List.foldl_cons]
    have ht' : t < (parentStep dist par₀ e).length := by simp [ht]
    have huniq_rest : ∀ e' ∈ rest,
        (e'.2 = t ∧ dist.getD e'.1 0 < dist.getD e'.2 0 → e'.1 = p) ∧
        (e'.1 = t ∧ ¬ dist.getD e'.1 0 < dist.getD e'.2 0 → e'.2 = p) :=
      fun e' he' => huniq e' (List.mem_cons_of_mem e he')
    by_cases hrest : ∃ e' ∈ rest,
        (e'.1 = p ∧ e'.2 = t ∧ dist.getD e'.1 0 < dist.getD e'.2 0) ∨
        (e'.2 = p ∧ e'.1 = t ∧ dist.getD e'.2 0 < dist.getD e'.1 0)
    · exact ih ht' hrest huniq_rest
    · -- `e` itself sets `par[t] := p`, and `rest` never changes index `t` to anything other than `p`.
      have he_set : (parentStep dist par₀ e).getD t 0 = p := by
        rcases hex with ⟨e', he', hc⟩
        rcases List.mem_cons.mp he' with heq | hmem
        · subst heq
          unfold parentStep
          rcases hc with ⟨h1, h2, hlt⟩ | ⟨h1, h2, hlt⟩
          · rw [ite_pos' hlt, h1, h2, getD_set_self ht]
          · rw [ite_neg' (by wr_omega : ¬ dist.getD e'.1 0 < dist.getD e'.2 0), h1, h2, getD_set_self ht]
        · exact absurd ⟨e', hmem, hc⟩ hrest
      have hkeep : ∀ (l : List (ℕ × ℕ)) (par : List ℕ),
          par.length = par₀.length → par.getD t 0 = p →
          (∀ e' ∈ l,
            (e'.2 = t ∧ dist.getD e'.1 0 < dist.getD e'.2 0 → e'.1 = p) ∧
            (e'.1 = t ∧ ¬ dist.getD e'.1 0 < dist.getD e'.2 0 → e'.2 = p)) →
          (computeParents l dist par).getD t 0 = p := by
        intro l
        induction l with
        | nil => intro par _ hp _; exact hp
        | cons e' l' ihl =>
          intro par hlen hp hu
          simp only [computeParents, List.foldl_cons]
          apply ihl _ (by simp [hlen]) _ (fun x hx => hu x (List.mem_cons_of_mem e' hx))
          unfold parentStep
          split_ifs with hlt
          · by_cases hEq : e'.2 = t
            · rw [hEq, getD_set_self (by wr_omega)]
              exact (hu e' (List.mem_cons_self ..)).1 ⟨hEq, hlt⟩
            · rw [getD_set_ne (Ne.symm hEq)]; exact hp
          · by_cases hEq : e'.1 = t
            · rw [hEq, getD_set_self (by wr_omega)]
              exact (hu e' (List.mem_cons_self ..)).2 ⟨hEq, hlt⟩
            · rw [getD_set_ne (Ne.symm hEq)]; exact hp
      exact hkeep rest (parentStep dist par₀ e) (length_parentStep dist par₀ e) he_set huniq_rest

/-- `computeParents` produces a valid `IsParentArray` for any tree decomposition rooted at `r`. -/
theorem computeParents_isParent {D : TreeDecomp}
    (he : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2)
    (hT : D.tree.IsTree) (r : Fin D.k) {dist par₀ : List ℕ}
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t)
    (hpar₀ : par₀.length = D.k) :
    IsParentArray D r (computeParents D.treeEdges dist par₀) := by
  refine ⟨by rw [length_computeParents, hpar₀], fun t hne => ?_⟩
  obtain ⟨p, ⟨hadj, hlt⟩, huniq_p⟩ := exists_unique_parent hT r t hne
  have hstep := hT.dist_eq_dist_add_one_of_adj r hadj
  have hdist_eq : D.tree.dist r p + 1 = D.tree.dist r t := by wr_omega
  have hget : (computeParents D.treeEdges dist par₀).getD t.1 0 = p.1 := by
    apply computeParents_getD_of_unique (by wr_omega : t.1 < par₀.length)
    · rcases hadj with ⟨_, e, he', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine ⟨e, he', Or.inl ⟨h1, h2, ?_⟩⟩
        rw [h1, h2, hdist p, hdist t]; exact hlt
      · refine ⟨e, he', Or.inr ⟨h2, h1, ?_⟩⟩
        rw [h1, h2, hdist p, hdist t]; exact hlt
    · intro e he'
      obtain ⟨h1, h2, hne_e⟩ := he e he'
      have hadj_e : D.tree.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ :=
        ⟨fun hEq => hne_e (congrArg Fin.val hEq), e, he', Or.inl ⟨rfl, rfl⟩⟩
      have hd_ne := hT.dist_ne_of_adj r hadj_e
      constructor
      · rintro ⟨he2, hlt_e⟩
        have ht_eq : (⟨e.2, h2⟩ : Fin D.k) = t := Fin.ext he2
        have hlt' : D.tree.dist r ⟨e.1, h1⟩ < D.tree.dist r t := by
          rw [← hdist ⟨e.1, h1⟩, ← ht_eq, ← hdist ⟨e.2, h2⟩]; exact hlt_e
        rw [ht_eq] at hadj_e
        exact congrArg Fin.val (huniq_p ⟨e.1, h1⟩ ⟨hadj_e, hlt'⟩)
      · rintro ⟨he1, hge_e⟩
        have ht_eq : (⟨e.1, h1⟩ : Fin D.k) = t := Fin.ext he1
        have hge' : ¬ D.tree.dist r t < D.tree.dist r ⟨e.2, h2⟩ := by
          rw [← ht_eq, ← hdist ⟨e.1, h1⟩, ← hdist ⟨e.2, h2⟩]; exact hge_e
        rw [ht_eq] at hadj_e hd_ne
        have hlt_e : D.tree.dist r ⟨e.2, h2⟩ < D.tree.dist r t := by wr_omega
        exact congrArg Fin.val (huniq_p ⟨e.2, h2⟩ ⟨hadj_e.symm, hlt_e⟩)
  refine ⟨by rw [hget]; exact p.2, ?_, ?_⟩
  · have hEq : (⟨(computeParents D.treeEdges dist par₀).getD t.1 0, by rw [hget]; exact p.2⟩ : Fin D.k) = p :=
      Fin.ext hget
    rw [hEq]; exact hadj
  · have hEq : (⟨(computeParents D.treeEdges dist par₀).getD t.1 0, by rw [hget]; exact p.2⟩ : Fin D.k) = p :=
      Fin.ext hget
    rw [hEq]; exact hdist_eq

/-- Compute `parent` array from tree edges `te` and BFS distances `dist`. -/
wram_def findParents (te, teLen, dist, parent) {
  si := 0
  for i in 0 .. teLen {
    s := mem[te + si]
    t := mem[te + si + 1]
    if mem[dist + s] < mem[dist + t] {
      mem[parent + t] := s
    } else {
      mem[parent + s] := t
    }
    si := si + 2
  }
  return 0
}

def findParentsSpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ) × List ℕ × List ℕ) where
  pre := fun (k, TE, dist, par₀) args => ⨆ (te : ℕ) (dp : ℕ) (pp : ℕ),
    ⌜args = [te, TE.length, dp, pp] ∧ dist.length = k ∧ par₀.length = k ∧
      (∀ e ∈ TE, e.1 < k ∧ e.2 < k) ∧ 2 * TE.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list te (edgeCells TE) * Assn.list dp dist * Assn.list pp par₀
  post := fun (_, TE, dist, par₀) args v => ⨆ (te : ℕ) (dp : ℕ) (pp : ℕ),
    ⌜args = [te, TE.length, dp, pp] ∧ v = 0⌝ *
      Assn.list te (edgeCells TE) * Assn.list dp dist *
      Assn.list pp (computeParents TE dist par₀)

theorem findParents_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some findParents) :
    Meets w p f ((findParentsSpec w).withCost fun x _ => 65 * x.2.1.length + 25) := by
  sep_enter ⟨k, TE, dist, par₀⟩ with hd hpar hTE hfit hw2
  have hl := length_edgeCells TE
  sep_run
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[te, TE.length, dp, pp, 2 * i, i, st.1, st.2], i ≤ TE.length,
     55 * (TE.length - i) + 5,
     [Assn.list te (edgeCells TE), Assn.list dp dist,
      Assn.list pp (computeParents (TE.take i) dist par₀)]⟩) with ⟨sv, tv⟩
  · have h1 : (edgeCells TE)[2 * i]'(by wr_omega) = TE[i].1 := by
      have := (edgeCells_getD (E := TE) hhi).1
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hhi] at this
      simpa [show i + i = 2 * i by wr_omega] using this
    have h2 : (edgeCells TE)[2 * i + 1]'(by wr_omega) = TE[i].2 := by
      have := (edgeCells_getD (E := TE) hhi).2
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hhi] at this
      simpa [show i + i = 2 * i by wr_omega] using this
    have hbounds := hTE TE[i] (List.getElem_mem hhi)
    have hcl := length_computeParents (TE.take i) dist par₀
    have htake : computeParents (TE.take (i + 1)) dist par₀ =
        parentStep dist (computeParents (TE.take i) dist par₀) TE[i] := by
      unfold computeParents
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    sep_words
    sep_run
    · rw [htake, hs, ht, h1, h2]
      unfold parentStep
      rw [ite_pos' (by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
        simpa [hs, ht, h1, h2] using hcond)]
    · rw [htake, hs, ht, h1, h2]
      unfold parentStep
      rw [ite_neg' (by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
        simpa [hs, ht, h1, h2] using hcond)]
  · sep_run

/-! ## Step 2: Computing highest bags (`findHighestBag`, `findHighest`) -/

/-- Update `high[v]` with bag `t` (at distance `dt`) if `v` has not been seen (`high[v] = k`) or
`dt < dist[high[v]]`. -/
def highestStep (k t dt : ℕ) (dist high : List ℕ) (v : ℕ) : List ℕ :=
  let cur := high.getD v 0
  if cur = k then high.set v t
  else if dt < dist.getD cur 0 then high.set v t
  else high

def highestScanBag (k t dt : ℕ) (dist high : List ℕ) (vs : List ℕ) : List ℕ :=
  vs.foldl (highestStep k t dt dist) high

def computeHighestUpTo (k m : ℕ) (bags : ℕ → List ℕ) (dist high₀ : List ℕ) : List ℕ :=
  (List.range m).foldl (fun h t => highestScanBag k t (dist.getD t 0) dist h (bags t)) high₀

def computeHighest (k : ℕ) (bags : ℕ → List ℕ) (dist high₀ : List ℕ) : List ℕ :=
  computeHighestUpTo k k bags dist high₀

@[simp] lemma length_highestStep (k t dt : ℕ) (dist high : List ℕ) (v : ℕ) :
    (highestStep k t dt dist high v).length = high.length := by
  unfold highestStep; dsimp only; split_ifs <;> simp

@[simp] lemma length_highestScanBag (k t dt : ℕ) (dist high : List ℕ) (vs : List ℕ) :
    (highestScanBag k t dt dist high vs).length = high.length := by
  induction vs generalizing high with
  | nil => rfl
  | cons v vs ih =>
    unfold highestScanBag
    rw [List.foldl_cons]
    exact (ih (highestStep k t dt dist high v)).trans (length_highestStep ..)

@[simp] lemma length_computeHighestUpTo (k m : ℕ) (bags : ℕ → List ℕ) (dist high₀ : List ℕ) :
    (computeHighestUpTo k m bags dist high₀).length = high₀.length := by
  unfold computeHighestUpTo
  suffices ∀ (l : List ℕ) (h : List ℕ),
      (l.foldl (fun h t => highestScanBag k t (dist.getD t 0) dist h (bags t)) h).length =
        h.length from this _ _
  intro l
  induction l with
  | nil => intro _; rfl
  | cons t l ih =>
    intro h
    rw [List.foldl_cons]
    exact (ih _).trans (length_highestScanBag ..)

/-- Invariant after scanning `vs` for bag `t` (given prior invariant on bags `< t`). -/
def HighestInv (n k : ℕ) (bags : ℕ → List ℕ) (dist : List ℕ) (t : ℕ) (high : List ℕ) : Prop :=
  high.length = n ∧
  ∀ v < n,
    (high.getD v 0 = k ∧ ∀ s < t, v ∉ bags s) ∨
    (high.getD v 0 < t ∧ v ∈ bags (high.getD v 0) ∧
      ∀ s < t, v ∈ bags s → dist.getD (high.getD v 0) 0 ≤ dist.getD s 0)

lemma highestInv_init (n k : ℕ) (bags : ℕ → List ℕ) (dist : List ℕ) :
    HighestInv n k bags dist 0 (List.replicate n k) := by
  refine ⟨by simp, fun v hv => Or.inl ⟨?_, fun s hs => by wr_omega⟩⟩
  rw [List.getD_eq_getElem _ _ (by simp; exact hv), List.getElem_replicate]

private lemma highestScanBag_preserves {n k t : ℕ} {bags : ℕ → List ℕ} {dist high : List ℕ}
    (ht : t < k) (hinv : HighestInv n k bags dist t high)
    (vs : List ℕ) (hvs_sub : ∀ v ∈ vs, v ∈ bags t) (hvs_lt : ∀ v ∈ vs, v < n) :
    let h' := highestScanBag k t (dist.getD t 0) dist high vs
    h'.length = n ∧
    ∀ v < n,
      (h'.getD v 0 = k ∧ (∀ s < t, v ∉ bags s) ∧ v ∉ vs) ∨
      (h'.getD v 0 ≤ t ∧
        (h'.getD v 0 < t → v ∈ bags (h'.getD v 0)) ∧
        (h'.getD v 0 = t → v ∈ vs) ∧
        (∀ s < t, v ∈ bags s → dist.getD (h'.getD v 0) 0 ≤ dist.getD s 0) ∧
        (v ∈ vs → dist.getD (h'.getD v 0) 0 ≤ dist.getD t 0)) := by
  induction vs using List.reverseRecOn with
  | nil =>
    refine ⟨hinv.1, fun v hv => ?_⟩
    rcases hinv.2 v hv with ⟨hk, hnot⟩ | ⟨hlt, hmem, hmin⟩
    · exact Or.inl ⟨hk, hnot, by simp⟩
    · exact Or.inr ⟨Nat.le_of_lt hlt, fun _ => hmem, fun heq => absurd heq (Nat.ne_of_lt hlt),
        hmin, fun h => by simp at h⟩
  | append_singleton vs x ih =>
    have hvs' : ∀ v ∈ vs, v ∈ bags t := fun v hv => hvs_sub v (by simp [hv])
    have hlt' : ∀ v ∈ vs, v < n := fun v hv => hvs_lt v (by simp [hv])
    have hx_lt : x < n := hvs_lt x (by simp)
    obtain ⟨hlen, hih⟩ := ih hvs' hlt'
    wr_set h₁ := highestScanBag k t (dist.getD t 0) dist high vs
    have hstep_eq : highestScanBag k t (dist.getD t 0) dist high (vs ++ [x]) =
        highestStep k t (dist.getD t 0) dist h₁ x := by
      simp [highestScanBag, h₁]
    rw [hstep_eq]
    refine ⟨by simp [hlen], fun v hv => ?_⟩
    by_cases hvx : v = x
    · subst hvx
      right
      unfold highestStep
      rcases hih v hv with ⟨hk, hnot, hnotvs⟩ | ⟨hle, hltb, heqvs, hmin, hminvs⟩
      · rw [ite_pos' hk, getD_set_self (by wr_omega)]
        refine ⟨le_rfl, fun h => by wr_omega, fun _ => by simp,
          fun s hs hms => absurd hms (hnot s hs), fun _ => le_rfl⟩
      · have hne : h₁.getD v 0 ≠ k := by wr_omega
        rw [ite_neg' hne]
        split_ifs with hltdt
        · rw [getD_set_self (by wr_omega)]
          refine ⟨le_rfl, fun h => by wr_omega, fun _ => by simp,
            fun s hs hms => le_trans (le_of_lt hltdt) (hmin s hs hms), fun _ => le_rfl⟩
        · refine ⟨hle, hltb, fun heq => by simp [heqvs heq], hmin, fun _ => by wr_omega⟩
    · have hkeep : (highestStep k t (dist.getD t 0) dist h₁ x).getD v 0 = h₁.getD v 0 := by
        unfold highestStep; dsimp only
        split_ifs
        · exact getD_set_ne hvx
        · exact getD_set_ne hvx
        · rfl
      rw [hkeep]
      rcases hih v hv with ⟨hk, hnot, hnotvs⟩ | ⟨hle, hltb, heqvs, hmin, hminvs⟩
      · exact Or.inl ⟨hk, hnot, by simp [hvx, hnotvs]⟩
      · exact Or.inr ⟨hle, hltb, fun heq => by simp [heqvs heq], hmin,
          fun hm => by simp [hvx] at hm; exact hminvs hm⟩

lemma computeHighestUpTo_succ (k i : ℕ) (bags : ℕ → List ℕ) (dist high₀ : List ℕ) :
    computeHighestUpTo k (i + 1) bags dist high₀ =
      highestScanBag k i (dist.getD i 0) dist
        (computeHighestUpTo k i bags dist high₀) (bags i) := by
  unfold computeHighestUpTo
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma computeHighest_inv {n k : ℕ} {bags : ℕ → List ℕ} {dist : List ℕ}
    (hbags : ∀ t < k, ∀ v ∈ bags t, v < n) {i : ℕ} (hi : i ≤ k) :
    HighestInv n k bags dist i (computeHighestUpTo k i bags dist (List.replicate n k)) := by
  induction i with
  | zero => exact highestInv_init n k bags dist
  | succ i ih =>
    have hprev := ih (by wr_omega)
    rw [computeHighestUpTo_succ]
    have hres := highestScanBag_preserves (ht := by wr_omega) hprev (bags i)
      (fun _ hv => hv) (hbags i (by wr_omega))
    refine ⟨hres.1, fun v hv => ?_⟩
    rcases hres.2 v hv with ⟨hk, hnot, hnoti⟩ | ⟨hle, hltb, heqi, hmin, hmini⟩
    · left
      refine ⟨hk, fun s hs => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
      · exact hnot s hs'
      · exact hnoti
    · right
      refine ⟨by wr_omega, ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le hle with hlt' | heq'
        · exact hltb hlt'
        · rw [heq']; exact heqi heq'
      · intro s hs hms
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
        · exact hmin s hs' hms
        · exact hmini hms

/-- **Highest-bag correctness**: after scanning all `D.k` bags, `computeHighest` yields
`(highestBag hD r v hv).1` for every vertex `v < G.n`. -/
theorem computeHighest_eq_highestBag {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) (r : Fin D.k) {dist : List ℕ}
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t) :
    let H := computeHighest D.k (bagFun D) dist (List.replicate G.n D.k)
    H.length = G.n ∧ ∀ v (hv : v < G.n), H.getD v 0 = (highestBag hD r v hv).1 := by
  have hbags : ∀ t < D.k, ∀ v ∈ bagFun D t, v < G.n := fun t ht v hv =>
    hD.2.2.2.2.1 ⟨t, ht⟩ v ((mem_bag_iff_mem_bagFun D t v).mpr hv)
  have hinv := computeHighest_inv (k := D.k) (dist := dist) hbags le_rfl
  refine ⟨hinv.1, fun v hv => ?_⟩
  rcases hinv.2 v hv with ⟨_, hnot⟩ | ⟨hlt, hmem, hmin⟩
  · exfalso
    obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 v hv
    exact hnot t.1 t.2 ((mem_bag_iff_mem_bagFun D t.1 v).mp ht)
  · have hEq : (⟨(computeHighest D.k (bagFun D) dist (List.replicate G.n D.k)).getD v 0, hlt⟩ : Fin D.k) =
        highestBag hD r v hv := by
      rw [highestBag_eq_iff]
      refine ⟨(mem_bag_iff_mem_bagFun D _ v).mpr hmem, fun s hs => ?_⟩
      have := hmin s.1 s.2 ((mem_bag_iff_mem_bagFun D s.1 v).mp hs)
      rwa [hdist ⟨_, hlt⟩, hdist s] at this
    exact congrArg Fin.val hEq

/-- Inner loop of `findHighest`: scans `bagVerts[lo .. hi)` for bag `t` at distance `dt`. -/
wram_def findHighestBag (t, dt, lo, hi, bagVerts, dist, highest, k) {
  p := lo
  while p < hi {
    v := mem[bagVerts + p]
    cur := mem[highest + v]
    if cur == k {
      mem[highest + v] := t
    } else {
      if dt < mem[dist + cur] {
        mem[highest + v] := t
      }
    }
    p := p + 1
  }
  return 0
}

def findHighestBagSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (k, t, dt, lo, hi, bv, dist, high) args => ⨆ (bvp : ℕ) (dp : ℕ) (hp : ℕ),
    ⌜args = [t, dt, lo, hi, bvp, dp, hp, k] ∧ t < k ∧ lo ≤ hi ∧ hi ≤ bv.length ∧
      dist.length = k ∧ (∀ x ∈ (bv.drop lo).take (hi - lo), x < high.length) ∧
      (∀ x ∈ high, x ≤ k) ∧ 1 < 2 ^ w⌝ *
      Assn.list bvp bv * Assn.list dp dist * Assn.list hp high
  post := fun (k, t, dt, lo, hi, bv, dist, high) args v => ⨆ (bvp : ℕ) (dp : ℕ) (hp : ℕ),
    ⌜args = [t, dt, lo, hi, bvp, dp, hp, k] ∧ v = 0⌝ *
      Assn.list bvp bv * Assn.list dp dist *
      Assn.list hp (highestScanBag k t dt dist high ((bv.drop lo).take (hi - lo)))

private lemma highestStep_le {k t dt : ℕ} {dist high : List ℕ} {v : ℕ}
    (ht : t < k) (hh : ∀ x ∈ high, x ≤ k) :
    ∀ x ∈ highestStep k t dt dist high v, x ≤ k := by
  intro x hx
  unfold highestStep at hx
  dsimp only at hx
  split_ifs at hx
  · rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    rw [List.getElem_set]
    split_ifs
    · wr_omega
    · exact hh _ (List.getElem_mem (by simpa using hj))
  · rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    rw [List.getElem_set]
    split_ifs
    · wr_omega
    · exact hh _ (List.getElem_mem (by simpa using hj))
  · exact hh x hx

private lemma highestScanBag_le {k t dt : ℕ} {dist high : List ℕ} {vs : List ℕ}
    (ht : t < k) (hh : ∀ x ∈ high, x ≤ k) :
    ∀ x ∈ highestScanBag k t dt dist high vs, x ≤ k := by
  induction vs generalizing high with
  | nil => exact hh
  | cons v vs ih => exact ih (highestStep_le ht hh)

theorem findHighestBag_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some findHighestBag) :
    Meets w p f ((findHighestBagSpec w).withCost fun x _ => 65 * (x.2.2.2.2.1 - x.2.2.2.1) + 30) := by
  sep_enter ⟨k, t, dt, lo, hi, bv, dist, high⟩ with htk hlohi hhibv hdist hsub hle hw1
  sep_run
  sep_while (fun (st : ℕ × ℕ × ℕ) =>
    (⟨[t, dt, lo, hi, bvp, dp, hp_1, k, st.1, st.2.1, st.2.2],
      lo ≤ st.1 ∧ st.1 ≤ hi,
      60 * (hi - st.1) + 10,
      [Assn.list bvp bv, Assn.list dp dist,
       Assn.list hp_1 (highestScanBag k t dt dist high ((bv.drop lo).take (st.1 - lo)))]⟩ : SInv))
    (fun st => hi - st.1) from (lo, 0, 0) with ⟨idx, vv, cur⟩
  · have hidx_lt : idx < bv.length := by wr_omega
    have hmem_slice : bv[idx]'hidx_lt ∈ (bv.drop lo).take (hi - lo) := by
      rw [List.mem_iff_getElem]
      refine ⟨idx - lo, by simp; wr_omega, ?_⟩
      simp [List.getElem_drop, show lo + (idx - lo) = idx by wr_omega]
    have hv_lt : bv[idx]'hidx_lt < high.length := hsub _ hmem_slice
    wr_set curH := highestScanBag k t dt dist high ((bv.drop lo).take (idx - lo))
    have hcurH_len : curH.length = high.length := length_highestScanBag ..
    have hcurH_le : ∀ x ∈ curH, x ≤ k := highestScanBag_le htk hle
    have hcur_le_k : curH[bv[idx]'hidx_lt]'(by wr_omega) ≤ k := hcurH_le _ (List.getElem_mem _)
    have htake_succ : (bv.drop lo).take (idx + 1 - lo) =
        (bv.drop lo).take (idx - lo) ++ [bv[idx]'hidx_lt] := by
      have heq : idx + 1 - lo = (idx - lo) + 1 := by wr_omega
      rw [heq, List.take_add_one, List.getElem?_eq_getElem (by simp; wr_omega)]
      simp [List.getElem_drop, show lo + (idx - lo) = idx by wr_omega]
    have hscan_succ : highestScanBag k t dt dist high ((bv.drop lo).take (idx + 1 - lo)) =
        highestStep k t dt dist curH (bv[idx]'hidx_lt) := by
      unfold highestScanBag
      rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    sep_words
    sep_run
    · rw [hscan_succ]; unfold highestStep; dsimp only
      rw [List.getD_eq_getElem _ _ (by wr_omega), ite_pos' (by simpa [hcur_1] using hcond_1)]
    · rw [hscan_succ]; unfold highestStep; dsimp only
      rw [List.getD_eq_getElem _ _ (by wr_omega), ite_neg' (by simpa [hcur_1] using hcond_1),
          List.getD_eq_getElem _ _ (by wr_omega), ite_pos' (by simpa [hcur_1] using hcond_2)]
    · rw [hscan_succ]; unfold highestStep; dsimp only
      rw [List.getD_eq_getElem _ _ (by wr_omega), ite_neg' (by simpa [hcur_1] using hcond_1),
          List.getD_eq_getElem _ _ (by wr_omega), ite_neg' (by simpa [hcur_1] using hcond_2)]
  · have hidx_eq : idx = hi := by wr_omega
    subst hidx_eq
    sep_run
  · simp [highestScanBag]

/-- Scan all `k` bags in CSR arrays `(bagOff, bagVerts)` to compute `highest[0..n-1]`. -/
wram_def findHighest (scanP : ℕ) (k, bagOff, bagVerts, dist, highest) {
  for t in 0 .. k {
    dt := mem[dist + t]
    lo := mem[bagOff + t]
    hi := mem[bagOff + t + 1]
    x := scanP(t, dt, lo, hi, bagVerts, dist, highest, k)
  }
  return 0
}

def findHighestSpec (w : ℕ) : Spec (ℕ × ℕ × (ℕ → List ℕ) × List ℕ) where
  pre := fun (n, k, bags, dist) args => ⨆ (bo : ℕ) (bv : ℕ) (dp : ℕ) (hp : ℕ),
    ⌜args = [k, bo, bv, dp, hp] ∧ dist.length = k ∧
      (∀ t < k, ∀ v ∈ bags t, v < n) ∧ 1 < 2 ^ w⌝ *
      Assn.adj bo bv k bags * Assn.list dp dist * Assn.list hp (List.replicate n k)
  post := fun (n, k, bags, dist) args v => ⨆ (bo : ℕ) (bv : ℕ) (dp : ℕ) (hp : ℕ),
    ⌜args = [k, bo, bv, dp, hp] ∧ v = 0⌝ *
      Assn.adj bo bv k bags * Assn.list dp dist *
      Assn.list hp (computeHighest k bags dist (List.replicate n k))

lemma targets_slice_eq {k t : ℕ} {bags : ℕ → List ℕ} (ht : t < k) :
    ((targets k bags).drop (start bags t)).take (start bags (t + 1) - start bags t) = bags t := by
  have hlen : start bags (t + 1) - start bags t = (bags t).length := by
    rw [start_succ]; wr_omega
  rw [hlen]
  have hlt : start bags t + (bags t).length ≤ (targets k bags).length := by
    rw [length_targets, ← start_succ]
    exact start_mono bags (by wr_omega)
  refine List.ext_getElem (by simp; wr_omega) fun r hr _ => ?_
  simp only [List.length_take, List.length_drop] at hr
  have hr' : r < (bags t).length := by wr_omega
  rw [List.getElem_take, List.getElem_drop]
  have hget := targets_getD (n := k) (G := bags) ht hr'
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hr'] at hget
  exact hget

private lemma computeHighestUpTo_le {n k : ℕ} {bags : ℕ → List ℕ} {dist : List ℕ}
    {i : ℕ} (hi : i ≤ k) :
    ∀ x ∈ computeHighestUpTo k i bags dist (List.replicate n k), x ≤ k := by
  induction i with
  | zero =>
    intro x hx
    simp [computeHighestUpTo] at hx
    exact le_of_eq hx.2
  | succ i ih =>
    rw [computeHighestUpTo_succ]
    exact highestScanBag_le (by wr_omega) (ih (by wr_omega))

theorem findHighest_meets {w : ℕ} {p : Program} {f scanP : ℕ}
    (hp : p.procs[f]? = some (findHighest scanP))
    (hscan : Meets w p scanP
      ((findHighestBagSpec w).withCost fun x _ => 65 * (x.2.2.2.2.1 - x.2.2.2.1) + 30)) :
    Meets w p f ((findHighestSpec w).withCost fun x _ =>
      65 * start x.2.2.1 x.2.1 + 75 * x.2.1 + 20) := by
  sep_enter ⟨n, k, bags, dist⟩ with hdist hbags hw1
  sep_apply (adj_eq bo bv k bags).symm
  have ho_len := length_offsets k bags
  have ht_len := length_targets k bags
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[k, bo, bv, dp, hp_1, t, st.1, st.2.1, st.2.2.1, st.2.2.2], t ≤ k,
     65 * (start bags k - start bags t) + 65 * (k - t) + 5,
     [Assn.list bo (offsets k bags), Assn.list bv (targets k bags), Assn.list dp dist,
      Assn.list hp_1 (computeHighestUpTo k t bags dist (List.replicate n k))]⟩) with ⟨dtv, lov, hiv, xv⟩
  · have hlo_eq : (offsets k bags)[t]'(by wr_omega) = start bags t := by
      have := offsets_getD (n := k) bags (show t ≤ k by wr_omega)
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hhi_eq : (offsets k bags)[t + 1]'(by wr_omega) = start bags (t + 1) := by
      have := offsets_getD (n := k) bags (show t + 1 ≤ k by wr_omega)
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hslice := targets_slice_eq (k := k) (bags := bags) hhi
    have hmono1 : start bags t ≤ start bags (t + 1) := start_mono bags (by wr_omega)
    have hmono2 : start bags (t + 1) ≤ start bags k := start_mono bags (by wr_omega)
    have hch_len : (computeHighestUpTo k t bags dist (List.replicate n k)).length = n := by
      simp [length_computeHighestUpTo]
    have hch_le : ∀ x ∈ computeHighestUpTo k t bags dist (List.replicate n k), x ≤ k :=
      computeHighestUpTo_le (by wr_omega)
    have hstep_ch := computeHighestUpTo_succ k t bags dist (List.replicate n k)
    sep_words
    sep_step
    sep_step
    sep_step
    rw [hlo_eq] at hlo_1
    rw [hhi_eq] at hhi_1
    sep_step from (k, t, dist[t], start bags t, start bags (t + 1), targets k bags, dist,
      computeHighestUpTo k t bags dist (List.replicate n k))
    · rw [hslice]; intro v hv; simp [length_computeHighestUpTo]; exact hbags t hhi v hv
  · sep_run
    rw [← adj_eq]
    sep_entail

/-! ## Step 2b: Locating a clique (`locateClique`) -/

/-- Locate a clique `clq[0..len-1]` in a rooted tree decomposition: returns `root` if `len = 0`,
and otherwise the deepest of its vertices' highest bags (Lemma 11.2). -/
wram_def locateClique (highest, dist, root, clq, len) {
  if len == 0 {
    return root
  }
  v := mem[clq]
  best := mem[highest + v]
  bestD := mem[dist + best]
  i := 1
  while i < len {
    v := mem[clq + i]
    h := mem[highest + v]
    dh := mem[dist + h]
    if bestD < dh {
      best := h
      bestD := dh
    }
    i := i + 1
  }
  return best
}

/-! ## Module -/

def bagOwnersSub1Mod : Module String := ⟨[
  ("doubleEdges", fun _ => doubleEdges),
  ("findParents", fun _ => findParents),
  ("findHighestBag", fun _ => findHighestBag),
  ("findHighest", fun idx => findHighest (idx "findHighestBag")),
  ("locateClique", fun _ => locateClique)
]⟩

end MinorDecomp
