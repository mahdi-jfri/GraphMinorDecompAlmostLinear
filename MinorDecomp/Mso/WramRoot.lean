module

public import MinorDecomp.Mso.TreeDecompEncode
public import WordRAM.Std.Bfs
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time rooting of a tree decomposition on the word RAM

This file implements and verifies `rootTree`, which takes the undirected edge list of a tree
decomposition `D` on `D.k` bags (`D.IsTreeDecomposition G`) and computes in `O(D.k + 1)` steps:

1. `depth[0 .. D.k - 1]`: distance of each bag from bag `0` (using `WordRAM.Std.adjBuild` and
   `WordRAM.Std.bfs`).
2. `par[0 .. D.k - 1]`: parent of each non-root bag (`par[0] = 0`), by a single scan over
   `D.treeEdges` (`computeParents`).
3. `order[0 .. D.k - 1]`: a duplicate-free permutation of `0 .. D.k - 1` sorted by nondecreasing
   `depth` (bucket-sorted via `WordRAM.Std.adjBuild` on `(depth[t], t)`), so every non-root bag
   appears strictly after its parent.

We prove (`treeRooting_of_bfsDist` and `order_spec_of_depthPairs`) that `depth` and `par` form a
valid `TreeRooting D` and that `order` satisfies the parent-before-child property required by
`TreeRooting.ancestor_of_first_in_order`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Mso

/-! ## Pure graph-distance and rooting lemmas -/

/-- Replace each undirected edge `(u, v)` by both directed copies `(u, v)` and `(v, u)`. -/
def doubleEdgeList (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.flatMap fun e => [e, (e.2, e.1)]

theorem length_doubleEdgeList (E : List (ℕ × ℕ)) :
    (doubleEdgeList E).length = 2 * E.length := by
  induction E with
  | nil => simp [doubleEdgeList]
  | cons e es ih =>
    simp only [doubleEdgeList, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    wr_omega

theorem mem_doubleEdgeList {E : List (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ doubleEdgeList E ↔ p ∈ E ∨ (p.2, p.1) ∈ E := by
  simp only [doubleEdgeList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, he, rfl | heq⟩
    · exact Or.inl he
    · exact Or.inr (by cases heq; exact he)
  · rintro (h | h)
    · exact ⟨p, h, Or.inl rfl⟩
    · exact ⟨(p.2, p.1), h, Or.inr rfl⟩

theorem mem_adjOf_doubleEdgeList_iff {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {u v : Fin D.k} :
    v.1 ∈ adjOf (doubleEdgeList D.treeEdges) u.1 ↔ D.tree.Adj u v := by
  simp only [adjOf, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_doubleEdgeList,
    TreeDecomp.tree, Joins]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hmem, rfl⟩, rfl⟩
    rcases hmem with h | h
    · have hb := hD.1 _ h
      exact ⟨fun heq => hb.2.2 (congrArg Fin.val heq), (u.1, v.1), h, Or.inl ⟨rfl, rfl⟩⟩
    · have hb := hD.1 _ h
      exact ⟨fun heq => hb.2.2 (congrArg Fin.val heq).symm, (v.1, u.1), h, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨_, ⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(u.1, v.1), ⟨Or.inl hmem, rfl⟩, rfl⟩
    · exact ⟨(u.1, v.1), ⟨Or.inr hmem, rfl⟩, rfl⟩

theorem adjOf_doubleEdgeList_lt {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {u v : ℕ} (hv : v ∈ adjOf (doubleEdgeList D.treeEdges) u) : v < D.k := by
  simp only [adjOf, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_doubleEdgeList] at hv
  obtain ⟨⟨a, b⟩, ⟨h | h, _⟩, rfl⟩ := hv
  · exact (hD.1 _ h).2.1
  · exact (hD.1 _ h).1

/-- Walks in `D.tree` correspond to `WordRAM.Std.Path` in `adjOf (doubleEdgeList D.treeEdges)`. -/
theorem stdPath_iff_walk {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    (s t : Fin D.k) (d : ℕ) :
    WordRAM.Std.Path (adjOf (doubleEdgeList D.treeEdges)) s.1 t.1 d ↔
      ∃ w : D.tree.Walk s t, w.length = d := by
  constructor
  · intro hp
    suffices ∀ {x m : ℕ} (hp : WordRAM.Std.Path (adjOf (doubleEdgeList D.treeEdges)) s.1 x m)
        (hx : x < D.k), ∃ w : D.tree.Walk s ⟨x, hx⟩, w.length = m from this hp t.2
    intro x m hp
    induction hp with
    | refl => intro _; exact ⟨.nil, rfl⟩
    | @step u v k hp' huv ih =>
      intro hv
      have hu : u < D.k := by
        cases hp' with
        | refl => exact s.2
        | step _ hprev => exact adjOf_doubleEdgeList_lt hD hprev
      obtain ⟨w, hw⟩ := ih hu
      have hadj : D.tree.Adj ⟨u, hu⟩ ⟨v, hv⟩ := (mem_adjOf_doubleEdgeList_iff hD).mp huv
      exact ⟨w.concat hadj, by simp [hw]⟩
  · rintro ⟨w, rfl⟩
    have hpath_append : ∀ {a b c k₁ k₂ : ℕ},
        WordRAM.Std.Path (adjOf (doubleEdgeList D.treeEdges)) a b k₁ →
        WordRAM.Std.Path (adjOf (doubleEdgeList D.treeEdges)) b c k₂ →
        WordRAM.Std.Path (adjOf (doubleEdgeList D.treeEdges)) a c (k₁ + k₂) := by
      intro a b c k₁ k₂ h1 h2
      induction h2 with
      | refl => exact h1
      | step _ huv ih => exact WordRAM.Std.Path.step ih huv
    induction w with
    | nil => exact .refl
    | @cons a b c hab w' ih =>
      have h1 : WordRAM.Std.Path (adjOf (doubleEdgeList D.treeEdges)) a.1 b.1 1 :=
        WordRAM.Std.Path.step .refl ((mem_adjOf_doubleEdgeList_iff hD).mpr hab)
      simpa [Nat.add_comm] using hpath_append h1 ih

/-- In a tree, the BFS distance from `0` equals the unique simple path length from `0`. -/
theorem bfsDist_eq_path_length {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {depthList : List ℕ}
    (hB : BfsDist D.k (adjOf (doubleEdgeList D.treeEdges)) 0 depthList)
    (t : Fin D.k) :
    let r : Fin D.k := ⟨0, pos_k_of_isTreeDecomposition hD⟩
    depthList.getD t.1 0 < D.k ∧
    ∃ p : D.tree.Walk r t, p.IsPath ∧ p.length = depthList.getD t.1 0 := by
  intro r
  obtain ⟨p, hp, _⟩ := hD.2.2.1.existsUnique_path r t
  have hpath : WordRAM.Std.Path (adjOf (doubleEdgeList D.treeEdges)) 0 t.1 p.length :=
    (stdPath_iff_walk hD r t p.length).mpr ⟨p, rfl⟩
  rcases hB.2 t.1 t.2 with ⟨_, hno⟩ | ⟨hlt, hdist⟩
  · exact absurd hpath (hno p.length)
  · refine ⟨hlt, p, hp, ?_⟩
    obtain ⟨w, hw⟩ := (stdPath_iff_walk hD r t (depthList.getD t.1 0)).mp hdist.1
    have hle1 : depthList.getD t.1 0 ≤ p.length := by
      by_contra hgt
      exact hdist.2 p.length (by wr_omega) hpath
    have hwp : w.toPath.1 = p := (hD.2.2.1.existsUnique_path r t).unique w.toPath.2 hp
    have hle2 : p.length ≤ depthList.getD t.1 0 := by
      rw [← hwp, ← hw]; exact SimpleGraph.Walk.length_bypass_le_length w
    wr_omega

/-- Along any edge `(u, v)` of a tree, BFS distances from `0` differ by exactly `1`. -/
theorem bfsDist_adj_diff_one {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {depthList : List ℕ}
    (hB : BfsDist D.k (adjOf (doubleEdgeList D.treeEdges)) 0 depthList)
    {u v : Fin D.k} (hadj : D.tree.Adj u v) :
    depthList.getD u.1 0 + 1 = depthList.getD v.1 0 ∨
    depthList.getD v.1 0 + 1 = depthList.getD u.1 0 := by
  wr_set r : Fin D.k := ⟨0, pos_k_of_isTreeDecomposition hD⟩
  obtain ⟨_, pu, hpu, hlu⟩ := bfsDist_eq_path_length hD hB u
  obtain ⟨_, pv, hpv, hlv⟩ := bfsDist_eq_path_length hD hB v
  by_cases hv_in : v ∈ pu.support
  · have htake : pu.takeUntil v hv_in = pv :=
      (hD.2.2.1.existsUnique_path r v).unique (hpu.takeUntil hv_in) hpv
    have hdrop : pu.dropUntil v hv_in = .cons hadj.symm .nil :=
      (hD.2.2.1.existsUnique_path v u).unique (hpu.dropUntil hv_in)
        (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne']))
    have hsplit := SimpleGraph.Walk.take_spec pu hv_in
    have hlen := congrArg SimpleGraph.Walk.length hsplit
    rw [htake, hdrop, SimpleGraph.Walk.length_append] at hlen
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
    right; wr_omega
  · have hcat : (pu.concat hadj).IsPath := by
      simpa using ⟨hpu, hv_in⟩
    have heq : pu.concat hadj = pv :=
      (hD.2.2.1.existsUnique_path r v).unique hcat hpv
    have hlen := congrArg SimpleGraph.Walk.length heq
    rw [SimpleGraph.Walk.length_concat] at hlen
    left; wr_omega

/-- Pure functional version of `computeParents`: scan edges `E` updating `par`. -/
def parentFold (depthList : List ℕ) (E : List (ℕ × ℕ)) (par : List ℕ) : List ℕ :=
  E.foldl (fun p e =>
    if depthList.getD e.1 0 < depthList.getD e.2 0 then p.set e.2 e.1
    else p.set e.1 e.2) par

theorem length_parentFold (depthList : List ℕ) (E : List (ℕ × ℕ)) (par : List ℕ) :
    (parentFold depthList E par).length = par.length := by
  induction E generalizing par with
  | nil => rfl
  | cons e es ih =>
    unfold parentFold at ih ⊢
    simp only [List.foldl_cons]
    rw [ih]; split_ifs <;> simp

/-- For every non-root vertex `t`, there is a unique tree edge joining `t` to a neighbor of depth
`depth t - 1`. -/
theorem parentFold_spec {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {depthList : List ℕ}
    (hB : BfsDist D.k (adjOf (doubleEdgeList D.treeEdges)) 0 depthList) :
    let par := parentFold depthList D.treeEdges (List.replicate D.k 0)
    par.length = D.k ∧
    par.getD 0 0 = 0 ∧
    ∀ t : Fin D.k, t.1 ≠ 0 →
      ∃ ht : par.getD t.1 0 < D.k,
        D.tree.Adj t ⟨par.getD t.1 0, ht⟩ ∧
        depthList.getD t.1 0 = depthList.getD (par.getD t.1 0) 0 + 1 := by
  wr_set r : Fin D.k := ⟨0, pos_k_of_isTreeDecomposition hD⟩
  have hdepth0 : depthList.getD 0 0 = 0 := by
    obtain ⟨_, p0, hp0, hl0⟩ := bfsDist_eq_path_length hD hB r
    have : p0 = .nil := (hD.2.2.1.existsUnique_path r r).unique hp0 SimpleGraph.Walk.IsPath.nil
    rw [this] at hl0; simpa using hl0.symm
  -- Show by induction on prefix `E` of `D.treeEdges` that any write sets `par[x]` to a valid parent!
  have hstep_good : ∀ (E : List (ℕ × ℕ)) (p : List ℕ),
      (∀ e ∈ E, e ∈ D.treeEdges) → p.length = D.k → p.getD 0 0 = 0 →
      (∀ t : Fin D.k, p.getD t.1 0 ≠ 0 ∨ (∃ e ∈ D.treeEdges, (e.1 = t.1 ∧ e.2 = 0) ∨ (e.2 = t.1 ∧ e.1 = 0)) →
        True) →
      (∀ x : Fin D.k,
        (parentFold depthList E p).getD x.1 0 = p.getD x.1 0 ∨
        ∃ e ∈ E,
          (e.2 = x.1 ∧ depthList.getD e.1 0 < depthList.getD e.2 0 ∧
            (parentFold depthList E p).getD x.1 0 = e.1) ∨
          (e.1 = x.1 ∧ ¬ depthList.getD e.1 0 < depthList.getD e.2 0 ∧
            (parentFold depthList E p).getD x.1 0 = e.2)) := by
    intro E
    induction E with
    | nil => intro p _ _ _ _ x; exact Or.inl rfl
    | cons e es ih =>
      intro p hsub hlen hp0 _ x
      wr_set p' := if depthList.getD e.1 0 < depthList.getD e.2 0 then p.set e.2 e.1 else p.set e.1 e.2
      have hp'len : p'.length = D.k := by dsimp [p']; split_ifs <;> simp [hlen]
      have he_mem : e ∈ D.treeEdges := hsub e (List.mem_cons_self ..)
      have he_b := hD.1 e he_mem
      have hp'0 : p'.getD 0 0 = 0 := by
        dsimp [p']
        split_ifs with hlt
        · have he2_ne : e.2 ≠ 0 := fun h0 => by rw [h0, hdepth0] at hlt; wr_omega
          rw [getD_set_ne (Ne.symm he2_ne)]; exact hp0
        · have hadj : D.tree.Adj ⟨e.1, he_b.1⟩ ⟨e.2, he_b.2.1⟩ :=
            ⟨fun h => he_b.2.2 (congrArg Fin.val h), e, he_mem, Or.inl ⟨rfl, rfl⟩⟩
          have hdiff := bfsDist_adj_diff_one hD hB hadj
          dsimp only at hdiff
          have he1_ne : e.1 ≠ 0 := fun h0 => by rw [h0, hdepth0] at hlt hdiff; wr_omega
          rw [getD_set_ne (Ne.symm he1_ne)]; exact hp0
      have hrec := ih p' (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hp'len hp'0 (fun _ _ => trivial) x
      change (parentFold depthList es p').getD x.1 0 = _ ∨ _
      rcases hrec with hkeep | ⟨e', he', hc⟩
      · have hkeep' : (parentFold depthList es p').getD x.1 0 = p'.getD x.1 0 := hkeep
        by_cases hlt : depthList.getD e.1 0 < depthList.getD e.2 0
        · have hp'_eq : p' = p.set e.2 e.1 := if_pos hlt
          by_cases hx : x.1 = e.2
          · right
            refine ⟨e, List.mem_cons_self .., Or.inl ⟨hx.symm, hlt, ?_⟩⟩
            change (parentFold depthList es p').getD x.1 0 = e.1
            rw [hkeep', hp'_eq, hx, getD_set_self (by wr_omega)]
          · left; rw [hkeep', hp'_eq, getD_set_ne hx]
        · have hp'_eq : p' = p.set e.1 e.2 := if_neg hlt
          by_cases hx : x.1 = e.1
          · right
            refine ⟨e, List.mem_cons_self .., Or.inr ⟨hx.symm, hlt, ?_⟩⟩
            change (parentFold depthList es p').getD x.1 0 = e.2
            rw [hkeep', hp'_eq, hx, getD_set_self (by wr_omega)]
          · left; rw [hkeep', hp'_eq, getD_set_ne hx]
      · right; exact ⟨e', List.mem_cons_of_mem _ he', hc⟩
  have hwritten : ∀ (E : List (ℕ × ℕ)) (p : List ℕ) (x : Fin D.k),
      p.length = D.k →
      (∃ e ∈ E, (e.2 = x.1 ∧ depthList.getD e.1 0 < depthList.getD e.2 0) ∨
                (e.1 = x.1 ∧ ¬ depthList.getD e.1 0 < depthList.getD e.2 0)) →
      ∃ e ∈ E,
        (e.2 = x.1 ∧ depthList.getD e.1 0 < depthList.getD e.2 0 ∧
          (parentFold depthList E p).getD x.1 0 = e.1) ∨
        (e.1 = x.1 ∧ ¬ depthList.getD e.1 0 < depthList.getD e.2 0 ∧
          (parentFold depthList E p).getD x.1 0 = e.2) := by
    intro E
    induction E with
    | nil => intro _ _ _ ⟨_, h, _⟩; cases h
    | cons e es ih =>
      intro p x hlen ⟨e0, he0, hcond0⟩
      wr_set p' := if depthList.getD e.1 0 < depthList.getD e.2 0 then p.set e.2 e.1 else p.set e.1 e.2
      have hp'len : p'.length = D.k := by dsimp [p']; split_ifs <;> simp [hlen]
      by_cases h_in_es : ∃ e' ∈ es,
          (e'.2 = x.1 ∧ depthList.getD e'.1 0 < depthList.getD e'.2 0) ∨
          (e'.1 = x.1 ∧ ¬ depthList.getD e'.1 0 < depthList.getD e'.2 0)
      · obtain ⟨e', he', hc⟩ := ih p' x hp'len h_in_es
        exact ⟨e', List.mem_cons_of_mem _ he', hc⟩
      · have heq0 : e0 = e := by
          rcases List.mem_cons.mp he0 with rfl | hmem
          · rfl
          · exact absurd ⟨e0, hmem, hcond0⟩ h_in_es
        subst heq0
        have hkeep : ∀ (es' : List (ℕ × ℕ)) (q : List ℕ),
            (¬ ∃ e' ∈ es', (e'.2 = x.1 ∧ depthList.getD e'.1 0 < depthList.getD e'.2 0) ∨
              (e'.1 = x.1 ∧ ¬ depthList.getD e'.1 0 < depthList.getD e'.2 0)) →
            (parentFold depthList es' q).getD x.1 0 = q.getD x.1 0 := by
          intro es'
          induction es' with
          | nil => intro _ _; rfl
          | cons e' rest ihr =>
            intro q hno
            change (parentFold depthList rest
              (if depthList.getD e'.1 0 < depthList.getD e'.2 0 then q.set e'.2 e'.1 else q.set e'.1 e'.2)).getD x.1 0 = _
            rw [ihr _ (fun ⟨e'', hm, hc⟩ => hno ⟨e'', List.mem_cons_of_mem _ hm, hc⟩)]
            split_ifs with hlt
            · have hne : x.1 ≠ e'.2 := fun h => hno ⟨e', List.mem_cons_self .., Or.inl ⟨h.symm, hlt⟩⟩
              exact getD_set_ne hne
            · have hne : x.1 ≠ e'.1 := fun h => hno ⟨e', List.mem_cons_self .., Or.inr ⟨h.symm, hlt⟩⟩
              exact getD_set_ne hne
        change ∃ e' ∈ e0 :: es,
          (e'.2 = x.1 ∧ depthList.getD e'.1 0 < depthList.getD e'.2 0 ∧
            (parentFold depthList es p').getD x.1 0 = e'.1) ∨
          (e'.1 = x.1 ∧ ¬ depthList.getD e'.1 0 < depthList.getD e'.2 0 ∧
            (parentFold depthList es p').getD x.1 0 = e'.2)
        rw [hkeep es p' h_in_es]
        refine ⟨e0, List.mem_cons_self .., ?_⟩
        rcases hcond0 with ⟨hx, hlt⟩ | ⟨hx, hlt⟩
        · left; refine ⟨hx, hlt, ?_⟩
          dsimp [p']; rw [if_pos hlt, ← hx, getD_set_self (by wr_omega)]
        · right; refine ⟨hx, hlt, ?_⟩
          dsimp [p']; rw [if_neg hlt, ← hx, getD_set_self (by wr_omega)]
  refine ⟨by rw [length_parentFold, List.length_replicate], ?_, ?_⟩
  · have h0 := hstep_good D.treeEdges (List.replicate D.k 0) (fun _ h => h)
      (List.length_replicate) (by simp [List.getD_eq_getElem?_getD, pos_k_of_isTreeDecomposition hD])
      (fun _ _ => trivial) r
    rcases h0 with hkeep | ⟨e, he, ⟨he2, hlt, _⟩ | ⟨he1, hlt, _⟩⟩
    · rw [hkeep]; simp [List.getD_eq_getElem?_getD, pos_k_of_isTreeDecomposition hD]
    · rw [he2, hdepth0] at hlt; wr_omega
    · have hb := hD.1 e he
      have hadj : D.tree.Adj ⟨e.1, hb.1⟩ ⟨e.2, hb.2.1⟩ :=
        ⟨fun h => hb.2.2 (congrArg Fin.val h), e, he, Or.inl ⟨rfl, rfl⟩⟩
      have hdiff := bfsDist_adj_diff_one hD hB hadj
      dsimp only at hdiff
      rw [he1, hdepth0] at hlt hdiff; wr_omega
  · intro t ht0
    obtain ⟨_, pt, hpt, hlt⟩ := bfsDist_eq_path_length hD hB t
    have hne : t ≠ r := fun h => ht0 (congrArg Fin.val h)
    have hex_edge : ∃ e ∈ D.treeEdges,
        (e.2 = t.1 ∧ depthList.getD e.1 0 < depthList.getD e.2 0) ∨
        (e.1 = t.1 ∧ ¬ depthList.getD e.1 0 < depthList.getD e.2 0) := by
      cases hrev : pt.reverse with
      | nil => exact absurd rfl hne
      | @cons _ u _ hadj q =>
        have hdiff := bfsDist_adj_diff_one hD hB hadj
        have hqu : depthList.getD u.1 0 < depthList.getD t.1 0 := by
          obtain ⟨_, pu, hpu, hlu⟩ := bfsDist_eq_path_length hD hB u
          have hq_path : q.reverse.IsPath := (hrev ▸ hpt.reverse).of_cons.reverse
          have hq_eq : q.reverse = pu := (hD.2.2.1.existsUnique_path r u).unique hq_path hpu
          have hlen_rev : pt.reverse.length = pt.length := SimpleGraph.Walk.length_reverse pt
          rw [hrev, SimpleGraph.Walk.length_cons, ← SimpleGraph.Walk.length_reverse q, hq_eq] at hlen_rev
          wr_omega
        obtain ⟨_, e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hadj.symm
        · exact ⟨e, he, Or.inl ⟨h2, by rw [h1, h2]; exact hqu⟩⟩
        · exact ⟨e, he, Or.inr ⟨h1, by rw [h1, h2]; wr_omega⟩⟩
    obtain ⟨e, he, hc⟩ := hwritten D.treeEdges (List.replicate D.k 0) t (List.length_replicate) hex_edge
    have hb := hD.1 e he
    have hadj_e : D.tree.Adj ⟨e.1, hb.1⟩ ⟨e.2, hb.2.1⟩ :=
      ⟨fun h => hb.2.2 (congrArg Fin.val h), e, he, Or.inl ⟨rfl, rfl⟩⟩
    have hdiff := bfsDist_adj_diff_one hD hB hadj_e
    dsimp only at hdiff
    rcases hc with ⟨he2, hlt_e, hval⟩ | ⟨he1, hlt_e, hval⟩
    · refine ⟨by rw [hval]; exact hb.1, ?_, ?_⟩
      · have ht_eq : t = ⟨e.2, hb.2.1⟩ := Fin.ext he2.symm
        have hp_eq : (⟨(parentFold depthList D.treeEdges (List.replicate D.k 0)).getD t.1 0,
            by rw [hval]; exact hb.1⟩ : Fin D.k) = ⟨e.1, hb.1⟩ := Fin.ext hval
        rw [hp_eq, ht_eq]; exact hadj_e.symm
      · rw [hval, ← he2]; wr_omega
    · refine ⟨by rw [hval]; exact hb.2.1, ?_, ?_⟩
      · have ht_eq : t = ⟨e.1, hb.1⟩ := Fin.ext he1.symm
        have hp_eq : (⟨(parentFold depthList D.treeEdges (List.replicate D.k 0)).getD t.1 0,
            by rw [hval]; exact hb.2.1⟩ : Fin D.k) = ⟨e.2, hb.2.1⟩ := Fin.ext hval
        rw [hp_eq, ht_eq]; exact hadj_e
      · rw [hval, ← he1]; wr_omega

/-- Construct a `TreeRooting D` directly from `depthList` and `par := parentFold depthList D.treeEdges ...`. -/
def treeRootingOfBfs {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {depthList : List ℕ}
    (hB : BfsDist D.k (adjOf (doubleEdgeList D.treeEdges)) 0 depthList) : TreeRooting D where
  pos_k := pos_k_of_isTreeDecomposition hD
  parent t :=
    if ht : t.1 = 0 then ⟨0, pos_k_of_isTreeDecomposition hD⟩
    else ⟨(parentFold depthList D.treeEdges (List.replicate D.k 0)).getD t.1 0,
      ((parentFold_spec hD hB).2.2 t ht).1⟩
  depth t := depthList.getD t.1 0
  parent_root := by simp
  depth_root := by
    obtain ⟨_, p0, hp0, hl0⟩ := bfsDist_eq_path_length hD hB ⟨0, pos_k_of_isTreeDecomposition hD⟩
    have : p0 = .nil := (hD.2.2.1.existsUnique_path _ _).unique hp0 SimpleGraph.Walk.IsPath.nil
    rw [this] at hl0; simpa using hl0.symm
  adj_parent t ht := by
    have ht0 : t.1 ≠ 0 := fun h => ht (Fin.ext h)
    simp only [ht0, ↓reduceDIte]
    exact ((parentFold_spec hD hB).2.2 t ht0).2.1
  depth_parent t ht := by
    have ht0 : t.1 ≠ 0 := fun h => ht (Fin.ext h)
    simp only [ht0, ↓reduceDIte]
    exact ((parentFold_spec hD hB).2.2 t ht0).2.2

/-- Bucket-sort pairs `(depth[t], t)` for `t = 0 .. n - 1`. -/
def depthPairs (n : ℕ) (depthList : List ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun i => (depthList.getD i 0, i)

theorem length_depthPairs (n : ℕ) (depthList : List ℕ) : (depthPairs n depthList).length = n := by
  simp [depthPairs]

/-- `targets n (adjOf (depthPairs n depthList))` is a duplicate-free permutation of `0 .. n - 1`
sorted in nondecreasing order of `depthList`. -/
theorem order_of_depthPairs_spec {n : ℕ} {depthList : List ℕ}
    (hlt : ∀ i < n, depthList.getD i 0 < n) :
    let ord := targets n (adjOf (depthPairs n depthList))
    ord.length = n ∧
    ord.Nodup ∧
    (∀ x ∈ ord, x < n) ∧
    (∀ i < n, i ∈ ord) ∧
    (∀ i j, (hi : i < ord.length) → (hj : j < ord.length) → i < j →
      depthList.getD (ord[i]'hi) 0 ≤ depthList.getD (ord[j]'hj) 0) := by
  wr_set E := depthPairs n depthList
  have hE : ∀ e ∈ E, e.1 < n := by
    intro e he
    simp only [E, depthPairs, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact hlt i hi
  have hlen : (targets n (adjOf E)).length = n := by
    rw [length_targets, start_adjOf_eq hE, length_depthPairs]
  have hmem_adj : ∀ d x, x ∈ adjOf E d ↔ x < n ∧ depthList.getD x 0 = d := by
    intro d x
    simp only [adjOf, E, depthPairs, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨i, hi, heq⟩, rfl⟩, rfl⟩
      cases heq; exact ⟨hi, rfl⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨(depthList.getD x 0, x), ⟨⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  have hmem_ord : ∀ x, x ∈ targets n (adjOf E) ↔ x < n := by
    intro x
    simp only [targets, List.mem_flatMap, List.mem_range, hmem_adj]
    exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨depthList.getD x 0, hlt x hx, hx, rfl⟩⟩
  have hnodup_adj : ∀ d, (adjOf E d).Nodup := by
    intro d
    unfold adjOf
    have hndE : E.Nodup := by
      unfold E depthPairs
      exact List.nodup_range.map fun a b h => (Prod.mk.inj h).2
    refine (hndE.filter _).map_on fun a ha b hb hab => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) hab
  have hnodup : (targets n (adjOf E)).Nodup := by
    unfold targets
    rw [List.nodup_flatMap]
    refine ⟨fun d _ => hnodup_adj d, ?_⟩
    exact List.nodup_range.imp fun {d₁ d₂} hne x hx₁ hx₂ => by
      have h1 := ((hmem_adj d₁ x).mp hx₁).2
      have h2 := ((hmem_adj d₂ x).mp hx₂).2
      exact hne (h1.symm.trans h2)
  have hmono : ∀ i j (hi : i < (targets n (adjOf E)).length)
      (hj : j < (targets n (adjOf E)).length), i < j →
      depthList.getD ((targets n (adjOf E))[i]'hi) 0 ≤
        depthList.getD ((targets n (adjOf E))[j]'hj) 0 := by
    have hbucket : ∀ (m : ℕ) (idx : ℕ) (hidx : idx < (targets m (adjOf E)).length),
        ∃ d < m, start (adjOf E) d ≤ idx ∧ idx < start (adjOf E) (d + 1) ∧
          depthList.getD ((targets m (adjOf E))[idx]'hidx) 0 = d := by
      intro m
      induction m with
      | zero => intro idx hidx; simp [targets] at hidx
      | succ m ihm =>
        intro idx hidx
        have hlen_s : (targets (m + 1) (adjOf E)).length =
            (targets m (adjOf E)).length + (adjOf E m).length := by
          rw [targets_succ, List.length_append]
        have hget_s : (targets (m + 1) (adjOf E))[idx]'hidx =
            (targets m (adjOf E) ++ adjOf E m)[idx]'(by rw [List.length_append]; wr_omega) := by
          simp only [targets_succ]
        rw [hget_s]
        by_cases hlt' : idx < (targets m (adjOf E)).length
        · rw [List.getElem_append_left hlt']
          obtain ⟨d, hd, h1, h2, h3⟩ := ihm idx hlt'
          exact ⟨d, by wr_omega, h1, h2, h3⟩
        · rw [List.getElem_append_right (by wr_omega)]
          have hmem_m : (adjOf E m)[idx - (targets m (adjOf E)).length]'(by wr_omega) ∈ adjOf E m :=
            List.getElem_mem _
          refine ⟨m, by wr_omega, ?_, ?_, ((hmem_adj m _).mp hmem_m).2⟩
          · rw [← length_targets]; wr_omega
          · rw [start_succ, ← length_targets]; wr_omega
    intro i j hi hj hij
    obtain ⟨di, _, hi1, hi2, hdi⟩ := hbucket n i hi
    obtain ⟨dj, _, hj1, hj2, hdj⟩ := hbucket n j hj
    rw [hdi, hdj]
    by_contra hgt
    have hle : start (adjOf E) (dj + 1) ≤ start (adjOf E) di :=
      start_mono (adjOf E) (by wr_omega)
    wr_omega
  exact ⟨hlen, hnodup, fun x hx => (hmem_ord x).mp hx, fun i hi => (hmem_ord i).mpr hi, hmono⟩

/-- Word fact instance for `Assn.free` so `sep_words` extracts `0 < n → a + n ≤ 2 ^ w`. -/
instance atomWords_free {w a n : ℕ} : AtomWords w (Assn.free a n) (0 < n → a + n ≤ 2 ^ w) :=
  ⟨(WordFact.list a (List.replicate n 0)).mono fun h hn => by
    have hne : List.replicate n 0 ≠ [] := by
      intro he; have := congrArg List.length he; simp at this; wr_omega
    simpa using h.1 hne⟩

/-- Word fact instance for `Assn.block` so `sep_words` extracts `0 < n → a + n ≤ 2 ^ w`. -/
instance atomWords_block {w a n : ℕ} : AtomWords w (Assn.block a n) (0 < n → a + n ≤ 2 ^ w) :=
  ⟨WordFact.block a n⟩

/-! ## Word-RAM procedures for rooting a tree -/

/-- Double each undirected edge `(u, v)` at `te` into `(u, v), (v, u)` at `out`. -/
wram_def doubleEdges (te, mT, out) {
  for i in 0 .. mT {
    u := mem[te + i + i]
    v := mem[te + i + i + 1]
    j := i + i + i + i
    mem[out + j] := u
    mem[out + j + 1] := v
    mem[out + j + 2] := v
    mem[out + j + 3] := u
  }
  return 0
}

def doubleEdgesSpec : Spec (List (ℕ × ℕ)) where
  pre := fun E args => ⨆ te : ℕ, ⨆ out : ℕ,
    ⌜args = [te, E.length, out]⌝ *
      Assn.list te (edgeCells E) * Assn.free out (4 * E.length)
  post := fun E args v => ⨆ te : ℕ, ⨆ out : ℕ,
    ⌜args = [te, E.length, out] ∧ v = 0⌝ *
      Assn.list te (edgeCells E) * Assn.list out (edgeCells (doubleEdgeList E))

private theorem length_edgeCells_double (E : List (ℕ × ℕ)) :
    (edgeCells (doubleEdgeList E)).length = 4 * E.length := by
  rw [length_edgeCells, length_doubleEdgeList]; wr_omega

private theorem edgeCells_double_take (E : List (ℕ × ℕ)) {i : ℕ} (hi : i < E.length) :
    let u := (E.getD i (0, 0)).1
    let v := (E.getD i (0, 0)).2
    edgeCells (doubleEdgeList (E.take (i + 1))) =
      edgeCells (doubleEdgeList (E.take i)) ++ [u, v, v, u] := by
  simp only [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    doubleEdgeList, List.flatMap_append, edgeCells, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.getD_eq_getElem _ _ hi]
  simp [List.append_assoc]

theorem doubleEdges_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some doubleEdges) :
    Meets w p f (doubleEdgesSpec.withCost fun E _ => 80 * E.length + 20) := by
  sep_enter E
  have hle := length_edgeCells E
  sep_apply (show Assn.free out (4 * E.length) =
      Assn.list out (edgeCells (doubleEdgeList (E.take 0)) ++ List.replicate (4 * (E.length - 0)) 0) by
    simp [Assn.free, doubleEdgeList, edgeCells])
  sep_for (fun i (uvj : ℕ × ℕ × ℕ) =>
    ⟨[te, E.length, out, i, uvj.1, uvj.2.1, uvj.2.2], i ≤ E.length,
      70 * (E.length - i) + 10,
      [Assn.list te (edgeCells E),
       Assn.list out (edgeCells (doubleEdgeList (E.take i)) ++ List.replicate (4 * (E.length - i)) 0)]⟩)
    with ⟨u, v, j⟩
  · have hlen_pref : (edgeCells (doubleEdgeList (E.take i))).length = 4 * i := by
      rw [length_edgeCells_double, List.length_take, Nat.min_eq_left (by wr_omega)]
    have hlen_tot : (edgeCells (doubleEdgeList (E.take i)) ++ List.replicate (4 * (E.length - i)) 0).length =
        4 * E.length := by rw [List.length_append, hlen_pref, List.length_replicate]; wr_omega
    have hU : (edgeCells E)[i + i]'(by wr_omega) = (E.getD i (0, 0)).1 := edgeCells_getElem_fst hhi _
    have hV : (edgeCells E)[i + i + 1]'(by wr_omega) = (E.getD i (0, 0)).2 := edgeCells_getElem_snd hhi _
    sep_run
    rw [edgeCells_double_take E hhi, ← hU, ← hV]
    have hrep : List.replicate (4 * (E.length - i)) 0 =
        0 :: 0 :: 0 :: 0 :: List.replicate (4 * (E.length - (i + 1))) 0 := by
      rw [show 4 * (E.length - i) = 4 + 4 * (E.length - (i + 1)) by wr_omega, List.replicate_add]
      rfl
    rw [hrep]
    wr_set L := edgeCells (doubleEdgeList (E.take i))
    have hidx : i + i + i + i = L.length := by wr_omega
    rw [hj_1, hu_1, hv_1, hidx]
    rw [List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
    rw [List.set_append_right _ _ (by wr_omega), show L.length + 1 - L.length = 1 by wr_omega,
      List.set_cons_succ, List.set_cons_zero]
    rw [List.set_append_right _ _ (by wr_omega), show L.length + 2 - L.length = 2 by wr_omega,
      List.set_cons_succ, List.set_cons_succ, List.set_cons_zero]
    rw [List.set_append_right _ _ (by wr_omega), show L.length + 3 - L.length = 3 by wr_omega,
      List.set_cons_succ, List.set_cons_succ, List.set_cons_succ, List.set_cons_zero]
    simp [List.append_assoc]
  · sep_run

/-- Scan undirected edges `te[0 .. 2*mT)` and write `parent[v] := u` when `depth[u] < depth[v]`,
else `parent[u] := v`. Sets `parent[0] := 0`. -/
wram_def computeParents (te, mT, depth, par) {
  mem[par] := 0
  for i in 0 .. mT {
    u := mem[te + i + i]
    v := mem[te + i + i + 1]
    du := mem[depth + u]
    dv := mem[depth + v]
    if du < dv {
      mem[par + v] := u
    } else {
      mem[par + u] := v
    }
  }
  return 0
}

def computeParentsSpec : Spec (ℕ × List (ℕ × ℕ) × List ℕ) where
  pre := fun (n, E, depthList) args => ⨆ te : ℕ, ⨆ depth : ℕ, ⨆ par : ℕ,
    ⌜args = [te, E.length, depth, par] ∧ 0 < n ∧ depthList.length = n ∧
      (∀ e ∈ E, e.1 < n ∧ e.2 < n)⌝ *
      Assn.list te (edgeCells E) * Assn.list depth depthList * Assn.free par n
  post := fun (n, E, depthList) args v => ⨆ te : ℕ, ⨆ depth : ℕ, ⨆ par : ℕ,
    ⌜args = [te, E.length, depth, par] ∧ v = 0⌝ *
      Assn.list te (edgeCells E) * Assn.list depth depthList *
      Assn.list par (parentFold depthList E (List.replicate n 0))

private theorem parentFold_take_succ (depthList : List ℕ) (E : List (ℕ × ℕ)) (p : List ℕ)
    {i : ℕ} (hi : i < E.length) :
    parentFold depthList (E.take (i + 1)) p =
      let e := E.getD i (0, 0)
      let cur := parentFold depthList (E.take i) p
      if depthList.getD e.1 0 < depthList.getD e.2 0 then cur.set e.2 e.1 else cur.set e.1 e.2 := by
  simp only [parentFold, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hi]

theorem computeParents_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some computeParents) :
    Meets w p f (computeParentsSpec.withCost fun x _ => 80 * x.2.1.length + 30) := by
  sep_enter ⟨n, E, depthList⟩ with hn hdl hE
  have hle := length_edgeCells E
  sep_step
  have hset0 : (List.replicate n 0).set 0 0 = List.replicate n 0 := by
    cases n with
    | zero => wr_omega
    | succ n => simp [List.replicate_succ]
  rw [hset0]
  sep_for (fun i (tmp : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[te, E.length, depth, par, i, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2], i ≤ E.length,
      70 * (E.length - i) + 10,
      [Assn.list te (edgeCells E), Assn.list depth depthList,
       Assn.list par (parentFold depthList (E.take i) (List.replicate n 0))]⟩)
    with ⟨u, v, du, dv⟩
  · have hU : (edgeCells E)[i + i]'(by wr_omega) = (E.getD i (0, 0)).1 := edgeCells_getElem_fst hhi _
    have hV : (edgeCells E)[i + i + 1]'(by wr_omega) = (E.getD i (0, 0)).2 := edgeCells_getElem_snd hhi _
    have he_mem : E.getD i (0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have he_lt := hE _ he_mem
    have hlen_p : (parentFold depthList (E.take i) (List.replicate n 0)).length = n := by
      rw [length_parentFold, List.length_replicate]
    have hdu : depthList[(edgeCells E)[i + i]'(by wr_omega)]'(by wr_omega) =
        depthList.getD (E.getD i (0, 0)).1 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [hU]
    have hdv : depthList[(edgeCells E)[i + i + 1]'(by wr_omega)]'(by wr_omega) =
        depthList.getD (E.getD i (0, 0)).2 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [hV]
    sep_run
    · have hcond' : depthList.getD (E.getD i (0, 0)).1 0 < depthList.getD (E.getD i (0, 0)).2 0 := by
        rw [← hdu, ← hdv]; simpa [hu_1, hv_1] using hcond
      rw [parentFold_take_succ depthList E _ hhi, if_pos hcond', hu_1, hv_1, hU, hV]
    · have hcond' : ¬ depthList.getD (E.getD i (0, 0)).1 0 < depthList.getD (E.getD i (0, 0)).2 0 := by
        rw [← hdu, ← hdv]; simpa [hu_1, hv_1] using Nat.not_lt.mpr hcond
      rw [parentFold_take_succ depthList E _ hhi, if_neg hcond', hu_1, hv_1, hU, hV]
  · sep_run

/-- Write the `n` pairs `(depth[0], 0), …, (depth[n - 1], n - 1)` to `out[0 .. 2*n)`. -/
wram_def makeDepthPairs (depth, n, out) {
  for i in 0 .. n {
    d := mem[depth + i]
    mem[out + i + i] := d
    mem[out + i + i + 1] := i
  }
  return 0
}

def makeDepthPairsSpec : Spec (List ℕ) where
  pre := fun depthList args => ⨆ depth : ℕ, ⨆ out : ℕ,
    ⌜args = [depth, depthList.length, out]⌝ *
      Assn.list depth depthList * Assn.free out (2 * depthList.length)
  post := fun depthList args v => ⨆ depth : ℕ, ⨆ out : ℕ,
    ⌜args = [depth, depthList.length, out] ∧ v = 0⌝ *
      Assn.list depth depthList * Assn.list out (edgeCells (depthPairs depthList.length depthList))

private theorem edgeCells_depthPairs_take (depthList : List ℕ) {i : ℕ} (hi : i < depthList.length) :
    edgeCells (depthPairs (i + 1) depthList) =
      edgeCells (depthPairs i depthList) ++ [depthList[i]'hi, i] := by
  simp only [depthPairs, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    edgeCells, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.getD_eq_getElem _ _ hi]

theorem makeDepthPairs_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some makeDepthPairs) :
    Meets w p f (makeDepthPairsSpec.withCost fun depthList _ => 50 * depthList.length + 20) := by
  sep_enter depthList
  sep_apply (show Assn.free out (2 * depthList.length) =
      Assn.list out (edgeCells (depthPairs 0 depthList) ++ List.replicate (2 * (depthList.length - 0)) 0) by
    simp [Assn.free, depthPairs, edgeCells])
  sep_for (fun i (d : ℕ) =>
    ⟨[depth, depthList.length, out, i, d], i ≤ depthList.length,
      40 * (depthList.length - i) + 10,
      [Assn.list depth depthList,
       Assn.list out (edgeCells (depthPairs i depthList) ++ List.replicate (2 * (depthList.length - i)) 0)]⟩)
    with d
  · have hlen_pref : (edgeCells (depthPairs i depthList)).length = 2 * i := by
      rw [length_edgeCells, length_depthPairs]; wr_omega
    have hlen_tot : (edgeCells (depthPairs i depthList) ++ List.replicate (2 * (depthList.length - i)) 0).length =
        2 * depthList.length := by rw [List.length_append, hlen_pref, List.length_replicate]; wr_omega
    sep_run
    rw [edgeCells_depthPairs_take depthList hhi]
    have hrep : List.replicate (2 * (depthList.length - i)) 0 =
        0 :: 0 :: List.replicate (2 * (depthList.length - (i + 1))) 0 := by
      rw [show 2 * (depthList.length - i) = 2 + 2 * (depthList.length - (i + 1)) by wr_omega,
        List.replicate_add]
      rfl
    rw [hrep]
    wr_set L := edgeCells (depthPairs i depthList)
    have hidx : i + i = L.length := by wr_omega
    rw [hidx, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
    rw [List.set_append_right _ _ (by wr_omega), show L.length + 1 - L.length = 1 by wr_omega,
      List.set_cons_succ, List.set_cons_zero]
    simp [List.append_assoc]
  · sep_run

/-- Root a tree decomposition `D` (`kBags` bags, `kBags - 1` undirected tree edges at `te`) using
scratch memory at `h`.

Layout inside `[h, h + 15 * kBags + 4)`:
- `depth` at `h + 7 * kBags` (length `kBags`)
- `par` at `h + 9 * kBags` (length `kBags`)
- `order` at `h + 13 * kBags + 1` (length `kBags`). -/
wram_def rootTree (dblP adjP bfsP parP pairsP : ℕ) (te, kBags, h) {
  mT := kBags - 1
  r := dblP(te, mT, h)
  h1 := adjP(h, kBags, 2 * mT, h + 4 * kBags)
  h2 := bfsP(h + 4 * kBags, h + 5 * kBags + 1, kBags, 0, h + 7 * kBags)
  r := parP(te, mT, h + 7 * kBags, h + 9 * kBags)
  r := pairsP(h + 7 * kBags, kBags, h + 10 * kBags)
  h3 := adjP(h + 10 * kBags, kBags, kBags, h + 12 * kBags)
  return 0
}

/-- Output predicate for `rootTree`: `depthList`, `parList`, `ordList` of length `D.k` giving a
valid `TreeRooting D` and a parent-respecting permutation of `0 .. D.k - 1`. -/
def IsRootTreeOutput (_G : Graph) (D : TreeDecomp) (depthList parList ordList : List ℕ) : Prop :=
  BfsDist D.k (adjOf (doubleEdgeList D.treeEdges)) 0 depthList ∧
  parList = parentFold depthList D.treeEdges (List.replicate D.k 0) ∧
  ordList = targets D.k (adjOf (depthPairs D.k depthList))

def rootTreeSpec : Spec (Graph × TreeDecomp) where
  pre := fun (G, D) args => ⨆ te : ℕ, ⨆ h : ℕ,
    ⌜args = [te, D.k, h] ∧ D.IsTreeDecomposition G⌝ *
      Assn.list te (edgeCells D.treeEdges) * Assn.free h (15 * D.k + 4)
  post := fun (G, D) args v => ⨆ te : ℕ, ⨆ h : ℕ,
    ⨆ depthList : List ℕ, ⨆ parList : List ℕ, ⨆ ordList : List ℕ,
      ⌜args = [te, D.k, h] ∧ v = 0 ∧ IsRootTreeOutput G D depthList parList ordList⌝ *
      Assn.list te (edgeCells D.treeEdges) *
      Assn.block h (7 * D.k) *
      Assn.list (h + 7 * D.k) depthList *
      Assn.block (h + 8 * D.k) D.k *
      Assn.list (h + 9 * D.k) parList *
      Assn.block (h + 10 * D.k) (3 * D.k + 1) *
      Assn.list (h + 13 * D.k + 1) ordList *
      Assn.block (h + 14 * D.k + 1) (D.k + 3)

/-- Free-memory wrapper around `adjBuildSpec` (avoids threading a `tank`). -/
def adjBuildFreeSpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ)) where
  pre := fun (n, E) args => ⨆ e : ℕ, ⨆ h : ℕ,
    ⌜args = [e, n, E.length, h] ∧ (∀ x ∈ E, x.1 < n) ∧ h + n + 1 + E.length < 2 ^ w⌝ *
      Assn.list e (edgeCells E) * Assn.free h (n + 1 + E.length)
  post := fun (n, E) args v => ⨆ e : ℕ, ⨆ h : ℕ,
    ⌜args = [e, n, E.length, h] ∧ v = h + n + 1 + E.length⌝ *
      Assn.list e (edgeCells E) * Assn.adj h (h + n + 1) n (adjOf E)

theorem adjBuild_meets_free {w : ℕ} {p : Program} {f : ℕ}
    (hadj : Meets w p f ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length)) :
    Meets w p f ((adjBuildFreeSpec w).withCost fun x _ =>
      95 * x.2.length + 31 * x.1 + 121) := by
  obtain ⟨body, hproc, htri⟩ := hadj
  refine ⟨body, hproc, fun ⟨n, E⟩ args => (htri (n, E, 0) args).conseq (fun ρ => ?_) (fun o _ => ?_)⟩
  · simp only [Spec.withCost, adjBuildFreeSpec, adjBuildSpec, Assn.tank, adjBuildCost, Nat.add_zero]
    sep_entail
  · simp only [adjBuildFreeSpec, adjBuildSpec, Assn.tank]
    sep_entail

/-- Free-memory wrapper around `bfsSpec` (avoids threading a `tank`). -/
def bfsFreeSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ) where
  pre := fun (n, G, s) args => ⨆ o : ℕ, ⨆ b : ℕ, ⨆ h : ℕ,
    ⌜args = [o, b, n, s, h] ∧ s < n ∧ (∀ u < n, ∀ v ∈ G u, v < n) ∧ h + n + n < 2 ^ w⌝ *
      Assn.adj o b n G * Assn.free h (n + n)
  post := fun (n, G, s) args v => ⨆ o : ℕ, ⨆ b : ℕ, ⨆ h : ℕ, ⨆ depthList : List ℕ,
    ⌜args = [o, b, n, s, h] ∧ v = h + n + n ∧ BfsDist n G s depthList⌝ *
      Assn.adj o b n G * Assn.list h depthList * Assn.block (h + n) n

theorem bfs_meets_free {w : ℕ} {p : Program} {f : ℕ}
    (hbfs : Meets w p f ((bfsSpec w).withCost fun x _ => bfsCost x.1 (start x.2.1 x.1))) :
    Meets w p f ((bfsFreeSpec w).withCost fun x _ => 102 * x.1 + 45 * start x.2.1 x.1 + 65) := by
  obtain ⟨body, hproc, htri⟩ := hbfs
  refine ⟨body, hproc, fun ⟨n, G, s⟩ args => (htri (n, G, s, 0) args).conseq (fun ρ => ?_) (fun o _ => ?_)⟩
  · simp only [Spec.withCost, bfsFreeSpec, bfsSpec, Assn.tank, bfsCost, Nat.add_zero]
    sep_entail
  · simp only [bfsFreeSpec, bfsSpec, Assn.tank, Assn.dists]
    sep_entail

private theorem pack_dbl_pad (h k mT : ℕ) (hmT : mT + 1 = k) (l1 : List ℕ) (hl1 : l1.length = 4 * mT) :
    Assn.list h l1 * Assn.free (h + 4 * mT) 4 ≤ Assn.block h (4 * k) * Assn.gc := by
  have h1 : Assn.list h l1 ≤ Assn.block h (4 * mT) := Assn.list_le_block hl1
  have h2 : Assn.free (h + 4 * mT) 4 ≤ Assn.block (h + 4 * mT) 4 := by
    simpa [Assn.free] using Assn.list_le_block (a := h + 4 * mT) (l := List.replicate 4 0) (by simp)
  calc Assn.list h l1 * Assn.free (h + 4 * mT) 4
      ≤ Assn.block h (4 * mT) * Assn.block (h + 4 * mT) 4 := Assn.mul_le_mul_of_le h1 h2
    _ = Assn.block h (4 * mT + 4) := (Assn.block_add ..).symm
    _ = Assn.block h (4 * k) := by rw [show 4 * mT + 4 = 4 * k by wr_omega]
    _ ≤ Assn.block h (4 * k) * Assn.gc := Assn.le_mul_gc _

private theorem pack_adj1_pad (h k mT : ℕ) (hmT : mT + 1 = k) (G1 : ℕ → List ℕ) (hG1 : start G1 k = 2 * mT) :
    Assn.block h (4 * k) * Assn.adj (h + 4 * k) (h + 5 * k + 1) k G1 * Assn.free (h + 7 * k - 1) 1 ≤
      Assn.block h (7 * k) * Assn.gc := by
  have h3 : Assn.adj (h + 4 * k) (h + 5 * k + 1) k G1 ≤ Assn.block (h + 4 * k) (k + 1 + 2 * mT) := by
    unfold Assn.adj
    rw [show h + 5 * k + 1 = h + 4 * k + (k + 1) by wr_omega]
    calc Assn.list (h + 4 * k) (offsets k G1) * Assn.list (h + 4 * k + (k + 1)) (targets k G1)
        ≤ Assn.block (h + 4 * k) (k + 1) * Assn.block (h + 4 * k + (k + 1)) (2 * mT) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets k G1))
            (Assn.list_le_block (by rw [length_targets, hG1]))
      _ = Assn.block (h + 4 * k) (k + 1 + 2 * mT) := (Assn.block_add ..).symm
  have h4 : Assn.free (h + 7 * k - 1) 1 ≤ Assn.block (h + 7 * k - 1) 1 := by
    simpa [Assn.free] using Assn.list_le_block (a := h + 7 * k - 1) (l := List.replicate 1 0) (by simp)
  calc Assn.block h (4 * k) * Assn.adj (h + 4 * k) (h + 5 * k + 1) k G1 * Assn.free (h + 7 * k - 1) 1
      ≤ Assn.block h (4 * k) * Assn.block (h + 4 * k) (k + 1 + 2 * mT) * Assn.block (h + 7 * k - 1) 1 :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h3) h4
    _ = Assn.block h (4 * k + (k + 1 + 2 * mT)) * Assn.block (h + 7 * k - 1) 1 := by rw [← Assn.block_add]
    _ = Assn.block h (7 * k - 1) * Assn.block (h + (7 * k - 1)) 1 := by
        rw [show 4 * k + (k + 1 + 2 * mT) = 7 * k - 1 by wr_omega, show h + 7 * k - 1 = h + (7 * k - 1) by wr_omega]
    _ = Assn.block h (7 * k) := by rw [← Assn.block_add, show 7 * k - 1 + 1 = 7 * k by wr_omega]
    _ ≤ Assn.block h (7 * k) * Assn.gc := Assn.le_mul_gc _

private theorem pack_pairs_adj2 (h k : ℕ) (l2 : List ℕ) (G2 : ℕ → List ℕ) (hl2 : l2.length = 2 * k) :
    Assn.list (h + 10 * k) l2 * Assn.adj (h + 12 * k) (h + 12 * k + k + 1) k G2 ≤
      Assn.block (h + 10 * k) (3 * k + 1) * Assn.list (h + 13 * k + 1) (targets k G2) * Assn.gc := by
  unfold Assn.adj
  rw [show h + 12 * k + k + 1 = h + 13 * k + 1 by wr_omega, ← _root_.mul_assoc]
  refine le_trans (Assn.mul_le_mul_of_le ?_ le_rfl) (Assn.le_mul_gc _)
  calc Assn.list (h + 10 * k) l2 * Assn.list (h + 12 * k) (offsets k G2)
      ≤ Assn.block (h + 10 * k) (2 * k) * Assn.block (h + 10 * k + 2 * k) (k + 1) := by
        rw [show h + 10 * k + 2 * k = h + 12 * k by wr_omega]
        exact Assn.mul_le_mul_of_le (Assn.list_le_block hl2) (Assn.list_le_block (length_offsets k G2))
    _ = Assn.block (h + 10 * k) (3 * k + 1) := by
        rw [← Assn.block_add, show 2 * k + (k + 1) = 3 * k + 1 by wr_omega]

private theorem free_le_block_gc (a n : ℕ) :
    Assn.free a n ≤ Assn.block a n * Assn.gc := by
  simpa [Assn.free] using le_trans (Assn.list_le_block (a := a) (l := List.replicate n 0) (by simp)) (Assn.le_mul_gc _)

theorem rootTree_meets {w : ℕ} {p : Program} {f dblP adjP bfsP parP pairsP : ℕ}
    (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (rootTree dblP adjP bfsP parP pairsP))
    (hdbl : Meets w p dblP (doubleEdgesSpec.withCost fun E _ => 80 * E.length + 20))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length))
    (hbfs : Meets w p bfsP ((bfsSpec w).withCost fun x _ => bfsCost x.1 (start x.2.1 x.1)))
    (hpar : Meets w p parP (computeParentsSpec.withCost fun x _ => 80 * x.2.1.length + 30))
    (hpairs : Meets w p pairsP (makeDepthPairsSpec.withCost fun xs _ => 50 * xs.length + 20)) :
    Meets w p f (rootTreeSpec.withCost fun x _ => 900 * x.2.k + 500) := by
  have hadjF := adjBuild_meets_free hadj
  have hbfsF := bfs_meets_free hbfs
  sep_enter ⟨G, D⟩ with hD
  have hkpos : 0 < D.k := pos_k_of_isTreeDecomposition hD
  have hmT : D.treeEdges.length + 1 = D.k := length_treeEdges_of_isTreeDecomposition hD
  sep_words
  -- Split `free h (15 * k + 4)` into `free h (4 * mT)`, `free (h + 4 * mT) 4`, `free (h + 4 * k) (11 * k + 4)`
  sep_apply (show Assn.free h (15 * D.k + 4) ≤
      Assn.free h (4 * D.treeEdges.length) * Assn.free (h + 4 * D.treeEdges.length) 4 *
      Assn.free (h + 4 * D.k) (11 * D.k + 4) * Assn.gc by
    rw [show 15 * D.k + 4 = 4 * D.treeEdges.length + (4 + (11 * D.k + 4)) by wr_omega,
      Assn.free_add', Assn.free_add', show h + 4 * D.treeEdges.length + 4 = h + 4 * D.k by wr_omega,
      ← _root_.mul_assoc]
    exact Assn.le_mul_gc _)
  -- Step 1: `mT := kBags - 1` and `doubleEdges`
  sep_step
  sep_step
  -- Step 2: split `free (h + 4 * k)` for `adjBuild` #1
  sep_apply (show Assn.free (h + 4 * D.k) (11 * D.k + 4) ≤
      Assn.free (h + 4 * D.k) (D.k + 1 + 2 * D.treeEdges.length) *
      Assn.free (h + 7 * D.k - 1) 1 *
      Assn.free (h + 7 * D.k) (8 * D.k + 4) * Assn.gc by
    rw [show 11 * D.k + 4 = (D.k + 1 + 2 * D.treeEdges.length) + (1 + (8 * D.k + 4)) by wr_omega,
      Assn.free_add' (h + 4 * D.k) (D.k + 1 + 2 * D.treeEdges.length) (1 + (8 * D.k + 4)),
      show h + 4 * D.k + (D.k + 1 + 2 * D.treeEdges.length) = h + 7 * D.k - 1 by wr_omega,
      Assn.free_add' (h + 7 * D.k - 1) 1 (8 * D.k + 4),
      show h + 7 * D.k - 1 + 1 = h + 7 * D.k by wr_omega, ← _root_.mul_assoc]
    exact Assn.le_mul_gc _)
  have hdbl_len := length_doubleEdgeList D.treeEdges
  have hdbl_lt : ∀ e ∈ doubleEdgeList D.treeEdges, e.1 < D.k := by
    intro e he
    rcases mem_doubleEdgeList.mp he with h' | h'
    · exact (hD.1 _ h').1
    · exact (hD.1 _ h').2.1
  have hadj1_start : start (adjOf (doubleEdgeList D.treeEdges)) D.k = 2 * D.treeEdges.length := by
    rw [start_adjOf_eq hdbl_lt, hdbl_len]
  sep_step from (D.k, doubleEdgeList D.treeEdges)
  sep_apply pack_dbl_pad h D.k D.treeEdges.length hmT _ (length_edgeCells_double D.treeEdges)
  -- Step 3: split `free (h + 7 * k)` for `bfs`
  sep_apply (show Assn.free (h + 7 * D.k) (8 * D.k + 4) ≤
      Assn.free (h + 7 * D.k) (D.k + D.k) * Assn.free (h + 9 * D.k) (6 * D.k + 4) * Assn.gc by
    rw [show 8 * D.k + 4 = (D.k + D.k) + (6 * D.k + 4) by wr_omega,
      Assn.free_add', show h + 7 * D.k + (D.k + D.k) = h + 9 * D.k by wr_omega]
    exact Assn.le_mul_gc _)
  have hadj_lt : ∀ u < D.k, ∀ v ∈ adjOf (doubleEdgeList D.treeEdges) u, v < D.k :=
    fun _ _ _ hv => adjOf_doubleEdgeList_lt hD hv
  sep_step from (D.k, adjOf (doubleEdgeList D.treeEdges), 0)
  have hBlen : depthList.length = D.k := h_3.1
  sep_apply pack_adj1_pad h D.k D.treeEdges.length hmT _ hadj1_start
  -- Step 4: split `free (h + 9 * k)` for `computeParents`
  sep_apply (show Assn.free (h + 9 * D.k) (6 * D.k + 4) ≤
      Assn.free (h + 9 * D.k) D.k * Assn.free (h + 10 * D.k) (5 * D.k + 4) * Assn.gc by
    rw [show 6 * D.k + 4 = D.k + (5 * D.k + 4) by wr_omega,
      Assn.free_add', show h + 9 * D.k + D.k = h + 10 * D.k by wr_omega]
    exact Assn.le_mul_gc _)
  have hE_lt : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k := fun e he =>
    ⟨(hD.1 e he).1, (hD.1 e he).2.1⟩
  sep_step
  -- Step 5: split `free (h + 10 * k)` for `makeDepthPairs` and `adjBuild` #2
  sep_apply (show Assn.free (h + 10 * D.k) (5 * D.k + 4) ≤
      Assn.free (h + 10 * D.k) (2 * D.k) *
      Assn.free (h + 12 * D.k) (D.k + 1 + D.k) *
      Assn.free (h + 14 * D.k + 1) (D.k + 3) * Assn.gc by
    rw [show 5 * D.k + 4 = 2 * D.k + ((D.k + 1 + D.k) + (D.k + 3)) by wr_omega,
      Assn.free_add' (h + 10 * D.k) (2 * D.k) ((D.k + 1 + D.k) + (D.k + 3)),
      show h + 10 * D.k + 2 * D.k = h + 12 * D.k by wr_omega,
      Assn.free_add' (h + 12 * D.k) (D.k + 1 + D.k) (D.k + 3),
      show h + 12 * D.k + (D.k + 1 + D.k) = h + 14 * D.k + 1 by wr_omega, ← _root_.mul_assoc]
    exact Assn.le_mul_gc _)
  sep_step
  -- Step 6: `adjBuild` on `depthPairs`
  have hpairs_len := length_depthPairs D.k depthList
  have hpairs_lt : ∀ e ∈ depthPairs D.k depthList, e.1 < D.k := by
    intro e he
    simp only [depthPairs, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact (bfsDist_eq_path_length hD h_3 ⟨i, hi⟩).1
  sep_step from (D.k, depthPairs D.k depthList)
  · sep_apply pack_pairs_adj2 h D.k _ _ (by rw [length_edgeCells, hpairs_len]; wr_omega)
    sep_apply free_le_block_gc (h + 14 * D.k + 1) (D.k + 3)
    sep_run
    exact ⟨h_3, rfl, rfl⟩
  · rw [hBlen]

end MinorDecomp.Mso
