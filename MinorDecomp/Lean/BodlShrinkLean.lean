module

public import MinorDecomp.Lean.BodlShrinkMath
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.11: the new decomposition is lean and small

This file proves the two claims in the proof of Korhonen's Lemma 5.11 (`lem:leantdreducetotalsize`)
for `shrinkTD`, the decomposition that keeps the necessary nodes.

* `ShrinkOk.isLean`: if `D` is a `k`-lean tree decomposition of `G`, so is `shrinkTD`.
* `ShrinkOk.encode_le`: `shrinkTD` has at most `(k + 4)(|V(G)| + 1)` words.

The paper proves the first claim for one contraction at a time. Here all unnecessary nodes go at
once, so the proof works with the subtrees of the rooted tree. Each node `x` of `D` gets the node
`ridF x` of the new tree. Two adjacent nodes of `D` get equal or adjacent nodes
(`ShrinkOk.ridF_adj`), so walks of `D` give walks of the new tree.
-/

@[expose] public section

namespace MinorDecomp

open SimpleGraph

/-! ## Facts on trees -/

section TreeFacts

variable {V : Type*} {T : SimpleGraph V}

/-- A node reached from `u` without passing `c` lies on the side of `u`. -/
lemma mem_treeBranch_of_reach (hT : T.IsTree) {c u x : V} (hcu : T.Adj c u) (hu : u ≠ c)
    (hx : x ≠ c) (hr : (T.induce {j | j ≠ c}).Reachable ⟨u, hu⟩ ⟨x, hx⟩) :
    x ∈ treeBranch T c u := by
  obtain ⟨w⟩ := hr
  have hav : c ∉ (w.map (SimpleGraph.Embedding.induce {j : V | j ≠ c}).toHom).support := by
    intro hc
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hc
    obtain ⟨⟨z, hz⟩, _, hzc⟩ := hc
    exact hz hzc
  exact mem_treeBranch_of_walk_avoiding hT hcu (adj_mem_treeBranch hT hcu) _ hav

/-- Across the edge `cu`, the distance from the side of `u` to the side of `c` adds up. -/
lemma dist_across_edge (hT : T.IsTree) {c u x z : V} (hcu : T.Adj c u)
    (hx : x ∈ treeBranch T c u) (hz : z ∈ treeBranch T u c) :
    T.dist x u + 1 + T.dist c z = T.dist x z := by
  classical
  have hxc := dist_eq_add_one_of_mem_treeBranch hT hcu hx
  have h1 : T.dist x z ≤ T.dist x c + T.dist c z := hT.1.dist_triangle
  obtain ⟨P, -, hPl⟩ := hT.1.exists_path_of_dist x z
  have hc := (mem_support_of_walk_across_edge hT hcu.symm hx hz P).2
  have h2 := (P.takeUntil c hc).length_append (P.dropUntil c hc)
  rw [P.take_spec hc] at h2
  have h3 := SimpleGraph.dist_le (P.takeUntil c hc)
  have h4 := SimpleGraph.dist_le (P.dropUntil c hc)
  wr_omega

end TreeFacts

lemma TreeDecomp.isPathAdhesion_symm {D : TreeDecomp} {a b : Fin D.k} {A : Finset ℕ}
    (h : D.IsPathAdhesion a b A) : D.IsPathAdhesion b a A := by
  obtain ⟨p, hp, u, v, he, hA⟩ := h
  exact ⟨p.reverse, hp.reverse, u, v, by rw [Walk.edges_reverse, List.mem_reverse]; exact he, hA⟩

lemma sh_sum_le_add {l : List ℕ} {f g : ℕ → ℕ} {c : ℕ} (h : ∀ t ∈ l, f t ≤ g t + c) :
    (l.map f).sum ≤ (l.map g).sum + c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [Nat.mul_succ]
    wr_omega

lemma sh_length_le_sum {l : List ℕ} {g : ℕ → ℕ} (h : ∀ t ∈ l, 1 ≤ g t) :
    l.length ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    wr_omega

variable {G : Graph} {D : TreeDecomp} {ord par : List ℕ} {rid : ℕ → ℕ} {bo : ℕ → List ℕ} {k : ℕ}

namespace ShrinkOk

variable (h : ShrinkOk D ord par rid bo)
include h

/-- The node of the new tree that a node of `D` goes to. -/
def ridF (hT : D.tree.IsTree) (t : Fin D.k) : Fin (shrinkTD D ord par rid bo).k :=
  ⟨rid t.1, by rw [shrinkTD_k]; exact h.rid_lt hT t⟩

lemma bag_ridF (hT : D.tree.IsTree) (t : Fin D.k) :
    D.bag t.1 ⊆ (shrinkTD D ord par rid bo).bag (h.ridF hT t).1 := by
  obtain ⟨r, hr1, hr2, -, hr4⟩ := h.exists_rep hT t
  have hl := List.idxOf_lt_length_of_mem hr1
  change D.bag t.1 ⊆ (shrinkTD D ord par rid bo).bag (rid t.1)
  rw [hr2, shrinkTD_bag h hl, List.getElem_idxOf]
  exact hr4

lemma ridF_getElem (hT : D.tree.IsTree) {i : ℕ} (hi : i < (shNodes D ord par).length) :
    h.ridF hT ⟨(shNodes D ord par)[i], shNodes_lt h.rooted (List.getElem_mem hi)⟩ =
      ⟨i, by rw [shrinkTD_k]; exact hi⟩ :=
  Fin.ext (h.rid_getElem hi)

/-- A node and its parent go to equal or adjacent nodes. -/
lemma ridF_par (hT : D.tree.IsTree) {c : Fin D.k} (hc0 : c.1 ≠ 0) :
    h.ridF hT c = h.ridF hT (h.rooted.parFin c) ∨
      (shrinkTD D ord par rid bo).tree.Adj (h.ridF hT c) (h.ridF hT (h.rooted.parFin c)) := by
  by_cases hn : shNec D par c.1
  · right
    have hcN := (mem_shNodes h.rooted).mpr ⟨c.2, hn⟩
    exact h.adj_of_tail hT ((mem_shNodes_tail hT h.rooted).mpr ⟨hcN, hc0⟩) _ _
  · left
    exact Fin.ext (h.rid_up c.1 c.2 hn)

/-- Adjacent nodes go to equal or adjacent nodes. -/
lemma ridF_adj (hT : D.tree.IsTree) {x y : Fin D.k} (hxy : D.tree.Adj x y) :
    h.ridF hT x = h.ridF hT y ∨
      (shrinkTD D ord par rid bo).tree.Adj (h.ridF hT x) (h.ridF hT y) := by
  by_cases hy : y.1 = par.getD x.1 0
  · have hx0 : x.1 ≠ 0 := by
      intro h0
      rw [h0, h.rooted.par_zero] at hy
      exact hxy.ne (Fin.ext (by wr_omega))
    have : y = h.rooted.parFin x := Fin.ext hy
    subst this
    exact h.ridF_par hT hx0
  · obtain ⟨hy0, hyx⟩ := h.rooted.parFin_eq_of_adj_ne hT hxy hy
    have : x = h.rooted.parFin y := Fin.ext hyx.symm
    subst this
    rcases h.ridF_par hT hy0 with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm

/-! ## A tree decomposition -/

lemma reach_of_walk (hT : D.tree.IsTree) {v : ℕ} {x y : Fin D.k} (w : D.tree.Walk x y)
    (hw : ∀ z ∈ w.support, v ∈ D.bag z) :
    ((shrinkTD D ord par rid bo).tree.induce
      {i : Fin (shrinkTD D ord par rid bo).k | v ∈ (shrinkTD D ord par rid bo).bag i}).Reachable
      ⟨h.ridF hT x, h.bag_ridF hT x (hw x w.start_mem_support)⟩
      ⟨h.ridF hT y, h.bag_ridF hT y (hw y w.end_mem_support)⟩ := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b c hab w' ih =>
    have hb := hw b (by simp)
    have ih' := ih fun z hz => hw z (by simp [hz])
    refine Reachable.trans ?_ ih'
    rcases h.ridF_adj hT hab with h1 | h1
    · have : (⟨h.ridF hT a, h.bag_ridF hT a (hw a (by simp))⟩ :
          {i : Fin (shrinkTD D ord par rid bo).k | v ∈ (shrinkTD D ord par rid bo).bag i}) =
          ⟨h.ridF hT b, h.bag_ridF hT b hb⟩ := Subtype.ext h1
      rw [this]
    · exact Adj.reachable (G := (shrinkTD D ord par rid bo).tree.induce
        {i : Fin (shrinkTD D ord par rid bo).k | v ∈ (shrinkTD D ord par rid bo).bag i})
        (u := ⟨h.ridF hT a, h.bag_ridF hT a (hw a (by simp))⟩)
        (v := ⟨h.ridF hT b, h.bag_ridF hT b hb⟩) h1

theorem isTreeDecomposition (hD : D.IsTreeDecomposition G) :
    (shrinkTD D ord par rid bo).IsTreeDecomposition G := by
  have hT := hD.2.2.1
  have hR := h.rooted
  refine ⟨h.edges_valid hT, h.edges_nodup hT, h.isTree hT, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn
    rw [shrinkTD_k, shNodes_eq_cons hT hR, List.length_cons, Nat.add_eq_right,
      List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro t ht
    obtain ⟨htN, ht0⟩ := (mem_shNodes_tail hT hR).mp ht
    obtain ⟨htk, hnec⟩ := (mem_shNodes hR).mp htN
    have hE : D.bag t = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
      have := hD.2.2.2.2.1 ⟨t, htk⟩ v hv; wr_omega
    rcases hnec with h0 | h0
    · exact ht0 h0
    · exact h0 (by rw [hE]; exact Finset.empty_subset _)
  · intro i v hv
    have hi : i.1 < (shNodes D ord par).length := by rw [← shrinkTD_k]; exact i.2
    rw [shrinkTD_bag h hi] at hv
    exact hD.2.2.2.2.1 ⟨_, shNodes_lt hR (List.getElem_mem hi)⟩ v hv
  · intro v hv
    obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 v hv
    exact ⟨h.ridF hT t, h.bag_ridF hT t ht⟩
  · intro e he
    obtain ⟨t, h1, h2⟩ := hD.2.2.2.2.2.2.1 e he
    exact ⟨h.ridF hT t, h.bag_ridF hT t h1, h.bag_ridF hT t h2⟩
  · intro v hv
    rw [SimpleGraph.connected_iff]
    obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 v hv
    refine ⟨?_, ⟨⟨h.ridF hT t, h.bag_ridF hT t ht⟩⟩⟩
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hil : i.1 < (shNodes D ord par).length := by rw [← shrinkTD_k]; exact i.2
    have hjl : j.1 < (shNodes D ord par).length := by rw [← shrinkTD_k]; exact j.2
    have hi' : v ∈ D.bag (shNodes D ord par)[i.1] := by
      have := hi; simp only [Set.mem_ofPred_eq] at this; rwa [shrinkTD_bag h hil] at this
    have hj' : v ∈ D.bag (shNodes D ord par)[j.1] := by
      have := hj; simp only [Set.mem_ofPred_eq] at this; rwa [shrinkTD_bag h hjl] at this
    obtain ⟨w, hw⟩ := exists_walk_mem_bag hD hv
      (x := ⟨_, shNodes_lt hR (List.getElem_mem hil)⟩)
      (y := ⟨_, shNodes_lt hR (List.getElem_mem hjl)⟩) hi' hj'
    have hr := h.reach_of_walk hT w hw
    have e1 : h.ridF hT ⟨_, shNodes_lt hR (List.getElem_mem hil)⟩ = i :=
      (h.ridF_getElem hT hil).trans (Fin.eta i _)
    have e2 : h.ridF hT ⟨_, shNodes_lt hR (List.getElem_mem hjl)⟩ = j :=
      (h.ridF_getElem hT hjl).trans (Fin.eta j _)
    convert hr using 2 <;> first | exact e1.symm | exact e2.symm

/-! ## Adhesions -/

/-- The adhesion of the edge at a necessary node `t ≠ 0` is the adhesion of the edge from `t` to
its parent in `D`. -/
lemma adh_eq (hD : D.IsTreeDecomposition G) {t : ℕ} (ht : t ∈ (shNodes D ord par).tail) :
    (shrinkTD D ord par rid bo).bag (rid t) ∩
        (shrinkTD D ord par rid bo).bag (rid (par.getD t 0)) =
      D.bag t ∩ D.bag (par.getD t 0) := by
  have hT := hD.2.2.1
  have hR := h.rooted
  obtain ⟨htN, ht0⟩ := (mem_shNodes_tail hT hR).mp ht
  have htk := shNodes_lt hR htN
  wr_set u : Fin D.k := ⟨t, htk⟩
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := h.exists_rep hT (hR.parFin u)
  have hb1 : (shrinkTD D ord par rid bo).bag (rid t) = D.bag t := by
    rw [h.rid_nec t htN, shrinkTD_bag h (List.idxOf_lt_length_of_mem htN), List.getElem_idxOf]
  have hb2 : (shrinkTD D ord par rid bo).bag (rid (par.getD t 0)) = D.bag r := by
    change (shrinkTD D ord par rid bo).bag (rid (hR.parFin u).1) = _
    rw [hr2, shrinkTD_bag h (List.idxOf_lt_length_of_mem hr1), List.getElem_idxOf]
  rw [hb1, hb2]
  apply Finset.Subset.antisymm
  · intro v hv
    rw [Finset.mem_inter] at hv ⊢
    refine ⟨hv.1, ?_⟩
    have hvn := hD.2.2.2.2.1 u v hv.1
    obtain ⟨w, hw⟩ := exists_walk_mem_bag hD hvn (x := u) (y := r) hv.1 hv.2
    have hnot : ¬ hR.InSubtree u r := by
      intro hur
      have h1 := hR.idxOf_le_of_inSubtree hT hur
      have h2 := hR.idxOf_le_of_inSubtree hT hr3
      have h3 := hR.idxOf_par_lt (u := u) ht0
      wr_omega
    exact hw _ (hR.mem_support_of_exit hT (hR.inSubtree_self hT u) hnot w).2
  · intro v hv
    rw [Finset.mem_inter] at hv ⊢
    exact ⟨hv.1, hr4 hv.2⟩

theorem adh_lt (hlean : D.IsLean G k) :
    ∀ a b : Fin (shrinkTD D ord par rid bo).k, (shrinkTD D ord par rid bo).tree.Adj a b →
      ((shrinkTD D ord par rid bo).bag a ∩ (shrinkTD D ord par rid bo).bag b).card < k := by
  have hD := hlean.1
  have hT := hD.2.2.1
  intro a b hab
  obtain ⟨t, ht, hor⟩ := ShrinkOk.exists_of_adj hab
  obtain ⟨htN, ht0⟩ := (mem_shNodes_tail hT h.rooted).mp ht
  wr_set u : Fin D.k := ⟨t, shNodes_lt h.rooted htN⟩
  have hadh := hlean.2.1 u (h.rooted.parFin u) (h.rooted.adj_parFin ht0)
  have he := h.adh_eq hD ht
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, Finset.inter_comm, he]; exact hadh
  · rw [h1, h2, he]; exact hadh

/-! ## Leanness -/

/-- If `t₁` is below a node `c ≠ 0` and `t₂` is not, there is a necessary node `y ≠ 0` below `c`
and above `t₁`, not above `t₂`, whose adhesion to its parent lies in the adhesion of `c`. It is
the highest necessary node between `t₁` and `c`. -/
lemma exists_low (hT : D.tree.IsTree) {c t₁ t₂ : Fin D.k} (hc0 : c.1 ≠ 0)
    (h1N : t₁.1 ∈ shNodes D ord par) (h1 : h.rooted.InSubtree c t₁)
    (h2 : ¬ h.rooted.InSubtree c t₂) :
    ∃ y : Fin D.k, shNec D par y.1 ∧ y.1 ≠ 0 ∧ h.rooted.InSubtree y t₁ ∧
      ¬ h.rooted.InSubtree y t₂ ∧
      D.bag y.1 ∩ D.bag (par.getD y.1 0) ⊆ D.bag c.1 ∩ D.bag (par.getD c.1 0) := by
  classical
  have hR := h.rooted
  wr_set C := Finset.univ.filter fun x : Fin D.k =>
    shNec D par x.1 ∧ hR.InSubtree c x ∧ hR.InSubtree x t₁ with hC
  have ht1C : t₁ ∈ C := by
    rw [hC, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ((mem_shNodes hR).mp h1N).2, h1, hR.inSubtree_self hT t₁⟩
  obtain ⟨y, hyC, hymin⟩ := C.exists_min_image (fun x => ord.idxOf x.1) ⟨t₁, ht1C⟩
  rw [hC, Finset.mem_filter] at hyC
  obtain ⟨-, hyn, hcy, hyt⟩ := hyC
  have hy0 : y.1 ≠ 0 := fun h0 => hc0 (hR.eq_zero_of_inSubtree_zero hT h0 hcy)
  refine ⟨y, hyn, hy0, hyt, fun hy2 => h2 (hR.inSubtree_trans hT hcy hy2), ?_⟩
  by_cases hyc : y = c
  · rw [hyc]
  have hbet : ∀ z : Fin D.k, hR.InSubtree c z → hR.InSubtree z (hR.parFin y) →
      ¬ shNec D par z.1 := by
    intro z hz1 hz2 hzn
    have hzy := hR.inSubtree_trans hT hz2 (hR.inSubtree_par hT hy0)
    have hzt := hR.inSubtree_trans hT hzy hyt
    have h3 := hymin z (by rw [hC, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hzn, hz1, hzt⟩)
    have h4 := hR.idxOf_le_of_inSubtree hT hz2
    have h5 := hR.idxOf_par_lt hy0
    wr_omega
  have hup : ∀ z : Fin D.k, hR.InSubtree c z →
      (∀ z' : Fin D.k, hR.InSubtree c z' → hR.InSubtree z' z → ¬ shNec D par z'.1) →
      D.bag z.1 ⊆ D.bag c.1 := by
    intro z
    suffices H : ∀ m, ∀ z : Fin D.k, ord.idxOf z.1 = m → hR.InSubtree c z →
        (∀ z' : Fin D.k, hR.InSubtree c z' → hR.InSubtree z' z → ¬ shNec D par z'.1) →
        D.bag z.1 ⊆ D.bag c.1 from H _ z rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro z hm hcz hall
      by_cases hzc : z = c
      · rw [hzc]
      have hzn := hall z hcz (hR.inSubtree_self hT z)
      simp only [shNec, not_or, not_not] at hzn
      have hcp := hR.inSubtree_parFin_of_ne hT hcz hzc
      have hlt := hR.idxOf_par_lt hzn.1
      exact hzn.2.trans (ih _ (by wr_omega) _ rfl hcp fun z' h1' h2' =>
        hall z' h1' (hR.inSubtree_trans hT h2' (hR.inSubtree_par hT hzn.1)))
  have hpy := hR.inSubtree_parFin_of_ne hT hcy hyc
  have hb1 : D.bag (par.getD y.1 0) ⊆ D.bag c.1 := hup _ hpy hbet
  have hcn := hbet c (hR.inSubtree_self hT c) hpy
  simp only [shNec, not_or, not_not] at hcn
  intro v hv
  rw [Finset.mem_inter] at hv ⊢
  exact ⟨hb1 hv.2, hcn.2 (hb1 hv.2)⟩

/-- The core of leanness: if `t₁` is below `c ≠ 0` and `t₂` is not, the new tree has a
`(t₁, t₂)`-adhesion inside the adhesion of `c`. -/
lemma exists_pathAdh (hD : D.IsTreeDecomposition G) {c t₁ t₂ : Fin D.k} (hc0 : c.1 ≠ 0)
    (h1N : t₁.1 ∈ shNodes D ord par) (h1 : h.rooted.InSubtree c t₁) (h2 : ¬ h.rooted.InSubtree c t₂) :
    ∃ A, (shrinkTD D ord par rid bo).IsPathAdhesion (h.ridF hD.2.2.1 t₁) (h.ridF hD.2.2.1 t₂) A ∧
      A ⊆ D.bag c.1 ∩ D.bag (par.getD c.1 0) := by
  have hT := hD.2.2.1
  have hR := h.rooted
  have hT' := h.isTree hT
  obtain ⟨y, hyn, hy0, hyt, hyt2, hyA⟩ := h.exists_low hT hc0 h1N h1 h2
  have hyN := (mem_shNodes hR).mpr ⟨y.2, hyn⟩
  have hytl := (mem_shNodes_tail hT hR).mpr ⟨hyN, hy0⟩
  wr_set y' := h.ridF hT y
  wr_set r' := h.ridF hT (hR.parFin y)
  have hadj : (shrinkTD D ord par rid bo).tree.Adj y' r' := h.adj_of_tail hT hytl _ _
  -- nodes below `y` go to nodes below `y`, nodes not below `y` go to nodes not below `y`
  have hPin : ∀ x : Fin D.k, ¬ shNec D par x.1 → hR.InSubtree y x →
      hR.InSubtree y (hR.parFin x) := fun x hx hyx =>
    hR.inSubtree_parFin_of_ne hT hyx fun he => hx (he ▸ hyn)
  have hPout : ∀ x : Fin D.k, ¬ shNec D par x.1 → ¬ hR.InSubtree y x →
      ¬ hR.InSubtree y (hR.parFin x) := by
    intro x hx hyx hyp
    have hxy : x ≠ y := fun he => hyx (he ▸ hR.inSubtree_self hT y)
    exact hyx (hR.inSubtree_of_parFin hT hyp hxy fun h0 => hx (Or.inl h0))
  have hpy : ¬ hR.InSubtree y (hR.parFin y) := by
    intro hyp
    have h3 := hR.idxOf_le_of_inSubtree hT hyp
    have h4 := hR.idxOf_par_lt hy0
    wr_omega
  obtain ⟨q, hqN, hqy, hq⟩ := h.exists_rep_of _ hPout (hR.parFin y) hpy
  have hne1 : ∀ x : Fin D.k, hR.InSubtree y x → h.ridF hT x ≠ r' := by
    intro x hx he
    obtain ⟨s, hsN, hsy, hs⟩ := h.exists_rep_of _ hPin x hx
    have he' : rid x.1 = rid (hR.parFin y).1 := congrArg Fin.val he
    rw [hs, hq] at he'
    have := (List.idxOf_inj hsN).mp he'
    exact hqy (Fin.ext this ▸ hsy)
  have hne2 : ∀ x : Fin D.k, ¬ hR.InSubtree y x → h.ridF hT x ≠ y' := by
    intro x hx he
    obtain ⟨s, hsN, hsy, hs⟩ := h.exists_rep_of _ hPout x hx
    have he' : rid x.1 = rid y.1 := congrArg Fin.val he
    rw [hs, h.rid_nec _ hyN] at he'
    have := (List.idxOf_inj hsN).mp he'
    exact hsy (Fin.ext this ▸ hR.inSubtree_self hT y)
  -- walks inside and outside the subtree of `y`
  have hW1 : ∀ x : Fin D.k, (hx : hR.InSubtree y x) →
      ((shrinkTD D ord par rid bo).tree.induce {j | j ≠ r'}).Reachable
        ⟨h.ridF hT x, hne1 x hx⟩ ⟨y', hne1 y (hR.inSubtree_self hT y)⟩ := by
    intro x
    suffices H : ∀ m, ∀ x : Fin D.k, ord.idxOf x.1 = m → (hx : hR.InSubtree y x) →
        ((shrinkTD D ord par rid bo).tree.induce {j | j ≠ r'}).Reachable
          ⟨h.ridF hT x, hne1 x hx⟩ ⟨y', hne1 y (hR.inSubtree_self hT y)⟩ from H _ x rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hm hx
      by_cases hxy : x = y
      · subst hxy; exact Reachable.refl _
      have hx0 : x.1 ≠ 0 := fun h0 => hy0 (hR.eq_zero_of_inSubtree_zero hT h0 hx)
      have hpx := hR.inSubtree_parFin_of_ne hT hx hxy
      have hlt := hR.idxOf_par_lt hx0
      have ih' := ih _ (by wr_omega) _ rfl hpx
      rcases h.ridF_par hT hx0 with he | he
      · have : (⟨h.ridF hT x, hne1 x hx⟩ : {j | j ≠ r'}) =
            ⟨h.ridF hT (hR.parFin x), hne1 _ hpx⟩ := Subtype.ext he
        rw [this]; exact ih'
      · exact (Adj.reachable (G := (shrinkTD D ord par rid bo).tree.induce {j | j ≠ r'})
          (u := ⟨h.ridF hT x, hne1 x hx⟩) (v := ⟨h.ridF hT (hR.parFin x), hne1 _ hpx⟩)
          he).trans ih'
  have h0k := RootedOrder.k_pos hT
  have hW2 : ∀ x : Fin D.k, (hx : ¬ hR.InSubtree y x) →
      ((shrinkTD D ord par rid bo).tree.induce {j | j ≠ y'}).Reachable
        ⟨h.ridF hT x, hne2 x hx⟩
        ⟨h.ridF hT ⟨0, h0k⟩, hne2 ⟨0, h0k⟩ fun h0 => hy0
          (hR.eq_zero_of_inSubtree_zero hT rfl h0)⟩ := by
    intro x
    suffices H : ∀ m, ∀ x : Fin D.k, ord.idxOf x.1 = m → (hx : ¬ hR.InSubtree y x) →
        ((shrinkTD D ord par rid bo).tree.induce {j | j ≠ y'}).Reachable
          ⟨h.ridF hT x, hne2 x hx⟩
          ⟨h.ridF hT ⟨0, h0k⟩, hne2 ⟨0, h0k⟩ fun h0 => hy0
            (hR.eq_zero_of_inSubtree_zero hT rfl h0)⟩ from H _ x rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hm hx
      by_cases hx0 : x.1 = 0
      · have : x = ⟨0, h0k⟩ := Fin.ext hx0
        subst this; exact Reachable.refl _
      have hpx : ¬ hR.InSubtree y (hR.parFin x) := by
        intro hyp
        have hxy : x ≠ y := fun he => hx (he ▸ hR.inSubtree_self hT y)
        exact hx (hR.inSubtree_of_parFin hT hyp hxy hx0)
      have hlt := hR.idxOf_par_lt hx0
      have ih' := ih _ (by wr_omega) _ rfl hpx
      rcases h.ridF_par hT hx0 with he | he
      · have : (⟨h.ridF hT x, hne2 x hx⟩ : {j | j ≠ y'}) =
            ⟨h.ridF hT (hR.parFin x), hne2 _ hpx⟩ := Subtype.ext he
        rw [this]; exact ih'
      · exact (Adj.reachable (G := (shrinkTD D ord par rid bo).tree.induce {j | j ≠ y'})
          (u := ⟨h.ridF hT x, hne2 x hx⟩) (v := ⟨h.ridF hT (hR.parFin x), hne2 _ hpx⟩)
          he).trans ih'
  have hs1 : h.ridF hT t₁ ∈ treeBranch (shrinkTD D ord par rid bo).tree r' y' :=
    mem_treeBranch_of_reach hT' hadj.symm _ _ (hW1 t₁ hyt).symm
  have hs2 : h.ridF hT t₂ ∈ treeBranch (shrinkTD D ord par rid bo).tree y' r' :=
    mem_treeBranch_of_reach hT' hadj _ _ ((hW2 _ hpy).trans (hW2 t₂ hyt2).symm)
  refine ⟨(shrinkTD D ord par rid bo).bag y' ∩ (shrinkTD D ord par rid bo).bag r', ?_, ?_⟩
  · exact (TreeDecomp.isPathAdhesion_iff _ hT' _ _ _).mpr
      ⟨y', r', hadj, dist_across_edge hT' hadj.symm hs1 hs2, rfl⟩
  · have he := h.adh_eq hD hytl
    change (shrinkTD D ord par rid bo).bag (rid y.1) ∩
      (shrinkTD D ord par rid bo).bag (rid (par.getD y.1 0)) ⊆ _
    rw [he]
    exact hyA

theorem isLean (hlean : D.IsLean G k) : (shrinkTD D ord par rid bo).IsLean G k := by
  have hD := hlean.1
  have hT := hD.2.2.1
  have hR := h.rooted
  refine ⟨h.isTreeDecomposition hD, h.adh_lt hlean, ?_⟩
  intro i₁ i₂ X₁ X₂ hX₁ hX₂ S hS hcard
  have hl₁ : i₁.1 < (shNodes D ord par).length := by rw [← shrinkTD_k]; exact i₁.2
  have hl₂ : i₂.1 < (shNodes D ord par).length := by rw [← shrinkTD_k]; exact i₂.2
  wr_set t₁ : Fin D.k := ⟨_, shNodes_lt hR (List.getElem_mem hl₁)⟩
  wr_set t₂ : Fin D.k := ⟨_, shNodes_lt hR (List.getElem_mem hl₂)⟩
  have e₁ : h.ridF hT t₁ = i₁ := h.ridF_getElem hT hl₁
  have e₂ : h.ridF hT t₂ = i₂ := h.ridF_getElem hT hl₂
  rw [shrinkTD_bag h hl₁] at hX₁
  rw [shrinkTD_bag h hl₂] at hX₂
  obtain ⟨A, ⟨p, hp, u, w, he, rfl⟩, hAc⟩ := hlean.2.2 t₁ t₂ X₁ X₂ hX₁ hX₂ S hS hcard
  obtain ⟨huw, hsides⟩ := edge_mem_path_sides hT hp he
  have h1N : t₁.1 ∈ shNodes D ord par := List.getElem_mem hl₁
  have h2N : t₂.1 ∈ shNodes D ord par := List.getElem_mem hl₂
  -- `c` is the lower end of the edge `uw`
  have key : ∀ c : Fin D.k, c.1 ≠ 0 →
      ((hR.InSubtree c t₁ ∧ ¬ hR.InSubtree c t₂) ∨ (hR.InSubtree c t₂ ∧ ¬ hR.InSubtree c t₁)) →
      (D.bag c.1 ∩ D.bag (par.getD c.1 0)).card ≤ S.card →
      ∃ A, (shrinkTD D ord par rid bo).IsPathAdhesion i₁ i₂ A ∧ A.card ≤ S.card := by
    intro c hc0 hc hcS
    rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨A, hA, hAs⟩ := h.exists_pathAdh hD hc0 h1N ha hb
      rw [e₁, e₂] at hA
      exact ⟨A, hA, (Finset.card_le_card hAs).trans hcS⟩
    · obtain ⟨A, hA, hAs⟩ := h.exists_pathAdh hD hc0 h2N ha hb
      rw [e₁, e₂] at hA
      exact ⟨A, TreeDecomp.isPathAdhesion_symm hA, (Finset.card_le_card hAs).trans hcS⟩
  by_cases hw : w.1 = par.getD u.1 0
  · have hu0 : u.1 ≠ 0 := by
      intro h0; rw [h0, hR.par_zero] at hw; exact huw.ne (Fin.ext (by wr_omega))
    have hwu : w = hR.parFin u := Fin.ext hw
    subst hwu
    refine key u hu0 ?_ hAc
    rcases hsides with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨Or.inr ha, fun hc => notMem_treeBranch_symm hb (hc.resolve_left hu0)⟩
    · exact Or.inr ⟨Or.inr hb, fun hc => notMem_treeBranch_symm ha (hc.resolve_left hu0)⟩
  · obtain ⟨hw0, hwu⟩ := hR.parFin_eq_of_adj_ne hT huw hw
    have hu : u = hR.parFin w := Fin.ext hwu.symm
    subst hu
    refine key w hw0 ?_ (by rw [Finset.inter_comm]; exact hAc)
    rcases hsides with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨Or.inr hb, fun hc => notMem_treeBranch_symm ha (hc.resolve_left hw0)⟩
    · exact Or.inl ⟨Or.inr ha, fun hc => notMem_treeBranch_symm hb (hc.resolve_left hw0)⟩

end ShrinkOk

/-! ## Size -/

/-- The vertices whose highest node is `t`: the root bag for the root, and the bag minus the
parent bag for other nodes. -/
def shTop (D : TreeDecomp) (par : List ℕ) (t : ℕ) : Finset ℕ :=
  if t = 0 then D.bag t else D.bag t \ D.bag (par.getD t 0)

lemma bag_of_mem_shTop {t v : ℕ} (hv : v ∈ shTop D par t) : v ∈ D.bag t := by
  unfold shTop at hv
  split_ifs at hv
  · exact hv
  · exact (Finset.mem_sdiff.mp hv).1

/-- Each vertex has one highest node. -/
lemma shTop_disjoint (hD : D.IsTreeDecomposition G) (hR : RootedOrder D ord par)
    {s t : Fin D.k} (hst : s ≠ t) : Disjoint (shTop D par s.1) (shTop D par t.1) := by
  have hT := hD.2.2.1
  rw [Finset.disjoint_left]
  intro v hvs hvt
  have key : ∀ a b : Fin D.k, v ∈ shTop D par a.1 → v ∈ shTop D par b.1 →
      hR.InSubtree a b := by
    intro a b ha hb
    by_contra hn
    have ha0 : a.1 ≠ 0 := fun h0 => hn (Or.inl h0)
    simp only [shTop, ha0, ↓reduceIte, Finset.mem_sdiff] at ha
    have hvn := hD.2.2.2.2.1 a v ha.1
    obtain ⟨w, hw⟩ := exists_walk_mem_bag hD hvn (x := a) (y := b) ha.1 (bag_of_mem_shTop hb)
    exact ha.2 (hw _ (hR.mem_support_of_exit hT (hR.inSubtree_self hT a) hn w).2)
  have h1 := hR.idxOf_lt_of_inSubtree hT (key s t hvs hvt) (Ne.symm hst)
  have h2 := hR.idxOf_lt_of_inSubtree hT (key t s hvt hvs) hst
  wr_omega

lemma shTop_sum_le (hD : D.IsTreeDecomposition G) (hR : RootedOrder D ord par) :
    ((shNodes D ord par).map fun t => (shTop D par t).card).sum ≤ G.n := by
  classical
  rw [← List.sum_toFinset _ (shNodes_nodup hR), ← Finset.card_biUnion]
  · calc ((shNodes D ord par).toFinset.biUnion fun t => shTop D par t).card
        ≤ (Finset.range G.n).card := by
          apply Finset.card_le_card
          intro v hv
          rw [Finset.mem_biUnion] at hv
          obtain ⟨t, ht, hv⟩ := hv
          have htk := shNodes_lt hR (List.mem_toFinset.mp ht)
          exact Finset.mem_range.mpr (hD.2.2.2.2.1 ⟨t, htk⟩ v (bag_of_mem_shTop hv))
      _ = G.n := Finset.card_range _
  · intro s hs t ht hst
    have hsk := shNodes_lt hR (List.mem_toFinset.mp hs)
    have htk := shNodes_lt hR (List.mem_toFinset.mp ht)
    exact shTop_disjoint hD hR (s := ⟨s, hsk⟩) (t := ⟨t, htk⟩)
      fun he => hst (congrArg Fin.val he)

lemma sh_length_flatMap (l : List ℕ) (bo : ℕ → List ℕ) :
    ((l.map bo).flatMap encList).length = (l.map fun t => (bo t).length).sum + l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, ih, encList,
      List.length_cons, List.sum_cons]
    wr_omega

lemma sh_length_encPairs (ps : List (ℕ × ℕ)) : (encPairs ps).length = ps.length + ps.length + 1 := by
  induction ps with
  | nil => simp [encPairs]
  | cons p ps ih => simp [encPairs] at ih ⊢; wr_omega

namespace ShrinkOk

variable (h : ShrinkOk D ord par rid bo)
include h

/-- **The size of `shrinkTD`.** It has at most `|V(G)| + 1` nodes, and its bags have at most
`|V(G)| + (k - 1)(|V(G)| + 1)` vertices in all. -/
theorem encode_le (hlean : D.IsLean G k) :
    (shrinkTD D ord par rid bo).encode.length ≤ (k + 4) * (G.n + 1) := by
  have hD := hlean.1
  have hT := hD.2.2.1
  have hR := h.rooted
  have hc := shNodes_eq_cons hT hR
  have hsum := shTop_sum_le hD hR
  -- the number of nodes
  have hone : ∀ t ∈ (shNodes D ord par).tail, 1 ≤ (shTop D par t).card := by
    intro t ht
    obtain ⟨htN, ht0⟩ := (mem_shNodes_tail hT hR).mp ht
    obtain ⟨-, hn⟩ := (mem_shNodes hR).mp htN
    have hn' := hn.resolve_left ht0
    simp only [shTop, ht0, ↓reduceIte]
    exact Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hn')
  have htl := sh_length_le_sum hone
  have hsum' : (shTop D par 0).card + ((shNodes D ord par).tail.map fun t =>
      (shTop D par t).card).sum ≤ G.n := by
    rw [hc] at hsum; simpa using hsum
  -- the bags
  have hbag : ∀ t ∈ shNodes D ord par, (bo t).length ≤ (shTop D par t).card + (k - 1) := by
    intro t ht
    have htk := shNodes_lt hR ht
    rw [← List.toFinset_card_of_nodup (h.nodup t htk), h.bag t htk]
    by_cases ht0 : t = 0
    · simp only [shTop, ht0, ↓reduceIte]; wr_omega
    · simp only [shTop, ht0, ↓reduceIte]
      have hadh := hlean.2.1 ⟨t, htk⟩ (hR.parFin ⟨t, htk⟩) (hR.adj_parFin (u := ⟨t, htk⟩) ht0)
      have := Finset.card_inter_add_card_sdiff (D.bag t) (D.bag (par.getD t 0))
      change (D.bag t ∩ D.bag (par.getD t 0)).card < k at hadh
      wr_omega
  have hbs := sh_sum_le_add hbag
  have hEnc : (shrinkTD D ord par rid bo).encode.length =
      1 + (((shNodes D ord par).map fun t => (bo t).length).sum + (shNodes D ord par).length) +
        ((shNodes D ord par).tail.length + (shNodes D ord par).tail.length + 1) := by
    simp only [TreeDecomp.encode, List.length_append, encLists, List.length_cons, shrinkTD,
      sh_length_flatMap, sh_length_encPairs, List.length_map]
    wr_omega
  have hK : (shNodes D ord par).length = (shNodes D ord par).tail.length + 1 := by
    rw [hc]; simp
  have hsN : ((shNodes D ord par).map fun t => (shTop D par t).card).sum =
      (shTop D par 0).card + ((shNodes D ord par).tail.map fun t => (shTop D par t).card).sum := by
    conv_lhs => rw [hc]
    simp
  have hm1 : (k - 1) * (shNodes D ord par).length ≤ (k - 1) * (G.n + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have hm2 : (k - 1) * (G.n + 1) ≤ k * (G.n + 1) := Nat.mul_le_mul_right _ (Nat.sub_le k 1)
  have hm3 : (k + 4) * (G.n + 1) = k * (G.n + 1) + 4 * (G.n + 1) := by ring
  rw [hEnc]
  wr_omega

end ShrinkOk

end MinorDecomp
