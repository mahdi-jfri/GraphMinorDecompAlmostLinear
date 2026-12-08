module

public import MinorDecomp.Lean.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Balancing marked vertices (`balancing_marked`) and Lemma 5.3 (`lemma_5_3_certificate`)

This file proves the remaining two results of Section 5 ("A linkage condition on the bags") of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

* `balancing_marked` ("Balancing marked vertices"): if `Z` lies in one bag of an
  `h`-lean decomposition of `J`, and `D` is a tree decomposition of an induced subgraph `J[U]`
  containing `Z` in which every omitted component has all its neighbours in one bag, then any
  centroid bag `S` of `D` for unit marks on `Z` has order at least `min h ⌈|Z|/3⌉ = min h ((|Z|+2)/3)`.
  The proof follows the paper step by step: complete each omitted component's neighbourhood `N_J(C)`
  in its bag, shortcut paths of `J - S` between marks through these cliques to show each component
  of `J - S` has at most `|Z|/2` marks, and when `|Z| > 3s` pick a component with `> s` marks or
  collect components until first exceeding `s` (giving at most `max{|Z|/2, 2s} < |Z| - s` marks)
  and apply `lean_side`.
* `lemma_5_3_certificate` and `lemma_5_3_dichotomy` (Lemma 5.3, Width test): if a
  `(w + 2)`-lean decomposition of `G` has a bag of order strictly greater than `B₀(w) = 3(w + 1)`,
  then every tree decomposition of `G` has a bag of order at least `w + 2`, certifying `tw(G) > w`.
-/

public section

namespace MinorDecomp

/-! ## Mark weights and the clique-completed induced subgraph -/

/-- Unit weight on the marked set `Z`: `1` on `Z` and `0` outside `Z`. -/
def markWt (Z : Finset ℕ) (v : ℕ) : ℕ :=
  if v ∈ Z then 1 else 0

lemma sum_markWt_eq_card_inter (A Z : Finset ℕ) :
    ∑ v ∈ A, markWt Z v = (A ∩ Z).card := by
  classical
  unfold markWt
  rw [Finset.sum_boole]
  have h : A.filter (· ∈ Z) = A ∩ Z := by
    ext v; simp [Finset.mem_filter, Finset.mem_inter]
  rw [h]
  simp

lemma sum_markWt_eq_card_of_subset {U Z : Finset ℕ} (hZU : Z ⊆ U) :
    ∑ v ∈ U, markWt Z v = Z.card := by
  rw [sum_markWt_eq_card_inter, Finset.inter_eq_right.mpr hZU]

/-- The induced subgraph `J[U]` together with a clique on `N_J(C)` for every omitted component `C`
of `J - U` (Section 5, "Balancing marked vertices": "Completing each `N_J(C)` in its bag preserves
the decomposition"). -/
@[expose] def completedGraph (J : Graph) (U : Finset ℕ) : SimpleGraph ℕ where
  Adj a b := a ≠ b ∧ a ∈ U ∧ b ∈ U ∧
    (J.adj.Adj a b ∨
      ∃ (w₁ : ℕ) (hw₁ : w₁ < J.n ∧ w₁ ∉ U) (w₂ : ℕ) (hw₂ : w₂ < J.n ∧ w₂ ∉ U),
        (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ U}).Reachable ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ∧
        J.adj.Adj w₁ a ∧ J.adj.Adj w₂ b)
  symm := ⟨fun _ _ ⟨hne, ha, hb, h⟩ =>
    ⟨hne.symm, hb, ha, h.imp J.adj.adj_symm fun ⟨w₁, hw₁, w₂, hw₂, hr, h1, h2⟩ =>
      ⟨w₂, hw₂, w₁, hw₁, hr.symm, h2, h1⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Every edge of `completedGraph J U` inside `U` is covered by some bag of `D` whenever `D` is a
tree decomposition of `J[U]` and every omitted component has its neighbours in one bag. -/
lemma completedGraph_edge_covered {J : Graph} {U : Finset ℕ} {D : TreeDecomp}
    (hD : D.IsInducedTreeDecomp J U) (homit : OmittedComponentsInBag J U D)
    {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U) (hab : (completedGraph J U).Adj a b) :
    ∃ t : Fin D.k, a ∈ D.bag t ∧ b ∈ D.bag t := by
  rcases hab.2.2.2 with hJ | ⟨w₁, hw₁, w₂, hw₂, hr, h1, h2⟩
  · exact hD.2.2.2.2.2.2.1 a ha b hb hJ
  · obtain ⟨t, ht⟩ := homit w₁ hw₁
    exact ⟨t,
      ht a ha ⟨w₁, hw₁, SimpleGraph.Reachable.refl _, h1⟩,
      ht b hb ⟨w₂, hw₂, hr, h2⟩⟩

/-! ## Shortcutting excursions through omitted components -/

/-- Along a walk in `J - S` starting outside `U` and ending in `U`, extract the first re-entry
into `U`: the preceding vertex `w_last` is reachable from the start within `J - U`, is adjacent to
the entry vertex `z ∈ U`, and the remaining suffix has strictly smaller length. -/
private lemma first_entry_in_U {J : Graph} {U S : Finset ℕ}
    {a y : {v : ℕ // v < J.n ∧ v ∉ S}}
    (ha_notU : a.1 ∉ U) (hyU : y.1 ∈ U)
    (q : (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ S}).Walk a y) :
    ∃ (w_last z : {v : ℕ // v < J.n ∧ v ∉ S}) (hw_last : w_last.1 ∉ U) (_ : z.1 ∈ U)
      (q_tail : (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ S}).Walk z y),
      (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ U}).Reachable
        ⟨a.1, a.2.1, ha_notU⟩ ⟨w_last.1, w_last.2.1, hw_last⟩ ∧
      J.adj.Adj w_last.1 z.1 ∧ q_tail.length < q.length := by
  induction q with
  | nil => exact absurd hyU ha_notU
  | @cons u v d huv q' ih =>
    by_cases hvU : v.1 ∈ U
    · exact ⟨u, v, ha_notU, hvU, q', SimpleGraph.Reachable.refl _, huv, Nat.lt_succ_self _⟩
    · obtain ⟨w_last, z, hw_last, hzU, q_tail, hr, hadj, hlen⟩ := ih hvU hyU
      have hstep : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ U}).Adj
          ⟨u.1, u.2.1, ha_notU⟩ ⟨v.1, v.2.1, hvU⟩ := huv
      exact ⟨w_last, z, hw_last, hzU, q_tail,
        hstep.reachable.trans hr, hadj, Nat.lt_succ_of_lt hlen⟩

/-- Any walk in `J - S` between two vertices of `U \ S` can be shortcut through the cliques
`N_J(C)` of omitted components to give reachability in `(completedGraph J U) - S`
(Section 5). -/
private lemma shortcut_walk_avoiding_bag {J : Graph} {U S : Finset ℕ}
    {x y : {v : ℕ // v < J.n ∧ v ∉ S}} (hxU : x.1 ∈ U) (hyU : y.1 ∈ U)
    (p : (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ S}).Walk x y) :
    ((completedGraph J U).induce {v : ℕ | v ∈ U ∧ v ∉ S}).Reachable
      ⟨x.1, hxU, x.2.2⟩ ⟨y.1, hyU, y.2.2⟩ := by
  suffices h : ∀ n : ℕ, ∀ x : {v : ℕ // v < J.n ∧ v ∉ S}, ∀ hxU : x.1 ∈ U,
      ∀ p : (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ S}).Walk x y, p.length ≤ n →
      ((completedGraph J U).induce {v : ℕ | v ∈ U ∧ v ∉ S}).Reachable
        ⟨x.1, hxU, x.2.2⟩ ⟨y.1, hyU, y.2.2⟩ by
    exact h p.length x hxU p le_rfl
  intro n
  induction n with
  | zero =>
    intro x hxU p hlen
    cases p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro x hxU p hlen
    cases p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons _ v₁ _ hxv₁ q =>
      simp only [SimpleGraph.Walk.length_cons] at hlen
      by_cases hv₁U : v₁.1 ∈ U
      · have hadj : ((completedGraph J U).induce {v : ℕ | v ∈ U ∧ v ∉ S}).Adj
            ⟨x.1, hxU, x.2.2⟩ ⟨v₁.1, hv₁U, v₁.2.2⟩ :=
          ⟨J.adj.ne_of_adj hxv₁, hxU, hv₁U, Or.inl hxv₁⟩
        exact hadj.reachable.trans (ih v₁ hv₁U q (by omega))
      · obtain ⟨w_last, z, hw_last, hzU, q_tail, hr, hadj_wz, hq_lt⟩ :=
          first_entry_in_U hv₁U hyU q
        have hzy := ih z hzU q_tail (by omega)
        by_cases hxz : x.1 = z.1
        · have heq : (⟨x.1, hxU, x.2.2⟩ : {v : ℕ // v ∈ U ∧ v ∉ S}) = ⟨z.1, hzU, z.2.2⟩ :=
            Subtype.ext hxz
          exact heq ▸ hzy
        · have hadj : ((completedGraph J U).induce {v : ℕ | v ∈ U ∧ v ∉ S}).Adj
              ⟨x.1, hxU, x.2.2⟩ ⟨z.1, hzU, z.2.2⟩ :=
            ⟨hxz, hxU, hzU, Or.inr ⟨v₁.1, ⟨v₁.2.1, hv₁U⟩, w_last.1, ⟨w_last.2.1, hw_last⟩,
              hr, hxv₁.symm, hadj_wz⟩⟩
          exact hadj.reachable.trans hzy

/-- A reachability class inside an induced subgraph of `H` is itself connected as an induced
subgraph of `H`. -/
private lemma connected_reachable_class {H : SimpleGraph ℕ} {P : ℕ → Prop}
    {x₀ : {v : ℕ // P v}} {M : Finset ℕ}
    (hM : ∀ v, v ∈ M ↔ ∃ hv : P v, (H.induce {u | P u}).Reachable x₀ ⟨v, hv⟩) :
    (H.induce (M : Set ℕ)).Connected := by
  have hx₀M : x₀.1 ∈ M := (hM x₀.1).mpr ⟨x₀.2, SimpleGraph.Reachable.refl _⟩
  have hlift : ∀ {a b : {v : ℕ // P v}} (ha : (H.induce {u | P u}).Reachable x₀ a)
      (w : (H.induce {u | P u}).Walk a b),
      (H.induce (M : Set ℕ)).Reachable
        ⟨a.1, (hM a.1).mpr ⟨a.2, ha⟩⟩
        ⟨b.1, (hM b.1).mpr ⟨b.2, ha.trans w.reachable⟩⟩ := by
    intro a b ha w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v d huv w' ih =>
      have hv : (H.induce {x | P x}).Reachable x₀ v := ha.trans huv.reachable
      have hstep : (H.induce (M : Set ℕ)).Adj
          ⟨u.1, (hM u.1).mpr ⟨u.2, ha⟩⟩ ⟨v.1, (hM v.1).mpr ⟨v.2, hv⟩⟩ := huv
      exact hstep.reachable.trans (ih hv)
  refine { preconnected := fun a b => ?_, nonempty := ⟨⟨x₀.1, hx₀M⟩⟩ }
  obtain ⟨haP, hra⟩ := (hM a.1).mp a.2
  obtain ⟨hbP, hrb⟩ := (hM b.1).mp b.2
  obtain ⟨w⟩ := hra.symm.trans hrb
  exact hlift hra w

/-! ## Connected components of `J - S` and component collection -/

/-- The connected component of `v₀` in `J - S` (empty if `v₀ ∉ V(J) \ S`). -/
private noncomputable def compAvoiding (J : Graph) (S : Finset ℕ) (v₀ : ℕ) : Finset ℕ :=
  letI := Classical.decPred (fun v => ∃ (hv₀ : v₀ < J.n ∧ v₀ ∉ S) (hv : v < J.n ∧ v ∉ S),
    (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ S}).Reachable ⟨v₀, hv₀⟩ ⟨v, hv⟩)
  (Finset.range J.n).filter (fun v => ∃ (hv₀ : v₀ < J.n ∧ v₀ ∉ S) (hv : v < J.n ∧ v ∉ S),
    (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ S}).Reachable ⟨v₀, hv₀⟩ ⟨v, hv⟩)

private lemma mem_compAvoiding_iff {J : Graph} {S : Finset ℕ} {v₀ v : ℕ} :
    v ∈ compAvoiding J S v₀ ↔
      ∃ (hv₀ : v₀ < J.n ∧ v₀ ∉ S) (hv : v < J.n ∧ v ∉ S),
        (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ S}).Reachable ⟨v₀, hv₀⟩ ⟨v, hv⟩ := by
  classical
  unfold compAvoiding
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.choose_spec.choose.1, h⟩⟩

private lemma self_mem_compAvoiding {J : Graph} {S : Finset ℕ} {v₀ : ℕ}
    (hv₀ : v₀ ∈ Finset.range J.n \ S) : v₀ ∈ compAvoiding J S v₀ := by
  rw [Finset.mem_sdiff, Finset.mem_range] at hv₀
  exact mem_compAvoiding_iff.mpr ⟨hv₀, hv₀, SimpleGraph.Reachable.refl _⟩

private lemma compAvoiding_subset {J : Graph} {S : Finset ℕ} (v₀ : ℕ) :
    compAvoiding J S v₀ ⊆ Finset.range J.n \ S := by
  intro v hv
  obtain ⟨_, hv', _⟩ := mem_compAvoiding_iff.mp hv
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv'.1, hv'.2⟩

private lemma compAvoiding_eq_of_mem {J : Graph} {S : Finset ℕ} {v₀ v₁ : ℕ}
    (h : v₁ ∈ compAvoiding J S v₀) : compAvoiding J S v₁ = compAvoiding J S v₀ := by
  obtain ⟨hv₀, hv₁, hr⟩ := mem_compAvoiding_iff.mp h
  ext u
  simp only [mem_compAvoiding_iff]
  exact ⟨fun ⟨_, hu, hr'⟩ => ⟨hv₀, hu, hr.trans hr'⟩,
         fun ⟨_, hu, hr'⟩ => ⟨hv₁, hu, hr.symm.trans hr'⟩⟩

private lemma compAvoiding_adj_mem {J : Graph} {S : Finset ℕ} {v₀ a b : ℕ}
    (ha : a ∈ compAvoiding J S v₀) (hb_lt : b < J.n) (hbS : b ∉ S) (hab : J.adj.Adj a b) :
    b ∈ compAvoiding J S v₀ := by
  obtain ⟨hv₀, ha', hr⟩ := mem_compAvoiding_iff.mp ha
  have hstep : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ S}).Adj ⟨a, ha'⟩ ⟨b, hb_lt, hbS⟩ := hab
  exact mem_compAvoiding_iff.mpr ⟨hv₀, ⟨hb_lt, hbS⟩, hr.trans hstep.reachable⟩

/-- Component-collection lemma: if every element of `F` has weight `≤ s` and the total weight
strictly exceeds `s`, then collecting elements until first exceeding `s` produces a subset of
weight in `(s, 2s]`. -/
private lemma exists_subset_sum_between {α : Type*} [DecidableEq α]
    (F : Finset α) (f : α → ℕ) {s : ℕ}
    (hall : ∀ x ∈ F, f x ≤ s) (htotal : s < ∑ x ∈ F, f x) :
    ∃ G ⊆ F, s < ∑ x ∈ G, f x ∧ ∑ x ∈ G, f x ≤ 2 * s := by
  induction F using Finset.induction_on with
  | empty => simp at htotal
  | @insert a F' ha ih =>
    rw [Finset.sum_insert ha] at htotal
    by_cases hF' : s < ∑ x ∈ F', f x
    · obtain ⟨G, hGF', hgt, hle⟩ :=
        ih (fun x hx => hall x (Finset.mem_insert_of_mem hx)) hF'
      exact ⟨G, hGF'.trans (Finset.subset_insert a F'), hgt, hle⟩
    · refine ⟨insert a F', Finset.Subset.refl _, ?_, ?_⟩
      · rw [Finset.sum_insert ha]; exact htotal
      · rw [Finset.sum_insert ha]
        have hfa : f a ≤ s := hall a (Finset.mem_insert_self a F')
        omega

/-! ## Balancing marked vertices (`balancing_marked`) -/

/-- Balancing marked vertices (Section 5, "A linkage condition on the bags"):
Let `Z` lie in one bag `D_lean.bag t₀` of an `h`-lean decomposition `D_lean` of `J`. Let `D` be a
tree decomposition of an induced subgraph `J[U]` containing `Z`, such that every omitted component
of `J - U` has all its neighbours in `U` contained in one bag of `D`. Let `c` be a centroid node of
`D` for the unit marks `markWt Z` (with respect to any bag-owner assignment `owner` on `U`).
Then the centroid bag `S = D.bag c` has order at least `min h ⌈|Z|/3⌉ = min h ((Z.card + 2) / 3)`. -/
theorem balancing_marked {J : Graph} {h : ℕ} {D_lean : TreeDecomp}
    (hlean : D_lean.IsLean J h) (t₀ : Fin D_lean.k)
    {Z U : Finset ℕ} (hZ : Z ⊆ D_lean.bag t₀) (hZU : Z ⊆ U) (hUJ : U ⊆ Finset.range J.n)
    {D : TreeDecomp} (hD : D.IsInducedTreeDecomp J U) (homit : OmittedComponentsInBag J U D)
    {owner : ℕ → Fin D.k} (hown : D.IsWeightOwnerOn U owner)
    {c : Fin D.k} (hc : D.IsCentroidOn U owner (markWt Z) c) :
    min h ((Z.card + 2) / 3) ≤ (D.bag c).card := by
  classical
  set S : Finset ℕ := D.bag c
  set s : ℕ := S.card
  -- Step 1: Every component `C` of `J - S` has at most `|Z|/2` marks.
  have hcomp_half : ∀ v₀ : ℕ, 2 * (compAvoiding J S v₀ ∩ Z).card ≤ Z.card := by
    intro v₀
    by_cases hne : (compAvoiding J S v₀ ∩ Z).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx₀C : x₀ ∈ compAvoiding J S v₀ := (Finset.mem_inter.mp hx₀).1
      have hx₀Z : x₀ ∈ Z := (Finset.mem_inter.mp hx₀).2
      have hx₀U : x₀ ∈ U := hZU hx₀Z
      obtain ⟨hv₀, hx₀', hr₀⟩ := mem_compAvoiding_iff.mp hx₀C
      -- Consider the connected component `M` of `x₀` in `(completedGraph J U) - S`.
      let M : Finset ℕ := U.filter (fun u => ∃ hu : u ∈ U ∧ u ∉ S,
        ((completedGraph J U).induce {v : ℕ | v ∈ U ∧ v ∉ S}).Reachable
          ⟨x₀, hx₀U, hx₀'.2⟩ ⟨u, hu⟩)
      have hMU : M ⊆ U := Finset.filter_subset _ U
      have hMdisj : Disjoint M S := by
        rw [Finset.disjoint_left]
        intro u hu
        obtain ⟨_, huS⟩ := (Finset.mem_filter.mp hu).2.choose
        exact huS
      have hM_iff : ∀ u, u ∈ M ↔ ∃ hu : u ∈ U ∧ u ∉ S,
          ((completedGraph J U).induce {v : ℕ | v ∈ U ∧ v ∉ S}).Reachable
            ⟨x₀, hx₀U, hx₀'.2⟩ ⟨u, hu⟩ := by
        intro u
        simp only [M, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨h.choose.1, h⟩⟩
      have hx₀M : x₀ ∈ M := (hM_iff x₀).mpr ⟨⟨hx₀U, hx₀'.2⟩, SimpleGraph.Reachable.refl _⟩
      have hMconn : ((completedGraph J U).induce (M : Set ℕ)).Connected :=
        connected_reachable_class hM_iff
      -- Applying the centroid bound on `completedGraph J U` gives `2 * |M ∩ Z| ≤ |Z|`.
      have hM_wt : 2 * ∑ v ∈ M, markWt Z v ≤ ∑ v ∈ U, markWt Z v := by
        obtain ⟨_, _, _, hle⟩ := hc.connected_outside_bag_weight_le
          hD.2.2.1 hD.2.2.2.2.2.1
          (fun a ha b hb hab => completedGraph_edge_covered hD homit ha hb hab)
          hD.2.2.2.2.2.2.2 hown hMU hMdisj ⟨x₀, hx₀M⟩ hMconn
        exact hle
      rw [sum_markWt_eq_card_inter, sum_markWt_eq_card_of_subset hZU] at hM_wt
      -- Shortcutting paths in `J - S` puts every mark of `compAvoiding J S v₀` into `M`.
      have hCZ_sub : compAvoiding J S v₀ ∩ Z ⊆ M ∩ Z := by
        intro y hy
        have hyC : y ∈ compAvoiding J S v₀ := (Finset.mem_inter.mp hy).1
        have hyZ : y ∈ Z := (Finset.mem_inter.mp hy).2
        obtain ⟨_, hy', hry⟩ := mem_compAvoiding_iff.mp hyC
        obtain ⟨p⟩ := hr₀.symm.trans hry
        have hreach := shortcut_walk_avoiding_bag hx₀U (hZU hyZ) p
        exact Finset.mem_inter.mpr ⟨(hM_iff y).mpr ⟨⟨hZU hyZ, hy'.2⟩, hreach⟩, hyZ⟩
      have hcard_le : (compAvoiding J S v₀ ∩ Z).card ≤ (M ∩ Z).card :=
        Finset.card_le_card hCZ_sub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  -- Step 2: If `|Z| > 3s`, construct a separation `(X, Y)` of order `s` with `> s` marks on
  -- both inclusive sides, and apply `lean_side` to conclude `h ≤ s`.
  suffices hgt : 3 * s < Z.card → h ≤ s by
    by_cases hcase : 3 * s < Z.card
    · exact le_trans (min_le_left _ _) (hgt hcase)
    · have hceil : (Z.card + 2) / 3 ≤ s := by omega
      exact le_trans (min_le_right _ _) hceil
  intro hZ_big
  -- Collect the distinct connected components of `J - S`.
  let comps : Finset (Finset ℕ) := (Finset.range J.n \ S).image (compAvoiding J S)
  have hcomps_disj : Set.PairwiseDisjoint (comps : Set (Finset ℕ)) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint C₁ C₂
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
    rcases hC₁ with ⟨v₁, _, rfl⟩
    rcases hC₂ with ⟨v₂, _, rfl⟩
    have heq₁ := compAvoiding_eq_of_mem hv₁
    have heq₂ := compAvoiding_eq_of_mem hv₂
    exact hne (heq₁.symm.trans heq₂)
  have hbiUnion_all : comps.biUnion id = Finset.range J.n \ S := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, comps, Finset.mem_image]
    constructor
    · rintro ⟨C, ⟨v₀, _, rfl⟩, hvC⟩
      exact compAvoiding_subset v₀ hvC
    · intro hv
      exact ⟨compAvoiding J S v, ⟨v, hv, rfl⟩, self_mem_compAvoiding hv⟩
  -- For any subcollection `sub ⊆ comps`, marks add over components.
  have hmarks_biUnion : ∀ sub ⊆ comps,
      (sub.biUnion id ∩ Z).card = ∑ C ∈ sub, (C ∩ Z).card := by
    intro sub hsub
    have hdisj : Set.PairwiseDisjoint (sub : Set (Finset ℕ)) (fun C => C ∩ Z) := by
      intro C₁ hC₁ C₂ hC₂ hne
      exact (hcomps_disj (hsub hC₁) (hsub hC₂) hne).mono
        Finset.inter_subset_left Finset.inter_subset_left
    have heq : sub.biUnion id ∩ Z = sub.biUnion (fun C => C ∩ Z) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_inter, id_eq]
      exact ⟨fun ⟨⟨a, ha, hv⟩, hz⟩ => ⟨a, ha, hv, hz⟩,
             fun ⟨a, ha, hv, hz⟩ => ⟨⟨a, ha, hv⟩, hz⟩⟩
    rw [heq, Finset.card_biUnion hdisj]
  -- Choose a subcollection `sub ⊆ comps` with `s < |A₀ ∩ Z| ≤ max (|Z| / 2) (2 * s)`.
  have hchoose : ∃ sub ⊆ comps,
      s < (sub.biUnion id ∩ Z).card ∧ (sub.biUnion id ∩ Z).card ≤ max (Z.card / 2) (2 * s) := by
    by_cases hheavy : ∃ C ∈ comps, s < (C ∩ Z).card
    · obtain ⟨C, hC, hCgt⟩ := hheavy
      have hbi : ({C} : Finset (Finset ℕ)).biUnion id = C := by
        ext v; simp
      refine ⟨{C}, Finset.singleton_subset_iff.mpr hC, ?_, ?_⟩
      · rw [hbi]; exact hCgt
      · rw [hbi]
        rw [Finset.mem_image] at hC
        rcases hC with ⟨v₀, _, rfl⟩
        have hhalf := hcomp_half v₀
        have : (compAvoiding J S v₀ ∩ Z).card ≤ Z.card / 2 := by omega
        exact le_trans this (le_max_left _ _)
    · push Not at hheavy
      have htotal : s < ∑ C ∈ comps, (C ∩ Z).card := by
        rw [← hmarks_biUnion comps (Finset.Subset.refl _), hbiUnion_all]
        have hZsub : Z ⊆ Finset.range J.n := hZU.trans hUJ
        have hZS : (Finset.range J.n \ S) ∩ Z = Z \ S := by
          ext v
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨_, hS⟩, hZ⟩ => ⟨hZ, hS⟩, fun ⟨hZ, hS⟩ => ⟨⟨hZsub hZ, hS⟩, hZ⟩⟩
        rw [hZS]
        have hle := Finset.le_card_sdiff S Z
        omega
      obtain ⟨sub, hsub, hgt_sum, hle_sum⟩ :=
        exists_subset_sum_between comps (fun C => (C ∩ Z).card) hheavy htotal
      refine ⟨sub, hsub, ?_, ?_⟩
      · rw [hmarks_biUnion sub hsub]; exact hgt_sum
      · rw [hmarks_biUnion sub hsub]; exact le_trans hle_sum (le_max_right _ _)
  obtain ⟨sub, hsub, hA_gt, hA_le⟩ := hchoose
  let A₀ : Finset ℕ := sub.biUnion id
  have hA₀_sub : A₀ ⊆ Finset.range J.n \ S := by
    intro v hv
    rw [← hbiUnion_all]
    exact Finset.biUnion_subset_biUnion_of_subset_left id hsub hv
  -- Arithmetic check from the paper: `max{|Z|/2, 2s} < |Z| - s` when `|Z| > 3s`.
  have hmax_lt : max (Z.card / 2) (2 * s) < Z.card - s := by omega
  have hA_lt : (A₀ ∩ Z).card < Z.card - s := lt_of_le_of_lt hA_le hmax_lt
  -- Form the resulting separation `(X, Y)` with `X = A₀ ∪ S` and `Y = V(J) \ A₀`.
  have hS_sub : S ⊆ Finset.range J.n := (hD.2.2.2.2.1 c).trans hUJ
  let X : Finset ℕ := A₀ ∪ S
  let Y : Finset ℕ := Finset.range J.n \ A₀
  have hXY_sep : J.IsSeparation X Y := by
    refine ⟨?_, ?_⟩
    · ext v
      simp only [X, Y, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((hvA | hvS) | ⟨hvR, _⟩)
        · exact (Finset.mem_sdiff.mp (hA₀_sub hvA)).1
        · exact hS_sub hvS
        · exact hvR
      · intro hvR
        by_cases hvA : v ∈ A₀
        · exact Or.inl (Or.inl hvA)
        · exact Or.inr ⟨hvR, hvA⟩
    · intro a ha b hb hab
      rw [Finset.mem_sdiff] at ha hb
      have haA : a ∈ A₀ := by
        rcases Finset.mem_union.mp ha.1 with h | hS
        · exact h
        · exfalso
          apply ha.2
          exact Finset.mem_sdiff.mpr ⟨hS_sub hS, fun haA => (Finset.mem_sdiff.mp (hA₀_sub haA)).2 hS⟩
      have hbR : b ∈ Finset.range J.n := (Finset.mem_sdiff.mp hb.1).1
      have hbA : b ∉ A₀ := (Finset.mem_sdiff.mp hb.1).2
      have hbS : b ∉ S := fun hS => hb.2 (Finset.mem_union_right A₀ hS)
      -- Since `a ∈ A₀ = sub.biUnion id`, `a` lies in some component `C ∈ sub`, hence so does `b`.
      rw [Finset.mem_biUnion] at haA
      rcases haA with ⟨C, hCsub, haC⟩
      have hCcomps : C ∈ comps := hsub hCsub
      rw [Finset.mem_image] at hCcomps
      rcases hCcomps with ⟨v₀, _, rfl⟩
      have hbC : b ∈ compAvoiding J S v₀ :=
        compAvoiding_adj_mem haC (Finset.mem_range.mp hbR) hbS hab
      exact hbA (Finset.mem_biUnion.mpr ⟨compAvoiding J S v₀, hCsub, hbC⟩)
  have hXY_inter : X ∩ Y = S := by
    ext v
    simp only [X, Y, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hvA | hvS, _, hnvA⟩
      · exact absurd hvA hnvA
      · exact hvS
    · intro hvS
      refine ⟨Or.inr hvS, hS_sub hvS, fun hvA => (Finset.mem_sdiff.mp (hA₀_sub hvA)).2 hvS⟩
  -- Both inclusive sides `X` and `Y` contain strictly more than `s` marks of `Z ⊆ D_lean.bag t₀`.
  have hX_gt : s < (D_lean.bag t₀ ∩ X).card := by
    have hsubX : A₀ ∩ Z ⊆ D_lean.bag t₀ ∩ X := by
      intro v hv
      exact Finset.mem_inter.mpr
        ⟨hZ (Finset.mem_inter.mp hv).2, Finset.mem_union_left S (Finset.mem_inter.mp hv).1⟩
    exact lt_of_lt_of_le hA_gt (Finset.card_le_card hsubX)
  have hY_gt : s < (D_lean.bag t₀ ∩ Y).card := by
    have hsubY : Z \ A₀ ⊆ D_lean.bag t₀ ∩ Y := by
      intro v hv
      have hvZ := (Finset.mem_sdiff.mp hv).1
      have hvA := (Finset.mem_sdiff.mp hv).2
      exact Finset.mem_inter.mpr ⟨hZ hvZ, Finset.mem_sdiff.mpr ⟨hUJ (hZU hvZ), hvA⟩⟩
    have hcard_sdiff : (Z \ A₀).card = Z.card - (A₀ ∩ Z).card := by
      have : (Z \ A₀).card + (A₀ ∩ Z).card = Z.card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter Z A₀
      omega
    have : s < (Z \ A₀).card := by omega
    exact lt_of_lt_of_le this (Finset.card_le_card hsubY)
  -- By inequality `(1)` (`lean_side`), we must have `s ≥ h`.
  by_contra hlt
  push Not at hlt
  have horder : (X ∩ Y).card < h := by rw [hXY_inter]; exact hlt
  have hside := lean_side hlean t₀ hXY_sep horder
  rw [hXY_inter] at hside
  omega

/-! ## Lemma 5.3, mathematical certificate (`lemma_5_3_certificate`) -/

/-- Lemma 5.3 (Width test, mathematical certificate, Section 5):
if a `(w + 2)`-lean tree decomposition `D` of `G` has a bag of order strictly greater than
`B₀(w) = 3(w + 1)`, then every tree decomposition of `G` has a bag of order at least `w + 2`,
certifying `tw(G) > w` (`G.TreewidthGt w`). -/
theorem lemma_5_3_certificate {G : Graph} {w : ℕ} {D : TreeDecomp}
    (hlean : D.IsLean G (w + 2)) (t : Fin D.k) (hbig : widthTestBound w < (D.bag t).card) :
    G.TreewidthGt w := by
  intro D' hD'
  set Z : Finset ℕ := D.bag t
  have hZ_sub : Z ⊆ Finset.range G.n := fun v hv =>
    Finset.mem_range.mpr (hlean.1.2.2.2.2.1 t v hv)
  -- Take a weighted centroid `c` of `D'` for unit marks on `Z`.
  obtain ⟨owner, c, hown, hc, _⟩ := exists_owner_and_centroid hD' (markWt Z)
  -- Since `U = Finset.range G.n`, there are no omitted components.
  have homit : OmittedComponentsInBag G (Finset.range G.n) D' := by
    intro v hv
    exact absurd (Finset.mem_range.mpr hv.1) hv.2
  have hbound := balancing_marked hlean t (Finset.Subset.refl Z) hZ_sub (Finset.Subset.refl _)
    hD'.toInduced homit hown hc
  refine ⟨c, ?_⟩
  unfold widthTestBound at hbig
  omega

/-- Dichotomy of Lemma 5.3 (Width test): given a `(w + 2)`-lean tree decomposition `D` of `G`,
either every bag of `D` has order at most `B₀(w) = 3(w + 1)`, or `tw(G) > w`. -/
theorem lemma_5_3_dichotomy {G : Graph} {w : ℕ} {D : TreeDecomp}
    (hlean : D.IsLean G (w + 2)) :
    (∀ t : Fin D.k, (D.bag t).card ≤ widthTestBound w) ∨ G.TreewidthGt w := by
  by_cases hall : ∀ t : Fin D.k, (D.bag t).card ≤ widthTestBound w
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨t, ht⟩ := hall
    exact Or.inr (lemma_5_3_certificate hlean t ht)

end MinorDecomp
