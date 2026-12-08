module

public import MinorDecomp.Society.Depth
import MinorDecomp.Wram.FastArithHook

/-!
# Cut labellings and the uncrossing lemma (Lemma 11.1)

This file formalizes the second and third paragraphs of the proof of **Lemma 11.1 (Ordered bags
under a depth bound)** (Section 11) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

> Label the two exclusive sides of a cut 0 and 2 and the separator 1. Neighbouring labels differ by
> at most one. Sources have label at most 1, targets at least 1. Pointwise minimum and maximum
> preserve the edge rule and together preserve the total number of ones.
>
> For each finer split its optimum in the child is at most its optimum in the parent. For a split
> on the left, let `z` be an optimal labelling for that split in the parent and `μ` the saved
> midpoint labelling. The minimum of `z, μ` is feasible at the midpoint, so their maximum costs at
> most `z`. This maximum is 2 outside `A` and at least 1 on `S`. It restricts to a feasible
> left-child cut of the same cost. The right case reverses the labels.

## Main definitions
* `Graph.IsCutLabelling`: a `{0, 1, 2}`-labelling of `V` whose values differ by at most `1` on
  adjacent vertices, with sources `≤ 1` and targets `≥ 1`.
* `cutLabellingCost`: the number of vertices of `V` with label `1`.
* `Graph.IsCutSplit`: a separation `(A, B)` of `(G, V)` with `X ⊆ A`, `Y ⊆ B`, and
  `|A ∩ B| = G.minCut X Y`.
* `Graph.restrictOmit`: the subgraph of `G` keeping edges with both ends in `A` and not both in `S`.

## Main results
* `cutLabellingCost_min_add_max`: pointwise `min` and `max` preserve the total number of ones.
* `Graph.exists_optimal_cutLabelling` and `Graph.exists_isCutSplit`: equivalence between minimum
  cut labellings, `Graph.IsCutSplit`, and `Graph.minCut` (with cuts allowed to contain terminals).
* `uncrossing_left` and `uncrossing_right`: for any finer split on the left (resp. right), the
  minimum vertex cut in the child is at most the minimum vertex cut in the parent.
-/

namespace MinorDecomp

@[expose] public section

/-- A `{0, 1, 2}`-valued cut labelling for `(X, Y)` on `(G, V)` (Section 11):
values lie in `{0, 1, 2}`, neighbouring vertices differ in label by at most `1`, sources `X` have
label at most `1`, and targets `Y` have label at least `1`. -/
def Graph.IsCutLabelling (G : Graph) (V X Y : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ v ∈ V, f v ≤ 2) ∧
  (∀ u ∈ V, ∀ v ∈ V, G.adj.Adj u v → f u ≤ f v + 1 ∧ f v ≤ f u + 1) ∧
  (∀ u ∈ X, f u ≤ 1) ∧
  (∀ v ∈ Y, 1 ≤ f v)

/-- The cost of a cut labelling `f` on `V`: the number of vertices in `V` with label `1`. -/
def cutLabellingCost (V : Finset ℕ) (f : ℕ → ℕ) : ℕ :=
  (V.filter fun v => f v = 1).card

/-- `(A, B)` is a minimum `(X, Y)`-cut split of `(G, V)`: `A` and `B` cover `V`, `X ⊆ A`, `Y ⊆ B`,
there is no edge of `G` between `A \ B` and `B \ A`, and `|A ∩ B| = G.minCut X Y`. -/
def Graph.IsCutSplit (G : Graph) (V X Y A B : Finset ℕ) : Prop :=
  A ∪ B = V ∧ X ⊆ A ∧ Y ⊆ B ∧
  (∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.adj.Adj u v) ∧
  (A ∩ B).card = G.minCut X Y

/-- The subgraph of `G` on vertex set `A` omitting all edges wholly in `S` (Section 11:
"omitting edges wholly in `S` from both children"). -/
def Graph.restrictOmit (G : Graph) (A S : Finset ℕ) : Graph where
  n := G.n
  edges := G.edges.filter fun e => decide (e.1 ∈ A ∧ e.2 ∈ A ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S))

end

public section

/-! ## Properties of `Graph.restrictOmit` -/

lemma Graph.restrictOmit_edges_mem {G : Graph} {A S : Finset ℕ} {e : ℕ × ℕ} :
    e ∈ (G.restrictOmit A S).edges ↔ e ∈ G.edges ∧ e.1 ∈ A ∧ e.2 ∈ A ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S) := by
  simp only [Graph.restrictOmit, List.mem_filter, decide_eq_true_eq]

lemma Graph.restrictOmit_edges_in {G : Graph} {A S : Finset ℕ} {e : ℕ × ℕ}
    (he : e ∈ (G.restrictOmit A S).edges) : e.1 ∈ A ∧ e.2 ∈ A :=
  let h := Graph.restrictOmit_edges_mem.mp he
  ⟨h.2.1, h.2.2.1⟩

lemma Graph.restrictOmit_adj_le {G : Graph} {A S : Finset ℕ} {u v : ℕ}
    (h : (G.restrictOmit A S).adj.Adj u v) : G.adj.Adj u v := by
  rcases h with ⟨hne, e, he, hJ⟩
  exact ⟨hne, e, (Graph.restrictOmit_edges_mem.mp he).1, hJ⟩

/-! ## Basic properties of cut labellings -/

lemma Graph.minCut_comm (G : Graph) (X Y : Finset ℕ) : G.minCut X Y = G.minCut Y X := by
  have hsep : ∀ S : Finset ℕ, G.SeparatesComponents X Y S ↔ G.SeparatesComponents Y X S := by
    intro S
    refine and_congr_right fun _ => ⟨fun h u hu hu' v hv hv' hr => h v hv hv' u hu hu' hr.symm,
      fun h u hu hu' v hv hv' hr => h v hv hv' u hu hu' hr.symm⟩
  unfold Graph.minCut
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, hsep]

lemma Graph.IsCutSplit.symm {G : Graph} {V X Y A B : Finset ℕ}
    (h : G.IsCutSplit V X Y A B) : G.IsCutSplit V Y X B A := by
  rcases h with ⟨hun, hX, hY, hno, hcard⟩
  refine ⟨by rw [Finset.union_comm, hun], hY, hX, fun u hu v hv hadj =>
    hno v hv u hu (G.adj.adj_symm hadj), ?_⟩
  rw [Finset.inter_comm, hcard, G.minCut_comm]

/-- Pointwise minimum and maximum preserve the total number of ones (Section 11). -/
theorem cutLabellingCost_min_add_max (V : Finset ℕ) (z m : ℕ → ℕ) :
    cutLabellingCost V (fun v => min (z v) (m v)) +
      cutLabellingCost V (fun v => max (z v) (m v)) =
    cutLabellingCost V z + cutLabellingCost V m := by
  unfold cutLabellingCost
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases le_total (z v) (m v) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Nat.add_comm]

/-- Pointwise minimum preserves value bounds and the edge rule (Section 11). -/
lemma edge_rule_min {G : Graph} {V : Finset ℕ} {z m : ℕ → ℕ}
    (hz : ∀ u ∈ V, ∀ v ∈ V, G.adj.Adj u v → z u ≤ z v + 1 ∧ z v ≤ z u + 1)
    (hm : ∀ u ∈ V, ∀ v ∈ V, G.adj.Adj u v → m u ≤ m v + 1 ∧ m v ≤ m u + 1) :
    ∀ u ∈ V, ∀ v ∈ V, G.adj.Adj u v →
      min (z u) (m u) ≤ min (z v) (m v) + 1 ∧ min (z v) (m v) ≤ min (z u) (m u) + 1 := by
  intro u hu v hv hadj
  have h1 := hz u hu v hv hadj
  have h2 := hm u hu v hv hadj
  omega

/-- Pointwise maximum preserves value bounds and the edge rule (Section 11). -/
lemma edge_rule_max {G : Graph} {V : Finset ℕ} {z m : ℕ → ℕ}
    (hz : ∀ u ∈ V, ∀ v ∈ V, G.adj.Adj u v → z u ≤ z v + 1 ∧ z v ≤ z u + 1)
    (hm : ∀ u ∈ V, ∀ v ∈ V, G.adj.Adj u v → m u ≤ m v + 1 ∧ m v ≤ m u + 1) :
    ∀ u ∈ V, ∀ v ∈ V, G.adj.Adj u v →
      max (z u) (m u) ≤ max (z v) (m v) + 1 ∧ max (z v) (m v) ≤ max (z u) (m u) + 1 := by
  intro u hu v hv hadj
  have h1 := hz u hu v hv hadj
  have h2 := hm u hu v hv hadj
  omega

/-! ## Equivalence between cut labellings, cut splits, and `Graph.minCut` -/

private lemma mem_V_of_adj {G : Graph} {V : Finset ℕ}
    (hE : ∀ e ∈ G.edges, e.1 ∈ V ∧ e.2 ∈ V) {u v : ℕ} (hadj : G.adj.Adj u v) :
    u ∈ V ∧ v ∈ V := by
  rcases hadj with ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hE e he
  · exact (hE e he).symm

/-- Any valid `(X, Y)`-cut labelling on `(G, V)` yields a component separator `S = {v ∈ V | f v = 1}`
of size `cutLabellingCost V f`. -/
theorem Graph.IsCutLabelling.separatesComponents {G : Graph} {V X Y : Finset ℕ} {f : ℕ → ℕ}
    (hV : V ⊆ Finset.range G.n) (hE : ∀ e ∈ G.edges, e.1 ∈ V ∧ e.2 ∈ V)
    (hX : X ⊆ V) (hY : Y ⊆ V) (hf : G.IsCutLabelling V X Y f) :
    G.SeparatesComponents X Y (V.filter fun v => f v = 1) := by
  let S := V.filter fun v => f v = 1
  refine ⟨(Finset.filter_subset _ V).trans hV, fun u hu hu' v hv hv' hreach => ?_⟩
  rcases Finset.mem_sdiff.mp hu with ⟨huX, huS⟩
  rcases Finset.mem_sdiff.mp hv with ⟨hvY, hvS⟩
  have huV : u ∈ V := hX huX
  have hvV : v ∈ V := hY hvY
  have hfu0 : f u = 0 := by
    have hle : f u ≤ 1 := hf.2.2.1 u huX
    have hne : f u ≠ 1 := fun h => huS (Finset.mem_filter.mpr ⟨huV, h⟩)
    omega
  have hfv1 : 1 ≤ f v := hf.2.2.2 v hvY
  rcases hreach with ⟨w⟩
  -- Along any walk in `G - S` starting in `V` with `f = 0`, every vertex stays in `V` with `f = 0`.
  have hwalk : ∀ {a b : {w : ℕ // w < G.n ∧ w ∉ S}}
      (p : (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ S}).Walk a b),
      a.1 ∈ V → f a.1 = 0 → b.1 ∈ V ∧ f b.1 = 0 := by
    intro a b p
    induction p with
    | nil => intro haV hfa; exact ⟨haV, hfa⟩
    | @cons x y z hxy rest ih =>
      intro hxV hfx
      have hyV : y.1 ∈ V := (mem_V_of_adj hE hxy).2
      have hfy_le : f y.1 ≤ 1 := by
        have := (hf.2.1 x.1 hxV y.1 hyV hxy).2
        omega
      have hfy_ne : f y.1 ≠ 1 := fun h => y.2.2 (Finset.mem_filter.mpr ⟨hyV, h⟩)
      exact ih hyV (by omega)
  have hfv0 : f v = 0 := (hwalk w huV hfu0).2
  omega

/-- The minimum vertex cut `G.minCut X Y` is at most the cost of any valid `(X, Y)`-cut labelling. -/
theorem Graph.minCut_le_cutLabellingCost {G : Graph} {V X Y : Finset ℕ} {f : ℕ → ℕ}
    (hV : V ⊆ Finset.range G.n) (hE : ∀ e ∈ G.edges, e.1 ∈ V ∧ e.2 ∈ V)
    (hX : X ⊆ V) (hY : Y ⊆ V) (hf : G.IsCutLabelling V X Y f) :
    G.minCut X Y ≤ cutLabellingCost V f :=
  G.minCut_le_of_separatesComponents (hf.separatesComponents hV hE hX hY)

/-- Any component separator `S` for `(X, Y)` induces a valid `(X, Y)`-cut labelling on `(G, V)`
whose label-`1` set is `S ∩ V`, hence of cost `(S ∩ V).card ≤ S.card`. -/
theorem Graph.exists_cutLabelling_of_separatesComponents {G : Graph} {V X Y S : Finset ℕ}
    (hV : V ⊆ Finset.range G.n) (hX : X ⊆ V) (hS : G.SeparatesComponents X Y S) :
    ∃ f : ℕ → ℕ, G.IsCutLabelling V X Y f ∧ (V.filter fun v => f v = 1) = S ∩ V := by
  classical
  let K := G.adj.induce {w : ℕ | w < G.n ∧ w ∉ S}
  let reachFromX : ℕ → Prop := fun v =>
    ∃ (hv : v < G.n ∧ v ∉ S), ∃ u ∈ X \ S, ∃ hu : u < G.n ∧ u ∉ S, K.Reachable ⟨u, hu⟩ ⟨v, hv⟩
  let f : ℕ → ℕ := fun v =>
    if v ∈ S then 1 else if reachFromX v then 0 else 2
  have hf_val : ∀ v ∈ V, f v ≤ 2 := by
    intro v _
    dsimp only [f]
    split_ifs <;> omega
  have hf_edge : ∀ u ∈ V, ∀ v ∈ V, G.adj.Adj u v → f u ≤ f v + 1 ∧ f v ≤ f u + 1 := by
    have hno02 : ∀ a ∈ V, ∀ b ∈ V, G.adj.Adj a b → f a = 0 → f b ≠ 2 := by
      intro a haV b hbV hab hfa hfb
      have haS : a ∉ S := by
        intro h; simp only [f, h, ↓reduceIte] at hfa; omega
      have hbS : b ∉ S := by
        intro h; simp only [f, h, ↓reduceIte] at hfb; omega
      have haR : reachFromX a := by
        by_contra h
        simp only [f, haS, h, ↓reduceIte] at hfa
        omega
      have hbR : ¬ reachFromX b := by
        intro h
        simp only [f, hbS, h, ↓reduceIte] at hfb
        omega
      rcases haR with ⟨ha', x, hx, hx', hr⟩
      have hb' : b < G.n ∧ b ∉ S := ⟨Finset.mem_range.mp (hV hbV), hbS⟩
      have hadjK : K.Adj ⟨a, ha'⟩ ⟨b, hb'⟩ := hab
      exact hbR ⟨hb', x, hx, hx', hr.trans hadjK.reachable⟩
    intro u hu v hv hadj
    have h1 := hf_val u hu
    have h2 := hf_val v hv
    have h02 := hno02 u hu v hv hadj
    have h20 := hno02 v hv u hu (G.adj.adj_symm hadj)
    omega
  have hf_src : ∀ u ∈ X, f u ≤ 1 := by
    intro u hu
    by_cases huS : u ∈ S
    · simp only [f, huS, ↓reduceIte]; exact le_rfl
    · have hu' : u < G.n ∧ u ∉ S := ⟨Finset.mem_range.mp (hV (hX hu)), huS⟩
      have hR : reachFromX u := ⟨hu', u, Finset.mem_sdiff.mpr ⟨hu, huS⟩, hu', SimpleGraph.Reachable.refl _⟩
      simp only [f, huS, hR, ↓reduceIte]; exact Nat.zero_le 1
  have hf_tgt : ∀ v ∈ Y, 1 ≤ f v := by
    intro v hv
    by_cases hvS : v ∈ S
    · simp only [f, hvS, ↓reduceIte]; exact le_rfl
    · have hnotR : ¬ reachFromX v := by
        rintro ⟨hv', x, hx, hx', hr⟩
        exact hS.2 x hx hx'.1 v (Finset.mem_sdiff.mpr ⟨hv, hvS⟩) hv'.1 hr
      simp only [f, hvS, hnotR, ↓reduceIte]; omega
  refine ⟨f, ⟨hf_val, hf_edge, hf_src, hf_tgt⟩, ?_⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hvV, hfv⟩
    by_cases hvS : v ∈ S
    · exact ⟨hvS, hvV⟩
    · dsimp only [f] at hfv
      simp only [hvS, ↓reduceIte] at hfv
      by_cases hR : reachFromX v <;> simp [hR] at hfv
  · rintro ⟨hvS, hvV⟩
    exact ⟨hvV, by simp only [f, hvS, ↓reduceIte]⟩

/-- Every `(X, Y)` cut problem on `(G, V)` admits an optimal `{0, 1, 2}`-cut labelling achieving
cost `G.minCut X Y`. -/
theorem Graph.exists_optimal_cutLabelling {G : Graph} {V X Y : Finset ℕ}
    (hV : V ⊆ Finset.range G.n) (hE : ∀ e ∈ G.edges, e.1 ∈ V ∧ e.2 ∈ V)
    (hX : X ⊆ V) (hY : Y ⊆ V) :
    ∃ f : ℕ → ℕ, G.IsCutLabelling V X Y f ∧ cutLabellingCost V f = G.minCut X Y := by
  obtain ⟨S, hS_sep, hS_card⟩ := G.exists_minCut_separator X Y
  obtain ⟨f, hf, hfilt⟩ := G.exists_cutLabelling_of_separatesComponents hV hX hS_sep
  refine ⟨f, hf, le_antisymm ?_ (G.minCut_le_cutLabellingCost hV hE hX hY hf)⟩
  unfold cutLabellingCost
  rw [hfilt, ← hS_card]
  exact Finset.card_le_card Finset.inter_subset_left

/-- Converting a cut split `(A, B)` of `(G, V)` into its canonical `{0, 1, 2}`-labelling:
`0` on `A \ B`, `1` on `A ∩ B`, and `2` outside `A`. -/
noncomputable def cutSplitLabelling (A B : Finset ℕ) (v : ℕ) : ℕ :=
  letI := Classical.decPred (· ∈ A)
  letI := Classical.decPred (· ∈ B)
  if v ∈ A then (if v ∈ B then 1 else 0) else 2

lemma cutSplitLabelling_isCutLabelling {G : Graph} {V X Y A B : Finset ℕ}
    (h : G.IsCutSplit V X Y A B) :
    G.IsCutLabelling V X Y (cutSplitLabelling A B) := by
  classical
  rcases h with ⟨hun, hX, hY, hno, _⟩
  refine ⟨fun v _ => ?_, fun u hu v hv hadj => ?_, fun u hu => ?_, fun v hv => ?_⟩
  · unfold cutSplitLabelling; split_ifs <;> omega
  · have hno02 : ∀ a ∈ V, ∀ b ∈ V, G.adj.Adj a b →
        cutSplitLabelling A B a = 0 → cutSplitLabelling A B b ≠ 2 := by
      intro a haV b hbV hab ha0 hb2
      unfold cutSplitLabelling at ha0 hb2
      have haA : a ∈ A := by by_contra h'; simp [h'] at ha0
      have haB : a ∉ B := by intro h'; simp [haA, h'] at ha0
      have hbA : b ∉ A := by
        intro h'
        by_cases hB : b ∈ B <;> simp [h', hB] at hb2
      have hbB : b ∈ B := by
        have : b ∈ A ∪ B := hun.symm ▸ hbV
        rcases Finset.mem_union.mp this with h | h
        · exact (hbA h).elim
        · exact h
      exact hno a (Finset.mem_sdiff.mpr ⟨haA, haB⟩) b (Finset.mem_sdiff.mpr ⟨hbB, hbA⟩) hab
    have h1 : cutSplitLabelling A B u ≤ 2 := by unfold cutSplitLabelling; split_ifs <;> omega
    have h2 : cutSplitLabelling A B v ≤ 2 := by unfold cutSplitLabelling; split_ifs <;> omega
    have h02 := hno02 u hu v hv hadj
    have h20 := hno02 v hv u hu (G.adj.adj_symm hadj)
    omega
  · unfold cutSplitLabelling
    have huA : u ∈ A := hX hu
    simp only [huA, ↓reduceIte]
    split_ifs <;> omega
  · unfold cutSplitLabelling
    have hvB : v ∈ B := hY hv
    by_cases hvA : v ∈ A
    · simp only [hvA, hvB, ↓reduceIte]; exact le_rfl
    · simp only [hvA, ↓reduceIte]; omega

lemma cutSplitLabelling_cost {V A B : Finset ℕ} (hun : A ∪ B = V) :
    cutLabellingCost V (cutSplitLabelling A B) = (A ∩ B).card := by
  classical
  unfold cutLabellingCost
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨_, hv⟩
    unfold cutSplitLabelling at hv
    by_cases hA : v ∈ A
    · by_cases hB : v ∈ B
      · exact ⟨hA, hB⟩
      · simp [hA, hB] at hv
    · simp [hA] at hv
  · rintro ⟨hA, hB⟩
    refine ⟨hun ▸ Finset.mem_union_left B hA, ?_⟩
    unfold cutSplitLabelling
    simp only [hA, hB, ↓reduceIte]

/-- From any minimum `(X, Y)`-separator `S ⊆ V`, construct a minimum cut split `(A, B)` of `(G, V)`
with `A ∩ B = S`. -/
theorem Graph.exists_isCutSplit_of_minSeparator {G : Graph} {V X Y S : Finset ℕ}
    (hV : V ⊆ Finset.range G.n) (hX : X ⊆ V) (hY : Y ⊆ V) (hSV : S ⊆ V)
    (hsep : G.SeparatesComponents X Y S) (hcard : S.card = G.minCut X Y) :
    ∃ A B : Finset ℕ, G.IsCutSplit V X Y A B ∧ A ∩ B = S := by
  obtain ⟨f, hf, hfilt⟩ := G.exists_cutLabelling_of_separatesComponents hV hX hsep
  let A := V.filter fun v => f v ≤ 1
  let B := V.filter fun v => 1 ≤ f v
  have hAB_inter : A ∩ B = S := by
    have h1 : A ∩ B = V.filter fun v => f v = 1 := by
      ext v
      simp only [A, B, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨⟨hv, h1⟩, ⟨_, h2⟩⟩ => ⟨hv, by omega⟩,
        fun ⟨hv, h⟩ => ⟨⟨hv, by omega⟩, ⟨hv, by omega⟩⟩⟩
    rw [h1, hfilt, Finset.inter_eq_left.mpr hSV]
  refine ⟨A, B, ⟨?_, ?_, ?_, ?_, hAB_inter ▸ hcard⟩, hAB_inter⟩
  · ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have := hf.1 v hv
      by_cases h1 : f v ≤ 1
      · exact Or.inl ⟨hv, h1⟩
      · exact Or.inr ⟨hv, by omega⟩
  · intro u hu
    exact Finset.mem_filter.mpr ⟨hX hu, hf.2.2.1 u hu⟩
  · intro v hv
    exact Finset.mem_filter.mpr ⟨hY hv, hf.2.2.2 v hv⟩
  · intro u hu v hv hadj
    rcases Finset.mem_sdiff.mp hu with ⟨huA, huB⟩
    rcases Finset.mem_sdiff.mp hv with ⟨hvB, hvA⟩
    rcases Finset.mem_filter.mp huA with ⟨huV, hfu1⟩
    rcases Finset.mem_filter.mp hvB with ⟨hvV, hfv1⟩
    have hfu0 : f u = 0 := by
      have : ¬ 1 ≤ f u := fun h => huB (Finset.mem_filter.mpr ⟨huV, h⟩)
      omega
    have hfv2 : f v = 2 := by
      have hlt := hf.1 v hvV
      have : ¬ f v ≤ 1 := fun h => hvA (Finset.mem_filter.mpr ⟨hvV, h⟩)
      omega
    have := hf.2.1 u huV v hvV hadj
    omega

/-- Existence of a minimum `(X, Y)`-cut split `(A, B)` of `(G, V)`. -/
theorem Graph.exists_isCutSplit {G : Graph} {V X Y : Finset ℕ}
    (hV : V ⊆ Finset.range G.n) (hE : ∀ e ∈ G.edges, e.1 ∈ V ∧ e.2 ∈ V)
    (hX : X ⊆ V) (hY : Y ⊆ V) :
    ∃ A B : Finset ℕ, G.IsCutSplit V X Y A B := by
  obtain ⟨S, hsep, hcard⟩ := G.exists_minCut_separator X Y
  obtain ⟨f, hf, hfilt⟩ := G.exists_cutLabelling_of_separatesComponents hV hX hsep
  let S' := S ∩ V
  have hS'_sep : G.SeparatesComponents X Y S' := by
    simpa only [S', ← hfilt] using hf.separatesComponents hV hE hX hY
  have hS'_card : S'.card = G.minCut X Y :=
    le_antisymm (hcard ▸ Finset.card_le_card Finset.inter_subset_left)
      (G.minCut_le_of_separatesComponents hS'_sep)
  obtain ⟨A, B, hsplit, _⟩ :=
    G.exists_isCutSplit_of_minSeparator hV hX hY Finset.inter_subset_right hS'_sep hS'_card
  exact ⟨A, B, hsplit⟩

/-! ## The uncrossing lemma (Section 11) -/

/-- **Uncrossing lemma, left child** (Section 11):
Suppose `(A, B)` with `S = A ∩ B` is a minimum `(X_m, Y_m)`-cut split of `(G, V)`.
For any finer left split `(X_z, Y_z)` with `X_z ⊆ X_m` and `Y_m ⊆ Y_z`, and any subgraph `H` of
`G` on `A` and target set `Y' ⊆ A` with `Y' ⊆ Y_z ∪ S`, the minimum `(X_z, Y')`-cut in `H` is at
most the minimum `(X_z, Y_z)`-cut in `G`. -/
theorem uncrossing_left {G H : Graph} {V X_m Y_m X_z Y_z A B Y' : Finset ℕ}
    (hV : V ⊆ Finset.range G.n) (hE : ∀ e ∈ G.edges, e.1 ∈ V ∧ e.2 ∈ V)
    (hXm : X_m ⊆ V) (hYm : Y_m ⊆ V) (hXz : X_z ⊆ X_m) (hYz : Y_z ⊆ V) (hYm_sub : Y_m ⊆ Y_z)
    (hsplit : G.IsCutSplit V X_m Y_m A B)
    (hHA : A ⊆ Finset.range H.n) (hHE : ∀ e ∈ H.edges, e.1 ∈ A ∧ e.2 ∈ A)
    (hHadj : ∀ u ∈ A, ∀ v ∈ A, H.adj.Adj u v → G.adj.Adj u v)
    (hY'A : Y' ⊆ A) (hY'sub : Y' ⊆ Y_z ∪ (A ∩ B)) :
    H.minCut X_z Y' ≤ G.minCut X_z Y_z := by
  classical
  have hXzV : X_z ⊆ V := hXz.trans hXm
  have hAV : A ⊆ V := by rw [← hsplit.1]; exact Finset.subset_union_left
  -- Let `z` be an optimal `(X_z, Y_z)`-labelling in `(G, V)` and `m` the saved midpoint labelling.
  obtain ⟨z, hz, hz_cost⟩ := G.exists_optimal_cutLabelling hV hE hXzV hYz
  let m := cutSplitLabelling A B
  have hm : G.IsCutLabelling V X_m Y_m m := cutSplitLabelling_isCutLabelling hsplit
  have hm_cost : cutLabellingCost V m = G.minCut X_m Y_m := by
    rw [cutSplitLabelling_cost hsplit.1, hsplit.2.2.2.2]
  -- Pointwise minimum `p = min z m` is feasible at the midpoint `(X_m, Y_m)`.
  let p : ℕ → ℕ := fun v => min (z v) (m v)
  let q : ℕ → ℕ := fun v => max (z v) (m v)
  have hp : G.IsCutLabelling V X_m Y_m p := by
    refine ⟨fun v hv => by simp only [p]; have := hz.1 v hv; have := hm.1 v hv; omega,
      edge_rule_min hz.2.1 hm.2.1, fun u hu => ?_, fun v hv => ?_⟩
    · simp only [p]
      have := hm.2.2.1 u hu
      omega
    · simp only [p]
      have h1 := hz.2.2.2 v (hYm_sub hv)
      have h2 := hm.2.2.2 v hv
      omega
  -- Hence `cost(m) ≤ cost(p)`, so `cost(q) ≤ cost(z)`.
  have hm_le_p : cutLabellingCost V m ≤ cutLabellingCost V p := by
    rw [hm_cost]
    exact G.minCut_le_cutLabellingCost hV hE hXm hYm hp
  have hsum := cutLabellingCost_min_add_max V z m
  have hq_le_z : cutLabellingCost V q ≤ cutLabellingCost V z := by
    change cutLabellingCost V p + cutLabellingCost V q = _ at hsum
    omega
  -- `q` equals `2` outside `A`, so its label-`1` set in `V` equals its label-`1` set in `A`.
  have hq_cost_A : cutLabellingCost A q = cutLabellingCost V q := by
    unfold cutLabellingCost
    congr 1
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hvA, hqv⟩
      exact ⟨hAV hvA, hqv⟩
    · rintro ⟨hvV, hqv⟩
      refine ⟨?_, hqv⟩
      by_contra hvA
      have hmv : m v = 2 := by
        unfold m cutSplitLabelling
        simp only [hvA, ↓reduceIte]
      simp only [q, hmv] at hqv
      omega
  -- `q` restricts to a valid `(X_z, Y')`-cut labelling on `(H, A)`.
  have hq_H : H.IsCutLabelling A X_z Y' q := by
    refine ⟨fun v hv => by
        simp only [q]; have := hz.1 v (hAV hv); have := hm.1 v (hAV hv); omega,
      fun u hu v hv hadj =>
        edge_rule_max hz.2.1 hm.2.1 u (hAV hu) v (hAV hv) (hHadj u hu v hv hadj),
      fun u hu => ?_, fun v hv => ?_⟩
    · simp only [q]
      have h1 := hz.2.2.1 u hu
      have h2 := hm.2.2.1 u (hXz hu)
      omega
    · simp only [q]
      rcases Finset.mem_union.mp (hY'sub hv) with hvYz | hvS
      · have := hz.2.2.2 v hvYz; omega
      · rcases Finset.mem_inter.mp hvS with ⟨hvA, hvB⟩
        have hmv : m v = 1 := by
          unfold m cutSplitLabelling
          simp only [hvA, hvB, ↓reduceIte]
        omega
  have hXzA : X_z ⊆ A := hXz.trans hsplit.2.1
  calc H.minCut X_z Y'
      ≤ cutLabellingCost A q := H.minCut_le_cutLabellingCost hHA hHE hXzA hY'A hq_H
    _ = cutLabellingCost V q := hq_cost_A
    _ ≤ cutLabellingCost V z := hq_le_z
    _ = G.minCut X_z Y_z := hz_cost

/-- **Uncrossing lemma, right child** (Section 11: "The right case reverses the labels"):
Suppose `(A, B)` with `S = A ∩ B` is a minimum `(X_m, Y_m)`-cut split of `(G, V)`.
For any finer right split `(X_z, Y_z)` with `X_m ⊆ X_z` and `Y_z ⊆ Y_m`, and any subgraph `H` of
`G` on `B` and source set `X' ⊆ B` with `X' ⊆ X_z ∪ S`, the minimum `(X', Y_z)`-cut in `H` is at
most the minimum `(X_z, Y_z)`-cut in `G`. -/
theorem uncrossing_right {G H : Graph} {V X_m Y_m X_z Y_z A B X' : Finset ℕ}
    (hV : V ⊆ Finset.range G.n) (hE : ∀ e ∈ G.edges, e.1 ∈ V ∧ e.2 ∈ V)
    (hXm : X_m ⊆ V) (hYm : Y_m ⊆ V) (hXz : X_z ⊆ V) (hXm_sub : X_m ⊆ X_z) (hYz : Y_z ⊆ Y_m)
    (hsplit : G.IsCutSplit V X_m Y_m A B)
    (hHB : B ⊆ Finset.range H.n) (hHE : ∀ e ∈ H.edges, e.1 ∈ B ∧ e.2 ∈ B)
    (hHadj : ∀ u ∈ B, ∀ v ∈ B, H.adj.Adj u v → G.adj.Adj u v)
    (hX'B : X' ⊆ B) (hX'sub : X' ⊆ X_z ∪ (A ∩ B)) :
    H.minCut X' Y_z ≤ G.minCut X_z Y_z := by
  rw [H.minCut_comm, G.minCut_comm]
  exact uncrossing_left hV hE hYm hXm hYz hXz hXm_sub hsplit.symm hHB hHE hHadj hX'B
    (by simpa only [Finset.inter_comm] using hX'sub)

end

end MinorDecomp
