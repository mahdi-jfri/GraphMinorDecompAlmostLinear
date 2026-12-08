module

public import MinorDecomp.Lean.Sparsifier
public import MinorDecomp.Lean.Superbranch
import MinorDecomp.Wram.FastArithHook

/-!
# Generalized Bodlaender's technique (Korhonen, Section 5, mathematics)

This file formalizes the mathematical results of Section 5 of Korhonen,
*Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1:

* **Lemma 5.1** (`lem:highconnsamebag`, `TreeDecomp.exists_bag_pair_of_properConnGe`): in a tree
  decomposition of adhesion `< k`, distinct vertices with `flow*(u, v) ≥ k` share a bag.
* **Lemma 5.2** (`lem:sparsmaintain`, `TreeDecomp.IsLean.of_isSparsifier`): a `k`-lean tree
  decomposition of a `k`-sparsifier `G'` of `G` is also a `k`-lean tree decomposition of `G`.
* `k`-improved graph (`Graph.improvedAdj`), `I_k`-simplicial vertices (`Graph.IsIkSimplicial`),
  independent-set elimination (`Graph.IsElimIndep`), and matching contraction
  (`Graph.IsContractMatching`).
* **Lemma 5.3** (`lem:improvedclique`, `Graph.improved_clique_subset_separation`): any clique in
  `I_k(G)` lies entirely on one side of any vertex cut of `G` of order `< k`.
* Matchings and the bound on matching contractions used in **Lemma 5.7** (`lem:matchinguncontract`):
  each vertex of `G / M` has at most two preimages (`Graph.IsContractMatching.fiber_card_le_two`).
-/

@[expose] public section

namespace MinorDecomp

/-! ## Helper: clique containment in tree decompositions -/

/-- Every clique `W ⊆ V(G)` of a graph `G` is contained in at least one bag of any tree
decomposition `D` of `G`. -/
theorem TreeDecomp.IsTreeDecomposition.exists_bag_containing_clique {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {W : Finset ℕ} (hW : W ⊆ Finset.range G.n)
    (hclique : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.adj.Adj u v) :
    ∃ t : Fin D.k, W ⊆ D.bag t.1 := by
  classical
  have hT := hD.2.2.1
  obtain ⟨r⟩ := hT.connected.nonempty
  by_cases hWe : W = ∅
  · subst hWe; exact ⟨r, Finset.empty_subset _⟩
  have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWe
  -- For each `v ∈ W`, pick a node `f v` containing `v` minimizing `D.tree.dist r (f v)`.
  have hex_f : ∀ v ∈ W, ∃ t : Fin D.k, v ∈ D.bag t.1 ∧
      ∀ s : Fin D.k, v ∈ D.bag s.1 → D.tree.dist r t ≤ D.tree.dist r s := by
    intro v hv
    let S : Finset (Fin D.k) := Finset.univ.filter fun t => v ∈ D.bag t.1
    obtain ⟨t₀, ht₀⟩ := hD.2.2.2.2.2.1 v (Finset.mem_range.mp (hW hv))
    obtain ⟨t, htS, htmin⟩ := S.exists_min_image (fun s => D.tree.dist r s)
      ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
    exact ⟨t, (Finset.mem_filter.mp htS).2, fun s hs =>
      htmin s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)⟩
  choose f hf_bag hf_min using hex_f
  -- For any `v ∈ W` and any `s` with `v ∈ bag s`, `f v` lies on the unique `(r, s)`-path in `D.tree`.
  have hf_on_path : ∀ v (hv : v ∈ W) (s : Fin D.k), v ∈ D.bag s.1 →
      ∀ p : D.tree.Walk r s, p.IsPath → f v hv ∈ p.support := by
    intro v hv s hs p hp
    have hconn := hD.2.2.2.2.2.2.2 v (Finset.mem_range.mp (hW hv))
    obtain ⟨q⟩ := hconn ⟨f v hv, hf_bag v hv⟩ ⟨s, hs⟩
    let q' : D.tree.Walk (f v hv) s := q.map (SimpleGraph.Embedding.induce _).toHom
    have hq'_bag : ∀ x ∈ q'.support, v ∈ D.bag x.1 := by
      have haux : ∀ {a b : {t : Fin D.k | v ∈ D.bag t.1}}
          (w : (D.tree.induce {t : Fin D.k | v ∈ D.bag t.1}).Walk a b),
          ∀ x ∈ (w.map (SimpleGraph.Embedding.induce _).toHom).support, v ∈ D.bag x.1 := by
        intro a b w
        induction w with
        | @nil u => intro x hx; simp at hx; subst hx; exact u.2
        | @cons a' b' c' hab' w' ih =>
          intro x hx; simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons,
            List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact a'.2
          · exact ih x hx'
      exact haux q
    -- Let `p_f` be the unique path `r → f v hv`. Show `p_f` and `q'.toPath` meet only at `f v hv`,
    -- so `p_f.append q'.toPath` is a path `r → s`, hence equals `p`, so `f v hv ∈ p.support`!
    obtain ⟨pf, hpf, _⟩ := hT.existsUnique_path r (f v hv)
    let qp := q'.toPath.1
    have hqp : qp.IsPath := q'.toPath.2
    have hqp_bag : ∀ x ∈ qp.support, v ∈ D.bag x.1 := fun x hx =>
      hq'_bag x (q'.support_toPath_subset_support hx)
    -- Any `x ∈ pf.support ∩ qp.support` satisfies `dist r x ≤ dist r (f v hv)` (on `pf`) and
    -- `dist r (f v hv) ≤ dist r x` (since `v ∈ bag x`), so `x = f v hv`.
    have hdisj : ∀ x ∈ pf.support, x ∈ qp.support → x = f v hv := by
      intro x hxpf hxqp
      have hge : D.tree.dist r (f v hv) ≤ D.tree.dist r x := hf_min v hv x (hqp_bag x hxqp)
      let htake := pf.takeUntil x hxpf
      let hdrop := pf.dropUntil x hxpf
      have hlen_split : htake.length + hdrop.length = pf.length := by
        rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec pf hxpf]
      have htake_path : htake.IsPath := hpf.takeUntil hxpf
      have h1 : htake.length = D.tree.dist r x := path_length_eq_dist hT htake_path
      have h2 : pf.length = D.tree.dist r (f v hv) := path_length_eq_dist hT hpf
      have hdrop0 : hdrop.length = 0 := by omega
      exact SimpleGraph.Walk.eq_of_length_eq_zero hdrop0
    have hcat_path : (pf.append qp).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      rw [List.nodup_append]
      refine ⟨hpf.support_nodup, hqp.support_nodup.tail, fun x hxpf y hyqp hxy => ?_⟩
      subst hxy
      have hxqp' : x ∈ qp.support := List.mem_of_mem_tail hyqp
      have hxeq : x = f v hv := hdisj x hxpf hxqp'
      subst hxeq
      have hhead : qp.support = f v hv :: qp.support.tail := by
        cases qp with
        | nil => rfl
        | cons _ _ => rfl
      have hnd := hqp.support_nodup
      rw [hhead, List.nodup_cons] at hnd
      exact hnd.1 hyqp
    have hpeq : pf.append qp = p :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path r s).elim ⟨pf.append qp, hcat_path⟩ ⟨p, hp⟩)
    rw [← hpeq, SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ (pf.end_mem_support)
  -- Pick `vstar ∈ W` maximizing `D.tree.dist r (f v hv)`.
  obtain ⟨vstar, hvstar_mem, hvstar_max⟩ :=
    W.attach.exists_max_image (fun x => D.tree.dist r (f x.1 x.2))
      (by obtain ⟨w, hw⟩ := hWne; exact ⟨⟨w, hw⟩, Finset.mem_attach _ _⟩)
  refine ⟨f vstar.1 vstar.2, fun u hu => ?_⟩
  by_cases huv : u = vstar.1
  · subst huv; exact hf_bag _ _
  · -- `u` and `vstar` are adjacent in `G`, so some bag `s` contains both.
    have hadj : G.adj.Adj u vstar.1 := hclique u hu vstar.1 vstar.2 huv
    obtain ⟨_, e, he, hj⟩ := hadj
    obtain ⟨s, hs1, hs2⟩ := hD.2.2.2.2.2.2.1 e he
    have hus : u ∈ D.bag s.1 := by
      rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 ▸ hs1
      · exact h2 ▸ hs2
    have hvs : vstar.1 ∈ D.bag s.1 := by
      rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ hs2
      · exact h1 ▸ hs1
    obtain ⟨ps, hps, _⟩ := hT.existsUnique_path r s
    have hfv_on : f vstar.1 vstar.2 ∈ ps.support := hf_on_path vstar.1 vstar.2 s hvs ps hps
    have hfu_on : f u hu ∈ ps.support := hf_on_path u hu s hus ps hps
    -- Since `dist r (f u) ≤ dist r (f vstar)` and both lie on `ps : r → s`, `f vstar` lies on the
    -- subpath of `ps` from `f u` to `s`, hence `u ∈ bag (f vstar)` by connectedness of `T_u`!
    have hle_dist : D.tree.dist r (f u hu) ≤ D.tree.dist r (f vstar.1 vstar.2) :=
      hvstar_max ⟨u, hu⟩ (Finset.mem_attach _ _)
    have hfv_in_drop : f vstar.1 vstar.2 ∈ (ps.dropUntil (f u hu) hfu_on).support := by
      by_contra hnot
      have hspec := congrArg SimpleGraph.Walk.support (ps.take_spec hfu_on)
      rw [SimpleGraph.Walk.support_append] at hspec
      have hmem_take : f vstar.1 vstar.2 ∈ (ps.takeUntil (f u hu) hfu_on).support := by
        rw [← hspec] at hfv_on
        rcases List.mem_append.mp hfv_on with h | h
        · exact h
        · exact (hnot (List.mem_of_mem_tail h)).elim
      let hsub_take := (ps.takeUntil (f u hu) hfu_on).takeUntil (f vstar.1 vstar.2) hmem_take
      let hsub_drop := (ps.takeUntil (f u hu) hfu_on).dropUntil (f vstar.1 vstar.2) hmem_take
      have hlen_sum : hsub_take.length + hsub_drop.length = (ps.takeUntil (f u hu) hfu_on).length := by
        rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec _ hmem_take]
      have h1 : hsub_take.length = D.tree.dist r (f vstar.1 vstar.2) :=
        path_length_eq_dist hT ((hps.takeUntil hfu_on).takeUntil hmem_take)
      have h2 : (ps.takeUntil (f u hu) hfu_on).length = D.tree.dist r (f u hu) :=
        path_length_eq_dist hT (hps.takeUntil hfu_on)
      have h0 : hsub_drop.length = 0 := by omega
      have heq : f vstar.1 vstar.2 = f u hu := SimpleGraph.Walk.eq_of_length_eq_zero h0
      rw [heq] at hnot
      exact hnot (SimpleGraph.Walk.start_mem_support _)
    -- The unique path `f u → s` in `D.tree` is `ps.dropUntil (f u) hfu_on`, and `T_u` is connected
    -- containing `f u` and `s`, so every node on the unique path `f u → s` contains `u`!
    have hconn := hD.2.2.2.2.2.2.2 u (Finset.mem_range.mp (hW hu))
    obtain ⟨qu⟩ := hconn ⟨f u hu, hf_bag u hu⟩ ⟨s, hus⟩
    let qu' : D.tree.Walk (f u hu) s := qu.map (SimpleGraph.Embedding.induce _).toHom
    have hpath_eq : qu'.toPath.1 = ps.dropUntil (f u hu) hfu_on :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path (f u hu) s).elim
        qu'.toPath ⟨ps.dropUntil (f u hu) hfu_on, hps.dropUntil hfu_on⟩)
    have hfv_in_qu : f vstar.1 vstar.2 ∈ qu'.support :=
      qu'.support_toPath_subset_support (hpath_eq.symm ▸ hfv_in_drop)
    have haux : ∀ {a b : {t : Fin D.k | u ∈ D.bag t.1}}
        (w : (D.tree.induce {t : Fin D.k | u ∈ D.bag t.1}).Walk a b),
        ∀ x ∈ (w.map (SimpleGraph.Embedding.induce _).toHom).support, u ∈ D.bag x.1 := by
      intro a b w
      induction w with
      | @nil z => intro x hx; simp at hx; subst hx; exact z.2
      | @cons a' b' c' hab' w' ih =>
        intro x hx; simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons,
          List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact a'.2
        · exact ih x hx'
    exact haux qu (f vstar.1 vstar.2) hfv_in_qu

/-! ## Korhonen, Lemma 5.1 (`lem:highconnsamebag`) and Lemma 5.2 (`lem:sparsmaintain`) -/

/-- **Korhonen, Lemma 5.1 (`lem:highconnsamebag`):**
> Let `G` be a graph and `(T, bag)` a tree decomposition of `G` with adhesion size `< k`.
> Let also `u, v ∈ V(G)` be distinct vertices of `G`. If `flow*(u, v) ≥ k`, then there is
> `t ∈ V(T)` with `{u, v} ⊆ bag(t)`. -/
theorem TreeDecomp.exists_bag_pair_of_properConnGe {G : Graph} {D : TreeDecomp} {k u v : ℕ}
    (hD : D.IsTreeDecomposition G)
    (hadh : ∀ s t : Fin D.k, D.tree.Adj s t → (D.bag s.1 ∩ D.bag t.1).card < k)
    (hflow : G.ProperConnGe k u v) :
    ∃ t : Fin D.k, u ∈ D.bag t.1 ∧ v ∈ D.bag t.1 := by
  by_contra hno
  push Not at hno
  obtain ⟨t₁, ht₁⟩ := hD.2.2.2.2.2.1 u hflow.1
  obtain ⟨t₂, ht₂⟩ := hD.2.2.2.2.2.1 v hflow.2.1
  have hne : t₁ ≠ t₂ := fun h => hno t₁ ht₁ (h ▸ ht₂)
  obtain ⟨p, hp, _⟩ := hD.2.2.1.existsUnique_path t₁ t₂
  -- Walk along `p` to find the last node containing `u`; the edge after it gives an adhesion
  -- separating `{u}` and `{v}` and containing neither `u` nor `v`!
  have hex_edge : ∃ a b : Fin D.k, s(a, b) ∈ p.edges ∧ u ∉ D.bag a.1 ∩ D.bag b.1 ∧
      v ∉ D.bag a.1 ∩ D.bag b.1 := by
    have haux : ∀ {x y : Fin D.k} (q : D.tree.Walk x y),
        u ∈ D.bag x.1 → u ∉ D.bag y.1 →
        ∃ a b : Fin D.k, s(a, b) ∈ q.edges ∧ u ∉ D.bag a.1 ∩ D.bag b.1 ∧
          v ∉ D.bag a.1 ∩ D.bag b.1 := by
      intro x y q
      induction q with
      | nil => intro h1 h2; exact (h2 h1).elim
      | @cons a b c hab q' ih =>
        intro hua huc
        by_cases hub : u ∈ D.bag b.1
        · obtain ⟨x', y', he', hu', hv'⟩ := ih hub huc
          exact ⟨x', y', List.mem_cons_of_mem _ he', hu', hv'⟩
        · refine ⟨a, b, List.mem_cons_self, fun h => hub (Finset.mem_inter.mp h).2,
            fun h => hno a hua (Finset.mem_inter.mp h).1⟩
    exact haux p ht₁ (fun h => hno t₂ h ht₂)
  obtain ⟨a, b, hab_mem, huS, hvS⟩ := hex_edge
  have hab_adj : D.tree.Adj a b := p.adj_of_mem_edges hab_mem
  have hpathAdh : D.IsPathAdhesion t₁ t₂ (D.bag a.1 ∩ D.bag b.1) := ⟨p, hp, a, b, hab_mem, rfl⟩
  have hsep := hD.pathAdhesion_isSeparator (Finset.singleton_subset_iff.mpr ht₁)
    (Finset.singleton_subset_iff.mpr ht₂) hpathAdh
  have hge := hflow.2.2.2 (D.bag a.1 ∩ D.bag b.1) ⟨huS, hvS, hsep⟩
  have hlt := hadh a b hab_adj
  omega

/-- **Korhonen, Lemma 5.2 (`lem:sparsmaintain`):**
> Let `G'` be a `k`-sparsifier of `G`. If `𝒯` is a `k`-lean tree decomposition of `G'`, then `𝒯`
> is also a `k`-lean tree decomposition of `G`. -/
theorem TreeDecomp.IsLean.of_isSparsifier {G G' : Graph} {k : ℕ} {D : TreeDecomp}
    (hG : G.IsValid) (hsp : G.IsSparsifier k G') (hlean : D.IsLean G' k) :
    D.IsLean G k := by
  have hD' : D.IsTreeDecomposition G' := hlean.1
  have hD : D.IsTreeDecomposition G := by
    refine ⟨hD'.1, hD'.2.1, hD'.2.2.1, fun hn => hD'.2.2.2.1 (hsp.1.1.trans hn),
      fun t v hv => hsp.1.1 ▸ hD'.2.2.2.2.1 t v hv,
      fun v hv => hD'.2.2.2.2.2.1 v (hsp.1.1.symm ▸ hv),
      fun e he => ?_,
      fun v hv => hD'.2.2.2.2.2.2.2 v (hsp.1.1.symm ▸ hv)⟩
    by_cases hloop : e.1 = e.2
    · obtain ⟨t, ht⟩ := hD'.2.2.2.2.2.1 e.1 (hsp.1.1.symm ▸ (hG e he).1)
      exact ⟨t, ht, hloop ▸ ht⟩
    · have hadjG : G.adj.Adj e.1 e.2 := ⟨hloop, e, he, Or.inl ⟨rfl, rfl⟩⟩
      by_cases hadjG' : G'.adj.Adj e.1 e.2
      · obtain ⟨_, e', he', hj'⟩ := hadjG'
        obtain ⟨t, ht1, ht2⟩ := hD'.2.2.2.2.2.2.1 e' he'
        rcases hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨t, h1 ▸ ht1, h2 ▸ ht2⟩
        · exact ⟨t, h2 ▸ ht2, h1 ▸ ht1⟩
      · have hflow := hsp.properConnGe_of_adj_not_adj hG hadjG hadjG'
        exact TreeDecomp.exists_bag_pair_of_properConnGe hD' hlean.2.1 hflow
  rw [TreeDecomp.isLean_iff_no_nonLeanWitness hD]
  refine ⟨hlean.2.1, ?_⟩
  rintro ⟨A, B, t₁, t₂, hsep, hord, h1, h2, hadh⟩
  have hsep' : G'.IsSeparation A B :=
    ⟨hsp.1.1.symm ▸ hsep.1, fun u hu v hv hadj' => hsep.2 u hu v hv (hsp.1.2.2 u v hadj')⟩
  exact ((TreeDecomp.isLean_iff_no_nonLeanWitness hD').mp hlean).2
    ⟨A, B, t₁, t₂, hsep', hord, h1, h2, hadh⟩

/-! ## `k`-improved graph, `I_k`-simplicial vertices, elimination, and matching contraction -/

namespace Graph

/-- The adjacency relation of the `k`-improved graph `I_k(G)` (Korhonen, Section 5.2):
`u` and `v` are adjacent in `I_k(G)` iff `u, v < G.n`, `u ≠ v`, and either `G.adj.Adj u v` or
`G.ProperConnGe k u v`. -/
def improvedAdj (G : Graph) (k : ℕ) (u v : ℕ) : Prop :=
  u < G.n ∧ v < G.n ∧ u ≠ v ∧ (G.adj.Adj u v ∨ G.ProperConnGe k u v)

/-- **Korhonen, Lemma 5.3 (`lem:improvedclique`):**
> If `W ⊆ V(G)` is a clique in `I_k(G)`, then for every vertex cut `(A, B)` of `G` of order
> `|A ∩ B| < k` it holds that either `W ⊆ A` or `W ⊆ B`. -/
theorem improved_clique_subset_separation {G : Graph} (hG : G.IsValid) {k : ℕ} {W A B : Finset ℕ}
    (hW : W ⊆ Finset.range G.n)
    (hclique : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.improvedAdj k u v)
    (hAB : G.IsSeparation A B) (hord : (A ∩ B).card < k) :
    W ⊆ A ∨ W ⊆ B := by
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨u, huW, huNotB⟩ := Finset.not_subset.mp hnot.2
  obtain ⟨v, hvW, hvNotA⟩ := Finset.not_subset.mp hnot.1
  have huA : u ∈ A := by
    have hmem : u ∈ A ∪ B := by rw [hAB.1]; exact hW huW
    exact (Finset.mem_union.mp hmem).resolve_right huNotB
  have hvB : v ∈ B := by
    have hmem : v ∈ A ∪ B := by rw [hAB.1]; exact hW hvW
    exact (Finset.mem_union.mp hmem).resolve_left hvNotA
  have huv : u ≠ v := fun h => hvNotA (h ▸ huA)
  have hu_sdiff : u ∈ A \ B := Finset.mem_sdiff.mpr ⟨huA, huNotB⟩
  have hv_sdiff : v ∈ B \ A := Finset.mem_sdiff.mpr ⟨hvB, hvNotA⟩
  rcases (hclique u huW v hvW huv).2.2.2 with hadj | hflow
  · exact hAB.2 u hu_sdiff v hv_sdiff hadj
  · have hsep := hAB.isSeparator hG
      (Finset.singleton_subset_iff.mpr huA) (Finset.singleton_subset_iff.mpr hvB)
    have hge := hflow.2.2.2 (A ∩ B)
      ⟨fun h => huNotB (Finset.mem_inter.mp h).2, fun h => hvNotA (Finset.mem_inter.mp h).1, hsep⟩
    omega

/-- Open neighbourhood `N_G(w)` as a `Finset ℕ`. -/
noncomputable def nbrFinset (G : Graph) (w : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range G.n).filter fun u => G.adj.Adj w u

/-- Closed neighbourhood `N_G[w] = insert w (N_G(w))`. -/
noncomputable def closedNbrFinset (G : Graph) (w : ℕ) : Finset ℕ :=
  insert w (G.nbrFinset w)

lemma mem_nbrFinset {G : Graph} (hG : G.IsValid) {w u : ℕ} :
    u ∈ G.nbrFinset w ↔ G.adj.Adj w u := by
  classical
  simp only [nbrFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨(hG.adj_lt h).2, h⟩⟩

lemma nbrFinset_subset_range (G : Graph) (w : ℕ) : G.nbrFinset w ⊆ Finset.range G.n := by
  classical
  exact Finset.filter_subset _ _

/-- `I ⊆ V(G)` is an independent set of `G`. -/
def IsIndepSet (G : Graph) (I : Finset ℕ) : Prop :=
  I ⊆ Finset.range G.n ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.adj.Adj u v

/-- A vertex `w < G.n` is *`I_k`-simplicial* in `G` (Korhonen, Section 5.2): `N_G(w)` is a clique
in `I_k(G)`. -/
def IsIkSimplicial (G : Graph) (k w : ℕ) : Prop :=
  w < G.n ∧ ∀ u ∈ G.nbrFinset w, ∀ v ∈ G.nbrFinset w, u ≠ v → G.improvedAdj k u v

lemma IsIkSimplicial.closedNbr_clique {G : Graph} (hG : G.IsValid) {k w : ℕ}
    (hs : G.IsIkSimplicial k w) :
    ∀ u ∈ G.closedNbrFinset w, ∀ v ∈ G.closedNbrFinset w, u ≠ v → G.improvedAdj k u v := by
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with rfl | huN
  · rcases Finset.mem_insert.mp hv with rfl | hvN
    · exact (huv rfl).elim
    · have hadj := (mem_nbrFinset hG).mp hvN
      exact ⟨hs.1, (hG.adj_lt hadj).2, huv, Or.inl hadj⟩
  · rcases Finset.mem_insert.mp hv with rfl | hvN
    · have hadj := ((mem_nbrFinset hG).mp huN).symm
      exact ⟨(hG.adj_lt hadj).1, hs.1, huv, Or.inl hadj⟩
    · exact hs.2 u huN v hvN huv

/-- `G'` (with vertex injection `φ : ℕ → ℕ`) represents the elimination graph `G * I` for an
independent set `I ⊆ V(G)` (Korhonen, Section 5.2): `φ` bijects `Finset.range G'.n` onto
`(Finset.range G.n) \ I`, and two vertices `x, y < G'.n` are adjacent in `G'` iff `φ x, φ y` are
adjacent in `G` or share a common neighbour `w ∈ I`. -/
def IsElimIndep (G : Graph) (I : Finset ℕ) (G' : Graph) (φ : ℕ → ℕ) : Prop :=
  G'.IsValid ∧
  (∀ x < G'.n, φ x ∈ Finset.range G.n \ I) ∧
  (∀ x < G'.n, ∀ y < G'.n, φ x = φ y → x = y) ∧
  (∀ u ∈ Finset.range G.n \ I, ∃ x < G'.n, φ x = u) ∧
  (∀ x y, G'.adj.Adj x y ↔
    x < G'.n ∧ y < G'.n ∧ x ≠ y ∧
    (G.adj.Adj (φ x) (φ y) ∨ ∃ w ∈ I, G.adj.Adj w (φ x) ∧ G.adj.Adj w (φ y)))

/-- Helper: given `IsElimIndep G I G' φ`, if `(A, B)` is a vertex cut of `G` such that every
`w ∈ I` has `N_G[w] ⊆ A` or `N_G[w] ⊆ B`, then the pullback `(A', B')` along `φ` is a vertex cut
of `G'` with `|A' ∩ B'| ≤ |A ∩ B|`. -/
lemma IsElimIndep.pullback_separation {G G' : Graph} {I : Finset ℕ} {φ : ℕ → ℕ}
    (hG : G.IsValid) (he : G.IsElimIndep I G' φ) {A B : Finset ℕ}
    (hAB : G.IsSeparation A B)
    (hside : ∀ w ∈ I, G.closedNbrFinset w ⊆ A ∨ G.closedNbrFinset w ⊆ B) :
    let A' := (Finset.range G'.n).filter fun x => φ x ∈ A
    let B' := (Finset.range G'.n).filter fun x => φ x ∈ B
    G'.IsSeparation A' B' ∧
      (∀ x < G'.n, x ∈ A' ∩ B' ↔ φ x ∈ A ∩ B) ∧
      (A' ∩ B').card = ((A ∩ B) \ I).card := by
  intro A' B'
  have hunion : A' ∪ B' = Finset.range G'.n := by
    apply Finset.Subset.antisymm (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    intro x hx
    have hlt := Finset.mem_range.mp hx
    have hmem : φ x ∈ A ∪ B := by
      rw [hAB.1]; exact (Finset.mem_sdiff.mp (he.2.1 x hlt)).1
    rcases Finset.mem_union.mp hmem with hA | hB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hB⟩)
  have hno : ∀ x ∈ A' \ B', ∀ y ∈ B' \ A', ¬ G'.adj.Adj x y := by
    intro x hx y hy hadj'
    have hxA : φ x ∈ A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    have hx_lt : x < G'.n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
    have hxNotB : φ x ∉ B := fun h =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, h⟩)
    have hyB : φ y ∈ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
    have hy_lt : y < G'.n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1
    have hyNotA : φ y ∉ A := fun h =>
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, h⟩)
    rcases (he.2.2.2.2 x y).mp hadj' with ⟨_, _, _, hadjG | ⟨w, hwI, hwx, hwy⟩⟩
    · exact hAB.2 (φ x) (Finset.mem_sdiff.mpr ⟨hxA, hxNotB⟩)
        (φ y) (Finset.mem_sdiff.mpr ⟨hyB, hyNotA⟩) hadjG
    · rcases hside w hwI with hwA | hwB
      · exact hyNotA (hwA (Finset.mem_insert_of_mem ((mem_nbrFinset hG).mpr hwy)))
      · exact hxNotB (hwB (Finset.mem_insert_of_mem ((mem_nbrFinset hG).mpr hwx)))
  have hiff : ∀ x < G'.n, x ∈ A' ∩ B' ↔ φ x ∈ A ∩ B := fun x hx => by
    simp only [A', B', Finset.mem_inter, Finset.mem_filter, Finset.mem_range, hx, true_and]
  have hcard : (A' ∩ B').card = ((A ∩ B) \ I).card := by
    refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
    · intro x hx
      have hx_lt : x < G'.n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
      exact Finset.mem_sdiff.mpr ⟨(hiff x hx_lt).mp hx, (Finset.mem_sdiff.mp (he.2.1 x hx_lt)).2⟩
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 : x₁ < G'.n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hx₁).1).1
      have h2 : x₂ < G'.n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hx₂).1).1
      exact he.2.2.1 x₁ h1 x₂ h2 hEq
    · intro u hu
      have huAB := (Finset.mem_sdiff.mp hu).1
      have huNotI := (Finset.mem_sdiff.mp hu).2
      have hu_lt : u ∈ Finset.range G.n := hAB.inter_subset_range huAB
      obtain ⟨x, hx_lt, hfx⟩ := he.2.2.2.1 u (Finset.mem_sdiff.mpr ⟨hu_lt, huNotI⟩)
      exact ⟨x, (hiff x hx_lt).mpr (hfx.symm ▸ huAB), hfx⟩
  exact ⟨⟨hunion, hno⟩, hiff, hcard⟩

end Graph

/-! ## Matchings and matching contractions (for Korhonen, Lemma 5.7, `lem:matchinguncontract`) -/

namespace Graph

/-- `M : Finset (ℕ × ℕ)` is a matching in `G`: every `e ∈ M` joins adjacent vertices of `G`, and
distinct elements of `M` have disjoint endpoints. -/
def IsMatching (G : Graph) (M : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ M, G.adj.Adj e.1 e.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)

/-- `G'` (with surjection `π : ℕ → ℕ`) represents the matching contraction `G / M`
(Korhonen, Section 5.2): `π` maps `V(G)` onto `V(G')`, identifying two distinct vertices `u ≠ v`
iff `{u, v}` is an edge of `M`, and `x ≠ y` are adjacent in `G'` iff some edge of `G` joins their
preimages. -/
def IsContractMatching (G : Graph) (M : Finset (ℕ × ℕ)) (G' : Graph) (π : ℕ → ℕ) : Prop :=
  G'.IsValid ∧
  (∀ v < G.n, π v < G'.n) ∧
  (∀ y < G'.n, ∃ v < G.n, π v = y) ∧
  (∀ u < G.n, ∀ v < G.n, u ≠ v → (π u = π v ↔ ∃ e ∈ M, Joins e u v)) ∧
  (∀ x y, G'.adj.Adj x y ↔
    x ≠ y ∧ ∃ u < G.n, ∃ v < G.n, π u = x ∧ π v = y ∧ G.adj.Adj u v)

lemma IsContractMatching.fiber_card_le_two {G G' : Graph} {M : Finset (ℕ × ℕ)} {π : ℕ → ℕ}
    (hM : G.IsMatching M) (hc : G.IsContractMatching M G' π) (y : ℕ) :
    ((Finset.range G.n).filter fun v => π v = y).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hlt : 1 < ((Finset.range G.n).filter fun v => π v = y).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlt
  have h1 := Finset.mem_filter.mp hu
  have h2 := Finset.mem_filter.mp hv
  obtain ⟨e, heM, hje⟩ := (hc.2.2.2.1 u (Finset.mem_range.mp h1.1) v (Finset.mem_range.mp h2.1) huv).mp
    (h1.2.trans h2.2.symm)
  have hsub : ((Finset.range G.n).filter fun w => π w = y) ⊆ {u, v} := by
    intro w hw
    by_cases hwu : w = u
    · exact Finset.mem_insert.mpr (Or.inl hwu)
    · by_cases hwv : w = v
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hwv))
      · exfalso
        have hw1 := Finset.mem_filter.mp hw
        obtain ⟨e', he'M, hje'⟩ :=
          (hc.2.2.2.1 u (Finset.mem_range.mp h1.1) w (Finset.mem_range.mp hw1.1) (Ne.symm hwu)).mp
            (h1.2.trans hw1.2.symm)
        have heq_e : e = e' := by
          by_contra hne
          have hd := hM.2 e heM e' he'M hne
          rcases hje with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rcases hje' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
            simp_all
        subst heq_e
        rcases hje with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rcases hje' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          simp_all
  have := Finset.card_le_card hsub
  have hpair : ({u, v} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

lemma IsContractMatching.card_le_two_mul_image {G G' : Graph} {M : Finset (ℕ × ℕ)} {π : ℕ → ℕ}
    (hM : G.IsMatching M) (hc : G.IsContractMatching M G' π) {X : Finset ℕ}
    (hX : X ⊆ Finset.range G.n) :
    X.card ≤ 2 * (X.image π).card := by
  have hsub : X ⊆ (X.image π).biUnion (fun y => (Finset.range G.n).filter fun v => π v = y) := by
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨π v, Finset.mem_image_of_mem π hv,
      Finset.mem_filter.mpr ⟨hX hv, rfl⟩⟩
  calc X.card ≤ ((X.image π).biUnion (fun y => (Finset.range G.n).filter fun v => π v = y)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ y ∈ X.image π, ((Finset.range G.n).filter fun v => π v = y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ X.image π, 2 := Finset.sum_le_sum fun y _ => hc.fiber_card_le_two hM y
    _ = 2 * (X.image π).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Graph

end MinorDecomp
