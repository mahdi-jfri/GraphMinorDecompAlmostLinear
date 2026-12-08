module

public import MinorDecomp.Lean.Defs
import MinorDecomp.Wram.FastArithHook

/-!
# Tree branches and adhesion separation

This file develops the basic properties of branches `treeBranch T c u` in a tree `T`
(`SimpleGraph.IsTree`) and uses them to prove two standard structural facts for tree decompositions:

* `TreeDecomp.IsTreeDecomposition.pathAdhesion_isSeparator`: every adhesion `B_u ∩ B_v` on the
  unique `(t₁, t₂)`-path in `D.tree` is an `(X₁, X₂)`-separator for all `X₁ ⊆ B_{t₁}` and
  `X₂ ⊆ B_{t₂}`.
* `exists_branch_of_connected_outside_bag`: every nonempty connected set of vertices outside a bag
  `B_c` occurs entirely within a single tree branch at `c` (stated generally for any graph `H` on
  `U` whose edges are covered by bags of `D`, so it applies both to `G.adj` and to the
  clique-completed graph in `balancing_marked`).
-/

public section

namespace MinorDecomp

/-! ## Tree branch lemmas -/

section TreeBranch

variable {V : Type*} {T : SimpleGraph V}

lemma mem_treeBranch_iff {c u x : V} : x ∈ treeBranch T c u ↔ T.dist x u < T.dist x c :=
  Iff.rfl

lemma dist_eq_add_one_of_mem_treeBranch (hT : T.IsTree) {c u x : V} (hadj : T.Adj c u)
    (hx : x ∈ treeBranch T c u) : T.dist x c = T.dist x u + 1 := by
  rcases hT.dist_eq_dist_add_one_of_adj x hadj with h | h
  · exact h
  · rw [mem_treeBranch_iff] at hx; omega

lemma mem_treeBranch_or_symm (hT : T.IsTree) {c u : V} (hadj : T.Adj c u) (x : V) :
    x ∈ treeBranch T c u ∨ x ∈ treeBranch T u c := by
  rcases hT.dist_eq_dist_add_one_of_adj x hadj with h | h
  · left; rw [mem_treeBranch_iff]; omega
  · right; rw [mem_treeBranch_iff]; omega

lemma notMem_treeBranch_symm {c u x : V} (hx : x ∈ treeBranch T c u) :
    x ∉ treeBranch T u c := by
  rw [mem_treeBranch_iff] at hx ⊢; omega

lemma mem_treeBranch_symm_iff_notMem (hT : T.IsTree) {c u : V} (hadj : T.Adj c u) (x : V) :
    x ∈ treeBranch T u c ↔ x ∉ treeBranch T c u :=
  ⟨fun h hx => notMem_treeBranch_symm hx h,
   fun h => (mem_treeBranch_or_symm hT hadj x).resolve_left h⟩

lemma self_notMem_treeBranch (T : SimpleGraph V) (c u : V) : c ∉ treeBranch T c u := by
  rw [mem_treeBranch_iff, T.dist_self]
  exact Nat.not_lt_zero _

lemma adj_mem_treeBranch (hT : T.IsTree) {c u : V} (hadj : T.Adj c u) :
    u ∈ treeBranch T c u := by
  rcases hT.dist_eq_dist_add_one_of_adj u hadj with h | h
  · rw [T.dist_self] at h
    rw [mem_treeBranch_iff, T.dist_self]
    omega
  · rw [T.dist_self] at h; omega

lemma path_length_eq_dist (hT : T.IsTree) {a b : V} {p : T.Walk a b} (hp : p.IsPath) :
    p.length = T.dist a b := by
  obtain ⟨q, hq, hq_len⟩ := (hT.connected a b).exists_path_of_dist
  have heq : p = q := congrArg Subtype.val (hT.isAcyclic.subsingleton_path a b |>.elim ⟨p, hp⟩ ⟨q, hq⟩)
  rw [heq, hq_len]

/-- In a tree `T` with edge `c ~ u`, a node `x` lies in `treeBranch T c u` iff `u` lies on the
unique path from `c` to `x`. -/
lemma mem_treeBranch_iff_mem_path_support (hT : T.IsTree) {c u x : V} (hadj : T.Adj c u)
    {p : T.Walk c x} (hp : p.IsPath) : x ∈ treeBranch T c u ↔ u ∈ p.support := by
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path u x
  have hplen : p.length = T.dist x c := by
    rw [path_length_eq_dist hT hp, T.dist_comm]
  have hqlen : q.length = T.dist x u := by
    rw [path_length_eq_dist hT hq, T.dist_comm]
  constructor
  · intro hx
    have hc_not : c ∉ q.reverse.support := by
      intro hc
      have hcat := hT.isAcyclic.path_concat hp.reverse hq.reverse hadj hc
      have hlen : q.reverse.length = p.reverse.length + 1 := by
        rw [hcat, SimpleGraph.Walk.length_concat]
      simp only [SimpleGraph.Walk.length_reverse] at hlen
      rw [hplen, hqlen] at hlen
      rw [mem_treeBranch_iff] at hx
      omega
    have hu_rev : u ∈ p.reverse.support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp.reverse hq.reverse hadj hc_not
    simpa [SimpleGraph.Walk.support_reverse] using hu_rev
  · intro hu
    have hu_rev : u ∈ p.reverse.support := by
      simpa [SimpleGraph.Walk.support_reverse] using hu
    have hcat := hT.isAcyclic.path_concat hq.reverse hp.reverse hadj.symm hu_rev
    have hlen : p.reverse.length = q.reverse.length + 1 := by
      rw [hcat, SimpleGraph.Walk.length_concat]
    simp only [SimpleGraph.Walk.length_reverse] at hlen
    rw [hplen, hqlen] at hlen
    rw [mem_treeBranch_iff]
    omega

/-- No edge of `T` crosses between `treeBranch T c u` and its complement except `s(c, u)`. -/
lemma treeBranch_adj_eq (hT : T.IsTree) {c u x y : V} (hadj : T.Adj c u)
    (hx : x ∈ treeBranch T c u) (hy : y ∉ treeBranch T c u) (hxy : T.Adj x y) :
    x = u ∧ y = c := by
  obtain ⟨px, hpx, _⟩ := hT.existsUnique_path c x
  obtain ⟨py, hpy, _⟩ := hT.existsUnique_path c y
  have hux : u ∈ px.support := (mem_treeBranch_iff_mem_path_support hT hadj hpx).mp hx
  have huy : u ∉ py.support := mt (mem_treeBranch_iff_mem_path_support hT hadj hpy).mpr hy
  have hx_not : x ∉ py.support := by
    intro hmem
    have hcat := hT.isAcyclic.path_concat hpx hpy hxy hmem
    rw [hcat] at huy
    exact huy (px.support_subset_support_concat hxy hux)
  have hy_mem : y ∈ px.support :=
    hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpx hpy hxy hx_not
  have hcat := hT.isAcyclic.path_concat hpy hpx hxy.symm hy_mem
  have hux' : u ∈ (py.concat hxy.symm).support := hcat ▸ hux
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hux'
  have hxu : x = u := by
    rcases hux' with h | h
    · exact absurd h huy
    · exact h.symm
  subst hxu
  have hpx_eq : px = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil :=
    congrArg Subtype.val (hT.isAcyclic.subsingleton_path c x |>.elim ⟨px, hpx⟩
      ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.cons
        SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])⟩)
  have hlen : py.length + 1 = 1 := by
    have := congrArg SimpleGraph.Walk.length hcat
    rw [hpx_eq, SimpleGraph.Walk.length_concat] at this
    simpa using this.symm
  cases py with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ => simp at hlen

/-- Branches of distinct neighbours of `c` are disjoint. -/
lemma treeBranch_disjoint_of_ne (hT : T.IsTree) {c u v x : V}
    (hu : T.Adj c u) (hv : T.Adj c v) (hne : u ≠ v)
    (hxu : x ∈ treeBranch T c u) : x ∉ treeBranch T c v := by
  intro hxv
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path c x
  have h1 := hT.isAcyclic.eq_snd_of_adj_start hp hu
    ((mem_treeBranch_iff_mem_path_support hT hu hp).mp hxu)
  have h2 := hT.isAcyclic.eq_snd_of_adj_start hp hv
    ((mem_treeBranch_iff_mem_path_support hT hv hp).mp hxv)
  exact hne (h1.trans h2.symm)

/-- Every node `x ≠ c` lies in `treeBranch T c u` for some neighbour `u` of `c`. -/
lemma exists_adj_mem_treeBranch_of_ne (hT : T.IsTree) {c x : V} (hne : x ≠ c) :
    ∃ u, T.Adj c u ∧ x ∈ treeBranch T c u := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path c x
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ hadj q =>
    refine ⟨u, hadj, (mem_treeBranch_iff_mem_path_support hT hadj hp).mpr ?_⟩
    simp [SimpleGraph.Walk.support_cons]

/-- Stepping along an edge `c ~ u ~ v` with `v ≠ c` moves into a strictly smaller branch. -/
lemma treeBranch_subset_of_adj_ne (hT : T.IsTree) {c u v : V}
    (hcu : T.Adj c u) (huv : T.Adj u v) (hne : v ≠ c) :
    treeBranch T u v ⊆ treeBranch T c u := by
  intro x hx
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path u x
  have hvq : v ∈ q.support := (mem_treeBranch_iff_mem_path_support hT huv hq).mp hx
  have hcq : c ∉ q.support := by
    intro hc
    have h1 := hT.isAcyclic.eq_snd_of_adj_start hq hcu.symm hc
    have h2 := hT.isAcyclic.eq_snd_of_adj_start hq huv hvq
    exact hne (h2.trans h1.symm)
  have hp : (SimpleGraph.Walk.cons hcu q).IsPath := SimpleGraph.Walk.IsPath.cons hq hcq
  exact (mem_treeBranch_iff_mem_path_support hT hcu hp).mpr (by simp [SimpleGraph.Walk.support_cons])

/-- A walk in `T` starting in `treeBranch T c u` and avoiding `c` stays in `treeBranch T c u`. -/
lemma mem_treeBranch_of_walk_avoiding (hT : T.IsTree) {c u x y : V} (hcu : T.Adj c u)
    (hx : x ∈ treeBranch T c u) (w : T.Walk x y) (havoid : c ∉ w.support) :
    y ∈ treeBranch T c u := by
  induction w with
  | nil => exact hx
  | @cons a b d hab w' ih =>
    have hb : b ∈ treeBranch T c u := by
      by_contra hnb
      have ⟨_, hbc⟩ := treeBranch_adj_eq hT hcu hx hnb hab
      subst hbc
      exact havoid (List.mem_cons_of_mem a w'.start_mem_support)
    exact ih hb (fun hc => havoid (List.mem_cons_of_mem a hc))

/-- Every walk from `treeBranch T v u` to `treeBranch T u v` contains both `u` and `v` in its
support. -/
lemma mem_support_of_walk_across_edge (hT : T.IsTree) {u v x y : V} (huv : T.Adj u v)
    (hx : x ∈ treeBranch T v u) (hy : y ∈ treeBranch T u v) (w : T.Walk x y) :
    u ∈ w.support ∧ v ∈ w.support := by
  induction w with
  | nil =>
    exact absurd hy (notMem_treeBranch_symm hx)
  | @cons a b d hab w' ih =>
    by_cases hb : b ∈ treeBranch T v u
    · obtain ⟨hu, hv⟩ := ih hb hy
      exact ⟨List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hv⟩
    · have ⟨hau, hbv⟩ := treeBranch_adj_eq hT huv.symm hx hb hab
      subst hau; subst hbv
      exact ⟨by simp, List.mem_cons_of_mem a w'.start_mem_support⟩

/-- If `s(u, v)` is an edge on a path `p : T.Walk t₁ t₂`, then `t₁` and `t₂` lie on opposite
branches of `s(u, v)`. -/
lemma edge_mem_path_sides (hT : T.IsTree) {t₁ t₂ u v : V} {p : T.Walk t₁ t₂} (hp : p.IsPath)
    (he : s(u, v) ∈ p.edges) :
    T.Adj u v ∧
      ((t₁ ∈ treeBranch T v u ∧ t₂ ∈ treeBranch T u v) ∨
       (t₁ ∈ treeBranch T u v ∧ t₂ ∈ treeBranch T v u)) := by
  induction p with
  | nil => simp at he
  | @cons a b d hab q ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have ha_not : a ∉ q.support := hnd.1
    have hq_path : q.IsPath := hp.of_cons
    rcases he with heq | hmem
    · rw [Sym2.eq_iff] at heq
      have hd : d ∈ treeBranch T a b :=
        mem_treeBranch_of_walk_avoiding hT hab (adj_mem_treeBranch hT hab) q ha_not
      have ha : a ∈ treeBranch T b a := adj_mem_treeBranch hT hab.symm
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hab, Or.inl ⟨ha, hd⟩⟩
      · exact ⟨hab.symm, Or.inr ⟨ha, hd⟩⟩
    · obtain ⟨huv, hside⟩ := ih hq_path hmem
      have hu_q : u ∈ q.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges q hmem
      have hv_q : v ∈ q.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges q hmem
      refine ⟨huv, ?_⟩
      rcases hside with ⟨hb, hd⟩ | ⟨hb, hd⟩
      · left
        refine ⟨?_, hd⟩
        by_contra hna
        have ⟨_, hav⟩ := treeBranch_adj_eq hT huv.symm hb hna hab.symm
        exact ha_not (hav ▸ hv_q)
      · right
        refine ⟨?_, hd⟩
        by_contra hna
        have ⟨_, hau⟩ := treeBranch_adj_eq hT huv hb hna hab.symm
        exact ha_not (hau ▸ hu_q)

end TreeBranch

/-! ## Adhesion separation and connected sets outside a bag -/

private lemma mem_of_mem_support_map_induce {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {a b : {v : V // P v}} (w : (G.induce {v | P v}).Walk a b) {z : V}
    (hz : z ∈ (w.map (SimpleGraph.Embedding.induce {v | P v}).toHom).support) : P z := by
  induction w with
  | @nil u =>
    simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ u.2
  | @cons x y d _ w' ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact x.2
    · exact ih hz'

/-- Every `(t₁, t₂)`-adhesion of a tree decomposition `D` of `G` separates any `X₁ ⊆ D.bag t₁`
from any `X₂ ⊆ D.bag t₂`. -/
lemma TreeDecomp.IsTreeDecomposition.pathAdhesion_isSeparator {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {t₁ t₂ : Fin D.k} {X₁ X₂ A : Finset ℕ}
    (h₁ : X₁ ⊆ D.bag t₁) (h₂ : X₂ ⊆ D.bag t₂) (hA : D.IsPathAdhesion t₁ t₂ A) :
    G.IsSeparator X₁ X₂ A := by
  classical
  have hT : D.tree.IsTree := hD.2.2.1
  rcases hA with ⟨p, hp, u₀, v₀, he, rfl⟩
  obtain ⟨huv₀, hside⟩ := edge_mem_path_sides hT hp he
  -- Orient `(u, v)` so `t₁ ∈ treeBranch D.tree v u` and `t₂ ∈ treeBranch D.tree u v`.
  suffices h : ∀ u v : Fin D.k, D.tree.Adj u v →
      t₁ ∈ treeBranch D.tree v u → t₂ ∈ treeBranch D.tree u v →
      G.IsSeparator X₁ X₂ (D.bag u ∩ D.bag v) by
    rcases hside with ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩
    · exact h u₀ v₀ huv₀ ht₁ ht₂
    · rw [Finset.inter_comm]
      exact h v₀ u₀ huv₀.symm ht₁ ht₂
  intro u v huv ht₁ ht₂
  let X : Finset ℕ := (Finset.range G.n).filter (fun x => ∃ t : Fin D.k, t ∈ treeBranch D.tree v u ∧ x ∈ D.bag t)
  let Y : Finset ℕ := (Finset.range G.n).filter (fun x => ∃ t : Fin D.k, t ∈ treeBranch D.tree u v ∧ x ∈ D.bag t)
  have hsep : G.IsSeparation X Y := by
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, X, Y]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 x hx
        rcases mem_treeBranch_or_symm hT huv t with htv | htu
        · exact Or.inr ⟨hx, t, htv, ht⟩
        · exact Or.inl ⟨hx, t, htu, ht⟩
    · intro a ha b hb hab
      obtain ⟨e, he_mem, hje⟩ : ∃ e ∈ G.edges, Joins e a b := hab.2
      obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e he_mem
      have hat : a ∈ D.bag t ∧ b ∈ D.bag t := by
        rcases hje with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ht1, ht2⟩
        · exact ⟨ht2, ht1⟩
      have ha_lt : a < G.n := hD.2.2.2.2.1 t a hat.1
      have hb_lt : b < G.n := hD.2.2.2.2.1 t b hat.2
      rcases mem_treeBranch_or_symm hT huv t with htv | htu
      · have : a ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, t, htv, hat.1⟩
        exact (Finset.mem_sdiff.mp ha).2 this
      · have : b ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, t, htu, hat.2⟩
        exact (Finset.mem_sdiff.mp hb).2 this
  have hXY_eq : X ∩ Y = D.bag u ∩ D.bag v := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range, X, Y]
    constructor
    · rintro ⟨⟨hx, s₁, hs₁, hxs₁⟩, ⟨_, s₂, hs₂, hxs₂⟩⟩
      have hconn := hD.2.2.2.2.2.2.2 x hx
      obtain ⟨w⟩ := hconn ⟨s₁, hxs₁⟩ ⟨s₂, hxs₂⟩
      let w' : D.tree.Walk s₁ s₂ := w.map (SimpleGraph.Embedding.induce _).toHom
      obtain ⟨hu_supp, hv_supp⟩ := mem_support_of_walk_across_edge hT huv hs₁ hs₂ w'
      exact ⟨mem_of_mem_support_map_induce w hu_supp, mem_of_mem_support_map_induce w hv_supp⟩
    · rintro ⟨hxu, hxv⟩
      have hx_lt : x < G.n := hD.2.2.2.2.1 u x hxu
      exact ⟨⟨hx_lt, u, adj_mem_treeBranch hT huv.symm, hxu⟩,
             ⟨hx_lt, v, adj_mem_treeBranch hT huv, hxv⟩⟩
  have hX₁ : X₁ ⊆ X := by
    intro x hx
    have hxt₁ : x ∈ D.bag t₁ := h₁ hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hD.2.2.2.2.1 t₁ x hxt₁), t₁, ht₁, hxt₁⟩
  have hX₂ : X₂ ⊆ Y := by
    intro x hx
    have hxt₂ : x ∈ D.bag t₂ := h₂ hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hD.2.2.2.2.1 t₂ x hxt₂), t₂, ht₂, hxt₂⟩
  rw [← hXY_eq]
  exact hsep.isSeparator hD.graph_isValid hX₁ hX₂

/-- General branch-localization lemma: suppose `D` covers all vertices of `U` with connected
occurrence subtrees, and every edge of `H` inside `U` has both ends in some bag of `D`. Then for
any node `c` and any nonempty `H`-connected subset `C ⊆ U \ D.bag c`, there is a neighbour `u` of
`c` in `D.tree` such that every bag containing any vertex of `C` lies in `treeBranch D.tree c u`. -/
lemma exists_branch_of_connected_outside_bag {U : Finset ℕ} {D : TreeDecomp} {H : SimpleGraph ℕ}
    (hT : D.tree.IsTree)
    (hcover : ∀ v ∈ U, ∃ t : Fin D.k, v ∈ D.bag t)
    (hedge : ∀ a ∈ U, ∀ b ∈ U, H.Adj a b → ∃ t : Fin D.k, a ∈ D.bag t ∧ b ∈ D.bag t)
    (hconn : ∀ v ∈ U, (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Connected)
    (c : Fin D.k) {C : Finset ℕ} (hCU : C ⊆ U) (hdisj : Disjoint C (D.bag c))
    (hne : C.Nonempty) (hCconn : (H.induce (C : Set ℕ)).Connected) :
    ∃ u : Fin D.k, D.tree.Adj c u ∧
      ∀ v ∈ C, ∀ t : Fin D.k, v ∈ D.bag t → t ∈ treeBranch D.tree c u := by
  -- First, for every single vertex `v ∈ C`, all bags containing `v` lie in one branch at `c`.
  have hv_branch : ∀ v ∈ C, ∃ u : Fin D.k, D.tree.Adj c u ∧
      ∀ t : Fin D.k, v ∈ D.bag t → t ∈ treeBranch D.tree c u := by
    intro v hv
    obtain ⟨t₀, ht₀⟩ := hcover v (hCU hv)
    have ht₀_ne : t₀ ≠ c := fun h =>
      Finset.disjoint_left.mp hdisj hv (h ▸ ht₀)
    obtain ⟨u, hcu, ht₀_br⟩ := exists_adj_mem_treeBranch_of_ne hT ht₀_ne
    refine ⟨u, hcu, fun t ht => ?_⟩
    obtain ⟨w⟩ := hconn v (hCU hv) ⟨t₀, ht₀⟩ ⟨t, ht⟩
    let w' : D.tree.Walk t₀ t := w.map (SimpleGraph.Embedding.induce _).toHom
    have hc_not : c ∉ w'.support := fun hc =>
      Finset.disjoint_left.mp hdisj hv (mem_of_mem_support_map_induce w hc)
    exact mem_treeBranch_of_walk_avoiding hT hcu ht₀_br w' hc_not
  -- Pick a base vertex `v₀ ∈ C` and its branch `u₀`.
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨u₀, hcu₀, hv₀_br⟩ := hv_branch v₀ hv₀
  refine ⟨u₀, hcu₀, fun v hv => ?_⟩
  -- Walk from `v₀` to `v` inside `C`; each edge forces the same branch.
  obtain ⟨w⟩ := hCconn ⟨v₀, hv₀⟩ ⟨v, hv⟩
  have hsame : ∀ {x y : (C : Set ℕ)} (w : (H.induce (C : Set ℕ)).Walk x y),
      (∀ t : Fin D.k, x.1 ∈ D.bag t → t ∈ treeBranch D.tree c u₀) →
      (∀ t : Fin D.k, y.1 ∈ D.bag t → t ∈ treeBranch D.tree c u₀) := by
    intro x y w hx_br
    induction w with
    | nil => exact hx_br
    | @cons a b d hab w' ih =>
      apply ih
      obtain ⟨t, hat, hbt⟩ := hedge a.1 (hCU a.2) b.1 (hCU b.2) hab
      have ht_u₀ : t ∈ treeBranch D.tree c u₀ := hx_br t hat
      obtain ⟨ub, hcub, hb_br⟩ := hv_branch b.1 b.2
      have ht_ub : t ∈ treeBranch D.tree c ub := hb_br t hbt
      have hub_eq : ub = u₀ := by
        by_contra hne_u
        exact treeBranch_disjoint_of_ne hT hcub hcu₀ hne_u ht_ub ht_u₀
      exact hub_eq ▸ hb_br
  exact hsame w hv₀_br

end MinorDecomp
