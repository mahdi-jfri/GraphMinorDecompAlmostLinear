module

public import MinorDecomp.Lean.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Existence of `h`-lean tree decompositions (`exists_isLean`)

This file proves that every valid finite graph `G` admits an `h`-lean tree decomposition for every
`h ≥ 1` (`exists_isLean`), following the Bellenbaum–Diestel refinement proof used in Section 15.4
of Korhonen (arXiv:2411.02658v1, Lemmas 15.23–15.31; originally Bellenbaum–Diestel 2002 and
Carmesin–Diestel–Hamann–Hundertmark 2014).

The adhesion bound (Korhonen Lemma 15.24) is proved directly via a separator argument, avoiding any
dependence on Menger's theorem.
-/

public section

namespace MinorDecomp

/-! ## Abstract tree decompositions and conversion to `TreeDecomp` -/

structure AbsTD (G : Graph) where
  k : ℕ
  tree : SimpleGraph (Fin k)
  bag : Fin k → Finset ℕ
  isTree : tree.IsTree
  sub_range : ∀ t, bag t ⊆ Finset.range G.n
  cover : ∀ v < G.n, ∃ t, v ∈ bag t
  edge_cover : ∀ e ∈ G.edges, ∃ t, e.1 ∈ bag t ∧ e.2 ∈ bag t
  conn : ∀ v < G.n, (tree.induce {t : Fin k | v ∈ bag t}).Connected

private def AbsTD.AdhLt {G : Graph} (D : AbsTD G) (h : ℕ) : Prop :=
  ∀ s t : Fin D.k, D.tree.Adj s t → (D.bag s ∩ D.bag t).card < h

@[expose] def AbsTD.IsPathAdh {G : Graph} (D : AbsTD G) (t₁ t₂ : Fin D.k) (A : Finset ℕ) : Prop :=
  ∃ (p : D.tree.Walk t₁ t₂), p.IsPath ∧
    ∃ u v : Fin D.k, s(u, v) ∈ p.edges ∧ A = D.bag u ∩ D.bag v

private def AbsTD.IsAbsLean {G : Graph} (D : AbsTD G) (h : ℕ) : Prop :=
  D.AdhLt h ∧
  ∀ (t₁ t₂ : Fin D.k) (X₁ X₂ : Finset ℕ),
    X₁ ⊆ D.bag t₁ → X₂ ⊆ D.bag t₂ →
    ∀ S : Finset ℕ, G.IsSeparator X₁ X₂ S →
    S.card < min h (min X₁.card X₂.card) →
    ∃ A, D.IsPathAdh t₁ t₂ A ∧ A.card ≤ S.card

private noncomputable def AbsTD.toTreeDecomp {G : Graph} (D : AbsTD G) : TreeDecomp := by
  classical
  refine
    { bags := (List.finRange D.k).map (fun t => (D.bag t).toList)
      treeEdges := ((List.finRange D.k).flatMap fun s =>
        (List.finRange D.k).filterMap fun t =>
          if s.1 < t.1 ∧ D.tree.Adj s t then some (s.1, t.1) else none) }

private lemma AbsTD.toTreeDecomp_k {G : Graph} (D : AbsTD G) : D.toTreeDecomp.k = D.k := by
  simp [AbsTD.toTreeDecomp, TreeDecomp.k]

private lemma AbsTD.toTreeDecomp_bag {G : Graph} (D : AbsTD G) (t : Fin D.k) :
    D.toTreeDecomp.bag t.1 = D.bag t := by
  classical
  simp only [AbsTD.toTreeDecomp, TreeDecomp.bag]
  have hlt : t.1 < ((List.finRange D.k).map (fun t => (D.bag t).toList)).length := by
    simp [t.2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  ext v
  simp

private lemma AbsTD.mem_toTreeDecomp_treeEdges {G : Graph} (D : AbsTD G) {e : ℕ × ℕ} :
    e ∈ D.toTreeDecomp.treeEdges ↔
      ∃ s t : Fin D.k, s.1 < t.1 ∧ D.tree.Adj s t ∧ e = (s.1, t.1) := by
  classical
  simp only [AbsTD.toTreeDecomp, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨s, t, h⟩
    split_ifs at h with hc
    · injection h with heq
      exact ⟨s, t, hc.1, hc.2, heq.symm⟩
  · rintro ⟨s, t, hlt, hadj, rfl⟩
    refine ⟨s, t, ?_⟩
    simp [hlt, hadj]

private lemma AbsTD.toTreeDecomp_tree_adj {G : Graph} (D : AbsTD G)
    (s t : Fin D.toTreeDecomp.k) :
    D.toTreeDecomp.tree.Adj s t ↔
      D.tree.Adj ⟨s.1, D.toTreeDecomp_k ▸ s.2⟩ ⟨t.1, D.toTreeDecomp_k ▸ t.2⟩ := by
  simp only [TreeDecomp.tree, AbsTD.mem_toTreeDecomp_treeEdges, Joins]
  constructor
  · rintro ⟨_, e, ⟨a, b, _, hadj, rfl⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have ha : a = ⟨s.1, D.toTreeDecomp_k ▸ s.2⟩ := Fin.ext h1
      have hb : b = ⟨t.1, D.toTreeDecomp_k ▸ t.2⟩ := Fin.ext h2
      rwa [← ha, ← hb]
    · have ha : a = ⟨t.1, D.toTreeDecomp_k ▸ t.2⟩ := Fin.ext h1
      have hb : b = ⟨s.1, D.toTreeDecomp_k ▸ s.2⟩ := Fin.ext h2
      exact (ha ▸ hb ▸ hadj).symm
  · intro hadj
    have hne : s ≠ t := fun h => by
      have : (⟨s.1, D.toTreeDecomp_k ▸ s.2⟩ : Fin D.k) = ⟨t.1, D.toTreeDecomp_k ▸ t.2⟩ :=
        Fin.ext (by rw [h])
      exact D.tree.ne_of_adj hadj this
    refine ⟨hne, ?_⟩
    have hne_val : s.1 ≠ t.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact ⟨(s.1, t.1), ⟨⟨s.1, D.toTreeDecomp_k ▸ s.2⟩, ⟨t.1, D.toTreeDecomp_k ▸ t.2⟩,
        hlt, hadj, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(t.1, s.1), ⟨⟨t.1, D.toTreeDecomp_k ▸ t.2⟩, ⟨s.1, D.toTreeDecomp_k ▸ s.2⟩,
        hgt, hadj.symm, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

private def AbsTD.treeIso {G : Graph} (D : AbsTD G) : D.toTreeDecomp.tree ≃g D.tree where
  toFun t := ⟨t.1, D.toTreeDecomp_k ▸ t.2⟩
  invFun t := ⟨t.1, D.toTreeDecomp_k.symm ▸ t.2⟩
  left_inv t := by ext; rfl
  right_inv t := by ext; rfl
  map_rel_iff' := by
    intro s t
    exact (D.toTreeDecomp_tree_adj s t).symm

private lemma AbsTD.toTreeDecomp_isLean {G : Graph} (D : AbsTD G) (h0 : G.n = 0 → D.k = 1)
    {h : ℕ} (hl : D.IsAbsLean h) : D.toTreeDecomp.IsLean G h := by
  classical
  have hTD : D.toTreeDecomp.IsTreeDecomposition G := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rw [D.mem_toTreeDecomp_treeEdges] at he
      rcases he with ⟨s, t, hlt, _, rfl⟩
      rw [D.toTreeDecomp_k]
      exact ⟨s.2, t.2, Nat.ne_of_lt hlt⟩
    · have hnodup_edges : D.toTreeDecomp.treeEdges.Nodup := by
        unfold AbsTD.toTreeDecomp
        dsimp only
        rw [List.nodup_flatMap]
        refine ⟨fun s _ => ?_, ?_⟩
        · exact (List.nodup_finRange D.k).filterMap (fun t₁ t₂ e h1 h2 => by
            split_ifs at h1 h2
            · injection h1 with he1; injection h2 with he2
              exact Fin.ext (congrArg Prod.snd (he1.trans he2.symm))
            all_goals cases h1 <;> cases h2)
        · exact List.Pairwise.imp_of_mem (fun {s₁ s₂} _ _ hne e h1 h2 => by
            rw [List.mem_filterMap] at h1 h2
            rcases h1 with ⟨t₁, _, ht₁⟩
            rcases h2 with ⟨t₂, _, ht₂⟩
            split_ifs at ht₁ ht₂
            · injection ht₁ with he1; injection ht₂ with he2
              exact hne (Fin.ext (congrArg Prod.fst (he1.trans he2.symm)))
            all_goals cases ht₁ <;> cases ht₂) (List.nodup_finRange D.k)
      have hlt_all : ∀ e ∈ D.toTreeDecomp.treeEdges, e.1 < e.2 := by
        intro e he
        rw [D.mem_toTreeDecomp_treeEdges] at he
        rcases he with ⟨s, t, hlt, _, rfl⟩; exact hlt
      exact List.Nodup.map_on (fun e₁ h₁ e₂ h₂ heq => by
        have hlt1 := hlt_all e₁ h₁
        have hlt2 := hlt_all e₂ h₂
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · omega) hnodup_edges
    · exact D.treeIso.isTree_iff.mpr D.isTree
    · rw [D.toTreeDecomp_k]; exact h0
    · intro t v hv
      have hbag : D.toTreeDecomp.bag t.1 = D.bag (D.treeIso t) := D.toTreeDecomp_bag (D.treeIso t)
      change v ∈ D.toTreeDecomp.bag t.1 at hv
      rw [hbag] at hv
      exact Finset.mem_range.mp (D.sub_range _ hv)
    · intro v hv
      obtain ⟨t, ht⟩ := D.cover v hv
      refine ⟨D.treeIso.symm t, ?_⟩
      change v ∈ D.toTreeDecomp.bag t.1
      rwa [D.toTreeDecomp_bag t]
    · intro e he
      obtain ⟨t, h1, h2⟩ := D.edge_cover e he
      refine ⟨D.treeIso.symm t, ?_, ?_⟩
      · change e.1 ∈ D.toTreeDecomp.bag t.1; rwa [D.toTreeDecomp_bag t]
      · change e.2 ∈ D.toTreeDecomp.bag t.1; rwa [D.toTreeDecomp_bag t]
    · intro v hv
      have hconn := D.conn v hv
      have heq_set : ∀ t : Fin D.toTreeDecomp.k,
          v ∈ D.toTreeDecomp.bag t.1 ↔ v ∈ D.bag (D.treeIso t) := by
        intro t
        have hbag : D.toTreeDecomp.bag t.1 = D.bag (D.treeIso t) := D.toTreeDecomp_bag (D.treeIso t)
        rw [hbag]
      refine { preconnected := fun a b => ?_, nonempty := ?_ }
      · obtain ⟨w⟩ := hconn ⟨D.treeIso a.1, (heq_set a.1).mp a.2⟩
          ⟨D.treeIso b.1, (heq_set b.1).mp b.2⟩
        let f : D.tree.induce {t : Fin D.k | v ∈ D.bag t} →g
            D.toTreeDecomp.tree.induce {t : Fin D.toTreeDecomp.k | v ∈ D.toTreeDecomp.bag t.1} :=
          { toFun := fun x => ⟨D.treeIso.symm x.1, by
              have := D.toTreeDecomp_bag x.1
              change v ∈ D.toTreeDecomp.bag x.1.1
              rw [this]; exact x.2⟩
            map_rel' := fun {x y} hxy => by
              change D.toTreeDecomp.tree.Adj (D.treeIso.symm x.1) (D.treeIso.symm y.1)
              exact D.treeIso.symm.map_rel_iff.mpr hxy }
        have hw := (w.map f).reachable
        have ha : f ⟨D.treeIso a.1, (heq_set a.1).mp a.2⟩ = a := by ext; rfl
        have hb : f ⟨D.treeIso b.1, (heq_set b.1).mp b.2⟩ = b := by ext; rfl
        rw [ha, hb] at hw
        exact hw
      · obtain ⟨⟨t, ht⟩⟩ := hconn.nonempty
        exact ⟨⟨D.treeIso.symm t,
          by change v ∈ D.toTreeDecomp.bag t.1; rw [D.toTreeDecomp_bag t]; exact ht⟩⟩
  refine ⟨hTD, ?_, ?_⟩
  · intro s t hst
    have h1 : D.toTreeDecomp.bag s.1 = D.bag (D.treeIso s) := D.toTreeDecomp_bag (D.treeIso s)
    have h2 : D.toTreeDecomp.bag t.1 = D.bag (D.treeIso t) := D.toTreeDecomp_bag (D.treeIso t)
    change (D.toTreeDecomp.bag s.1 ∩ D.toTreeDecomp.bag t.1).card < h
    rw [h1, h2]
    exact hl.1 (D.treeIso s) (D.treeIso t) (D.treeIso.map_rel_iff.mpr hst)
  · intro t₁ t₂ X₁ X₂ h₁ h₂ S hS hlt
    have hb1 : D.toTreeDecomp.bag t₁.1 = D.bag (D.treeIso t₁) := D.toTreeDecomp_bag (D.treeIso t₁)
    have hb2 : D.toTreeDecomp.bag t₂.1 = D.bag (D.treeIso t₂) := D.toTreeDecomp_bag (D.treeIso t₂)
    obtain ⟨A, ⟨p, hp, u, v, huv, rfl⟩, hAcard⟩ :=
      hl.2 (D.treeIso t₁) (D.treeIso t₂) X₁ X₂ (hb1 ▸ h₁) (hb2 ▸ h₂) S hS hlt
    refine ⟨D.bag u ∩ D.bag v, ?_, hAcard⟩
    let p' : D.toTreeDecomp.tree.Walk t₁ t₂ :=
      (p.map D.treeIso.symm.toHom).copy (D.treeIso.left_inv t₁) (D.treeIso.left_inv t₂)
    refine ⟨p', ?_, D.treeIso.symm u, D.treeIso.symm v, ?_, ?_⟩
    · exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hp.map D.treeIso.symm.injective)
    · have hed : s(D.treeIso.symm u, D.treeIso.symm v) ∈ (p.map D.treeIso.symm.toHom).edges := by
        rw [SimpleGraph.Walk.edges_map]
        exact List.mem_map.mpr ⟨s(u, v), huv, rfl⟩
      have hcp := SimpleGraph.Walk.edges_copy (p.map D.treeIso.symm.toHom)
        (D.treeIso.left_inv t₁) (D.treeIso.left_inv t₂)
      change s(D.treeIso.symm u, D.treeIso.symm v) ∈
        ((p.map D.treeIso.symm.toHom).copy (D.treeIso.left_inv t₁) (D.treeIso.left_inv t₂)).edges
      rw [hcp]
      exact hed
    · change D.bag u ∩ D.bag v = D.toTreeDecomp.bag u.1 ∩ D.toTreeDecomp.bag v.1
      rw [D.toTreeDecomp_bag u, D.toTreeDecomp_bag v]

/-! ## Separations, walks, and tree descendants -/

private lemma mem_of_mem_support_map_induce {V : Type*} {T : SimpleGraph V} {P : V → Prop}
    {a b : ↑{x : V | P x}} (w : (T.induce {x | P x}).Walk a b) {z : V}
    (hz : z ∈ (w.map (SimpleGraph.Embedding.induce {x | P x}).toHom).support) : P z := by
  induction w with
  | @nil x =>
    simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact x.2
  | @cons x y d _ wt ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact x.2
    · exact ih hz'

lemma exists_separation_of_isSeparator {G : Graph} (hG : G.IsValid)
    {X₁ X₂ S : Finset ℕ} (h₁ : X₁ ⊆ Finset.range G.n) (h₂ : X₂ ⊆ Finset.range G.n)
    (hS : G.IsSeparator X₁ X₂ S) :
    ∃ C₁ C₂ : Finset ℕ, G.IsSeparation C₁ C₂ ∧ X₁ ⊆ C₁ ∧ X₂ ⊆ C₂ ∧ C₁ ∩ C₂ = S := by
  classical
  let P : ℕ → Prop := fun x => x < G.n ∧ x ∉ S
  let R : Finset ℕ := (Finset.range G.n \ S).filter fun w =>
    ∃ (u : ℕ) (_ : u ∈ X₁ \ S) (hu : P u) (hw : P w),
      (G.adj.induce {x | P x}).Reachable ⟨u, hu⟩ ⟨w, hw⟩
  let C₁ : Finset ℕ := S ∪ R
  let C₂ : Finset ℕ := (Finset.range G.n \ C₁) ∪ S
  have hC₁_sub : C₁ ⊆ Finset.range G.n := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvS | hvR
    · exact hS.1 hvS
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvR).1).1
  refine ⟨C₁, C₂, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext v
    simp only [C₂, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hv | (⟨hv, _⟩ | hv))
      · exact hC₁_sub hv
      · exact hv
      · exact hS.1 hv
    · intro hv
      by_cases h : v ∈ C₁
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hv, h⟩)
  · intro a ha b hb hab
    rw [Finset.mem_sdiff] at ha hb
    have haS : a ∉ S := fun h => ha.2 (Finset.mem_union_right _ h)
    have haR : a ∈ R := (Finset.mem_union.mp ha.1).resolve_left haS
    obtain ⟨_, u, hu, huP, haP, hreach⟩ := Finset.mem_filter.mp haR
    have hbC₁ : b ∉ C₁ := hb.2
    have hbS : b ∉ S := fun h => hbC₁ (Finset.mem_union_left R h)
    have hb_lt : b < G.n := (hG.adj_lt hab).2
    have hstep : (G.adj.induce {x | P x}).Adj ⟨a, haP⟩ ⟨b, hb_lt, hbS⟩ := hab
    have hbR : b ∈ R := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hb_lt, hbS⟩,
        u, hu, huP, ⟨hb_lt, hbS⟩, hreach.trans hstep.reachable⟩
    exact hbC₁ (Finset.mem_union_right S hbR)
  · intro u hu
    by_cases huS : u ∈ S
    · exact Finset.mem_union_left R huS
    · apply Finset.mem_union_right S
      have hu_lt : u < G.n := Finset.mem_range.mp (h₁ hu)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu_lt, huS⟩,
          u, Finset.mem_sdiff.mpr ⟨hu, huS⟩, ⟨hu_lt, huS⟩, ⟨hu_lt, huS⟩, SimpleGraph.Reachable.refl _⟩
  · intro v hv
    by_cases hvS : v ∈ S
    · exact Finset.mem_union_right _ hvS
    · apply Finset.mem_union_left S
      refine Finset.mem_sdiff.mpr ⟨h₂ hv, fun hvC₁ => ?_⟩
      have hvR : v ∈ R := (Finset.mem_union.mp hvC₁).resolve_left hvS
      obtain ⟨_, u, hu, huP, hvP, ⟨w⟩⟩ := Finset.mem_filter.mp hvR
      let w' : G.adj.Walk u v := w.map (SimpleGraph.Embedding.induce {x | P x}).toHom
      obtain ⟨z, hz_supp, hzS⟩ :=
        (Graph.isSeparator_iff_walk.mp hS).2 u (Finset.mem_sdiff.mp hu).1 v hv w'
      exact (mem_of_mem_support_map_induce w hz_supp).2 hzS
  · ext v
    simp only [C₁, C₂, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hv1, ⟨_, hnv1⟩ | hvS⟩
      · exact absurd hv1 hnv1
      · exact hvS
    · intro hvS
      exact ⟨Or.inl hvS, Or.inr hvS⟩

lemma walk_support_lt_of_isValid {G : Graph} (hG : G.IsValid) {a b : ℕ}
    (p : G.adj.Walk a b) (hb : b < G.n) : ∀ w ∈ p.support, w < G.n := by
  induction p with
  | nil => simp [hb]
  | @cons x y d hxy p' ih =>
    intro w hw
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact (hG.adj_lt hxy).1
    · exact ih hb w hw'

lemma walk_last_mem_sep {G : Graph} (hG : G.IsValid) {C₁ C₂ : Finset ℕ}
    (hsep : G.IsSeparation C₁ C₂) {a b : ℕ} (ha : a ∈ C₁) (hb : b ∈ C₂) (p : G.adj.Walk a b) :
    ∃ (u : ℕ) (q : G.adj.Walk u b),
      u ∈ C₁ ∩ C₂ ∧ (∀ w ∈ q.support, w ∈ p.support) ∧ ∀ w ∈ q.support.tail, w ∈ C₂ \ C₁ := by
  have hgen : ∀ {x y : ℕ} (p : G.adj.Walk x y), y ∈ C₂ → (∃ w ∈ p.support, w ∈ C₁) →
      ∃ (u : ℕ) (q : G.adj.Walk u y),
        u ∈ C₁ ∩ C₂ ∧ (∀ w ∈ q.support, w ∈ p.support) ∧ ∀ w ∈ q.support.tail, w ∈ C₂ \ C₁ := by
    intro x y p
    induction p with
    | nil =>
      intro hd hex
      rcases hex with ⟨w, hw, hwC₁⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact ⟨_, SimpleGraph.Walk.nil, Finset.mem_inter.mpr ⟨hwC₁, hd⟩, fun _ h => h, by simp⟩
    | @cons x y d hxy p' ih =>
      intro hd hex
      by_cases hex' : ∃ w ∈ p'.support, w ∈ C₁
      · obtain ⟨u, q, hu, hq_sub, hq_tail⟩ := ih hd hex'
        exact ⟨u, q, hu, fun w hw => List.mem_cons_of_mem x (hq_sub w hw), hq_tail⟩
      · have hxC₁ : x ∈ C₁ := by
          rcases hex with ⟨w, hw, hwC₁⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact hwC₁
          · exact absurd ⟨w, hw', hwC₁⟩ hex'
        have htail : ∀ w ∈ p'.support, w ∈ C₂ \ C₁ := by
          intro w hw
          have hw_notC₁ : w ∉ C₁ := fun h => hex' ⟨w, hw, h⟩
          have hw_lt : w < G.n :=
            walk_support_lt_of_isValid hG p' (Finset.mem_range.mp (hsep.subset_range_right hd)) w hw
          have hw_un : w ∈ C₁ ∪ C₂ := by rw [hsep.1]; exact Finset.mem_range.mpr hw_lt
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hw_un).resolve_left hw_notC₁, hw_notC₁⟩
        have hyC₂ : y ∈ C₂ \ C₁ := htail y p'.start_mem_support
        have hxC₂ : x ∈ C₂ := by
          by_contra hx_notC₂
          exact hsep.2 x (Finset.mem_sdiff.mpr ⟨hxC₁, hx_notC₂⟩) y hyC₂ hxy
        exact ⟨x, SimpleGraph.Walk.cons hxy p', Finset.mem_inter.mpr ⟨hxC₁, hxC₂⟩,
          fun _ hw => hw, by simpa [SimpleGraph.Walk.support_cons] using htail⟩
  exact hgen p hb ⟨a, p.start_mem_support, ha⟩

/-- Edge-separation lemma on `AbsTD G`: across an edge `u ~ v` of `D.tree`, `D.bag u ∩ D.bag v`
separates any subset of `D.bag t₁` (on the `u`-side) from any subset of `D.bag t₂` (on the `v`-side). -/
lemma AbsTD.edge_isSeparator {G : Graph} (hG : G.IsValid) (D : AbsTD G)
    {u v t₁ t₂ : Fin D.k} (huv : D.tree.Adj u v)
    (ht₁ : t₁ ∈ treeBranch D.tree v u) (ht₂ : t₂ ∈ treeBranch D.tree u v)
    {X₁ X₂ : Finset ℕ} (h₁ : X₁ ⊆ D.bag t₁) (h₂ : X₂ ⊆ D.bag t₂) :
    G.IsSeparator X₁ X₂ (D.bag u ∩ D.bag v) := by
  classical
  have hT := D.isTree
  let X : Finset ℕ := (Finset.range G.n).filter fun x =>
    ∃ t : Fin D.k, t ∈ treeBranch D.tree v u ∧ x ∈ D.bag t
  let Y : Finset ℕ := (Finset.range G.n).filter fun x =>
    ∃ t : Fin D.k, t ∈ treeBranch D.tree u v ∧ x ∈ D.bag t
  have hsep : G.IsSeparation X Y := by
    refine ⟨?_, ?_⟩
    · ext x
      simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        obtain ⟨t, ht⟩ := D.cover x hx
        rcases mem_treeBranch_or_symm hT huv t with htv | htu
        · exact Or.inr ⟨hx, t, htv, ht⟩
        · exact Or.inl ⟨hx, t, htu, ht⟩
    · intro a ha b hb hab
      obtain ⟨e, he, hje⟩ := hab.2
      obtain ⟨t, ht1, ht2⟩ := D.edge_cover e he
      have hat : a ∈ D.bag t ∧ b ∈ D.bag t := by
        rcases hje with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ht1, ht2⟩
        · exact ⟨ht2, ht1⟩
      have ha_lt := Finset.mem_range.mp (D.sub_range t hat.1)
      have hb_lt := Finset.mem_range.mp (D.sub_range t hat.2)
      rcases mem_treeBranch_or_symm hT huv t with htv | htu
      · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, t, htv, hat.1⟩)
      · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, t, htu, hat.2⟩)
  have hXY : X ∩ Y = D.bag u ∩ D.bag v := by
    ext x
    simp only [X, Y, Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hx, s₁, hs₁, hxs₁⟩, ⟨_, s₂, hs₂, hxs₂⟩⟩
      obtain ⟨w⟩ := D.conn x hx ⟨s₁, hxs₁⟩ ⟨s₂, hxs₂⟩
      let w' : D.tree.Walk s₁ s₂ := w.map (SimpleGraph.Embedding.induce {t : Fin D.k | x ∈ D.bag t}).toHom
      obtain ⟨hu_s, hv_s⟩ := mem_support_of_walk_across_edge hT huv hs₁ hs₂ w'
      exact ⟨mem_of_mem_support_map_induce w hu_s, mem_of_mem_support_map_induce w hv_s⟩
    · rintro ⟨hxu, hxv⟩
      have hx_lt := Finset.mem_range.mp (D.sub_range u hxu)
      exact ⟨⟨hx_lt, u, adj_mem_treeBranch hT huv.symm, hxu⟩,
             ⟨hx_lt, v, adj_mem_treeBranch hT huv, hxv⟩⟩
  rw [← hXY]
  refine hsep.isSeparator hG ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨D.sub_range t₁ (h₁ hx), t₁, ht₁, h₁ hx⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨D.sub_range t₂ (h₂ hx), t₂, ht₂, h₂ hx⟩

/-! ## Descendants and distance to a tree path -/

@[expose] def IsDesc {V : Type*} (T : SimpleGraph V) (root t x : V) : Prop :=
  ∀ p : T.Walk x root, p.IsPath → t ∈ p.support

@[expose] def IsStrictDesc {V : Type*} (T : SimpleGraph V) (root t x : V) : Prop :=
  IsDesc T root t x ∧ x ≠ t

lemma isDesc_root {V : Type*} {T : SimpleGraph V} (root x : V) :
    IsDesc T root root x :=
  fun p _ => p.end_mem_support

lemma isStrictDesc_of_mem_treeBranch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {root t c x : V} (htc : T.Adj t c) (hroot : root ∈ treeBranch T c t)
    (hx : x ∈ treeBranch T t c) : IsStrictDesc T root t x := by
  refine ⟨fun p _ => (mem_support_of_walk_across_edge hT htc.symm hx hroot p).2, ?_⟩
  intro h; subst h
  exact self_notMem_treeBranch T x c hx

lemma exists_child_of_isStrictDesc {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {root t x : V} (hx : IsStrictDesc T root t x) :
    ∃ c : V, T.Adj t c ∧ root ∈ treeBranch T c t ∧ x ∈ treeBranch T t c := by
  classical
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path x root
  have ht : t ∈ p.support := hx.1 p hp
  let p₁ : T.Walk x t := p.takeUntil t ht
  let p₂ : T.Walk t root := p.dropUntil t ht
  have hp₁ : p₁.IsPath := hp.takeUntil ht
  have hp₂ : p₂.IsPath := hp.dropUntil ht
  have happ : p₁.append p₂ = p := p.take_spec ht
  cases hrev : p₁.reverse with
  | nil => exact absurd rfl hx.2
  | @cons _ c _ htc q =>
    have hxc : x ∈ treeBranch T t c := by
      have hp₁rev : p₁.reverse.IsPath := hp₁.reverse
      rw [hrev] at hp₁rev
      exact (mem_treeBranch_iff_mem_path_support hT htc hp₁rev).mpr
        (by simp [SimpleGraph.Walk.support_cons])
    have hc_not_p₂ : c ∉ p₂.support := by
      intro hc₂
      have hc_p₁ : c ∈ p₁.support := by
        have : c ∈ p₁.reverse.support := by rw [hrev]; simp [SimpleGraph.Walk.support_cons]
        simpa [SimpleGraph.Walk.support_reverse] using this
      have hne : c ≠ t := htc.ne.symm
      have hnd := hp.support_nodup
      rw [← happ, SimpleGraph.Walk.support_append] at hnd
      have htail_mem : ∀ {u v : V} (q : T.Walk u v) {z : V}, z ∈ q.support → z ≠ u → z ∈ q.support.tail := by
        intro u v q z hz hne'
        cases q with
        | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact absurd hz hne'
        | cons _ _ =>
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons] at hz ⊢
          exact hz.resolve_left hne'
      have hc_tail : c ∈ p₂.support.tail := htail_mem p₂ hc₂ hne
      rw [List.nodup_append] at hnd
      exact hnd.2.2 c hc_p₁ c hc_tail rfl
    have hroot : root ∈ treeBranch T c t :=
      (mem_treeBranch_symm_iff_notMem hT htc root).mpr
        (mt (mem_treeBranch_iff_mem_path_support hT htc hp₂).mp hc_not_p₂)
    exact ⟨c, htc, hroot, hxc⟩

/-- Distance in `T` from node `x` to the unique `(t₁, t₂)`-path. -/
noncomputable def pathDist {k : ℕ} (T : SimpleGraph (Fin k)) (hT : T.IsTree)
    (t₁ t₂ x : Fin k) : ℕ :=
  let p := (hT.existsUnique_path t₁ t₂).choose
  p.support.toFinset.inf' ⟨t₁, List.mem_toFinset.mpr p.start_mem_support⟩ (fun z => T.dist x z)

lemma pathDist_symm {k : ℕ} (T : SimpleGraph (Fin k)) (hT : T.IsTree)
    (t₁ t₂ x : Fin k) : pathDist T hT t₂ t₁ x = pathDist T hT t₁ t₂ x := by
  unfold pathDist
  set p₁₂ := (hT.existsUnique_path t₁ t₂).choose
  set p₂₁ := (hT.existsUnique_path t₂ t₁).choose
  have hp₁₂ : p₁₂.IsPath := (hT.existsUnique_path t₁ t₂).choose_spec.1
  have hp₂₁_eq : p₂₁ = p₁₂.reverse :=
    ((hT.existsUnique_path t₂ t₁).choose_spec.2 p₁₂.reverse hp₁₂.reverse).symm
  have hsupp : p₂₁.support.toFinset = p₁₂.support.toFinset := by
    rw [hp₂₁_eq, SimpleGraph.Walk.support_reverse]
    ext z; simp
  exact Finset.inf'_congr _ hsupp fun _ _ => rfl

lemma pathDist_le_dist_of_mem {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    {t₁ t₂ x z : Fin k} (hz : z ∈ (hT.existsUnique_path t₁ t₂).choose.support) :
    pathDist T hT t₁ t₂ x ≤ T.dist x z :=
  Finset.inf'_le _ (List.mem_toFinset.mpr hz)

lemma exists_mem_path_pathDist_eq {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    (t₁ t₂ x : Fin k) :
    ∃ z ∈ (hT.existsUnique_path t₁ t₂).choose.support, T.dist x z = pathDist T hT t₁ t₂ x := by
  set p := (hT.existsUnique_path t₁ t₂).choose
  have hne : p.support.toFinset.Nonempty := ⟨t₁, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun z => T.dist x z)
  exact ⟨z, List.mem_toFinset.mp hz, hmin.symm⟩

/-- If `t` lies on the unique path from `a` to `b` in tree `T`, then `dist a b = dist a t + dist t b`. -/
lemma dist_add_of_mem_path {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b t : V} {p : T.Walk a b} (hp : p.IsPath) (ht : t ∈ p.support) :
    T.dist a b = T.dist a t + T.dist t b := by
  classical
  have h1 := path_length_eq_dist hT hp
  have h2 := path_length_eq_dist hT (hp.takeUntil ht)
  have h3 := path_length_eq_dist hT (hp.dropUntil ht)
  have happ : (p.takeUntil t ht).append (p.dropUntil t ht) = p := p.take_spec ht
  have hlen := congrArg SimpleGraph.Walk.length happ
  rw [SimpleGraph.Walk.length_append] at hlen
  omega

/-- Strict distance monotonicity (used in Case 2 of Lemma 15.27): if `t` is not on the
`(t₁, t₂)`-path or `t = t₁`, then every strict descendant `y` of `t` (rooted at `t₂`) is strictly
farther from the `(t₁, t₂)`-path than `t`. -/
lemma pathDist_lt_of_isStrictDesc {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    {t₁ t₂ t y : Fin k} (ht_cond : t ∉ (hT.existsUnique_path t₁ t₂).choose.support ∨ t = t₁)
    (hy : IsStrictDesc T t₂ t y) :
    pathDist T hT t₁ t₂ t < pathDist T hT t₁ t₂ y := by
  obtain ⟨z, hzP, hzd⟩ := exists_mem_path_pathDist_eq hT t₁ t₂ y
  set P := (hT.existsUnique_path t₁ t₂).choose
  have hP : P.IsPath := (hT.existsUnique_path t₁ t₂).choose_spec.1
  change z ∈ P.support at hzP
  rw [← hzd]
  have hyt_pos : 0 < T.dist y t := by
    by_contra h0
    have hd0 : T.dist y t = 0 := by omega
    exact hy.2 ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
      (not_not.mpr (hT.connected y t)))
  -- Show `t` lies on the unique path from `y` to `z`.
  obtain ⟨q_yz, hq_yz, _⟩ := hT.existsUnique_path y z
  have ht_on_yz : t ∈ q_yz.support := by
    by_cases htz : t = z
    · subst htz; exact q_yz.end_mem_support
    by_cases htt₂ : t = t₂
    · subst htt₂
      rcases ht_cond with hnot | rfl
      · exact absurd P.end_mem_support hnot
      · have hPnil : P = SimpleGraph.Walk.nil :=
          ((hT.existsUnique_path t t).choose_spec.2 SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
        rw [hPnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hzP
        exact absurd hzP.symm htz
    · -- `t ≠ t₂`, so `t` has a parent `par` toward `t₂`.
      obtain ⟨p_tt₂, hp_tt₂, _⟩ := hT.existsUnique_path t t₂
      cases p_tt₂ with
      | nil => exact absurd rfl htt₂
      | @cons _ par _ htpar q_par =>
        have ht₂_br : t₂ ∈ treeBranch T t par :=
          (mem_treeBranch_iff_mem_path_support hT htpar hp_tt₂).mpr
            (by simp [SimpleGraph.Walk.support_cons])
        -- `z ∈ treeBranch T t par` because `z ∈ P.support` and `z ≠ t`.
        have hz_br : z ∈ treeBranch T t par := by
          rcases ht_cond with hnot | rfl
          · have hrev_z : z ∈ P.reverse.support := by
              simpa [SimpleGraph.Walk.support_reverse] using hzP
            have hnot_rev : t ∉ P.reverse.support := by
              simpa [SimpleGraph.Walk.support_reverse] using hnot
            -- Walk along `P.reverse` from `t₂ ∈ treeBranch T t par` to `z` avoiding `t`.
            classical
            exact mem_treeBranch_of_walk_avoiding hT htpar ht₂_br
              (P.reverse.takeUntil z hrev_z)
              (fun ht_in => hnot_rev (P.reverse.support_takeUntil_subset_support hrev_z ht_in))
          · have hP_eq : P = SimpleGraph.Walk.cons htpar q_par :=
              ((hT.existsUnique_path t t₂).choose_spec.2 _ hp_tt₂).symm
            rw [hP_eq, SimpleGraph.Walk.support_cons, List.mem_cons] at hzP
            have hz_q : z ∈ q_par.support := hzP.resolve_left (Ne.symm htz)
            have ht_not_q : t ∉ q_par.support := by
              have hnd := hp_tt₂.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1
            classical
            exact mem_treeBranch_of_walk_avoiding hT htpar (adj_mem_treeBranch hT htpar)
              (q_par.takeUntil z hz_q)
              (fun ht_in => ht_not_q (q_par.support_takeUntil_subset_support hz_q ht_in))
        -- `y ∈ treeBranch T par t` because `y` is a strict descendant of `t` rooted at `t₂`.
        have hy_br : y ∈ treeBranch T par t := by
          obtain ⟨c, htc, ht₂_c, hy_c⟩ := exists_child_of_isStrictDesc hT hy
          have hc_ne : c ≠ par := fun h => by
            subst h; exact notMem_treeBranch_symm ht₂_br ht₂_c
          have hy_not : y ∉ treeBranch T t par :=
            treeBranch_disjoint_of_ne hT htc htpar hc_ne hy_c
          exact (mem_treeBranch_symm_iff_notMem hT htpar y).mpr hy_not
        exact (mem_support_of_walk_across_edge hT htpar hy_br hz_br q_yz).1
  have hadd := dist_add_of_mem_path hT hq_yz ht_on_yz
  have hle := pathDist_le_dist_of_mem hT (x := t) hzP
  omega

/-- Vertex distance `d_{t₁, t₂}(v)` = minimum `pathDist` over bags containing `v`. -/
@[expose] noncomputable def vDist {G : Graph} (D : AbsTD G) (t₁ t₂ : Fin D.k) (v : ℕ) : ℕ := by
  classical
  exact if hv : (Finset.univ.filter fun t : Fin D.k => v ∈ D.bag t).Nonempty then
    (Finset.univ.filter fun t : Fin D.k => v ∈ D.bag t).inf' hv (pathDist D.tree D.isTree t₁ t₂)
  else 0

lemma vDist_symm {G : Graph} (D : AbsTD G) (t₁ t₂ : Fin D.k) (v : ℕ) :
    vDist D t₂ t₁ v = vDist D t₁ t₂ v := by
  classical
  unfold vDist
  split_ifs with hv
  · exact Finset.inf'_congr hv rfl fun t _ => pathDist_symm D.tree D.isTree t₁ t₂ t
  · rfl

lemma vDist_le_pathDist {G : Graph} (D : AbsTD G) (t₁ t₂ t : Fin D.k) {v : ℕ}
    (hv : v ∈ D.bag t) : vDist D t₁ t₂ v ≤ pathDist D.tree D.isTree t₁ t₂ t := by
  classical
  unfold vDist
  have hne : (Finset.univ.filter fun x : Fin D.k => v ∈ D.bag x).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hv⟩⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hv⟩)

/-! ## Non-`h`-lean witnesses and the half-decomposition `pull` construction -/

@[expose] def IsNonLeanWit {G : Graph} (D : AbsTD G) (h : ℕ)
    (C₁ C₂ : Finset ℕ) (t₁ t₂ : Fin D.k) : Prop :=
  G.IsSeparation C₁ C₂ ∧
  (C₁ ∩ C₂).card < h ∧
  (C₁ ∩ C₂).card < (D.bag t₁ ∩ C₁).card ∧
  (C₁ ∩ C₂).card < (D.bag t₂ ∩ C₂).card ∧
  ∀ A, D.IsPathAdh t₁ t₂ A → (C₁ ∩ C₂).card < A.card

lemma IsNonLeanWit.symm {G : Graph} {D : AbsTD G} {h : ℕ}
    {C₁ C₂ : Finset ℕ} {t₁ t₂ : Fin D.k} (hw : IsNonLeanWit D h C₁ C₂ t₁ t₂) :
    IsNonLeanWit D h C₂ C₁ t₂ t₁ := by
  refine ⟨hw.1.symm, ?_, ?_, ?_, ?_⟩
  · simpa [Finset.inter_comm] using hw.2.1
  · simpa [Finset.inter_comm] using hw.2.2.2.1
  · simpa [Finset.inter_comm] using hw.2.2.1
  · intro A ⟨p, hp, u, v, he, hA⟩
    have hA' : D.IsPathAdh t₁ t₂ A :=
      ⟨p.reverse, hp.reverse, u, v, by simpa [SimpleGraph.Walk.edges_reverse] using he, hA⟩
    simpa [Finset.inter_comm] using hw.2.2.2.2 A hA'

private def IsMinNonLeanWit {G : Graph} (D : AbsTD G) (h : ℕ)
    (C₁ C₂ : Finset ℕ) (t₁ t₂ : Fin D.k) : Prop :=
  IsNonLeanWit D h C₁ C₂ t₁ t₂ ∧
  ∀ C₁' C₂' t₁' t₂', IsNonLeanWit D h C₁' C₂' t₁' t₂' →
    D.tree.dist t₁ t₂ < D.tree.dist t₁' t₂' ∨
    (D.tree.dist t₁ t₂ = D.tree.dist t₁' t₂' ∧
      ((C₁ ∩ C₂).card < (C₁' ∩ C₂').card ∨
        ((C₁ ∩ C₂).card = (C₁' ∩ C₂').card ∧
          ∑ v ∈ C₁ ∩ C₂, vDist D t₁ t₂ v ≤ ∑ v ∈ C₁' ∩ C₂', vDist D t₁' t₂' v)))

private lemma IsMinNonLeanWit.symm {G : Graph} {D : AbsTD G} {h : ℕ}
    {C₁ C₂ : Finset ℕ} {t₁ t₂ : Fin D.k} (hw : IsMinNonLeanWit D h C₁ C₂ t₁ t₂) :
    IsMinNonLeanWit D h C₂ C₁ t₂ t₁ := by
  refine ⟨hw.1.symm, fun C₁' C₂' t₁' t₂' hw' => ?_⟩
  have h := hw.2 C₁' C₂' t₁' t₂' hw'
  rw [SimpleGraph.dist_comm, Finset.inter_comm C₂ C₁]
  have hsum : ∑ v ∈ C₁ ∩ C₂, vDist D t₂ t₁ v = ∑ v ∈ C₁ ∩ C₂, vDist D t₁ t₂ v :=
    Finset.sum_congr rfl fun v _ => vDist_symm D t₁ t₂ v
  rw [hsum]
  exact h

private lemma exists_minNonLeanWit_of_not_isAbsLean {G : Graph} (hG : G.IsValid)
    {D : AbsTD G} {h : ℕ} (hadh : D.AdhLt h) (hnot : ¬ D.IsAbsLean h) :
    ∃ C₁ C₂ t₁ t₂, IsMinNonLeanWit D h C₁ C₂ t₁ t₂ := by
  classical
  have hex : ∃ C₁ C₂ t₁ t₂, IsNonLeanWit D h C₁ C₂ t₁ t₂ := by
    unfold AbsTD.IsAbsLean at hnot
    push Not at hnot
    obtain ⟨t₁, t₂, X₁, X₂, h₁, h₂, S, hS, hlt, hno⟩ := hnot hadh
    obtain ⟨C₁, C₂, hsep, hX₁, hX₂, hCinter⟩ :=
      exists_separation_of_isSeparator hG (h₁.trans (D.sub_range t₁)) (h₂.trans (D.sub_range t₂)) hS
    refine ⟨C₁, C₂, t₁, t₂, hsep, by rw [hCinter]; omega, ?_, ?_, ?_⟩
    · have hsub : X₁ ⊆ D.bag t₁ ∩ C₁ := Finset.subset_inter h₁ hX₁
      have := Finset.card_le_card hsub; rw [hCinter]; omega
    · have hsub : X₂ ⊆ D.bag t₂ ∩ C₂ := Finset.subset_inter h₂ hX₂
      have := Finset.card_le_card hsub; rw [hCinter]; omega
    · intro A hA
      have := hno A hA; rw [hCinter]; omega
  -- Minimize lex `(dist t₁ t₂, |C₁ ∩ C₂|, ∑ vDist)` by three `Nat.find` steps.
  have h1 : ∃ d, ∃ C₁ C₂ t₁ t₂, IsNonLeanWit D h C₁ C₂ t₁ t₂ ∧ D.tree.dist t₁ t₂ = d := by
    rcases hex with ⟨C₁, C₂, t₁, t₂, hw⟩; exact ⟨_, C₁, C₂, t₁, t₂, hw, rfl⟩
  let d₀ := Nat.find h1
  have h2 : ∃ s, ∃ C₁ C₂ t₁ t₂, IsNonLeanWit D h C₁ C₂ t₁ t₂ ∧
      D.tree.dist t₁ t₂ = d₀ ∧ (C₁ ∩ C₂).card = s := by
    rcases Nat.find_spec h1 with ⟨C₁, C₂, t₁, t₂, hw, hd⟩
    exact ⟨_, C₁, C₂, t₁, t₂, hw, hd, rfl⟩
  let s₀ := Nat.find h2
  have h3 : ∃ sm, ∃ C₁ C₂ t₁ t₂, IsNonLeanWit D h C₁ C₂ t₁ t₂ ∧
      D.tree.dist t₁ t₂ = d₀ ∧ (C₁ ∩ C₂).card = s₀ ∧
      ∑ v ∈ C₁ ∩ C₂, vDist D t₁ t₂ v = sm := by
    rcases Nat.find_spec h2 with ⟨C₁, C₂, t₁, t₂, hw, hd, hs⟩
    exact ⟨_, C₁, C₂, t₁, t₂, hw, hd, hs, rfl⟩
  let sm₀ := Nat.find h3
  obtain ⟨C₁, C₂, t₁, t₂, hw, hd, hs, hsm⟩ := Nat.find_spec h3
  refine ⟨C₁, C₂, t₁, t₂, hw, fun C₁' C₂' t₁' t₂' hw' => ?_⟩
  have hd_le : d₀ ≤ D.tree.dist t₁' t₂' := Nat.find_min' h1 ⟨C₁', C₂', t₁', t₂', hw', rfl⟩
  rcases lt_or_eq_of_le hd_le with hlt_d | heq_d
  · exact Or.inl (hd.symm ▸ hlt_d)
  · right
    refine ⟨hd.trans heq_d, ?_⟩
    have hs_le : s₀ ≤ (C₁' ∩ C₂').card :=
      Nat.find_min' h2 ⟨C₁', C₂', t₁', t₂', hw', heq_d.symm, rfl⟩
    rcases lt_or_eq_of_le hs_le with hlt_s | heq_s
    · exact Or.inl (hs.symm ▸ hlt_s)
    · right
      refine ⟨hs.trans heq_s, ?_⟩
      have hsm_le : sm₀ ≤ ∑ v ∈ C₁' ∩ C₂', vDist D t₁' t₂' v :=
        Nat.find_min' h3 ⟨C₁', C₂', t₁', t₂', hw', heq_d.symm, heq_s.symm, rfl⟩
      omega

/-- The pulled vertices at node `t` when rooting `D` at `root` with separator `S`:
vertices `v ∈ S` whose every containing bag is a strict descendant of `t`. -/
@[expose] noncomputable def pullSet {G : Graph} (D : AbsTD G) (S : Finset ℕ)
    (root t : Fin D.k) : Finset ℕ := by
  classical
  exact S.filter fun v => ∀ x : Fin D.k, v ∈ D.bag x → IsStrictDesc D.tree root t x

/-- The bag of `D^1` at node `t`: `(D.bag t ∩ C₁) ∪ pullSet D (C₁ ∩ C₂) root t`. -/
@[expose] noncomputable def halfBag {G : Graph} (D : AbsTD G) (C₁ C₂ : Finset ℕ)
    (root t : Fin D.k) : Finset ℕ :=
  (D.bag t ∩ C₁) ∪ pullSet D (C₁ ∩ C₂) root t

lemma pullSet_disjoint_bag {G : Graph} (D : AbsTD G) (S : Finset ℕ) (root t : Fin D.k) :
    Disjoint (pullSet D S root t) (D.bag t) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv hvbag
  have hdesc := (Finset.mem_filter.mp hv).2 t hvbag
  exact hdesc.2 rfl

lemma halfBag_subset_C₁ {G : Graph} (D : AbsTD G) (C₁ C₂ : Finset ℕ) (root t : Fin D.k) :
    halfBag D C₁ C₂ root t ⊆ C₁ := by
  classical
  intro v hv
  rcases Finset.mem_union.mp hv with hv1 | hv2
  · exact (Finset.mem_inter.mp hv1).2
  · exact (Finset.mem_inter.mp (Finset.mem_filter.mp hv2).1).1

lemma sep_subset_halfBag_root {G : Graph} (D : AbsTD G) (C₁ C₂ : Finset ℕ)
    (root : Fin D.k) : C₁ ∩ C₂ ⊆ halfBag D C₁ C₂ root root := by
  classical
  intro v hv
  by_cases hvr : v ∈ D.bag root
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvr, (Finset.mem_inter.mp hv).1⟩)
  · apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨hv, fun x hx => ⟨isDesc_root root x, fun h => hvr (h ▸ hx)⟩⟩

/-- Every vertex `v ∈ C₁` has a connected occurrence subtree in `halfBag D C₁ C₂ root`
(Korhonen Lemma 15.23). -/
lemma halfBag_conn {G : Graph} (D : AbsTD G) {C₁ C₂ : Finset ℕ}
    (hsep : G.IsSeparation C₁ C₂) (root : Fin D.k) {v : ℕ} (hv : v ∈ C₁) :
    (D.tree.induce {t : Fin D.k | v ∈ halfBag D C₁ C₂ root t}).Connected := by
  classical
  have hv_lt : v < G.n := Finset.mem_range.mp (hsep.subset_range_left hv)
  by_cases hvS : v ∈ C₁ ∩ C₂
  · -- For `v ∈ S`, `halfBag` is upward-closed toward `root` and contains `root`.
    have hup : ∀ {x y : Fin D.k}, D.tree.Adj x y → root ∈ treeBranch D.tree x y →
        v ∈ halfBag D C₁ C₂ root x → v ∈ halfBag D C₁ C₂ root y := by
      intro x y hxy hroot hx
      by_cases hvy : v ∈ D.bag y
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvy, hv⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hvS, fun z hz => ?_⟩
        -- First find a bag `z₀` of `v` in `treeBranch D.tree y x`.
        have hz₀_ex : ∃ z₀ : Fin D.k, v ∈ D.bag z₀ ∧ z₀ ∈ treeBranch D.tree y x := by
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact ⟨x, (Finset.mem_inter.mp hx1).1, adj_mem_treeBranch D.isTree hxy.symm⟩
          · obtain ⟨z₀, hz₀⟩ := D.cover v hv_lt
            have hdesc := (Finset.mem_filter.mp hx2).2 z₀ hz₀
            obtain ⟨c, hxc, hroot_c, hz₀_c⟩ := exists_child_of_isStrictDesc D.isTree hdesc
            have hc_ne : c ≠ y := fun h => by
              subst h; exact notMem_treeBranch_symm hroot hroot_c
            exact ⟨z₀, hz₀, treeBranch_subset_of_adj_ne D.isTree hxy.symm hxc hc_ne hz₀_c⟩
        obtain ⟨z₀, hz₀_bag, hz₀_br⟩ := hz₀_ex
        obtain ⟨w⟩ := D.conn v hv_lt ⟨z₀, hz₀_bag⟩ ⟨z, hz⟩
        let w' : D.tree.Walk z₀ z := w.map (SimpleGraph.Embedding.induce {t : Fin D.k | v ∈ D.bag t}).toHom
        have hy_not : y ∉ w'.support := fun hy_in => hvy (mem_of_mem_support_map_induce w hy_in)
        have hz_br : z ∈ treeBranch D.tree y x :=
          mem_treeBranch_of_walk_avoiding D.isTree hxy.symm hz₀_br w' hy_not
        exact isStrictDesc_of_mem_treeBranch D.isTree hxy.symm hroot hz_br
    -- Every `x` with `v ∈ halfBag ... x` reaches `root` inside `{t | v ∈ halfBag ... t}`.
    have hto_root : ∀ {x r : Fin D.k} (p : D.tree.Walk x r) (hr : r = root), p.IsPath →
        ∀ (hx : v ∈ halfBag D C₁ C₂ root x),
        (D.tree.induce {t : Fin D.k | v ∈ halfBag D C₁ C₂ root t}).Reachable
          ⟨x, hx⟩ ⟨r, hr ▸ sep_subset_halfBag_root D C₁ C₂ root hvS⟩ := by
      intro x r p
      induction p with
      | nil => intro hr _ hx; exact SimpleGraph.Reachable.refl _
      | @cons a b d hab q ih =>
        intro hr hp hx
        have hnd := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        have hroot_b : root ∈ treeBranch D.tree a b := by
          rw [← hr]
          exact mem_treeBranch_of_walk_avoiding D.isTree hab (adj_mem_treeBranch D.isTree hab) q hnd.1
        have hb : v ∈ halfBag D C₁ C₂ root b := hup hab hroot_b hx
        have hstep : (D.tree.induce {t : Fin D.k | v ∈ halfBag D C₁ C₂ root t}).Adj
            ⟨a, hx⟩ ⟨b, hb⟩ := hab
        exact hstep.reachable.trans (ih hr hp.of_cons hb)
    have hreach : ∀ x (hx : v ∈ halfBag D C₁ C₂ root x),
        (D.tree.induce {t : Fin D.k | v ∈ halfBag D C₁ C₂ root t}).Reachable
          ⟨x, hx⟩ ⟨root, sep_subset_halfBag_root D C₁ C₂ root hvS⟩ := by
      intro x hx
      obtain ⟨p, hp, _⟩ := D.isTree.existsUnique_path x root
      exact hto_root p rfl hp hx
    refine { preconnected := fun a b => (hreach a.1 a.2).trans (hreach b.1 b.2).symm,
             nonempty := ⟨⟨root, sep_subset_halfBag_root D C₁ C₂ root hvS⟩⟩ }
  · -- For `v ∈ C₁ \ S`, `v ∈ halfBag ... t ↔ v ∈ D.bag t`.
    have heq : {t : Fin D.k | v ∈ halfBag D C₁ C₂ root t} = {t : Fin D.k | v ∈ D.bag t} := by
      ext t
      simp only [Set.mem_ofPred_eq, halfBag, pullSet, Finset.mem_union, Finset.mem_inter,
        Finset.mem_filter]
      exact ⟨fun h => h.elim And.left fun h' => absurd (Finset.mem_inter.mpr h'.1) hvS,
        fun ht => Or.inl ⟨ht, hv⟩⟩
    rw [heq]
    exact D.conn v hv_lt

/-- Adhesion bound for `halfBag` without Menger's theorem (Korhonen Lemma 15.24):
every adhesion of `D¹` has size at most the corresponding adhesion of `D`. -/
private lemma halfBag_adhesion_le {G : Graph} (hG : G.IsValid) {D : AbsTD G} {h : ℕ}
    {C₁ C₂ : Finset ℕ} {t₁ t₂ : Fin D.k} (hmin : IsMinNonLeanWit D h C₁ C₂ t₁ t₂)
    {x y : Fin D.k} (hxy : D.tree.Adj x y) :
    (halfBag D C₁ C₂ t₂ x ∩ halfBag D C₁ C₂ t₂ y).card ≤ (D.bag x ∩ D.bag y).card := by
  classical
  -- Orient `(x, y)` so `t₂ ∈ treeBranch D.tree x y` (`y` is parent of `x`).
  suffices hord : ∀ a b : Fin D.k, D.tree.Adj a b → t₂ ∈ treeBranch D.tree a b →
      (halfBag D C₁ C₂ t₂ a ∩ halfBag D C₁ C₂ t₂ b).card ≤ (D.bag a ∩ D.bag b).card by
    rcases mem_treeBranch_or_symm D.isTree hxy t₂ with ht2_y | ht2_x
    · exact hord x y hxy ht2_y
    · rw [Finset.inter_comm (halfBag D C₁ C₂ t₂ x), Finset.inter_comm (D.bag x)]
      exact hord y x hxy.symm ht2_x
  intro a b hab ht2_b
  set S := C₁ ∩ C₂
  set A := D.bag a ∩ D.bag b
  set X₁ := D.bag t₁ ∩ C₁
  set X₂ := D.bag t₂ ∩ C₂
  let Q : Finset ℕ := S.filter fun v => ∀ z : Fin D.k, v ∈ D.bag z → z ∈ treeBranch D.tree b a
  -- Step 1: `halfBag a ∩ halfBag b ⊆ (A ∩ C₁) ∪ Q`.
  have hsub : halfBag D C₁ C₂ t₂ a ∩ halfBag D C₁ C₂ t₂ b ⊆ (A ∩ C₁) ∪ Q := by
    intro v hv
    have hva := (Finset.mem_inter.mp hv).1
    have hvb := (Finset.mem_inter.mp hv).2
    have hvC₁ : v ∈ C₁ := halfBag_subset_C₁ D C₁ C₂ t₂ a hva
    by_cases hvA : v ∈ A
    · exact Finset.mem_union_left Q (Finset.mem_inter.mpr ⟨hvA, hvC₁⟩)
    · apply Finset.mem_union_right
      -- Either `v ∉ D.bag a` or `v ∉ D.bag b`; in both cases `v ∈ Q`.
      by_cases hvb_bag : v ∈ D.bag b
      · have hva_not : v ∉ D.bag a := fun ha => hvA (Finset.mem_inter.mpr ⟨ha, hvb_bag⟩)
        have hva_pull : v ∈ pullSet D S t₂ a :=
          (Finset.mem_union.mp hva).resolve_left fun h => hva_not (Finset.mem_inter.mp h).1
        have hdesc := (Finset.mem_filter.mp hva_pull).2 b hvb_bag
        -- `b` cannot be a strict descendant of `a` since `t₂ ∈ treeBranch D.tree a b`!
        exfalso
        obtain ⟨c, hac, ht2_c, hb_c⟩ := exists_child_of_isStrictDesc D.isTree hdesc
        have hc_eq : c = b := by
          by_contra hne
          exact treeBranch_disjoint_of_ne D.isTree hab hac (Ne.symm hne) (adj_mem_treeBranch D.isTree hab) hb_c
        subst hc_eq
        exact notMem_treeBranch_symm ht2_b ht2_c
      · have hvb_pull : v ∈ pullSet D S t₂ b :=
          (Finset.mem_union.mp hvb).resolve_left fun h => hvb_bag (Finset.mem_inter.mp h).1
        have hvS : v ∈ S := (Finset.mem_filter.mp hvb_pull).1
        have hv_lt : v < G.n := Finset.mem_range.mp (hmin.1.1.inter_subset_range hvS)
        refine Finset.mem_filter.mpr ⟨hvS, fun z hz => ?_⟩
        -- Find some bag `z₀` of `v` in `treeBranch D.tree b a`.
        have hz₀_ex : ∃ z₀ : Fin D.k, v ∈ D.bag z₀ ∧ z₀ ∈ treeBranch D.tree b a := by
          rcases Finset.mem_union.mp hva with ha1 | ha2
          · exact ⟨a, (Finset.mem_inter.mp ha1).1, adj_mem_treeBranch D.isTree hab.symm⟩
          · obtain ⟨z₀, hz₀⟩ := D.cover v hv_lt
            have hdesc := (Finset.mem_filter.mp ha2).2 z₀ hz₀
            obtain ⟨c, hac, ht2_c, hz₀_c⟩ := exists_child_of_isStrictDesc D.isTree hdesc
            have hc_ne : c ≠ b := fun h => by
              subst h; exact notMem_treeBranch_symm ht2_b ht2_c
            exact ⟨z₀, hz₀, treeBranch_subset_of_adj_ne D.isTree hab.symm hac hc_ne hz₀_c⟩
        obtain ⟨z₀, hz₀_bag, hz₀_br⟩ := hz₀_ex
        obtain ⟨w⟩ := D.conn v hv_lt ⟨z₀, hz₀_bag⟩ ⟨z, hz⟩
        let w' : D.tree.Walk z₀ z := w.map (SimpleGraph.Embedding.induce {t : Fin D.k | v ∈ D.bag t}).toHom
        have hb_not : b ∉ w'.support := fun hb_in => hvb_bag (mem_of_mem_support_map_induce w hb_in)
        exact mem_treeBranch_of_walk_avoiding D.isTree hab.symm hz₀_br w' hb_not
  -- Step 2: `S' = (S \ Q) ∪ (A \ C₁)` is an `(X₁, X₂)`-separator.
  let S' : Finset ℕ := (S \ Q) ∪ (A \ C₁)
  have hS'_sep : G.IsSeparator X₁ X₂ S' := by
    rw [Graph.isSeparator_iff_walk]
    refine ⟨?_, fun u hu v hv p => ?_⟩
    · intro w hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact hmin.1.1.inter_subset_range (Finset.mem_sdiff.mp hw1).1
      · exact D.sub_range a (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw2).1).1
    · obtain ⟨w, q, hwS, hq_sub, hq_tail⟩ :=
        walk_last_mem_sep hG hmin.1.1 (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2 p
      by_cases hwQ : w ∈ Q
      · have hw_lt : w < G.n := Finset.mem_range.mp (hmin.1.1.inter_subset_range hwS)
        obtain ⟨z₀, hz₀⟩ := D.cover w hw_lt
        have hz₀_br : z₀ ∈ treeBranch D.tree b a := (Finset.mem_filter.mp hwQ).2 z₀ hz₀
        have hA_sep := D.edge_isSeparator hG hab hz₀_br ht2_b
          (Finset.singleton_subset_iff.mpr hz₀)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).1)
        obtain ⟨z, hz_q, hzA⟩ :=
          (Graph.isSeparator_iff_walk.mp hA_sep).2 w (Finset.mem_singleton_self w) v
            (Finset.mem_singleton_self v) q
        have hzw : z ≠ w := by
          rintro rfl
          have hb_bag : z ∈ D.bag b := (Finset.mem_inter.mp hzA).2
          exact self_notMem_treeBranch D.tree b a ((Finset.mem_filter.mp hwQ).2 b hb_bag)
        have hz_tail : z ∈ q.support.tail := by
          cases q with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz_q
            exact absurd hz_q hzw
          | cons _ q' =>
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons] at hz_q ⊢
            exact hz_q.resolve_left hzw
        have hz_notC₁ : z ∉ C₁ := (Finset.mem_sdiff.mp (hq_tail z hz_tail)).2
        exact ⟨z, hq_sub z hz_q, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzA, hz_notC₁⟩)⟩
      · exact ⟨w, hq_sub w q.start_mem_support,
          Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwS, hwQ⟩)⟩
  -- Step 3: Minimality of `S` gives `S.card ≤ S'.card`, hence `Q.card ≤ (A \ C₁).card`.
  have hS_le_S' : S.card ≤ S'.card := by
    by_contra hlt
    push Not at hlt
    obtain ⟨C₁', C₂', hsep', hX₁', hX₂', hCinter'⟩ :=
      exists_separation_of_isSeparator hG
        (Finset.inter_subset_left.trans (D.sub_range t₁))
        (Finset.inter_subset_left.trans (D.sub_range t₂)) hS'_sep
    have hSc : (C₁ ∩ C₂).card = S.card := rfl
    have hX1c : (D.bag t₁ ∩ C₁).card = X₁.card := rfl
    have hX2c : (D.bag t₂ ∩ C₂).card = X₂.card := rfl
    have hw' : IsNonLeanWit D h C₁' C₂' t₁ t₂ := by
      refine ⟨hsep', by rw [hCinter']; have := hmin.1.2.1; rw [hSc] at this; omega, ?_, ?_, ?_⟩
      · have hsub1 : X₁ ⊆ D.bag t₁ ∩ C₁' := Finset.subset_inter Finset.inter_subset_left hX₁'
        have := Finset.card_le_card hsub1; have := hmin.1.2.2.1; rw [hSc, hX1c] at this; rw [hCinter']; omega
      · have hsub2 : X₂ ⊆ D.bag t₂ ∩ C₂' := Finset.subset_inter Finset.inter_subset_left hX₂'
        have := Finset.card_le_card hsub2; have := hmin.1.2.2.2.1; rw [hSc, hX2c] at this; rw [hCinter']; omega
      · intro B hB; have := hmin.1.2.2.2.2 B hB; rw [hSc] at this; rw [hCinter']; omega
    have hcomp := hmin.2 C₁' C₂' t₁ t₂ hw'
    rcases hcomp with hlt_d | ⟨_, hlt_s | ⟨heq_s, _⟩⟩ <;> (rw [hCinter', hSc] at *; omega)
  have hQ_sub_S : Q ⊆ S := Finset.filter_subset _ S
  have hS'_card : S'.card ≤ (S \ Q).card + (A \ C₁).card := Finset.card_union_le _ _
  have hSQ : (S \ Q).card + Q.card = S.card := Finset.card_sdiff_add_card_eq_card hQ_sub_S
  have hQ_le : Q.card ≤ (A \ C₁).card := by omega
  have hAC : (A \ C₁).card + (A ∩ C₁).card = A.card := Finset.card_sdiff_add_card_inter A C₁
  have hfinal := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Key bag-size lemma (Korhonen Lemma 15.27): `|halfBag t| ≤ |D.bag t|`, and equality holds
only when `pullSet t = ∅` and `D.bag t ⊆ C₁`. In particular, if `D.bag t` meets `C₂ \ C₁`, then
`|halfBag t| < |D.bag t|`. -/
private lemma halfBag_card_le {G : Graph} (hG : G.IsValid) {D : AbsTD G} {h : ℕ}
    {C₁ C₂ : Finset ℕ} {t₁ t₂ : Fin D.k} (hmin : IsMinNonLeanWit D h C₁ C₂ t₁ t₂)
    (t : Fin D.k) :
    (halfBag D C₁ C₂ t₂ t).card ≤ (D.bag t).card ∧
      ((halfBag D C₁ C₂ t₂ t).card = (D.bag t).card →
        halfBag D C₁ C₂ t₂ t = D.bag t ∧ D.bag t ⊆ C₁) := by
  classical
  set S := C₁ ∩ C₂
  set P := pullSet D S t₂ t
  set X₁ := D.bag t₁ ∩ C₁
  set X₂ := D.bag t₂ ∩ C₂
  have hdisj : Disjoint (D.bag t ∩ C₁) P :=
    (pullSet_disjoint_bag D S t₂ t).symm.mono_left Finset.inter_subset_left
  have hcard_half : (halfBag D C₁ C₂ t₂ t).card = (D.bag t ∩ C₁).card + P.card :=
    Finset.card_union_of_disjoint hdisj
  have hbag_split : (D.bag t \ C₁).card + (D.bag t ∩ C₁).card = (D.bag t).card :=
    Finset.card_sdiff_add_card_inter (D.bag t) C₁
  -- Main claim: either `P = ∅` or `P.card < (D.bag t \ C₁).card`.
  suffices hmain : P = ∅ ∨ P.card < (D.bag t \ C₁).card by
    rcases hmain with hP0 | hPlt
    · have heq : halfBag D C₁ C₂ t₂ t = D.bag t ∩ C₁ := by
        change (D.bag t ∩ C₁) ∪ P = D.bag t ∩ C₁
        rw [hP0, Finset.union_empty]
      refine ⟨by rw [heq]; exact Finset.card_le_card Finset.inter_subset_left, fun hcard => ?_⟩
      have hsub : D.bag t ⊆ C₁ := by
        have h0 : (D.bag t \ C₁).card = 0 := by rw [heq] at hcard; omega
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
        exact h0
      exact ⟨by rw [heq, Finset.inter_eq_left.mpr hsub], hsub⟩
    · exact ⟨by omega, fun hcard => by omega⟩
  by_contra hbad
  push Not at hbad
  obtain ⟨hPnonempty, hPle⟩ := hbad
  -- Define `S' = (S \ P) ∪ (D.bag t \ C₁)`.
  let S' : Finset ℕ := (S \ P) ∪ (D.bag t \ C₁)
  -- Claim: `S'` separates `C₁` from `X₂` (hence both `X₁` and `D.bag t` from `X₂`).
  have hS'_sep_C₁ : G.IsSeparator C₁ X₂ S' := by
    rw [Graph.isSeparator_iff_walk]
    refine ⟨?_, fun a ha b hb p => ?_⟩
    · intro w hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact hmin.1.1.inter_subset_range (Finset.mem_sdiff.mp hw1).1
      · exact D.sub_range t (Finset.mem_sdiff.mp hw2).1
    · obtain ⟨u, q, huS, hq_sub, hq_tail⟩ :=
        walk_last_mem_sep hG hmin.1.1 ha (Finset.mem_inter.mp hb).2 p
      by_cases huP : u ∈ P
      · have hu_lt : u < G.n := Finset.mem_range.mp (hmin.1.1.inter_subset_range huS)
        obtain ⟨z₀, hz₀⟩ := D.cover u hu_lt
        have hdesc := (Finset.mem_filter.mp huP).2 z₀ hz₀
        obtain ⟨c, htc, ht₂_c, hz₀_c⟩ := exists_child_of_isStrictDesc D.isTree hdesc
        have hA_sep := D.edge_isSeparator hG htc.symm hz₀_c ht₂_c
          (Finset.singleton_subset_iff.mpr hz₀)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hb).1)
        obtain ⟨w, hw_q, hwA⟩ :=
          (Graph.isSeparator_iff_walk.mp hA_sep).2 u (Finset.mem_singleton_self u) b
            (Finset.mem_singleton_self b) q
        have hwt : w ∈ D.bag t := (Finset.mem_inter.mp hwA).2
        have hwu : w ≠ u := fun h =>
          Finset.disjoint_left.mp (pullSet_disjoint_bag D S t₂ t) huP (h ▸ hwt)
        have hw_tail : w ∈ q.support.tail := by
          cases q with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw_q
            exact absurd hw_q hwu
          | cons _ q' =>
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons] at hw_q ⊢
            exact hw_q.resolve_left hwu
        have hw_notC₁ : w ∉ C₁ := (Finset.mem_sdiff.mp (hq_tail w hw_tail)).2
        exact ⟨w, hq_sub w hw_q, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwt, hw_notC₁⟩)⟩
      · exact ⟨u, hq_sub u q.start_mem_support,
          Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huS, huP⟩)⟩
  have hS'_sep_X₁ : G.IsSeparator X₁ X₂ S' :=
    ⟨hS'_sep_C₁.1, fun a ha b hb p hp => hS'_sep_C₁.2 a (Finset.mem_inter.mp ha).2 b hb p hp⟩
  have hS'_sep_bag : G.IsSeparator (D.bag t) X₂ S' := by
    refine ⟨hS'_sep_C₁.1, fun a ha b hb p hp => ?_⟩
    by_cases haC₁ : a ∈ C₁
    · exact hS'_sep_C₁.2 a haC₁ b hb p hp
    · exact ⟨a, p.start_mem_support, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, haC₁⟩)⟩
  -- Size comparison: `S'.card ≤ S.card`.
  have hP_sub_S : P ⊆ S := Finset.filter_subset _ S
  have hSP : (S \ P).card + P.card = S.card := Finset.card_sdiff_add_card_eq_card hP_sub_S
  have hS'_le_S : S'.card ≤ S.card := by
    have : S'.card ≤ (S \ P).card + (D.bag t \ C₁).card := Finset.card_union_le (S \ P) (D.bag t \ C₁)
    omega
  -- `S'.card` cannot be strictly less than `S.card` by minimality of `S`.
  have hS'_eq_S : S'.card = S.card := by
    by_contra hne
    have hlt : S'.card < S.card := by omega
    obtain ⟨C₁', C₂', hsep', hX₁', hX₂', hCinter'⟩ :=
      exists_separation_of_isSeparator hG
        (Finset.inter_subset_left.trans (D.sub_range t₁))
        (Finset.inter_subset_left.trans (D.sub_range t₂)) hS'_sep_X₁
    have hSc : (C₁ ∩ C₂).card = S.card := rfl
    have hw' : IsNonLeanWit D h C₁' C₂' t₁ t₂ := by
      refine ⟨hsep', by rw [hCinter']; have := hmin.1.2.1; rw [hSc] at this; omega, ?_, ?_, ?_⟩
      · have := Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hX₁')
        have := hmin.1.2.2.1; rw [hSc] at this; rw [hCinter']; omega
      · have := Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hX₂')
        have := hmin.1.2.2.2.1; rw [hSc] at this; rw [hCinter']; omega
      · intro B hB; have := hmin.1.2.2.2.2 B hB; rw [hSc] at this; rw [hCinter']; omega
    rcases hmin.2 C₁' C₂' t₁ t₂ hw' with h1 | ⟨_, h2 | ⟨h3, _⟩⟩ <;> (rw [hCinter', hSc] at *; omega)
  -- Hence `(D.bag t \ C₁).card = P.card` and `S \ P` is disjoint from `D.bag t \ C₁`.
  have hdisj_S' : Disjoint (S \ P) (D.bag t \ C₁) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv1).1).1
  have hbagdiff_eq_P : (D.bag t \ C₁).card = P.card := by
    have hu := Finset.card_union_of_disjoint hdisj_S'
    change S'.card = (S \ P).card + (D.bag t \ C₁).card at hu
    omega
  -- Split into Case 1 (`t ≠ t₁` and `t ∈ path(t₁, t₂)`) and Case 2 (`t ∉ path(t₁, t₂) ∨ t = t₁`).
  set Path12 := (D.isTree.existsUnique_path t₁ t₂).choose
  have hPath12 : Path12.IsPath := (D.isTree.existsUnique_path t₁ t₂).choose_spec.1
  by_cases hcase : t ∈ Path12.support ∧ t ≠ t₁
  · -- Case 1: `(C₁', C₂', t, t₂)` is a non-`h`-lean-witness with strictly smaller `dist t t₂`.
    obtain ⟨htP, htt₁⟩ := hcase
    obtain ⟨C₁', C₂', hsep', hbag', hX₂', hCinter'⟩ :=
      exists_separation_of_isSeparator hG (D.sub_range t)
        (Finset.inter_subset_left.trans (D.sub_range t₂)) hS'_sep_bag
    have hdist_lt : D.tree.dist t t₂ < D.tree.dist t₁ t₂ := by
      have hadd := dist_add_of_mem_path D.isTree hPath12 htP
      have hpos : 0 < D.tree.dist t₁ t := by
        by_contra h0
        have hd0 : D.tree.dist t₁ t = 0 := by omega
        exact htt₁ ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
          (not_not.mpr (D.isTree.connected t₁ t))).symm
      omega
    -- Every `(t, t₂)`-adhesion is a `(t₁, t₂)`-adhesion (since `dropUntil` is the unique `(t, t₂)`-path).
    have hadh_sub : ∀ A, D.IsPathAdh t t₂ A → D.IsPathAdh t₁ t₂ A := by
      rintro A ⟨q, hq, u, v, he, hA⟩
      have hq_eq : q = Path12.dropUntil t htP :=
        (D.isTree.existsUnique_path t t₂).unique hq (hPath12.dropUntil htP)
      have he' : s(u, v) ∈ Path12.edges := by
        rw [← Path12.take_spec htP, SimpleGraph.Walk.edges_append, List.mem_append]
        exact Or.inr (hq_eq ▸ he)
      exact ⟨Path12, hPath12, u, v, he', hA⟩
    -- `|D.bag t| > |S| = |S'|`: `t` is on `Path12` and `t ≠ t₁`, so `Path12` has an edge incident to `t`.
    have hbag_gt : S.card < (D.bag t).card := by
      let p₁ := Path12.takeUntil t htP
      cases hrev : p₁.reverse with
      | nil => exact absurd rfl htt₁
      | @cons _ w _ htw q_w =>
        have hmem_e : s(t, w) ∈ Path12.edges := by
          have : s(t, w) ∈ p₁.reverse.edges := by rw [hrev]; simp
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
          rw [← Path12.take_spec htP, SimpleGraph.Walk.edges_append, List.mem_append]
          exact Or.inl this
        have hgt := hmin.1.2.2.2.2 (D.bag t ∩ D.bag w) ⟨Path12, hPath12, t, w, hmem_e, rfl⟩
        exact lt_of_lt_of_le hgt (Finset.card_le_card Finset.inter_subset_left)
    have hSc : (C₁ ∩ C₂).card = S.card := rfl
    have hX2c : (D.bag t₂ ∩ C₂).card = X₂.card := rfl
    have hw' : IsNonLeanWit D h C₁' C₂' t t₂ := by
      refine ⟨hsep', by rw [hCinter']; have := hmin.1.2.1; rw [hSc] at this; omega, ?_, ?_, ?_⟩
      · have hsub1 : D.bag t ⊆ D.bag t ∩ C₁' := Finset.subset_inter (Finset.Subset.refl _) hbag'
        have := Finset.card_le_card hsub1; rw [hCinter']; omega
      · have hsub2 : X₂ ⊆ D.bag t₂ ∩ C₂' := Finset.subset_inter Finset.inter_subset_left hX₂'
        have := Finset.card_le_card hsub2; have := hmin.1.2.2.2.1; rw [hSc, hX2c] at this; rw [hCinter']; omega
      · intro A hA
        have := hmin.1.2.2.2.2 A (hadh_sub A hA); rw [hSc] at this; rw [hCinter']; omega
    rcases hmin.2 C₁' C₂' t t₂ hw' with h1 | ⟨h2, _⟩ <;> omega
  · -- Case 2: `t ∉ Path12.support ∨ t = t₁`; then `∑_{v ∈ S'} vDist < ∑_{v ∈ S} vDist`.
    have ht_cond : t ∉ Path12.support ∨ t = t₁ := by
      by_cases h1 : t ∈ Path12.support
      · right; by_contra h2; exact hcase ⟨h1, h2⟩
      · exact Or.inl h1
    have hP_gt : ∀ v ∈ P, pathDist D.tree D.isTree t₁ t₂ t < vDist D t₁ t₂ v := by
      intro v hvP
      have hvS : v ∈ S := (Finset.mem_filter.mp hvP).1
      have hv_lt : v < G.n := Finset.mem_range.mp (hmin.1.1.inter_subset_range hvS)
      obtain ⟨z₀, hz₀⟩ := D.cover v hv_lt
      have hne_f : (Finset.univ.filter fun x : Fin D.k => v ∈ D.bag x).Nonempty :=
        ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀⟩⟩
      obtain ⟨z, hz_mem, hz_eq⟩ :=
        Finset.exists_mem_eq_inf' hne_f (pathDist D.tree D.isTree t₁ t₂)
      have hvdist_eq : vDist D t₁ t₂ v = pathDist D.tree D.isTree t₁ t₂ z := by
        unfold vDist; simp only [hne_f, ↓reduceDIte]; exact hz_eq
      rw [hvdist_eq]
      exact pathDist_lt_of_isStrictDesc D.isTree ht_cond
        ((Finset.mem_filter.mp hvP).2 z (Finset.mem_filter.mp hz_mem).2)
    have hbag_le : ∀ u ∈ D.bag t \ C₁, vDist D t₁ t₂ u ≤ pathDist D.tree D.isTree t₁ t₂ t :=
      fun u hu => vDist_le_pathDist D t₁ t₂ t (Finset.mem_sdiff.mp hu).1
    have hsum_bag : ∑ u ∈ D.bag t \ C₁, vDist D t₁ t₂ u ≤
        (D.bag t \ C₁).card * pathDist D.tree D.isTree t₁ t₂ t := by
      calc ∑ u ∈ D.bag t \ C₁, vDist D t₁ t₂ u
          ≤ ∑ _u ∈ D.bag t \ C₁, pathDist D.tree D.isTree t₁ t₂ t :=
            Finset.sum_le_sum hbag_le
        _ = (D.bag t \ C₁).card * pathDist D.tree D.isTree t₁ t₂ t := by simp
    have hsum_P : P.card * pathDist D.tree D.isTree t₁ t₂ t < ∑ v ∈ P, vDist D t₁ t₂ v := by
      calc P.card * pathDist D.tree D.isTree t₁ t₂ t
          = ∑ _v ∈ P, pathDist D.tree D.isTree t₁ t₂ t := by simp
        _ < ∑ v ∈ P, vDist D t₁ t₂ v := Finset.sum_lt_sum_of_nonempty hPnonempty hP_gt
    have hsum_S' : ∑ v ∈ S', vDist D t₁ t₂ v =
        ∑ v ∈ S \ P, vDist D t₁ t₂ v + ∑ u ∈ D.bag t \ C₁, vDist D t₁ t₂ u :=
      Finset.sum_union hdisj_S'
    have hsum_S : ∑ v ∈ S, vDist D t₁ t₂ v =
        ∑ v ∈ S \ P, vDist D t₁ t₂ v + ∑ v ∈ P, vDist D t₁ t₂ v := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hP_sub_S]
    have hsum_lt : ∑ v ∈ S', vDist D t₁ t₂ v < ∑ v ∈ S, vDist D t₁ t₂ v := by
      rw [hsum_S', hsum_S, ← hbagdiff_eq_P] at *; omega
    obtain ⟨C₁', C₂', hsep', hX₁', hX₂', hCinter'⟩ :=
      exists_separation_of_isSeparator hG
        (Finset.inter_subset_left.trans (D.sub_range t₁))
        (Finset.inter_subset_left.trans (D.sub_range t₂)) hS'_sep_X₁
    have hSc : (C₁ ∩ C₂).card = S.card := rfl
    have hw' : IsNonLeanWit D h C₁' C₂' t₁ t₂ := by
      refine ⟨hsep', by rw [hCinter']; have := hmin.1.2.1; rw [hSc] at this; omega, ?_, ?_, ?_⟩
      · have := Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hX₁')
        have := hmin.1.2.2.1; rw [hSc] at this; rw [hCinter']; omega
      · have := Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hX₂')
        have := hmin.1.2.2.2.1; rw [hSc] at this; rw [hCinter']; omega
      · intro B hB; have := hmin.1.2.2.2.2 B hB; rw [hSc] at this; rw [hCinter']; omega
    rcases hmin.2 C₁' C₂' t₁ t₂ hw' with h1 | ⟨_, h2 | ⟨_, h3⟩⟩
    · omega
    · rw [hCinter', hSc] at h2; omega
    · rw [hCinter'] at h3; change ∑ v ∈ S, _ ≤ ∑ v ∈ S', _ at h3; omega

/-! ## Gluing two trees through a root node, and contracting subset bags -/

/-- Joining two copies of a tree `T` on `Fin k` via a fresh root `2k` adjacent to `r₁` in copy 1
and `r₂` in copy 2 produces a tree on `Fin (k + k + 1)`. -/
private def joinTwoTree {k : ℕ} (T : SimpleGraph (Fin k)) (r₁ r₂ : Fin k) :
    SimpleGraph (Fin (k + k + 1)) where
  Adj a b :=
    (∃ (ha : a.1 < k) (hb : b.1 < k), T.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
    (∃ (ha : k ≤ a.1 ∧ a.1 < k + k) (hb : k ≤ b.1 ∧ b.1 < k + k),
      T.Adj ⟨a.1 - k, by omega⟩ ⟨b.1 - k, by omega⟩) ∨
    (a.1 = k + k ∧ (b.1 = r₁.1 ∨ b.1 = k + r₂.1)) ∨
    (b.1 = k + k ∧ (a.1 = r₁.1 ∨ a.1 = k + r₂.1))
  symm := ⟨fun a b h => by
    rcases h with ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩ | h | h
    · exact Or.inl ⟨hb, ha, hab.symm⟩
    · exact Or.inr (Or.inl ⟨hb, ha, hab.symm⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨ha, _, hab⟩ | ⟨ha, _, hab⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact T.loopless.irrefl _ hab
    · exact T.loopless.irrefl _ hab
    · omega
    · omega
    · omega
    · omega⟩

private lemma isTree_joinTwoTree {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    (r₁ r₂ : Fin k) : (joinTwoTree T r₁ r₂).IsTree := by
  classical
  let inL : Fin k → Fin (k + k + 1) := fun t => ⟨t.1, by omega⟩
  let inR : Fin k → Fin (k + k + 1) := fun t => ⟨k + t.1, by omega⟩
  let root : Fin (k + k + 1) := ⟨k + k, by omega⟩
  let homL : T →g joinTwoTree T r₁ r₂ :=
    ⟨inL, fun {a b} hab => Or.inl ⟨a.2, b.2, hab⟩⟩
  let homR : T →g joinTwoTree T r₁ r₂ :=
    ⟨inR, fun {a b} hab => Or.inr (Or.inl ⟨⟨by dsimp [inR]; omega, by have := a.2; dsimp [inR]; omega⟩,
      ⟨by dsimp [inR]; omega, by have := b.2; dsimp [inR]; omega⟩,
      by simpa [inR] using hab⟩)⟩
  have hrootL : (joinTwoTree T r₁ r₂).Adj root (inL r₁) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  have hrootR : (joinTwoTree T r₁ r₂).Adj root (inR r₂) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
  have hconn : (joinTwoTree T r₁ r₂).Connected := by
    have hto : ∀ x : Fin (k + k + 1), (joinTwoTree T r₁ r₂).Reachable x root := by
      intro x
      by_cases h1 : x.1 < k
      · obtain ⟨w⟩ := hT.connected ⟨x.1, h1⟩ r₁
        have hw : (joinTwoTree T r₁ r₂).Reachable (inL ⟨x.1, h1⟩) (inL r₁) := (w.map homL).reachable
        have hx_eq : inL ⟨x.1, h1⟩ = x := Fin.ext rfl
        rw [hx_eq] at hw
        exact hw.trans hrootL.symm.reachable
      · by_cases h2 : x.1 < k + k
        · obtain ⟨w⟩ := hT.connected ⟨x.1 - k, by omega⟩ r₂
          have hw : (joinTwoTree T r₁ r₂).Reachable (inR ⟨x.1 - k, by omega⟩) (inR r₂) :=
            (w.map homR).reachable
          have hx_eq : inR ⟨x.1 - k, by omega⟩ = x := Fin.ext (by dsimp [inR]; omega)
          rw [hx_eq] at hw
          exact hw.trans hrootR.symm.reachable
        · have : x = root := Fin.ext (by dsimp [root]; omega)
          rw [this]
    exact { preconnected := fun a b => (hto a).trans (hto b).symm, nonempty := ⟨root⟩ }
  -- Prove acyclicity via `SimpleGraph.isTree_iff_connected_and_card`:
  -- every edge of `joinTwoTree T r₁ r₂` comes from `L`, `R`, or one of the two bridge edges at `root`.
  have hcard_T : Nat.card T.edgeSet + 1 = Nat.card (Fin k) :=
    (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  let J := joinTwoTree T r₁ r₂
  let encEdge : Fin (k + k + 1) → Fin (k + k + 1) → Sym2 (Fin k) ⊕ Sym2 (Fin k) ⊕ Bool :=
    fun a b =>
      if h1 : a.1 < k ∧ b.1 < k then Sum.inl s(⟨a.1, h1.1⟩, ⟨b.1, h1.2⟩)
      else if h2 : (k ≤ a.1 ∧ a.1 < k + k) ∧ (k ≤ b.1 ∧ b.1 < k + k) then
        Sum.inr (Sum.inl s(⟨a.1 - k, by omega⟩, ⟨b.1 - k, by omega⟩))
      else if a.1 = r₁.1 ∨ b.1 = r₁.1 then Sum.inr (Sum.inr false)
      else Sum.inr (Sum.inr true)
  have henc_symm : ∀ a b, encEdge a b = encEdge b a := by
    intro a b
    unfold encEdge
    by_cases h1 : a.1 < k ∧ b.1 < k
    · have h1' : b.1 < k ∧ a.1 < k := ⟨h1.2, h1.1⟩
      rw [dif_pos h1, dif_pos h1']; exact congrArg Sum.inl Sym2.eq_swap
    · have h1' : ¬ (b.1 < k ∧ a.1 < k) := fun h => h1 ⟨h.2, h.1⟩
      rw [dif_neg h1, dif_neg h1']
      by_cases h2 : (k ≤ a.1 ∧ a.1 < k + k) ∧ (k ≤ b.1 ∧ b.1 < k + k)
      · have h2' : (k ≤ b.1 ∧ b.1 < k + k) ∧ (k ≤ a.1 ∧ a.1 < k + k) := ⟨h2.2, h2.1⟩
        rw [dif_pos h2, dif_pos h2']; exact congrArg (Sum.inr ∘ Sum.inl) Sym2.eq_swap
      · have h2' : ¬ ((k ≤ b.1 ∧ b.1 < k + k) ∧ (k ≤ a.1 ∧ a.1 < k + k)) := fun h => h2 ⟨h.2, h.1⟩
        rw [dif_neg h2, dif_neg h2']
        have hor : (a.1 = r₁.1 ∨ b.1 = r₁.1) ↔ (b.1 = r₁.1 ∨ a.1 = r₁.1) := or_comm
        simp only [hor]
  have hfE_inl : ∀ {e : Sym2 (Fin (k + k + 1))}, e ∈ J.edgeSet → ∀ {e' : Sym2 (Fin k)},
      Sym2.lift ⟨encEdge, henc_symm⟩ e = Sum.inl e' → e' ∈ T.edgeSet := by
    rintro ⟨a, b⟩ hab e' hval
    have hadj : J.Adj a b := hab
    change encEdge a b = Sum.inl e' at hval
    unfold encEdge at hval
    by_cases h1 : a.1 < k ∧ b.1 < k
    · rw [dif_pos h1] at hval
      injection hval with heq; subst heq
      rcases h1 with ⟨ha1, hb1⟩
      rcases hadj with ⟨_, _, h⟩ | ⟨⟨h', _⟩, _, _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      · exact h
      · omega
      · omega
      · omega
    · rw [dif_neg h1] at hval
      split_ifs at hval
  have hfE_inr : ∀ {e : Sym2 (Fin (k + k + 1))}, e ∈ J.edgeSet → ∀ {e' : Sym2 (Fin k)},
      Sym2.lift ⟨encEdge, henc_symm⟩ e = Sum.inr (Sum.inl e') → e' ∈ T.edgeSet := by
    rintro ⟨a, b⟩ hab e' hval
    have hadj : J.Adj a b := hab
    change encEdge a b = Sum.inr (Sum.inl e') at hval
    unfold encEdge at hval
    by_cases h1 : a.1 < k ∧ b.1 < k
    · rw [dif_pos h1] at hval; cases hval
    · rw [dif_neg h1] at hval
      by_cases h2 : (k ≤ a.1 ∧ a.1 < k + k) ∧ (k ≤ b.1 ∧ b.1 < k + k)
      · rw [dif_pos h2] at hval
        injection hval with hval'; injection hval' with heq; subst heq
        rcases h2 with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
        rcases hadj with ⟨h', _, _⟩ | ⟨_, _, h⟩ | ⟨h', _⟩ | ⟨h', _⟩
        · omega
        · exact h
        · omega
        · omega
      · rw [dif_neg h2] at hval; split_ifs at hval <;> cases hval
  let liftF : ∀ {e : Sym2 (Fin (k + k + 1))}, e ∈ J.edgeSet →
      ∀ (z : Sym2 (Fin k) ⊕ Sym2 (Fin k) ⊕ Bool), Sym2.lift ⟨encEdge, henc_symm⟩ e = z →
      T.edgeSet ⊕ T.edgeSet ⊕ Bool
    | _, he, Sum.inl e', hz => Sum.inl ⟨e', hfE_inl he hz⟩
    | _, he, Sum.inr (Sum.inl e'), hz => Sum.inr (Sum.inl ⟨e', hfE_inr he hz⟩)
    | _, _, Sum.inr (Sum.inr b), _ => Sum.inr (Sum.inr b)
  let fE : J.edgeSet → T.edgeSet ⊕ T.edgeSet ⊕ Bool := fun ⟨e, he⟩ =>
    liftF he (Sym2.lift ⟨encEdge, henc_symm⟩ e) rfl
  have hval_eq : ∀ {e : Sym2 (Fin (k + k + 1))} (he : e ∈ J.edgeSet)
      (z : Sym2 (Fin k) ⊕ Sym2 (Fin k) ⊕ Bool) (hz : Sym2.lift ⟨encEdge, henc_symm⟩ e = z),
      (match liftF he z hz with
        | Sum.inl x => Sum.inl x.1
        | Sum.inr (Sum.inl x) => Sum.inr (Sum.inl x.1)
        | Sum.inr (Sum.inr b) => Sum.inr (Sum.inr b)) = z := by
    intro e he z hz
    rcases z with e' | (e' | b) <;> rfl
  have hfE_inj : Function.Injective fE := by
    have hcases : ∀ {a b : Fin (k + k + 1)}, J.Adj a b →
        (∃ (ha : a.1 < k) (hb : b.1 < k),
          encEdge a b = Sum.inl s(⟨a.1, ha⟩, ⟨b.1, hb⟩)) ∨
        (∃ (ha : k ≤ a.1 ∧ a.1 < k + k) (hb : k ≤ b.1 ∧ b.1 < k + k),
          encEdge a b = Sum.inr (Sum.inl s(⟨a.1 - k, by omega⟩, ⟨b.1 - k, by omega⟩))) ∨
        (s(a, b) = s(root, inL r₁) ∧ encEdge a b = Sum.inr (Sum.inr false)) ∨
        (s(a, b) = s(root, inR r₂) ∧ encEdge a b = Sum.inr (Sum.inr true)) := by
      intro a b hab
      rcases hab with ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩ | ⟨ha, hb | hb⟩ | ⟨hb, ha | ha⟩
      · exact Or.inl ⟨ha, hb, dif_pos ⟨ha, hb⟩⟩
      · refine Or.inr (Or.inl ⟨ha, hb, ?_⟩)
        unfold encEdge; rw [dif_neg (by omega), dif_pos ⟨ha, hb⟩]
      · refine Or.inr (Or.inr (Or.inl ⟨Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext ha, Fin.ext hb⟩), ?_⟩))
        unfold encEdge; rw [dif_neg (by omega), dif_neg (by omega), if_pos (Or.inr hb)]
      · refine Or.inr (Or.inr (Or.inr ⟨Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext ha, Fin.ext hb⟩), ?_⟩))
        unfold encEdge; rw [dif_neg (by omega), dif_neg (by omega), if_neg (by have := r₁.2; omega)]
      · refine Or.inr (Or.inr (Or.inl ⟨Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext ha, Fin.ext hb⟩), ?_⟩))
        unfold encEdge; rw [dif_neg (by omega), dif_neg (by omega), if_pos (Or.inl ha)]
      · refine Or.inr (Or.inr (Or.inr ⟨Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext ha, Fin.ext hb⟩), ?_⟩))
        unfold encEdge; rw [dif_neg (by omega), dif_neg (by omega), if_neg (by have := r₁.2; omega)]
    rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
    apply Subtype.ext
    have henc_eq : encEdge a₁ b₁ = encEdge a₂ b₂ := by
      have h1' := hval_eq h₁ _ rfl
      have h2' := hval_eq h₂ _ rfl
      change (match fE ⟨s(a₁, b₁), h₁⟩ with
        | Sum.inl x => Sum.inl x.1
        | Sum.inr (Sum.inl x) => Sum.inr (Sum.inl x.1)
        | Sum.inr (Sum.inr b) => Sum.inr (Sum.inr b)) = encEdge a₁ b₁ at h1'
      change (match fE ⟨s(a₂, b₂), h₂⟩ with
        | Sum.inl x => Sum.inl x.1
        | Sum.inr (Sum.inl x) => Sum.inr (Sum.inl x.1)
        | Sum.inr (Sum.inr b) => Sum.inr (Sum.inr b)) = encEdge a₂ b₂ at h2'
      rw [heq] at h1'
      exact h1'.symm.trans h2'
    rcases hcases h₁ with ⟨ha1, hb1, c1⟩ | ⟨ha1, hb1, c1⟩ | ⟨s1, c1⟩ | ⟨s1, c1⟩ <;>
      rcases hcases h₂ with ⟨ha2, hb2, c2⟩ | ⟨ha2, hb2, c2⟩ | ⟨s2, c2⟩ | ⟨s2, c2⟩ <;>
      rw [c1, c2] at henc_eq
    · injection henc_eq with heq'
      rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (congrArg (fun x : Fin k => x.1) e1),
          Fin.ext (congrArg (fun x : Fin k => x.1) e2)⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (congrArg (fun x : Fin k => x.1) e1),
          Fin.ext (congrArg (fun x : Fin k => x.1) e2)⟩)
    · cases henc_eq
    · cases henc_eq
    · cases henc_eq
    · cases henc_eq
    · injection henc_eq with h'; injection h' with heq'
      rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have v1 : a₁.1 - k = a₂.1 - k := congrArg (fun x : Fin k => x.1) e1
        have v2 : b₁.1 - k = b₂.1 - k := congrArg (fun x : Fin k => x.1) e2
        have h1a : a₁.1 = a₂.1 := by
          calc a₁.1 = a₁.1 - k + k := (Nat.sub_add_cancel ha1.1).symm
            _ = a₂.1 - k + k := by rw [v1]
            _ = a₂.1 := Nat.sub_add_cancel ha2.1
        have h1b : b₁.1 = b₂.1 := by
          calc b₁.1 = b₁.1 - k + k := (Nat.sub_add_cancel hb1.1).symm
            _ = b₂.1 - k + k := by rw [v2]
            _ = b₂.1 := Nat.sub_add_cancel hb2.1
        exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h1a, Fin.ext h1b⟩)
      · have v1 : a₁.1 - k = b₂.1 - k := congrArg (fun x : Fin k => x.1) e1
        have v2 : b₁.1 - k = a₂.1 - k := congrArg (fun x : Fin k => x.1) e2
        have h1a : a₁.1 = b₂.1 := by
          calc a₁.1 = a₁.1 - k + k := (Nat.sub_add_cancel ha1.1).symm
            _ = b₂.1 - k + k := by rw [v1]
            _ = b₂.1 := Nat.sub_add_cancel hb2.1
        have h1b : b₁.1 = a₂.1 := by
          calc b₁.1 = b₁.1 - k + k := (Nat.sub_add_cancel hb1.1).symm
            _ = a₂.1 - k + k := by rw [v2]
            _ = a₂.1 := Nat.sub_add_cancel ha2.1
        exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h1a, Fin.ext h1b⟩)
    · cases henc_eq
    · cases henc_eq
    · cases henc_eq
    · cases henc_eq
    · exact s1.trans s2.symm
    · cases henc_eq
    · cases henc_eq
    · cases henc_eq
    · cases henc_eq
    · exact s1.trans s2.symm
  have hle : Nat.card J.edgeSet ≤ Nat.card (T.edgeSet ⊕ T.edgeSet ⊕ Bool) :=
    Nat.card_le_card_of_injective fE hfE_inj
  have hsum_card : Nat.card (T.edgeSet ⊕ T.edgeSet ⊕ Bool) =
      Nat.card T.edgeSet + Nat.card T.edgeSet + 2 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_bool]
    omega
  rw [hsum_card] at hle
  obtain ⟨S, hSJ, hS_tree⟩ := hconn.exists_isTree_le
  have hcard_S : Nat.card S.edgeSet + 1 = Nat.card (Fin (k + k + 1)) :=
    (SimpleGraph.isTree_iff_connected_and_card.mp hS_tree).2
  have hS_le_J : Nat.card S.edgeSet ≤ Nat.card J.edgeSet :=
    Nat.card_le_card_of_injective (fun ⟨e, he⟩ => ⟨e, SimpleGraph.edgeSet_mono hSJ he⟩)
      (fun _ _ h => Subtype.ext (congrArg (fun x : J.edgeSet => x.1) h))
  rw [Nat.card_fin] at hcard_T hcard_S
  have hcard_J : Nat.card J.edgeSet + 1 = Nat.card (Fin (k + k + 1)) := by
    rw [Nat.card_fin]
    omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard_J⟩

/-- Contracting one node `u` into an adjacent node `p` in an `AbsTD G` when `D.bag u ⊆ D.bag p`. -/
private lemma AbsTD.contract_node {G : Graph} (D : AbsTD G) {u p : Fin D.k}
    (hup : D.tree.Adj u p) (hsub : D.bag u ⊆ D.bag p) :
    ∃ (D' : AbsTD G) (φ : Fin D'.k → Fin D.k),
      D'.k + 1 = D.k ∧ Function.Injective φ ∧
      (∀ t, D'.bag t = D.bag (φ t)) ∧
      (∀ t, φ t ≠ u) ∧
      (∃ p' : Fin D'.k, φ p' = p) ∧
      (∀ s t : Fin D'.k, D'.tree.Adj s t →
        ∃ a b : Fin D.k, D.tree.Adj a b ∧ D'.bag s ∩ D'.bag t ⊆ D.bag a ∩ D.bag b) := by
  classical
  have hk_pos : 0 < D.k := Nat.pos_of_ne_zero (fun h0 => by have := u.2; omega)
  let k' := D.k - 1
  have hk' : k' + 1 = D.k := Nat.sub_add_cancel hk_pos
  -- Embedding `φ : Fin k' → Fin D.k` skipping `u` (`Fin.succAbove`).
  let u' : Fin (k' + 1) := ⟨u.1, hk'.symm ▸ u.2⟩
  let φ : Fin k' → Fin D.k := fun t => ⟨(u'.succAbove t).1, hk' ▸ (u'.succAbove t).2⟩
  have hφ_inj : Function.Injective φ := fun a b h => by
    apply Fin.succAbove_right_injective (p := u')
    exact Fin.ext (congrArg (fun x : Fin D.k => x.1) h)
  have hφ_ne : ∀ t, φ t ≠ u := fun t h => by
    exact Fin.succAbove_ne u' t (Fin.ext (congrArg (fun x : Fin D.k => x.1) h))
  -- Inverse on `Fin D.k \ {u}`.
  have hφ_surj : ∀ x : Fin D.k, x ≠ u → ∃ t : Fin k', φ t = x := fun x hx => by
    have hx' : (⟨x.1, hk'.symm ▸ x.2⟩ : Fin (k' + 1)) ≠ u' := fun h =>
      hx (Fin.ext (congrArg (fun z : Fin (k' + 1) => z.1) h))
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hx'
    exact ⟨t, Fin.ext (congrArg (fun z : Fin (k' + 1) => z.1) ht)⟩
  obtain ⟨p', hp'⟩ := hφ_surj p hup.ne.symm
  -- New tree on `Fin k'`: keep edges avoiding `u`, and connect former neighbours of `u` to `p'`.
  let T' : SimpleGraph (Fin k') :=
    { Adj := fun a b => a ≠ b ∧
        (D.tree.Adj (φ a) (φ b) ∨
          (a = p' ∧ D.tree.Adj u (φ b)) ∨
          (b = p' ∧ D.tree.Adj u (φ a)))
      symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
        rcases h with h1 | h2 | h3
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl h3)⟩⟩
      loopless := ⟨fun a ⟨h, _⟩ => h rfl⟩ }
  -- Map `ψ : Fin D.k → Fin k'` sending `u ↦ p'` and `φ t ↦ t`.
  let ψ : Fin D.k → Fin k' := fun x =>
    if hx : x = u then p' else (hφ_surj x hx).choose
  have hψ_u : ψ u = p' := by simp [ψ]
  have hψ_φ : ∀ t, ψ (φ t) = t := fun t => by
    have hne := hφ_ne t
    simp only [ψ, hne, ↓reduceDIte]
    exact hφ_inj (hφ_surj (φ t) hne).choose_spec
  have hφ_ψ_ne : ∀ {x}, x ≠ u → φ (ψ x) = x := fun {x} hx => by
    simp only [ψ, hx, ↓reduceDIte]
    exact (hφ_surj x hx).choose_spec
  have hψ_adj : ∀ {x y : Fin D.k}, D.tree.Adj x y → ψ x = ψ y ∨ T'.Adj (ψ x) (ψ y) := by
    intro x y hxy
    by_cases hxu : x = u
    · rw [hxu] at hxy ⊢
      have hyu : y ≠ u := hxy.ne.symm
      rw [hψ_u]
      by_cases hyp : y = p
      · rw [hyp, ← hp', hψ_φ]; exact Or.inl rfl
      · right
        refine ⟨fun h => hyp (by rw [← hφ_ψ_ne hyu, ← h, hp']),
          Or.inr (Or.inl ⟨rfl, by rwa [hφ_ψ_ne hyu]⟩)⟩
    · by_cases hyu : y = u
      · rw [hyu] at hxy ⊢
        rw [hψ_u]
        by_cases hxp : x = p
        · rw [hxp, ← hp', hψ_φ]; exact Or.inl rfl
        · right
          refine ⟨fun h => hxp (by rw [← hφ_ψ_ne hxu, h, hp']),
            Or.inr (Or.inr ⟨rfl, by rw [hφ_ψ_ne hxu]; exact hxy.symm⟩)⟩
      · right
        refine ⟨fun h => hxy.ne (by rw [← hφ_ψ_ne hxu, ← hφ_ψ_ne hyu, h]),
          Or.inl (by rw [hφ_ψ_ne hxu, hφ_ψ_ne hyu]; exact hxy)⟩
  -- Lifting walks of `T'` back to walks of `D.tree` (replacing `p' ~ b` via `p ~ u ~ φ b`).
  have hlift_edge : ∀ {a b : Fin k'}, T'.Adj a b →
      D.tree.Adj (φ a) (φ b) ∨
        (a = p' ∧ D.tree.Adj (φ a) u ∧ D.tree.Adj u (φ b)) ∨
        (b = p' ∧ D.tree.Adj (φ a) u ∧ D.tree.Adj u (φ b)) := by
    intro a b ⟨_, h⟩
    rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨rfl, hp'.symm ▸ hup.symm, h2⟩)
    · exact Or.inr (Or.inr ⟨rfl, h3.symm, hp'.symm ▸ hup⟩)
  -- `T'` is connected (push walks of `D.tree` through `ψ`).
  have hψ_reach : ∀ {x y : Fin D.k}, D.tree.Reachable x y → T'.Reachable (ψ x) (ψ y) := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b d hab _ ih =>
      rcases hψ_adj hab with heq | hadj
      · rw [heq]; exact ih
      · exact hadj.reachable.trans ih
  have hT'_conn : T'.Connected :=
    { preconnected := fun a b => by
        have := hψ_reach (D.isTree.connected (φ a) (φ b))
        rwa [hψ_φ, hψ_φ] at this
      nonempty := ⟨p'⟩ }
  have hno_tri : ∀ b : Fin k', D.tree.Adj u (φ b) → ¬ D.tree.Adj p (φ b) := by
    intro b hub hpb
    have hc : (SimpleGraph.Walk.cons hup (SimpleGraph.Walk.cons hpb
        (SimpleGraph.Walk.cons hub.symm SimpleGraph.Walk.nil))).IsCycle := by
      have h1 : u ≠ p := hup.ne
      have h2 : p ≠ φ b := hpb.ne
      have h3 : u ≠ φ b := hub.ne
      simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def, h1, h2, h3,
        Ne.symm h1, Ne.symm h2, Ne.symm h3, Sym2.eq_iff]
    exact D.isTree.isAcyclic _ hc
  -- Define injection `eMap : T'.edgeSet → {e ∈ D.tree.edgeSet // e ≠ s(u, p)}`!
  let liftEdge : Fin k' → Fin k' → Sym2 (Fin D.k) := fun a b =>
    if D.tree.Adj (φ a) (φ b) then s(φ a, φ b)
    else if a = p' then s(u, φ b)
    else if b = p' then s(u, φ a)
    else s(u, u)
  have hlift_symm : ∀ a b, liftEdge a b = liftEdge b a := by
    intro a b
    unfold liftEdge
    by_cases h1 : D.tree.Adj (φ a) (φ b)
    · simp only [h1, h1.symm, ↓reduceIte]; exact Sym2.eq_swap
    · simp only [h1, mt SimpleGraph.Adj.symm h1, ↓reduceIte]
      by_cases ha : a = p' <;> by_cases hb : b = p'
      · subst ha hb; simp
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
  have hT'_acyc : T'.IsAcyclic := by
    have hcard_D : Nat.card D.tree.edgeSet + 1 = Nat.card (Fin D.k) :=
      (SimpleGraph.isTree_iff_connected_and_card.mp D.isTree).2
    let fE : T'.edgeSet → D.tree.edgeSet := fun ⟨e, he⟩ =>
      ⟨Sym2.lift ⟨liftEdge, hlift_symm⟩ e, by
        rcases e with ⟨a, b⟩
        change liftEdge a b ∈ D.tree.edgeSet
        have hab : T'.Adj a b := he
        unfold liftEdge
        by_cases h1 : D.tree.Adj (φ a) (φ b)
        · simp only [h1, ↓reduceIte]; exact h1
        · simp only [h1, ↓reduceIte]
          by_cases ha : a = p'
          · simp only [ha, ↓reduceIte]
            rcases hab.2 with h | ⟨_, h⟩ | ⟨hb, _⟩
            · exact absurd h h1
            · exact h
            · exact absurd (ha.trans hb.symm) hab.1
          · simp only [ha, ↓reduceIte]
            rcases hab.2 with h | ⟨h, _⟩ | ⟨hb, h⟩
            · exact absurd h h1
            · exact absurd h ha
            · simp only [hb, ↓reduceIte]; exact h⟩
    have hfE_ne : ∀ e : T'.edgeSet, (fE e).1 ≠ s(u, p) := by
      rintro ⟨⟨a, b⟩, hab⟩
      change liftEdge a b ≠ s(u, p)
      unfold liftEdge
      by_cases h1 : D.tree.Adj (φ a) (φ b)
      · simp only [h1, ↓reduceIte]
        intro heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact hφ_ne a h
        · exact hφ_ne b h
      · simp only [h1, ↓reduceIte]
        by_cases ha : a = p'
        · simp only [ha, ↓reduceIte]
          intro heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨_, h⟩
          · exact hab.1 (ha.trans (hφ_inj (h.trans hp'.symm)).symm)
          · exact hφ_ne b h
        · simp only [ha, ↓reduceIte]
          rcases hab.2 with h' | ⟨h', _⟩ | ⟨hb, _⟩
          · exact absurd h' h1
          · exact absurd h' ha
          · rw [if_pos hb]
            intro heq; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨_, h⟩
            · exact hab.1 ((hφ_inj (h.trans hp'.symm)).trans hb.symm)
            · exact hφ_ne a h
    have hfE_cases : ∀ {a b : Fin k'}, T'.Adj a b →
        (liftEdge a b = s(φ a, φ b)) ∨
        (a = p' ∧ liftEdge a b = s(u, φ b)) ∨
        (b = p' ∧ liftEdge a b = s(u, φ a)) := by
      intro a b hab
      unfold liftEdge
      by_cases h1 : D.tree.Adj (φ a) (φ b)
      · exact Or.inl (if_pos h1)
      · simp only [h1, ↓reduceIte]
        rcases hab.2 with h | ⟨ha, _⟩ | ⟨hb, _⟩
        · exact absurd h h1
        · exact Or.inr (Or.inl ⟨ha, if_pos ha⟩)
        · have ha : a ≠ p' := fun h => hab.1 (h.trans hb.symm)
          exact Or.inr (Or.inr ⟨hb, by rw [if_neg ha, if_pos hb]⟩)
    have hfE_inj : Function.Injective fE := by
      rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
      have heq' : liftEdge a₁ b₁ = liftEdge a₂ b₂ := congrArg Subtype.val heq
      apply Subtype.ext
      change s(a₁, b₁) = s(a₂, b₂)
      have hne_u : ∀ x y z : Fin k', s(φ x, φ y) ≠ s(u, φ z) := fun x y z h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h, _⟩ | ⟨_, h⟩
        · exact hφ_ne x h
        · exact hφ_ne y h
      have heq_u : ∀ x y : Fin k', s(u, φ x) = s(u, φ y) → x = y := fun x y h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨_, h⟩
        · exact hφ_inj h
        · exact absurd h (hφ_ne x)
      rcases hfE_cases h₁ with c1 | ⟨ha1, c1⟩ | ⟨hb1, c1⟩ <;>
        rcases hfE_cases h₂ with c2 | ⟨ha2, c2⟩ | ⟨hb2, c2⟩ <;>
        rw [c1, c2] at heq'
      · rw [Sym2.eq_iff] at heq'
        rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨hφ_inj h1, hφ_inj h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨hφ_inj h1, hφ_inj h2⟩)
      · exact absurd heq' (hne_u _ _ _)
      · exact absurd heq' (hne_u _ _ _)
      · exact absurd heq'.symm (hne_u _ _ _)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨ha1.trans ha2.symm, heq_u _ _ heq'⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨ha1.trans hb2.symm, heq_u _ _ heq'⟩)
      · exact absurd heq'.symm (hne_u _ _ _)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨heq_u _ _ heq', hb1.trans ha2.symm⟩)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨heq_u _ _ heq', hb1.trans hb2.symm⟩)
    -- So `Nat.card T'.edgeSet + 1 ≤ Nat.card D.tree.edgeSet`, hence `Nat.card T'.edgeSet + 1 ≤ k'`.
    have hup_mem : s(u, p) ∈ D.tree.edgeSet := hup
    let gE : Option T'.edgeSet → D.tree.edgeSet := fun o =>
      match o with
      | none => ⟨s(u, p), hup_mem⟩
      | some e => fE e
    have hgE_inj : Function.Injective gE := by
      rintro (none | e₁) (none | e₂) heq
      · rfl
      · exact absurd (congrArg Subtype.val heq).symm (hfE_ne e₂)
      · exact absurd (congrArg Subtype.val heq) (hfE_ne e₁)
      · exact congrArg some (hfE_inj heq)
    have hle := Nat.card_le_card_of_injective gE hgE_inj
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at hle hcard_D
    obtain ⟨S, hST', hS_tree⟩ := hT'_conn.exists_isTree_le
    have hcard_S : Nat.card S.edgeSet + 1 = Nat.card (Fin k') :=
      (SimpleGraph.isTree_iff_connected_and_card.mp hS_tree).2
    have hS_le_T' : Nat.card S.edgeSet ≤ Nat.card T'.edgeSet :=
      Nat.card_le_card_of_injective (fun ⟨e, he⟩ => ⟨e, SimpleGraph.edgeSet_mono hST' he⟩)
        (fun _ _ h => Subtype.ext (congrArg (fun x : T'.edgeSet => x.1) h))
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard_S hS_le_T'
    have hcard_eq : Nat.card T'.edgeSet + 1 = Nat.card (Fin k') := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
    exact (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hT'_conn, hcard_eq⟩).isAcyclic
  -- Build `D' : AbsTD G` with `D'.bag t = D.bag (φ t)`.
  have hbag_ψ : ∀ x : Fin D.k, D.bag x ⊆ D.bag (φ (ψ x)) := by
    intro x
    by_cases hxu : x = u
    · subst hxu; rw [hψ_u, hp']; exact hsub
    · rw [hφ_ψ_ne hxu]
  let D' : AbsTD G :=
    { k := k'
      tree := T'
      bag := fun t => D.bag (φ t)
      isTree := ⟨hT'_conn, hT'_acyc⟩
      sub_range := fun t => D.sub_range (φ t)
      cover := fun v hv => by
        obtain ⟨x, hx⟩ := D.cover v hv
        exact ⟨ψ x, hbag_ψ x hx⟩
      edge_cover := fun e he => by
        obtain ⟨x, h1, h2⟩ := D.edge_cover e he
        exact ⟨ψ x, hbag_ψ x h1, hbag_ψ x h2⟩
      conn := fun v hv => by
        obtain ⟨x₀, hx₀⟩ := D.cover v hv
        refine { preconnected := fun a b => ?_, nonempty := ⟨⟨ψ x₀, hbag_ψ x₀ hx₀⟩⟩ }
        obtain ⟨w⟩ := D.conn v hv ⟨φ a.1, a.2⟩ ⟨φ b.1, b.2⟩
        have hpush : ∀ {x y : {t : Fin D.k // v ∈ D.bag t}}
            (w : (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Walk x y),
            (T'.induce {t : Fin k' | v ∈ D.bag (φ t)}).Reachable
              ⟨ψ x.1, hbag_ψ x.1 x.2⟩ ⟨ψ y.1, hbag_ψ y.1 y.2⟩ := by
          intro x y w
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons s t d hst _ ih =>
            rcases hψ_adj hst with heq | hadj
            · have : (⟨ψ s.1, hbag_ψ s.1 s.2⟩ : {t : Fin k' // v ∈ D.bag (φ t)}) =
                  ⟨ψ t.1, hbag_ψ t.1 t.2⟩ := Subtype.ext heq
              rw [this]; exact ih
            · have hadj' : (T'.induce {t : Fin k' | v ∈ D.bag (φ t)}).Adj
                  ⟨ψ s.1, hbag_ψ s.1 s.2⟩ ⟨ψ t.1, hbag_ψ t.1 t.2⟩ := hadj
              exact hadj'.reachable.trans ih
        have hr := hpush w
        have ha : (⟨ψ (φ a.1), hbag_ψ (φ a.1) a.2⟩ : {t : Fin k' // v ∈ D.bag (φ t)}) = a :=
          Subtype.ext (hψ_φ a.1)
        have hb : (⟨ψ (φ b.1), hbag_ψ (φ b.1) b.2⟩ : {t : Fin k' // v ∈ D.bag (φ t)}) = b :=
          Subtype.ext (hψ_φ b.1)
        rwa [ha, hb] at hr }
  refine ⟨D', φ, hk', hφ_inj, fun _ => rfl, hφ_ne, ⟨p', hp'⟩, fun s t hst => ?_⟩
  rcases hlift_edge hst with h1 | ⟨_, hpu, hub⟩ | ⟨_, hsu, hup'⟩
  · exact ⟨φ s, φ t, h1, Finset.Subset.refl _⟩
  · refine ⟨u, φ t, hub, fun v hv => ?_⟩
    have hvp : v ∈ D.bag (φ s) := (Finset.mem_inter.mp hv).1
    have hvt : v ∈ D.bag (φ t) := (Finset.mem_inter.mp hv).2
    have hv_lt : v < G.n := Finset.mem_range.mp (D.sub_range _ hvp)
    obtain ⟨w⟩ := D.conn v hv_lt ⟨φ s, hvp⟩ ⟨φ t, hvt⟩
    let w' : D.tree.Walk (φ s) (φ t) :=
      w.map (SimpleGraph.Embedding.induce {x : Fin D.k | v ∈ D.bag x}).toHom
    have ht_ne_p : φ t ≠ φ s := fun h => hst.1 (hφ_inj h).symm
    have hft_br : φ t ∈ treeBranch D.tree (φ s) u :=
      treeBranch_subset_of_adj_ne D.isTree hpu hub ht_ne_p (adj_mem_treeBranch D.isTree hub)
    have hu_in := (mem_support_of_walk_across_edge D.isTree hpu (adj_mem_treeBranch D.isTree hpu.symm)
      hft_br w').2
    exact Finset.mem_inter.mpr ⟨mem_of_mem_support_map_induce w hu_in, hvt⟩
  · refine ⟨φ s, u, hsu, fun v hv => ?_⟩
    have hvs : v ∈ D.bag (φ s) := (Finset.mem_inter.mp hv).1
    have hvp : v ∈ D.bag (φ t) := (Finset.mem_inter.mp hv).2
    have hv_lt : v < G.n := Finset.mem_range.mp (D.sub_range _ hvp)
    obtain ⟨w⟩ := D.conn v hv_lt ⟨φ s, hvs⟩ ⟨φ t, hvp⟩
    let w' : D.tree.Walk (φ s) (φ t) :=
      w.map (SimpleGraph.Embedding.induce {x : Fin D.k | v ∈ D.bag x}).toHom
    have hs_ne_p : φ s ≠ φ t := fun h => hst.1 (hφ_inj h)
    have hfs_br : φ s ∈ treeBranch D.tree (φ t) u :=
      treeBranch_subset_of_adj_ne D.isTree hup'.symm hsu.symm hs_ne_p (adj_mem_treeBranch D.isTree hsu.symm)
    have hu_in := (mem_support_of_walk_across_edge D.isTree hup' hfs_br
      (adj_mem_treeBranch D.isTree hup') w').1
    exact Finset.mem_inter.mpr ⟨hvs, mem_of_mem_support_map_induce w hu_in⟩

/-- Repeatedly contracting non-root nodes whose bag is contained in their parent's bag eliminates
all non-root bags contained in `D.bag r` without increasing adhesion size (Korhonen Lemma 15.26). -/
private lemma AbsTD.simplify_at_root {G : Graph} {h : ℕ} (D : AbsTD G) (hadh : D.AdhLt h)
    (r : Fin D.k) :
    ∃ (D' : AbsTD G) (r' : Fin D'.k) (φ : Fin D'.k → Fin D.k),
      D'.AdhLt h ∧ Function.Injective φ ∧ φ r' = r ∧
      (∀ t, D'.bag t = D.bag (φ t)) ∧
      ∀ t, t ≠ r' → ¬ D'.bag t ⊆ D.bag r := by
  suffices hrec : ∀ n : ℕ, ∀ (D : AbsTD G), D.k = n → D.AdhLt h → ∀ r : Fin D.k,
      ∃ (D' : AbsTD G) (r' : Fin D'.k) (φ : Fin D'.k → Fin D.k),
        D'.AdhLt h ∧ Function.Injective φ ∧ φ r' = r ∧
        (∀ t, D'.bag t = D.bag (φ t)) ∧
        ∀ t, t ≠ r' → ¬ D'.bag t ⊆ D.bag r by
    exact hrec D.k D rfl hadh r
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro D hDk hadh r
    by_cases hred : ∃ u p : Fin D.k, u ≠ r ∧ D.tree.Adj u p ∧ D.bag u ⊆ D.bag p
    · obtain ⟨u, p, hur, hup, hsub⟩ := hred
      obtain ⟨D₁, φ₁, hk₁, hφ₁_inj, hφ₁_bag, hφ₁_ne, _, hφ₁_adh⟩ := D.contract_node hup hsub
      have hadh₁ : D₁.AdhLt h := by
        intro s t hst
        obtain ⟨a, b, hab, hsub_ab⟩ := hφ₁_adh s t hst
        exact lt_of_le_of_lt (Finset.card_le_card hsub_ab) (hadh a b hab)
      -- Since `u ≠ r`, `r` has a preimage `r₁` under `φ₁` (which is an injection into `Fin D.k \ {u}`).
      have hr₁_ex : ∃ r₁ : Fin D₁.k, φ₁ r₁ = r := by
        -- `Finset.univ.image φ₁` has card `D₁.k = D.k - 1` and misses `u`, so it equals `univ \ {u}`.
        have hsub_u : Finset.univ.image φ₁ ⊆ Finset.univ.erase u := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
          exact Finset.mem_erase.mpr ⟨hφ₁_ne t, Finset.mem_univ _⟩
        have hcard_eq : (Finset.univ.image φ₁).card = (Finset.univ.erase u).card := by
          rw [Finset.card_image_of_injective _ hφ₁_inj, Finset.card_fin,
              Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
          omega
        have heq := Finset.eq_of_subset_of_card_le hsub_u (le_of_eq hcard_eq.symm)
        have hr_in : r ∈ Finset.univ.image φ₁ := by
          rw [heq]; exact Finset.mem_erase.mpr ⟨hur.symm, Finset.mem_univ r⟩
        rcases Finset.mem_image.mp hr_in with ⟨r₁, _, hr₁⟩
        exact ⟨r₁, hr₁⟩
      obtain ⟨r₁, hr₁⟩ := hr₁_ex
      obtain ⟨D', r', φ₂, hadh', hφ₂_inj, hφ₂_r, hφ₂_bag, hno⟩ :=
        ih D₁.k (by omega) D₁ rfl hadh₁ r₁
      refine ⟨D', r', φ₁ ∘ φ₂, hadh', hφ₁_inj.comp hφ₂_inj, by simp [hφ₂_r, hr₁],
        fun t => by rw [hφ₂_bag t, hφ₁_bag (φ₂ t)]; rfl, fun t ht => ?_⟩
      have hbag_r : D₁.bag r₁ = D.bag r := by rw [hφ₁_bag r₁, hr₁]
      rw [← hbag_r]
      exact hno t ht
    · push Not at hred
      refine ⟨D, r, id, hadh, Function.injective_id, rfl, fun _ => rfl, fun t htr hsub_r => ?_⟩
      -- If `D.bag t ⊆ D.bag r` and `t ≠ r`, let `p` be the next node on the path from `t` to `r`.
      obtain ⟨p_tr, hp_tr, _⟩ := D.isTree.existsUnique_path t r
      cases p_tr with
      | nil => exact absurd rfl htr
      | @cons _ p _ htp q =>
        have hsub_p : D.bag t ⊆ D.bag p := by
          intro v hv
          have hvr : v ∈ D.bag r := hsub_r hv
          have hv_lt : v < G.n := Finset.mem_range.mp (D.sub_range t hv)
          obtain ⟨w⟩ := D.conn v hv_lt ⟨t, hv⟩ ⟨r, hvr⟩
          let w' : D.tree.Walk t r :=
            w.map (SimpleGraph.Embedding.induce {x : Fin D.k | v ∈ D.bag x}).toHom
          have hnd := hp_tr.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          have hr_br : r ∈ treeBranch D.tree t p :=
            mem_treeBranch_of_walk_avoiding D.isTree htp (adj_mem_treeBranch D.isTree htp) q hnd.1
          have hp_in := (mem_support_of_walk_across_edge D.isTree htp
            (adj_mem_treeBranch D.isTree htp.symm) hr_br w').2
          exact mem_of_mem_support_map_induce w hp_in
        exact hred t p htr htp hsub_p

/-! ## Potential function and Bellenbaum–Diestel refinement step -/

/-- Node potential `Φ_h(B)` from Korhonen Section 15.4. -/
@[expose] def bagPot (h : ℕ) (B : Finset ℕ) : ℕ :=
  if B.card > 3 * h then 4 ^ (4 * h) * (B.card - 3 * h) else 4 ^ B.card

private def tdPot {G : Graph} (h : ℕ) (D : AbsTD G) : ℕ :=
  ∑ t : Fin D.k, bagPot h (D.bag t)

/-- Potential drop at a split node `t` (Korhonen Lemma 15.29, multiplied by `2` to avoid division). -/
lemma bagPot_split_drop {h : ℕ} (hh : 1 ≤ h) {B B₁ B₂ S : Finset ℕ}
    (h1 : B₁.card < B.card) (h2 : B₂.card < B.card)
    (hun : B₁ ∪ B₂ ⊆ B ∪ S) (hint : B₁ ∩ B₂ ⊆ S) (hS : S.card < h) :
    2 * (bagPot h B₁ + bagPot h B₂) + 4 ^ (min B.card h) ≤ 2 * bagPot h B := by
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → 4 ^ a ≤ 4 ^ b := fun h =>
    Nat.pow_le_pow_right (by omega) h
  unfold bagPot
  by_cases hB : B.card > 3 * h
  · have hmin : min B.card h = h := min_eq_right (by omega)
    rw [hmin, if_pos hB]
    have h4h_ge : 4 ^ (3 * h + 1) ≤ 4 ^ (4 * h) := hpow_mono (by omega)
    have h4h_pow : 4 ^ (3 * h + 1) = 4 * 4 ^ (3 * h) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h4h_gt_h : 4 ^ h ≤ 4 ^ (3 * h) := hpow_mono (by omega)
    by_cases hB1 : B₁.card > 3 * h <;> by_cases hB2 : B₂.card > 3 * h
    · rw [if_pos hB1, if_pos hB2]
      have hsum_card : B₁.card + B₂.card ≤ B.card + 2 * h := by
        have h12 := Finset.card_union_add_card_inter B₁ B₂
        have hu := (Finset.card_le_card hun).trans (Finset.card_union_le B S)
        have hi := Finset.card_le_card hint
        omega
      have hfactor : B₁.card - 3 * h + (B₂.card - 3 * h) + h ≤ B.card - 3 * h := by omega
      have hmul : 4 ^ (4 * h) * (B₁.card - 3 * h) + 4 ^ (4 * h) * (B₂.card - 3 * h) +
          4 ^ (4 * h) * h ≤ 4 ^ (4 * h) * (B.card - 3 * h) := by
        rw [← Nat.mul_add, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ hfactor
      have hh4 : 4 ^ h ≤ 4 ^ (4 * h) * h := by
        calc 4 ^ h ≤ 4 ^ (4 * h) := hpow_mono (by omega)
          _ = 4 ^ (4 * h) * 1 := (Nat.mul_one _).symm
          _ ≤ 4 ^ (4 * h) * h := Nat.mul_le_mul_left _ hh
      omega
    · rw [if_pos hB1, if_neg hB2]
      have h1le : B₁.card - 3 * h + 1 ≤ B.card - 3 * h := by omega
      have hmul : 4 ^ (4 * h) * (B₁.card - 3 * h) + 4 ^ (4 * h) ≤ 4 ^ (4 * h) * (B.card - 3 * h) := by
        calc 4 ^ (4 * h) * (B₁.card - 3 * h) + 4 ^ (4 * h)
            = 4 ^ (4 * h) * (B₁.card - 3 * h + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 4 ^ (4 * h) * (B.card - 3 * h) := Nat.mul_le_mul_left _ h1le
      have h2le : 4 ^ B₂.card ≤ 4 ^ (3 * h) := hpow_mono (by omega)
      omega
    · rw [if_neg hB1, if_pos hB2]
      have h2le : B₂.card - 3 * h + 1 ≤ B.card - 3 * h := by omega
      have hmul : 4 ^ (4 * h) * (B₂.card - 3 * h) + 4 ^ (4 * h) ≤ 4 ^ (4 * h) * (B.card - 3 * h) := by
        calc 4 ^ (4 * h) * (B₂.card - 3 * h) + 4 ^ (4 * h)
            = 4 ^ (4 * h) * (B₂.card - 3 * h + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 4 ^ (4 * h) * (B.card - 3 * h) := Nat.mul_le_mul_left _ h2le
      have h1le : 4 ^ B₁.card ≤ 4 ^ (3 * h) := hpow_mono (by omega)
      omega
    · rw [if_neg hB1, if_neg hB2]
      have h1le : 4 ^ B₁.card ≤ 4 ^ (3 * h) := hpow_mono (by omega)
      have h2le : 4 ^ B₂.card ≤ 4 ^ (3 * h) := hpow_mono (by omega)
      have hge1 : 4 ^ (4 * h) ≤ 4 ^ (4 * h) * (B.card - 3 * h) := by
        calc 4 ^ (4 * h) = 4 ^ (4 * h) * 1 := (Nat.mul_one _).symm
          _ ≤ 4 ^ (4 * h) * (B.card - 3 * h) := Nat.mul_le_mul_left _ (by omega)
      omega
  · rw [if_neg hB, if_neg (by omega), if_neg (by omega)]
    have hB_pos : 1 ≤ B.card := by omega
    have h1le : 4 ^ B₁.card ≤ 4 ^ (B.card - 1) := hpow_mono (by omega)
    have h2le : 4 ^ B₂.card ≤ 4 ^ (B.card - 1) := hpow_mono (by omega)
    have h4B : 4 * 4 ^ (B.card - 1) = 4 ^ B.card := by
      have : B.card - 1 + 1 = B.card := Nat.sub_add_cancel hB_pos
      conv_rhs => rw [← this, Nat.pow_succ, Nat.mul_comm]
    have hmin_le : 4 ^ (min B.card h) ≤ 4 ^ B.card := hpow_mono (min_le_left _ _)
    omega

/-- Existence of a split node `t` on the `(t₁, t₂)`-path with `|D.bag t| > |S|`
(Korhonen Lemma 15.30). -/
lemma exists_split_node {G : Graph} {D : AbsTD G} {h : ℕ}
    {C₁ C₂ : Finset ℕ} {t₁ t₂ : Fin D.k} (hw : IsNonLeanWit D h C₁ C₂ t₁ t₂) :
    ∃ t : Fin D.k, (C₁ ∩ C₂).card < (D.bag t).card ∧
      (D.bag t ∩ (C₁ \ C₂)).Nonempty ∧ (D.bag t ∩ (C₂ \ C₁)).Nonempty := by
  classical
  set S := C₁ ∩ C₂
  obtain ⟨p, hp, _⟩ := D.isTree.existsUnique_path t₁ t₂
  -- Every bag on `p` has size `> S.card`.
  have hbag_gt : ∀ z ∈ p.support, S.card < (D.bag z).card := by
    intro z hz
    cases p with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact lt_of_lt_of_le hw.2.2.1 (Finset.card_le_card Finset.inter_subset_left)
    | @cons a b d hab q =>
      -- Every vertex on a non-nil path is incident to some edge of the path.
      have hinc : ∃ w : Fin D.k, s(z, w) ∈ (SimpleGraph.Walk.cons hab q).edges := by
        have hgen : ∀ {x y : Fin D.k} (r : D.tree.Walk x y), ¬ r.Nil → z ∈ r.support →
            ∃ w : Fin D.k, s(z, w) ∈ r.edges := by
          intro x y r
          induction r with
          | nil => intro hne; exact absurd SimpleGraph.Walk.Nil.nil hne
          | @cons a b d hab q ih =>
            intro _ hz'
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz'
            rcases hz' with rfl | hz''
            · exact ⟨b, by simp⟩
            · cases q with
              | nil =>
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz''
                subst hz''
                exact ⟨a, by simp [Sym2.eq_swap]⟩
              | cons hbc q' =>
                obtain ⟨w, hw_e⟩ := ih (fun h => by cases h) hz''
                exact ⟨w, List.mem_cons_of_mem _ hw_e⟩
        exact hgen (SimpleGraph.Walk.cons hab q) (fun h => by cases h) hz
      obtain ⟨w, hw_e⟩ := hinc
      have hgt := hw.2.2.2.2 (D.bag z ∩ D.bag w) ⟨SimpleGraph.Walk.cons hab q, hp, z, w, hw_e, rfl⟩
      exact lt_of_lt_of_le hgt (Finset.card_le_card Finset.inter_subset_left)
  have hSc : (C₁ ∩ C₂).card = S.card := rfl
  -- `D.bag t₁` meets `C₁ \ C₂` and `D.bag t₂` meets `C₂ \ C₁`.
  have ht₁_m : (D.bag t₁ ∩ (C₁ \ C₂)).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hsub : D.bag t₁ ∩ C₁ ⊆ S := by
      intro v hv
      have hv1 := (Finset.mem_inter.mp hv).1
      have hvC₁ := (Finset.mem_inter.mp hv).2
      by_contra hvS
      have hvC₂ : v ∉ C₂ := fun h => hvS (Finset.mem_inter.mpr ⟨hvC₁, h⟩)
      have : v ∈ D.bag t₁ ∩ (C₁ \ C₂) := Finset.mem_inter.mpr ⟨hv1, Finset.mem_sdiff.mpr ⟨hvC₁, hvC₂⟩⟩
      rw [hem] at this; exact Finset.notMem_empty v this
    have := Finset.card_le_card hsub; have := hw.2.2.1; rw [hSc] at this; omega
  have ht₂_m : (D.bag t₂ ∩ (C₂ \ C₁)).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hsub : D.bag t₂ ∩ C₂ ⊆ S := by
      intro v hv
      have hv1 := (Finset.mem_inter.mp hv).1
      have hvC₂ := (Finset.mem_inter.mp hv).2
      by_contra hvS
      have hvC₁ : v ∉ C₁ := fun h => hvS (Finset.mem_inter.mpr ⟨h, hvC₂⟩)
      have : v ∈ D.bag t₂ ∩ (C₂ \ C₁) := Finset.mem_inter.mpr ⟨hv1, Finset.mem_sdiff.mpr ⟨hvC₂, hvC₁⟩⟩
      rw [hem] at this; exact Finset.notMem_empty v this
    have := Finset.card_le_card hsub; have := hw.2.2.2.1; rw [hSc] at this; omega
  -- If no node on `p` meets both `C₁ \ C₂` and `C₂ \ C₁`, then consecutive nodes switch from
  -- `⊆ C₁` to `⊆ C₂`, giving an adhesion `⊆ S`!
  by_contra hnone
  push Not at hnone
  have hsub_or : ∀ z ∈ p.support, D.bag z ⊆ C₁ ∨ D.bag z ⊆ C₂ := by
    intro z hz
    have hgt := hbag_gt z hz
    by_cases h1 : (D.bag z ∩ (C₁ \ C₂)).Nonempty
    · left
      have h2 := hnone z hgt h1
      intro v hv
      by_contra hvC₁
      have hv_un : v ∈ C₁ ∪ C₂ := by rw [hw.1.1]; exact D.sub_range z hv
      have hvC₂ : v ∈ C₂ := (Finset.mem_union.mp hv_un).resolve_left hvC₁
      have : v ∈ D.bag z ∩ (C₂ \ C₁) := Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hvC₂, hvC₁⟩⟩
      rw [h2] at this; exact Finset.notMem_empty v this
    · right
      rw [Finset.not_nonempty_iff_eq_empty] at h1
      intro v hv
      by_contra hvC₂
      have hv_un : v ∈ C₁ ∪ C₂ := by rw [hw.1.1]; exact D.sub_range z hv
      have hvC₁ : v ∈ C₁ := (Finset.mem_union.mp hv_un).resolve_right hvC₂
      have : v ∈ D.bag z ∩ (C₁ \ C₂) := Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hvC₁, hvC₂⟩⟩
      rw [h1] at this; exact Finset.notMem_empty v this
  -- Walk along `p` to find an edge `s(a, b) ∈ p.edges` with `D.bag a ⊆ C₁` and `D.bag b ⊆ C₂`.
  have hswitch : ∀ {x y : Fin D.k} (q : D.tree.Walk x y), y = t₂ →
      (∀ z ∈ q.support, D.bag z ⊆ C₁ ∨ D.bag z ⊆ C₂) →
      (D.bag x ∩ (C₁ \ C₂)).Nonempty →
      ∃ a b : Fin D.k, s(a, b) ∈ q.edges ∧ D.bag a ⊆ C₁ ∧ D.bag b ⊆ C₂ := by
    intro x y q
    induction q with
    | @nil u =>
      intro hy hq hx1
      rcases hq u (SimpleGraph.Walk.start_mem_support _) with h1 | h2
      · obtain ⟨v, hv⟩ := ht₂_m
        rw [← hy] at hv
        exact absurd (h1 (Finset.mem_inter.mp hv).1) (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2
      · obtain ⟨v, hv⟩ := hx1
        exact absurd (h2 (Finset.mem_inter.mp hv).1) (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2
    | @cons a b d hab q' ih =>
      intro hy hq ha1
      have ha_sub : D.bag a ⊆ C₁ := by
        rcases hq a (by simp) with h1 | h2
        · exact h1
        · obtain ⟨v, hv⟩ := ha1
          exact absurd (h2 (Finset.mem_inter.mp hv).1) (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2
      by_cases hb1 : (D.bag b ∩ (C₁ \ C₂)).Nonempty
      · obtain ⟨u, v, huv, h1, h2⟩ := ih hy (fun z hz => hq z (List.mem_cons_of_mem a hz)) hb1
        exact ⟨u, v, List.mem_cons_of_mem _ huv, h1, h2⟩
      · have hb_sub : D.bag b ⊆ C₂ := by
          rw [Finset.not_nonempty_iff_eq_empty] at hb1
          intro v hv
          by_contra hvC₂
          have hv_un : v ∈ C₁ ∪ C₂ := by rw [hw.1.1]; exact D.sub_range b hv
          have hvC₁ : v ∈ C₁ := (Finset.mem_union.mp hv_un).resolve_right hvC₂
          have : v ∈ D.bag b ∩ (C₁ \ C₂) := Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hvC₁, hvC₂⟩⟩
          rw [hb1] at this; exact Finset.notMem_empty v this
        exact ⟨a, b, by simp, ha_sub, hb_sub⟩
  obtain ⟨a, b, hab_e, haC₁, hbC₂⟩ := hswitch p rfl hsub_or ht₁_m
  have hsub_S : D.bag a ∩ D.bag b ⊆ S := fun v hv =>
    Finset.mem_inter.mpr ⟨haC₁ (Finset.mem_inter.mp hv).1, hbC₂ (Finset.mem_inter.mp hv).2⟩
  have hgt := hw.2.2.2.2 (D.bag a ∩ D.bag b) ⟨p, hp, a, b, hab_e, rfl⟩
  have := Finset.card_le_card hsub_S
  rw [hSc] at hgt
  omega

/-- One Bellenbaum–Diestel refinement step (Korhonen Lemma 15.31): given `D` with `adhsize < h`
that is not `h`-lean, construct `D''` with `adhsize < h` and strictly smaller potential `tdPot`. -/
private lemma AbsTD.refine_step {G : Graph} (hG : G.IsValid) {h : ℕ} (hh : 1 ≤ h)
    {D : AbsTD G} (hadh : D.AdhLt h) (hnot : ¬ D.IsAbsLean h) :
    ∃ D'' : AbsTD G, D''.AdhLt h ∧ tdPot h D'' < tdPot h D := by
  classical
  obtain ⟨C₁, C₂, t₁, t₂, hmin⟩ := exists_minNonLeanWit_of_not_isAbsLean hG hadh hnot
  have hmin_symm := hmin.symm
  set S := C₁ ∩ C₂
  have hS_lt : S.card < h := hmin.1.2.1
  -- Build the pre-refinement `D'` on `Fin (D.k + D.k + 1)` with root `r = 2 * D.k`.
  let k := D.k
  let root : Fin (k + k + 1) := ⟨k + k, by omega⟩
  let inL : Fin k → Fin (k + k + 1) := fun t => ⟨t.1, by omega⟩
  let inR : Fin k → Fin (k + k + 1) := fun t => ⟨k + t.1, by omega⟩
  let bag' : Fin (k + k + 1) → Finset ℕ := fun x =>
    if h1 : x.1 < k then halfBag D C₁ C₂ t₂ ⟨x.1, h1⟩
    else if h2 : x.1 < k + k then halfBag D C₂ C₁ t₁ ⟨x.1 - k, by omega⟩
    else S
  have hbag'_L : ∀ t : Fin k, bag' (inL t) = halfBag D C₁ C₂ t₂ t := fun t => by
    simp [bag', inL, t.2]
  have hbag'_R : ∀ t : Fin k, bag' (inR t) = halfBag D C₂ C₁ t₁ t := fun t => by
    simp [bag', inR, show ¬ k + t.1 < k by omega, show k + t.1 < k + k by omega]
  have hbag'_root : bag' root = S := by
    simp [bag', root]
  have hS_L : S ⊆ bag' (inL t₂) := by
    rw [hbag'_L]; exact sep_subset_halfBag_root D C₁ C₂ t₂
  have hS_R : S ⊆ bag' (inR t₁) := by
    rw [hbag'_R]
    simpa [S, Finset.inter_comm] using sep_subset_halfBag_root D C₂ C₁ t₁
  have hD'_sub : ∀ x, bag' x ⊆ Finset.range G.n := by
    intro x
    unfold bag'
    split_ifs with h1 h2
    · exact (halfBag_subset_C₁ D C₁ C₂ t₂ _).trans hmin.1.1.subset_range_left
    · exact (halfBag_subset_C₁ D C₂ C₁ t₁ _).trans hmin.1.1.subset_range_right
    · exact hmin.1.1.inter_subset_range
  have hD'_cover : ∀ v < G.n, ∃ x, v ∈ bag' x := by
    intro v hv
    obtain ⟨t, ht⟩ := D.cover v hv
    have hun : v ∈ C₁ ∪ C₂ := by rw [hmin.1.1.1]; exact Finset.mem_range.mpr hv
    rcases Finset.mem_union.mp hun with hv1 | hv2
    · exact ⟨inL t, by rw [hbag'_L]; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ht, hv1⟩)⟩
    · exact ⟨inR t, by rw [hbag'_R]; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ht, hv2⟩)⟩
  have hD'_edge : ∀ e ∈ G.edges, ∃ x, e.1 ∈ bag' x ∧ e.2 ∈ bag' x := by
    intro e he
    obtain ⟨t, h1, h2⟩ := D.edge_cover e he
    have hlt := hG e he
    have hu1 : e.1 ∈ C₁ ∪ C₂ := by rw [hmin.1.1.1]; exact Finset.mem_range.mpr hlt.1
    have hu2 : e.2 ∈ C₁ ∪ C₂ := by rw [hmin.1.1.1]; exact Finset.mem_range.mpr hlt.2
    -- Since `(C₁, C₂)` is a separation, both ends lie in `C₁` or both lie in `C₂`.
    have hsame : (e.1 ∈ C₁ ∧ e.2 ∈ C₁) ∨ (e.1 ∈ C₂ ∧ e.2 ∈ C₂) := by
      by_cases h11 : e.1 ∈ C₁ <;> by_cases h21 : e.2 ∈ C₁
      · exact Or.inl ⟨h11, h21⟩
      · have h22 : e.2 ∈ C₂ := (Finset.mem_union.mp hu2).resolve_left h21
        by_cases h12 : e.1 ∈ C₂
        · exact Or.inr ⟨h12, h22⟩
        · exfalso
          have hne : e.1 ≠ e.2 := fun h => h21 (h ▸ h11)
          exact hmin.1.1.2 e.1 (Finset.mem_sdiff.mpr ⟨h11, h12⟩)
            e.2 (Finset.mem_sdiff.mpr ⟨h22, h21⟩) ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
      · have h12 : e.1 ∈ C₂ := (Finset.mem_union.mp hu1).resolve_left h11
        by_cases h22 : e.2 ∈ C₂
        · exact Or.inr ⟨h12, h22⟩
        · exfalso
          have hne : e.2 ≠ e.1 := fun h => h11 (h ▸ h21)
          exact hmin.1.1.2 e.2 (Finset.mem_sdiff.mpr ⟨h21, h22⟩)
            e.1 (Finset.mem_sdiff.mpr ⟨h12, h11⟩) ⟨hne, e, he, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨(Finset.mem_union.mp hu1).resolve_left h11,
          (Finset.mem_union.mp hu2).resolve_left h21⟩
    rcases hsame with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · refine ⟨inL t, ?_, ?_⟩
      · rw [hbag'_L]; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, he1⟩)
      · rw [hbag'_L]; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h2, he2⟩)
    · refine ⟨inR t, ?_, ?_⟩
      · rw [hbag'_R]; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, he1⟩)
      · rw [hbag'_R]; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h2, he2⟩)
  -- Connectedness of occurrence subtrees in `D'`.
  let T' := joinTwoTree D.tree t₂ t₁
  have hD'_conn : ∀ v < G.n, (T'.induce {x : Fin (k + k + 1) | v ∈ bag' x}).Connected := by
    intro v hv
    have hun : v ∈ C₁ ∪ C₂ := by rw [hmin.1.1.1]; exact Finset.mem_range.mpr hv
    let mapL : ∀ (hv1 : v ∈ C₁),
        (D.tree.induce {t : Fin k | v ∈ halfBag D C₁ C₂ t₂ t}) →g
        (T'.induce {x : Fin (k + k + 1) | v ∈ bag' x}) := fun _ =>
      ⟨fun a => ⟨inL a.1, by show v ∈ bag' (inL a.1); rw [hbag'_L]; exact a.2⟩,
        fun {a b} hab => Or.inl ⟨a.1.2, b.1.2, hab⟩⟩
    let mapR : ∀ (hv2 : v ∈ C₂),
        (D.tree.induce {t : Fin k | v ∈ halfBag D C₂ C₁ t₁ t}) →g
        (T'.induce {x : Fin (k + k + 1) | v ∈ bag' x}) := fun _ =>
      ⟨fun a => ⟨inR a.1, by show v ∈ bag' (inR a.1); rw [hbag'_R]; exact a.2⟩,
        fun {a b} hab => Or.inr (Or.inl ⟨⟨by dsimp [inR]; omega, by have := a.1.2; dsimp [inR]; omega⟩,
          ⟨by dsimp [inR]; omega, by have := b.1.2; dsimp [inR]; omega⟩,
          by
            have ha_eq : (⟨k + a.1.1 - k, (Nat.add_sub_cancel_left k a.1.1).symm ▸ a.1.2⟩ : Fin k) = a.1 :=
              Fin.ext (Nat.add_sub_cancel_left k a.1.1)
            have hb_eq : (⟨k + b.1.1 - k, (Nat.add_sub_cancel_left k b.1.1).symm ▸ b.1.2⟩ : Fin k) = b.1 :=
              Fin.ext (Nat.add_sub_cancel_left k b.1.1)
            show D.tree.Adj ⟨k + a.1.1 - k, (Nat.add_sub_cancel_left k a.1.1).symm ▸ a.1.2⟩
              ⟨k + b.1.1 - k, (Nat.add_sub_cancel_left k b.1.1).symm ▸ b.1.2⟩
            rw [ha_eq, hb_eq]; exact hab⟩)⟩
    by_cases hvS : v ∈ S
    · have hv1 : v ∈ C₁ := (Finset.mem_inter.mp hvS).1
      have hv2 : v ∈ C₂ := (Finset.mem_inter.mp hvS).2
      have hcL := halfBag_conn D hmin.1.1 t₂ hv1
      have hcR := halfBag_conn D hmin.1.1.symm t₁ hv2
      have hroot_v : v ∈ bag' root := by rw [hbag'_root]; exact hvS
      have hto : ∀ a : {x : Fin (k + k + 1) // v ∈ bag' x},
          (T'.induce {x : Fin (k + k + 1) | v ∈ bag' x}).Reachable a ⟨root, hroot_v⟩ := by
        intro a
        by_cases h1 : a.1.1 < k
        · have haL : v ∈ halfBag D C₁ C₂ t₂ ⟨a.1.1, h1⟩ := by
            have := a.2; simp only [bag', h1, ↓reduceDIte] at this; exact this
          obtain ⟨w⟩ := hcL ⟨⟨a.1.1, h1⟩, haL⟩ ⟨t₂, sep_subset_halfBag_root D C₁ C₂ t₂ hvS⟩
          have hw := (w.map (mapL hv1)).reachable
          have heq_a : (mapL hv1) ⟨⟨a.1.1, h1⟩, haL⟩ = a := Subtype.ext (Fin.ext rfl)
          rw [heq_a] at hw
          have hstep : (T'.induce {x : Fin (k + k + 1) | v ∈ bag' x}).Adj
              ((mapL hv1) ⟨t₂, sep_subset_halfBag_root D C₁ C₂ t₂ hvS⟩) ⟨root, hroot_v⟩ :=
            Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
          exact hw.trans hstep.reachable
        · by_cases h2 : a.1.1 < k + k
          · have haR : v ∈ halfBag D C₂ C₁ t₁ ⟨a.1.1 - k, by omega⟩ := by
              have := a.2; simp only [bag', h1, h2, ↓reduceDIte] at this; exact this
            have hvS' : v ∈ C₂ ∩ C₁ := Finset.mem_inter.mpr ⟨hv2, hv1⟩
            obtain ⟨w⟩ := hcR ⟨⟨a.1.1 - k, by omega⟩, haR⟩
              ⟨t₁, sep_subset_halfBag_root D C₂ C₁ t₁ hvS'⟩
            have hw := (w.map (mapR hv2)).reachable
            have heq_a : (mapR hv2) ⟨⟨a.1.1 - k, by omega⟩, haR⟩ = a :=
              Subtype.ext (Fin.ext (show k + (a.1.1 - k) = a.1.1 by omega))
            rw [heq_a] at hw
            have hstep : (T'.induce {x : Fin (k + k + 1) | v ∈ bag' x}).Adj
                ((mapR hv2) ⟨t₁, sep_subset_halfBag_root D C₂ C₁ t₁ hvS'⟩) ⟨root, hroot_v⟩ :=
              Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
            exact hw.trans hstep.reachable
          · have heq : a = ⟨root, hroot_v⟩ := Subtype.ext (Fin.ext (by dsimp [root]; omega))
            rw [heq]
      exact { preconnected := fun a b => (hto a).trans (hto b).symm, nonempty := ⟨⟨root, hroot_v⟩⟩ }
    · rcases Finset.mem_union.mp hun with hv1 | hv2
      · have hv2_not : v ∉ C₂ := fun h => hvS (Finset.mem_inter.mpr ⟨hv1, h⟩)
        have hcL := halfBag_conn D hmin.1.1 t₂ hv1
        have honlyL : ∀ a : {x : Fin (k + k + 1) // v ∈ bag' x}, a.1.1 < k := fun a => by
          by_contra h1
          have ha := a.2; simp only [bag', h1, ↓reduceDIte] at ha
          split_ifs at ha with h2
          · exact hv2_not (halfBag_subset_C₁ D C₂ C₁ t₁ _ ha)
          · exact hvS ha
        refine { preconnected := fun a b => ?_, nonempty := ?_ }
        · have haL : v ∈ halfBag D C₁ C₂ t₂ ⟨a.1.1, honlyL a⟩ := by
            have hmem : v ∈ bag' a.1 := a.2
            dsimp only [bag'] at hmem; rwa [dif_pos (honlyL a)] at hmem
          have hbL : v ∈ halfBag D C₁ C₂ t₂ ⟨b.1.1, honlyL b⟩ := by
            have hmem : v ∈ bag' b.1 := b.2
            dsimp only [bag'] at hmem; rwa [dif_pos (honlyL b)] at hmem
          obtain ⟨w⟩ := hcL ⟨⟨a.1.1, honlyL a⟩, haL⟩ ⟨⟨b.1.1, honlyL b⟩, hbL⟩
          have hw := (w.map (mapL hv1)).reachable
          have heq_a : (mapL hv1) ⟨⟨a.1.1, honlyL a⟩, haL⟩ = a := Subtype.ext (Fin.ext rfl)
          have heq_b : (mapL hv1) ⟨⟨b.1.1, honlyL b⟩, hbL⟩ = b := Subtype.ext (Fin.ext rfl)
          rwa [heq_a, heq_b] at hw
        · obtain ⟨x₀⟩ := hcL.nonempty
          exact ⟨(mapL hv1) x₀⟩
      · have hv1_not : v ∉ C₁ := fun h => hvS (Finset.mem_inter.mpr ⟨h, hv2⟩)
        have hcR := halfBag_conn D hmin.1.1.symm t₁ hv2
        have honlyR : ∀ a : {x : Fin (k + k + 1) // v ∈ bag' x}, ¬ a.1.1 < k ∧ a.1.1 < k + k := fun a => by
          have ha := a.2
          by_cases h1 : a.1.1 < k
          · simp only [bag', h1, ↓reduceDIte] at ha
            exact absurd (halfBag_subset_C₁ D C₁ C₂ t₂ _ ha) hv1_not
          · simp only [bag', h1, ↓reduceDIte] at ha
            by_cases h2 : a.1.1 < k + k
            · exact ⟨h1, h2⟩
            · simp only [h2, ↓reduceDIte] at ha; exact absurd ha hvS
        refine { preconnected := fun a b => ?_, nonempty := ?_ }
        · have haR : v ∈ halfBag D C₂ C₁ t₁ ⟨a.1.1 - k, by have := honlyR a; omega⟩ := by
            have hmem : v ∈ bag' a.1 := a.2; have h := honlyR a; dsimp only [bag'] at hmem
            rwa [dif_neg h.1, dif_pos h.2] at hmem
          have hbR : v ∈ halfBag D C₂ C₁ t₁ ⟨b.1.1 - k, by have := honlyR b; omega⟩ := by
            have hmem : v ∈ bag' b.1 := b.2; have h := honlyR b; dsimp only [bag'] at hmem
            rwa [dif_neg h.1, dif_pos h.2] at hmem
          obtain ⟨w⟩ := hcR ⟨⟨a.1.1 - k, by have := honlyR a; omega⟩, haR⟩
            ⟨⟨b.1.1 - k, by have := honlyR b; omega⟩, hbR⟩
          have hw := (w.map (mapR hv2)).reachable
          have heq_a : (mapR hv2) ⟨⟨a.1.1 - k, by have := honlyR a; omega⟩, haR⟩ = a :=
            Subtype.ext (Fin.ext (show k + (a.1.1 - k) = a.1.1 by have := honlyR a; omega))
          have heq_b : (mapR hv2) ⟨⟨b.1.1 - k, by have := honlyR b; omega⟩, hbR⟩ = b :=
            Subtype.ext (Fin.ext (show k + (b.1.1 - k) = b.1.1 by have := honlyR b; omega))
          rwa [heq_a, heq_b] at hw
        · obtain ⟨x₀⟩ := hcR.nonempty
          exact ⟨(mapR hv2) x₀⟩
  let D' : AbsTD G :=
    { k := k + k + 1
      tree := T'
      bag := bag'
      isTree := isTree_joinTwoTree D.isTree t₂ t₁
      sub_range := hD'_sub
      cover := hD'_cover
      edge_cover := hD'_edge
      conn := hD'_conn }
  have hadh' : D'.AdhLt h := by
    intro a b hab
    rcases hab with ⟨ha, hb, h1⟩ | ⟨ha, hb, h2⟩ | ⟨ha, _⟩ | ⟨hb, _⟩
    · have ha' : bag' a = halfBag D C₁ C₂ t₂ ⟨a.1, ha⟩ := by dsimp only [bag']; rw [dif_pos ha]
      have hb' : bag' b = halfBag D C₁ C₂ t₂ ⟨b.1, hb⟩ := by dsimp only [bag']; rw [dif_pos hb]
      change (bag' a ∩ bag' b).card < h
      rw [ha', hb']
      exact lt_of_le_of_lt (halfBag_adhesion_le hG hmin h1) (hadh _ _ h1)
    · have ha' : bag' a = halfBag D C₂ C₁ t₁ ⟨a.1 - k, by omega⟩ := by
        dsimp only [bag']; rw [dif_neg (by omega), dif_pos ha.2]
      have hb' : bag' b = halfBag D C₂ C₁ t₁ ⟨b.1 - k, by omega⟩ := by
        dsimp only [bag']; rw [dif_neg (by omega), dif_pos hb.2]
      change (bag' a ∩ bag' b).card < h
      rw [ha', hb']
      exact lt_of_le_of_lt (halfBag_adhesion_le hG hmin_symm h2) (hadh _ _ h2)
    · have ha' : bag' a = S := by dsimp only [bag']; rw [dif_neg (by omega), dif_neg (by omega)]
      change (bag' a ∩ bag' b).card < h
      rw [ha']
      exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) hS_lt
    · have hb' : bag' b = S := by dsimp only [bag']; rw [dif_neg (by omega), dif_neg (by omega)]
      change (bag' a ∩ bag' b).card < h
      rw [hb']
      exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) hS_lt
  -- Simplify `D'` at `root` to obtain `D''`.
  obtain ⟨D'', r'', φ, hadh'', hφ_inj, hφ_r, hφ_bag, hno_sub⟩ := D'.simplify_at_root hadh' root
  refine ⟨D'', hadh'', ?_⟩
  -- Potential analysis (Korhonen Lemma 15.31):
  -- Every `t ≠ r''` maps injectively to a node `φ t ≠ root` of `D'` with `¬ D'.bag (φ t) ⊆ S`.
  let keptL : Finset (Fin k) := Finset.univ.filter fun t => ¬ halfBag D C₁ C₂ t₂ t ⊆ S
  let keptR : Finset (Fin k) := Finset.univ.filter fun t => ¬ halfBag D C₂ C₁ t₁ t ⊆ S
  have hpot_le : tdPot h D'' ≤
      bagPot h S + ∑ t ∈ keptL, bagPot h (halfBag D C₁ C₂ t₂ t) +
      ∑ t ∈ keptR, bagPot h (halfBag D C₂ C₁ t₁ t) := by
    unfold tdPot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r''), hφ_bag r'', hφ_r]
    change bagPot h (bag' root) + _ ≤ _
    rw [hbag'_root, add_assoc]
    apply Nat.add_le_add_left
    -- Split `Finset.univ.erase r''` into those with `(φ t).1 < k` and those with `k ≤ (φ t).1 < 2k`.
    let partL := (Finset.univ.erase r'').filter fun t => (φ t).1 < k
    let partR := (Finset.univ.erase r'').filter fun t => ¬ (φ t).1 < k
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase r'') (fun t => (φ t).1 < k)]
    apply Nat.add_le_add
    · -- `partL` injects into `keptL` via `t ↦ ⟨(φ t).1, _⟩`.
      have h1 : ∑ t ∈ partL, bagPot h (D''.bag t) ≤
          ∑ u ∈ keptL, bagPot h (halfBag D C₁ C₂ t₂ u) := by
        let g : Fin D''.k → Fin k := fun t =>
          if hlt : (φ t).1 < k then ⟨(φ t).1, hlt⟩ else t₁
        have hg_mem : ∀ t ∈ partL, g t ∈ keptL := by
          intro t ht
          have ht_er := (Finset.mem_filter.mp ht).1
          have ht_lt := (Finset.mem_filter.mp ht).2
          have htr : t ≠ r'' := (Finset.mem_erase.mp ht_er).1
          simp only [g, ht_lt, ↓reduceDIte, keptL, Finset.mem_filter, Finset.mem_univ, true_and]
          have hno := hno_sub t htr
          rw [hφ_bag t] at hno
          change ¬ bag' (φ t) ⊆ bag' root at hno
          rw [hbag'_root] at hno
          simpa [bag', ht_lt] using hno
        have hg_inj : Set.InjOn g (partL : Set (Fin D''.k)) := by
          intro a ha b hb heq
          have ha_lt := (Finset.mem_filter.mp ha).2
          have hb_lt := (Finset.mem_filter.mp hb).2
          simp only [g, ha_lt, hb_lt, ↓reduceDIte] at heq
          exact hφ_inj (Fin.ext (congrArg (fun x : Fin k => x.1) heq))
        calc ∑ t ∈ partL, bagPot h (D''.bag t)
            = ∑ t ∈ partL, bagPot h (halfBag D C₁ C₂ t₂ (g t)) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have ht_lt := (Finset.mem_filter.mp ht).2
              rw [hφ_bag t]
              change bagPot h (bag' (φ t)) = _
              dsimp only [bag', g]; rw [dif_pos ht_lt, dif_pos ht_lt]
          _ = ∑ u ∈ partL.image g, bagPot h (halfBag D C₁ C₂ t₂ u) :=
              (Finset.sum_image (f := fun u => bagPot h (halfBag D C₁ C₂ t₂ u)) hg_inj).symm
          _ ≤ ∑ u ∈ keptL, bagPot h (halfBag D C₁ C₂ t₂ u) :=
              Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hg_mem)
      exact h1
    · -- `partR` injects into `keptR` via `t ↦ ⟨(φ t).1 - k, _⟩`.
      have h2 : ∑ t ∈ partR, bagPot h (D''.bag t) ≤
          ∑ u ∈ keptR, bagPot h (halfBag D C₂ C₁ t₁ u) := by
        let g : Fin D''.k → Fin k := fun t =>
          if hlt : ¬ (φ t).1 < k ∧ (φ t).1 < k + k then ⟨(φ t).1 - k, by omega⟩ else t₁
        have hpartR_lt : ∀ t ∈ partR, ¬ (φ t).1 < k ∧ (φ t).1 < k + k := by
          intro t ht
          have htr : t ≠ r'' := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).1
          have hge : ¬ (φ t).1 < k := (Finset.mem_filter.mp ht).2
          have hne_root : φ t ≠ root := fun h => htr (hφ_inj (h.trans hφ_r.symm))
          have hlt2 : (φ t).1 < k + k := by
            have hlt_D' : (φ t).1 < k + k + 1 := (φ t).2
            have : (φ t).1 ≠ k + k := fun h => hne_root (Fin.ext h)
            omega
          exact ⟨hge, hlt2⟩
        have hg_mem : ∀ t ∈ partR, g t ∈ keptR := by
          intro t ht
          have htr : t ≠ r'' := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).1
          have hr := hpartR_lt t ht
          simp only [g, dif_pos hr, keptR, Finset.mem_filter, Finset.mem_univ, true_and]
          have hno := hno_sub t htr
          rw [hφ_bag t] at hno
          change ¬ bag' (φ t) ⊆ bag' root at hno
          rw [hbag'_root] at hno
          dsimp only [bag'] at hno
          rwa [dif_neg hr.1, dif_pos hr.2] at hno
        have hg_inj : Set.InjOn g (partR : Set (Fin D''.k)) := by
          intro a ha b hb heq
          have hra := hpartR_lt a ha
          have hrb := hpartR_lt b hb
          dsimp only [g] at heq
          rw [dif_pos hra, dif_pos hrb] at heq
          have hv := congrArg (fun x : Fin k => x.1) heq
          exact hφ_inj (Fin.ext (by dsimp at hv; omega))
        calc ∑ t ∈ partR, bagPot h (D''.bag t)
            = ∑ t ∈ partR, bagPot h (halfBag D C₂ C₁ t₁ (g t)) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have hr := hpartR_lt t ht
              rw [hφ_bag t]
              change bagPot h (bag' (φ t)) = _
              dsimp only [bag', g]; rw [dif_neg hr.1, dif_pos hr.2, dif_pos hr]
          _ = ∑ u ∈ partR.image g, bagPot h (halfBag D C₂ C₁ t₁ u) :=
              (Finset.sum_image (f := fun u => bagPot h (halfBag D C₂ C₁ t₁ u)) hg_inj).symm
          _ ≤ ∑ u ∈ keptR, bagPot h (halfBag D C₂ C₁ t₁ u) :=
              Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hg_mem)
      exact h2
  -- Node-by-node comparison of `keptL` and `keptR` against `tdPot h D`.
  let splitNodes : Finset (Fin k) :=
    Finset.univ.filter fun t => (D.bag t ∩ (C₁ \ C₂)).Nonempty ∧ (D.bag t ∩ (C₂ \ C₁)).Nonempty
  have hcontrib : ∀ t : Fin k,
      (if t ∈ keptL then bagPot h (halfBag D C₁ C₂ t₂ t) else 0) +
      (if t ∈ keptR then bagPot h (halfBag D C₂ C₁ t₁ t) else 0) ≤
        if t ∈ splitNodes then bagPot h (halfBag D C₁ C₂ t₂ t) + bagPot h (halfBag D C₂ C₁ t₁ t)
        else bagPot h (D.bag t) := by
    intro t
    by_cases hsp : t ∈ splitNodes
    · simp only [hsp, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hsp, ↓reduceIte]
      -- Not split: either `D.bag t ⊆ C₁` or `D.bag t ⊆ C₂`.
      have hsub12 : D.bag t ⊆ C₁ ∨ D.bag t ⊆ C₂ := by
        simp only [splitNodes, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          Finset.not_nonempty_iff_eq_empty] at hsp
        rcases hsp with h1 | h2
        · right
          intro v hv
          by_contra hv2
          have hv_un : v ∈ C₁ ∪ C₂ := by rw [hmin.1.1.1]; exact D.sub_range t hv
          have hv1 : v ∈ C₁ := (Finset.mem_union.mp hv_un).resolve_right hv2
          have : v ∈ D.bag t ∩ (C₁ \ C₂) := Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hv1, hv2⟩⟩
          rw [h1] at this; exact Finset.notMem_empty v this
        · left
          intro v hv
          by_contra hv1
          have hv_un : v ∈ C₁ ∪ C₂ := by rw [hmin.1.1.1]; exact D.sub_range t hv
          have hv2 : v ∈ C₂ := (Finset.mem_union.mp hv_un).resolve_left hv1
          have : v ∈ D.bag t ∩ (C₂ \ C₁) := Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hv2, hv1⟩⟩
          rw [h2] at this; exact Finset.notMem_empty v this
      rcases hsub12 with hsub1 | hsub2
      · -- `D.bag t ⊆ C₁`, so `halfBag R ⊆ S` (hence `t ∉ keptR`), and `|halfBag L| ≤ |D.bag t|`.
        have hnotR : t ∉ keptR := by
          simp only [keptR, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          intro v hv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · exact Finset.mem_inter.mpr ⟨hsub1 (Finset.mem_inter.mp hv1).1, (Finset.mem_inter.mp hv1).2⟩
          · have := (Finset.mem_filter.mp hv2).1
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp this).2, (Finset.mem_inter.mp this).1⟩
        simp only [hnotR, ↓reduceIte, add_zero]
        split_ifs
        · have hle := (halfBag_card_le hG hmin t).1
          unfold bagPot
          split_ifs with ha hb
          · exact Nat.mul_le_mul_left _ (by omega)
          · omega
          · have : 4 ^ (halfBag D C₁ C₂ t₂ t).card ≤ 4 ^ (4 * h) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have : 4 ^ (4 * h) ≤ 4 ^ (4 * h) * ((D.bag t).card - 3 * h) := by
              calc 4 ^ (4 * h) = 4 ^ (4 * h) * 1 := (Nat.mul_one _).symm
                _ ≤ 4 ^ (4 * h) * ((D.bag t).card - 3 * h) := Nat.mul_le_mul_left _ (by omega)
            omega
          · exact Nat.pow_le_pow_right (by omega) hle
        · exact Nat.zero_le _
      · -- Symmetric: `D.bag t ⊆ C₂`, so `t ∉ keptL`, and `|halfBag R| ≤ |D.bag t|`.
        have hnotL : t ∉ keptL := by
          simp only [keptL, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          intro v hv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv1).2, hsub2 (Finset.mem_inter.mp hv1).1⟩
          · exact (Finset.mem_filter.mp hv2).1
        simp only [hnotL, ↓reduceIte, zero_add]
        split_ifs
        · have hle := (halfBag_card_le hG hmin_symm t).1
          unfold bagPot
          split_ifs with ha hb
          · exact Nat.mul_le_mul_left _ (by omega)
          · omega
          · have : 4 ^ (halfBag D C₂ C₁ t₁ t).card ≤ 4 ^ (4 * h) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have : 4 ^ (4 * h) ≤ 4 ^ (4 * h) * ((D.bag t).card - 3 * h) := by
              calc 4 ^ (4 * h) = 4 ^ (4 * h) * 1 := (Nat.mul_one _).symm
                _ ≤ 4 ^ (4 * h) * ((D.bag t).card - 3 * h) := Nat.mul_le_mul_left _ (by omega)
            omega
          · exact Nat.pow_le_pow_right (by omega) hle
        · exact Nat.zero_le _
  -- At every split node `t ∈ splitNodes`, apply `bagPot_split_drop`!
  have hsplit_drop : ∀ t ∈ splitNodes,
      2 * (bagPot h (halfBag D C₁ C₂ t₂ t) + bagPot h (halfBag D C₂ C₁ t₁ t)) +
        4 ^ (min (D.bag t).card h) ≤ 2 * bagPot h (D.bag t) := by
    intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    have hlt1 : (halfBag D C₁ C₂ t₂ t).card < (D.bag t).card := by
      obtain ⟨hle, heq⟩ := halfBag_card_le hG hmin t
      rcases lt_or_eq_of_le hle with hlt | he
      · exact hlt
      · exfalso
        obtain ⟨v, hv⟩ := ht'.2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2
          ((heq he).2 (Finset.mem_inter.mp hv).1)
    have hlt2 : (halfBag D C₂ C₁ t₁ t).card < (D.bag t).card := by
      obtain ⟨hle, heq⟩ := halfBag_card_le hG hmin_symm t
      rcases lt_or_eq_of_le hle with hlt | he
      · exact hlt
      · exfalso
        obtain ⟨v, hv⟩ := ht'.1
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2
          ((heq he).2 (Finset.mem_inter.mp hv).1)
    have hun : halfBag D C₁ C₂ t₂ t ∪ halfBag D C₂ C₁ t₁ t ⊆ D.bag t ∪ S := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · rcases Finset.mem_union.mp h1 with h1a | h1b
        · exact Finset.mem_union_left S (Finset.mem_inter.mp h1a).1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp h1b).1
      · rcases Finset.mem_union.mp h2 with h2a | h2b
        · exact Finset.mem_union_left S (Finset.mem_inter.mp h2a).1
        · have := (Finset.mem_filter.mp h2b).1
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp this).2, (Finset.mem_inter.mp this).1⟩)
    have hint : halfBag D C₁ C₂ t₂ t ∩ halfBag D C₂ C₁ t₁ t ⊆ S := fun v hv =>
      Finset.mem_inter.mpr
        ⟨halfBag_subset_C₁ D C₁ C₂ t₂ t (Finset.mem_inter.mp hv).1,
         halfBag_subset_C₁ D C₂ C₁ t₁ t (Finset.mem_inter.mp hv).2⟩
    exact bagPot_split_drop hh hlt1 hlt2 hun hint hS_lt
  -- Pick the witness split node `t*` with `S.card < (D.bag t*).card`.
  obtain ⟨t_star, ht_gt, ht_m1, ht_m2⟩ := exists_split_node hmin.1
  have ht_star_mem : t_star ∈ splitNodes :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ t_star, ht_m1, ht_m2⟩
  -- Sum over all `t : Fin k` to get `2 * tdPot h D'' + 2 ≤ 2 * tdPot h D`.
  have hsum_kept :
      ∑ t ∈ keptL, bagPot h (halfBag D C₁ C₂ t₂ t) +
      ∑ t ∈ keptR, bagPot h (halfBag D C₂ C₁ t₁ t) =
      ∑ t : Fin k,
        ((if t ∈ keptL then bagPot h (halfBag D C₁ C₂ t₂ t) else 0) +
         (if t ∈ keptR then bagPot h (halfBag D C₂ C₁ t₁ t) else 0)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter]
  have h2sum :
      2 * (∑ t ∈ keptL, bagPot h (halfBag D C₁ C₂ t₂ t) +
           ∑ t ∈ keptR, bagPot h (halfBag D C₂ C₁ t₁ t)) +
        4 ^ (min (D.bag t_star).card h) ≤
      2 * tdPot h D := by
    rw [hsum_kept]
    unfold tdPot
    rw [Finset.mul_sum, Finset.mul_sum]
    have hpt : ∀ t : Fin k,
        2 * ((if t ∈ keptL then bagPot h (halfBag D C₁ C₂ t₂ t) else 0) +
             (if t ∈ keptR then bagPot h (halfBag D C₂ C₁ t₁ t) else 0)) +
          (if t = t_star then 4 ^ (min (D.bag t_star).card h) else 0) ≤
        2 * bagPot h (D.bag t) := by
      intro t
      have hc := hcontrib t
      by_cases hteq : t = t_star
      · subst hteq
        simp only [ht_star_mem, ↓reduceIte] at hc ⊢
        have hd := hsplit_drop t ht_star_mem
        omega
      · simp only [hteq, ↓reduceIte, add_zero]
        by_cases hsp : t ∈ splitNodes
        · simp only [hsp, ↓reduceIte] at hc
          have hd := hsplit_drop t hsp
          exact (Nat.mul_le_mul_left 2 hc).trans (le_trans (Nat.le_add_right _ _) hd)
        · simp only [hsp, ↓reduceIte] at hc
          omega
    have htot := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ t_star] at htot
    simpa using htot
  have hbagPot_S : bagPot h S = 4 ^ S.card := by
    unfold bagPot; rw [if_neg (by omega)]
  have hSc : (C₁ ∩ C₂).card = S.card := rfl
  have h4_big : 4 * 4 ^ S.card ≤ 4 ^ (min (D.bag t_star).card h) := by
    have hle : S.card + 1 ≤ min (D.bag t_star).card h := by rw [hSc] at ht_gt; omega
    calc 4 * 4 ^ S.card = 4 ^ (S.card + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 4 ^ (min (D.bag t_star).card h) := Nat.pow_le_pow_right (by omega) hle
  have h4S_pos : 1 ≤ 4 ^ S.card := Nat.one_le_pow _ _ (by omega)
  omega

/-! ## Existence of `h`-lean tree decompositions (`exists_isLean`) -/

/-- Every valid finite graph `G` admits an `h`-lean tree decomposition for every `h ≥ 1`
(Thomas 1990; Bellenbaum–Diestel 2002; Carmesin–Diestel–Hamann–Hundertmark 2014; Korhonen
arXiv:2411.02658v1, Section 15.4). -/
theorem exists_isLean {G : Graph} (hG : G.IsValid) {h : ℕ} (hh : 1 ≤ h) :
    ∃ D : TreeDecomp, D.IsLean G h := by
  -- Handle `G.n = 0` directly with the unique single empty bag.
  by_cases h0 : G.n = 0
  · refine ⟨⟨[[]], []⟩, ?_⟩
    have hbag0 : ∀ t : Fin (TreeDecomp.mk [[]] []).k, (TreeDecomp.mk [[]] []).bag t = ∅ := by
      intro t
      have ht : t.1 = 0 := by have := t.2; simp [TreeDecomp.k] at this; omega
      simp [TreeDecomp.bag, ht]
    have hT : (TreeDecomp.mk [[]] []).tree.IsTree := by
      have : Nonempty (Fin (TreeDecomp.mk [[]] []).k) := ⟨⟨0, by simp [TreeDecomp.k]⟩⟩
      have : Subsingleton (Fin (TreeDecomp.mk [[]] []).k) := ⟨fun a b => by
        have ha := a.2; have hb := b.2; simp [TreeDecomp.k] at ha hb; ext; omega⟩
      exact SimpleGraph.IsTree.of_subsingleton
    refine ⟨⟨by simp, by simp, hT, fun _ => rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro t v hv; rw [hbag0 t] at hv; exact absurd hv (Finset.notMem_empty v)
    · intro v hv; omega
    · intro e he; have := (hG e he).1; omega
    · intro v hv; omega
    · intro s t hst; simp [TreeDecomp.tree] at hst
    · intro t₁ t₂ X₁ X₂ h₁ h₂ S _ hlt
      rw [hbag0 t₁, Finset.subset_empty] at h₁
      subst h₁; simp at hlt
  -- For `G.n > 0`, start from the single-bag `AbsTD` and induct on `tdPot h D`.
  · suffices hex : ∀ m : ℕ, ∀ D : AbsTD G, tdPot h D = m → D.AdhLt h →
        ∃ D' : AbsTD G, D'.IsAbsLean h by
      let D₀ : AbsTD G :=
        { k := 1
          tree := ⊥
          bag := fun _ => Finset.range G.n
          isTree := SimpleGraph.IsTree.of_subsingleton
          sub_range := fun _ => Finset.Subset.refl _
          cover := fun v hv => ⟨0, Finset.mem_range.mpr hv⟩
          edge_cover := fun e he => ⟨0, Finset.mem_range.mpr (hG e he).1,
            Finset.mem_range.mpr (hG e he).2⟩
          conn := fun v hv =>
            { preconnected := fun a b => by
                have : a = b := Subtype.ext (Subsingleton.elim a.1 b.1); rw [this]
              nonempty := ⟨⟨0, Finset.mem_range.mpr hv⟩⟩ } }
      obtain ⟨D', hD'⟩ := hex (tdPot h D₀) D₀ rfl (fun _ _ h => h.elim)
      exact ⟨D'.toTreeDecomp, D'.toTreeDecomp_isLean (fun h => absurd h h0) hD'⟩
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro D hm hadh
      by_cases hl : D.IsAbsLean h
      · exact ⟨D, hl⟩
      · obtain ⟨D'', hadh'', hlt⟩ := D.refine_step hG hh hadh hl
        exact ih (tdPot h D'') (hm ▸ hlt) D'' rfl hadh''

end MinorDecomp
