module

public import MinorDecomp.Lean.SBDStore
import MinorDecomp.Wram.FastArithHook

/-!
# Pure tree and superbranch-decomposition preservation theorems (Korhonen, Section 8)

This file proves the pure graph-theoretic and superbranch-decomposition preservation lemmas used by
the Word-RAM algorithms of Section 8 (Lemmas 8.1–8.6):

* **Contraction (`IsContractedGraph`)**: contracting an edge `u ~ v` of a finite tree `T` into `w`
  preserves `IsTree` (`isTree_of_contract`), preserves `treeBranch` across every surviving edge
  (`mem_treeBranch_iff`), and implies `SuperbranchDecomp.IsContractedOf` when leaf labels match.
* **Splitting (`IsSplitGraph`)**: splitting an internal node `t` along a partition `(C, C̄)`
  (`|C| ≥ 2`, `|C̄| ≥ 2`) into adjacent nodes `tC ~ tR` preserves `IsTree` (`isTree_of_split`),
  preserves `treeBranch` on all old edges, and characterizes `treeBranch` across the new edge
  `tC ~ tR` (`mem_treeBranch_new_edge`) so that `adh(tC, tR) = bd_{torso(t)}(C)` follows from
  `SuperbranchDecomp.bd_torso`.
-/

@[expose] public section

namespace MinorDecomp

open SimpleGraph

/-! ## Generic `treeBranch` walk-avoidance characterization -/

/-- In a tree `T` with edge `x ~ y`, if a walk from `y` to `z` never traverses `s(x, y)`,
then `z ∈ treeBranch T x y`. -/
lemma mem_treeBranch_of_walk_avoid {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (hxy : T.Adj x y) :
    ∀ {a b : V} (p : T.Walk a b), a ∈ treeBranch T x y →
      (∀ e ∈ p.edges, e ≠ s(x, y)) → b ∈ treeBranch T x y := by
  intro a b p
  induction p with
  | nil => intro ha _; exact ha
  | @cons a c b hac rest ih =>
    intro ha havoid
    have hc : c ∈ treeBranch T x y := by
      by_contra hnc
      have ⟨h1, h2⟩ := treeBranch_adj_eq hT hxy ha hnc hac
      have hne : s(a, c) ≠ s(x, y) := havoid _ (by simp)
      rw [h1, h2, Sym2.eq_swap] at hne
      exact hne rfl
    exact ih hc (fun e he => havoid e (List.mem_cons_of_mem _ he))

/-- In a tree `T` with edge `x ~ y`, every `z ∈ treeBranch T x y` has a walk from `y` to `z`
that never traverses `s(x, y)`. -/
lemma exists_walk_avoid_of_mem_treeBranch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y z : V} (hxy : T.Adj x y) (hz : z ∈ treeBranch T x y) :
    ∃ p : T.Walk y z, ∀ e ∈ p.edges, e ≠ s(x, y) := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path y z
  refine ⟨p, fun e he heq => ?_⟩
  have hx_mem : x ∈ p.support := Walk.fst_mem_support_of_mem_edges p (heq ▸ he)
  have hnot : z ∈ treeBranch T y x := (mem_treeBranch_iff_mem_path_support hT hxy.symm hp).mpr hx_mem
  exact notMem_treeBranch_symm hz hnot

/-! ## Edge contraction on finite trees -/

/-- Relational characterization that `T'` is obtained from `T` by contracting edge `u ~ v` into `w`
via the quotient map `π : V → V'`. -/
structure IsContractedGraph {V V' : Type*} (T : SimpleGraph V) (T' : SimpleGraph V')
    (u v : V) (w : V') (π : V → V') : Prop where
  adj_uv : T.Adj u v
  map_u : π u = w
  map_v : π v = w
  map_surj : Function.Surjective π
  map_inj : ∀ x y : V, π x = π y → x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  adj_iff : ∀ x y : V, T'.Adj (π x) (π y) ↔
    (T.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) ∨
    (π x = w ∧ (T.Adj u y ∨ T.Adj v y) ∧ π y ≠ w) ∨
    (π y = w ∧ (T.Adj u x ∨ T.Adj v x) ∧ π x ≠ w)

namespace IsContractedGraph

variable {V V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
  {u v : V} {w : V'} {π : V → V'}

lemma map_eq_w_iff (h : IsContractedGraph T T' u v w π) (x : V) :
    π x = w ↔ x = u ∨ x = v := by
  constructor
  · intro hx
    rcases h.map_inj x u (hx.trans h.map_u.symm) with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact h.map_u
    · exact h.map_v

lemma adj_of_ne (h : IsContractedGraph T T' u v w π) {x y : V}
    (hxy : T.Adj x y) (hne : π x ≠ π y) : T'.Adj (π x) (π y) := by
  refine (h.adj_iff x y).mpr (Or.inl ⟨hxy, ?_⟩)
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact hne (h.map_u.trans h.map_v.symm)
  · exact hne (h.map_v.trans h.map_u.symm)

/-- In a tree, adjacent vertices `u` and `v` have no common neighbor. -/
lemma no_common_nbr (hT : T.IsTree) (hadj : T.Adj u v) {z : V}
    (huz : T.Adj u z) (hvz : T.Adj v z) : False := by
  have h1 : (Walk.cons hadj (Walk.cons hvz Walk.nil)).IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil ?_) ?_
    · simp [hvz.ne]
    · simp [hadj.ne, huz.ne]
  have h2 : (Walk.cons huz Walk.nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [huz.ne])
  have heq := congrArg (fun p : T.Path u z => p.1.length)
    ((hT.isAcyclic.subsingleton_path u z).elim ⟨_, h1⟩ ⟨_, h2⟩)
  simp at heq

/-- Lift a walk in `T` along `π` to a walk in `T'`. -/
lemma reachable_map (h : IsContractedGraph T T' u v w π) {x y : V}
    (hr : T.Reachable x y) : T'.Reachable (π x) (π y) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab rest ih =>
    by_cases hEq : π a = π b
    · rw [hEq]; exact ih
    · exact (h.adj_of_ne hab hEq).reachable.trans ih

/-- Lift an edge of `T'` back to an edge of `T` (distinct from `u ~ v`). -/
lemma exists_lift_adj (h : IsContractedGraph T T' u v w π) {a' b' : V'}
    (hab' : T'.Adj a' b') :
    ∃ a b : V, π a = a' ∧ π b = b' ∧ T.Adj a b ∧ π a ≠ π b := by
  obtain ⟨x, rfl⟩ := h.map_surj a'
  obtain ⟨y, rfl⟩ := h.map_surj b'
  have hne : π x ≠ π y := hab'.ne
  rcases (h.adj_iff x y).mp hab' with ⟨hxy, _⟩ | ⟨hxw, huy | hvy, hyne⟩ | ⟨hyw, hux | hvx, hxne⟩
  · exact ⟨x, y, rfl, rfl, hxy, hne⟩
  · exact ⟨u, y, h.map_u.trans hxw.symm, rfl, huy, by rw [h.map_u]; exact hyne.symm⟩
  · exact ⟨v, y, h.map_v.trans hxw.symm, rfl, hvy, by rw [h.map_v]; exact hyne.symm⟩
  · exact ⟨x, u, rfl, h.map_u.trans hyw.symm, hux.symm, by rw [h.map_u]; exact hxne⟩
  · exact ⟨x, v, rfl, h.map_v.trans hyw.symm, hvx.symm, by rw [h.map_v]; exact hxne⟩

/-- Contraction preserves `IsTree` on finite vertex types. -/
theorem isTree_of_contract [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
    (hT : T.IsTree) (h : IsContractedGraph T T' u v w π) : T'.IsTree := by
  classical
  have : Nonempty V' := ⟨w⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun a' b' => ?_⟩, ?_⟩
  · obtain ⟨a, rfl⟩ := h.map_surj a'
    obtain ⟨b, rfl⟩ := h.map_surj b'
    exact h.reachable_map (hT.1 a b)
  · have hcardV : Fintype.card V' + 1 = Fintype.card V := by
      let f : {x : V // x ≠ u} → V' := fun x => π x.1
      have hf_bij : Function.Bijective f := by
        constructor
        · intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          apply Subtype.ext
          rcases h.map_inj x y hxy with rfl | ⟨rfl, _⟩ | ⟨_, rfl⟩
          · rfl
          · exact (hx rfl).elim
          · exact (hy rfl).elim
        · intro y'
          obtain ⟨x, rfl⟩ := h.map_surj y'
          by_cases hxu : x = u
          · exact ⟨⟨v, h.adj_uv.ne.symm⟩, by rw [hxu]; exact h.map_v.trans h.map_u.symm⟩
          · exact ⟨⟨x, hxu⟩, rfl⟩
      have h1 : Fintype.card {x : V // x ≠ u} = Fintype.card V' :=
        Fintype.card_of_bijective hf_bij
      have h2 : Fintype.card {x : V // x ≠ u} + 1 = Fintype.card V := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
        wr_omega
      wr_omega
    have huv_mem : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr h.adj_uv
    have himg : (T.edgeFinset.erase s(u, v)).image (Sym2.map π) = T'.edgeFinset := by
      ext e'
      simp only [Finset.mem_image, Finset.mem_erase, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨e, ⟨hne_uv, he⟩, rfl⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : T.Adj a b := he
          have hne_ab : π a ≠ π b := by
            intro heq
            rcases h.map_inj a b heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab.ne rfl
            · exact hne_uv rfl
            · exact hne_uv Sym2.eq_swap
          exact h.adj_of_ne hab hne_ab
      · intro he'
        induction e' using Sym2.ind with
        | _ a' b' =>
          obtain ⟨a, b, rfl, rfl, hab, hne⟩ := h.exists_lift_adj he'
          refine ⟨s(a, b), ⟨?_, hab⟩, rfl⟩
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne (h.map_u.trans h.map_v.symm)
          · exact hne (h.map_v.trans h.map_u.symm)
    have hinj : Set.InjOn (Sym2.map π) (T.edgeFinset.erase s(u, v)) := by
      intro e₁ he₁ e₂ he₂ hmap
      simp only [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_edgeFinset] at he₁ he₂
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have h1 : T.Adj a₁ b₁ := he₁.2
          have h2 : T.Adj a₂ b₂ := he₂.2
          have hcase : ∀ x₁ y₁ x₂ y₂ : V, T.Adj x₁ y₁ → T.Adj x₂ y₂ →
              s(x₁, y₁) ≠ s(u, v) → s(x₂, y₂) ≠ s(u, v) →
              π x₁ = π x₂ → π y₁ = π y₂ → s(x₁, y₁) = s(x₂, y₂) := by
            intro x₁ y₁ x₂ y₂ hx₁ hx₂ hne1 hne2 hpx hpy
            rcases h.map_inj x₁ x₂ hpx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases h.map_inj y₁ y₂ hpy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact (no_common_nbr hT h.adj_uv hx₁.symm hx₂.symm).elim
              · exact (no_common_nbr hT h.adj_uv hx₂.symm hx₁.symm).elim
            · rcases h.map_inj y₁ y₂ hpy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (no_common_nbr hT h.adj_uv hx₁ hx₂).elim
              · exact (hx₁.ne rfl).elim
              · exact (hne1 rfl).elim
            · rcases h.map_inj y₁ y₂ hpy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (no_common_nbr hT h.adj_uv hx₂ hx₁).elim
              · exact (hne1 Sym2.eq_swap).elim
              · exact (hx₁.ne rfl).elim
          rcases Sym2.eq_iff.mp hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hcase a₁ b₁ a₂ b₂ h1 h2 he₁.1 he₂.1 ha hb
          · rw [Sym2.eq_swap (a := a₂)]
            exact hcase a₁ b₁ b₂ a₂ h1 h2.symm he₁.1 (by rw [Sym2.eq_swap]; exact he₂.1) ha hb
    have hcardE : T'.edgeFinset.card + 1 = T.edgeFinset.card := by
      rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem huv_mem]
      have : 1 ≤ T.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), huv_mem⟩
      wr_omega
    have hTcard := hT.card_edgeFinset
    have hncV : Nat.card V' = Fintype.card V' := Nat.card_eq_fintype_card
    have hncE : Nat.card T'.edgeSet = T'.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    wr_omega

/-- Lift a walk in `T'` avoiding `s(π x, π y)` back to a walk in `T` avoiding `s(x, y)`. -/
lemma walk_avoid_lift (h : IsContractedGraph T T' u v w π) {x y : V}
    (hne_xy : π x ≠ π y) :
    ∀ {a' b' : V'} (p' : T'.Walk a' b'),
      (∀ e ∈ p'.edges, e ≠ s(π x, π y)) →
      ∀ a b : V, π a = a' → π b = b' →
        ∃ p : T.Walk a b, ∀ e ∈ p.edges, e ≠ s(x, y) := by
  intro a' b' p'
  induction p' with
  | nil =>
    intro _ a b ha hb
    rcases h.map_inj a b (ha.trans hb.symm) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Walk.nil, fun _ h => by simp at h⟩
    · refine ⟨Walk.cons h.adj_uv Walk.nil, fun e he => ?_⟩
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      subst he; intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_xy (h.map_u.trans h.map_v.symm)
      · exact hne_xy (h.map_v.trans h.map_u.symm)
    · refine ⟨Walk.cons h.adj_uv.symm Walk.nil, fun e he => ?_⟩
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      subst he; intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_xy (h.map_v.trans h.map_u.symm)
      · exact hne_xy (h.map_u.trans h.map_v.symm)
  | @cons a' c' b' hac' rest ih =>
    intro havoid a b ha hb
    have hne_ac : s(a', c') ≠ s(π x, π y) := havoid _ (by simp)
    have hrest_avoid : ∀ e ∈ rest.edges, e ≠ s(π x, π y) :=
      fun e he => havoid e (List.mem_cons_of_mem _ he)
    obtain ⟨a₁, c₁, ha₁, hc₁, hadj₁, _⟩ := h.exists_lift_adj hac'
    obtain ⟨p_rest, hp_rest⟩ := ih hrest_avoid c₁ b hc₁ hb
    have hstep_ne : s(a₁, c₁) ≠ s(x, y) := fun heq => by
      apply hne_ac
      have := congrArg (Sym2.map π) heq
      simpa [ha₁, hc₁] using this
    have hbridge : ∃ q : T.Walk a a₁, ∀ e ∈ q.edges, e ≠ s(x, y) := by
      rcases h.map_inj a a₁ (ha.trans ha₁.symm) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Walk.nil, fun _ h => by simp at h⟩
      · refine ⟨Walk.cons h.adj_uv Walk.nil, fun e he => ?_⟩
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        subst he; intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne_xy (h.map_u.trans h.map_v.symm)
        · exact hne_xy (h.map_v.trans h.map_u.symm)
      · refine ⟨Walk.cons h.adj_uv.symm Walk.nil, fun e he => ?_⟩
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        subst he; intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne_xy (h.map_v.trans h.map_u.symm)
        · exact hne_xy (h.map_u.trans h.map_v.symm)
    obtain ⟨q, hq⟩ := hbridge
    refine ⟨q.append (Walk.cons hadj₁ p_rest), fun e he => ?_⟩
    rw [Walk.edges_append, List.mem_append, Walk.edges_cons, List.mem_cons] at he
    rcases he with he | rfl | he
    · exact hq e he
    · exact hstep_ne
    · exact hp_rest e he

/-- Contraction preserves `treeBranch` across every surviving edge `x ~ y` (`π x ≠ π y`). -/
theorem mem_treeBranch_iff [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
    (hT : T.IsTree) (h : IsContractedGraph T T' u v w π) {x y : V}
    (hxy : T.Adj x y) (hne : π x ≠ π y) (z : V) :
    π z ∈ treeBranch T' (π x) (π y) ↔ z ∈ treeBranch T x y := by
  have hT' : T'.IsTree := h.isTree_of_contract hT
  have hxy' : T'.Adj (π x) (π y) := h.adj_of_ne hxy hne
  constructor
  · intro hmem
    obtain ⟨p', hp'⟩ := exists_walk_avoid_of_mem_treeBranch hT' hxy' hmem
    obtain ⟨p, hp⟩ := h.walk_avoid_lift hne p' hp' y z rfl rfl
    exact mem_treeBranch_of_walk_avoid hT hxy p (adj_mem_treeBranch hT hxy) hp
  · intro hmem
    obtain ⟨p, hp⟩ := exists_walk_avoid_of_mem_treeBranch hT hxy hmem
    -- Map `p` along `π` avoiding `s(π x, π y)` via induction on `p`.
    have hmap : ∀ {a b : V} (q : T.Walk a b),
        (∀ e ∈ q.edges, e ≠ s(x, y)) →
        π a ∈ treeBranch T' (π x) (π y) → π b ∈ treeBranch T' (π x) (π y) := by
      intro a b q
      induction q with
      | nil => intro _ ha; exact ha
      | @cons a c b hac rest ih =>
        intro havoid ha
        have hstep : π c ∈ treeBranch T' (π x) (π y) := by
          by_cases hEq : π a = π c
          · rwa [← hEq]
          · have hadj : T'.Adj (π a) (π c) := h.adj_of_ne hac hEq
            have hne_ac : s(a, c) ≠ s(x, y) := havoid _ (by simp)
            have hne_e : s(π a, π c) ≠ s(π x, π y) := by
              intro heq
              have hne_ac_uv : s(a, c) ≠ s(u, v) := fun hu => by
                rcases Sym2.eq_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hEq (h.map_u.trans h.map_v.symm)
                · exact hEq (h.map_v.trans h.map_u.symm)
              have hne_xy_uv : s(x, y) ≠ s(u, v) := fun hu => by
                rcases Sym2.eq_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hne (h.map_u.trans h.map_v.symm)
                · exact hne (h.map_v.trans h.map_u.symm)
              have hcase : ∀ p₁ q₁ p₂ q₂ : V, T.Adj p₁ q₁ → T.Adj p₂ q₂ →
                  s(p₁, q₁) ≠ s(u, v) → s(p₂, q₂) ≠ s(u, v) →
                  π p₁ = π p₂ → π q₁ = π q₂ → s(p₁, q₁) = s(p₂, q₂) := by
                intro p₁ q₁ p₂ q₂ h1 h2 hn1 hn2 hp1 hq1
                rcases h.map_inj p₁ p₂ hp1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases h.map_inj q₁ q₂ hq1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact (no_common_nbr hT h.adj_uv h1.symm h2.symm).elim
                  · exact (no_common_nbr hT h.adj_uv h2.symm h1.symm).elim
                · rcases h.map_inj q₁ q₂ hq1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact (no_common_nbr hT h.adj_uv h1 h2).elim
                  · exact (h1.ne rfl).elim
                  · exact (hn1 rfl).elim
                · rcases h.map_inj q₁ q₂ hq1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact (no_common_nbr hT h.adj_uv h2 h1).elim
                  · exact (hn1 Sym2.eq_swap).elim
                  · exact (h1.ne rfl).elim
              have hs : s(a, c) = s(x, y) := by
                rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hcase a c x y hac hxy hne_ac_uv hne_xy_uv h1 h2
                · rw [Sym2.eq_swap (a := x)]
                  exact hcase a c y x hac hxy.symm hne_ac_uv (by rw [Sym2.eq_swap]; exact hne_xy_uv) h1 h2
              exact hne_ac hs
            exact mem_treeBranch_of_walk_avoid hT' hxy' (Walk.cons hadj Walk.nil) ha
              (fun e he => by simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he; exact he ▸ hne_e)
        exact ih (fun e he => havoid e (List.mem_cons_of_mem _ he)) hstep
    exact hmap p hp (adj_mem_treeBranch hT' hxy')

end IsContractedGraph

/-! ## Node splitting on finite trees -/

/-- Relational characterization that `T'` is obtained from `T` by splitting internal node `t`
into adjacent nodes `tC ~ tR`, witnessed by `π : V' → V` contracting `tC ~ tR` to `t`. -/
structure IsSplitGraph {V V' : Type*} (T : SimpleGraph V) (T' : SimpleGraph V')
    (t : V) (C : Set V) (tC tR : V') (π : V' → V) : Prop where
  contracted : IsContractedGraph T' T tC tR t π
  nbrs_tC : ∀ s : V', T'.Adj tC s → s ≠ tR → π s ∈ C
  nbrs_tR : ∀ s : V', T'.Adj tR s → s ≠ tC → π s ∉ C

namespace IsSplitGraph

variable {V V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
  {t : V} {C : Set V} {tC tR : V'} {π : V' → V}

/-- Splitting a node of a finite tree preserves `IsTree`. -/
theorem isTree_of_split [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
    (hT : T.IsTree) (h : IsSplitGraph T T' t C tC tR π) : T'.IsTree := by
  classical
  have hc := h.contracted
  have : Nonempty V' := ⟨tC⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun a' b' => ?_⟩, ?_⟩
  · obtain ⟨p⟩ := hT.1 (π a') (π b')
    have hbridge : ∀ x y : V', π x = π y → T'.Reachable x y := fun x y hxy => by
      rcases hc.map_inj x y hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Reachable.refl _
      · exact hc.adj_uv.reachable
      · exact hc.adj_uv.symm.reachable
    have hwalk : ∀ {a b : V} (q : T.Walk a b) (x y : V'), π x = a → π y = b → T'.Reachable x y := by
      intro a b q
      induction q with
      | nil => intro x y hx hy; exact hbridge x y (hx.trans hy.symm)
      | @cons a c b hac rest ih =>
        intro x y hx hy
        obtain ⟨a', c', ha', hc', hadj', _⟩ := hc.exists_lift_adj hac
        exact (hbridge x a' (hx.trans ha'.symm)).trans
          (hadj'.reachable.trans (ih c' y hc' hy))
    exact hwalk p a' b' rfl rfl
  · have hcardV : Fintype.card V + 1 = Fintype.card V' := by
      let f : {x : V' // x ≠ tC} → V := fun x => π x.1
      have hf_bij : Function.Bijective f := by
        constructor
        · intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          apply Subtype.ext
          rcases hc.map_inj x y hxy with rfl | ⟨rfl, _⟩ | ⟨_, rfl⟩
          · rfl
          · exact (hx rfl).elim
          · exact (hy rfl).elim
        · intro y
          obtain ⟨x, rfl⟩ := hc.map_surj y
          by_cases hxt : x = tC
          · exact ⟨⟨tR, hc.adj_uv.ne.symm⟩, by rw [hxt]; exact hc.map_v.trans hc.map_u.symm⟩
          · exact ⟨⟨x, hxt⟩, rfl⟩
      have h1 : Fintype.card {x : V' // x ≠ tC} = Fintype.card V :=
        Fintype.card_of_bijective hf_bij
      have h2 : Fintype.card {x : V' // x ≠ tC} + 1 = Fintype.card V' := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have : 1 ≤ Fintype.card V' := Fintype.card_pos_iff.mpr ⟨tC⟩
        wr_omega
      wr_omega
    have htc_mem : s(tC, tR) ∈ T'.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hc.adj_uv
    have himg : (T'.edgeFinset.erase s(tC, tR)).image (Sym2.map π) = T.edgeFinset := by
      ext e
      simp only [Finset.mem_image, Finset.mem_erase, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨e', ⟨hne, he'⟩, rfl⟩
        induction e' using Sym2.ind with
        | _ a' b' =>
          have hne_ab : π a' ≠ π b' := by
            intro heq
            rcases hc.map_inj a' b' heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'.ne rfl
            · exact hne rfl
            · exact hne Sym2.eq_swap
          exact hc.adj_of_ne he' hne_ab
      · intro he
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨a', b', rfl, rfl, hab', hne⟩ := hc.exists_lift_adj he
          refine ⟨s(a', b'), ⟨?_, hab'⟩, rfl⟩
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne (hc.map_u.trans hc.map_v.symm)
          · exact hne (hc.map_v.trans hc.map_u.symm)
    have hinj : Set.InjOn (Sym2.map π) (T'.edgeFinset.erase s(tC, tR)) := by
      intro e₁ he₁ e₂ he₂ hmap
      simp only [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_edgeFinset] at he₁ he₂
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have h1 : T'.Adj a₁ b₁ := he₁.2
          have h2 : T'.Adj a₂ b₂ := he₂.2
          have hcase : ∀ x₁ y₁ x₂ y₂ : V', T'.Adj x₁ y₁ → T'.Adj x₂ y₂ →
              s(x₁, y₁) ≠ s(tC, tR) → s(x₂, y₂) ≠ s(tC, tR) →
              π x₁ = π x₂ → π y₁ = π y₂ → s(x₁, y₁) = s(x₂, y₂) := by
            intro x₁ y₁ x₂ y₂ hx₁ hx₂ hn1 hn2 hpx hpy
            rcases hc.map_inj x₁ x₂ hpx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hc.map_inj y₁ y₂ hpy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · have h1C := h.nbrs_tC x₁ hx₁.symm (fun heq => hn1 (by rw [heq, Sym2.eq_swap]))
                have h2R := h.nbrs_tR x₁ hx₂.symm (fun heq => hn2 (by rw [heq]))
                exact (h2R h1C).elim
              · have h1R := h.nbrs_tR x₁ hx₁.symm (fun heq => hn1 (by rw [heq]))
                have h2C := h.nbrs_tC x₁ hx₂.symm (fun heq => hn2 (by rw [heq, Sym2.eq_swap]))
                exact (h1R h2C).elim
            · rcases hc.map_inj y₁ y₂ hpy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have h1C := h.nbrs_tC y₁ hx₁ (fun heq => hn1 (by rw [heq]))
                have h2R := h.nbrs_tR y₁ hx₂ (fun heq => hn2 (by rw [heq, Sym2.eq_swap]))
                exact (h2R h1C).elim
              · exact (hx₁.ne rfl).elim
              · exact (hn1 rfl).elim
            · rcases hc.map_inj y₁ y₂ hpy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have h1R := h.nbrs_tR y₁ hx₁ (fun heq => hn1 (by rw [heq, Sym2.eq_swap]))
                have h2C := h.nbrs_tC y₁ hx₂ (fun heq => hn2 (by rw [heq]))
                exact (h1R h2C).elim
              · exact (hn1 Sym2.eq_swap).elim
              · exact (hx₁.ne rfl).elim
          rcases Sym2.eq_iff.mp hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hcase a₁ b₁ a₂ b₂ h1 h2 he₁.1 he₂.1 ha hb
          · rw [Sym2.eq_swap (a := a₂)]
            exact hcase a₁ b₁ b₂ a₂ h1 h2.symm he₁.1 (by rw [Sym2.eq_swap]; exact he₂.1) ha hb
    have hcardE : T.edgeFinset.card + 1 = T'.edgeFinset.card := by
      rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem htc_mem]
      have : 1 ≤ T'.edgeFinset.card := Finset.card_pos.mpr ⟨s(tC, tR), htc_mem⟩
      wr_omega
    have hTcard := hT.card_edgeFinset
    have hncV : Nat.card V' = Fintype.card V' := Nat.card_eq_fintype_card
    have hncE : Nat.card T'.edgeSet = T'.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    wr_omega

/-- Branch characterization for the new split edge `tC ~ tR`: a node `z ≠ tC, tR` lies on `tC`'s
side of `(tR, tC)` iff `π z` lies in `treeBranch T t s` for some neighbor `s ∈ C` of `t`. -/
theorem mem_treeBranch_new_edge [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
    (hT : T.IsTree) (h : IsSplitGraph T T' t C tC tR π) (z : V') (hz : z ≠ tC) (hzR : z ≠ tR) :
    z ∈ treeBranch T' tR tC ↔ ∃ s : V, T.Adj t s ∧ s ∈ C ∧ π z ∈ treeBranch T t s := by
  have hT' := h.isTree_of_split hT
  have hc := h.contracted
  obtain ⟨p, hp, _⟩ := hT'.existsUnique_path tC z
  cases hp_eq : p with
  | nil => exact (hz rfl).elim
  | @cons _ s' _ hts' rest =>
    have hnd : (Walk.cons hts' rest).IsPath := hp_eq ▸ hp
    have htc_not_rest : tC ∉ rest.support := (List.nodup_cons.mp hnd.support_nodup).1
    constructor
    · intro hmem
      have hs'_ne : s' ≠ tR := by
        intro heq
        subst s'
        have htr_mem : tR ∈ (Walk.cons hts' rest).support := by simp
        have hmem_symm : z ∈ treeBranch T' tC tR :=
          (mem_treeBranch_iff_mem_path_support hT' hc.adj_uv hnd).mpr htr_mem
        exact notMem_treeBranch_symm hmem hmem_symm
      have hne_ts' : π tC ≠ π s' := by
        intro heq
        rcases (hc.map_eq_w_iff s').mp (heq.symm.trans hc.map_u) with rfl | rfl
        · exact hts'.ne rfl
        · exact hs'_ne rfl
      have hts_T : T.Adj t (π s') := hc.map_u ▸ hc.adj_of_ne hts' hne_ts'
      refine ⟨π s', hts_T, h.nbrs_tC s' hts' hs'_ne, ?_⟩
      have havoid : ∀ e ∈ rest.edges, e ≠ s(tC, s') := fun e he heq =>
        htc_not_rest (Walk.fst_mem_support_of_mem_edges rest (heq ▸ he))
      have hbr : z ∈ treeBranch T' tC s' :=
        mem_treeBranch_of_walk_avoid hT' hts' rest (adj_mem_treeBranch hT' hts') havoid
      have hmem' := (hc.mem_treeBranch_iff hT' hts' hne_ts' z).mpr hbr
      rwa [hc.map_u] at hmem'
    · rintro ⟨s, hts, hsC, hzs⟩
      obtain ⟨a', s', ha', hs', hadj', hne'⟩ := hc.exists_lift_adj hts
      have ha'_eq : a' = tC := by
        rcases (hc.map_eq_w_iff a').mp ha' with rfl | rfl
        · rfl
        · exfalso
          have hs'_ne : s' ≠ tC := fun heq => hne' (by rw [heq, hc.map_u, hc.map_v])
          exact h.nbrs_tR s' hadj' hs'_ne (hs'.symm ▸ hsC)
      subst a'
      have hbr : z ∈ treeBranch T' tC s' := by
        have hmem' : π z ∈ treeBranch T (π tC) (π s') := by rwa [hc.map_u, hs']
        exact (hc.mem_treeBranch_iff hT' hadj' hne' z).mp hmem'
      have hs'_ne : s' ≠ tR := fun heq => hne' (by rw [heq, hc.map_u, hc.map_v])
      obtain ⟨q, hq⟩ := exists_walk_avoid_of_mem_treeBranch hT' hadj' hbr
      -- `tC` cannot appear in `q` (since `q` stays inside `treeBranch T' tC s'` and `tC ∉ treeBranch T' tC s'`),
      -- so `Walk.cons hadj' q` avoids `s(tR, tC)`.
      have hq_avoid : ∀ e ∈ q.edges, e ≠ s(tR, tC) := fun e he heq => by
        have htc_supp : tC ∈ q.support := Walk.snd_mem_support_of_mem_edges q (heq ▸ he)
        have htc_br : tC ∈ treeBranch T' tC s' :=
          mem_treeBranch_of_walk_avoid hT' hadj' (q.takeUntil tC htc_supp) (adj_mem_treeBranch hT' hadj')
            (fun e' he' => hq e' (Walk.edges_takeUntil_subset_edges q htc_supp he'))
        exact self_notMem_treeBranch T' tC s' htc_br
      refine mem_treeBranch_of_walk_avoid hT' hc.adj_uv.symm (Walk.cons hadj' q)
        (adj_mem_treeBranch hT' hc.adj_uv.symm) fun e he => ?_
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hc.adj_uv.ne h1
        · exact hs'_ne h2
      · exact hq_avoid e he

end IsSplitGraph

end MinorDecomp
