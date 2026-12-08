module

public import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Validity of the state after an edge contraction (Korhonen, Lemma 8.1)

`isContractedState_valid`: a state `S'` related to a valid store `S` by `IsContractedState`
(`SBDContractHelpers.lean`) satisfies `S'.Valid G` and `S'.ValidAdh G`, and its decomposition is
the contraction of the decomposition of `S` along the tree edge (`SuperbranchDecomp.IsContractedOf`,
via `SBDTreeMath.IsContractedGraph`). This is the correctness part of the program of Korhonen,
Lemma 8.1 (`lem:superbdcontractalgo`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- **Pure Lemma 8.1 correctness theorem**: any post-state `S'` satisfying `IsContractedState S S' te u v`
for an internal edge `te = (u, v)` of a valid `S` satisfies `S'.Valid G`, `S'.ValidAdh G`, and
`SuperbranchDecomp.IsContractedOf hV'.toSBD hV.toSBD u_node v_node v_node' π`. -/
theorem isContractedState_valid {G : HGraph ℕ ℕ} {S S' : SBDState} {te u v : ℕ}
    (hVA : S.ValidAdh G)
    (hC : IsContractedState S S' te u v)
    (hu_int : S.nIsLeaf.getD u 0 = 0) (hv_int : S.nIsLeaf.getD v 0 = 0) :
    let hV := hVA.1
    let uN : S.ActiveNode :=
      ⟨u, by rcases hC.uv_end with ⟨rfl, _⟩ | ⟨_, rfl⟩
             · exact lt_of_lt_of_le (hV.te_valid te hC.te_act).1 hV.nodeNext_le
             · exact lt_of_lt_of_le (hV.te_valid te hC.te_act).2.2.1 hV.nodeNext_le,
          by rcases hC.uv_end with ⟨rfl, _⟩ | ⟨_, rfl⟩
             · exact (hV.te_valid te hC.te_act).2.1
             · exact (hV.te_valid te hC.te_act).2.2.2.1⟩
    let vN : S.ActiveNode :=
      ⟨v, by rcases hC.uv_end with ⟨_, rfl⟩ | ⟨rfl, _⟩
             · exact lt_of_lt_of_le (hV.te_valid te hC.te_act).2.2.1 hV.nodeNext_le
             · exact lt_of_lt_of_le (hV.te_valid te hC.te_act).1 hV.nodeNext_le,
          by rcases hC.uv_end with ⟨_, rfl⟩ | ⟨rfl, _⟩
             · exact (hV.te_valid te hC.te_act).2.2.2.1
             · exact (hV.te_valid te hC.te_act).2.1⟩
    ∃ (hV' : S'.Valid G) (vN' : S'.ActiveNode) (π : S.ActiveNode → S'.ActiveNode),
      vN'.1 = v ∧
      (∀ x : S.ActiveNode, (π x).1 = if x.1 = u then v else x.1) ∧
      S'.ValidAdh G ∧
      SuperbranchDecomp.IsContractedOf hV'.toSBD hV.toSBD uN vN vN' π := by
  classical
  obtain ⟨hV, hadh⟩ := hVA
  have hteV := hV.te_valid te hC.te_act
  have huv_ne : u ≠ v := by
    rcases hC.uv_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hteV.2.2.2.2.1
    · exact hteV.2.2.2.2.1.symm
  have hu_lt : u < S.nodeNext := by
    rcases hC.uv_end with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hteV.1
    · exact hteV.2.2.1
  have hu_act : S.nActive.getD u 0 = 1 := by
    rcases hC.uv_end with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hteV.2.1
    · exact hteV.2.2.2.1
  have hv_lt : v < S.nodeNext := by
    rcases hC.uv_end with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hteV.2.2.1
    · exact hteV.1
  have hv_act : S.nActive.getD v 0 = 1 := by
    rcases hC.uv_end with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hteV.2.2.2.1
    · exact hteV.2.1
  let uN : S.ActiveNode := ⟨u, lt_of_lt_of_le hu_lt hV.nodeNext_le, hu_act⟩
  let vN : S.ActiveNode := ⟨v, lt_of_lt_of_le hv_lt hV.nodeNext_le, hv_act⟩
  let vN' : S'.ActiveNode := ⟨v, by rw [hC.capN_eq]; exact vN.2.1, by rw [hC.nActive_other v huv_ne.symm]; exact hv_act⟩
  have huv_adj : S.activeTree.Adj uN vN := ⟨fun h => huv_ne (congrArg Subtype.val h), te, hC.te_act, hC.uv_end⟩
  -- Define quotient map `π : S.ActiveNode → S'.ActiveNode` sending `u ↦ v` and fixing all other nodes.
  let π : S.ActiveNode → S'.ActiveNode := fun x =>
    if hx : x.1 = u then vN'
    else ⟨x.1, by rw [hC.capN_eq]; exact x.2.1, by rw [hC.nActive_other x.1 hx]; exact x.2.2⟩
  have hπ_val : ∀ x : S.ActiveNode, (π x).1 = if x.1 = u then v else x.1 := fun x => by
    dsimp only [π]; split_ifs <;> rfl
  have hπ_u : π uN = vN' := by apply Subtype.ext; simp [hπ_val, uN, vN']
  have hπ_v : π vN = vN' := by apply Subtype.ext; simp [hπ_val, vN, vN', huv_ne.symm]
  have hπ_surj : Function.Surjective π := fun y' => by
    have hy_ne : y'.1 ≠ u := fun h => by have := y'.2.2; rw [h, hC.nActive_u] at this; wr_omega
    have hy_act : S.nActive.getD y'.1 0 = 1 := by rw [← hC.nActive_other y'.1 hy_ne]; exact y'.2.2
    refine ⟨⟨y'.1, by rw [← hC.capN_eq]; exact y'.2.1, hy_act⟩, Subtype.ext ?_⟩
    rw [hπ_val]; exact ite_eq_right hy_ne
  have hπ_inj : ∀ x y : S.ActiveNode, π x = π y → x = y ∨ (x = uN ∧ y = vN) ∨ (x = vN ∧ y = uN) := by
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    rw [hπ_val, hπ_val] at hval
    split_ifs at hval with hx hy hy
    · exact Or.inl (Subtype.ext (hx.trans hy.symm))
    · exact Or.inr (Or.inl ⟨Subtype.ext hx, Subtype.ext hval.symm⟩)
    · exact Or.inr (Or.inr ⟨Subtype.ext hval, Subtype.ext hy⟩)
    · exact Or.inl (Subtype.ext hval)
  -- Active tree edges of `S'` are exactly active tree edges of `S` other than `te`.
  have hte'_iff : ∀ te', S'.isActiveTE te' ↔ S.isActiveTE te' ∧ te' ≠ te := fun te' => by
    unfold SBDState.isActiveTE
    rw [hC.teNext_eq]
    by_cases heq : te' = te
    · subst heq; rw [hC.teActive_te]; simp
    · rw [hC.teActive_other te' heq]; simp [heq]
  -- Establish `IsContractedGraph S.activeTree S'.activeTree uN vN vN' π`.
  have hCG : IsContractedGraph S.activeTree S'.activeTree uN vN vN' π := by
    refine ⟨huv_adj, hπ_u, hπ_v, hπ_surj, hπ_inj, fun x y => ?_⟩
    constructor
    · rintro ⟨hne', te', hte', hor⟩
      have ⟨hteS, hne_te⟩ := (hte'_iff te').mp hte'
      have h2 := hC.hNode_eq te' hte' (2 * te') (by simp)
      have h21 := hC.hNode_eq te' hte' (2 * te' + 1) (by simp)
      have hteSV := hV.te_valid te' hteS
      let a : S.ActiveNode := ⟨S.hNode.getD (2 * te') 0, lt_of_lt_of_le hteSV.1 hV.nodeNext_le, hteSV.2.1⟩
      let b : S.ActiveNode := ⟨S.hNode.getD (2 * te' + 1) 0, lt_of_lt_of_le hteSV.2.2.1 hV.nodeNext_le, hteSV.2.2.2.1⟩
      have hab : S.activeTree.Adj a b := ⟨fun h => hteSV.2.2.2.2.1 (congrArg Subtype.val h), te', hteS, Or.inl ⟨rfl, rfl⟩⟩
      have hπa : (π a).1 = S'.hNode.getD (2 * te') 0 := by rw [hπ_val, h2]
      have hπb : (π b).1 = S'.hNode.getD (2 * te' + 1) 0 := by rw [hπ_val, h21]
      have hpair : (π a = π x ∧ π b = π y) ∨ (π a = π y ∧ π b = π x) := by
        rcases hor with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · exact Or.inl ⟨Subtype.ext (hπa.trans h1), Subtype.ext (hπb.trans h2')⟩
        · exact Or.inr ⟨Subtype.ext (hπa.trans h1), Subtype.ext (hπb.trans h2')⟩
      have hfrom : ∀ p q : S.ActiveNode, S.activeTree.Adj p q → π p = π x → π q = π y →
          (S.activeTree.Adj x y ∧ ¬ ((x = uN ∧ y = vN) ∨ (x = vN ∧ y = uN))) ∨
          (π x = vN' ∧ (S.activeTree.Adj uN y ∨ S.activeTree.Adj vN y) ∧ π y ≠ vN') ∨
          (π y = vN' ∧ (S.activeTree.Adj uN x ∨ S.activeTree.Adj vN x) ∧ π x ≠ vN') := by
        intro p q hpq hpx hqy
        rcases hπ_inj p x hpx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hπ_inj q y hqy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hpq, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hne' (by simp [hπ_u, hπ_v])⟩
          · exact Or.inr (Or.inr ⟨hπ_v, Or.inl hpq.symm, fun h => hne' (h.trans hπ_v.symm)⟩)
          · exact Or.inr (Or.inr ⟨hπ_u, Or.inr hpq.symm, fun h => hne' (h.trans hπ_u.symm)⟩)
        · rcases hπ_inj q y hqy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨hπ_v, Or.inl hpq, fun h => hne' (hπ_v.trans h.symm)⟩)
          · exact (hne' (hπ_v.trans hπ_v.symm)).elim
          · exact (hne' (hπ_v.trans hπ_u.symm)).elim
        · rcases hπ_inj q y hqy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨hπ_u, Or.inr hpq, fun h => hne' (hπ_u.trans h.symm)⟩)
          · exact (hne' (hπ_u.trans hπ_v.symm)).elim
          · exact (hne' (hπ_u.trans hπ_u.symm)).elim
      rcases hpair with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact hfrom a b hab h1 h2'
      · exact hfrom b a hab.symm h2' h1
    · intro hr
      have hfrom_S : ∀ p q : S.ActiveNode, S.activeTree.Adj p q → π p = π x → π q = π y →
          π p ≠ π q → S'.activeTree.Adj (π x) (π y) := by
        intro p q ⟨_, te', hteS, hor⟩ hpx hqy hne'
        have hne_te : te' ≠ te := by
          intro heq; subst heq
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hC.uv_end with ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩
          · exact hne' (by apply Subtype.ext; rw [hπ_val, hπ_val, ← h1, ← h2, hu1, hv1]; simp)
          · exact hne' (by apply Subtype.ext; rw [hπ_val, hπ_val, ← h1, ← h2, hu1, hv1]; simp)
          · exact hne' (by apply Subtype.ext; rw [hπ_val, hπ_val, ← h1, ← h2, hu1, hv1]; simp)
          · exact hne' (by apply Subtype.ext; rw [hπ_val, hπ_val, ← h1, ← h2, hu1, hv1]; simp)
        have hte' : S'.isActiveTE te' := (hte'_iff te').mpr ⟨hteS, hne_te⟩
        rw [← hpx, ← hqy]
        refine ⟨hne', te', hte', ?_⟩
        have h2 := hC.hNode_eq te' hte' (2 * te') (by simp)
        have h21 := hC.hNode_eq te' hte' (2 * te' + 1) (by simp)
        rcases hor with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · exact Or.inl ⟨by rw [h2, h1, hπ_val], by rw [h21, h2', hπ_val]⟩
        · exact Or.inr ⟨by rw [h2, h1, hπ_val], by rw [h21, h2', hπ_val]⟩
      rcases hr with ⟨hxy, hnot⟩ | ⟨hxw, huy | hvy, hyne⟩ | ⟨hyw, hux | hvx, hxne⟩
      · have hne' : π x ≠ π y := fun h => by
          rcases hπ_inj x y h with rfl | h1 | h2
          · exact hxy.ne rfl
          · exact hnot (Or.inl h1)
          · exact hnot (Or.inr h2)
        exact hfrom_S x y hxy rfl rfl hne'
      · exact hfrom_S uN y huy (hπ_u.trans hxw.symm) rfl (by rw [hπ_u]; exact hyne.symm)
      · exact hfrom_S vN y hvy (hπ_v.trans hxw.symm) rfl (by rw [hπ_v]; exact hyne.symm)
      · exact hfrom_S x uN hux.symm rfl (hπ_u.trans hyw.symm) (by rw [hπ_u]; exact hxne)
      · exact hfrom_S x vN hvx.symm rfl (hπ_v.trans hyw.symm) (by rw [hπ_v]; exact hxne)
  have hTree' : S'.activeTree.IsTree := hCG.isTree_of_contract hV.isTree
  -- Degree preservation: every node `x ≠ u, v` has identical degree; `vN'` has degree `deg u + deg v - 2 ≥ 4`.
  have hu_deg : 3 ≤ S.activeTree.degree uN := by
    rcases hV.supercubic uN with h1 | h3
    · have := (hV.leaf_flag uN).1.mpr h1; dsimp only [uN] at this; wr_omega
    · exact h3
  have hv_deg : 3 ≤ S.activeTree.degree vN := by
    rcases hV.supercubic vN with h1 | h3
    · have := (hV.leaf_flag vN).1.mpr h1; dsimp only [vN] at this; wr_omega
    · exact h3
  have hdeg_other : ∀ x : S.ActiveNode, x ≠ uN → x ≠ vN →
      S'.activeTree.degree (π x) = S.activeTree.degree x := by
    intro x hxu hxv
    have hxne : π x ≠ vN' := fun h => by
      rcases hπ_inj x uN (h.trans hπ_u.symm) with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hxu rfl
      · exact hxu rfl
      · exact hxv rfl
    have hbij : (S.activeTree.neighborFinset x).image π = S'.activeTree.neighborFinset (π x) := by
      ext y'
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨y, hxy, rfl⟩
        have hne : π x ≠ π y := fun h => by
          rcases hπ_inj x y h with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hxy.ne rfl
          · exact hxu rfl
          · exact hxv rfl
        exact hCG.adj_of_ne hxy hne
      · intro hxy'
        obtain ⟨a, b, ha, hb, hab, _⟩ := hCG.exists_lift_adj hxy'
        have hax : a = x := by
          rcases hπ_inj a x ha with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rfl
          · exact (hxne (ha.symm.trans hπ_u)).elim
          · exact (hxne (ha.symm.trans hπ_v)).elim
        subst hax
        exact ⟨b, hab, hb⟩
    have hinj : Set.InjOn π (S.activeTree.neighborFinset x) := by
      intro y₁ hy₁ y₂ hy₂ heq
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
      rcases hπ_inj y₁ y₂ heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (IsContractedGraph.no_common_nbr hV.isTree huv_adj hy₁.symm hy₂.symm).elim
      · exact (IsContractedGraph.no_common_nbr hV.isTree huv_adj hy₂.symm hy₁.symm).elim
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← hbij, Finset.card_image_of_injOn hinj]
  have hdeg_vN' : S'.activeTree.degree vN' = S.activeTree.degree uN + S.activeTree.degree vN - 2 := by
    have hU_disj : Disjoint ((S.activeTree.neighborFinset uN).erase vN)
        ((S.activeTree.neighborFinset vN).erase uN) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz1 hz2
      exact IsContractedGraph.no_common_nbr hV.isTree huv_adj hz1.2 hz2.2
    have hbij : (((S.activeTree.neighborFinset uN).erase vN) ∪
        ((S.activeTree.neighborFinset vN).erase uN)).image π = S'.activeTree.neighborFinset vN' := by
      ext y'
      simp only [Finset.mem_image, Finset.mem_union, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨y, ⟨hyv, huy⟩ | ⟨hyu, hvy⟩, rfl⟩
        · have hne : vN' ≠ π y := fun h => by
            rcases (hCG.map_eq_w_iff y).mp h.symm with rfl | rfl
            · exact huy.ne rfl
            · exact hyv rfl
          rw [← hπ_u]; exact hCG.adj_of_ne huy (by rw [hπ_u]; exact hne)
        · have hne : vN' ≠ π y := fun h => by
            rcases (hCG.map_eq_w_iff y).mp h.symm with rfl | rfl
            · exact hyu rfl
            · exact hvy.ne rfl
          rw [← hπ_v]; exact hCG.adj_of_ne hvy (by rw [hπ_v]; exact hne)
      · intro hvy'
        obtain ⟨a, b, ha, hb, hab, hne⟩ := hCG.exists_lift_adj hvy'
        have hbne_u : b ≠ uN := fun h => hne (ha.trans (hπ_u.symm.trans (congrArg π h).symm))
        have hbne_v : b ≠ vN := fun h => hne (ha.trans (hπ_v.symm.trans (congrArg π h).symm))
        rcases (hCG.map_eq_w_iff a).mp ha with rfl | rfl
        · exact ⟨b, Or.inl ⟨hbne_v, hab⟩, hb⟩
        · exact ⟨b, Or.inr ⟨hbne_u, hab⟩, hb⟩
    have hinj : Set.InjOn π ((((S.activeTree.neighborFinset uN).erase vN) ∪
        ((S.activeTree.neighborFinset vN).erase uN) : Finset S.ActiveNode) : Set S.ActiveNode) := by
      intro y₁ hy₁ y₂ hy₂ heq
      rw [Finset.mem_coe, Finset.mem_union] at hy₁ hy₂
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
      rcases hπ_inj y₁ y₂ heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rcases hy₁ with ⟨_, hu⟩ | ⟨hu, _⟩
        · exact (hu.ne rfl).elim
        · exact (hu rfl).elim
      · rcases hy₁ with ⟨hv, _⟩ | ⟨_, hv⟩
        · exact (hv rfl).elim
        · exact (hv.ne rfl).elim
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hbij, Finset.card_image_of_injOn hinj,
      Finset.card_union_of_disjoint hU_disj,
      Finset.card_erase_of_mem (by simp [huv_adj]),
      Finset.card_erase_of_mem (by simp [huv_adj.symm]),
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    wr_omega
  -- Now construct `hV' : S'.Valid G` directly from `hC`, `hV`, `hCG`, `hTree'`, `hdeg_other`, `hdeg_vN'`.
  have hS'_active_lt : ∀ t < S'.capN, S'.nActive.getD t 0 = 1 → t < S'.nodeNext := fun t ht ha => by
    have hne : t ≠ u := fun h => by rw [h, hC.nActive_u] at ha; wr_omega
    rw [hC.nodeNext_eq]; exact hV.active_lt t (hC.capN_eq ▸ ht) (by rwa [← hC.nActive_other t hne])
  have hS'_root_lt : S'.root < S'.nodeNext := by
    rw [hC.root_eq, hC.nodeNext_eq]; split_ifs
    · exact hv_lt
    · exact hV.root_lt
  have hS'_root_act : S'.nActive.getD S'.root 0 = 1 := by
    rw [hC.root_eq]; split_ifs with hr
    · rw [hC.nActive_other v huv_ne.symm]; exact hv_act
    · rw [hC.nActive_other S.root hr]; exact hV.root_active
  have hte'_valid : ∀ te', S'.isActiveTE te' →
      let a := S'.hNode.getD (2 * te') 0
      let b := S'.hNode.getD (2 * te' + 1) 0
      a < S'.nodeNext ∧ S'.nActive.getD a 0 = 1 ∧
      b < S'.nodeNext ∧ S'.nActive.getD b 0 = 1 ∧ a ≠ b ∧
      S'.hOpp.getD (2 * te') 0 = 2 * te' + 1 ∧ S'.hOpp.getD (2 * te' + 1) 0 = 2 * te' ∧
      S'.hEdge.getD (2 * te') 0 = te' ∧ S'.hEdge.getD (2 * te' + 1) 0 = te' := by
    intro te' hte'
    have ⟨hteS, hne_te⟩ := (hte'_iff te').mp hte'
    have hvS := hV.te_valid te' hteS
    have h2 := hC.hNode_eq te' hte' (2 * te') (by simp)
    have h21 := hC.hNode_eq te' hte' (2 * te' + 1) (by simp)
    have hne_ab : S'.hNode.getD (2 * te') 0 ≠ S'.hNode.getD (2 * te' + 1) 0 := by
      rw [h2, h21]
      split_ifs with h1 h2' h2'
      · exact (hvS.2.2.2.2.1 (h1.trans h2'.symm)).elim
      · intro heq
        have hu1 : S.hNode.getD (2 * te') 0 = u := h1
        have hv1 : S.hNode.getD (2 * te' + 1) 0 = v := heq.symm
        -- Two edges between `u` and `v` in `S`, contradicting no parallel edges in `node_dll u`.
        have hdllu := hV.node_dll u uN.2.1 uN.2.2
        have h_te' : 2 * te' ∈ S.nodeHalfEdges u := (hdllu.2.2.1 _).mpr ⟨⟨by rw [hvS.2.2.2.2.2.2.2.1]; exact hteS,
          Or.inl (by rw [hvS.2.2.2.2.2.2.2.1])⟩, hu1⟩
        have h_te : (if S.hNode.getD (2 * te) 0 = u then 2 * te else 2 * te + 1) ∈ S.nodeHalfEdges u := by
          split_ifs with h0
          · exact (hdllu.2.2.1 _).mpr ⟨⟨by rw [hteV.2.2.2.2.2.2.2.1]; exact hC.te_act,
              Or.inl (by rw [hteV.2.2.2.2.2.2.2.1])⟩, h0⟩
          · rcases hC.uv_end with ⟨h0', _⟩ | ⟨_, h1'⟩
            · exact (h0 h0').elim
            · exact (hdllu.2.2.1 _).mpr ⟨⟨by rw [hteV.2.2.2.2.2.2.2.2]; exact hC.te_act,
                Or.inr (by rw [hteV.2.2.2.2.2.2.2.2])⟩, h1'⟩
        have hopp_eq : S.hNode.getD (S.hOpp.getD (2 * te') 0) 0 =
            S.hNode.getD (S.hOpp.getD (if S.hNode.getD (2 * te) 0 = u then 2 * te else 2 * te + 1) 0) 0 := by
          rw [hvS.2.2.2.2.2.1, hv1]
          split_ifs with h0
          · rcases hC.uv_end with ⟨_, hv0⟩ | ⟨hv0, _⟩
            · rw [hteV.2.2.2.2.2.1, hv0]
            · exact (huv_ne (h0.symm.trans hv0)).elim
          · rcases hC.uv_end with ⟨h0', _⟩ | ⟨hv0, _⟩
            · exact (h0 h0').elim
            · rw [hteV.2.2.2.2.2.2.1, hv0]
        have hheq := hdllu.2.2.2 _ h_te' _ h_te hopp_eq
        split_ifs at hheq <;> wr_omega
      · intro heq
        have hv1 : S.hNode.getD (2 * te') 0 = v := heq
        have hu1 : S.hNode.getD (2 * te' + 1) 0 = u := h2'
        have hdllu := hV.node_dll u uN.2.1 uN.2.2
        have h_te' : 2 * te' + 1 ∈ S.nodeHalfEdges u := (hdllu.2.2.1 _).mpr ⟨⟨by rw [hvS.2.2.2.2.2.2.2.2]; exact hteS,
          Or.inr (by rw [hvS.2.2.2.2.2.2.2.2])⟩, hu1⟩
        have h_te : (if S.hNode.getD (2 * te) 0 = u then 2 * te else 2 * te + 1) ∈ S.nodeHalfEdges u := by
          split_ifs with h0
          · exact (hdllu.2.2.1 _).mpr ⟨⟨by rw [hteV.2.2.2.2.2.2.2.1]; exact hC.te_act,
              Or.inl (by rw [hteV.2.2.2.2.2.2.2.1])⟩, h0⟩
          · rcases hC.uv_end with ⟨h0', _⟩ | ⟨_, h1'⟩
            · exact (h0 h0').elim
            · exact (hdllu.2.2.1 _).mpr ⟨⟨by rw [hteV.2.2.2.2.2.2.2.2]; exact hC.te_act,
                Or.inr (by rw [hteV.2.2.2.2.2.2.2.2])⟩, h1'⟩
        have hopp_eq : S.hNode.getD (S.hOpp.getD (2 * te' + 1) 0) 0 =
            S.hNode.getD (S.hOpp.getD (if S.hNode.getD (2 * te) 0 = u then 2 * te else 2 * te + 1) 0) 0 := by
          rw [hvS.2.2.2.2.2.2.1, hv1]
          split_ifs with h0
          · rcases hC.uv_end with ⟨_, hv0⟩ | ⟨hv0, _⟩
            · rw [hteV.2.2.2.2.2.1, hv0]
            · exact (huv_ne (h0.symm.trans hv0)).elim
          · rcases hC.uv_end with ⟨h0', _⟩ | ⟨hv0, _⟩
            · exact (h0 h0').elim
            · rw [hteV.2.2.2.2.2.2.1, hv0]
        have hheq := hdllu.2.2.2 _ h_te' _ h_te hopp_eq
        split_ifs at hheq <;> wr_omega
      · exact hvS.2.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, hne_ab,
      by rw [hC.hOpp_eq (2 * te') (by have := hteS.2.1; wr_omega)]; exact hvS.2.2.2.2.2.1,
      by rw [hC.hOpp_eq (2 * te' + 1) (by have := hteS.2.1; wr_omega)]; exact hvS.2.2.2.2.2.2.1,
      by rw [hC.hEdge_eq (2 * te') (by have := hteS.2.1; wr_omega)]; exact hvS.2.2.2.2.2.2.2.1,
      by rw [hC.hEdge_eq (2 * te' + 1) (by have := hteS.2.1; wr_omega)]; exact hvS.2.2.2.2.2.2.2.2⟩
    · rw [h2, hC.nodeNext_eq]; split_ifs
      · exact hv_lt
      · exact hvS.1
    · rw [h2]; split_ifs with h1
      · rw [hC.nActive_other v huv_ne.symm]; exact hv_act
      · rw [hC.nActive_other _ h1]; exact hvS.2.1
    · rw [h21, hC.nodeNext_eq]; split_ifs
      · exact hv_lt
      · exact hvS.2.2.1
    · rw [h21]; split_ifs with h1
      · rw [hC.nActive_other v huv_ne.symm]; exact hv_act
      · rw [hC.nActive_other _ h1]; exact hvS.2.2.2.1
  -- Half-edge DLL validity for all active nodes of `S'`.
  have hdll' : ∀ t < S'.capN, S'.nActive.getD t 0 = 1 →
      ValidDLL (S'.nEdgeHead.getD t 0) S'.hPrev S'.hNext (2 * S'.teNext) (S'.nodeHalfEdges t) ∧
      (S'.nodeHalfEdges t).length = S'.nDeg.getD t 0 ∧
      (∀ h, h ∈ S'.nodeHalfEdges t ↔ S'.isActiveH h ∧ S'.hNode.getD h 0 = t) ∧
      (∀ h₁ ∈ S'.nodeHalfEdges t, ∀ h₂ ∈ S'.nodeHalfEdges t,
        S'.hNode.getD (S'.hOpp.getD h₁ 0) 0 = S'.hNode.getD (S'.hOpp.getD h₂ 0) 0 → h₁ = h₂) := by
    intro t ht ha
    have htu : t ≠ u := fun h => by rw [h, hC.nActive_u] at ha; wr_omega
    have haS : S.nActive.getD t 0 = 1 := by rw [← hC.nActive_other t htu]; exact ha
    have htS : t < S.capN := hC.capN_eq ▸ ht
    by_cases htv : t = v
    · subst t
      have hmem_v := hC.dll_v.2
      have hno_par : ∀ h₁ ∈ S'.nodeHalfEdges v, ∀ h₂ ∈ S'.nodeHalfEdges v,
          S'.hNode.getD (S'.hOpp.getD h₁ 0) 0 = S'.hNode.getD (S'.hOpp.getD h₂ 0) 0 → h₁ = h₂ := by
        intro h₁ hh₁ h₂ hh₂ heq
        have ha1 := (hmem_v h₁).mp hh₁
        have ha2 := (hmem_v h₂).mp hh₂
        have ⟨hte1S, hne1⟩ := (hte'_iff _).mp ha1.1.1
        have ⟨hte2S, hne2⟩ := (hte'_iff _).mp ha2.1.1
        have h1_lt : h₁ < 2 * S.teNext := by rcases ha1.1.2 with h | h <;> have := hte1S.2.1 <;> wr_omega
        have h2_lt : h₂ < 2 * S.teNext := by rcases ha2.1.2 with h | h <;> have := hte2S.2.1 <;> wr_omega
        wr_set te₁ := S'.hEdge.getD h₁ 0
        wr_set te₂ := S'.hEdge.getD h₂ 0
        have hte1_eq : te₁ = S.hEdge.getD h₁ 0 := hC.hEdge_eq h₁ h1_lt
        have hte2_eq : te₂ = S.hEdge.getD h₂ 0 := hC.hEdge_eq h₂ h2_lt
        have hv1 := hV.te_valid te₁ hte1S
        have hv2 := hV.te_valid te₂ hte2S
        have ha1_or : h₁ = 2 * te₁ ∨ h₁ = 2 * te₁ + 1 := ha1.1.2
        have ha2_or : h₂ = 2 * te₂ ∨ h₂ = 2 * te₂ + 1 := ha2.1.2
        have hopp1_in : S.hOpp.getD h₁ 0 ∈ [2 * te₁, 2 * te₁ + 1] := by
          rcases ha1_or with h | h
          · rw [h, hv1.2.2.2.2.2.1]; simp
          · rw [h, hv1.2.2.2.2.2.2.1]; simp
        have hopp2_in : S.hOpp.getD h₂ 0 ∈ [2 * te₂, 2 * te₂ + 1] := by
          rcases ha2_or with h | h
          · rw [h, hv2.2.2.2.2.2.1]; simp
          · rw [h, hv2.2.2.2.2.2.2.1]; simp
        rw [hC.hOpp_eq h₁ h1_lt, hC.hOpp_eq h₂ h2_lt,
          hC.hNode_eq te₁ ha1.1.1 _ hopp1_in, hC.hNode_eq te₂ ha2.1.1 _ hopp2_in] at heq
        have hv1' := hte'_valid te₁ ha1.1.1
        have hv2' := hte'_valid te₂ ha2.1.1
        have hne_opp1 : S.hNode.getD (S.hOpp.getD h₁ 0) 0 ≠ u ∧ S.hNode.getD (S.hOpp.getD h₁ 0) 0 ≠ v := by
          have hne_v : S'.hNode.getD (S'.hOpp.getD h₁ 0) 0 ≠ v := by
            rcases ha1_or with h | h
            · rw [h, hv1'.2.2.2.2.2.1]; intro heq'
              have h1v : S'.hNode.getD (2 * te₁) 0 = v := by rw [← h]; exact ha1.2
              exact hv1'.2.2.2.2.1 (h1v.trans heq'.symm)
            · rw [h, hv1'.2.2.2.2.2.2.1]; intro heq'
              have h1v : S'.hNode.getD (2 * te₁ + 1) 0 = v := by rw [← h]; exact ha1.2
              exact hv1'.2.2.2.2.1 (heq'.trans h1v.symm)
          rw [hC.hOpp_eq h₁ h1_lt, hC.hNode_eq te₁ ha1.1.1 _ hopp1_in] at hne_v
          split_ifs at hne_v with hu1
          · exact (hne_v rfl).elim
          · exact ⟨hu1, hne_v⟩
        have hne_opp2 : S.hNode.getD (S.hOpp.getD h₂ 0) 0 ≠ u ∧ S.hNode.getD (S.hOpp.getD h₂ 0) 0 ≠ v := by
          have hne_v : S'.hNode.getD (S'.hOpp.getD h₂ 0) 0 ≠ v := by
            rcases ha2_or with h | h
            · rw [h, hv2'.2.2.2.2.2.1]; intro heq'
              have h2v : S'.hNode.getD (2 * te₂) 0 = v := by rw [← h]; exact ha2.2
              exact hv2'.2.2.2.2.1 (h2v.trans heq'.symm)
            · rw [h, hv2'.2.2.2.2.2.2.1]; intro heq'
              have h2v : S'.hNode.getD (2 * te₂ + 1) 0 = v := by rw [← h]; exact ha2.2
              exact hv2'.2.2.2.2.1 (heq'.trans h2v.symm)
          rw [hC.hOpp_eq h₂ h2_lt, hC.hNode_eq te₂ ha2.1.1 _ hopp2_in] at hne_v
          split_ifs at hne_v with hu2
          · exact (hne_v rfl).elim
          · exact ⟨hu2, hne_v⟩
        rw [ite_eq_right hne_opp1.1, ite_eq_right hne_opp2.1] at heq
        have h1_uv : S.hNode.getD h₁ 0 = u ∨ S.hNode.getD h₁ 0 = v := by
          have h1in : h₁ ∈ [2 * te₁, 2 * te₁ + 1] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ha1_or
          have h1n := hC.hNode_eq te₁ ha1.1.1 h₁ h1in
          rw [ha1.2] at h1n; split_ifs at h1n with hu1
          · exact Or.inl hu1
          · exact Or.inr h1n.symm
        have h2_uv : S.hNode.getD h₂ 0 = u ∨ S.hNode.getD h₂ 0 = v := by
          have h2in : h₂ ∈ [2 * te₂, 2 * te₂ + 1] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ha2_or
          have h2n := hC.hNode_eq te₂ ha2.1.1 h₂ h2in
          rw [ha2.2] at h2n; split_ifs at h2n with hu2
          · exact Or.inl hu2
          · exact Or.inr h2n.symm
        have h1_actS : S.isActiveH h₁ := ⟨hte1_eq ▸ hte1S, by rw [← hte1_eq]; exact ha1_or⟩
        have h2_actS : S.isActiveH h₂ := ⟨hte2_eq ▸ hte2S, by rw [← hte2_eq]; exact ha2_or⟩
        rcases h1_uv with h1u | h1v <;> rcases h2_uv with h2u | h2v
        · exact (hV.node_dll u uN.2.1 uN.2.2).2.2.2 h₁
            (((hV.node_dll u uN.2.1 uN.2.2).2.2.1 h₁).mpr ⟨h1_actS, h1u⟩) h₂
            (((hV.node_dll u uN.2.1 uN.2.2).2.2.1 h₂).mpr ⟨h2_actS, h2u⟩) heq
        · exfalso
          have hz_lt : S.hNode.getD (S.hOpp.getD h₁ 0) 0 < S.nodeNext ∧
              S.nActive.getD (S.hNode.getD (S.hOpp.getD h₁ 0) 0) 0 = 1 := by
            rcases ha1_or with h | h
            · rw [h, hv1.2.2.2.2.2.1]; exact ⟨hv1.2.2.1, hv1.2.2.2.1⟩
            · rw [h, hv1.2.2.2.2.2.2.1]; exact ⟨hv1.1, hv1.2.1⟩
          let zN : S.ActiveNode := ⟨S.hNode.getD (S.hOpp.getD h₁ 0) 0,
            lt_of_lt_of_le hz_lt.1 hV.nodeNext_le, hz_lt.2⟩
          have huz : S.activeTree.Adj uN zN := by
            refine ⟨fun h => hne_opp1.1 (congrArg Subtype.val h).symm, te₁, hte1S, ?_⟩
            rcases ha1_or with h | h
            · exact Or.inl ⟨by rw [← h]; exact h1u, by dsimp only [zN]; rw [h, hv1.2.2.2.2.2.1]⟩
            · exact Or.inr ⟨by dsimp only [zN]; rw [h, hv1.2.2.2.2.2.2.1], by rw [← h]; exact h1u⟩
          have hvz : S.activeTree.Adj vN zN := by
            refine ⟨fun h => hne_opp1.2 (congrArg Subtype.val h).symm, te₂, hte2S, ?_⟩
            rcases ha2_or with h | h
            · exact Or.inl ⟨by rw [← h]; exact h2v, by dsimp only [zN]; rw [heq, h, hv2.2.2.2.2.2.1]⟩
            · exact Or.inr ⟨by dsimp only [zN]; rw [heq, h, hv2.2.2.2.2.2.2.1], by rw [← h]; exact h2v⟩
          exact IsContractedGraph.no_common_nbr hV.isTree huv_adj huz hvz
        · exfalso
          have hz_lt : S.hNode.getD (S.hOpp.getD h₁ 0) 0 < S.nodeNext ∧
              S.nActive.getD (S.hNode.getD (S.hOpp.getD h₁ 0) 0) 0 = 1 := by
            rcases ha1_or with h | h
            · rw [h, hv1.2.2.2.2.2.1]; exact ⟨hv1.2.2.1, hv1.2.2.2.1⟩
            · rw [h, hv1.2.2.2.2.2.2.1]; exact ⟨hv1.1, hv1.2.1⟩
          let zN : S.ActiveNode := ⟨S.hNode.getD (S.hOpp.getD h₁ 0) 0,
            lt_of_lt_of_le hz_lt.1 hV.nodeNext_le, hz_lt.2⟩
          have hvz : S.activeTree.Adj vN zN := by
            refine ⟨fun h => hne_opp1.2 (congrArg Subtype.val h).symm, te₁, hte1S, ?_⟩
            rcases ha1_or with h | h
            · exact Or.inl ⟨by rw [← h]; exact h1v, by dsimp only [zN]; rw [h, hv1.2.2.2.2.2.1]⟩
            · exact Or.inr ⟨by dsimp only [zN]; rw [h, hv1.2.2.2.2.2.2.1], by rw [← h]; exact h1v⟩
          have huz : S.activeTree.Adj uN zN := by
            refine ⟨fun h => hne_opp1.1 (congrArg Subtype.val h).symm, te₂, hte2S, ?_⟩
            rcases ha2_or with h | h
            · exact Or.inl ⟨by rw [← h]; exact h2u, by dsimp only [zN]; rw [heq, h, hv2.2.2.2.2.2.1]⟩
            · exact Or.inr ⟨by dsimp only [zN]; rw [heq, h, hv2.2.2.2.2.2.2.1], by rw [← h]; exact h2u⟩
          exact IsContractedGraph.no_common_nbr hV.isTree huv_adj huz hvz
        · exact (hV.node_dll v vN.2.1 vN.2.2).2.2.2 h₁
            (((hV.node_dll v vN.2.1 vN.2.2).2.2.1 h₁).mpr ⟨h1_actS, h1v⟩) h₂
            (((hV.node_dll v vN.2.1 vN.2.2).2.2.1 h₂).mpr ⟨h2_actS, h2v⟩) heq
      -- Length of `S'.nodeHalfEdges v` equals `S'.nDeg.getD v 0` (bijection with `(nodeHalfEdges u \ {hu}) ∪ (nodeHalfEdges v \ {hv})`).
      have hlen_v : (S'.nodeHalfEdges v).length = S'.nDeg.getD v 0 := by
        -- Count via `neighborFinset vN'` (which has card `deg uN + deg vN - 2`).
        have hnd := hC.dll_v.1.nodup
        let toNbr' : ℕ → S'.ActiveNode := fun h =>
          if hh : h ∈ S'.nodeHalfEdges v then
            let hact := (hmem_v h).mp hh
            let hv' := hte'_valid _ hact.1.1
            have hopp : S'.hNode.getD (S'.hOpp.getD h 0) 0 < S'.nodeNext ∧
                S'.nActive.getD (S'.hNode.getD (S'.hOpp.getD h 0) 0) 0 = 1 := by
              rcases hact.1.2 with heq | heq
              · rw [heq, hv'.2.2.2.2.2.1]; exact ⟨hv'.2.2.1, hv'.2.2.2.1⟩
              · rw [heq, hv'.2.2.2.2.2.2.1]; exact ⟨hv'.1, hv'.2.1⟩
            ⟨S'.hNode.getD (S'.hOpp.getD h 0) 0, lt_of_lt_of_le hopp.1 hC.struct'.nodeNext_le, hopp.2⟩
          else vN'
        have hbij' : (S'.nodeHalfEdges v).toFinset.image toNbr' = S'.activeTree.neighborFinset vN' := by
          ext y'
          simp only [Finset.mem_image, List.mem_toFinset, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨h, hh, rfl⟩
            have hact := (hmem_v h).mp hh
            have hv' := hte'_valid _ hact.1.1
            have hval : (toNbr' h).1 = S'.hNode.getD (S'.hOpp.getD h 0) 0 := by
              simp only [toNbr', dite_eq_left hh]
            wr_set te₀ := S'.hEdge.getD h 0
            rcases hact.1.2 with heq | heq
            · have hu1 : S'.hNode.getD (2 * te₀) 0 = v := by rw [← heq]; exact hact.2
              have hopp1 : S'.hOpp.getD h 0 = 2 * te₀ + 1 := by rw [heq]; exact hv'.2.2.2.2.2.1
              have hval' : (toNbr' h).1 = S'.hNode.getD (2 * te₀ + 1) 0 := by rw [hval, hopp1]
              exact ⟨fun heq' => hv'.2.2.2.2.1 (hu1.trans ((congrArg Subtype.val heq').trans hval')),
                te₀, hact.1.1, Or.inl ⟨hu1, hval'.symm⟩⟩
            · have hv1 : S'.hNode.getD (2 * te₀ + 1) 0 = v := by rw [← heq]; exact hact.2
              have hopp1 : S'.hOpp.getD h 0 = 2 * te₀ := by rw [heq]; exact hv'.2.2.2.2.2.2.1
              have hval' : (toNbr' h).1 = S'.hNode.getD (2 * te₀) 0 := by rw [hval, hopp1]
              exact ⟨fun heq' => hv'.2.2.2.2.1 (hval'.symm.trans ((congrArg Subtype.val heq').symm.trans hv1.symm)),
                te₀, hact.1.1, Or.inr ⟨hval'.symm, hv1⟩⟩
          · rintro ⟨_, te', hte', ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩⟩
            · have hv' := hte'_valid te' hte'
              have h2t : 2 * te' ∈ S'.nodeHalfEdges v := (hmem_v _).mpr
                ⟨⟨by rw [hv'.2.2.2.2.2.2.2.1]; exact hte', Or.inl (by rw [hv'.2.2.2.2.2.2.2.1])⟩, hu1⟩
              exact ⟨2 * te', h2t, Subtype.ext (by simp only [toNbr', dite_eq_left h2t, hv'.2.2.2.2.2.1, hv1])⟩
            · have hv' := hte'_valid te' hte'
              have h2t : 2 * te' + 1 ∈ S'.nodeHalfEdges v := (hmem_v _).mpr
                ⟨⟨by rw [hv'.2.2.2.2.2.2.2.2]; exact hte', Or.inr (by rw [hv'.2.2.2.2.2.2.2.2])⟩, hv1⟩
              exact ⟨2 * te' + 1, h2t, Subtype.ext (by simp only [toNbr', dite_eq_left h2t, hv'.2.2.2.2.2.2.1, hu1])⟩
        have hinj' : Set.InjOn toNbr' (S'.nodeHalfEdges v).toFinset := by
          intro h₁ hh₁ h₂ hh₂ heq
          rw [Finset.mem_coe, List.mem_toFinset] at hh₁ hh₂
          have hval := congrArg Subtype.val heq
          simp only [toNbr', dite_eq_left hh₁, dite_eq_left hh₂] at hval
          exact hno_par h₁ hh₁ h₂ hh₂ hval
        -- Also `S.nDeg.getD u 0 = S.activeTree.degree uN` and `S.nDeg.getD v 0 = S.activeTree.degree vN`.
        have hdeg_eq_S : ∀ x : S.ActiveNode, S.nDeg.getD x.1 0 = S.activeTree.degree x := fun x => by
          have hd := hV.node_dll x.1 x.2.1 x.2.2
          let fn : ℕ → S.ActiveNode := fun h =>
            if hh : h ∈ S.nodeHalfEdges x.1 then
              let hact := (hd.2.2.1 h).mp hh
              let hvS := hV.te_valid _ hact.1.1
              have hopp : S.hNode.getD (S.hOpp.getD h 0) 0 < S.nodeNext ∧
                  S.nActive.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 = 1 := by
                rcases hact.1.2 with heq | heq
                · rw [heq, hvS.2.2.2.2.2.1]; exact ⟨hvS.2.2.1, hvS.2.2.2.1⟩
                · rw [heq, hvS.2.2.2.2.2.2.1]; exact ⟨hvS.1, hvS.2.1⟩
              ⟨S.hNode.getD (S.hOpp.getD h 0) 0, lt_of_lt_of_le hopp.1 hV.nodeNext_le, hopp.2⟩
            else x
          have hbijS : (S.nodeHalfEdges x.1).toFinset.image fn = S.activeTree.neighborFinset x := by
            ext y
            simp only [Finset.mem_image, List.mem_toFinset, SimpleGraph.mem_neighborFinset]
            constructor
            · rintro ⟨h, hh, rfl⟩
              have hact := (hd.2.2.1 h).mp hh
              have hvS := hV.te_valid _ hact.1.1
              have hval : (fn h).1 = S.hNode.getD (S.hOpp.getD h 0) 0 := by simp only [fn, dite_eq_left hh]
              wr_set te₀ := S.hEdge.getD h 0
              rcases hact.1.2 with heq | heq
              · have hu1 : S.hNode.getD (2 * te₀) 0 = x.1 := by rw [← heq]; exact hact.2
                have hopp1 : S.hOpp.getD h 0 = 2 * te₀ + 1 := by rw [heq]; exact hvS.2.2.2.2.2.1
                have hval' : (fn h).1 = S.hNode.getD (2 * te₀ + 1) 0 := by rw [hval, hopp1]
                exact ⟨fun heq' => hvS.2.2.2.2.1 (hu1.trans ((congrArg Subtype.val heq').trans hval')),
                  te₀, hact.1.1, Or.inl ⟨hu1, hval'.symm⟩⟩
              · have hv1 : S.hNode.getD (2 * te₀ + 1) 0 = x.1 := by rw [← heq]; exact hact.2
                have hopp1 : S.hOpp.getD h 0 = 2 * te₀ := by rw [heq]; exact hvS.2.2.2.2.2.2.1
                have hval' : (fn h).1 = S.hNode.getD (2 * te₀) 0 := by rw [hval, hopp1]
                exact ⟨fun heq' => hvS.2.2.2.2.1 (hval'.symm.trans ((congrArg Subtype.val heq').symm.trans hv1.symm)),
                  te₀, hact.1.1, Or.inr ⟨hval'.symm, hv1⟩⟩
            · rintro ⟨_, te', hte', ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩⟩
              · have hvS := hV.te_valid te' hte'
                have h2t : 2 * te' ∈ S.nodeHalfEdges x.1 := (hd.2.2.1 _).mpr
                  ⟨⟨by rw [hvS.2.2.2.2.2.2.2.1]; exact hte', Or.inl (by rw [hvS.2.2.2.2.2.2.2.1])⟩, hu1⟩
                exact ⟨2 * te', h2t, Subtype.ext (by simp only [fn, dite_eq_left h2t, hvS.2.2.2.2.2.1, hv1])⟩
              · have hvS := hV.te_valid te' hte'
                have h2t : 2 * te' + 1 ∈ S.nodeHalfEdges x.1 := (hd.2.2.1 _).mpr
                  ⟨⟨by rw [hvS.2.2.2.2.2.2.2.2]; exact hte', Or.inr (by rw [hvS.2.2.2.2.2.2.2.2])⟩, hv1⟩
                exact ⟨2 * te' + 1, h2t, Subtype.ext (by simp only [fn, dite_eq_left h2t, hvS.2.2.2.2.2.2.1, hu1])⟩
          have hinjS : Set.InjOn fn (S.nodeHalfEdges x.1).toFinset := by
            intro h₁ hh₁ h₂ hh₂ heq
            rw [Finset.mem_coe, List.mem_toFinset] at hh₁ hh₂
            have hval := congrArg Subtype.val heq
            simp only [fn, dite_eq_left hh₁, dite_eq_left hh₂] at hval
            exact hd.2.2.2 h₁ hh₁ h₂ hh₂ hval
          rw [← hd.2.1, ← List.toFinset_card_of_nodup hd.1.nodup,
            ← Finset.card_image_of_injOn hinjS, hbijS, SimpleGraph.card_neighborFinset_eq_degree]
        rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_image_of_injOn hinj', hbij',
          SimpleGraph.card_neighborFinset_eq_degree, hdeg_vN', hC.nDeg_v,
          hdeg_eq_S uN, hdeg_eq_S vN]
        wr_omega
      exact ⟨hC.dll_v.1, hlen_v, hmem_v, hno_par⟩
    · have ⟨hlist_eq, hdll_t⟩ := hC.dll_other t htS haS htu htv
      have hdS := hV.node_dll t htS haS
      refine ⟨hdll_t, by rw [hlist_eq, hC.nDeg_other t htu htv]; exact hdS.2.1, ?_, ?_⟩
      · intro h
        rw [hlist_eq, hdS.2.2.1]
        constructor
        · rintro ⟨⟨hteS, hor⟩, hnt⟩
          have hne_te : S.hEdge.getD h 0 ≠ te := fun heq => by
            have hvS := hV.te_valid _ hteS
            rcases hor with h0 | h0 <;> rcases hC.uv_end with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
            · rw [h0, heq, hu0] at hnt; exact htu hnt.symm
            · rw [h0, heq, hv0] at hnt; exact htv hnt.symm
            · rw [h0, heq, hv0] at hnt; exact htv hnt.symm
            · rw [h0, heq, hu0] at hnt; exact htu hnt.symm
          have hlt : h < 2 * S.teNext := by rcases hor with h0 | h0 <;> have := hteS.2.1 <;> wr_omega
          have heqE := hC.hEdge_eq h hlt
          have hte' : S'.isActiveTE (S'.hEdge.getD h 0) := by rw [heqE]; exact (hte'_iff _).mpr ⟨hteS, hne_te⟩
          have hin : h ∈ [2 * S'.hEdge.getD h 0, 2 * S'.hEdge.getD h 0 + 1] := by
            rw [heqE]; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hor
          exact ⟨⟨hte', by rwa [heqE]⟩, by rw [hC.hNode_eq _ hte' h hin, hnt, ite_eq_right htu]⟩
        · rintro ⟨⟨hte', hor⟩, hnt⟩
          have ⟨hteS, hne_te⟩ := (hte'_iff _).mp hte'
          have hlt : h < 2 * S.teNext := by rcases hor with h0 | h0 <;> have := hteS.2.1 <;> wr_omega
          have heqE := hC.hEdge_eq h hlt
          have hin : h ∈ [2 * S'.hEdge.getD h 0, 2 * S'.hEdge.getD h 0 + 1] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hor
          have hn := hC.hNode_eq _ hte' h hin
          rw [hnt] at hn
          have hntS : S.hNode.getD h 0 = t := by
            split_ifs at hn with hu1
            · exact (htv hn).elim
            · exact hn.symm
          exact ⟨⟨heqE ▸ hteS, by rw [← heqE]; exact hor⟩, hntS⟩
      · intro h₁ hh₁ h₂ hh₂ heq
        rw [hlist_eq] at hh₁ hh₂
        have ha1 := (hdS.2.2.1 h₁).mp hh₁
        have ha2 := (hdS.2.2.1 h₂).mp hh₂
        have h1_lt : h₁ < 2 * S.teNext := by rcases ha1.1.2 with h | h <;> have := ha1.1.1.2.1 <;> wr_omega
        have h2_lt : h₂ < 2 * S.teNext := by rcases ha2.1.2 with h | h <;> have := ha2.1.1.2.1 <;> wr_omega
        wr_set te₁ := S.hEdge.getD h₁ 0
        wr_set te₂ := S.hEdge.getD h₂ 0
        have ha1_or : h₁ = 2 * te₁ ∨ h₁ = 2 * te₁ + 1 := ha1.1.2
        have ha2_or : h₂ = 2 * te₂ ∨ h₂ = 2 * te₂ + 1 := ha2.1.2
        have hte1_eq : S'.hEdge.getD h₁ 0 = te₁ := hC.hEdge_eq h₁ h1_lt
        have hte2_eq : S'.hEdge.getD h₂ 0 = te₂ := hC.hEdge_eq h₂ h2_lt
        have hte1' : S'.isActiveTE te₁ := by
          refine (hte'_iff te₁).mpr ⟨ha1.1.1, fun heq' => ?_⟩
          rcases ha1_or with h0 | h0 <;> rcases hC.uv_end with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
          · exact htu (ha1.2.symm.trans (by rw [h0, heq', hu0]))
          · exact htv (ha1.2.symm.trans (by rw [h0, heq', hv0]))
          · exact htv (ha1.2.symm.trans (by rw [h0, heq', hv0]))
          · exact htu (ha1.2.symm.trans (by rw [h0, heq', hu0]))
        have hte2' : S'.isActiveTE te₂ := by
          refine (hte'_iff te₂).mpr ⟨ha2.1.1, fun heq' => ?_⟩
          rcases ha2_or with h0 | h0 <;> rcases hC.uv_end with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
          · exact htu (ha2.2.symm.trans (by rw [h0, heq', hu0]))
          · exact htv (ha2.2.symm.trans (by rw [h0, heq', hv0]))
          · exact htv (ha2.2.symm.trans (by rw [h0, heq', hv0]))
          · exact htu (ha2.2.symm.trans (by rw [h0, heq', hu0]))
        have hv1S := hV.te_valid te₁ ha1.1.1
        have hv2S := hV.te_valid te₂ ha2.1.1
        have hopp1_in : S.hOpp.getD h₁ 0 ∈ [2 * te₁, 2 * te₁ + 1] := by
          rcases ha1_or with h | h
          · rw [h, hv1S.2.2.2.2.2.1]; simp
          · rw [h, hv1S.2.2.2.2.2.2.1]; simp
        have hopp2_in : S.hOpp.getD h₂ 0 ∈ [2 * te₂, 2 * te₂ + 1] := by
          rcases ha2_or with h | h
          · rw [h, hv2S.2.2.2.2.2.1]; simp
          · rw [h, hv2S.2.2.2.2.2.2.1]; simp
        rw [hC.hOpp_eq h₁ h1_lt, hC.hOpp_eq h₂ h2_lt,
          hC.hNode_eq te₁ hte1' _ hopp1_in, hC.hNode_eq te₂ hte2' _ hopp2_in] at heq
        split_ifs at heq with hu1 hu2 hu2
        · exact hdS.2.2.2 h₁ hh₁ h₂ hh₂ (hu1.trans hu2.symm)
        · exfalso
          let tN : S.ActiveNode := ⟨t, htS, haS⟩
          have htu_adj : S.activeTree.Adj uN tN := by
            refine ⟨fun h => htu (congrArg Subtype.val h).symm, te₁, ha1.1.1, ?_⟩
            rcases ha1_or with h | h
            · exact Or.inr ⟨by rw [← h]; exact ha1.2, by dsimp only [uN]; rw [← hu1, h, hv1S.2.2.2.2.2.1]⟩
            · exact Or.inl ⟨by dsimp only [uN]; rw [← hu1, h, hv1S.2.2.2.2.2.2.1], by rw [← h]; exact ha1.2⟩
          have htv_adj : S.activeTree.Adj vN tN := by
            refine ⟨fun h => htv (congrArg Subtype.val h).symm, te₂, ha2.1.1, ?_⟩
            rcases ha2_or with h | h
            · exact Or.inr ⟨by rw [← h]; exact ha2.2, by dsimp only [vN]; rw [heq, h, hv2S.2.2.2.2.2.1]⟩
            · exact Or.inl ⟨by dsimp only [vN]; rw [heq, h, hv2S.2.2.2.2.2.2.1], by rw [← h]; exact ha2.2⟩
          exact IsContractedGraph.no_common_nbr hV.isTree huv_adj htu_adj htv_adj
        · exfalso
          let tN : S.ActiveNode := ⟨t, htS, haS⟩
          have htv_adj : S.activeTree.Adj vN tN := by
            refine ⟨fun h => htv (congrArg Subtype.val h).symm, te₁, ha1.1.1, ?_⟩
            rcases ha1_or with h | h
            · exact Or.inr ⟨by rw [← h]; exact ha1.2, by dsimp only [vN]; rw [← heq, h, hv1S.2.2.2.2.2.1]⟩
            · exact Or.inl ⟨by dsimp only [vN]; rw [← heq, h, hv1S.2.2.2.2.2.2.1], by rw [← h]; exact ha1.2⟩
          have htu_adj : S.activeTree.Adj uN tN := by
            refine ⟨fun h => htu (congrArg Subtype.val h).symm, te₂, ha2.1.1, ?_⟩
            rcases ha2_or with h | h
            · exact Or.inr ⟨by rw [← h]; exact ha2.2, by dsimp only [uN]; rw [← hu2, h, hv2S.2.2.2.2.2.1]⟩
            · exact Or.inl ⟨by dsimp only [uN]; rw [← hu2, h, hv2S.2.2.2.2.2.2.1], by rw [← h]; exact ha2.2⟩
          exact IsContractedGraph.no_common_nbr hV.isTree huv_adj htu_adj htv_adj
        · exact hdS.2.2.2 h₁ hh₁ h₂ hh₂ heq
  -- Adhesion SLL preservation for surviving edges `te' ≠ te`.
  have hadh_slots_eq : ∀ te', S'.isActiveTE te' → S'.teAdhSlots te' = S.teAdhSlots te' := by
    intro te' hte'
    have ⟨hteS, hne_te⟩ := (hte'_iff te').mp hte'
    have hsllS := (hV.adh_sll te' hteS).1
    have hhd := (hC.adh_eq te' hne_te).1
    have hsll' : ValidSLL (S'.teAdhHead.getD te' 0) S'.aNext S.adhNext (S.teAdhSlots te') := by
      rw [hhd]
      exact hsllS.congr_nxt fun s hs => (hC.aPool_eq s (hsllS.bounds s hs).2).2
    unfold SBDState.teAdhSlots
    rw [hC.capA_eq]
    have hlen_le : (S.teAdhSlots te').length ≤ S.capA := by
      have h1 : (S.teAdhSlots te').toFinset.card = (S.teAdhSlots te').length :=
        List.toFinset_card_of_nodup hsllS.nodup
      have h2 : (S.teAdhSlots te').toFinset ⊆ Finset.range S.capA := fun s hs =>
        Finset.mem_range.mpr (lt_of_lt_of_le (hsllS.bounds s (List.mem_toFinset.mp hs)).2 hV.adhNext_le)
      have h3 : (S.teAdhSlots te').toFinset.card ≤ S.capA :=
        (Finset.card_le_card h2).trans (by simp)
      wr_omega
    have hwalk : ∀ (k : ℕ) (l : List ℕ) (hd : ℕ), ValidSLL hd S'.aNext S.adhNext l → l.length ≤ k →
        slotWalk S'.aNext k hd = l := by
      intro k
      induction k with
      | zero =>
        intro l hd hs hle
        cases l with
        | nil => rfl
        | cons _ _ => simp at hle
      | succ k ih =>
        intro l hd hs hle
        cases l with
        | nil => rw [hs.head_eq]; rfl
        | cons s rest =>
          have hhd_s : hd = s := hs.head_eq
          have hs_pos : 1 ≤ s := (hs.bounds s List.mem_cons_self).1
          rw [hhd_s]
          cases hs_eq : s with
          | zero => wr_omega
          | succ s' =>
            simp only [slotWalk]
            rw [← hs_eq, ih rest (S'.aNext.getD s 0) hs.tail (by simp at hle; wr_omega)]
    exact hwalk S.capA (S.teAdhSlots te') (S'.teAdhHead.getD te' 0) hsll' hlen_le
  -- Leaf flag and supercubicity on `S'`.
  have hleaf_flag' : ∀ x' : S'.ActiveNode,
      (S'.nIsLeaf.getD x'.1 0 = 1 ↔ S'.activeTree.degree x' ≤ 1) ∧
      (S'.nIsLeaf.getD x'.1 0 = 0 ∨ S'.nIsLeaf.getD x'.1 0 = 1) := by
    intro x'
    obtain ⟨x, rfl⟩ := hπ_surj x'
    by_cases hxu : x = uN
    · subst x; rw [hπ_u, hdeg_vN']
      have h1 : S'.nIsLeaf.getD vN'.1 0 = 0 := by rw [hC.nIsLeaf_eq v huv_ne.symm]; exact hv_int
      exact ⟨by rw [h1]; wr_omega, Or.inl h1⟩
    · by_cases hxv : x = vN
      · subst x; rw [hπ_v, hdeg_vN']
        have h1 : S'.nIsLeaf.getD vN'.1 0 = 0 := by rw [hC.nIsLeaf_eq v huv_ne.symm]; exact hv_int
        exact ⟨by rw [h1]; wr_omega, Or.inl h1⟩
      · have hxne_u : x.1 ≠ u := fun h => hxu (Subtype.ext h)
        have hval_x : (π x).1 = x.1 := by rw [hπ_val, ite_eq_right hxne_u]
        rw [hdeg_other x hxu hxv, hval_x, hC.nIsLeaf_eq x.1 hxne_u]
        exact hV.leaf_flag x
  have hsuper' : ∀ x' : S'.ActiveNode, S'.activeTree.degree x' ≤ 1 ∨ 3 ≤ S'.activeTree.degree x' := by
    intro x'
    obtain ⟨x, rfl⟩ := hπ_surj x'
    by_cases hxu : x = uN
    · subst x; rw [hπ_u, hdeg_vN']; right; wr_omega
    · by_cases hxv : x = vN
      · subst x; rw [hπ_v, hdeg_vN']; right; wr_omega
      · rw [hdeg_other x hxu hxv]; exact hV.supercubic x
  -- Assemble `hV' : S'.Valid G`.
  have hV' : S'.Valid G := by
    refine ⟨hC.struct', hS'_root_lt, hS'_root_act, hS'_active_lt, ?_, hte'_valid, hdll', hTree',
      hleaf_flag', hsuper', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hC.arena_verts_lt, ?_, ?_, ?_⟩
    · intro t ht
      by_cases htu : t = u
      · subst t; exact Or.inl hC.nActive_u
      · rw [hC.nActive_other t htu]; exact hV.active_bin t (hC.capN_eq ▸ ht)
    · -- leaf_mem
      intro x' hx'
      obtain ⟨x, rfl⟩ := hπ_surj x'
      have hxu : x ≠ uN := fun h => by subst h; rw [hπ_u, hdeg_vN'] at hx'; wr_omega
      have hxv : x ≠ vN := fun h => by subst h; rw [hπ_v, hdeg_vN'] at hx'; wr_omega
      have hxne_u : x.1 ≠ u := fun h => hxu (Subtype.ext h)
      have hval_x : (π x).1 = x.1 := by rw [hπ_val, ite_eq_right hxne_u]
      rw [hval_x, hC.nLeafEdge_eq x.1 hxne_u]
      exact hV.leaf_mem x (by rwa [← hdeg_other x hxu hxv])
    · -- leaf_inj
      intro x' y' hx' hy' heq
      obtain ⟨x, rfl⟩ := hπ_surj x'
      obtain ⟨y, rfl⟩ := hπ_surj y'
      have hxu : x ≠ uN := fun h => by subst h; rw [hπ_u, hdeg_vN'] at hx'; wr_omega
      have hxv : x ≠ vN := fun h => by subst h; rw [hπ_v, hdeg_vN'] at hx'; wr_omega
      have hyu : y ≠ uN := fun h => by subst h; rw [hπ_u, hdeg_vN'] at hy'; wr_omega
      have hyv : y ≠ vN := fun h => by subst h; rw [hπ_v, hdeg_vN'] at hy'; wr_omega
      have hval_x : (π x).1 = x.1 := by rw [hπ_val, ite_eq_right (fun h => hxu (Subtype.ext h))]
      have hval_y : (π y).1 = y.1 := by rw [hπ_val, ite_eq_right (fun h => hyu (Subtype.ext h))]
      rw [hval_x, hval_y, hC.nLeafEdge_eq x.1 (fun h => hxu (Subtype.ext h)),
        hC.nLeafEdge_eq y.1 (fun h => hyu (Subtype.ext h))] at heq
      exact congrArg π (hV.leaf_inj x y (by rwa [← hdeg_other x hxu hxv])
        (by rwa [← hdeg_other y hyu hyv]) heq)
    · -- leaf_surj
      intro e he
      obtain ⟨x, hx, hxe⟩ := hV.leaf_surj e he
      have hxu : x ≠ uN := fun h => by subst h; wr_omega
      have hxv : x ≠ vN := fun h => by subst h; wr_omega
      have hval_x : (π x).1 = x.1 := by rw [hπ_val, ite_eq_right (fun h => hxu (Subtype.ext h))]
      exact ⟨π x, by rw [hdeg_other x hxu hxv]; exact hx,
        by rw [hval_x, hC.nLeafEdge_eq x.1 (fun h => hxu (Subtype.ext h))]; exact hxe⟩
    · -- par_root
      rw [hC.root_eq]
      split_ifs with hr
      · rw [hC.par_v, ite_eq_left hr]
      · by_cases hrv : S.root = v
        · rw [hrv, hC.par_v, ite_eq_right hr]
          have hp0 : S.nParEdge.getD v 0 = 0 := hrv ▸ hV.par_root
          have hte_pos := hC.te_act.1
          rw [ite_eq_right (by wr_omega : S.nParEdge.getD v 0 ≠ te)]; exact hp0
        · rw [hC.par_other S.root hr hrv]; exact hV.par_root
    · -- par_nonroot
      intro x' hx'
      let rS : S.ActiveNode := ⟨S.root, lt_of_lt_of_le hV.root_lt hV.nodeNext_le, hV.root_active⟩
      let rS' : S'.ActiveNode := ⟨S'.root, lt_of_lt_of_le hS'_root_lt hC.struct'.nodeNext_le, hS'_root_act⟩
      have hr_map : π rS = rS' := by
        apply Subtype.ext; rw [hπ_val]; dsimp only [rS, rS']; rw [hC.root_eq]
      by_cases hxv : x'.1 = v
      · have hrv_ne : S.root ≠ u := fun h => hx' (by rw [hxv, hC.root_eq, ite_eq_left h])
        have hrv_ne2 : S.root ≠ v := fun h => hx' (by rw [hxv, hC.root_eq, ite_eq_right hrv_ne, h])
        have hx_eq : x' = vN' := Subtype.ext hxv
        rw [hxv, hC.par_v, ite_eq_right hrv_ne]
        split_ifs with hpv
        · -- `v`'s old parent was `u` (via `te`), so new parent edge is `nParEdge[u]`!
          obtain ⟨hte_u, p, hup, hend, hbr⟩ := hV.par_nonroot uN (Ne.symm hrv_ne)
          have hne_te : S.nParEdge.getD u 0 ≠ te := by
            intro heq
            -- Then `p = vN`, so `rS ∈ treeBranch uN vN` AND from `v`'s parent `te`, `rS ∈ treeBranch vN uN`!
            obtain ⟨_, pv, hvp, hendv, hbrv⟩ := hV.par_nonroot vN (Ne.symm hrv_ne2)
            rw [hpv] at hendv
            have hpv_eq : pv = uN := by
              apply Subtype.ext
              rcases hendv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hC.uv_end with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
              · exact (huv_ne (hu0.symm.trans h1)).elim
              · exact h2.symm.trans hu0
              · exact h1.symm.trans hu0
              · exact (huv_ne (hu0.symm.trans h2)).elim
            have hp_eq : p = vN := by
              apply Subtype.ext
              rw [heq] at hend
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hC.uv_end with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
              · exact h2.symm.trans hv0
              · exact (huv_ne (h1.symm.trans hv0)).elim
              · exact (huv_ne (h2.symm.trans hv0)).elim
              · exact h1.symm.trans hv0
            rw [hpv_eq] at hbrv; rw [hp_eq] at hbr
            exact notMem_treeBranch_symm hbr hbrv
          have hte_u' : S'.isActiveTE (S.nParEdge.getD u 0) := (hte'_iff _).mpr ⟨hte_u, hne_te⟩
          have hpne : π uN ≠ π p := fun heq => by
            rcases hπ_inj uN p heq with rfl | ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact hup.ne rfl
            · -- `p = vN`, contradicting `hne_te` via no parallel edges!
              have hte_eq : S.nParEdge.getD u 0 = te := by
                have hdllu := hV.node_dll u uN.2.1 uN.2.2
                have hvS := hV.te_valid _ hte_u
                have h1 : (if S.hNode.getD (2 * te) 0 = u then 2 * te else 2 * te + 1) ∈ S.nodeHalfEdges u := by
                  split_ifs with h0
                  · exact (hdllu.2.2.1 _).mpr ⟨⟨by rw [hteV.2.2.2.2.2.2.2.1]; exact hC.te_act,
                      Or.inl (by rw [hteV.2.2.2.2.2.2.2.1])⟩, h0⟩
                  · rcases hC.uv_end with ⟨h0', _⟩ | ⟨_, h1'⟩
                    · exact (h0 h0').elim
                    · exact (hdllu.2.2.1 _).mpr ⟨⟨by rw [hteV.2.2.2.2.2.2.2.2]; exact hC.te_act,
                        Or.inr (by rw [hteV.2.2.2.2.2.2.2.2])⟩, h1'⟩
                have h2 : (if S.hNode.getD (2 * S.nParEdge.getD u 0) 0 = u then 2 * S.nParEdge.getD u 0
                    else 2 * S.nParEdge.getD u 0 + 1) ∈ S.nodeHalfEdges u := by
                  split_ifs with h0
                  · exact (hdllu.2.2.1 _).mpr ⟨⟨by rw [hvS.2.2.2.2.2.2.2.1]; exact hte_u,
                      Or.inl (by rw [hvS.2.2.2.2.2.2.2.1])⟩, h0⟩
                  · rcases hend with ⟨h0', _⟩ | ⟨_, h1'⟩
                    · exact (h0 h0').elim
                    · exact (hdllu.2.2.1 _).mpr ⟨⟨by rw [hvS.2.2.2.2.2.2.2.2]; exact hte_u,
                        Or.inr (by rw [hvS.2.2.2.2.2.2.2.2])⟩, h1'⟩
                have hopp : S.hNode.getD (S.hOpp.getD (if S.hNode.getD (2 * te) 0 = u then 2 * te else 2 * te + 1) 0) 0 =
                    S.hNode.getD (S.hOpp.getD (if S.hNode.getD (2 * S.nParEdge.getD u 0) 0 = u then 2 * S.nParEdge.getD u 0
                    else 2 * S.nParEdge.getD u 0 + 1) 0) 0 := by
                  by_cases h0 : S.hNode.getD (2 * te) 0 = u <;>
                    by_cases h0' : S.hNode.getD (2 * S.nParEdge.getD u 0) 0 = u
                  · rw [ite_eq_left h0, ite_eq_left h0', hteV.2.2.2.2.2.1, hvS.2.2.2.2.2.1]
                    rcases hC.uv_end with ⟨_, hv0⟩ | ⟨hv0, _⟩
                    · rcases hend with ⟨_, hp0⟩ | ⟨hp0, _⟩
                      · rw [hv0, hp0]
                      · exact (huv_ne (h0'.symm.trans hp0)).elim
                    · exact (huv_ne (h0.symm.trans hv0)).elim
                  · rw [ite_eq_left h0, ite_eq_right h0', hteV.2.2.2.2.2.1, hvS.2.2.2.2.2.2.1]
                    rcases hC.uv_end with ⟨_, hv0⟩ | ⟨hv0, _⟩
                    · rcases hend with ⟨h0'', _⟩ | ⟨hp0, _⟩
                      · exact (h0' h0'').elim
                      · rw [hv0, hp0]
                    · exact (huv_ne (h0.symm.trans hv0)).elim
                  · rw [ite_eq_right h0, ite_eq_left h0', hteV.2.2.2.2.2.2.1, hvS.2.2.2.2.2.1]
                    rcases hC.uv_end with ⟨h0'', _⟩ | ⟨hv0, _⟩
                    · exact (h0 h0'').elim
                    · rcases hend with ⟨_, hp0⟩ | ⟨hp0, _⟩
                      · rw [hv0, hp0]
                      · exact (huv_ne (h0'.symm.trans hp0)).elim
                  · rw [ite_eq_right h0, ite_eq_right h0', hteV.2.2.2.2.2.2.1, hvS.2.2.2.2.2.2.1]
                    rcases hC.uv_end with ⟨h0'', _⟩ | ⟨hv0, _⟩
                    · exact (h0 h0'').elim
                    · rcases hend with ⟨h0''', _⟩ | ⟨hp0, _⟩
                      · exact (h0' h0''').elim
                      · rw [hv0, hp0]
                have hheq := hdllu.2.2.2 _ h1 _ h2 hopp
                split_ifs at hheq <;> wr_omega
              exact hne_te hte_eq
            · exact huv_ne (congrArg Subtype.val h1)
          refine ⟨hte_u', π p, by rw [hx_eq, ← hπ_u]; exact hCG.adj_of_ne hup hpne, ?_, ?_⟩
          · have h2 := hC.hNode_eq _ hte_u' (2 * S.nParEdge.getD u 0) (by simp)
            have h21 := hC.hNode_eq _ hte_u' (2 * S.nParEdge.getD u 0 + 1) (by simp)
            rcases hend with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact Or.inl ⟨by rw [h2, h1, ite_eq_left rfl], by rw [h21, h2', hπ_val]⟩
            · exact Or.inr ⟨by rw [h2, h1, hπ_val], by rw [h21, h2', ite_eq_left rfl]⟩
          · change rS' ∈ treeBranch S'.activeTree x' (π p)
            rw [hx_eq, ← hπ_u, ← hr_map]
            exact (hCG.mem_treeBranch_iff hV.isTree hup hpne rS).mpr hbr
        · -- `v`'s old parent edge was NOT `te`, so it stays `nParEdge[v]`!
          obtain ⟨hte_v, p, hvp, hend, hbr⟩ := hV.par_nonroot vN (Ne.symm hrv_ne2)
          have hte_v' : S'.isActiveTE (S.nParEdge.getD v 0) := (hte'_iff _).mpr ⟨hte_v, hpv⟩
          have hpne : π vN ≠ π p := fun heq => by
            rcases hπ_inj vN p heq with rfl | ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact hvp.ne rfl
            · exact huv_ne (congrArg Subtype.val h1).symm
            · -- `p = uN`, so edge is `te`, contradicting `hpv`!
              have hdllv := hV.node_dll v vN.2.1 vN.2.2
              have hvS := hV.te_valid _ hte_v
              have h1 : (if S.hNode.getD (2 * te) 0 = v then 2 * te else 2 * te + 1) ∈ S.nodeHalfEdges v := by
                split_ifs with h0
                · exact (hdllv.2.2.1 _).mpr ⟨⟨by rw [hteV.2.2.2.2.2.2.2.1]; exact hC.te_act,
                    Or.inl (by rw [hteV.2.2.2.2.2.2.2.1])⟩, h0⟩
                · rcases hC.uv_end with ⟨_, h1'⟩ | ⟨h0', _⟩
                  · exact (hdllv.2.2.1 _).mpr ⟨⟨by rw [hteV.2.2.2.2.2.2.2.2]; exact hC.te_act,
                      Or.inr (by rw [hteV.2.2.2.2.2.2.2.2])⟩, h1'⟩
                  · exact (h0 h0').elim
              have h2 : (if S.hNode.getD (2 * S.nParEdge.getD v 0) 0 = v then 2 * S.nParEdge.getD v 0
                  else 2 * S.nParEdge.getD v 0 + 1) ∈ S.nodeHalfEdges v := by
                split_ifs with h0
                · exact (hdllv.2.2.1 _).mpr ⟨⟨by rw [hvS.2.2.2.2.2.2.2.1]; exact hte_v,
                    Or.inl (by rw [hvS.2.2.2.2.2.2.2.1])⟩, h0⟩
                · rcases hend with ⟨h0', _⟩ | ⟨_, h1'⟩
                  · exact (h0 h0').elim
                  · exact (hdllv.2.2.1 _).mpr ⟨⟨by rw [hvS.2.2.2.2.2.2.2.2]; exact hte_v,
                      Or.inr (by rw [hvS.2.2.2.2.2.2.2.2])⟩, h1'⟩
              have hopp : S.hNode.getD (S.hOpp.getD (if S.hNode.getD (2 * te) 0 = v then 2 * te else 2 * te + 1) 0) 0 =
                  S.hNode.getD (S.hOpp.getD (if S.hNode.getD (2 * S.nParEdge.getD v 0) 0 = v then 2 * S.nParEdge.getD v 0
                  else 2 * S.nParEdge.getD v 0 + 1) 0) 0 := by
                by_cases h0 : S.hNode.getD (2 * te) 0 = v <;>
                  by_cases h0' : S.hNode.getD (2 * S.nParEdge.getD v 0) 0 = v
                · rw [ite_eq_left h0, ite_eq_left h0', hteV.2.2.2.2.2.1, hvS.2.2.2.2.2.1]
                  rcases hC.uv_end with ⟨hu0, _⟩ | ⟨_, hu0⟩
                  · exact (huv_ne (hu0.symm.trans h0)).elim
                  · rcases hend with ⟨_, hp0⟩ | ⟨hp0, _⟩
                    · rw [hu0, hp0]
                    · exact (huv_ne (hp0.symm.trans h0')).elim
                · rw [ite_eq_left h0, ite_eq_right h0', hteV.2.2.2.2.2.1, hvS.2.2.2.2.2.2.1]
                  rcases hC.uv_end with ⟨hu0, _⟩ | ⟨_, hu0⟩
                  · exact (huv_ne (hu0.symm.trans h0)).elim
                  · rcases hend with ⟨h0'', _⟩ | ⟨hp0, _⟩
                    · exact (h0' h0'').elim
                    · rw [hu0, hp0]
                · rw [ite_eq_right h0, ite_eq_left h0', hteV.2.2.2.2.2.2.1, hvS.2.2.2.2.2.1]
                  rcases hC.uv_end with ⟨hu0, _⟩ | ⟨h0'', _⟩
                  · rcases hend with ⟨_, hp0⟩ | ⟨hp0, _⟩
                    · rw [hu0, hp0]
                    · exact (huv_ne (hp0.symm.trans h0')).elim
                  · exact (h0 h0'').elim
                · rw [ite_eq_right h0, ite_eq_right h0', hteV.2.2.2.2.2.2.1, hvS.2.2.2.2.2.2.1]
                  rcases hC.uv_end with ⟨hu0, _⟩ | ⟨h0'', _⟩
                  · rcases hend with ⟨h0''', _⟩ | ⟨hp0, _⟩
                    · exact (h0' h0''').elim
                    · rw [hu0, hp0]
                  · exact (h0 h0'').elim
              have hheq := hdllv.2.2.2 _ h1 _ h2 hopp
              split_ifs at hheq <;> exact hpv (by wr_omega)
          refine ⟨hte_v', π p, by rw [hx_eq, ← hπ_v]; exact hCG.adj_of_ne hvp hpne, ?_, ?_⟩
          · have h2 := hC.hNode_eq _ hte_v' (2 * S.nParEdge.getD v 0) (by simp)
            have h21 := hC.hNode_eq _ hte_v' (2 * S.nParEdge.getD v 0 + 1) (by simp)
            rcases hend with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact Or.inl ⟨by rw [h2, h1, ite_eq_right huv_ne.symm], by rw [h21, h2', hπ_val]⟩
            · exact Or.inr ⟨by rw [h2, h1, hπ_val], by rw [h21, h2', ite_eq_right huv_ne.symm]⟩
          · change rS' ∈ treeBranch S'.activeTree x' (π p)
            rw [hx_eq, ← hπ_v, ← hr_map]
            exact (hCG.mem_treeBranch_iff hV.isTree hvp hpne rS).mpr hbr
      · -- `x'.1 ≠ v` (and `x'.1 ≠ u` since active in `S'`)
        have hxu : x'.1 ≠ u := fun h => by have := x'.2.2; rw [h, hC.nActive_u] at this; wr_omega
        let x : S.ActiveNode := ⟨x'.1, hC.capN_eq ▸ x'.2.1, by rw [← hC.nActive_other x'.1 hxu]; exact x'.2.2⟩
        have hπx : π x = x' := Subtype.ext (by rw [hπ_val, ite_eq_right hxu])
        have hxr : x.1 ≠ S.root := fun h => hx' (by
          rw [hC.root_eq]; split_ifs with hru
          · exact (hxu (h.trans hru)).elim
          · exact h)
        obtain ⟨hte_x, p, hxp, hend, hbr⟩ := hV.par_nonroot x hxr
        have hne_te : S.nParEdge.getD x'.1 0 ≠ te := fun heq => by
          rw [heq] at hend
          rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hC.uv_end with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
          · exact hxu (h1.symm.trans hu0)
          · exact hxv (h1.symm.trans hv0)
          · exact hxv (h2.symm.trans hv0)
          · exact hxu (h2.symm.trans hu0)
        have hte_x' : S'.isActiveTE (S.nParEdge.getD x'.1 0) := (hte'_iff _).mpr ⟨hte_x, hne_te⟩
        have hpne : π x ≠ π p := fun heq => by
          rcases hπ_inj x p heq with rfl | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxp.ne rfl
          · exact hxu (congrArg Subtype.val h1)
          · exact hxv (congrArg Subtype.val h1)
        rw [hC.par_other x'.1 hxu hxv]
        refine ⟨hte_x', π p, by rw [← hπx]; exact hCG.adj_of_ne hxp hpne, ?_, ?_⟩
        · have h2 := hC.hNode_eq _ hte_x' (2 * S.nParEdge.getD x'.1 0) (by simp)
          have h21 := hC.hNode_eq _ hte_x' (2 * S.nParEdge.getD x'.1 0 + 1) (by simp)
          rcases hend with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · exact Or.inl ⟨by rw [h2, h1, ite_eq_right hxu], by rw [h21, h2', hπ_val]⟩
          · exact Or.inr ⟨by rw [h2, h1, hπ_val], by rw [h21, h2', ite_eq_right hxu]⟩
        · change rS' ∈ treeBranch S'.activeTree x' (π p)
          rw [← hπx, ← hr_map]
          exact (hCG.mem_treeBranch_iff hV.isTree hxp hpne rS).mpr hbr
    · -- adh_sll
      intro te' hte'
      have ⟨hteS, hne_te⟩ := (hte'_iff te').mp hte'
      have ⟨hsllS, hlenS, hndS, hbS⟩ := hV.adh_sll te' hteS
      have hslots := hadh_slots_eq te' hte'
      rw [hslots, (hC.adh_eq te' hne_te).1, (hC.adh_eq te' hne_te).2, hC.adhNext_eq, hC.capVG_eq]
      have hmap_eq : (S.teAdhSlots te').map (fun a => S'.aVert.getD a 0) =
          (S.teAdhSlots te').map (fun a => S.aVert.getD a 0) :=
        List.map_congr_left fun a ha => (hC.aPool_eq a (hsllS.bounds a ha).2).1
      exact ⟨hsllS.congr_nxt fun a ha => (hC.aPool_eq a (hsllS.bounds a ha).2).2,
        hlenS, by rwa [hmap_eq], fun a ha => by rw [(hC.aPool_eq a (hsllS.bounds a ha).2).1]; exact hbS a ha⟩
    · -- arena_edge_of_half
      intro x' hx' h hh
      by_cases hxv : x'.1 = v
      · rw [hxv] at hh; exact hC.arena_v_edges h hh
      · have hxu : x'.1 ≠ u := fun heq => by have := x'.2.2; rw [heq, hC.nActive_u] at this; wr_omega
        have hxS : S.nActive.getD x'.1 0 = 1 := by rw [← hC.nActive_other x'.1 hxu]; exact x'.2.2
        have hleaf0 : S.nIsLeaf.getD x'.1 0 = 0 := by
          rw [← hC.nIsLeaf_eq x'.1 hxu]
          rcases (hleaf_flag' x').2 with h0 | h1
          · exact h0
          · have := (hleaf_flag' x').1.mp h1; wr_omega
        have hlist := (hC.dll_other x'.1 (hC.capN_eq ▸ x'.2.1) hxS hxu hxv).1
        have hhS : h ∈ S.nodeHalfEdges x'.1 := hlist ▸ hh
        have ⟨he_eq, he_mem, he_toH, hinc_eq⟩ :=
          hC.arena_other_edges x'.1 (hC.capN_eq ▸ x'.2.1) hxS hleaf0 hxu hxv h hhS
        let x : S.ActiveNode := ⟨x'.1, hC.capN_eq ▸ x'.2.1, hxS⟩
        have hxdeg : 2 ≤ S.activeTree.degree x := by
          by_contra hlt; have h1 := (hV.leaf_flag x).1.mpr (by wr_omega); dsimp only [x] at h1; wr_omega
        have ⟨_, _, himgS⟩ := hV.arena_edge_of_half x hxdeg h hhS
        have hactS := ((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 h).mp hhS
        have hlt : h < 2 * S.teNext := by rcases hactS.1.2 with h0 | h0 <;> have := hactS.1.1.2.1 <;> wr_omega
        have heqE := hC.hEdge_eq h hlt
        have hte' : S'.isActiveTE (S'.hEdge.getD h 0) :=
          (((hdll' x'.1 x'.2.1 x'.2.2).2.2.1 h).mp hh).1.1
        have hslots := hadh_slots_eq _ hte'
        refine ⟨he_mem, he_toH, ?_⟩
        rw [hinc_eq, hslots, heqE]
        have hvG_eq : (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).image (fun lv => S'.vGlob.getD lv 0) =
            (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).image (fun lv => S.vGlob.getD lv 0) :=
          Finset.image_congr fun lv hlv => hC.vGlob_old lv
            (hV.arena_verts_lt _ (hV.arena_edge_of_half x hxdeg h hhS).1 lv hlv).1
        have haV_eq : (S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S'.aVert.getD a 0) =
            (S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S.aVert.getD a 0) :=
          List.map_congr_left fun a ha =>
            (hC.aPool_eq a ((hV.adh_sll _ hactS.1.1).1.bounds a ha).2).1
        rw [hvG_eq, haV_eq]; exact himgS
    · -- arena_edges_cover
      intro he hhe
      obtain ⟨t, ht, ha, hl0, hh, hteq⟩ := hC.arena_cover he hhe
      let x' : S'.ActiveNode := ⟨t, ht, ha⟩
      have hxdeg : 2 ≤ S'.activeTree.degree x' := by
        by_contra hlt; have := (hleaf_flag' x').1.mpr (by wr_omega); dsimp only [x'] at this; wr_omega
      exact ⟨x', hxdeg, hh, hteq⟩
    · -- arena_verts_disj
      intro x' y' hne hx' hy'
      rw [Finset.disjoint_left]
      intro lv hlvx hlvy
      have hv_in_S : ∀ z' : S'.ActiveNode, 2 ≤ S'.activeTree.degree z' → z'.1 ≠ v →
          S'.torsoVertSet z'.1 = S.torsoVertSet z'.1 ∧
          ∀ w ∈ S'.torsoVertSet z'.1, w < S.vNext := by
        intro z' hz' hzv
        have hzu : z'.1 ≠ u := fun h => by have := z'.2.2; rw [h, hC.nActive_u] at this; wr_omega
        have hzS : S.nActive.getD z'.1 0 = 1 := by rw [← hC.nActive_other z'.1 hzu]; exact z'.2.2
        have hzl0 : S.nIsLeaf.getD z'.1 0 = 0 := by
          rw [← hC.nIsLeaf_eq z'.1 hzu]
          rcases (hleaf_flag' z').2 with h0 | h1
          · exact h0
          · have := (hleaf_flag' z').1.mp h1; wr_omega
        have hlist := (hC.dll_other z'.1 (hC.capN_eq ▸ z'.2.1) hzS hzu hzv).1
        have heq_set : S'.torsoVertSet z'.1 = S.torsoVertSet z'.1 := by
          ext w; simp only [SBDState.torsoVertSet, SBDState.torsoEdgeSet, HGraph.mem_edgeVerts,
            List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨he, ⟨h, hh, rfl⟩, hw⟩
            have hhS : h ∈ S.nodeHalfEdges z'.1 := hlist ▸ hh
            have ⟨he_eq, _, _, hinc_eq⟩ := hC.arena_other_edges z'.1 (hC.capN_eq ▸ z'.2.1) hzS hzl0 hzu hzv h hhS
            exact ⟨S.hTorsoE.getD h 0, ⟨h, hhS, rfl⟩, by rwa [← hinc_eq]⟩
          · rintro ⟨he, ⟨h, hhS, rfl⟩, hw⟩
            have hh : h ∈ S'.nodeHalfEdges z'.1 := hlist.symm ▸ hhS
            have ⟨he_eq, _, _, hinc_eq⟩ := hC.arena_other_edges z'.1 (hC.capN_eq ▸ z'.2.1) hzS hzl0 hzu hzv h hhS
            exact ⟨S'.hTorsoE.getD h 0, ⟨h, hh, rfl⟩, by rwa [hinc_eq]⟩
        refine ⟨heq_set, fun w hw => ?_⟩
        rw [heq_set] at hw
        obtain ⟨he, hhe, hw'⟩ := HGraph.mem_edgeVerts.mp hw
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
        obtain ⟨h, hhS, rfl⟩ := hhe
        let z : S.ActiveNode := ⟨z'.1, hC.capN_eq ▸ z'.2.1, hzS⟩
        have hzdeg : 2 ≤ S.activeTree.degree z := by
          by_contra hlt; have := (hV.leaf_flag z).1.mpr (by wr_omega); dsimp only [z] at this; wr_omega
        exact (hV.arena_verts_lt _ (hV.arena_edge_of_half z hzdeg h hhS).1 w hw').1
      by_cases hxv : x'.1 = v
      · have hyv : y'.1 ≠ v := fun h => hne (Subtype.ext (hxv.trans h.symm))
        have ⟨hy_eq, hy_lt⟩ := hv_in_S y' hy' hyv
        rcases hC.arena_v_verts_disj lv (hxv ▸ hlvx) with hlvv | hge
        · have hyu : y'.1 ≠ u := fun h => by have := y'.2.2; rw [h, hC.nActive_u] at this; wr_omega
          let y : S.ActiveNode := ⟨y'.1, hC.capN_eq ▸ y'.2.1, by rw [← hC.nActive_other y'.1 hyu]; exact y'.2.2⟩
          have hydeg : 2 ≤ S.activeTree.degree y := by
            by_contra hlt; have := (hV.leaf_flag y).1.mpr (by wr_omega)
            have h0 : S.nIsLeaf.getD y'.1 0 = 0 := by
              rw [← hC.nIsLeaf_eq y'.1 hyu]
              rcases (hleaf_flag' y').2 with h0 | h1
              · exact h0
              · have := (hleaf_flag' y').1.mp h1; wr_omega
            dsimp only [y] at this; wr_omega
          exact Finset.disjoint_left.mp (hV.arena_verts_disj vN y (fun h => hyv (congrArg Subtype.val h).symm)
            (by wr_omega) hydeg) hlvv (hy_eq ▸ hlvy)
        · have := hy_lt lv hlvy; wr_omega
      · by_cases hyv : y'.1 = v
        · have ⟨hx_eq, hx_lt⟩ := hv_in_S x' hx' hxv
          rcases hC.arena_v_verts_disj lv (hyv ▸ hlvy) with hlvv | hge
          · have hxu : x'.1 ≠ u := fun h => by have := x'.2.2; rw [h, hC.nActive_u] at this; wr_omega
            let x : S.ActiveNode := ⟨x'.1, hC.capN_eq ▸ x'.2.1, by rw [← hC.nActive_other x'.1 hxu]; exact x'.2.2⟩
            have hxdeg : 2 ≤ S.activeTree.degree x := by
              by_contra hlt; have := (hV.leaf_flag x).1.mpr (by wr_omega)
              have h0 : S.nIsLeaf.getD x'.1 0 = 0 := by
                rw [← hC.nIsLeaf_eq x'.1 hxu]
                rcases (hleaf_flag' x').2 with h0 | h1
                · exact h0
                · have := (hleaf_flag' x').1.mp h1; wr_omega
              dsimp only [x] at this; wr_omega
            exact Finset.disjoint_left.mp (hV.arena_verts_disj x vN (fun h => hxv (congrArg Subtype.val h))
              hxdeg (by wr_omega)) (hx_eq ▸ hlvx) hlvv
          · have := hx_lt lv hlvx; wr_omega
        · have ⟨hx_eq, _⟩ := hv_in_S x' hx' hxv
          have ⟨hy_eq, _⟩ := hv_in_S y' hy' hyv
          have hxu : x'.1 ≠ u := fun h => by have := x'.2.2; rw [h, hC.nActive_u] at this; wr_omega
          have hyu : y'.1 ≠ u := fun h => by have := y'.2.2; rw [h, hC.nActive_u] at this; wr_omega
          let x : S.ActiveNode := ⟨x'.1, hC.capN_eq ▸ x'.2.1, by rw [← hC.nActive_other x'.1 hxu]; exact x'.2.2⟩
          let y : S.ActiveNode := ⟨y'.1, hC.capN_eq ▸ y'.2.1, by rw [← hC.nActive_other y'.1 hyu]; exact y'.2.2⟩
          have hxdeg : 2 ≤ S.activeTree.degree x := by
            by_contra hlt; have := (hV.leaf_flag x).1.mpr (by wr_omega)
            have h0 : S.nIsLeaf.getD x'.1 0 = 0 := by
              rw [← hC.nIsLeaf_eq x'.1 hxu]
              rcases (hleaf_flag' x').2 with h0 | h1
              · exact h0
              · have := (hleaf_flag' x').1.mp h1; wr_omega
            dsimp only [x] at this; wr_omega
          have hydeg : 2 ≤ S.activeTree.degree y := by
            by_contra hlt; have := (hV.leaf_flag y).1.mpr (by wr_omega)
            have h0 : S.nIsLeaf.getD y'.1 0 = 0 := by
              rw [← hC.nIsLeaf_eq y'.1 hyu]
              rcases (hleaf_flag' y').2 with h0 | h1
              · exact h0
              · have := (hleaf_flag' y').1.mp h1; wr_omega
            dsimp only [y] at this; wr_omega
          exact Finset.disjoint_left.mp (hV.arena_verts_disj x y
            (fun h => hne (Subtype.ext (show x.1 = y.1 from congrArg Subtype.val h)))
            hxdeg hydeg) (hx_eq ▸ hlvx) (hy_eq ▸ hlvy)
    · -- arena_vGlob_inj
      intro x' hx' lv₁ h1 lv₂ h2 heq
      by_cases hxv : x'.1 = v
      · exact hC.arena_v_vGlob_inj lv₁ (hxv ▸ h1) lv₂ (hxv ▸ h2) heq
      · have hxu : x'.1 ≠ u := fun h => by have := x'.2.2; rw [h, hC.nActive_u] at this; wr_omega
        have hxS : S.nActive.getD x'.1 0 = 1 := by rw [← hC.nActive_other x'.1 hxu]; exact x'.2.2
        have hxl0 : S.nIsLeaf.getD x'.1 0 = 0 := by
          rw [← hC.nIsLeaf_eq x'.1 hxu]
          rcases (hleaf_flag' x').2 with h0 | h1'
          · exact h0
          · have := (hleaf_flag' x').1.mp h1'; wr_omega
        let x : S.ActiveNode := ⟨x'.1, hC.capN_eq ▸ x'.2.1, hxS⟩
        have hxdeg : 2 ≤ S.activeTree.degree x := by
          by_contra hlt; have := (hV.leaf_flag x).1.mpr (by wr_omega); dsimp only [x] at this; wr_omega
        have hlist := (hC.dll_other x'.1 (hC.capN_eq ▸ x'.2.1) hxS hxu hxv).1
        have hsub : ∀ lv ∈ S'.torsoVertSet x'.1, lv ∈ S.torsoVertSet x'.1 ∧ lv < S.vNext := by
          intro lv hlv
          obtain ⟨he, hhe, hlv'⟩ := HGraph.mem_edgeVerts.mp hlv
          simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
          obtain ⟨h, hh, rfl⟩ := hhe
          have hhS : h ∈ S.nodeHalfEdges x'.1 := hlist ▸ hh
          have ⟨he_eq, _, _, hinc_eq⟩ := hC.arena_other_edges x'.1 (hC.capN_eq ▸ x'.2.1) hxS hxl0 hxu hxv h hhS
          have hlvS : lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD h 0) := by rwa [← hinc_eq]
          exact ⟨HGraph.mem_edgeVerts.mpr ⟨S.hTorsoE.getD h 0,
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hhS, rfl⟩), hlvS⟩,
            (hV.arena_verts_lt _ (hV.arena_edge_of_half x hxdeg h hhS).1 lv hlvS).1⟩
        have ⟨h1S, h1lt⟩ := hsub lv₁ h1
        have ⟨h2S, h2lt⟩ := hsub lv₂ h2
        rw [hC.vGlob_old lv₁ h1lt, hC.vGlob_old lv₂ h2lt] at heq
        exact hV.arena_vGlob_inj x hxdeg lv₁ h1S lv₂ h2S heq
    · -- node_size_eq
      intro x' hx'
      by_cases hxv : x'.1 = v
      · rw [hxv, hC.nSize_v, hC.nDeg_v]
        have hszu := hV.node_size_eq uN (by wr_omega)
        have hszv := hV.node_size_eq vN (by wr_omega)
        -- Sum of `teAdhLen` over `S'.nodeHalfEdges v` equals sum over `u` + sum over `v` - `2 * teAdhLen[te]`.
        have hsum_v :
            ((S'.nodeHalfEdges v).map (fun h => S'.teAdhLen.getD (S'.hEdge.getD h 0) 0)).sum +
            2 * S.teAdhLen.getD te 0 =
            ((S.nodeHalfEdges u).map (fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0)).sum +
            ((S.nodeHalfEdges v).map (fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0)).sum := by
          have hnd' := hC.dll_v.1.nodup
          have hndu := (hV.node_dll u uN.2.1 uN.2.2).1.nodup
          have hndv := (hV.node_dll v vN.2.1 vN.2.2).1.nodup
          let hu := if S.hNode.getD (2 * te) 0 = u then 2 * te else 2 * te + 1
          let hv := if S.hNode.getD (2 * te) 0 = v then 2 * te else 2 * te + 1
          have hhu_in : hu ∈ S.nodeHalfEdges u := by
            dsimp only [hu]; split_ifs with h0
            · exact ((hV.node_dll u uN.2.1 uN.2.2).2.2.1 _).mpr
                ⟨⟨by rw [hteV.2.2.2.2.2.2.2.1]; exact hC.te_act, Or.inl (by rw [hteV.2.2.2.2.2.2.2.1])⟩, h0⟩
            · rcases hC.uv_end with ⟨h0', _⟩ | ⟨_, h1'⟩
              · exact (h0 h0').elim
              · exact ((hV.node_dll u uN.2.1 uN.2.2).2.2.1 _).mpr
                  ⟨⟨by rw [hteV.2.2.2.2.2.2.2.2]; exact hC.te_act, Or.inr (by rw [hteV.2.2.2.2.2.2.2.2])⟩, h1'⟩
          have hhv_in : hv ∈ S.nodeHalfEdges v := by
            dsimp only [hv]; split_ifs with h0
            · exact ((hV.node_dll v vN.2.1 vN.2.2).2.2.1 _).mpr
                ⟨⟨by rw [hteV.2.2.2.2.2.2.2.1]; exact hC.te_act, Or.inl (by rw [hteV.2.2.2.2.2.2.2.1])⟩, h0⟩
            · rcases hC.uv_end with ⟨_, h1'⟩ | ⟨h0', _⟩
              · exact ((hV.node_dll v vN.2.1 vN.2.2).2.2.1 _).mpr
                  ⟨⟨by rw [hteV.2.2.2.2.2.2.2.2]; exact hC.te_act, Or.inr (by rw [hteV.2.2.2.2.2.2.2.2])⟩, h1'⟩
              · exact (h0 h0').elim
          have hset_eq : (S'.nodeHalfEdges v).toFinset =
              ((S.nodeHalfEdges u).toFinset.erase hu) ∪ ((S.nodeHalfEdges v).toFinset.erase hv) := by
            ext h
            simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_erase, hC.dll_v.2,
              (hV.node_dll u uN.2.1 uN.2.2).2.2.1, (hV.node_dll v vN.2.1 vN.2.2).2.2.1]
            constructor
            · rintro ⟨⟨hte', hor⟩, hnv⟩
              have ⟨hteS, hne_te⟩ := (hte'_iff _).mp hte'
              have hlt : h < 2 * S.teNext := by rcases hor with h0 | h0 <;> have := hteS.2.1 <;> wr_omega
              have heqE := hC.hEdge_eq h hlt
              have hin : h ∈ [2 * S'.hEdge.getD h 0, 2 * S'.hEdge.getD h 0 + 1] := by
                simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hor
              have hn := hC.hNode_eq _ hte' h hin
              rw [hnv] at hn
              have hactS : S.isActiveH h := ⟨heqE ▸ hteS, by rw [← heqE]; exact hor⟩
              have hne_hu : h ≠ hu := fun heq => hne_te (by
                rw [heqE, heq]; dsimp only [hu]; split_ifs
                · exact hteV.2.2.2.2.2.2.2.1
                · exact hteV.2.2.2.2.2.2.2.2)
              have hne_hv : h ≠ hv := fun heq => hne_te (by
                rw [heqE, heq]; dsimp only [hv]; split_ifs
                · exact hteV.2.2.2.2.2.2.2.1
                · exact hteV.2.2.2.2.2.2.2.2)
              split_ifs at hn with h0
              · exact Or.inl ⟨hne_hu, hactS, h0⟩
              · exact Or.inr ⟨hne_hv, hactS, hn.symm⟩
            · rintro (⟨hne_hu, ⟨hteS, hor⟩, hnu⟩ | ⟨hne_hv, ⟨hteS, hor⟩, hnv⟩)
              · wr_set te₀ := S.hEdge.getD h 0
                have hor' : h = 2 * te₀ ∨ h = 2 * te₀ + 1 := hor
                have hne_te : te₀ ≠ te := fun heq => hne_hu (by
                  dsimp only [hu]; rcases hor' with h0 | h0 <;> rw [heq] at h0
                  · have hnu' : S.hNode.getD (2 * te) 0 = u := by rw [← h0]; exact hnu
                    rw [h0, ite_eq_left hnu']
                  · have hnu' : S.hNode.getD (2 * te + 1) 0 = u := by rw [← h0]; exact hnu
                    have hne0 : S.hNode.getD (2 * te) 0 ≠ u := fun h' => hteV.2.2.2.2.1 (h'.trans hnu'.symm)
                    rw [h0, ite_eq_right hne0])
                have hlt : h < 2 * S.teNext := by rcases hor' with h0 | h0 <;> have := hteS.2.1 <;> wr_omega
                have heqE : S'.hEdge.getD h 0 = te₀ := hC.hEdge_eq h hlt
                have hte' : S'.isActiveTE (S'.hEdge.getD h 0) := by rw [heqE]; exact (hte'_iff te₀).mpr ⟨hteS, hne_te⟩
                have hin : h ∈ [2 * S'.hEdge.getD h 0, 2 * S'.hEdge.getD h 0 + 1] := by
                  rw [heqE]; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hor'
                exact ⟨⟨hte', by rw [heqE]; exact hor'⟩, by rw [hC.hNode_eq _ hte' h hin, hnu, ite_eq_left rfl]⟩
              · wr_set te₀ := S.hEdge.getD h 0
                have hor' : h = 2 * te₀ ∨ h = 2 * te₀ + 1 := hor
                have hne_te : te₀ ≠ te := fun heq => hne_hv (by
                  dsimp only [hv]; rcases hor' with h0 | h0 <;> rw [heq] at h0
                  · have hnv' : S.hNode.getD (2 * te) 0 = v := by rw [← h0]; exact hnv
                    rw [h0, ite_eq_left hnv']
                  · have hnv' : S.hNode.getD (2 * te + 1) 0 = v := by rw [← h0]; exact hnv
                    have hne0 : S.hNode.getD (2 * te) 0 ≠ v := fun h' => hteV.2.2.2.2.1 (h'.trans hnv'.symm)
                    rw [h0, ite_eq_right hne0])
                have hlt : h < 2 * S.teNext := by rcases hor' with h0 | h0 <;> have := hteS.2.1 <;> wr_omega
                have heqE : S'.hEdge.getD h 0 = te₀ := hC.hEdge_eq h hlt
                have hte' : S'.isActiveTE (S'.hEdge.getD h 0) := by rw [heqE]; exact (hte'_iff te₀).mpr ⟨hteS, hne_te⟩
                have hin : h ∈ [2 * S'.hEdge.getD h 0, 2 * S'.hEdge.getD h 0 + 1] := by
                  rw [heqE]; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hor'
                exact ⟨⟨hte', by rw [heqE]; exact hor'⟩, by rw [hC.hNode_eq _ hte' h hin, hnv, ite_eq_right huv_ne.symm]⟩
          have hdisj_uv : Disjoint ((S.nodeHalfEdges u).toFinset.erase hu)
              ((S.nodeHalfEdges v).toFinset.erase hv) := by
            rw [Finset.disjoint_left]
            intro h h1 h2
            simp only [Finset.mem_erase, List.mem_toFinset,
              (hV.node_dll u uN.2.1 uN.2.2).2.2.1, (hV.node_dll v vN.2.1 vN.2.2).2.2.1] at h1 h2
            exact huv_ne (h1.2.2.symm.trans h2.2.2)
          have hsum_congr : ∑ h ∈ (S'.nodeHalfEdges v).toFinset, S'.teAdhLen.getD (S'.hEdge.getD h 0) 0 =
              ∑ h ∈ (S'.nodeHalfEdges v).toFinset, S.teAdhLen.getD (S.hEdge.getD h 0) 0 := by
            refine Finset.sum_congr rfl fun h hh => ?_
            have ha := (hC.dll_v.2 h).mp (List.mem_toFinset.mp hh)
            have ⟨hteS, hne_te⟩ := (hte'_iff _).mp ha.1.1
            have hlt : h < 2 * S.teNext := by rcases ha.1.2 with h0 | h0 <;> have := hteS.2.1 <;> wr_omega
            rw [hC.hEdge_eq h hlt, (hC.adh_eq _ (by rwa [← hC.hEdge_eq h hlt])).2]
          have hhu_e : S.hEdge.getD hu 0 = te := by
            dsimp only [hu]; split_ifs
            · exact hteV.2.2.2.2.2.2.2.1
            · exact hteV.2.2.2.2.2.2.2.2
          have hhv_e : S.hEdge.getD hv 0 = te := by
            dsimp only [hv]; split_ifs
            · exact hteV.2.2.2.2.2.2.2.1
            · exact hteV.2.2.2.2.2.2.2.2
          rw [← List.sum_toFinset _ hnd', ← List.sum_toFinset _ hndu, ← List.sum_toFinset _ hndv,
            hsum_congr, hset_eq, Finset.sum_union hdisj_uv]
          have hsu := Finset.add_sum_erase (S.nodeHalfEdges u).toFinset
            (fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0) (List.mem_toFinset.mpr hhu_in)
          have hsv := Finset.add_sum_erase (S.nodeHalfEdges v).toFinset
            (fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0) (List.mem_toFinset.mpr hhv_in)
          rw [hhu_e] at hsu; rw [hhv_e] at hsv
          wr_omega
        have hdu_pos : 1 ≤ S.nDeg.getD u 0 := by
          rw [← (hV.node_dll u uN.2.1 uN.2.2).2.1]
          rcases hC.uv_end with ⟨h0, _⟩ | ⟨_, h1'⟩
          · exact Nat.succ_le_of_lt (List.length_pos_of_mem
              (((hV.node_dll u uN.2.1 uN.2.2).2.2.1 (2 * te)).mpr
                ⟨⟨by rw [hteV.2.2.2.2.2.2.2.1]; exact hC.te_act, Or.inl (by rw [hteV.2.2.2.2.2.2.2.1])⟩, h0⟩))
          · exact Nat.succ_le_of_lt (List.length_pos_of_mem
              (((hV.node_dll u uN.2.1 uN.2.2).2.2.1 (2 * te + 1)).mpr
                ⟨⟨by rw [hteV.2.2.2.2.2.2.2.2]; exact hC.te_act, Or.inr (by rw [hteV.2.2.2.2.2.2.2.2])⟩, h1'⟩))
        have hdv_pos : 1 ≤ S.nDeg.getD v 0 := by
          rw [← (hV.node_dll v vN.2.1 vN.2.2).2.1]
          rcases hC.uv_end with ⟨_, h1'⟩ | ⟨h0, _⟩
          · exact Nat.succ_le_of_lt (List.length_pos_of_mem
              (((hV.node_dll v vN.2.1 vN.2.2).2.2.1 (2 * te + 1)).mpr
                ⟨⟨by rw [hteV.2.2.2.2.2.2.2.2]; exact hC.te_act, Or.inr (by rw [hteV.2.2.2.2.2.2.2.2])⟩, h1'⟩))
          · exact Nat.succ_le_of_lt (List.length_pos_of_mem
              (((hV.node_dll v vN.2.1 vN.2.2).2.2.1 (2 * te)).mpr
                ⟨⟨by rw [hteV.2.2.2.2.2.2.2.1]; exact hC.te_act, Or.inl (by rw [hteV.2.2.2.2.2.2.2.1])⟩, h0⟩))
        dsimp only [uN, vN] at hszu hszv
        wr_omega
      · have hxu : x'.1 ≠ u := fun h => by have := x'.2.2; rw [h, hC.nActive_u] at this; wr_omega
        have hxS : S.nActive.getD x'.1 0 = 1 := by rw [← hC.nActive_other x'.1 hxu]; exact x'.2.2
        let x : S.ActiveNode := ⟨x'.1, hC.capN_eq ▸ x'.2.1, hxS⟩
        have hxdeg : 2 ≤ S.activeTree.degree x := by
          by_contra hlt; have := (hV.leaf_flag x).1.mpr (by wr_omega)
          have h0 : S.nIsLeaf.getD x'.1 0 = 0 := by
            rw [← hC.nIsLeaf_eq x'.1 hxu]
            rcases (hleaf_flag' x').2 with h0 | h1'
            · exact h0
            · have := (hleaf_flag' x').1.mp h1'; wr_omega
          dsimp only [x] at this; wr_omega
        have hlist := (hC.dll_other x'.1 (hC.capN_eq ▸ x'.2.1) hxS hxu hxv).1
        rw [hC.nSize_other x'.1 hxu hxv, hC.nDeg_other x'.1 hxu hxv, hlist, hV.node_size_eq x hxdeg]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
        have ha := ((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 h).mp hh
        have hlt : h < 2 * S.teNext := by rcases ha.1.2 with h0 | h0 <;> have := ha.1.1.2.1 <;> wr_omega
        have hne_te : S.hEdge.getD h 0 ≠ te := fun heq => by
          rcases ha.1.2 with h0 | h0 <;> rcases hC.uv_end with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
          · exact hxu (ha.2.symm.trans (by rw [h0, heq, hu0]))
          · exact hxv (ha.2.symm.trans (by rw [h0, heq, hv0]))
          · exact hxv (ha.2.symm.trans (by rw [h0, heq, hv0]))
          · exact hxu (ha.2.symm.trans (by rw [h0, heq, hu0]))
        rw [hC.hEdge_eq h hlt, (hC.adh_eq _ hne_te).2]
  -- Now prove `IsContractedOf` and `ValidAdh` using `hCG.mem_treeBranch_iff`!
  have hleaf_eq : ∀ (x : S.ActiveNode) (hx : S.activeTree.degree x ≤ 1)
      (hx' : S'.activeTree.degree (π x) ≤ 1),
      hV'.toSBD.leafVal (π x) hx' = hV.toSBD.leafVal x hx := fun x hx _ => by
    have hxu : x ≠ uN := fun h => by subst h; wr_omega
    have hxne : x.1 ≠ u := fun h => hxu (Subtype.ext h)
    change S'.nLeafEdge.getD (π x).1 0 = S.nLeafEdge.getD x.1 0
    rw [hπ_val, ite_eq_right hxne, hC.nLeafEdge_eq x.1 hxne]
  have hadh_eq : ∀ x y : S.ActiveNode, S.activeTree.Adj x y → π x ≠ π y →
      hV'.toSBD.adh (π x) (π y) = hV.toSBD.adh x y := by
    intro x y hxy hne
    unfold SuperbranchDecomp.adh
    congr 1
    ext e
    have hmem' : e ∈ hV'.toSBD.edgeSide (π x) (π y) ↔
        ∃ he : e ∈ G.edges, (hV'.toSBD.lmap.symm ⟨e, he⟩).1 ∈ treeBranch S'.activeTree (π y) (π x) :=
      SuperbranchDecomp.mem_edgeSide (𝒯 := hV'.toSBD)
    have hmem : e ∈ hV.toSBD.edgeSide x y ↔
        ∃ he : e ∈ G.edges, (hV.toSBD.lmap.symm ⟨e, he⟩).1 ∈ treeBranch S.activeTree y x :=
      SuperbranchDecomp.mem_edgeSide (𝒯 := hV.toSBD)
    rw [hmem', hmem]
    refine exists_congr fun he => ?_
    obtain ⟨ℓ, hℓ, hℓe⟩ := hV.leaf_surj e he
    have hℓu : ℓ ≠ uN := fun h => by subst h; wr_omega
    have hℓv : ℓ ≠ vN := fun h => by subst h; wr_omega
    have hℓ' : S'.activeTree.degree (π ℓ) ≤ 1 := by rw [hdeg_other ℓ hℓu hℓv]; exact hℓ
    have hsymm : (hV.toSBD.lmap.symm ⟨e, he⟩).1 = ℓ := by
      have : hV.toSBD.lmap ⟨ℓ, hℓ⟩ = ⟨e, he⟩ := Subtype.ext hℓe
      exact congrArg Subtype.val ((hV.toSBD.lmap.symm_apply_eq).mpr this.symm)
    have hsymm' : (hV'.toSBD.lmap.symm ⟨e, he⟩).1 = π ℓ := by
      have : hV'.toSBD.lmap ⟨π ℓ, hℓ'⟩ = ⟨e, he⟩ :=
        Subtype.ext (by change S'.nLeafEdge.getD (π ℓ).1 0 = e; rw [← hℓe]; exact hleaf_eq ℓ hℓ hℓ')
      exact congrArg Subtype.val ((hV'.toSBD.lmap.symm_apply_eq).mpr this.symm)
    rw [hsymm, hsymm']
    exact hCG.mem_treeBranch_iff hV.isTree hxy.symm hne.symm ℓ
  have hICO : SuperbranchDecomp.IsContractedOf hV'.toSBD hV.toSBD uN vN vN' π :=
    ⟨huv_adj,
     show 2 ≤ S.activeTree.degree uN by wr_omega,
     show 2 ≤ S.activeTree.degree vN by wr_omega,
     show 2 ≤ S'.activeTree.degree vN' by rw [hdeg_vN']; wr_omega,
     hπ_u, hπ_v, hπ_surj, hπ_inj, hCG.adj_iff, hleaf_eq, hadh_eq⟩
  have hVA' : S'.ValidAdh G := by
    refine ⟨hV', fun te' hte' => ?_⟩
    have ⟨hteS, hne_te⟩ := (hte'_iff te').mp hte'
    have hslots := hadh_slots_eq te' hte'
    have hvS := hV.te_valid te' hteS
    have hmap_eq : (S.teAdhSlots te').map (fun a => S'.aVert.getD a 0) =
        (S.teAdhSlots te').map (fun a => S.aVert.getD a 0) :=
      List.map_congr_left fun a ha => (hC.aPool_eq a ((hV.adh_sll te' hteS).1.bounds a ha).2).1
    rw [hslots, hmap_eq, hadh te' hteS]
    let a : S.ActiveNode := ⟨S.hNode.getD (2 * te') 0, lt_of_lt_of_le hvS.1 hV.nodeNext_le, hvS.2.1⟩
    let b : S.ActiveNode := ⟨S.hNode.getD (2 * te' + 1) 0, lt_of_lt_of_le hvS.2.2.1 hV.nodeNext_le, hvS.2.2.2.1⟩
    have hab : S.activeTree.Adj a b := ⟨fun h => hvS.2.2.2.2.1 (congrArg Subtype.val h), te', hteS, Or.inl ⟨rfl, rfl⟩⟩
    have ha' : π a = ⟨S'.hNode.getD (2 * te') 0, lt_of_lt_of_le (hV'.te_valid te' hte').1 hV'.nodeNext_le,
        (hV'.te_valid te' hte').2.1⟩ := by
      apply Subtype.ext
      change (π a).1 = S'.hNode.getD (2 * te') 0
      rw [hπ_val, hC.hNode_eq te' hte' (2 * te') (by simp)]
    have hb' : π b = ⟨S'.hNode.getD (2 * te' + 1) 0, lt_of_lt_of_le (hV'.te_valid te' hte').2.2.1 hV'.nodeNext_le,
        (hV'.te_valid te' hte').2.2.2.1⟩ := by
      apply Subtype.ext
      change (π b).1 = S'.hNode.getD (2 * te' + 1) 0
      rw [hπ_val, hC.hNode_eq te' hte' (2 * te' + 1) (by simp)]
    have hne' : π a ≠ π b := fun h => (hV'.te_valid te' hte').2.2.2.2.1 (congrArg Subtype.val (ha'.symm.trans (h.trans hb')))
    have hgoal : hV.toSBD.adh a b = hV'.toSBD.adh (π a) (π b) := (hadh_eq a b hab hne').symm
    simpa only [ha', hb'] using hgoal
  exact ⟨hV', vN', π, rfl, hπ_val, hVA', hICO⟩

end MinorDecomp
