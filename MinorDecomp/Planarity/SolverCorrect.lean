module

public import MinorDecomp.Planarity.SolverMath
import MinorDecomp.Wram.FastArithHook

/-!
# Soundness and completeness of the Brandes constraint solver

This file proves the full correctness of `Solver.solveAll` defined in `SolverMath.lean`:

* `exists_pivot_returnEdge`: key nesting-depth ordering lemma guaranteeing a witness return edge
  `b* ∈ D.returnEdges e` whenever an earlier sibling has a return edge above `D.lowpt e`.
* `mergeSibling_spec`: exact specification of `mergeSibling` (both soundness and completeness).
* `trimStack_spec`: exact specification of `trimStack` (recording opposite links for dropped sides).
* `mergeOutList_spec`, `solveEdge_spec`, `solveVertex_spec`: inductive correctness across outgoing
  edges, DFS subtrees, and DFS roots.
* `solveAll_sound`: if `solveAll D out = some F`, then `ForestInv G F` and
  `D.IsLRPartition (F.Eval (G.m + 1))`.
* `solveAll_complete`: if `D.HasLRPartition`, then `(solveAll D out).isSome`.
-/

@[expose] public section

namespace MinorDecomp.Planarity

namespace Solver

variable {G : Graph}

/-! ## 1. Nesting-depth pivot lemma -/

/-- If `e` has a return edge `a` strictly above `D.lowpt e`, then `D.lowpt2 e < D.height (D.edgeSrc e)`. -/
theorem lowpt2_lt_of_returnEdge_gt (hG : G.IsSimple) {D : DfsForest G} {e a : ℕ}
    (ha : a ∈ D.returnEdges e) (hgt : D.lowpt e < retH D a) :
    D.lowpt2 e < D.height (D.edgeSrc e) := by
  have ⟨_, _, _, _, hlt⟩ := D.mem_returnEdges_props hG ha
  have hmem_h : retH D a ∈ D.returnHeights e := by
    simp only [DfsForest.returnHeights, Finset.mem_image]
    exact ⟨a, ha, rfl⟩
  have hmem_erase : retH D a ∈ (D.returnHeights e).erase (D.lowpt e) :=
    Finset.mem_erase.mpr ⟨ne_of_gt hgt, hmem_h⟩
  have hle : D.lowpt2 e ≤ retH D a := by
    unfold DfsForest.lowpt2 DfsForest.min2
    exact DfsForest.min1_le_mem hmem_erase
  unfold retH at hle
  wr_omega

/-- Key nesting-depth pivot lemma for completeness of `mergeOntoStack`:
if `es_prev` precedes `e` in `nestingDepth` order (all leaving `u`), with minimum lowpoint at
`e₁ ∈ es_prev`, and some `e' ∈ es_prev` has a return edge `a` strictly above `D.lowpt e`, then `e`
has a return edge `b*` strictly above `D.lowpt e₁` AND strictly above `D.lowpt e''` for EVERY
`e'' ∈ es_prev` that contributes a return edge strictly above `D.lowpt e`. -/
theorem exists_pivot_returnEdge (hG : G.IsSimple) {D : DfsForest G} {u e₁ e : ℕ} {es_prev : List ℕ}
    (he₁ : e₁ ∈ es_prev) (hmin : ∀ e' ∈ es_prev, D.lowpt e₁ ≤ D.lowpt e')
    (hsrc_prev : ∀ e' ∈ es_prev, D.edgeSrc e' = u) (hsrc_e : D.edgeSrc e = u)
    (hnd_le : ∀ e' ∈ es_prev, D.nestingDepth e' ≤ D.nestingDepth e)
    (hex : ∃ e' ∈ es_prev, ∃ a ∈ D.returnEdges e', D.lowpt e < retH D a) :
    ∃ b_star ∈ D.returnEdges e,
      D.lowpt e₁ < retH D b_star ∧
      ∀ e' ∈ es_prev, ∀ a ∈ D.returnEdges e', D.lowpt e < retH D a → D.lowpt e' < retH D b_star := by
  have hlp_le : ∀ e' ∈ es_prev, D.lowpt e' ≤ D.lowpt e := fun e' he' =>
    (D.nestingDepth_le_props (hnd_le e' he')).1
  by_cases hcas : ∃ e' ∈ es_prev, D.lowpt e' = D.lowpt e ∧
      ∃ a ∈ D.returnEdges e', D.lowpt e < retH D a
  · obtain ⟨e', he', heq, a, ha, hgt⟩ := hcas
    have hlp2_e' : D.lowpt2 e' < D.height (D.edgeSrc e') :=
      lowpt2_lt_of_returnEdge_gt hG ha (heq ▸ hgt)
    have hlp2_e : D.lowpt2 e < D.height (D.edgeSrc e) :=
      (D.nestingDepth_le_props (hnd_le e' he')).2 heq hlp2_e'
    obtain ⟨b_star, hb_ret, hb_h, hb_gt⟩ := D.exists_returnEdge_lowpt2 hlp2_e
    refine ⟨b_star, hb_ret, ?_, ?_⟩
    · have := hlp_le e₁ he₁; unfold retH; wr_omega
    · intro e'' he'' _ _ _
      have := hlp_le e'' he''; unfold retH; wr_omega
  · push Not at hcas
    obtain ⟨e'₀, he'₀, a₀, ha₀, hgt₀⟩ := hex
    have hne₀ : D.lowpt e'₀ ≠ D.lowpt e := fun heq =>
      absurd hgt₀ (not_lt.mpr (hcas e'₀ he'₀ heq a₀ ha₀))
    have hlt₀ : D.lowpt e'₀ < D.lowpt e := lt_of_le_of_ne (hlp_le e'₀ he'₀) hne₀
    have hlt_hu : D.lowpt e < D.height (D.edgeSrc e) := by
      have hlt_a := (D.mem_returnEdges_props hG ha₀).2.2.2.2
      rw [hsrc_prev e'₀ he'₀, ← hsrc_e] at hlt_a
      unfold retH at hgt₀; wr_omega
    obtain ⟨b_star, hb_ret, hb_h⟩ := D.exists_returnEdge_lowpt hlt_hu
    refine ⟨b_star, hb_ret, ?_, ?_⟩
    · have := hmin e'₀ he'₀; unfold retH; wr_omega
    · intro e'' he'' a ha hgt
      have hne'' : D.lowpt e'' ≠ D.lowpt e := fun heq =>
        absurd hgt (not_lt.mpr (hcas e'' he'' heq a ha))
      have := hlp_le e'' he''
      unfold retH; wr_omega

/-! ## 2. `mergeSibling` specification -/

/-- Exact specification of `mergeSibling D (D.lowpt e₁) (D.lowpt e) F Sprev Se`. -/
theorem mergeSibling_spec (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    {u e₁ e : ℕ} {es_prev : List ℕ} {F : SignForest} {Sprev Se : List MPair}
    (he₁ : e₁ ∈ es_prev)
    (hmin : ∀ e' ∈ es_prev, D.lowpt e₁ ≤ D.lowpt e')
    (hsrc_prev : ∀ e' ∈ es_prev, D.edgeSrc e' = u)
    (hsrc_e : D.edgeSrc e = u) (he_not : e ∉ es_prev)
    (hnd_le : ∀ e' ∈ es_prev, D.nestingDepth e' ≤ D.nestingDepth e)
    (hinv_prev : StackInv D out es_prev F Sprev)
    (hinv_e : StackInv D out [e] F Se)
    (hdisj : ∀ x ∈ stackEdges Sprev, x ∉ stackEdges Se) :
    match mergeSibling D (D.lowpt e₁) (D.lowpt e) F Sprev Se with
    | none => ∀ side, ¬ PrefixSat D out (es_prev ++ [e]) side
    | some (F', S') =>
      F.Extends F' ∧
      (∀ x, x ∉ stackEdges Sprev → x ∉ stackEdges Se → F'.ref x = F.ref x ∧ F'.flip x = F.flip x) ∧
      StackInv D out (es_prev ++ [e]) F' S' := by
  have hlp_le : ∀ e' ∈ es_prev, D.lowpt e' ≤ D.lowpt e := fun e' he' =>
    (D.nestingDepth_le_props (hnd_le e' he')).1
  have h1E : D.lowpt e₁ ≤ D.lowpt e := hlp_le e₁ he₁
  have hmin_all : ∀ e' ∈ es_prev ++ [e], D.lowpt e₁ ≤ D.lowpt e' := by
    intro e' he'
    rcases List.mem_append.mp he' with h1 | h2
    · exact hmin e' h1
    · rw [List.mem_singleton.mp h2]; exact h1E
  wr_set lowptRep : Option ℕ := Sprev.getLast?.bind fun Q => Q.edges.head?
  have hrep_props : ∀ r, lowptRep = some r →
      r ∈ stackEdges Sprev ∧ r < G.m ∧ F.ref r = none ∧ r ∉ stackEdges Se := by
    intro r hr
    simp only [lowptRep, Option.bind_eq_some_iff] at hr
    obtain ⟨Q_last, hQlast, hr_head⟩ := hr
    have hQmem : Q_last ∈ Sprev := List.mem_of_getLast? hQlast
    have hr_edges : r ∈ Q_last.edges := List.mem_of_head? hr_head
    have hr_Sprev : r ∈ stackEdges Sprev := mem_stackEdges.mpr ⟨Q_last, hQmem, hr_edges⟩
    have hr_lt : r < G.m := hinv_prev.edge_lt hG hr_Sprev
    have hr_none : F.ref r = none := by
      have hch := hinv_prev.chains Q_last hQmem
      cases hL : Q_last.L with
      | nil =>
        simp only [MPair.edges, hL, List.nil_append] at hr_head
        cases hR : Q_last.R with
        | nil => simp [hR] at hr_head
        | cons x xs =>
          simp only [hR, List.head?_cons, Option.some.injEq] at hr_head
          subst hr_head; rw [hR] at hch; exact hch.2.1
      | cons x xs =>
        simp only [MPair.edges, hL, List.cons_append, List.head?_cons, Option.some.injEq] at hr_head
        subst hr_head; rw [hL] at hch; exact hch.1.1
    exact ⟨hr_Sprev, hr_lt, hr_none, hdisj r hr_Sprev⟩
  have hrep_exists : ∀ b ∈ D.returnEdges e, retH D b ≤ D.lowpt e₁ →
      ∃ r, lowptRep = some r ∧ r ∈ stackEdges Sprev ∧ retH D r = D.lowpt e₁ := by
    intro b hb hble
    have hprops_b := D.mem_returnEdges_props hG hb
    have hlt_hu : D.lowpt e₁ < D.height (D.edgeSrc e₁) := by
      rw [hsrc_prev e₁ he₁, ← hsrc_e]
      unfold retH at hble; wr_omega
    obtain ⟨b₁, hb₁_ret, hb₁_h⟩ := D.exists_returnEdge_lowpt hlt_hu
    obtain ⟨r₁, hr₁_Sprev, hr₁_h, _⟩ := hinv_prev.rep e₁ he₁ b₁ hb₁_ret
    have hSprev_ne : Sprev ≠ [] := fun h => by simp [h, stackEdges] at hr₁_Sprev
    obtain ⟨Q_last, hQlast⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hSprev_ne)
    have hQmem : Q_last ∈ Sprev := List.mem_of_getLast? hQlast
    have hQe_ne : Q_last.edges ≠ [] := by
      rcases hinv_prev.nonempty Q_last hQmem with hL | hR <;>
        [simp [MPair.edges, hL]; simp [MPair.edges, hR]]
    obtain ⟨r, rs, hqe_eq⟩ := List.exists_cons_of_ne_nil hQe_ne
    have hr_head : Q_last.edges.head? = some r := by simp [hqe_eq]
    have hrep_eq : lowptRep = some r := by simp [lowptRep, hQlast, hr_head]
    have hr_edges : r ∈ Q_last.edges := List.mem_of_head? hr_head
    have hr_Sprev : r ∈ stackEdges Sprev := mem_stackEdges.mpr ⟨Q_last, hQmem, hr_edges⟩
    have hr_ge : D.lowpt e₁ ≤ retH D r := hinv_prev.edge_retH_ge hG hmin hr_Sprev
    have hr_le : retH D r ≤ retH D r₁ := by
      obtain ⟨P₁, hP₁, hr₁_P₁⟩ := mem_stackEdges.mp hr₁_Sprev
      by_cases hsame : P₁ = Q_last
      · subst hsame
        have hlen1 := hinv_prev.min_isolated e₁ he₁ hmin P₁ hP₁ ⟨r₁, hr₁_P₁, by unfold retH at hr₁_h ⊢; wr_omega⟩
        cases hqe : P₁.edges with
        | nil => rw [hqe] at hr_edges; exact nomatch hr_edges
        | cons x xs =>
          cases xs with
          | nil =>
            rw [hqe, List.mem_singleton] at hr_edges hr₁_P₁
            rw [hr_edges, hr₁_P₁]
          | cons y ys => simp [hqe] at hlen1
      · have hrel : ∀ (l : List MPair) (P Q : MPair), StackOrdered D l →
            P ∈ l → l.getLast? = some Q → P ≠ Q →
            ∀ a ∈ P.edges, ∀ b ∈ Q.edges, retH D b ≤ retH D a := by
          intro l
          induction l with
          | nil => intro _ _ _ h; simp at h
          | cons hd tl ihl =>
            intro P Q ho hP hlast hnePQ
            obtain ⟨hohd, hotl⟩ := List.pairwise_cons.mp ho
            cases tl with
            | nil =>
              simp only [List.mem_singleton] at hP
              simp only [List.getLast?_singleton, Option.some.injEq] at hlast
              exact absurd (hP.trans hlast) hnePQ
            | cons hd2 tl2 =>
              have hlast' : (hd2 :: tl2).getLast? = some Q := by
                simpa [List.getLast?_cons_cons] using hlast
              rcases List.mem_cons.mp hP with rfl | hP'
              · exact hohd Q (List.mem_of_getLast? hlast')
              · exact ihl P Q hotl hP' hlast' hnePQ
        exact hrel Sprev P₁ Q_last hinv_prev.ordered hP₁ hQlast hsame r₁ hr₁_P₁ r hr_edges
    exact ⟨r, hrep_eq, hr_Sprev, by unfold retH at hr₁_h hr_ge hr_le ⊢; wr_omega⟩
  have hcol_aux := collapseChild_aux (D := D) (lowpt1 := D.lowpt e₁) (lowptRep := lowptRep)
    hinv_e.forest
    (fun r hr => let ⟨_, hlt, hnone, hnot⟩ := hrep_props r hr; ⟨hlt, hnone, hnot, by simp⟩)
    hinv_e.ordered hinv_e.nonempty hinv_e.sorted hinv_e.chains hinv_e.nodup
    (fun x hx => ⟨hinv_e.edge_lt hG hx, hinv_e.edge_retH_ge hG (fun e' he' => by
      rw [List.mem_singleton.mp he']; exact h1E) hx⟩)
    (fun Q hQ ⟨b, hb, hble⟩ =>
      hinv_e.min_isolated e (List.mem_singleton_self e) (fun e' he' => by rw [List.mem_singleton.mp he'])
        Q hQ ⟨b, hb, le_trans hble h1E⟩)
    List.Pairwise.nil trivial List.nodup_nil (fun _ h => by simp at h)
    (fun _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
  simp only [mergeSibling]
  cases hcol : collapseChild D (D.lowpt e₁) lowptRep F Se [] with
  | none =>
    rw [hcol] at hcol_aux
    obtain ⟨Q, hQ, hQL, hQR⟩ := hcol_aux
    intro side hpsat
    have hsat_e : StackSat Se side :=
      hinv_e.complete side (prefixSat_mono (fun x hx => List.mem_append_right _ hx) hpsat)
    obtain ⟨a, as, ha_eq⟩ := List.exists_cons_of_ne_nil hQL
    obtain ⟨b, bs, hb_eq⟩ := List.exists_cons_of_ne_nil hQR
    have haL : a ∈ Q.L := ha_eq ▸ List.mem_cons_self ..
    have hbR : b ∈ Q.R := hb_eq ▸ List.mem_cons_self ..
    have hne_ab : side a ≠ side b := (hsat_e Q hQ).2.2 a haL b hbR
    have ha_ret : a ∈ D.returnEdges e := by
      obtain ⟨e', he', hr⟩ := hinv_e.subset a (mem_stackEdges.mpr ⟨Q, hQ, MPair.mem_edges.mpr (Or.inl haL)⟩)
      rwa [List.mem_singleton.mp he'] at hr
    have hb_ret : b ∈ D.returnEdges e := by
      obtain ⟨e', he', hr⟩ := hinv_e.subset b (mem_stackEdges.mpr ⟨Q, hQ, MPair.mem_edges.mpr (Or.inr hbR)⟩)
      rwa [List.mem_singleton.mp he'] at hr
    have ha_gt : D.lowpt e₁ < retH D a := by
      by_contra hle; push Not at hle
      have hlen1 := hinv_e.min_isolated e (List.mem_singleton_self e)
        (fun e' he' => by rw [List.mem_singleton.mp he']) Q hQ
        ⟨a, MPair.mem_edges.mpr (Or.inl haL), le_trans hle h1E⟩
      simp [MPair.edges, ha_eq, hb_eq] at hlen1
    have hb_gt : D.lowpt e₁ < retH D b := by
      by_contra hle; push Not at hle
      have hlen1 := hinv_e.min_isolated e (List.mem_singleton_self e)
        (fun e' he' => by rw [List.mem_singleton.mp he']) Q hQ
        ⟨b, MPair.mem_edges.mpr (Or.inr hbR), le_trans hle h1E⟩
      simp [MPair.edges, ha_eq, hb_eq] at hlen1
    exact hne_ab (hpsat.1.1 e (List.mem_append_right _ (List.mem_singleton_self e))
      e₁ (List.mem_append_left _ he₁) (fun h => he_not (h ▸ he₁))
      a ha_ret b hb_ret ha_gt hb_gt)
  | some p1 =>
    rcases p1 with ⟨F1, rAcc⟩
    dsimp only
    rw [hcol] at hcol_aux
    obtain ⟨hF1, hext1, hunc1, hsR1, hcR1, hndR1, hR1lt, hmemR1, honeSe, hlowSe⟩ := hcol_aux
    have hinv_prev1 : StackInv D out es_prev F1 Sprev :=
      hinv_prev.transfer_forest hF1 hext1 fun x hx => hunc1 x (hdisj x hx) (by simp)
    have hrAcc_sub : ∀ x ∈ rAcc, x ∈ stackEdges Se ∧ D.lowpt e₁ < retH D x := fun x hx => by
      rcases (hmemR1 x).mp hx with hnil | h
      · simp at hnil
      · exact h
    have hrAcc_ret : ∀ x ∈ rAcc, x ∈ D.returnEdges e := fun x hx => by
      obtain ⟨e', he', hr⟩ := hinv_e.subset x (hrAcc_sub x hx).1
      rwa [List.mem_singleton.mp he'] at hr
    have hdisj_PR : ∀ x ∈ stackEdges Sprev, x ∉ (⟨[], rAcc⟩ : MPair).edges := fun x hx hmem => by
      simp only [MPair.edges, List.nil_append] at hmem
      exact hdisj x hx (hrAcc_sub x hmem).1
    have hord_PR : ∀ x ∈ stackEdges Sprev, retH D x ≤ D.lowpt e →
        ∀ y ∈ rAcc, retH D x ≤ retH D y := fun x _ hxle y hy => by
      have hge : D.lowpt e ≤ retH D y := (D.mem_returnEdges_props hG (hrAcc_ret y hy)).2.2.2.1
      wr_omega
    have hm_aux := mergeOntoStack_aux (D := D) (lowpt1 := D.lowpt e₁) (lowptE := D.lowpt e)
      (P := ⟨[], rAcc⟩) h1E
      hF1 hinv_prev1.ordered hinv_prev1.nonempty hinv_prev1.sorted hinv_prev1.chains hinv_prev1.nodup
      (fun x hx => ⟨hinv_prev1.edge_lt hG hx, hinv_prev1.edge_retH_ge hG hmin hx⟩)
      (hinv_prev1.min_isolated e₁ he₁ hmin)
      ⟨List.Pairwise.nil, hsR1⟩ ⟨trivial, hcR1⟩
      ⟨List.nodup_nil, hndR1, fun _ h => by simp at h⟩
      (fun x hx => by simp only [MPair.edges, List.nil_append] at hx; exact hR1lt x hx)
      hdisj_PR (fun _ _ _ h => by simp at h) hord_PR
    cases hm : mergeOntoStack D (D.lowpt e) F1 Sprev ⟨[], rAcc⟩ with
    | none =>
      rw [hm] at hm_aux
      obtain ⟨Q, hQ, ⟨a₁, ha₁L, ha₁_gt⟩, ⟨a₂, ha₂R, ha₂_gt⟩⟩ := hm_aux
      intro side hpsat
      have hsat_prev : StackSat Sprev side :=
        hinv_prev.complete side (prefixSat_mono (fun x hx => List.mem_append_left _ hx) hpsat)
      have hne_a : side a₁ ≠ side a₂ := (hsat_prev Q hQ).2.2 a₁ ha₁L a₂ ha₂R
      obtain ⟨e'₁, he'₁, ha₁_ret⟩ := hinv_prev.subset a₁ (mem_stackEdges.mpr ⟨Q, hQ, MPair.mem_edges.mpr (Or.inl ha₁L)⟩)
      obtain ⟨e'₂, he'₂, ha₂_ret⟩ := hinv_prev.subset a₂ (mem_stackEdges.mpr ⟨Q, hQ, MPair.mem_edges.mpr (Or.inr ha₂R)⟩)
      obtain ⟨b_star, hb_ret, _, hbpivot⟩ := exists_pivot_returnEdge hG he₁ hmin hsrc_prev hsrc_e hnd_le
        ⟨e'₁, he'₁, a₁, ha₁_ret, ha₁_gt⟩
      have hopp1 : side a₁ ≠ side b_star :=
        hpsat.1.2 e'₁ (List.mem_append_left _ he'₁) e (List.mem_append_right _ (List.mem_singleton_self e))
          (fun h => he_not (h ▸ he'₁)) a₁ ha₁_ret b_star hb_ret ha₁_gt (hbpivot e'₁ he'₁ a₁ ha₁_ret ha₁_gt)
      have hopp2 : side a₂ ≠ side b_star :=
        hpsat.1.2 e'₂ (List.mem_append_left _ he'₂) e (List.mem_append_right _ (List.mem_singleton_self e))
          (fun h => he_not (h ▸ he'₂)) a₂ ha₂_ret b_star hb_ret ha₂_gt (hbpivot e'₂ he'₂ a₂ ha₂_ret ha₂_gt)
      have heq_a : side a₁ = side a₂ := by
        cases h1 : side a₁ <;> cases h2 : side a₂ <;> cases h3 : side b_star <;>
          simp [h1, h2, h3] at hopp1 hopp2 ⊢
      exact hne_a heq_a
    | some p2 =>
      rcases p2 with ⟨F2, Snew⟩
      rw [hm] at hm_aux
      obtain ⟨hF2, hext2, hunc2, hord2, hne2, hsort2, hch2, hnd2, hmem2, hiso2, hsound2, hcomp2⟩ := hm_aux
      have hext12 : F.Extends F2 := SignForest.extends_trans hext1 hext2
      refine ⟨hext12, ?_, ?_⟩
      · intro x hxS hxSe
        have hxR : x ∉ (⟨[], rAcc⟩ : MPair).edges := by
          simp only [MPair.edges, List.nil_append]
          intro hm; exact hxSe (hrAcc_sub x hm).1
        have h2 := hunc2 x hxS hxR
        have h1 := hunc1 x hxSe (by simp)
        exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      · refine ⟨hF2, hord2, hne2, hsort2, hch2, hnd2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- `subset`
          intro b hb
          rcases (hmem2 b).mp hb with h1 | h2
          · obtain ⟨e', he', hr⟩ := hinv_prev.subset b h1
            exact ⟨e', List.mem_append_left _ he', hr⟩
          · simp only [MPair.edges, List.nil_append] at h2
            exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), hrAcc_ret b h2⟩
        · -- `rep`
          intro e' he' b hb
          rcases List.mem_append.mp he' with hprev | heq
          · obtain ⟨r, hr, hrh, hside⟩ := hinv_prev.rep e' hprev b hb
            exact ⟨r, (hmem2 r).mpr (Or.inl hr), hrh,
              fun side hs => hside side (SignForest.respects_of_extends hext12 hs)⟩
          · rw [List.mem_singleton.mp heq] at hb
            obtain ⟨r_e, hr_e, hre_h, hside_e⟩ := hinv_e.rep e (List.mem_singleton_self e) b hb
            by_cases hgt : D.lowpt e₁ < retH D r_e
            · have hr_in : r_e ∈ rAcc := (hmemR1 r_e).mpr (Or.inr ⟨hr_e, hgt⟩)
              exact ⟨r_e, (hmem2 r_e).mpr (Or.inr (by simp [MPair.edges, hr_in])), hre_h,
                fun side hs => hside_e side (SignForest.respects_of_extends hext12 hs)⟩
            · push Not at hgt
              obtain ⟨r_p, hrep_eq, hrp_Sprev, hrp_h⟩ := hrep_exists b hb (by wr_omega)
              have hre_eq_lp : retH D r_e = D.lowpt e₁ := by
                have := hinv_e.edge_retH_ge hG (fun x hx => by rw [List.mem_singleton.mp hx]) hr_e
                wr_omega
              refine ⟨r_p, (hmem2 r_p).mpr (Or.inl hrp_Sprev), by wr_omega, fun side hs => ?_⟩
              have h1 : side b = side r_e := hside_e side (SignForest.respects_of_extends hext12 hs)
              have h2 : side r_e = side r_p := by
                have := hlowSe r_e hr_e hgt
                rw [hrep_eq] at this
                exact this side (SignForest.respects_of_extends hext2 hs)
              exact h1.trans h2
        · -- `min_isolated`
          intro e₀ he₀ hmin₀ P hP ⟨b, hb, hble⟩
          have hle_eq : D.lowpt e₀ = D.lowpt e₁ :=
            le_antisymm (hmin₀ e₁ (List.mem_append_left _ he₁)) (hmin_all e₀ he₀)
          exact hiso2 P hP ⟨b, hb, hle_eq ▸ hble⟩
        · -- `min_unique`
          intro e₀ he₀ hmin₀ x hx y hy hxle hyle
          have hle_eq : D.lowpt e₀ = D.lowpt e₁ :=
            le_antisymm (hmin₀ e₁ (List.mem_append_left _ he₁)) (hmin_all e₀ he₀)
          have hx_prev : x ∈ stackEdges Sprev := by
            rcases (hmem2 x).mp hx with h | h
            · exact h
            · simp only [MPair.edges, List.nil_append] at h
              have := (hR1lt x h).2; wr_omega
          have hy_prev : y ∈ stackEdges Sprev := by
            rcases (hmem2 y).mp hy with h | h
            · exact h
            · simp only [MPair.edges, List.nil_append] at h
              have := (hR1lt y h).2; wr_omega
          exact hinv_prev.min_unique e₁ he₁ hmin x hx_prev y hy_prev (by wr_omega) (by wr_omega)
        · -- `unif_below`
          intro side hresp2 e' he' ht' w hw hanc
          have hresp : F.Respects side := SignForest.respects_of_extends hext12 hresp2
          rcases List.mem_append.mp he' with hprev | heq
          · exact hinv_prev.unif_below side hresp e' hprev ht' w hw hanc
          · rw [List.mem_singleton.mp heq] at ht' hanc
            exact hinv_e.unif_below side hresp e (List.mem_singleton_self e) ht' w hw hanc
        · -- `complete`
          intro side hpsat
          have hsat_prev : StackSat Sprev side :=
            hinv_prev.complete side (prefixSat_mono (fun x hx => List.mem_append_left _ hx) hpsat)
          have hrAcc_same : ∀ b₁ ∈ rAcc, ∀ b₂ ∈ rAcc, side b₁ = side b₂ := fun b₁ h1 b₂ h2 =>
            hpsat.1.1 e (List.mem_append_right _ (List.mem_singleton_self e))
              e₁ (List.mem_append_left _ he₁) (fun h => he_not (h ▸ he₁))
              b₁ (hrAcc_ret b₁ h1) b₂ (hrAcc_ret b₂ h2) (hrAcc_sub b₁ h1).2 (hrAcc_sub b₂ h2).2
          have hPsat : (⟨[], rAcc⟩ : MPair).Sat side :=
            ⟨fun _ h => by simp at h, hrAcc_same, fun _ h => by simp at h⟩
          by_cases hab : ∃ a ∈ stackEdges Sprev, D.lowpt e < retH D a
          · obtain ⟨a₀, ha₀S, ha₀_gt⟩ := hab
            obtain ⟨e'₀, he'₀, ha₀_ret⟩ := hinv_prev.subset a₀ ha₀S
            obtain ⟨b_star, hb_ret, hb_gt1, hbpivot⟩ := exists_pivot_returnEdge hG he₁ hmin hsrc_prev
              hsrc_e hnd_le ⟨e'₀, he'₀, a₀, ha₀_ret, ha₀_gt⟩
            refine hcomp2 side (side b_star) hsat_prev hPsat (fun _ h => by simp at h) ?_ ?_
            · intro y hy
              exact hpsat.1.1 e (List.mem_append_right _ (List.mem_singleton_self e))
                e₁ (List.mem_append_left _ he₁) (fun h => he_not (h ▸ he₁))
                y (hrAcc_ret y hy) b_star hb_ret (hrAcc_sub y hy).2 hb_gt1
            · intro a ha hgt
              obtain ⟨e', he', ha_ret⟩ := hinv_prev.subset a ha
              have hopp : side a ≠ side b_star :=
                hpsat.1.2 e' (List.mem_append_left _ he') e (List.mem_append_right _ (List.mem_singleton_self e))
                  (fun h => he_not (h ▸ he')) a ha_ret b_star hb_ret hgt (hbpivot e' he' a ha_ret hgt)
              cases hsa : side a <;> cases hsb : side b_star <;> simp [hsa, hsb] at hopp ⊢
          · push Not at hab
            -- No edge in `Sprev` is strictly above `D.lowpt e`; pick `c_R` from `rAcc` (or `false`).
            cases hrAcc : rAcc with
            | nil =>
              exact hcomp2 side false hsat_prev hPsat (fun _ h => by simp at h)
                (fun _ h => by simp [hrAcc] at h) (fun a ha hgt => by have := hab a ha; wr_omega)
            | cons r₀ rs =>
              refine hcomp2 side (side r₀) hsat_prev hPsat (fun _ h => by simp at h) ?_ ?_
              · intro y hy
                exact hrAcc_same y hy r₀ (hrAcc.symm ▸ List.mem_cons_self ..)
              · intro a ha hgt; have := hab a ha; wr_omega
        · -- `sound`
          intro side hresp2 hsat2
          obtain ⟨hsat_prev, hPsat, hprev_eq, _, hprev_opp⟩ := hsound2 side hsat2
          have hresp : F.Respects side := SignForest.respects_of_extends hext12 hresp2
          have hpsat_prev : PrefixSat D out es_prev side := hinv_prev.sound side hresp hsat_prev
          -- Show `StackSat Se side` (every `Q ∈ Se` is one-sided, either singleton or wholly in `rAcc`)!
          have hsat_e : StackSat Se side := by
            intro Q hQ
            have hone := honeSe Q hQ
            have hsame : ∀ a ∈ Q.edges, ∀ b ∈ Q.edges, side a = side b := by
              intro a ha b hb
              by_cases hgt : D.lowpt e₁ < retH D a
              · have hgt_b : D.lowpt e₁ < retH D b := by
                  by_contra hle; push Not at hle
                  have hlen1 := hinv_e.min_isolated e (List.mem_singleton_self e)
                    (fun x hx => by rw [List.mem_singleton.mp hx]) Q hQ ⟨b, hb, le_trans hle h1E⟩
                  cases hqe : Q.edges with
                  | nil => rw [hqe] at ha; exact nomatch ha
                  | cons x xs =>
                    cases xs with
                    | nil => rw [hqe, List.mem_singleton] at ha hb; rw [ha] at hgt; rw [hb] at hle; wr_omega
                    | cons y ys => simp [hqe] at hlen1
                have haR : a ∈ rAcc := (hmemR1 a).mpr (Or.inr ⟨mem_stackEdges.mpr ⟨Q, hQ, ha⟩, hgt⟩)
                have hbR : b ∈ rAcc := (hmemR1 b).mpr (Or.inr ⟨mem_stackEdges.mpr ⟨Q, hQ, hb⟩, hgt_b⟩)
                exact hPsat.2.1 a haR b hbR
              · push Not at hgt
                have hlen1 := hinv_e.min_isolated e (List.mem_singleton_self e)
                  (fun x hx => by rw [List.mem_singleton.mp hx]) Q hQ ⟨a, ha, le_trans hgt h1E⟩
                cases hqe : Q.edges with
                | nil => rw [hqe] at ha; exact nomatch ha
                | cons x xs =>
                  cases xs with
                  | nil => rw [hqe, List.mem_singleton] at ha hb; rw [ha, hb]
                  | cons y ys => simp [hqe] at hlen1
            rcases hone with hL | hR
            · refine ⟨fun _ h => by simp [hL] at h,
                fun a ha b hb => hsame a (MPair.mem_edges.mpr (Or.inr ha)) b (MPair.mem_edges.mpr (Or.inr hb)),
                fun _ h => by simp [hL] at h⟩
            · refine ⟨fun a ha b hb => hsame a (MPair.mem_edges.mpr (Or.inl ha)) b (MPair.mem_edges.mpr (Or.inl hb)),
                fun _ h => by simp [hR] at h, fun _ _ _ h => by simp [hR] at h⟩
          have hpsat_e : PrefixSat D out [e] side := hinv_e.sound side hresp hsat_e
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · -- Alike fork rule on `es_prev ++ [e]`
            intro ea hea eb heb hneab b₁ hb₁ b₂ hb₂ hlt1 hlt2
            rcases List.mem_append.mp hea with ha_p | ha_e <;> rcases List.mem_append.mp heb with hb_p | hb_e
            · exact hpsat_prev.1.1 ea ha_p eb hb_p hneab b₁ hb₁ b₂ hb₂ hlt1 hlt2
            · rw [List.mem_singleton.mp hb_e] at hlt1 hlt2
              obtain ⟨r₁, hr₁, hr₁_h, hs₁⟩ := hinv_prev.rep ea ha_p b₁ hb₁
              obtain ⟨r₂, hr₂, hr₂_h, hs₂⟩ := hinv_prev.rep ea ha_p b₂ hb₂
              rw [hs₁ side hresp, hs₂ side hresp]
              exact hprev_eq r₁ hr₁ r₂ hr₂ (hr₁_h.symm ▸ hlt1) (hr₂_h.symm ▸ hlt2)
            · rw [List.mem_singleton.mp ha_e] at hb₁ hb₂
              have hle1 : D.lowpt e₁ ≤ D.lowpt eb := hmin eb hb_p
              obtain ⟨r₁, hr₁, hr₁_h, hs₁⟩ := hinv_e.rep e (List.mem_singleton_self e) b₁ hb₁
              obtain ⟨r₂, hr₂, hr₂_h, hs₂⟩ := hinv_e.rep e (List.mem_singleton_self e) b₂ hb₂
              rw [hs₁ side hresp, hs₂ side hresp]
              have hr₁R : r₁ ∈ rAcc := (hmemR1 r₁).mpr (Or.inr ⟨hr₁, by wr_omega⟩)
              have hr₂R : r₂ ∈ rAcc := (hmemR1 r₂).mpr (Or.inr ⟨hr₂, by wr_omega⟩)
              exact hPsat.2.1 r₁ hr₁R r₂ hr₂R
            · rw [List.mem_singleton.mp ha_e, List.mem_singleton.mp hb_e] at hneab
              exact absurd rfl hneab
          · -- Opposite fork rule on `es_prev ++ [e]`
            intro ea hea eb heb hneab b₁ hb₁ b₂ hb₂ hlt1 hlt2
            rcases List.mem_append.mp hea with ha_p | ha_e <;> rcases List.mem_append.mp heb with hb_p | hb_e
            · exact hpsat_prev.1.2 ea ha_p eb hb_p hneab b₁ hb₁ b₂ hb₂ hlt1 hlt2
            · rw [List.mem_singleton.mp hb_e] at hb₂ hlt1
              obtain ⟨r₁, hr₁, hr₁_h, hs₁⟩ := hinv_prev.rep ea ha_p b₁ hb₁
              obtain ⟨r₂, hr₂, hr₂_h, hs₂⟩ := hinv_e.rep e (List.mem_singleton_self e) b₂ hb₂
              rw [hs₁ side hresp, hs₂ side hresp]
              have hle1 : D.lowpt e₁ ≤ D.lowpt ea := hmin ea ha_p
              have hr₂R : r₂ ∈ rAcc := (hmemR1 r₂).mpr (Or.inr ⟨hr₂, by wr_omega⟩)
              exact hprev_opp r₁ hr₁ r₂ hr₂R (hr₁_h.symm ▸ hlt1)
            · rw [List.mem_singleton.mp ha_e] at hb₁ hlt2
              obtain ⟨r₁, hr₁, hr₁_h, hs₁⟩ := hinv_e.rep e (List.mem_singleton_self e) b₁ hb₁
              obtain ⟨r₂, hr₂, hr₂_h, hs₂⟩ := hinv_prev.rep eb hb_p b₂ hb₂
              rw [hs₁ side hresp, hs₂ side hresp]
              have hle1 : D.lowpt e₁ ≤ D.lowpt eb := hmin eb hb_p
              have hr₁R : r₁ ∈ rAcc := (hmemR1 r₁).mpr (Or.inr ⟨hr₁, by wr_omega⟩)
              exact (hprev_opp r₂ hr₂ r₁ hr₁R (hr₂_h.symm ▸ hlt2)).symm
            · rw [List.mem_singleton.mp ha_e, List.mem_singleton.mp hb_e] at hneab
              exact absurd rfl hneab
          · -- SubtreeSat on `es_prev ++ [e]`
            intro e' he'
            rcases List.mem_append.mp he' with h1 | h2
            · exact hpsat_prev.2 e' h1
            · rw [List.mem_singleton.mp h2]; exact hpsat_e.2 e (List.mem_singleton_self e)

/-! ## 3. `trimPair` and `trimStack` specifications -/

theorem trimPair_spec {D : DfsForest G} {h : ℕ} {F : SignForest} {P : MPair}
    (hF : ForestInv G F)
    (hsP : SortedByH D P.L ∧ SortedByH D P.R)
    (hcP : IsChain F P.L ∧ IsChain F P.R)
    (hndP : P.L.Nodup ∧ P.R.Nodup ∧ (∀ x ∈ P.L, x ∉ P.R))
    (hPlt : ∀ x ∈ P.edges, x < G.m) :
    let res := trimPair D h F P
    ForestInv G res.1 ∧
    F.Extends res.1 ∧
    (∀ x, x ∉ P.edges → res.1.ref x = F.ref x ∧ res.1.flip x = F.flip x) ∧
    match res.2 with
    | none =>
      (∀ x ∈ P.edges, h ≤ retH D x) ∧
      (∀ side, res.1.Respects side → P.Sat side)
    | some P' =>
      (P'.L ≠ [] ∨ P'.R ≠ []) ∧
      (SortedByH D P'.L ∧ SortedByH D P'.R) ∧
      (IsChain res.1 P'.L ∧ IsChain res.1 P'.R) ∧
      (P'.L.Nodup ∧ P'.R.Nodup ∧ (∀ x ∈ P'.L, x ∉ P'.R)) ∧
      (∀ x, x ∈ P'.edges ↔ x ∈ P.edges ∧ retH D x < h) ∧
      (P'.edges.length ≤ P.edges.length) ∧
      (∀ side, P.Sat side → P'.Sat side) ∧
      (∀ side, res.1.Respects side → P'.Sat side → P.Sat side) := by
  dsimp only
  unfold trimPair
  dsimp only
  wr_set L' := P.L.filter fun b => decide (retH D b < h)
  wr_set R' := P.R.filter fun b => decide (retH D b < h)
  have hL'_pref : L' <+: P.L := filter_lt_prefix_of_sorted hsP.1
  have hR'_pref : R' <+: P.R := filter_lt_prefix_of_sorted hsP.2
  have hL'_sub : ∀ x ∈ L', x ∈ P.L ∧ retH D x < h := fun x hx => by
    have := List.mem_filter.mp hx; exact ⟨this.1, decide_eq_true_eq.mp this.2⟩
  have hR'_sub : ∀ x ∈ R', x ∈ P.R ∧ retH D x < h := fun x hx => by
    have := List.mem_filter.mp hx; exact ⟨this.1, decide_eq_true_eq.mp this.2⟩
  have hL'_sort : SortedByH D L' := hsP.1.sublist List.filter_sublist
  have hR'_sort : SortedByH D R' := hsP.2.sublist List.filter_sublist
  have hL'_nd : L'.Nodup := hndP.1.filter _
  have hR'_nd : R'.Nodup := hndP.2.1.filter _
  have hLR'_disj : ∀ x ∈ L', x ∉ R' := fun x hx hy => hndP.2.2 x (hL'_sub x hx).1 (hR'_sub x hy).1
  have hlen_le : (L' ++ R').length ≤ P.edges.length := by
    simp only [MPair.edges, List.length_append]
    exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)
  have hedges_iff : ∀ x, x ∈ L' ++ R' ↔ x ∈ P.edges ∧ retH D x < h := fun x => by
    simp only [L', R', MPair.edges, List.mem_append, List.mem_filter, decide_eq_true_eq]; tauto
  have hsat_mono : ∀ side, P.Sat side → (⟨L', R'⟩ : MPair).Sat side := fun side hs =>
    ⟨fun a ha b hb => hs.1 a (hL'_sub a ha).1 b (hL'_sub b hb).1,
     fun a ha b hb => hs.2.1 a (hR'_sub a ha).1 b (hR'_sub b hb).1,
     fun a ha b hb => hs.2.2 a (hL'_sub a ha).1 b (hR'_sub b hb).1⟩
  have hsat_of_opp : ∀ side, F.Respects side → (∀ a ∈ P.L, ∀ b ∈ P.R, side a ≠ side b) → P.Sat side :=
    fun side hresp hopp =>
      ⟨isChain_respects_eq hresp hcP.1, isChain_respects_eq hresp hcP.2, hopp⟩
  cases hL' : L' with
  | nil =>
    cases hR' : R' with
    | nil =>
      -- Both `L'` and `R'` empty!
      have hall_ge : ∀ x ∈ P.edges, h ≤ retH D x := fun x hx => by
        by_contra hlt; push Not at hlt
        have := (hedges_iff x).mpr ⟨hx, hlt⟩
        simp [hL', hR'] at this
      cases hPL : P.L with
      | nil =>
        refine ⟨hF, SignForest.extends_refl F, fun _ _ => ⟨rfl, rfl⟩, hall_ge, fun side hresp => ?_⟩
        exact hsat_of_opp side hresp (fun _ ha => by simp [hPL] at ha)
      | cons a as =>
        cases hPR : P.R with
        | nil =>
          refine ⟨hF, SignForest.extends_refl F, fun _ _ => ⟨rfl, rfl⟩, hall_ge, fun side hresp => ?_⟩
          exact hsat_of_opp side hresp (fun _ _ _ hb => by simp [hPR] at hb)
        | cons b bs =>
          have ha_mem : a ∈ P.L := hPL ▸ List.mem_cons_self ..
          have hb_mem : b ∈ P.R := hPR ▸ List.mem_cons_self ..
          have hne_ba : b ≠ a := fun heq => hndP.2.2 a ha_mem (heq ▸ hb_mem)
          have ha_none : F.ref a = none := by rw [hPL] at hcP; exact hcP.1.1
          have hb_none : F.ref b = none := by rw [hPR] at hcP; exact hcP.2.1
          refine ⟨hF.link (hPlt a (MPair.mem_edges.mpr (Or.inl ha_mem)))
              (hPlt b (MPair.mem_edges.mpr (Or.inr hb_mem))) ha_none
              (hPlt b (MPair.mem_edges.mpr (Or.inr hb_mem))) hne_ba
              (SignForest.reachesRootTo_of_none (k := 1) (by wr_omega) hb_none),
            SignForest.extends_link ha_none,
            fun x hx => by
              have hne : x ≠ a := fun heq => hx (MPair.mem_edges.mpr (Or.inl (heq ▸ ha_mem)))
              exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩,
            hall_ge, fun side hresp => ?_⟩
          have hresp0 := SignForest.respects_of_extends (SignForest.extends_link ha_none) hresp
          have hab_opp : side a ≠ side b := by
            have := hresp a b (by simp [SignForest.link])
            simp only [SignForest.link, Function.update_self, Bool.true_xor] at this
            rw [this]; cases side b <;> decide
          refine hsat_of_opp side hresp0 fun x hx y hy => ?_
          rw [isChain_respects_eq hresp0 hcP.1 x hx a ha_mem,
              isChain_respects_eq hresp0 hcP.2 y hy b hb_mem]
          exact hab_opp
    | cons r rs =>
      -- `L' = []`, `R' = r :: rs`
      have hr_head : P.R.head? = some r := by
        cases hPR : P.R with
        | nil => rw [hR', hPR] at hR'_pref; exact nomatch hR'_pref
        | cons r0 rs0 =>
          rw [hR', hPR] at hR'_pref
          obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hR'_pref
          rfl
      have hr_memR : r ∈ P.R := List.mem_of_head? hr_head
      have hr_none : F.ref r = none := by
        cases hPR : P.R with
        | nil => simp [hPR] at hr_head
        | cons r0 rs0 =>
          simp only [hPR, List.head?_cons, Option.some.injEq] at hr_head
          subst hr_head; rw [hPR] at hcP; exact hcP.2.1
      cases hPL : P.L with
      | nil =>
        refine ⟨hF, SignForest.extends_refl F, fun _ _ => ⟨rfl, rfl⟩,
          Or.inr (by simp), ⟨List.Pairwise.nil, hR' ▸ hR'_sort⟩,
          ⟨trivial, isChain_of_prefix (hR' ▸ hR'_pref) hcP.2⟩,
          ⟨List.nodup_nil, hR' ▸ hR'_nd, fun _ h => by simp at h⟩,
          fun x => by simpa [MPair.edges, hL', hR'] using hedges_iff x,
          by simpa [MPair.edges, hL', hR'] using hlen_le,
          fun side hs => by simpa [hL', hR'] using hsat_mono side hs,
          fun side hresp _ => hsat_of_opp side hresp fun _ ha => by simp [hPL] at ha⟩
      | cons a as =>
        have ha_memL : a ∈ P.L := hPL ▸ List.mem_cons_self ..
        have ha_none : F.ref a = none := by rw [hPL] at hcP; exact hcP.1.1
        have hne_ra : r ≠ a := fun heq => hndP.2.2 a ha_memL (heq ▸ hr_memR)
        have ha_notR' : a ∉ r :: rs := fun hm => hndP.2.2 a ha_memL (hR'_sub a (hR' ▸ hm)).1
        refine ⟨hF.link (hPlt a (MPair.mem_edges.mpr (Or.inl ha_memL)))
            (hPlt r (MPair.mem_edges.mpr (Or.inr hr_memR))) ha_none
            (hPlt r (MPair.mem_edges.mpr (Or.inr hr_memR))) hne_ra
            (SignForest.reachesRootTo_of_none (k := 1) (by wr_omega) hr_none),
          SignForest.extends_link ha_none,
          fun x hx => by
            have hne : x ≠ a := fun heq => hx (MPair.mem_edges.mpr (Or.inl (heq ▸ ha_memL)))
            exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩,
          Or.inr (by simp), ⟨List.Pairwise.nil, hR' ▸ hR'_sort⟩,
          ⟨trivial, isChain_mono_link ha_notR' (isChain_of_prefix (hR' ▸ hR'_pref) hcP.2)⟩,
          ⟨List.nodup_nil, hR' ▸ hR'_nd, fun _ h => by simp at h⟩,
          fun x => by simpa [MPair.edges, hL', hR'] using hedges_iff x,
          by simpa [MPair.edges, hL', hR'] using hlen_le,
          fun side hs => by simpa [hL', hR'] using hsat_mono side hs,
          fun side hresp _ => ?_⟩
        have hresp0 := SignForest.respects_of_extends (SignForest.extends_link ha_none) hresp
        have har_opp : side a ≠ side r := by
          have := hresp a r (by simp [SignForest.link])
          simp only [SignForest.link, Function.update_self, Bool.true_xor] at this
          rw [this]; cases side r <;> decide
        refine hsat_of_opp side hresp0 fun x hx y hy => ?_
        rw [isChain_respects_eq hresp0 hcP.1 x hx a ha_memL,
            isChain_respects_eq hresp0 hcP.2 y hy r hr_memR]
        exact har_opp
  | cons l ls =>
    have hl_head : P.L.head? = some l := by
      cases hPL : P.L with
      | nil => rw [hL', hPL] at hL'_pref; exact nomatch hL'_pref
      | cons l0 ls0 =>
        rw [hL', hPL] at hL'_pref
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hL'_pref
        rfl
    have hl_memL : l ∈ P.L := List.mem_of_head? hl_head
    have hl_none : F.ref l = none := by
      cases hPL : P.L with
      | nil => simp [hPL] at hl_head
      | cons l0 ls0 =>
        simp only [hPL, List.head?_cons, Option.some.injEq] at hl_head
        subst hl_head; rw [hPL] at hcP; exact hcP.1.1
    cases hR' : R' with
    | nil =>
      -- `L' = l :: ls`, `R' = []`
      cases hPR : P.R with
      | nil =>
        refine ⟨hF, SignForest.extends_refl F, fun _ _ => ⟨rfl, rfl⟩,
          Or.inl (by simp), ⟨hL' ▸ hL'_sort, List.Pairwise.nil⟩,
          ⟨isChain_of_prefix (hL' ▸ hL'_pref) hcP.1, trivial⟩,
          ⟨hL' ▸ hL'_nd, List.nodup_nil, fun _ _ h => by simp at h⟩,
          fun x => by simpa [MPair.edges, hL', hR'] using hedges_iff x,
          by simpa [MPair.edges, hL', hR'] using hlen_le,
          fun side hs => by simpa [hL', hR'] using hsat_mono side hs,
          fun side hresp _ => hsat_of_opp side hresp fun _ _ _ hb => by simp [hPR] at hb⟩
      | cons b bs =>
        have hb_memR : b ∈ P.R := hPR ▸ List.mem_cons_self ..
        have hb_none : F.ref b = none := by rw [hPR] at hcP; exact hcP.2.1
        have hne_lb : l ≠ b := fun heq => hndP.2.2 l hl_memL (heq ▸ hb_memR)
        have hb_notL' : b ∉ l :: ls := fun hm => hndP.2.2 b (hL'_sub b (hL' ▸ hm)).1 hb_memR
        refine ⟨hF.link (hPlt b (MPair.mem_edges.mpr (Or.inr hb_memR)))
            (hPlt l (MPair.mem_edges.mpr (Or.inl hl_memL))) hb_none
            (hPlt l (MPair.mem_edges.mpr (Or.inl hl_memL))) hne_lb
            (SignForest.reachesRootTo_of_none (k := 1) (by wr_omega) hl_none),
          SignForest.extends_link hb_none,
          fun x hx => by
            have hne : x ≠ b := fun heq => hx (MPair.mem_edges.mpr (Or.inr (heq ▸ hb_memR)))
            exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩,
          Or.inl (by simp), ⟨hL' ▸ hL'_sort, List.Pairwise.nil⟩,
          ⟨isChain_mono_link hb_notL' (isChain_of_prefix (hL' ▸ hL'_pref) hcP.1), trivial⟩,
          ⟨hL' ▸ hL'_nd, List.nodup_nil, fun _ _ h => by simp at h⟩,
          fun x => by simpa [MPair.edges, hL', hR'] using hedges_iff x,
          by simpa [MPair.edges, hL', hR'] using hlen_le,
          fun side hs => by simpa [hL', hR'] using hsat_mono side hs,
          fun side hresp _ => ?_⟩
        have hresp0 := SignForest.respects_of_extends (SignForest.extends_link hb_none) hresp
        have hbl_opp : side l ≠ side b := by
          have := hresp b l (by simp [SignForest.link])
          simp only [SignForest.link, Function.update_self, Bool.true_xor] at this
          rw [this]; cases side l <;> decide
        refine hsat_of_opp side hresp0 fun x hx y hy => ?_
        rw [isChain_respects_eq hresp0 hcP.1 x hx l hl_memL,
            isChain_respects_eq hresp0 hcP.2 y hy b hb_memR]
        exact hbl_opp
    | cons r rs =>
      -- Both `L'` and `R'` nonempty!
      have hr_memR : r ∈ P.R := (hR'_sub r (hR' ▸ List.mem_cons_self ..)).1
      refine ⟨hF, SignForest.extends_refl F, fun _ _ => ⟨rfl, rfl⟩,
        Or.inl (by simp), ⟨hL' ▸ hL'_sort, hR' ▸ hR'_sort⟩,
        ⟨isChain_of_prefix (hL' ▸ hL'_pref) hcP.1, isChain_of_prefix (hR' ▸ hR'_pref) hcP.2⟩,
        ⟨hL' ▸ hL'_nd, hR' ▸ hR'_nd, hL' ▸ hR' ▸ hLR'_disj⟩,
        fun x => by simpa [MPair.edges, hL', hR'] using hedges_iff x,
        by simpa [MPair.edges, hL', hR'] using hlen_le,
        fun side hs => by simpa [hL', hR'] using hsat_mono side hs,
        fun side hresp hsat' => ?_⟩
      have hlr_opp : side l ≠ side r := hsat'.2.2 l (List.mem_cons_self ..) r (List.mem_cons_self ..)
      refine hsat_of_opp side hresp fun x hx y hy => ?_
      rw [isChain_respects_eq hresp hcP.1 x hx l hl_memL,
          isChain_respects_eq hresp hcP.2 y hy r hr_memR]
      exact hlr_opp

/-- Exact specification of `trimStack D h F S`. -/
theorem trimStack_spec {D : DfsForest G} {h : ℕ} :
    ∀ {F : SignForest} {S : List MPair},
      ForestInv G F →
      StackOrdered D S →
      (∀ P ∈ S, P.L ≠ [] ∨ P.R ≠ []) →
      (∀ P ∈ S, SortedByH D P.L ∧ SortedByH D P.R) →
      (∀ P ∈ S, IsChain F P.L ∧ IsChain F P.R) →
      (stackEdges S).Nodup →
      (∀ x ∈ stackEdges S, x < G.m) →
      let res := trimStack D h F S
      ForestInv G res.1 ∧
      F.Extends res.1 ∧
      (∀ x, x ∉ stackEdges S → res.1.ref x = F.ref x ∧ res.1.flip x = F.flip x) ∧
      StackOrdered D res.2 ∧
      (∀ P ∈ res.2, P.L ≠ [] ∨ P.R ≠ []) ∧
      (∀ P ∈ res.2, SortedByH D P.L ∧ SortedByH D P.R) ∧
      (∀ P ∈ res.2, IsChain res.1 P.L ∧ IsChain res.1 P.R) ∧
      (stackEdges res.2).Nodup ∧
      (∀ x, x ∈ stackEdges res.2 ↔ x ∈ stackEdges S ∧ retH D x < h) ∧
      (∀ P' ∈ res.2, ∃ P ∈ S, (∀ x ∈ P'.edges, x ∈ P.edges) ∧ P'.edges.length ≤ P.edges.length) ∧
      (∀ side, StackSat S side → StackSat res.2 side) ∧
      (∀ side, res.1.Respects side → StackSat res.2 side → StackSat S side) := by
  intro F S
  induction S generalizing F with
  | nil =>
    intro hF _ _ _ _ _ _
    simp only [trimStack]
    refine ⟨hF, SignForest.extends_refl F, fun _ _ => ⟨trivial, trivial⟩, List.Pairwise.nil,
      fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, List.nodup_nil,
      fun x => by simp [stackEdges], fun _ h => by simp at h,
      fun _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩
  | cons P rest ih =>
    intro hF hord hne hsort hch hnd hlt
    simp only [trimStack]
    obtain ⟨hordP, hord_rest⟩ := List.pairwise_cons.mp hord
    have ⟨hndL, hndR, hdisjLR, hnd_rest, hdisj_Prest⟩ :
        P.L.Nodup ∧ P.R.Nodup ∧ (∀ x ∈ P.L, x ∉ P.R) ∧ (stackEdges rest).Nodup ∧
        (∀ x ∈ P.edges, x ∉ stackEdges rest) := by
      rw [stackEdges, List.flatMap_cons, List.nodup_append] at hnd
      have hndP := List.nodup_append.mp hnd.1
      exact ⟨hndP.1, hndP.2.1, fun x hx hy => hndP.2.2 x hx x hy rfl, hnd.2.1,
        fun x hx hy => hnd.2.2 x hx x hy rfl⟩
    split_ifs with hnot
    · -- `!P.hasAtLeast D h`: EVERY edge in `P :: rest` has `retH < h`!
      simp only [Bool.not_eq_true'] at hnot
      have hall_lt : ∀ x ∈ stackEdges (P :: rest), retH D x < h := by
        intro x hx
        simp only [stackEdges, List.flatMap_cons, List.mem_append] at hx
        rcases hx with hxP | hxrest
        · by_contra hge; push Not at hge
          have : P.hasAtLeast D h = true := MPair.hasAtLeast_iff.mpr ⟨x, hxP, hge⟩
          rw [hnot] at this; cases this
        · obtain ⟨Q, hQ, hxQ⟩ := mem_stackEdges.mp hxrest
          obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ ∈ P.edges := by
            rcases hne P (List.mem_cons_self ..) with hL | hR
            · obtain ⟨a, _, ha⟩ := List.exists_cons_of_ne_nil hL
              exact ⟨a, MPair.mem_edges.mpr (Or.inl (ha ▸ List.mem_cons_self ..))⟩
            · obtain ⟨a, _, ha⟩ := List.exists_cons_of_ne_nil hR
              exact ⟨a, MPair.mem_edges.mpr (Or.inr (ha ▸ List.mem_cons_self ..))⟩
          have hle1 : retH D x ≤ retH D p₀ := hordP Q hQ p₀ hp₀ x hxQ
          have hlt2 : retH D p₀ < h := by
            by_contra hge; push Not at hge
            have : P.hasAtLeast D h = true := MPair.hasAtLeast_iff.mpr ⟨p₀, hp₀, hge⟩
            rw [hnot] at this; cases this
          wr_omega
      refine ⟨hF, SignForest.extends_refl F, fun _ _ => ⟨rfl, rfl⟩, hord, hne, hsort, hch, hnd,
        fun x => ⟨fun hx => ⟨hx, hall_lt x hx⟩, fun hx => hx.1⟩,
        fun Q hQ => ⟨Q, hQ, fun _ hx => hx, le_rfl⟩,
        fun _ hs => hs, fun _ _ hs => hs⟩
    · have htp := trimPair_spec (D := D) (h := h) hF (hsort P (List.mem_cons_self ..))
        (hch P (List.mem_cons_self ..)) ⟨hndL, hndR, hdisjLR⟩
        (fun x hx => hlt x (mem_stackEdges.mpr ⟨P, List.mem_cons_self .., hx⟩))
      cases htp_eq : trimPair D h F P with
      | mk F1 opt =>
        rw [htp_eq] at htp
        obtain ⟨hF1, hext1, hunc1, hopt⟩ := htp
        have hch_rest1 : ∀ Q ∈ rest, IsChain F1 Q.L ∧ IsChain F1 Q.R := fun Q hQ =>
          ⟨isChain_of_agree (fun x hx => hunc1 x fun hp =>
              hdisj_Prest x hp (mem_stackEdges.mpr ⟨Q, hQ, MPair.mem_edges.mpr (Or.inl hx)⟩))
            (hch Q (List.mem_cons_of_mem _ hQ)).1,
           isChain_of_agree (fun x hx => hunc1 x fun hp =>
              hdisj_Prest x hp (mem_stackEdges.mpr ⟨Q, hQ, MPair.mem_edges.mpr (Or.inr hx)⟩))
            (hch Q (List.mem_cons_of_mem _ hQ)).2⟩
        cases opt with
        | none =>
          obtain ⟨hall_ge, hPsat_of⟩ := hopt
          have hrec := ih hF1 hord_rest
            (fun Q hQ => hne Q (List.mem_cons_of_mem _ hQ))
            (fun Q hQ => hsort Q (List.mem_cons_of_mem _ hQ))
            hch_rest1 hnd_rest
            (fun x hx => hlt x (by simp only [stackEdges, List.flatMap_cons, List.mem_append]; exact Or.inr hx))
          obtain ⟨hF2, hext2, hunc2, hord2, hne2, hsort2, hch2, hnd2, hmem2, hsub2, hcomp2, hsound2⟩ := hrec
          refine ⟨hF2, SignForest.extends_trans hext1 hext2, ?_, hord2, hne2, hsort2, hch2, hnd2,
            ?_, ?_, ?_, ?_⟩
          · intro x hx
            have hxP : x ∉ P.edges := fun hm => hx (mem_stackEdges.mpr ⟨P, List.mem_cons_self .., hm⟩)
            have hxrest : x ∉ stackEdges rest := fun hm =>
              hx (by simp only [stackEdges, List.flatMap_cons, List.mem_append]; exact Or.inr hm)
            have h2 := hunc2 x hxrest
            have h1 := hunc1 x hxP
            exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
          · intro x
            rw [hmem2 x]
            simp only [stackEdges, List.flatMap_cons, List.mem_append]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
            · rintro ⟨hP | hrest, hlt_x⟩
              · have := hall_ge x hP; wr_omega
              · exact ⟨hrest, hlt_x⟩
          · intro Q hQ
            obtain ⟨Q0, hQ0, hsub, hlen⟩ := hsub2 Q hQ
            exact ⟨Q0, List.mem_cons_of_mem _ hQ0, hsub, hlen⟩
          · intro side hsat
            exact hcomp2 side fun Q hQ => hsat Q (List.mem_cons_of_mem _ hQ)
          · intro side hresp hsat Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQ'
            · exact hPsat_of side (SignForest.respects_of_extends hext2 hresp)
            · exact hsound2 side hresp hsat Q hQ'
        | some P' =>
          obtain ⟨hneP', hsortP', hchP', hndP', hedgesP', hlenP', hcompP', hsoundP'⟩ := hopt
          -- Since `P'` is nonempty, some `p₀ ∈ P'.edges` has `retH p₀ < h`. By `StackOrdered`,
          -- EVERY edge in `rest` has `retH ≤ retH p₀ < h`!
          have hrest_lt : ∀ x ∈ stackEdges rest, retH D x < h := by
            intro x hx
            obtain ⟨Q, hQ, hxQ⟩ := mem_stackEdges.mp hx
            obtain ⟨p₀, hp₀'⟩ : ∃ p₀, p₀ ∈ P'.edges := by
              rcases hneP' with hL | hR
              · obtain ⟨a, _, ha⟩ := List.exists_cons_of_ne_nil hL
                exact ⟨a, MPair.mem_edges.mpr (Or.inl (ha ▸ List.mem_cons_self ..))⟩
              · obtain ⟨a, _, ha⟩ := List.exists_cons_of_ne_nil hR
                exact ⟨a, MPair.mem_edges.mpr (Or.inr (ha ▸ List.mem_cons_self ..))⟩
            obtain ⟨hp₀P, hp₀_lt⟩ := (hedgesP' p₀).mp hp₀'
            have hle := hordP Q hQ p₀ hp₀P x hxQ
            wr_omega
          refine ⟨hF1, hext1,
            fun x hx => hunc1 x fun hp => hx (mem_stackEdges.mpr ⟨P, List.mem_cons_self .., hp⟩),
            List.pairwise_cons.mpr ⟨fun Q hQ a ha b hb =>
              hordP Q hQ a ((hedgesP' a).mp ha).1 b hb, hord_rest⟩,
            fun Q hQ => by rcases List.mem_cons.mp hQ with rfl | h; exacts [hneP', hne Q (List.mem_cons_of_mem _ h)],
            fun Q hQ => by rcases List.mem_cons.mp hQ with rfl | h; exacts [hsortP', hsort Q (List.mem_cons_of_mem _ h)],
            fun Q hQ => by rcases List.mem_cons.mp hQ with rfl | h; exacts [hchP', hch_rest1 Q h],
            by rw [stackEdges, List.flatMap_cons, List.nodup_append]
               refine ⟨?_, hnd_rest, fun x hx y hy h => hdisj_Prest x ((hedgesP' x).mp hx).1 (h ▸ hy)⟩
               simp only [MPair.edges, List.nodup_append]
               exact ⟨hndP'.1, hndP'.2.1, fun x hx y hy h => hndP'.2.2 x hx (h ▸ hy)⟩,
            fun x => by
              simp only [stackEdges, List.flatMap_cons, List.mem_append, hedgesP']
              constructor
              · rintro (⟨h1, h2⟩ | hrest)
                · exact ⟨Or.inl h1, h2⟩
                · exact ⟨Or.inr hrest, hrest_lt x hrest⟩
              · rintro ⟨hP | hrest, hlt_x⟩
                · exact Or.inl ⟨hP, hlt_x⟩
                · exact Or.inr hrest,
            fun Q hQ => by
              rcases List.mem_cons.mp hQ with rfl | h
              · exact ⟨P, List.mem_cons_self .., fun x hx => ((hedgesP' x).mp hx).1, hlenP'⟩
              · exact ⟨Q, List.mem_cons_of_mem _ h, fun _ hx => hx, le_rfl⟩,
            fun side hsat Q hQ => by
              rcases List.mem_cons.mp hQ with rfl | h
              · exact hcompP' side (hsat P (List.mem_cons_self ..))
              · exact hsat Q (List.mem_cons_of_mem _ h),
            fun side hresp hsat Q hQ => by
              rcases List.mem_cons.mp hQ with rfl | h
              · exact hsoundP' side hresp (hsat P' (List.mem_cons_self ..))
              · exact hsat Q (List.mem_cons_of_mem _ h)⟩

/-! ## 4. `mergeOutList`, `solveEdge`, `solveVertex`, and `solveAll` -/

/-- Exact specification of `mergeOutList` on a sorted, duplicate-free list `es` of outgoing edges
of vertex `u`, given a subtree solver `solveE` meeting the edge contract. -/
theorem mergeOutList_spec (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    {solveE : SignForest → ℕ → Option (SignForest × List MPair)}
    {u : ℕ} {es : List ℕ} {F : SignForest}
    (hF : ForestInv G F)
    (hnd : es.Nodup)
    (hes_lt : ∀ e ∈ es, e < G.m)
    (hes_src : ∀ e ∈ es, D.edgeSrc e = u)
    (hsorted : es.Pairwise fun e₁ e₂ => D.nestingDepth e₁ ≤ D.nestingDepth e₂)
    (hfresh : ∀ e ∈ es, ∀ b, subEdges D e b → F.ref b = none)
    (hsolveE : ∀ (F0 : SignForest) (e : ℕ), e ∈ es → ForestInv G F0 →
      (∀ b, subEdges D e b → F0.ref b = none) →
      match solveE F0 e with
      | none => ∀ side, ¬ PrefixSat D out [e] side
      | some (F', S') =>
        F0.Extends F' ∧
        (∀ b, ¬ subEdges D e b → F'.ref b = F0.ref b ∧ F'.flip b = F0.flip b) ∧
        StackInv D out [e] F' S') :
    match mergeOutList D solveE F es with
    | none => ∀ side, ¬ PrefixSat D out es side
    | some (F', S') =>
      F.Extends F' ∧
      (∀ b, (∀ e ∈ es, ¬ subEdges D e b) → F'.ref b = F.ref b ∧ F'.flip b = F.flip b) ∧
      StackInv D out es F' S' := by
  cases es with
  | nil =>
    simp only [mergeOutList]
    refine ⟨SignForest.extends_refl F, fun _ _ => ⟨trivial, trivial⟩,
      ⟨hF, List.Pairwise.nil, fun _ h => by simp at h, fun _ h => by simp at h,
       fun _ h => by simp at h, List.nodup_nil, fun _ h => by simp [stackEdges] at h,
       fun _ h => by simp at h, fun _ h => by simp at h,
       fun _ h => by simp at h, fun _ _ _ h => by simp at h,
       fun _ _ _ h => by simp at h,
       fun _ _ _ => ⟨⟨fun _ h => by simp at h, fun _ h => by simp at h⟩, fun _ h => by simp at h⟩⟩⟩
  | cons e₁ rest =>
    simp only [mergeOutList]
    have hspec1 := hsolveE F e₁ (List.mem_cons_self ..) hF (hfresh e₁ (List.mem_cons_self ..))
    cases hs1 : solveE F e₁ with
    | none =>
      rw [hs1] at hspec1
      intro side hpsat
      exact hspec1 side (prefixSat_mono (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self ..) hpsat)
    | some p1 =>
      rcases p1 with ⟨F1, S1⟩
      rw [hs1] at hspec1
      obtain ⟨hext1, hfr1, hinv1⟩ := hspec1
      -- Fold over `rest` maintaining `StackInv` on `pref` (starting at `[e₁]`).
      suffices ∀ (rem pref : List ℕ) (Fcur : SignForest) (Scur : List MPair),
          (pref ++ rem = e₁ :: rest) →
          e₁ ∈ pref →
          (∀ e' ∈ pref, D.lowpt e₁ ≤ D.lowpt e') →
          F.Extends Fcur →
          (∀ b, (∀ e ∈ pref, ¬ subEdges D e b) → Fcur.ref b = F.ref b ∧ Fcur.flip b = F.flip b) →
          StackInv D out pref Fcur Scur →
          match rem.foldlM (fun (Fc, Sc) e =>
            match solveE Fc e with
            | none => none
            | some (Fe, Se) => mergeSibling D (D.lowpt e₁) (D.lowpt e) Fe Sc Se) (Fcur, Scur) with
          | none => ∀ side, ¬ PrefixSat D out (e₁ :: rest) side
          | some (F', S') =>
            F.Extends F' ∧
            (∀ b, (∀ e ∈ e₁ :: rest, ¬ subEdges D e b) → F'.ref b = F.ref b ∧ F'.flip b = F.flip b) ∧
            StackInv D out (e₁ :: rest) F' S' by
        exact this rest [e₁] F1 S1 rfl (List.mem_cons_self ..)
          (fun e' he' => by rw [List.mem_singleton.mp he']) hext1
          (fun b hb => hfr1 b (hb e₁ (List.mem_cons_self ..))) hinv1
      intro rem
      induction rem with
      | nil =>
        intro pref Fcur Scur hcat _ _ hext hfr hinv
        simp only [List.append_nil] at hcat
        subst hcat
        simp only [List.foldlM_nil]
        exact ⟨hext, hfr, hinv⟩
      | cons e rem' ih =>
        intro pref Fcur Scur hcat he₁_pref hmin_pref hext_cur hfr_cur hinv_cur
        simp only [List.foldlM_cons, bind]
        have he_mem : e ∈ e₁ :: rest := by rw [← hcat]; simp
        have hpref_sub : ∀ e' ∈ pref, e' ∈ e₁ :: rest := fun e' he' => by
          rw [← hcat]; exact List.mem_append_left _ he'
        have hnd_cat : (pref ++ e :: rem').Nodup := hcat ▸ hnd
        have he_not_pref : e ∉ pref := by
          have := (List.nodup_append.mp hnd_cat).2.2
          intro hm; exact this e hm e (List.mem_cons_self ..) rfl
        have hnd_le : ∀ e' ∈ pref, D.nestingDepth e' ≤ D.nestingDepth e := by
          have hs_cat : (pref ++ e :: rem').Pairwise fun a b => D.nestingDepth a ≤ D.nestingDepth b :=
            hcat ▸ hsorted
          intro e' he'
          exact (List.pairwise_append.mp hs_cat).2.2 e' he' e (List.mem_cons_self ..)
        have hfresh_e : ∀ b, subEdges D e b → Fcur.ref b = none := by
          intro b hb
          have hnot_pref : ∀ e' ∈ pref, ¬ subEdges D e' b := fun e' he' hb' =>
            subEdges_disjoint hG (hes_lt e' (hpref_sub e' he')) (hes_lt e he_mem)
              ((hes_src e' (hpref_sub e' he')).trans (hes_src e he_mem).symm)
              (fun heq => he_not_pref (heq ▸ he')) hb' hb
          exact (hfr_cur b hnot_pref).1.trans (hfresh e he_mem b hb)
        have hspec_e := hsolveE Fcur e he_mem hinv_cur.forest hfresh_e
        cases hse : solveE Fcur e with
        | none =>
          rw [hse] at hspec_e
          simp only [Option.bind_none]
          intro side hpsat
          exact hspec_e side (prefixSat_mono (fun x hx => by rw [List.mem_singleton.mp hx]; exact he_mem) hpsat)
        | some pe =>
          rcases pe with ⟨Fe, Se⟩
          rw [hse] at hspec_e
          obtain ⟨hext_e, hfr_e, hinv_e⟩ := hspec_e
          -- Transfer `hinv_cur` from `Fcur` to `Fe` (since `stackEdges Scur` is disjoint from `subEdges D e`).
          have hdisj_Scur_subE : ∀ x ∈ stackEdges Scur, ¬ subEdges D e x := by
            intro x hx hsub_e
            obtain ⟨e', he', hsub_e'⟩ := hinv_cur.edge_subEdges hG hx
            exact subEdges_disjoint hG (hes_lt e' (hpref_sub e' he')) (hes_lt e he_mem)
              ((hes_src e' (hpref_sub e' he')).trans (hes_src e he_mem).symm)
              (fun heq => he_not_pref (heq ▸ he')) hsub_e' hsub_e
          have hinv_cur_Fe : StackInv D out pref Fe Scur :=
            hinv_cur.transfer_forest hinv_e.forest hext_e fun x hx => hfr_e x (hdisj_Scur_subE x hx)
          have hdisj_stacks : ∀ x ∈ stackEdges Scur, x ∉ stackEdges Se := fun x hx hmem => by
            obtain ⟨e', he', hsub⟩ := hinv_e.edge_subEdges hG hmem
            rw [List.mem_singleton.mp he'] at hsub
            exact hdisj_Scur_subE x hx hsub
          have hms := mergeSibling_spec hG he₁_pref hmin_pref
            (fun e' he' => hes_src e' (hpref_sub e' he'))
            (hes_src e he_mem) he_not_pref hnd_le hinv_cur_Fe hinv_e hdisj_stacks
          cases hm : mergeSibling D (D.lowpt e₁) (D.lowpt e) Fe Scur Se with
          | none =>
            rw [hm] at hms
            simp only [hm, Option.bind_none]
            intro side hpsat
            exact hms side (prefixSat_mono (fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · exact hpref_sub x h1
              · rw [List.mem_singleton.mp h2]; exact he_mem) hpsat)
          | some pm =>
            rcases pm with ⟨Fnext, Snext⟩
            rw [hm] at hms
            obtain ⟨hext_m, hfr_m, hinv_next⟩ := hms
            simp only [hm, Option.bind_some]
            have hcat' : (pref ++ [e]) ++ rem' = e₁ :: rest := by
              rw [List.append_assoc, List.singleton_append]; exact hcat
            have hmin_next : ∀ e' ∈ pref ++ [e], D.lowpt e₁ ≤ D.lowpt e' := by
              intro e' he'
              rcases List.mem_append.mp he' with h1 | h2
              · exact hmin_pref e' h1
              · rw [List.mem_singleton.mp h2]
                exact (D.nestingDepth_le_props (hnd_le e₁ he₁_pref)).1
            have hfr_next : ∀ b, (∀ e' ∈ pref ++ [e], ¬ subEdges D e' b) →
                Fnext.ref b = F.ref b ∧ Fnext.flip b = F.flip b := by
              intro b hb
              have hnot_Scur : b ∉ stackEdges Scur := fun hm => by
                obtain ⟨e', he', hsub⟩ := hinv_cur.edge_subEdges hG hm
                exact hb e' (List.mem_append_left _ he') hsub
              have hnot_Se : b ∉ stackEdges Se := fun hm => by
                obtain ⟨e', he', hsub⟩ := hinv_e.edge_subEdges hG hm
                rw [List.mem_singleton.mp he'] at hsub
                exact hb e (List.mem_append_right _ (List.mem_singleton_self e)) hsub
              have h3 := hfr_m b hnot_Scur hnot_Se
              have h2 := hfr_e b (hb e (List.mem_append_right _ (List.mem_singleton_self e)))
              have h1 := hfr_cur b (fun e' he' => hb e' (List.mem_append_left _ he'))
              exact ⟨(h3.1.trans h2.1).trans h1.1, (h3.2.trans h2.2).trans h1.2⟩
            exact ih (pref ++ [e]) Fnext Snext hcat' (List.mem_append_left _ he₁_pref) hmin_next
              (SignForest.extends_trans (SignForest.extends_trans hext_cur hext_e) hext_m)
              hfr_next hinv_next

/-- Exact specification of `solveEdge D out F d e` whenever fuel `d > G.n - D.height (D.edgeSrc e)`. -/
theorem solveEdge_spec (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) :
    ∀ (d : ℕ) (F : SignForest) (e : ℕ),
      e < G.m →
      G.n - D.height (D.edgeSrc e) < d →
      ForestInv G F →
      (∀ b, subEdges D e b → F.ref b = none) →
      match solveEdge D out F d e with
      | none => ∀ side, ¬ PrefixSat D out [e] side
      | some (F', S') =>
        F.Extends F' ∧
        (∀ b, ¬ subEdges D e b → F'.ref b = F.ref b ∧ F'.flip b = F.flip b) ∧
        StackInv D out [e] F' S' := by
  intro d
  induction d with
  | zero => intro _ _ _ hd; wr_omega
  | succ d ih =>
    intro F e he hd hF hfresh
    simp only [solveEdge]
    cases htree : D.isTree e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have he_ret : D.returnEdges e = {e} := by
        simp [DfsForest.returnEdges, he, htree]
      have he_none : F.ref e = none := hfresh e ⟨he, htree, Or.inl rfl⟩
      refine ⟨SignForest.extends_refl F, fun _ _ => ⟨trivial, trivial⟩,
        ⟨hF, List.pairwise_singleton _ _,
         fun P hP => (List.mem_singleton.mp hP) ▸ Or.inr (by simp),
         fun P hP => (List.mem_singleton.mp hP) ▸ ⟨List.Pairwise.nil, List.pairwise_singleton _ _⟩,
         fun P hP => (List.mem_singleton.mp hP) ▸ ⟨trivial, ⟨he_none, trivial⟩⟩,
         by simp [stackEdges, MPair.edges],
         fun b hb => ⟨e, List.mem_singleton_self e, by simpa [stackEdges, MPair.edges, he_ret] using hb⟩,
         fun e' he' b hb => by
           rw [List.mem_singleton.mp he'] at hb
           rw [he_ret, Finset.mem_singleton] at hb; subst hb
           exact ⟨b, by simp [stackEdges, MPair.edges], rfl, fun _ _ => rfl⟩,
         fun _ _ _ P hP _ => by rw [List.mem_singleton.mp hP]; simp [MPair.edges],
         fun _ _ _ x hx y hy _ _ => by
           simp only [stackEdges, List.flatMap_singleton, MPair.edges, List.nil_append, List.mem_singleton] at hx hy
           rw [hx, hy],
         fun _ _ e' he' ht' => (by rw [List.mem_singleton.mp he', htree] at ht'; cases ht'),
         fun side _ P hP => by
           rw [List.mem_singleton.mp hP]
           exact ⟨fun _ h => by simp at h,
             fun a ha b hb => by rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb],
             fun _ h => by simp at h⟩,
         fun side _ _ => prefixSat_singleton_iff.mpr fun ht => by rw [htree] at ht; cases ht⟩⟩
    | true =>
      simp only [↓reduceIte]
      have hv_lt : D.edgeDst e < G.n := (D.edge_lt hG he).2.1
      have hu_lt : D.edgeSrc e < G.n := (D.edge_lt hG he).1
      have hh_succ : D.height (D.edgeDst e) = D.height (D.edgeSrc e) + 1 :=
        D.tree_height_succ hG he htree
      have hhu_lt : D.height (D.edgeSrc e) < G.n := D.height_lt_n hG hu_lt
      have hm := mergeOutList_spec hG (D := D) (out := out)
        (solveE := fun F' e' => solveEdge D out F' d e')
        hF (hout.nodup _ hv_lt)
        (fun e' he' => ((hout.mem_iff _ hv_lt e').mp he').1)
        (fun e' he' => ((hout.mem_iff _ hv_lt e').mp he').2)
        (hout.sorted _ hv_lt)
        (fun e' he' b hb => by
          obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp he'
          exact hfresh b (subEdges_mono_tree he'_lt htree he'_src hb))
        (fun F0 e' he' hF0 hfr0 => by
          obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp he'
          exact ih F0 e' he'_lt (by rw [he'_src, hh_succ]; wr_omega) hF0 hfr0)
      cases hmo : mergeOutList D (fun F' e' => solveEdge D out F' d e') F (out (D.edgeDst e)) with
      | none =>
        rw [hmo] at hm
        intro side hpsat
        have hsub : SubtreeSat D out e side := prefixSat_singleton_iff.mp hpsat
        exact hm side ((subtreeSat_tree_iff hG hout he htree).mp hsub)
      | some p1 =>
        rcases p1 with ⟨F1, S1⟩
        rw [hmo] at hm
        obtain ⟨hext1, hfr1, hinv1⟩ := hm
        have ht := trimStack_spec (D := D) (h := D.height (D.edgeSrc e))
          hinv1.forest hinv1.ordered hinv1.nonempty hinv1.sorted hinv1.chains hinv1.nodup
          (fun x hx => hinv1.edge_lt hG hx)
        wr_set res := trimStack D (D.height (D.edgeSrc e)) F1 S1
        obtain ⟨hF2, hext2, hunc2, hord2, hne2, hsort2, hch2, hnd2, hmem2, hsubP2, hcomp2, hsound2⟩ := ht
        -- Exact characterization of `D.returnEdges e`: `b ∈ D.returnEdges e` iff
        -- `∃ e' ∈ out (D.edgeDst e), b ∈ D.returnEdges e' ∧ retH D b < D.height (D.edgeSrc e)`!
        have hret_iff : ∀ b, b ∈ D.returnEdges e ↔
            (∃ e' ∈ out (D.edgeDst e), b ∈ D.returnEdges e') ∧ retH D b < D.height (D.edgeSrc e) := by
          intro b
          constructor
          · intro hb
            have hprops := D.mem_returnEdges_props hG hb
            obtain ⟨e', he'_lt, he'_src, hb_e'⟩ :=
              D.exists_unique_out_of_mem_returnEdges hG he htree hb
            exact ⟨⟨e', (hout.mem_iff _ hv_lt e').mpr ⟨he'_lt, he'_src⟩, hb_e'⟩, hprops.2.2.2.2⟩
          · rintro ⟨⟨e', he', hb_e'⟩, hlt_h⟩
            obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp he'
            exact D.returnEdges_mono_tree hG he htree he'_lt he'_src hb_e' hlt_h
        refine ⟨SignForest.extends_trans hext1 hext2, ?_, ?_⟩
        · intro b hnot_e
          have hnot_out : ∀ e' ∈ out (D.edgeDst e), ¬ subEdges D e' b := fun e' he' hb' => by
            obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp he'
            exact hnot_e (subEdges_mono_tree he'_lt htree he'_src hb')
          have hnot_S1 : b ∉ stackEdges S1 := fun hm => by
            obtain ⟨e', he', hsub⟩ := hinv1.edge_subEdges hG hm
            exact hnot_out e' he' hsub
          have h2 := hunc2 b hnot_S1
          have h1 := hfr1 b hnot_out
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
        · refine ⟨hF2, hord2, hne2, hsort2, hch2, hnd2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · -- `subset`
            intro b hb
            obtain ⟨hb1, hlt_h⟩ := (hmem2 b).mp hb
            exact ⟨e, List.mem_singleton_self e, (hret_iff b).mpr ⟨hinv1.subset b hb1, hlt_h⟩⟩
          · -- `rep`
            intro e0 he0 b hb
            rw [List.mem_singleton.mp he0] at hb
            obtain ⟨⟨e', he', hb_e'⟩, hlt_h⟩ := (hret_iff b).mp hb
            obtain ⟨r, hr1, hr_h, hside⟩ := hinv1.rep e' he' b hb_e'
            exact ⟨r, (hmem2 r).mpr ⟨hr1, hr_h.symm ▸ hlt_h⟩, hr_h,
              fun side hs => hside side (SignForest.respects_of_extends hext2 hs)⟩
          · -- `min_isolated`
            intro e0 he0 _ P' hP' ⟨b, hbP', hble⟩
            rw [List.mem_singleton.mp he0] at hble
            obtain ⟨P, hP1, hsubP, hlenP⟩ := hsubP2 P' hP'
            have hbP : b ∈ P.edges := hsubP b hbP'
            -- Since `b ∈ stackEdges res.2`, `retH D b < D.height (D.edgeSrc e)` and `D.lowpt e ≤ retH D b`.
            -- So `D.lowpt e < D.height (D.edgeSrc e)`, hence `∃ b₀ ∈ D.returnEdges e, retH D b₀ = D.lowpt e`,
            -- which lies in some `e_min ∈ out (D.edgeDst e)` with `D.lowpt e_min = D.lowpt e`!
            have hb_in2 : b ∈ stackEdges res.2 := mem_stackEdges.mpr ⟨P', hP', hbP'⟩
            have hb_ret_e : b ∈ D.returnEdges e :=
              (hret_iff b).mpr ⟨hinv1.subset b ((hmem2 b).mp hb_in2).1, ((hmem2 b).mp hb_in2).2⟩
            have hlt_hu : D.lowpt e < D.height (D.edgeSrc e) := by
              have h1 := ((hmem2 b).mp hb_in2).2
              have h2 := (D.mem_returnEdges_props hG hb_ret_e).2.2.2.1
              unfold retH at h1; wr_omega
            obtain ⟨b₀, hb₀_ret, hb₀_h⟩ := D.exists_returnEdge_lowpt hlt_hu
            obtain ⟨⟨e_min, he_min, hb₀_emin⟩, _⟩ := (hret_iff b₀).mp hb₀_ret
            have hlp_emin_le : D.lowpt e_min ≤ D.lowpt e := by
              have := (D.mem_returnEdges_props hG hb₀_emin).2.2.2.1
              wr_omega
            have hlp_emin_min : ∀ e' ∈ out (D.edgeDst e), D.lowpt e_min ≤ D.lowpt e' := by
              intro e' he'
              by_cases hlt' : D.lowpt e' < D.height (D.edgeSrc e)
              · have hlt'_dst : D.lowpt e' < D.height (D.edgeSrc e') := by
                  rw [((hout.mem_iff _ hv_lt e').mp he').2, hh_succ]; wr_omega
                obtain ⟨b', hb'_ret, hb'_h⟩ := D.exists_returnEdge_lowpt hlt'_dst
                have hb'_e : b' ∈ D.returnEdges e :=
                  (hret_iff b').mpr ⟨⟨e', he', hb'_ret⟩, by unfold retH; wr_omega⟩
                have := (D.mem_returnEdges_props hG hb'_e).2.2.2.1
                wr_omega
              · wr_omega
            have hP_len1 := hinv1.min_isolated e_min he_min hlp_emin_min P hP1
              ⟨b, hbP, le_trans hble (by
                have := hlp_emin_min e_min he_min
                -- Actually we need `D.lowpt e ≤ D.lowpt e_min` too:
                have hge_e : D.lowpt e ≤ D.lowpt e_min := by
                  have hlt'_dst : D.lowpt e_min < D.height (D.edgeSrc e_min) := by
                    rw [((hout.mem_iff _ hv_lt e_min).mp he_min).2, hh_succ]; wr_omega
                  obtain ⟨b', hb'_ret, hb'_h⟩ := D.exists_returnEdge_lowpt hlt'_dst
                  have hb'_e : b' ∈ D.returnEdges e :=
                    (hret_iff b').mpr ⟨⟨e_min, he_min, hb'_ret⟩, by unfold retH; wr_omega⟩
                  have := (D.mem_returnEdges_props hG hb'_e).2.2.2.1
                  wr_omega
                wr_omega)⟩
            wr_omega
          · -- `min_unique`
            intro e0 he0 _ x hx y hy hxle hyle
            rw [List.mem_singleton.mp he0] at hxle hyle
            have hx_ret : x ∈ D.returnEdges e :=
              (hret_iff x).mpr ⟨hinv1.subset x ((hmem2 x).mp hx).1, ((hmem2 x).mp hx).2⟩
            have hlt_hu : D.lowpt e < D.height (D.edgeSrc e) := by
              have h1 := ((hmem2 x).mp hx).2
              have h2 := (D.mem_returnEdges_props hG hx_ret).2.2.2.1
              unfold retH at h1; wr_omega
            obtain ⟨b₀, hb₀_ret, hb₀_h⟩ := D.exists_returnEdge_lowpt hlt_hu
            obtain ⟨⟨e_min, he_min, hb₀_emin⟩, _⟩ := (hret_iff b₀).mp hb₀_ret
            have hlp_emin_le : D.lowpt e_min ≤ D.lowpt e := by
              have := (D.mem_returnEdges_props hG hb₀_emin).2.2.2.1; wr_omega
            have hlp_emin_min : ∀ e' ∈ out (D.edgeDst e), D.lowpt e_min ≤ D.lowpt e' := by
              intro e' he'
              by_cases hlt' : D.lowpt e' < D.height (D.edgeSrc e)
              · have hlt'_dst : D.lowpt e' < D.height (D.edgeSrc e') := by
                  rw [((hout.mem_iff _ hv_lt e').mp he').2, hh_succ]; wr_omega
                obtain ⟨b', hb'_ret, hb'_h⟩ := D.exists_returnEdge_lowpt hlt'_dst
                have hb'_e : b' ∈ D.returnEdges e :=
                  (hret_iff b').mpr ⟨⟨e', he', hb'_ret⟩, by unfold retH; wr_omega⟩
                have := (D.mem_returnEdges_props hG hb'_e).2.2.2.1; wr_omega
              · wr_omega
            have hge_e : D.lowpt e ≤ D.lowpt e_min := by
              have hlt'_dst : D.lowpt e_min < D.height (D.edgeSrc e_min) := by
                rw [((hout.mem_iff _ hv_lt e_min).mp he_min).2, hh_succ]; wr_omega
              obtain ⟨b', hb'_ret, hb'_h⟩ := D.exists_returnEdge_lowpt hlt'_dst
              have hb'_e : b' ∈ D.returnEdges e :=
                (hret_iff b').mpr ⟨⟨e_min, he_min, hb'_ret⟩, by unfold retH; wr_omega⟩
              have := (D.mem_returnEdges_props hG hb'_e).2.2.2.1; wr_omega
            exact hinv1.min_unique e_min he_min hlp_emin_min x ((hmem2 x).mp hx).1
              y ((hmem2 y).mp hy).1 (by wr_omega) (by wr_omega)
          · -- `unif_below`
            intro side hresp e0 he0 _ w hw hanc
            rw [List.mem_singleton.mp he0] at hanc
            have hresp1 : F1.Respects side := SignForest.respects_of_extends hext2 hresp
            by_cases heq : D.edgeDst e = w
            · subst heq; exact hinv1.lowptUniform_of_respects hresp1
            · obtain ⟨e', he'_lt, ht', hsrc', hanc'⟩ := D.exists_child_anc hG hw hanc heq
              exact hinv1.unif_below side hresp1 e' ((hout.mem_iff _ hv_lt e').mpr ⟨he'_lt, hsrc'⟩) ht' w hw hanc'
          · -- `complete`
            intro side hpsat
            have hsub : SubtreeSat D out e side := prefixSat_singleton_iff.mp hpsat
            exact hcomp2 side (hinv1.complete side ((subtreeSat_tree_iff hG hout he htree).mp hsub))
          · -- `sound`
            intro side hresp hsat
            have hsat1 : StackSat S1 side := hsound2 side hresp hsat
            have hpsat1 : PrefixSat D out (out (D.edgeDst e)) side :=
              hinv1.sound side (SignForest.respects_of_extends hext2 hresp) hsat1
            exact prefixSat_singleton_iff.mpr ((subtreeSat_tree_iff hG hout he htree).mpr hpsat1)

/-- Exact specification of `solveVertex D out F r` for a DFS root `r < G.n` (`D.parentEdge r = none`). -/
theorem solveVertex_spec (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {F : SignForest} {r : ℕ}
    (hr : r < G.n) (_hroot : D.parentEdge r = none)
    (hF : ForestInv G F)
    (hfresh : ∀ b < G.m, D.isTree b = false → D.Anc r (D.edgeSrc b) → F.ref b = none) :
    match solveVertex D out F r with
    | none => ∀ side, ¬ PrefixSat D out (out r) side
    | some F' =>
      ForestInv G F' ∧
      F.Extends F' ∧
      (∀ b, (∀ w < G.n, D.Anc r w → D.edgeSrc b ≠ w) → F'.ref b = F.ref b ∧ F'.flip b = F.flip b) ∧
      (∀ side, F'.Respects side → ∀ w < G.n, D.Anc r w →
        ForkSat D (out w) side ∧ LowptUniformAt D (out w) side) := by
  have hm := mergeOutList_spec hG (D := D) (out := out)
    (solveE := fun F' e' => solveEdge D out F' (G.n + 1) e')
    hF (hout.nodup r hr)
    (fun e' he' => ((hout.mem_iff r hr e').mp he').1)
    (fun e' he' => ((hout.mem_iff r hr e').mp he').2)
    (hout.sorted r hr)
    (fun e' he' b hb => by
      obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff r hr e').mp he'
      obtain ⟨hb_lt, hb_back, rfl | ⟨ht', hanc'⟩⟩ := hb
      · exact hfresh b hb_lt hb_back (he'_src ▸ Relation.ReflTransGen.refl)
      · have hstep : IsParent D.parentEdge D.edgeSrc r (D.edgeDst e') :=
          ⟨e', D.tree_parent e' he'_lt ht', he'_src⟩
        exact hfresh b hb_lt hb_back (Relation.ReflTransGen.head hstep hanc'))
    (fun F0 e' he' hF0 hfr0 => by
      obtain ⟨he'_lt, _⟩ := (hout.mem_iff r hr e').mp he'
      exact solveEdge_spec hG hout (G.n + 1) F0 e' he'_lt (by wr_omega) hF0 hfr0)
  simp only [solveVertex]
  cases hmo : mergeOutList D (fun F' e' => solveEdge D out F' (G.n + 1) e') F (out r) with
  | none =>
    rw [hmo] at hm; exact hm
  | some p1 =>
    rcases p1 with ⟨F1, S1⟩
    rw [hmo] at hm
    obtain ⟨hext1, hfr1, hinv1⟩ := hm
    have ht := trimStack_spec (D := D) (h := 0)
      hinv1.forest hinv1.ordered hinv1.nonempty hinv1.sorted hinv1.chains hinv1.nodup
      (fun x hx => hinv1.edge_lt hG hx)
    wr_set res := trimStack D 0 F1 S1
    obtain ⟨hF2, hext2, hunc2, _, hne2, _, _, _, hmem2, _, _, hsound2⟩ := ht
    have hS2_nil : res.2 = [] := by
      cases h2 : res.2 with
      | nil => rfl
      | cons P _ =>
        have hP : P ∈ res.2 := h2 ▸ List.mem_cons_self ..
        obtain ⟨x, hx⟩ : ∃ x, x ∈ P.edges := by
          rcases hne2 P hP with hL | hR
          · obtain ⟨a, _, ha⟩ := List.exists_cons_of_ne_nil hL
            exact ⟨a, MPair.mem_edges.mpr (Or.inl (ha ▸ List.mem_cons_self ..))⟩
          · obtain ⟨a, _, ha⟩ := List.exists_cons_of_ne_nil hR
            exact ⟨a, MPair.mem_edges.mpr (Or.inr (ha ▸ List.mem_cons_self ..))⟩
        have hlt0 := ((hmem2 x).mp (mem_stackEdges.mpr ⟨P, hP, hx⟩)).2
        wr_omega
    refine ⟨hF2, SignForest.extends_trans hext1 hext2, ?_, ?_⟩
    · intro b hb_not
      have hnot_out : ∀ e' ∈ out r, ¬ subEdges D e' b := fun e' he' hb' => by
        obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff r hr e').mp he'
        obtain ⟨hb_lt, _, rfl | ⟨ht', hanc'⟩⟩ := hb'
        · exact hb_not r hr Relation.ReflTransGen.refl he'_src
        · have hstep : IsParent D.parentEdge D.edgeSrc r (D.edgeDst e') :=
            ⟨e', D.tree_parent e' he'_lt ht', he'_src⟩
          exact hb_not (D.edgeSrc b) (D.edge_lt hG hb_lt).1 (Relation.ReflTransGen.head hstep hanc') rfl
      have hnot_S1 : b ∉ stackEdges S1 := fun hm => by
        obtain ⟨e', he', hsub⟩ := hinv1.edge_subEdges hG hm
        exact hnot_out e' he' hsub
      have h2 := hunc2 b hnot_S1
      have h1 := hfr1 b hnot_out
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · intro side hresp2 w hw hanc
      have hsat2 : StackSat res.2 side := fun P hP => by rw [hS2_nil] at hP; simp at hP
      have hsat1 : StackSat S1 side := hsound2 side hresp2 hsat2
      have hresp1 : F1.Respects side := SignForest.respects_of_extends hext2 hresp2
      have hpsat1 : PrefixSat D out (out r) side := hinv1.sound side hresp1 hsat1
      by_cases heq : r = w
      · subst heq; exact ⟨hpsat1.1, hinv1.lowptUniform_of_respects hresp1⟩
      · obtain ⟨e', he'_lt, ht', hsrc', hanc'⟩ := D.exists_child_anc hG hw hanc heq
        exact ⟨hpsat1.2 e' ((hout.mem_iff r hr e').mpr ⟨he'_lt, hsrc'⟩) ht' w hw hanc',
          hinv1.unif_below side hresp1 e' ((hout.mem_iff r hr e').mpr ⟨he'_lt, hsrc'⟩) ht' w hw hanc'⟩

/-- Inductive specification of the root loop in `solveAll`. -/
theorem solveAll_spec (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) :
    match solveAll D out with
    | none => ¬ D.HasLRPartition
    | some F => ForestInv G F ∧ D.IsLRPartition (F.Eval (G.m + 1)) ∧ LowptUniform D (F.Eval (G.m + 1)) := by
  suffices ∀ (k : ℕ), k ≤ G.n →
      match (List.range k).foldlM (fun F v =>
        match D.parentEdge v with
        | none => solveVertex D out F v
        | some _ => some F) SignForest.empty with
      | none => ¬ D.HasLRPartition
      | some F =>
        ForestInv G F ∧
        (∀ b < G.m, D.isTree b = false → (∀ r < k, D.parentEdge r = none → ¬ D.Anc r (D.edgeSrc b)) →
          F.ref b = none) ∧
        (∀ side, F.Respects side → ∀ r < k, D.parentEdge r = none →
          ∀ w < G.n, D.Anc r w → ForkSat D (out w) side ∧ LowptUniformAt D (out w) side) by
    have h := this G.n le_rfl
    change match solveAll D out with
      | none => ¬ D.HasLRPartition
      | some F =>
        ForestInv G F ∧
        (∀ b < G.m, D.isTree b = false → (∀ r < G.n, D.parentEdge r = none → ¬ D.Anc r (D.edgeSrc b)) →
          F.ref b = none) ∧
        (∀ side, F.Respects side → ∀ r < G.n, D.parentEdge r = none →
          ∀ w < G.n, D.Anc r w → ForkSat D (out w) side ∧ LowptUniformAt D (out w) side) at h
    cases hsa : solveAll D out with
    | none => rw [hsa] at h; exact h
    | some F =>
      rw [hsa] at h
      obtain ⟨hF, _, hsat⟩ := h
      refine ⟨hF,
        (isLRPartition_iff_forall_forkSat hout).mpr fun w hw => ?_,
        (lowptUniform_iff_forall hout).mpr fun w hw => ?_⟩
      · obtain ⟨hr_lt, hr_none, hr_anc⟩ := D.root_spec hG hw
        exact (hsat (F.Eval (G.m + 1)) hF.eval_respects (D.root w) hr_lt hr_none w hw hr_anc).1
      · obtain ⟨hr_lt, hr_none, hr_anc⟩ := D.root_spec hG hw
        exact (hsat (F.Eval (G.m + 1)) hF.eval_respects (D.root w) hr_lt hr_none w hw hr_anc).2
  intro k
  induction k with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldlM_nil]
    exact ⟨ForestInv.empty G, fun _ _ _ _ => rfl, fun _ _ _ h => by wr_omega⟩
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldlM_append]
    have hprev := ih (by wr_omega)
    cases hf : (List.range k).foldlM (fun F v =>
        match D.parentEdge v with
        | none => solveVertex D out F v
        | some _ => some F) SignForest.empty with
    | none =>
      rw [hf] at hprev
      simp only [bind, Option.bind_none]
      exact hprev
    | some F0 =>
      rw [hf] at hprev
      obtain ⟨hF0, hfresh0, hsat0⟩ := hprev
      simp only [bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
      cases hpe : D.parentEdge k with
      | some _ =>
        simp only [Option.bind_some]
        refine ⟨hF0, fun b hb hbt hnot => hfresh0 b hb hbt fun r hr hroot => hnot r (by wr_omega) hroot,
          fun side hresp r hr hroot w hw hanc => ?_⟩
        have hlt : r < k := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h1 | rfl
          · exact h1
          · rw [hpe] at hroot; cases hroot
        exact hsat0 side hresp r hlt hroot w hw hanc
      | none =>
        have hk_lt : k < G.n := by wr_omega
        have hfresh_k : ∀ b < G.m, D.isTree b = false → D.Anc k (D.edgeSrc b) → F0.ref b = none := by
          intro b hb hbt hanc_k
          refine hfresh0 b hb hbt fun r hr hroot hanc_r => ?_
          have hsb : D.edgeSrc b < G.n := (D.edge_lt hG hb).1
          have hr1 := D.root_eq_of_anc hG hsb hanc_k
          have hr2 := D.root_eq_of_anc hG hsb hanc_r
          have hk_root : D.root k = k := by
            obtain ⟨_, hnr, hanc_rr⟩ := D.root_spec hG hk_lt
            exact D.anc_antisymm hG (D.root_spec hG hk_lt).1 hk_lt hanc_rr
              (by
                cases Relation.ReflTransGen.cases_tail hanc_rr with
                | inl heq => rw [← heq]; exact Relation.ReflTransGen.refl
                | inr h => obtain ⟨_, _, ⟨_, hpe', _⟩⟩ := h; rw [hpe] at hpe'; cases hpe')
          have hr_root : D.root r = r := by
            obtain ⟨hr_lt', _, hanc_rr⟩ := D.root_spec hG (by wr_omega : r < G.n)
            exact D.anc_antisymm hG hr_lt' (by wr_omega) hanc_rr
              (by
                cases Relation.ReflTransGen.cases_tail hanc_rr with
                | inl heq => rw [← heq]; exact Relation.ReflTransGen.refl
                | inr h => obtain ⟨_, _, ⟨_, hpe', _⟩⟩ := h; rw [hroot] at hpe'; cases hpe')
          rw [hk_root] at hr1; rw [hr_root] at hr2; wr_omega
        have hsv := solveVertex_spec hG hout hk_lt hpe hF0 hfresh_k
        cases hsv_eq : solveVertex D out F0 k with
        | none =>
          rw [hsv_eq] at hsv
          simp only [Option.bind_none]
          rintro ⟨side, hLR⟩
          have hall := (isLRPartition_iff_forall_forkSat hout).mp hLR
          exact hsv side ⟨hall k hk_lt, fun e he _ w hw _ => hall w hw⟩
        | some F1 =>
          rw [hsv_eq] at hsv
          simp only [Option.bind_some]
          obtain ⟨hF1, hext1, hunc1, hsat1⟩ := hsv
          refine ⟨hF1, fun b hb hbt hnot => ?_, fun side hresp r hr hroot w hw hanc => ?_⟩
          · have h1 := hunc1 b fun w _ hanc_k hsrc_eq =>
              hnot k (Nat.lt_succ_self k) hpe (hsrc_eq ▸ hanc_k)
            exact h1.1.trans (hfresh0 b hb hbt fun r hr hroot => hnot r (by wr_omega) hroot)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
            · exact hsat0 side (SignForest.respects_of_extends hext1 hresp) r hlt hroot w hw hanc
            · exact hsat1 side hresp w hw hanc

/-- Soundness of the Brandes constraint solver: if `solveAll D out = some F`, then `F` is acyclic
and `F.Eval (G.m + 1)` is a valid left-right partition of `D`. -/
theorem solveAll_sound (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {F : SignForest} (h : solveAll D out = some F) :
    ForestInv G F ∧ D.IsLRPartition (F.Eval (G.m + 1)) ∧ LowptUniform D (F.Eval (G.m + 1)) := by
  have hsp := solveAll_spec hG hout
  rwa [h] at hsp

/-- Completeness of the Brandes constraint solver: if `D.HasLRPartition`, then `solveAll D out`
succeeds. -/
theorem solveAll_complete (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) (hLR : D.HasLRPartition) :
    (solveAll D out).isSome = true := by
  have hsp := solveAll_spec hG hout
  cases h : solveAll D out with
  | none => rw [h] at hsp; exact absurd hLR hsp
  | some _ => rfl

end Solver

end MinorDecomp.Planarity
