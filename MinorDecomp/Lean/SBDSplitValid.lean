module

public import MinorDecomp.Lean.SBDSplitHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Validity of the state after a single split (Korhonen, Lemma 8.2)

`isSplitState_valid`: a state `S'` related to a valid store `S` by `IsSplitState`
(`SBDSplitHelpers.lean`) satisfies `S'.Valid G` and `S'.ValidAdh G`, and its decomposition is the
split of the decomposition of `S` at `t` by `C` (`SuperbranchDecomp.IsSplitOf`, via
`SBDTreeMath.IsSplitGraph` and `SuperbranchDecomp.bd_torso`). This is the correctness part of the
program of Korhonen, Lemma 8.2 (`lem:sbdchippingalgo`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- **Pure Lemma 8.2 correctness theorem**: any post-state `S'` satisfying `IsSplitState S S' t C mapOut`
for an internal node `t` and `C ⊆ E(torso(t))` (`|C| ≥ 2`, `|C̄| ≥ 2`) satisfies `S'.Valid G`,
`S'.ValidAdh G`, and `SuperbranchDecomp.IsSplitOf hV'.toSBD hV.toSBD tN C_nbrs tCN' tN' π`. -/
theorem isSplitState_valid {G : HGraph ℕ ℕ} {S S' : SBDState} {t : ℕ} {C mapOut : List ℕ}
    (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C mapOut) :
    let hV := hVA.1
    let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
    have ht_deg : 2 ≤ S.activeTree.degree tN := by
      by_contra hlt
      have h1 := (hV.leaf_flag tN).1.mpr (by wr_omega)
      have := hSp.t_int; dsimp only [tN] at h1; wr_omega
    let C_nbrs := C.toFinset.image (arenaEdgeNbr hV tN ht_deg)
    ∃ (hV' : S'.Valid G) (tCN' tN' : S'.ActiveNode) (π : S'.ActiveNode → S.ActiveNode),
      tCN'.1 = S.nodeNext ∧ tN'.1 = t ∧
      (∀ x' : S'.ActiveNode, (π x').1 = if x'.1 = S.nodeNext then t else x'.1) ∧
      S'.ValidAdh G ∧
      SuperbranchDecomp.IsSplitOf hV'.toSBD hV.toSBD tN C_nbrs tCN' tN' π := by
  classical
  obtain ⟨hV, hadh⟩ := hVA
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht_lt_next : t < S.nodeNext := hV.active_lt t hSp.t_lt hSp.t_act
  have ht_ne_tC : t ≠ S.nodeNext := by wr_omega
  have ht_deg : 2 ≤ S.activeTree.degree tN := by
    by_contra hlt
    have h1 := (hV.leaf_flag tN).1.mpr (by wr_omega)
    have := hSp.t_int; dsimp only [tN] at h1; wr_omega
  have htC_cap : S.nodeNext < S'.capN := by
    have := hSp.struct'.nodeNext_le; rw [hSp.nodeNext_eq] at this; wr_omega
  let tCN' : S'.ActiveNode := ⟨S.nodeNext, htC_cap, hSp.nActive_tC⟩
  let tN' : S'.ActiveNode := ⟨t, hSp.capN_eq ▸ hSp.t_lt, by rw [hSp.nActive_other t ht_ne_tC]; exact hSp.t_act⟩
  have htCN'_ne_tN' : tCN' ≠ tN' := fun h => ht_ne_tC (congrArg Subtype.val h).symm
  let C_nbrs := C.toFinset.image (arenaEdgeNbr hV tN ht_deg)
  -- Active node and tree-edge characterizations in `S'`.
  have hS'_act_lt : ∀ x < S'.capN, S'.nActive.getD x 0 = 1 → x < S'.nodeNext := fun x hx ha => by
    by_cases hxc : x = S.nodeNext
    · rw [hxc, hSp.nodeNext_eq]; wr_omega
    · rw [hSp.nActive_other x hxc] at ha
      have := hV.active_lt x (hSp.capN_eq ▸ hx) ha; rw [hSp.nodeNext_eq]; wr_omega
  have hte'_iff : ∀ te, S'.isActiveTE te ↔ te = S.teNext ∨ S.isActiveTE te := fun te => by
    constructor
    · rintro ⟨h1, h2, ha⟩
      by_cases hte : te = S.teNext
      · exact Or.inl hte
      · rw [hSp.teActive_other te hte] at ha
        exact Or.inr ⟨h1, by rw [hSp.teNext_eq] at h2; wr_omega, ha⟩
    · rintro (rfl | ⟨h1, h2, ha⟩)
      · exact ⟨hV.teNext_pos, by rw [hSp.teNext_eq]; wr_omega, hSp.teActive_new⟩
      · exact ⟨h1, by rw [hSp.teNext_eq]; wr_omega, by rw [hSp.teActive_other te (by wr_omega)]; exact ha⟩
  -- Quotient map `π : S'.ActiveNode → S.ActiveNode` mapping `tCN' ↦ tN` and fixing all others.
  let π : S'.ActiveNode → S.ActiveNode := fun x' =>
    if hx : x'.1 = S.nodeNext then tN
    else ⟨x'.1, hSp.capN_eq ▸ x'.2.1, by rw [← hSp.nActive_other x'.1 hx]; exact x'.2.2⟩
  have hπ_val : ∀ x' : S'.ActiveNode, (π x').1 = if x'.1 = S.nodeNext then t else x'.1 := fun x' => by
    dsimp only [π]; split_ifs <;> rfl
  have hπ_tC : π tCN' = tN := Subtype.ext (by simp [hπ_val, tCN', tN])
  have hπ_tN : π tN' = tN := Subtype.ext (by simp [hπ_val, tN', tN, ht_ne_tC])
  have hπ_surj : Function.Surjective π := fun y => by
    have hy_ne : y.1 ≠ S.nodeNext := by have := hV.active_lt y.1 y.2.1 y.2.2; wr_omega
    refine ⟨⟨y.1, by rw [hSp.capN_eq]; exact y.2.1, by rw [hSp.nActive_other y.1 hy_ne]; exact y.2.2⟩,
      Subtype.ext (by rw [hπ_val, ite_eq_right hy_ne])⟩
  have hπ_inj : ∀ x' y' : S'.ActiveNode, π x' = π y' →
      x' = y' ∨ (x' = tCN' ∧ y' = tN') ∨ (x' = tN' ∧ y' = tCN') := by
    intro x' y' heq
    have hv := congrArg Subtype.val heq
    rw [hπ_val, hπ_val] at hv
    split_ifs at hv with hx hy hy
    · exact Or.inl (Subtype.ext (hx.trans hy.symm))
    · exact Or.inr (Or.inl ⟨Subtype.ext hx, Subtype.ext hv.symm⟩)
    · exact Or.inr (Or.inr ⟨Subtype.ext hv, Subtype.ext hy⟩)
    · exact Or.inl (Subtype.ext hv)
  -- `te_valid` for `S'`.
  have hte_valid' : ∀ te, S'.isActiveTE te →
      let u := S'.hNode.getD (2 * te) 0
      let v := S'.hNode.getD (2 * te + 1) 0
      u < S'.nodeNext ∧ S'.nActive.getD u 0 = 1 ∧
      v < S'.nodeNext ∧ S'.nActive.getD v 0 = 1 ∧ u ≠ v ∧
      S'.hOpp.getD (2 * te) 0 = 2 * te + 1 ∧ S'.hOpp.getD (2 * te + 1) 0 = 2 * te ∧
      S'.hEdge.getD (2 * te) 0 = te ∧ S'.hEdge.getD (2 * te + 1) 0 = te := by
    intro te hte'
    rcases (hte'_iff te).mp hte' with rfl | hteS
    · refine ⟨by rw [hSp.hNew.1, hSp.nodeNext_eq]; wr_omega,
        by rw [hSp.hNew.1, hSp.nActive_other t ht_ne_tC]; exact hSp.t_act,
        by rw [hSp.hNew.2.1, hSp.nodeNext_eq]; wr_omega,
        by rw [hSp.hNew.2.1]; exact hSp.nActive_tC,
        by rw [hSp.hNew.1, hSp.hNew.2.1]; exact ht_ne_tC,
        hSp.hNew.2.2.1, hSp.hNew.2.2.2.1, hSp.hNew.2.2.2.2.1, hSp.hNew.2.2.2.2.2⟩
    · have hv := hV.te_valid te hteS
      have hlt2 : 2 * te + 1 < 2 * S.teNext := by have := hteS.2.1; wr_omega
      have h0 := hSp.hNode_old te hteS (2 * te) (by simp)
      have h1 := hSp.hNode_old te hteS (2 * te + 1) (by simp)
      have hlt_u : S'.hNode.getD (2 * te) 0 < S'.nodeNext := by
        rw [h0]; split_ifs <;> rw [hSp.nodeNext_eq] <;> wr_omega
      have hact_u : S'.nActive.getD (S'.hNode.getD (2 * te) 0) 0 = 1 := by
        rw [h0]; split_ifs
        · exact hSp.nActive_tC
        · rw [hSp.nActive_other _ (by wr_omega)]; exact hv.2.1
      have hlt_v : S'.hNode.getD (2 * te + 1) 0 < S'.nodeNext := by
        rw [h1]; split_ifs <;> rw [hSp.nodeNext_eq] <;> wr_omega
      have hact_v : S'.nActive.getD (S'.hNode.getD (2 * te + 1) 0) 0 = 1 := by
        rw [h1]; split_ifs
        · exact hSp.nActive_tC
        · rw [hSp.nActive_other _ (by wr_omega)]; exact hv.2.2.2.1
      have hne_uv : S'.hNode.getD (2 * te) 0 ≠ S'.hNode.getD (2 * te + 1) 0 := by
        rw [h0, h1]; split_ifs with c0 c1 c1
        · exact (hv.2.2.2.2.1 (c0.1.trans c1.1.symm)).elim
        · wr_omega
        · wr_omega
        · exact hv.2.2.2.2.1
      exact ⟨hlt_u, hact_u, hlt_v, hact_v, hne_uv,
        by rw [hSp.hOpp_old _ (by wr_omega)]; exact hv.2.2.2.2.2.1,
        by rw [hSp.hOpp_old _ hlt2]; exact hv.2.2.2.2.2.2.1,
        by rw [hSp.hEdge_old _ (by wr_omega)]; exact hv.2.2.2.2.2.2.2.1,
        by rw [hSp.hEdge_old _ hlt2]; exact hv.2.2.2.2.2.2.2.2⟩
  -- `IsSplitGraph S.activeTree S'.activeTree tN C_nbrs tCN' tN' π`.
  have hSG : IsSplitGraph S.activeTree S'.activeTree tN (C_nbrs : Set S.ActiveNode) tCN' tN' π := by
    have hadj_new : S'.activeTree.Adj tCN' tN' :=
      ⟨htCN'_ne_tN', S.teNext, (hte'_iff _).mpr (Or.inl rfl), Or.inr ⟨hSp.hNew.1, hSp.hNew.2.1⟩⟩
    have hadj_of_ne : ∀ x' y' : S'.ActiveNode, S'.activeTree.Adj x' y' → π x' ≠ π y' →
        S.activeTree.Adj (π x') (π y') := by
      intro x' y' ⟨hne, te, hte', hend⟩ hneπ
      rcases (hte'_iff te).mp hte' with rfl | hteS
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hSp.hNew.1] at h1; rw [hSp.hNew.2.1] at h2
          exact (hneπ (by rw [show x' = tN' from Subtype.ext h1.symm, show y' = tCN' from Subtype.ext h2.symm, hπ_tN, hπ_tC])).elim
        · rw [hSp.hNew.1] at h1; rw [hSp.hNew.2.1] at h2
          exact (hneπ (by rw [show y' = tN' from Subtype.ext h1.symm, show x' = tCN' from Subtype.ext h2.symm, hπ_tN, hπ_tC])).elim
      · have h0 := hSp.hNode_old te hteS (2 * te) (by simp)
        have h1 := hSp.hNode_old te hteS (2 * te + 1) (by simp)
        have hv := hV.te_valid te hteS
        have hmap_end : ∀ h ∈ [2 * te, 2 * te + 1], ∀ z' : S'.ActiveNode,
            S'.hNode.getD h 0 = z'.1 → S.hNode.getD h 0 = (π z').1 := fun h hh z' hz => by
          rw [hSp.hNode_old te hteS h hh] at hz
          rw [hπ_val]
          split_ifs at hz with hc
          · rw [← hz, ite_eq_left rfl]; exact hc.1
          · have hlt : S.hNode.getD h 0 < S.nodeNext := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
              rcases hh with rfl | rfl
              · exact hv.1
              · exact hv.2.2.1
            rw [← hz, ite_eq_right (by wr_omega)]
        refine ⟨hneπ, te, hteS, ?_⟩
        rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨hmap_end _ (by simp) x' ha, hmap_end _ (by simp) y' hb⟩
        · exact Or.inr ⟨hmap_end _ (by simp) y' ha, hmap_end _ (by simp) x' hb⟩
    have hex_lift : ∀ {a b : S.ActiveNode}, S.activeTree.Adj a b →
        ∃ x' y' : S'.ActiveNode, π x' = a ∧ π y' = b ∧ S'.activeTree.Adj x' y' ∧ π x' ≠ π y' := by
      intro a b ⟨hne, te, hteS, hend⟩
      have hte' : S'.isActiveTE te := (hte'_iff te).mpr (Or.inr hteS)
      have hv' := hte_valid' te hte'
      let u' : S'.ActiveNode := ⟨S'.hNode.getD (2 * te) 0, lt_of_lt_of_le hv'.1 hSp.struct'.nodeNext_le, hv'.2.1⟩
      let v' : S'.ActiveNode := ⟨S'.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv'.2.2.1 hSp.struct'.nodeNext_le, hv'.2.2.2.1⟩
      have huv' : S'.activeTree.Adj u' v' := ⟨fun h => hv'.2.2.2.2.1 (congrArg Subtype.val h), te, hte', Or.inl ⟨rfl, rfl⟩⟩
      have hπu : (π u').1 = S.hNode.getD (2 * te) 0 := by
        have hno := hSp.hNode_old te hteS (2 * te) (by simp)
        rw [hπ_val]
        change (if S'.hNode.getD (2 * te) 0 = S.nodeNext then t else S'.hNode.getD (2 * te) 0) = _
        rw [hno]
        by_cases hc : S.hNode.getD (2 * te) 0 = t ∧ S.hTorsoE.getD (2 * te) 0 ∈ C
        · rw [ite_eq_left hc, ite_eq_left rfl]; exact hc.1.symm
        · have := (hV.te_valid te hteS).1; rw [ite_eq_right hc, ite_eq_right (by wr_omega)]
      have hπv : (π v').1 = S.hNode.getD (2 * te + 1) 0 := by
        have hno := hSp.hNode_old te hteS (2 * te + 1) (by simp)
        rw [hπ_val]
        change (if S'.hNode.getD (2 * te + 1) 0 = S.nodeNext then t else S'.hNode.getD (2 * te + 1) 0) = _
        rw [hno]
        by_cases hc : S.hNode.getD (2 * te + 1) 0 = t ∧ S.hTorsoE.getD (2 * te + 1) 0 ∈ C
        · rw [ite_eq_left hc, ite_eq_left rfl]; exact hc.1.symm
        · have := (hV.te_valid te hteS).2.2.1; rw [ite_eq_right hc, ite_eq_right (by wr_omega)]
      rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨u', v', Subtype.ext (hπu.trans ha), Subtype.ext (hπv.trans hb), huv',
          by rw [Subtype.ext (hπu.trans ha), Subtype.ext (hπv.trans hb)]; exact hne⟩
      · exact ⟨v', u', Subtype.ext (hπv.trans hb), Subtype.ext (hπu.trans ha), huv'.symm,
          by rw [Subtype.ext (hπv.trans hb), Subtype.ext (hπu.trans ha)]; exact hne⟩
    have hnbrs_tC : ∀ s' : S'.ActiveNode, S'.activeTree.Adj tCN' s' → s' ≠ tN' → (π s') ∈ (C_nbrs : Set S.ActiveNode) := by
      intro s' ⟨hne, te, hte', hend⟩ hsne
      rcases (hte'_iff te).mp hte' with rfl | hteS
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hSp.hNew.1] at h1; exact (ht_ne_tC h1).elim
        · rw [hSp.hNew.1] at h1; exact (hsne (Subtype.ext h1.symm)).elim
      · have hteV := hV.te_valid te hteS
        have hcheck : ∀ h ∈ [2 * te, 2 * te + 1], S'.hNode.getD h 0 = S.nodeNext →
            S.hNode.getD h 0 = t ∧ S.hTorsoE.getD h 0 ∈ C := fun h hh hval => by
          rw [hSp.hNode_old te hteS h hh] at hval
          split_ifs at hval with hc
          · exact hc
          · have hlt : S.hNode.getD h 0 < S.nodeNext := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
              rcases hh with rfl | rfl; exact hteV.1; exact hteV.2.2.1
            wr_omega
        have hside : ∃ h ∈ S.nodeHalfEdges t, S.hTorsoE.getD h 0 ∈ C ∧
            S.hNode.getD (S.hOpp.getD h 0) 0 = (π s').1 := by
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ⟨hnt, heC⟩ := hcheck (2 * te) (by simp) h1
            have hh : 2 * te ∈ S.nodeHalfEdges t := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 _).mpr
              ⟨⟨by rw [hteV.2.2.2.2.2.2.2.1]; exact hteS, Or.inl (by rw [hteV.2.2.2.2.2.2.2.1])⟩, hnt⟩
            refine ⟨2 * te, hh, heC, ?_⟩
            rw [hteV.2.2.2.2.2.1, hπ_val]
            rw [hSp.hNode_old te hteS (2 * te + 1) (by simp)] at h2
            split_ifs at h2 with hc
            · exact (hteV.2.2.2.2.1 (hnt.trans hc.1.symm)).elim
            · rw [← h2, ite_eq_right (by have := hteV.2.2.1; wr_omega)]
          · have ⟨hnt, heC⟩ := hcheck (2 * te + 1) (by simp) h2
            have hh : 2 * te + 1 ∈ S.nodeHalfEdges t := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 _).mpr
              ⟨⟨by rw [hteV.2.2.2.2.2.2.2.2]; exact hteS, Or.inr (by rw [hteV.2.2.2.2.2.2.2.2])⟩, hnt⟩
            refine ⟨2 * te + 1, hh, heC, ?_⟩
            rw [hteV.2.2.2.2.2.2.1, hπ_val]
            rw [hSp.hNode_old te hteS (2 * te) (by simp)] at h1
            split_ifs at h1 with hc
            · exact (hteV.2.2.2.2.1 (hc.1.trans hnt.symm)).elim
            · rw [← h1, ite_eq_right (by have := hteV.1; wr_omega)]
        obtain ⟨h, hh, heC, hopp⟩ := hside
        have heT : S.hTorsoE.getD h 0 ∈ S.torsoEdgeSet t :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩)
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨S.hTorsoE.getD h 0, List.mem_toFinset.mpr heC, Subtype.ext ?_⟩
        rw [arenaEdgeNbr_val hV ht_deg heT, (hV.arena_edge_of_half tN ht_deg h hh).2.1, hopp]
    have hnbrs_tR : ∀ s' : S'.ActiveNode, S'.activeTree.Adj tN' s' → s' ≠ tCN' → (π s') ∉ (C_nbrs : Set S.ActiveNode) := by
      intro s' ⟨hne, te, hte', hend⟩ hsne hmem
      rcases (hte'_iff te).mp hte' with rfl | hteS
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hSp.hNew.2.1] at h2; exact (hsne (Subtype.ext h2.symm)).elim
        · rw [hSp.hNew.2.1] at h2; exact (ht_ne_tC h2.symm).elim
      · have hteV := hV.te_valid te hteS
        have hcheck_not : ∀ h ∈ [2 * te, 2 * te + 1], S'.hNode.getD h 0 = t →
            S.hNode.getD h 0 = t ∧ S.hTorsoE.getD h 0 ∉ C := fun h hh hval => by
          rw [hSp.hNode_old te hteS h hh] at hval
          split_ifs at hval with hc
          · exact (ht_ne_tC hval.symm).elim
          · exact ⟨hval, fun hC => hc ⟨hval, hC⟩⟩
        have hside : ∃ h ∈ S.nodeHalfEdges t, S.hTorsoE.getD h 0 ∉ C ∧
            S.hNode.getD (S.hOpp.getD h 0) 0 = (π s').1 := by
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ⟨hnt, hnotC⟩ := hcheck_not (2 * te) (by simp) h1
            have hh : 2 * te ∈ S.nodeHalfEdges t := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 _).mpr
              ⟨⟨by rw [hteV.2.2.2.2.2.2.2.1]; exact hteS, Or.inl (by rw [hteV.2.2.2.2.2.2.2.1])⟩, hnt⟩
            refine ⟨2 * te, hh, hnotC, ?_⟩
            rw [hteV.2.2.2.2.2.1, hπ_val]
            rw [hSp.hNode_old te hteS (2 * te + 1) (by simp)] at h2
            split_ifs at h2 with hc
            · exact (hteV.2.2.2.2.1 (hnt.trans hc.1.symm)).elim
            · rw [← h2, ite_eq_right (by have := hteV.2.2.1; wr_omega)]
          · have ⟨hnt, hnotC⟩ := hcheck_not (2 * te + 1) (by simp) h2
            have hh : 2 * te + 1 ∈ S.nodeHalfEdges t := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 _).mpr
              ⟨⟨by rw [hteV.2.2.2.2.2.2.2.2]; exact hteS, Or.inr (by rw [hteV.2.2.2.2.2.2.2.2])⟩, hnt⟩
            refine ⟨2 * te + 1, hh, hnotC, ?_⟩
            rw [hteV.2.2.2.2.2.2.1, hπ_val]
            rw [hSp.hNode_old te hteS (2 * te) (by simp)] at h1
            split_ifs at h1 with hc
            · exact (hteV.2.2.2.2.1 (hc.1.trans hnt.symm)).elim
            · rw [← h1, ite_eq_right (by have := hteV.1; wr_omega)]
        obtain ⟨h, hh, hnotC, hopp⟩ := hside
        rw [Finset.mem_coe, Finset.mem_image] at hmem
        obtain ⟨e', he'C, heq⟩ := hmem
        have heT : S.hTorsoE.getD h 0 ∈ S.torsoEdgeSet t :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩)
        have heq_nbr : arenaEdgeNbr hV tN ht_deg (S.hTorsoE.getD h 0) = π s' := Subtype.ext (by
          rw [arenaEdgeNbr_val hV ht_deg heT, (hV.arena_edge_of_half tN ht_deg h hh).2.1, hopp])
        have he_eq := arenaEdgeNbr_injOn hV ht_deg (hSp.C_sub e' (List.mem_toFinset.mp he'C)) heT (heq.trans heq_nbr.symm)
        exact hnotC (he_eq ▸ List.mem_toFinset.mp he'C)
    have hadj_iff : ∀ x' y' : S'.ActiveNode, S.activeTree.Adj (π x') (π y') ↔
        (S'.activeTree.Adj x' y' ∧ ¬ ((x' = tCN' ∧ y' = tN') ∨ (x' = tN' ∧ y' = tCN'))) ∨
        (π x' = tN ∧ (S'.activeTree.Adj tCN' y' ∨ S'.activeTree.Adj tN' y') ∧ π y' ≠ tN) ∨
        (π y' = tN ∧ (S'.activeTree.Adj tCN' x' ∨ S'.activeTree.Adj tN' x') ∧ π x' ≠ tN) := by
      intro x' y'
      constructor
      · intro hadj
        obtain ⟨a', b', ha', hb', hab', hneab⟩ := hex_lift hadj
        have hx : x' = a' ∨ (x' = tCN' ∧ a' = tN') ∨ (x' = tN' ∧ a' = tCN') := hπ_inj x' a' ha'.symm
        have hy : y' = b' ∨ (y' = tCN' ∧ b' = tN') ∨ (y' = tN' ∧ b' = tCN') := hπ_inj y' b' hb'.symm
        rcases hx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hab', fun h => hneab (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hπ_tC, hπ_tN])⟩
        · exact Or.inr (Or.inr ⟨hπ_tC, Or.inr hab'.symm, hπ_tN ▸ hneab⟩)
        · exact Or.inr (Or.inr ⟨hπ_tN, Or.inl hab'.symm, hπ_tC ▸ hneab⟩)
        · exact Or.inr (Or.inl ⟨hπ_tC, Or.inr hab', (hπ_tN ▸ hneab).symm⟩)
        · exact (hneab (by rw [hπ_tN])).elim
        · exact (hneab (by rw [hπ_tN, hπ_tC])).elim
        · exact Or.inr (Or.inl ⟨hπ_tN, Or.inl hab', (hπ_tC ▸ hneab).symm⟩)
        · exact (hneab (by rw [hπ_tC, hπ_tN])).elim
        · exact (hneab (by rw [hπ_tC])).elim
      · rintro (⟨hab', hnot⟩ | ⟨hx, h1 | h1, hne⟩ | ⟨hy, h1 | h1, hne⟩)
        · exact hadj_of_ne x' y' hab' fun heq => by
            rcases hπ_inj x' y' heq with rfl | h | h
            · exact hab'.ne rfl
            · exact hnot (Or.inl h)
            · exact hnot (Or.inr h)
        · rw [hx, ← hπ_tC]; exact hadj_of_ne tCN' y' h1 (by rw [hπ_tC]; exact hne.symm)
        · rw [hx, ← hπ_tN]; exact hadj_of_ne tN' y' h1 (by rw [hπ_tN]; exact hne.symm)
        · rw [hy, ← hπ_tC]; exact (hadj_of_ne tCN' x' h1 (by rw [hπ_tC]; exact hne.symm)).symm
        · rw [hy, ← hπ_tN]; exact (hadj_of_ne tN' x' h1 (by rw [hπ_tN]; exact hne.symm)).symm
    exact ⟨⟨hadj_new, hπ_tC, hπ_tN, hπ_surj, hπ_inj, hadj_iff⟩, hnbrs_tC, hnbrs_tR⟩
  -- Tree property of `S'.activeTree` via `IsSplitGraph.isTree_of_split`!
  have hisTree' : S'.activeTree.IsTree := hSG.isTree_of_split hV.isTree
  -- Helper: `S'.node_dll` for every active node `x`.
  have hnode_dll' : ∀ x < S'.capN, S'.nActive.getD x 0 = 1 →
      ValidDLL (S'.nEdgeHead.getD x 0) S'.hPrev S'.hNext (2 * S'.teNext) (S'.nodeHalfEdges x) ∧
      (S'.nodeHalfEdges x).length = S'.nDeg.getD x 0 ∧
      (∀ h, h ∈ S'.nodeHalfEdges x ↔ S'.isActiveH h ∧ S'.hNode.getD h 0 = x) ∧
      (∀ h₁ ∈ S'.nodeHalfEdges x, ∀ h₂ ∈ S'.nodeHalfEdges x,
        S'.hNode.getD (S'.hOpp.getD h₁ 0) 0 = S'.hNode.getD (S'.hOpp.getD h₂ 0) 0 → h₁ = h₂) := by
    have hactH_iff : ∀ h, S'.isActiveH h ↔
        h = 2 * S.teNext ∨ h = 2 * S.teNext + 1 ∨ S.isActiveH h := fun h => by
      constructor
      · rintro ⟨hte', hor⟩
        rcases (hte'_iff _).mp hte' with heq | hteS
        · rw [heq] at hor; rcases hor with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · have hlt : h < 2 * S.teNext := by rcases hor with h0 | h0 <;> have := hteS.2.1 <;> wr_omega
          have he := hSp.hEdge_old h hlt
          exact Or.inr (Or.inr ⟨he ▸ hteS, by rw [← he]; exact hor⟩)
      · rintro (rfl | rfl | ⟨hteS, hor⟩)
        · exact ⟨by rw [hSp.hNew.2.2.2.2.1]; exact (hte'_iff _).mpr (Or.inl rfl),
            Or.inl (by rw [hSp.hNew.2.2.2.2.1])⟩
        · exact ⟨by rw [hSp.hNew.2.2.2.2.2]; exact (hte'_iff _).mpr (Or.inl rfl),
            Or.inr (by rw [hSp.hNew.2.2.2.2.2])⟩
        · have hlt : h < 2 * S.teNext := by rcases hor with h0 | h0 <;> have := hteS.2.1 <;> wr_omega
          have he := hSp.hEdge_old h hlt
          exact ⟨by rw [he]; exact (hte'_iff _).mpr (Or.inr hteS), by rw [he]; exact hor⟩
    have hopp_S : ∀ h, S.isActiveH h →
        S.hOpp.getD h 0 ∈ [2 * S.hEdge.getD h 0, 2 * S.hEdge.getD h 0 + 1] ∧
        S.hNode.getD (S.hOpp.getD h 0) 0 < S.nodeNext ∧
        S.hNode.getD (S.hOpp.getD h 0) 0 ≠ S.hNode.getD h 0 := fun h hact => by
      wr_set te := S.hEdge.getD h 0
      have hv := hV.te_valid te hact.1
      rcases hact.2 with h0 | h0
      · have he1 : S.hOpp.getD h 0 = 2 * te + 1 := by rw [h0]; exact hv.2.2.2.2.2.1
        rw [he1]; refine ⟨by simp, hv.2.2.1, fun heq => hv.2.2.2.2.1 (h0 ▸ heq).symm⟩
      · have he1 : S.hOpp.getD h 0 = 2 * te := by rw [h0]; exact hv.2.2.2.2.2.2.1
        rw [he1]; refine ⟨by simp, hv.1, fun heq => hv.2.2.2.2.1 (by rw [← h0, heq])⟩
    intro x hx hxa
    by_cases hxc : x = S.nodeNext
    · subst x
      have hiff : ∀ h, h ∈ S'.nodeHalfEdges S.nodeNext ↔ S'.isActiveH h ∧ S'.hNode.getD h 0 = S.nodeNext := by
        intro h; rw [hSp.dll_tC.2, hactH_iff]
        constructor
        · rintro (rfl | ⟨hh, heC⟩)
          · exact ⟨Or.inr (Or.inl rfl), hSp.hNew.2.1⟩
          · have hact := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h).mp hh
            refine ⟨Or.inr (Or.inr hact.1), ?_⟩
            have hin : h ∈ [2 * S.hEdge.getD h 0, 2 * S.hEdge.getD h 0 + 1] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hact.1.2
            rw [hSp.hNode_old _ hact.1.1 h hin, ite_eq_left ⟨hact.2, heC⟩]
        · rintro ⟨rfl | rfl | hactS, hval⟩
          · rw [hSp.hNew.1] at hval; exact (ht_ne_tC hval).elim
          · exact Or.inl rfl
          · have hin : h ∈ [2 * S.hEdge.getD h 0, 2 * S.hEdge.getD h 0 + 1] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hactS.2
            rw [hSp.hNode_old _ hactS.1 h hin] at hval
            split_ifs at hval with hc
            · exact Or.inr ⟨((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h).mpr ⟨hactS, hc.1⟩, hc.2⟩
            · have hv := hV.te_valid _ hactS.1
              have hlt : S.hNode.getD h 0 < S.nodeNext := by
                rcases hactS.2 with h0 | h0; rw [h0]; exact hv.1; rw [h0]; exact hv.2.2.1
              wr_omega
      -- Length equals `C.length + 1`.
      have hlen : (S'.nodeHalfEdges S.nodeNext).length = S'.nDeg.getD S.nodeNext 0 := by
        rw [hSp.nDeg_tC, ← List.toFinset_card_of_nodup hSp.dll_tC.1.nodup]
        have hfin : (S'.nodeHalfEdges S.nodeNext).toFinset =
            insert (2 * S.teNext + 1) (C.toFinset.image fun e => S.eToH.getD e 0) := by
          ext h
          simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_image, hSp.dll_tC.2]
          constructor
          · rintro (rfl | ⟨hh, heC⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨S.hTorsoE.getD h 0, heC, (hV.arena_edge_of_half tN ht_deg h hh).2.1⟩
          · rintro (rfl | ⟨e, heC, rfl⟩)
            · exact Or.inl rfl
            · have heT := hSp.C_sub e heC
              simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
              obtain ⟨h', hh', rfl⟩ := heT
              have heq := (hV.arena_edge_of_half tN ht_deg h' hh').2.1
              exact Or.inr ⟨heq.symm ▸ hh', by rwa [heq]⟩
        have hnot_in : 2 * S.teNext + 1 ∉ C.toFinset.image (fun e => S.eToH.getD e 0) := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro e heC heq
          have heT := hSp.C_sub e (List.mem_toFinset.mp heC)
          simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
          obtain ⟨h', hh', rfl⟩ := heT
          rw [(hV.arena_edge_of_half tN ht_deg h' hh').2.1] at heq
          have hb := ((hV.node_dll t hSp.t_lt hSp.t_act).1.bounds h' hh').2; wr_omega
        have hinj : Set.InjOn (fun e => S.eToH.getD e 0) (C.toFinset : Set ℕ) := fun e₁ he₁ e₂ he₂ heq => by
          dsimp only at heq
          have h1 := hSp.C_sub e₁ (List.mem_toFinset.mp he₁)
          have h2 := hSp.C_sub e₂ (List.mem_toFinset.mp he₂)
          simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at h1 h2
          obtain ⟨h₁, hh₁, rfl⟩ := h1; obtain ⟨h₂, hh₂, rfl⟩ := h2
          rw [(hV.arena_edge_of_half tN ht_deg h₁ hh₁).2.1, (hV.arena_edge_of_half tN ht_deg h₂ hh₂).2.1] at heq
          rw [heq]
        rw [hfin, Finset.card_insert_of_notMem hnot_in, Finset.card_image_of_injOn hinj,
          List.toFinset_card_of_nodup hSp.C_nd]
      -- No parallel edges at `tC`.
      have hnopar : ∀ h₁ ∈ S'.nodeHalfEdges S.nodeNext, ∀ h₂ ∈ S'.nodeHalfEdges S.nodeNext,
          S'.hNode.getD (S'.hOpp.getD h₁ 0) 0 = S'.hNode.getD (S'.hOpp.getD h₂ 0) 0 → h₁ = h₂ := by
        intro h₁ h1 h₂ h2 heq
        rcases hSp.dll_tC.2 h₁ |>.mp h1 with rfl | ⟨h1S, _⟩ <;>
          rcases hSp.dll_tC.2 h₂ |>.mp h2 with rfl | ⟨h2S, _⟩
        · rfl
        · exfalso
          have hact2 := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h₂).mp h2S
          have hlt2 : h₂ < 2 * S.teNext := by rcases hact2.1.2 with h0 | h0 <;> have := hact2.1.1.2.1 <;> wr_omega
          have ⟨hopp2_in, _, hne2⟩ := hopp_S h₂ hact2.1
          rw [hact2.2] at hne2
          rw [hSp.hNew.2.2.2.1, hSp.hNew.1, hSp.hOpp_old h₂ hlt2,
            hSp.hNode_old _ hact2.1.1 _ hopp2_in, ite_eq_right (fun hc => hne2 hc.1)] at heq
          exact hne2 heq.symm
        · exfalso
          have hact1 := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h₁).mp h1S
          have hlt1 : h₁ < 2 * S.teNext := by rcases hact1.1.2 with h0 | h0 <;> have := hact1.1.1.2.1 <;> wr_omega
          have ⟨hopp1_in, _, hne1⟩ := hopp_S h₁ hact1.1
          rw [hact1.2] at hne1
          rw [hSp.hNew.2.2.2.1, hSp.hNew.1, hSp.hOpp_old h₁ hlt1,
            hSp.hNode_old _ hact1.1.1 _ hopp1_in, ite_eq_right (fun hc => hne1 hc.1)] at heq
          exact hne1 heq
        · have hact1 := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h₁).mp h1S
          have hact2 := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h₂).mp h2S
          have hlt1 : h₁ < 2 * S.teNext := by rcases hact1.1.2 with h0 | h0 <;> have := hact1.1.1.2.1 <;> wr_omega
          have hlt2 : h₂ < 2 * S.teNext := by rcases hact2.1.2 with h0 | h0 <;> have := hact2.1.1.2.1 <;> wr_omega
          have ⟨hopp1_in, _, hne1⟩ := hopp_S h₁ hact1.1
          have ⟨hopp2_in, _, hne2⟩ := hopp_S h₂ hact2.1
          rw [hact1.2] at hne1; rw [hact2.2] at hne2
          rw [hSp.hOpp_old h₁ hlt1, hSp.hOpp_old h₂ hlt2,
            hSp.hNode_old _ hact1.1.1 _ hopp1_in, hSp.hNode_old _ hact2.1.1 _ hopp2_in,
            ite_eq_right (fun h => hne1 h.1), ite_eq_right (fun h => hne2 h.1)] at heq
          exact (hV.node_dll t hSp.t_lt hSp.t_act).2.2.2 h₁ h1S h₂ h2S heq
      exact ⟨hSp.dll_tC.1, hlen, hiff, hnopar⟩
    · by_cases hxt : x = t
      · subst x
        have hiff : ∀ h, h ∈ S'.nodeHalfEdges t ↔ S'.isActiveH h ∧ S'.hNode.getD h 0 = t := by
          intro h; rw [hSp.dll_t.2, hactH_iff]
          constructor
          · rintro (rfl | ⟨hh, hnotC⟩)
            · exact ⟨Or.inl rfl, hSp.hNew.1⟩
            · have hact := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h).mp hh
              refine ⟨Or.inr (Or.inr hact.1), ?_⟩
              have hin : h ∈ [2 * S.hEdge.getD h 0, 2 * S.hEdge.getD h 0 + 1] := by
                simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hact.1.2
              rw [hSp.hNode_old _ hact.1.1 h hin, ite_eq_right (fun hc => hnotC hc.2), hact.2]
          · rintro ⟨rfl | rfl | hactS, hval⟩
            · exact Or.inl rfl
            · rw [hSp.hNew.2.1] at hval; exact (ht_ne_tC hval.symm).elim
            · have hin : h ∈ [2 * S.hEdge.getD h 0, 2 * S.hEdge.getD h 0 + 1] := by
                simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hactS.2
              rw [hSp.hNode_old _ hactS.1 h hin] at hval
              split_ifs at hval with hc
              · exact (ht_ne_tC hval.symm).elim
              · exact Or.inr ⟨((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h).mpr ⟨hactS, hval⟩,
                  fun hC => hc ⟨hval, hC⟩⟩
        have hlen : (S'.nodeHalfEdges t).length = S'.nDeg.getD t 0 := by
          rw [hSp.nDeg_t, ← List.toFinset_card_of_nodup hSp.dll_t.1.nodup]
          have hfin : (S'.nodeHalfEdges t).toFinset =
              insert (2 * S.teNext) ((S.nodeHalfEdges t).toFinset \ (C.toFinset.image fun e => S.eToH.getD e 0)) := by
            ext h
            simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_image, hSp.dll_t.2]
            constructor
            · rintro (rfl | ⟨hh, hnotC⟩)
              · exact Or.inl rfl
              · refine Or.inr ⟨hh, ?_⟩
                rintro ⟨e, heC, heq⟩
                have heT := hSp.C_sub e heC
                simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
                obtain ⟨h', hh', rfl⟩ := heT
                rw [(hV.arena_edge_of_half tN ht_deg h' hh').2.1] at heq
                subst heq; exact hnotC heC
            · rintro (rfl | ⟨hh, hnot⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨hh, fun hC => hnot ⟨S.hTorsoE.getD h 0, hC, (hV.arena_edge_of_half tN ht_deg h hh).2.1⟩⟩
          have hsub : C.toFinset.image (fun e => S.eToH.getD e 0) ⊆ (S.nodeHalfEdges t).toFinset := by
            intro h hh
            obtain ⟨e, heC, rfl⟩ := Finset.mem_image.mp hh
            have heT := hSp.C_sub e (List.mem_toFinset.mp heC)
            simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
            obtain ⟨h', hh', rfl⟩ := heT
            rw [(hV.arena_edge_of_half tN ht_deg h' hh').2.1]; exact List.mem_toFinset.mpr hh'
          have hnot_in : 2 * S.teNext ∉ (S.nodeHalfEdges t).toFinset \ (C.toFinset.image fun e => S.eToH.getD e 0) := by
            intro hm
            have hh := List.mem_toFinset.mp (Finset.mem_sdiff.mp hm).1
            have hb := ((hV.node_dll t hSp.t_lt hSp.t_act).1.bounds _ hh).2; wr_omega
          have hinj : Set.InjOn (fun e => S.eToH.getD e 0) (C.toFinset : Set ℕ) := fun e₁ he₁ e₂ he₂ heq => by
            dsimp only at heq
            have h1 := hSp.C_sub e₁ (List.mem_toFinset.mp he₁)
            have h2 := hSp.C_sub e₂ (List.mem_toFinset.mp he₂)
            simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at h1 h2
            obtain ⟨h₁, hh₁, rfl⟩ := h1; obtain ⟨h₂, hh₂, rfl⟩ := h2
            rw [(hV.arena_edge_of_half tN ht_deg h₁ hh₁).2.1, (hV.arena_edge_of_half tN ht_deg h₂ hh₂).2.1] at heq
            rw [heq]
          rw [hfin, Finset.card_insert_of_notMem hnot_in, Finset.card_sdiff_of_subset hsub,
            List.toFinset_card_of_nodup (hV.node_dll t hSp.t_lt hSp.t_act).1.nodup,
            (hV.node_dll t hSp.t_lt hSp.t_act).2.1,
            Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hSp.C_nd]
        have hnopar : ∀ h₁ ∈ S'.nodeHalfEdges t, ∀ h₂ ∈ S'.nodeHalfEdges t,
            S'.hNode.getD (S'.hOpp.getD h₁ 0) 0 = S'.hNode.getD (S'.hOpp.getD h₂ 0) 0 → h₁ = h₂ := by
          intro h₁ h1 h₂ h2 heq
          rcases hSp.dll_t.2 h₁ |>.mp h1 with rfl | ⟨h1S, _⟩ <;>
            rcases hSp.dll_t.2 h₂ |>.mp h2 with rfl | ⟨h2S, _⟩
          · rfl
          · exfalso
            have hact2 := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h₂).mp h2S
            have hlt2 : h₂ < 2 * S.teNext := by rcases hact2.1.2 with h0 | h0 <;> have := hact2.1.1.2.1 <;> wr_omega
            have ⟨hopp2_in, hlt_o, hne_end⟩ := hopp_S h₂ hact2.1
            rw [hact2.2] at hne_end
            rw [hSp.hNew.2.2.1, hSp.hNew.2.1, hSp.hOpp_old h₂ hlt2,
              hSp.hNode_old _ hact2.1.1 _ hopp2_in, ite_eq_right (fun h => hne_end h.1)] at heq
            wr_omega
          · exfalso
            have hact1 := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h₁).mp h1S
            have hlt1 : h₁ < 2 * S.teNext := by rcases hact1.1.2 with h0 | h0 <;> have := hact1.1.1.2.1 <;> wr_omega
            have ⟨hopp1_in, hlt_o, hne_end⟩ := hopp_S h₁ hact1.1
            rw [hact1.2] at hne_end
            rw [hSp.hNew.2.2.1, hSp.hNew.2.1, hSp.hOpp_old h₁ hlt1,
              hSp.hNode_old _ hact1.1.1 _ hopp1_in, ite_eq_right (fun h => hne_end h.1)] at heq
            wr_omega
          · have hact1 := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h₁).mp h1S
            have hact2 := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h₂).mp h2S
            have hlt1 : h₁ < 2 * S.teNext := by rcases hact1.1.2 with h0 | h0 <;> have := hact1.1.1.2.1 <;> wr_omega
            have hlt2 : h₂ < 2 * S.teNext := by rcases hact2.1.2 with h0 | h0 <;> have := hact2.1.1.2.1 <;> wr_omega
            have ⟨hopp1_in, _, hne1⟩ := hopp_S h₁ hact1.1
            have ⟨hopp2_in, _, hne2⟩ := hopp_S h₂ hact2.1
            rw [hact1.2] at hne1; rw [hact2.2] at hne2
            rw [hSp.hOpp_old h₁ hlt1, hSp.hOpp_old h₂ hlt2,
              hSp.hNode_old _ hact1.1.1 _ hopp1_in, hSp.hNode_old _ hact2.1.1 _ hopp2_in,
              ite_eq_right (fun h => hne1 h.1), ite_eq_right (fun h => hne2 h.1)] at heq
            exact (hV.node_dll t hSp.t_lt hSp.t_act).2.2.2 h₁ h1S h₂ h2S heq
        exact ⟨hSp.dll_t.1, hlen, hiff, hnopar⟩
      · -- `x ≠ t, x ≠ S.nodeNext`
        have hxS : S.nActive.getD x 0 = 1 := by rw [← hSp.nActive_other x hxc]; exact hxa
        have hx_capS : x < S.capN := by rw [← hSp.capN_eq]; exact hx
        have hdllO := hSp.dll_other x hx_capS hxS hxt
        have hdllS := hV.node_dll x hx_capS hxS
        refine ⟨hdllO.2, by rw [hdllO.1, hdllS.2.1, hSp.nDeg_other x hxt hxc], fun h => ?_, ?_⟩
        · rw [hdllO.1, hdllS.2.2.1 h, hactH_iff]
          constructor
          · rintro ⟨hactS, hnx⟩
            have hin : h ∈ [2 * S.hEdge.getD h 0, 2 * S.hEdge.getD h 0 + 1] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hactS.2
            exact ⟨Or.inr (Or.inr hactS), by rw [hSp.hNode_old _ hactS.1 h hin, ite_eq_right (fun hc => hxt (hnx.symm.trans hc.1)), hnx]⟩
          · rintro ⟨rfl | rfl | hactS, hnx⟩
            · rw [hSp.hNew.1] at hnx; exact (hxt hnx.symm).elim
            · rw [hSp.hNew.2.1] at hnx; exact (hxc hnx.symm).elim
            · have hin : h ∈ [2 * S.hEdge.getD h 0, 2 * S.hEdge.getD h 0 + 1] := by
                simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hactS.2
              rw [hSp.hNode_old _ hactS.1 h hin] at hnx
              split_ifs at hnx with hc
              · exact (hxc hnx.symm).elim
              · exact ⟨hactS, hnx⟩
        · intro h₁ h1 h₂ h2 heq
          rw [hdllO.1] at h1 h2
          have hact1 := (hdllS.2.2.1 h₁).mp h1
          have hact2 := (hdllS.2.2.1 h₂).mp h2
          have hlt1 : h₁ < 2 * S.teNext := by rcases hact1.1.2 with h0 | h0 <;> have := hact1.1.1.2.1 <;> wr_omega
          have hlt2 : h₂ < 2 * S.teNext := by rcases hact2.1.2 with h0 | h0 <;> have := hact2.1.1.2.1 <;> wr_omega
          have ⟨hopp1_in, hlt_o1, _⟩ := hopp_S h₁ hact1.1
          have ⟨hopp2_in, hlt_o2, _⟩ := hopp_S h₂ hact2.1
          rw [hSp.hOpp_old h₁ hlt1, hSp.hOpp_old h₂ hlt2,
            hSp.hNode_old _ hact1.1.1 _ hopp1_in, hSp.hNode_old _ hact2.1.1 _ hopp2_in] at heq
          have hsame : S.hNode.getD (S.hOpp.getD h₁ 0) 0 = S.hNode.getD (S.hOpp.getD h₂ 0) 0 := by
            split_ifs at heq with c1 c2 c2
            · exact c1.1.trans c2.1.symm
            · wr_omega
            · wr_omega
            · exact heq
          exact hdllS.2.2.2 h₁ h1 h₂ h2 hsame
  -- Helper: degree of every active node `x'` in `S'.activeTree` equals `S'.nDeg.getD x'.1 0`.
  have hdeg_eq' : ∀ x' : S'.ActiveNode, S'.activeTree.degree x' = S'.nDeg.getD x'.1 0 := by
    intro x'
    have hdll := hnode_dll' x'.1 x'.2.1 x'.2.2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hdll.2.1, ← List.toFinset_card_of_nodup hdll.1.nodup]
    let toNbr : ℕ → S'.ActiveNode := fun h =>
      if hh : h ∈ S'.nodeHalfEdges x'.1 then
        let hact := (hdll.2.2.1 h).mp hh
        let hv := hte_valid' _ hact.1.1
        have hopp : S'.hNode.getD (S'.hOpp.getD h 0) 0 < S'.nodeNext ∧
            S'.nActive.getD (S'.hNode.getD (S'.hOpp.getD h 0) 0) 0 = 1 := by
          rcases hact.1.2 with heq | heq
          · rw [heq, hv.2.2.2.2.2.1]; exact ⟨hv.2.2.1, hv.2.2.2.1⟩
          · rw [heq, hv.2.2.2.2.2.2.1]; exact ⟨hv.1, hv.2.1⟩
        ⟨S'.hNode.getD (S'.hOpp.getD h 0) 0, lt_of_lt_of_le hopp.1 hSp.struct'.nodeNext_le, hopp.2⟩
      else x'
    have himg : (S'.nodeHalfEdges x'.1).toFinset.image toNbr = S'.activeTree.neighborFinset x' := by
      ext y'
      simp only [Finset.mem_image, List.mem_toFinset, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h, hh, rfl⟩
        have hact := (hdll.2.2.1 h).mp hh
        wr_set te := S'.hEdge.getD h 0
        have hv := hte_valid' te hact.1.1
        have hval : (toNbr h).1 = S'.hNode.getD (S'.hOpp.getD h 0) 0 := by dsimp only [toNbr]; rw [dite_eq_left hh]
        rcases hact.1.2 with heq | heq
        · have hu' : S'.hNode.getD (2 * te) 0 = x'.1 := by rw [← heq]; exact hact.2
          have hv' : S'.hNode.getD (2 * te + 1) 0 = (toNbr h).1 := by rw [hval, heq, hv.2.2.2.2.2.1]
          exact ⟨fun h0 => hv.2.2.2.2.1 (hu'.trans ((congrArg Subtype.val h0).trans hv'.symm)),
            te, hact.1.1, Or.inl ⟨hu', hv'⟩⟩
        · have hv' : S'.hNode.getD (2 * te + 1) 0 = x'.1 := by rw [← heq]; exact hact.2
          have hu' : S'.hNode.getD (2 * te) 0 = (toNbr h).1 := by rw [hval, heq, hv.2.2.2.2.2.2.1]
          exact ⟨fun h0 => hv.2.2.2.2.1 (hu'.trans ((congrArg Subtype.val h0).symm.trans hv'.symm)),
            te, hact.1.1, Or.inr ⟨hu', hv'⟩⟩
      · rintro ⟨hne, te, hte', ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · have hv' := hte_valid' te hte'
          have h2t : 2 * te ∈ S'.nodeHalfEdges x'.1 := (hdll.2.2.1 _).mpr
            ⟨⟨by rw [hv'.2.2.2.2.2.2.2.1]; exact hte', Or.inl (by rw [hv'.2.2.2.2.2.2.2.1])⟩, hu⟩
          refine ⟨2 * te, h2t, Subtype.ext ?_⟩
          simp only [toNbr, h2t, ↓reduceDIte, hv'.2.2.2.2.2.1, hv]
        · have hv' := hte_valid' te hte'
          have h2t : 2 * te + 1 ∈ S'.nodeHalfEdges x'.1 := (hdll.2.2.1 _).mpr
            ⟨⟨by rw [hv'.2.2.2.2.2.2.2.2]; exact hte', Or.inr (by rw [hv'.2.2.2.2.2.2.2.2])⟩, hv⟩
          refine ⟨2 * te + 1, h2t, Subtype.ext ?_⟩
          simp only [toNbr, h2t, ↓reduceDIte, hv'.2.2.2.2.2.2.1, hu]
    have hinj : Set.InjOn toNbr ((S'.nodeHalfEdges x'.1).toFinset : Set ℕ) := fun h₁ h1 h₂ h2 heq => by
      have h1' := List.mem_toFinset.mp h1; have h2' := List.mem_toFinset.mp h2
      have hv := congrArg Subtype.val heq
      dsimp only [toNbr] at hv; rw [dite_eq_left h1', dite_eq_left h2'] at hv
      exact hdll.2.2.2 h₁ h1' h₂ h2' hv
    rw [← himg, Finset.card_image_of_injOn hinj]
  -- Helper: degree of `x` in `S` equals `S.nDeg[x]` (and for `x' ≠ tCN', tN'`, equals degree of `π x'`).
  have hdeg_S : ∀ x : S.ActiveNode, S.activeTree.degree x = S.nDeg.getD x.1 0 := fun x => by
    have hdll := hV.node_dll x.1 x.2.1 x.2.2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hdll.2.1, ← List.toFinset_card_of_nodup hdll.1.nodup]
    let toNbr : ℕ → S.ActiveNode := fun h =>
      if hh : h ∈ S.nodeHalfEdges x.1 then
        let hact := (hdll.2.2.1 h).mp hh
        let hv := hV.te_valid _ hact.1.1
        have hopp : S.hNode.getD (S.hOpp.getD h 0) 0 < S.nodeNext ∧
            S.nActive.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 = 1 := by
          rcases hact.1.2 with heq | heq
          · rw [heq, hv.2.2.2.2.2.1]; exact ⟨hv.2.2.1, hv.2.2.2.1⟩
          · rw [heq, hv.2.2.2.2.2.2.1]; exact ⟨hv.1, hv.2.1⟩
        ⟨S.hNode.getD (S.hOpp.getD h 0) 0, lt_of_lt_of_le hopp.1 hV.nodeNext_le, hopp.2⟩
      else x
    have himg : (S.nodeHalfEdges x.1).toFinset.image toNbr = S.activeTree.neighborFinset x := by
      ext y
      simp only [Finset.mem_image, List.mem_toFinset, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h, hh, rfl⟩
        have hact := (hdll.2.2.1 h).mp hh
        wr_set te := S.hEdge.getD h 0
        have hv := hV.te_valid te hact.1.1
        have hval : (toNbr h).1 = S.hNode.getD (S.hOpp.getD h 0) 0 := by dsimp only [toNbr]; rw [dite_eq_left hh]
        rcases hact.1.2 with heq | heq
        · have hu' : S.hNode.getD (2 * te) 0 = x.1 := by rw [← heq]; exact hact.2
          have hv' : S.hNode.getD (2 * te + 1) 0 = (toNbr h).1 := by rw [hval, heq, hv.2.2.2.2.2.1]
          exact ⟨fun h0 => hv.2.2.2.2.1 (hu'.trans ((congrArg Subtype.val h0).trans hv'.symm)),
            te, hact.1.1, Or.inl ⟨hu', hv'⟩⟩
        · have hv' : S.hNode.getD (2 * te + 1) 0 = x.1 := by rw [← heq]; exact hact.2
          have hu' : S.hNode.getD (2 * te) 0 = (toNbr h).1 := by rw [hval, heq, hv.2.2.2.2.2.2.1]
          exact ⟨fun h0 => hv.2.2.2.2.1 (hu'.trans ((congrArg Subtype.val h0).symm.trans hv'.symm)),
            te, hact.1.1, Or.inr ⟨hu', hv'⟩⟩
      · rintro ⟨hne, te, hte, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · have hvS := hV.te_valid te hte
          have h2t : 2 * te ∈ S.nodeHalfEdges x.1 := (hdll.2.2.1 _).mpr
            ⟨⟨by rw [hvS.2.2.2.2.2.2.2.1]; exact hte, Or.inl (by rw [hvS.2.2.2.2.2.2.2.1])⟩, hu⟩
          refine ⟨2 * te, h2t, Subtype.ext ?_⟩
          simp only [toNbr, h2t, ↓reduceDIte, hvS.2.2.2.2.2.1, hv]
        · have hvS := hV.te_valid te hte
          have h2t : 2 * te + 1 ∈ S.nodeHalfEdges x.1 := (hdll.2.2.1 _).mpr
            ⟨⟨by rw [hvS.2.2.2.2.2.2.2.2]; exact hte, Or.inr (by rw [hvS.2.2.2.2.2.2.2.2])⟩, hv⟩
          refine ⟨2 * te + 1, h2t, Subtype.ext ?_⟩
          simp only [toNbr, h2t, ↓reduceDIte, hvS.2.2.2.2.2.2.1, hu]
    have hinj : Set.InjOn toNbr ((S.nodeHalfEdges x.1).toFinset : Set ℕ) := fun h₁ h1 h₂ h2 heq => by
      have h1' := List.mem_toFinset.mp h1; have h2' := List.mem_toFinset.mp h2
      have hv := congrArg Subtype.val heq
      dsimp only [toNbr] at hv; rw [dite_eq_left h1', dite_eq_left h2'] at hv
      exact hdll.2.2.2 h₁ h1' h₂ h2' hv
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hdeg_tN' : 3 ≤ S'.activeTree.degree tN' := by
    rw [hdeg_eq']; dsimp only [tN']; rw [hSp.nDeg_t]; have := hSp.C_compl_ge2; wr_omega
  have hdeg_tCN' : 3 ≤ S'.activeTree.degree tCN' := by
    rw [hdeg_eq']; dsimp only [tCN']; rw [hSp.nDeg_tC]; have := hSp.C_ge2; wr_omega
  have hdeg_other : ∀ x' : S'.ActiveNode, x' ≠ tCN' → x' ≠ tN' →
      S'.activeTree.degree x' = S.activeTree.degree (π x') := fun x' h1 h2 => by
    have hxc : x'.1 ≠ S.nodeNext := fun h => h1 (Subtype.ext h)
    have hxt : x'.1 ≠ t := fun h => h2 (Subtype.ext h)
    rw [hdeg_eq', hdeg_S, hπ_val, ite_eq_right hxc, hSp.nDeg_other x'.1 hxt hxc]
  -- `leaf_flag'` and `supercubic'`.
  have hleaf_flag' : ∀ x' : S'.ActiveNode,
      (S'.nIsLeaf.getD x'.1 0 = 1 ↔ S'.activeTree.degree x' ≤ 1) ∧
      (S'.nIsLeaf.getD x'.1 0 = 0 ∨ S'.nIsLeaf.getD x'.1 0 = 1) := by
    intro x'
    by_cases h1 : x' = tCN'
    · subst x'
      have hdg := hdeg_tCN'
      have hf : S'.nIsLeaf.getD tCN'.1 0 = 0 := hSp.nIsLeaf_tC
      rw [hf]; exact ⟨by constructor <;> intro h <;> wr_omega, Or.inl rfl⟩
    · by_cases h2 : x' = tN'
      · subst x'
        have hdg := hdeg_tN'
        have hf : S'.nIsLeaf.getD tN'.1 0 = 0 := (hSp.nIsLeaf_other t ht_ne_tC).trans hSp.t_int
        rw [hf]; exact ⟨by constructor <;> intro h <;> wr_omega, Or.inl rfl⟩
      · have hxc : x'.1 ≠ S.nodeNext := fun h => h1 (Subtype.ext h)
        rw [hSp.nIsLeaf_other x'.1 hxc, hdeg_other x' h1 h2]
        have hval : (π x').1 = x'.1 := by rw [hπ_val, ite_eq_right hxc]
        rw [← hval]; exact hV.leaf_flag (π x')
  have hsupercubic' : ∀ x' : S'.ActiveNode, S'.activeTree.degree x' ≤ 1 ∨ 3 ≤ S'.activeTree.degree x' := by
    intro x'
    by_cases h1 : x' = tCN'
    · subst x'; exact Or.inr hdeg_tCN'
    · by_cases h2 : x' = tN'
      · subst x'; exact Or.inr hdeg_tN'
      · rw [hdeg_other x' h1 h2]; exact hV.supercubic (π x')
  -- `adh_sll'` and `S'.teAdhSlots te = S.teAdhSlots te` for old `te`.
  have hadh_slots_old : ∀ te, S.isActiveTE te → S'.teAdhSlots te = S.teAdhSlots te := by
    intro te hteS
    have ⟨hsll, _, _, _⟩ := hV.adh_sll te hteS
    have hhd : S'.teAdhHead.getD te 0 = S.teAdhHead.getD te 0 := (hSp.adh_old te hteS.2.1).1
    have hcongr : ValidSLL (S'.teAdhHead.getD te 0) S'.aNext S'.adhNext (S.teAdhSlots te) := by
      rw [hhd]
      refine (validSLL_mono_cap hsll hSp.adhNext_ge).congr_nxt fun s hs => ?_
      exact (hSp.aPool_old s (hsll.bounds s hs).2).2
    exact (slotWalk_eq_of_validSLL hcongr hSp.struct'.adhNext_le).symm
  -- Helper: `S'.Valid G`.
  have hS'_root_lt : S'.root < S'.nodeNext := by rw [hSp.root_eq, hSp.nodeNext_eq]; have := hV.root_lt; wr_omega
  have hS'_root_act : S'.nActive.getD S'.root 0 = 1 := by
    rw [hSp.root_eq, hSp.nActive_other S.root (by have := hV.root_lt; wr_omega)]; exact hV.root_active
  have hV' : S'.Valid G := by
    refine ⟨hSp.struct', hS'_root_lt, hS'_root_act, hS'_act_lt, ?_, hte_valid', hnode_dll',
      hisTree', hleaf_flag', hsupercubic', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- active_bin
      intro x hx
      by_cases hxc : x = S.nodeNext
      · rw [hxc, hSp.nActive_tC]; exact Or.inr rfl
      · rw [hSp.nActive_other x hxc]; exact hV.active_bin x (hSp.capN_eq ▸ hx)
    · -- leaf_mem
      intro x' hx'
      have h1 : x' ≠ tCN' := fun h => by subst h; wr_omega
      have h2 : x' ≠ tN' := fun h => by subst h; wr_omega
      have hxc : x'.1 ≠ S.nodeNext := fun h => h1 (Subtype.ext h)
      have hval : (π x').1 = x'.1 := by rw [hπ_val, ite_eq_right hxc]
      rw [hSp.nLeafEdge_other x'.1 hxc, ← hval]
      exact hV.leaf_mem (π x') (by rw [← hdeg_other x' h1 h2]; exact hx')
    · -- leaf_inj
      intro x' y' hx' hy' heq
      have hx1 : x' ≠ tCN' := fun h => by subst h; wr_omega
      have hx2 : x' ≠ tN' := fun h => by subst h; wr_omega
      have hy1 : y' ≠ tCN' := fun h => by subst h; wr_omega
      have hy2 : y' ≠ tN' := fun h => by subst h; wr_omega
      have hxc : x'.1 ≠ S.nodeNext := fun h => hx1 (Subtype.ext h)
      have hyc : y'.1 ≠ S.nodeNext := fun h => hy1 (Subtype.ext h)
      rw [hSp.nLeafEdge_other x'.1 hxc, hSp.nLeafEdge_other y'.1 hyc] at heq
      have hvx : (π x').1 = x'.1 := by rw [hπ_val, ite_eq_right hxc]
      have hvy : (π y').1 = y'.1 := by rw [hπ_val, ite_eq_right hyc]
      have hπeq := hV.leaf_inj (π x') (π y') (by rw [← hdeg_other x' hx1 hx2]; exact hx')
        (by rw [← hdeg_other y' hy1 hy2]; exact hy') (by rw [hvx, hvy]; exact heq)
      rcases hπ_inj x' y' hπeq with rfl | ⟨rfl, _⟩ | ⟨_, rfl⟩
      · rfl
      · exact (hx1 rfl).elim
      · exact (hy1 rfl).elim
    · -- leaf_surj
      intro e he
      obtain ⟨y, hy, hye⟩ := hV.leaf_surj e he
      have hy_ne_t : y ≠ tN := fun h => by subst h; wr_omega
      have hy_ne_c : y.1 ≠ S.nodeNext := by have := hV.active_lt y.1 y.2.1 y.2.2; wr_omega
      let x' : S'.ActiveNode := ⟨y.1, by rw [hSp.capN_eq]; exact y.2.1, by rw [hSp.nActive_other y.1 hy_ne_c]; exact y.2.2⟩
      have hπx : π x' = y := Subtype.ext (by rw [hπ_val]; exact ite_eq_right hy_ne_c)
      have hx1 : x' ≠ tCN' := fun h => hy_ne_c (congrArg Subtype.val h)
      have hx2 : x' ≠ tN' := fun h => hy_ne_t (hπx.symm.trans (h ▸ hπ_tN))
      exact ⟨x', by rw [hdeg_other x' hx1 hx2, hπx]; exact hy,
        by rw [hSp.nLeafEdge_other x'.1 hy_ne_c]; exact hye⟩
    · -- par_root
      rw [hSp.root_eq]
      by_cases hrt : S.root = t
      · rw [hrt, hSp.par_t]
        have hp0 : S.nParEdge.getD t 0 = 0 := hrt ▸ hV.par_root
        rw [ite_eq_right (by wr_omega)]; exact hp0
      · rw [hSp.par_other S.root hrt (by have := hV.root_lt; wr_omega)]; exact hV.par_root
    · -- par_nonroot
      intro x' hx'
      let rS : S.ActiveNode := ⟨S.root, lt_of_lt_of_le hV.root_lt hV.nodeNext_le, hV.root_active⟩
      let rS' : S'.ActiveNode := ⟨S'.root, lt_of_lt_of_le hS'_root_lt hSp.struct'.nodeNext_le, hS'_root_act⟩
      have hr_map : π rS' = rS := Subtype.ext (by
        rw [hπ_val]; change (if S'.root = S.nodeNext then t else S'.root) = S.root
        rw [hSp.root_eq, ite_eq_right (by have := hV.root_lt; wr_omega)])
      by_cases hxc : x'.1 = S.nodeNext
      · -- `x' = tCN'`
        have hx_eq : x' = tCN' := Subtype.ext hxc
        rw [hxc, hSp.par_tC]
        split_ifs with hpm
        · -- `t`'s parent edge moved to `tC`, so `tC`'s parent edge is `parT := S.nParEdge[t]`!
          have htr : t ≠ S.root := fun h => by have := hV.par_root; rw [← h] at this; have := hpm.1; wr_omega
          obtain ⟨hteP, p, htp, hendP, hbrP⟩ := hV.par_nonroot tN htr
          obtain ⟨e₀, he₀C, he₀_te⟩ := hpm.2
          wr_set teP := S.nParEdge.getD t 0
          have hteP' : S'.isActiveTE teP := (hte'_iff _).mpr (Or.inr hteP)
          have hh₀ : S.eToH.getD e₀ 0 ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD (S.eToH.getD e₀ 0) 0 = e₀ := by
            have heT := hSp.C_sub e₀ he₀C
            simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
            obtain ⟨h', hh', rfl⟩ := heT
            rw [(hV.arena_edge_of_half tN ht_deg h' hh').2.1]; exact ⟨hh', rfl⟩
          wr_set h₀ := S.eToH.getD e₀ 0
          have hact₀ := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h₀).mp hh₀.1
          have hp_ne_t : p ≠ tN := htp.ne.symm
          have hp_ne_c : p.1 ≠ S.nodeNext := by have := hV.active_lt p.1 p.2.1 p.2.2; wr_omega
          let p' : S'.ActiveNode := ⟨p.1, by rw [hSp.capN_eq]; exact p.2.1, by rw [hSp.nActive_other p.1 hp_ne_c]; exact p.2.2⟩
          have hπp' : π p' = p := Subtype.ext (by rw [hπ_val]; exact ite_eq_right hp_ne_c)
          have hend' : (S'.hNode.getD (2 * teP) 0 = S.nodeNext ∧ S'.hNode.getD (2 * teP + 1) 0 = p'.1) ∨
              (S'.hNode.getD (2 * teP) 0 = p'.1 ∧ S'.hNode.getD (2 * teP + 1) 0 = S.nodeNext) := by
            have hvP := hV.te_valid teP hteP
            have h0 := hSp.hNode_old teP hteP (2 * teP) (by simp)
            have h1 := hSp.hNode_old teP hteP (2 * teP + 1) (by simp)
            rcases hact₀.1.2 with hh0 | hh0
            · rw [he₀_te] at hh0
              have ht0 : S.hNode.getD (2 * teP) 0 = t := by rw [← hh0]; exact hact₀.2
              have hp1 : S.hNode.getD (2 * teP + 1) 0 = p.1 := by
                rcases hendP with ⟨_, h⟩ | ⟨_, h⟩
                · exact h
                · exact (hvP.2.2.2.2.1 (ht0.trans h.symm)).elim
              refine Or.inl ⟨by rw [h0, ite_eq_left ⟨ht0, by rw [← hh0, hh₀.2]; exact he₀C⟩],
                by rw [h1, ite_eq_right (fun hc => hp_ne_t (Subtype.ext (hp1.symm.trans hc.1))), hp1]⟩
            · rw [he₀_te] at hh0
              have ht1 : S.hNode.getD (2 * teP + 1) 0 = t := by rw [← hh0]; exact hact₀.2
              have hp0 : S.hNode.getD (2 * teP) 0 = p.1 := by
                rcases hendP with ⟨h, _⟩ | ⟨h, _⟩
                · exact (hvP.2.2.2.2.1 (h.trans ht1.symm)).elim
                · exact h
              refine Or.inr ⟨by rw [h0, ite_eq_right (fun hc => hp_ne_t (Subtype.ext (hp0.symm.trans hc.1))), hp0],
                by rw [h1, ite_eq_left ⟨ht1, by rw [← hh0, hh₀.2]; exact he₀C⟩]⟩
          have hadj_xp' : S'.activeTree.Adj x' p' :=
            ⟨fun h => hp_ne_c (by rw [← hxc, congrArg Subtype.val h]), teP, hteP', by rw [hxc]; exact hend'⟩
          refine ⟨hteP', p', hadj_xp', hend', ?_⟩
          have hne_π : π x' ≠ π p' := by rw [hx_eq, hπ_tC, hπp']; exact htp.ne
          have hbr_iff := hSG.contracted.mem_treeBranch_iff hisTree' hadj_xp' hne_π rS'
          rw [hr_map, hx_eq, hπ_tC, hπp'] at hbr_iff
          rw [hx_eq]; exact hbr_iff.mp hbrP
        · -- `t`'s parent edge did NOT move (or `t = root`), so `tC`'s parent edge is `teNew` toward `t`!
          have hteNew' : S'.isActiveTE S.teNext := (hte'_iff _).mpr (Or.inl rfl)
          have hadj_xt : S'.activeTree.Adj x' tN' := by rw [hx_eq]; exact hSG.contracted.adj_uv
          refine ⟨hteNew', tN', hadj_xt, Or.inr ⟨hSp.hNew.1, hSp.hNew.2.1⟩, ?_⟩
          by_cases hrt : S.root = t
          · have hr_eq : rS' = tN' := Subtype.ext (by dsimp only [rS', tN']; rw [hSp.root_eq, hrt])
            change rS' ∈ _; rw [hr_eq]; exact adj_mem_treeBranch hisTree' hadj_xt
          · -- `rS' ≠ tCN', tN'` and `rS ∈ treeBranch tN p` where `p ∉ C_nbrs`!
            obtain ⟨hteP, p, htp, hendP, hbrP⟩ := hV.par_nonroot tN (Ne.symm hrt)
            have hp_notC : p ∉ C_nbrs := by
              intro hpC
              rw [Finset.mem_image] at hpC
              obtain ⟨e₀, he₀C, heq⟩ := hpC
              have he₀C' := List.mem_toFinset.mp he₀C
              have heT0 := hSp.C_sub e₀ he₀C'
              have heT := heT0
              simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
              obtain ⟨h₀, hh₀, rfl⟩ := heT
              have heToH := (hV.arena_edge_of_half tN ht_deg h₀ hh₀).2.1
              have hval := congrArg Subtype.val heq
              rw [arenaEdgeNbr_val hV ht_deg heT0, heToH] at hval
              -- `h₀` and the half-edge of `parT` at `t` both point to `p`, so by no-parallel-edges `hEdge[h₀] = parT`!
              have hvP := hV.te_valid _ hteP
              have hP_half : ∃ hP ∈ S.nodeHalfEdges t, S.hEdge.getD hP 0 = S.nParEdge.getD t 0 ∧
                  S.hNode.getD (S.hOpp.getD hP 0) 0 = p.1 := by
                rcases hendP with ⟨ht0, hp1⟩ | ⟨hp0, ht1⟩
                · exact ⟨2 * S.nParEdge.getD t 0, ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 _).mpr
                    ⟨⟨by rw [hvP.2.2.2.2.2.2.2.1]; exact hteP, Or.inl (by rw [hvP.2.2.2.2.2.2.2.1])⟩, ht0⟩,
                    hvP.2.2.2.2.2.2.2.1, by rw [hvP.2.2.2.2.2.1, hp1]⟩
                · exact ⟨2 * S.nParEdge.getD t 0 + 1, ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 _).mpr
                    ⟨⟨by rw [hvP.2.2.2.2.2.2.2.2]; exact hteP, Or.inr (by rw [hvP.2.2.2.2.2.2.2.2])⟩, ht1⟩,
                    hvP.2.2.2.2.2.2.2.2, by rw [hvP.2.2.2.2.2.2.1, hp0]⟩
              obtain ⟨hP, hhP, hPe, hPopp⟩ := hP_half
              have h0eq : h₀ = hP := (hV.node_dll t hSp.t_lt hSp.t_act).2.2.2 h₀ hh₀ hP hhP (hval.trans hPopp.symm)
              exact hpm ⟨hteP.1, S.hTorsoE.getD h₀ 0, he₀C', by rw [heToH, h0eq, hPe]⟩
            -- Since `rS ∈ treeBranch tN p` and `p ∉ C_nbrs`, `rS'` is NOT in `treeBranch tN' tCN'`, hence IS in `treeBranch tCN' tN'`!
            have hr_ne_tC : rS' ≠ tCN' := fun h => by
              have := congrArg Subtype.val h; dsimp only [rS', tCN'] at this; rw [hSp.root_eq] at this
              have := hV.root_lt; wr_omega
            have hr_ne_tN : rS' ≠ tN' := fun h => hrt (by
              have := congrArg Subtype.val h; dsimp only [rS', tN'] at this; rw [hSp.root_eq] at this; exact this)
            have hnot_side : rS' ∉ treeBranch S'.activeTree tN' tCN' := by
              rw [hSG.mem_treeBranch_new_edge hV.isTree rS' hr_ne_tC hr_ne_tN, hr_map]
              rintro ⟨s, hts, hsC, hrs⟩
              have hsp : s = p := by
                by_contra hne
                exact treeBranch_disjoint_of_ne hV.isTree hts htp hne hrs hbrP
              exact hp_notC (hsp ▸ hsC)
            rw [hx_eq]
            exact (mem_treeBranch_or_symm hisTree' hSG.contracted.adj_uv.symm rS').resolve_left hnot_side
      · by_cases hxt : x'.1 = t
        · -- `x' = tN'` (and `t ≠ S.root` because `hx' : x'.1 ≠ S'.root`)
          have hx_eq : x' = tN' := Subtype.ext hxt
          have htr : t ≠ S.root := fun h => hx' (by rw [hxt, hSp.root_eq, h])
          obtain ⟨hteP, p, htp, hendP, hbrP⟩ := hV.par_nonroot tN htr
          rw [hxt, hSp.par_t]
          split_ifs with hpm
          · -- `parT` moved to `tC`, so `t`'s new parent is `teNew` toward `tC`!
            have hteNew' : S'.isActiveTE S.teNext := (hte'_iff _).mpr (Or.inl rfl)
            have hadj_xtC : S'.activeTree.Adj x' tCN' := by rw [hx_eq]; exact hSG.contracted.adj_uv.symm
            refine ⟨hteNew', tCN', hadj_xtC, Or.inl ⟨hSp.hNew.1, hSp.hNew.2.1⟩, ?_⟩
            obtain ⟨e₀, he₀C, he₀_te⟩ := hpm.2
            have heT := hSp.C_sub e₀ he₀C
            have hh₀ : S.eToH.getD e₀ 0 ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD (S.eToH.getD e₀ 0) 0 = e₀ := by
              simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
              obtain ⟨h', hh', rfl⟩ := heT
              rw [(hV.arena_edge_of_half tN ht_deg h' hh').2.1]; exact ⟨hh', rfl⟩
            have hp_in_C : p ∈ C_nbrs := by
              rw [Finset.mem_image]
              refine ⟨e₀, List.mem_toFinset.mpr he₀C, Subtype.ext ?_⟩
              rw [arenaEdgeNbr_val hV ht_deg heT]
              have hact₀ := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 _).mp hh₀.1
              have hvP := hV.te_valid _ hteP
              rcases hact₀.1.2 with hh0 | hh0
              · rw [he₀_te] at hh0; rw [hh0, hvP.2.2.2.2.2.1]
                have ht0 : S.hNode.getD (2 * S.nParEdge.getD t 0) 0 = t := by rw [← hh0]; exact hact₀.2
                rcases hendP with ⟨_, h⟩ | ⟨_, h⟩
                · exact h
                · exact (hvP.2.2.2.2.1 (ht0.trans h.symm)).elim
              · rw [he₀_te] at hh0; rw [hh0, hvP.2.2.2.2.2.2.1]
                have ht1 : S.hNode.getD (2 * S.nParEdge.getD t 0 + 1) 0 = t := by rw [← hh0]; exact hact₀.2
                rcases hendP with ⟨h, _⟩ | ⟨h, _⟩
                · exact (hvP.2.2.2.2.1 (h.trans ht1.symm)).elim
                · exact h
            have hr_ne_tC : rS' ≠ tCN' := fun h => by
              have := congrArg Subtype.val h; dsimp only [rS', tCN'] at this; rw [hSp.root_eq] at this
              have := hV.root_lt; wr_omega
            have hr_ne_tN : rS' ≠ tN' := fun h => htr (by
              have := congrArg Subtype.val h; dsimp only [rS', tN'] at this; rw [hSp.root_eq] at this; exact this.symm)
            rw [hx_eq, hSG.mem_treeBranch_new_edge hV.isTree rS' hr_ne_tC hr_ne_tN, hr_map]
            exact ⟨p, htp, hp_in_C, hbrP⟩
          · -- `parT` stayed on `t`!
            wr_set teP := S.nParEdge.getD t 0
            have hteP' : S'.isActiveTE teP := (hte'_iff _).mpr (Or.inr hteP)
            have hp_ne_t : p ≠ tN := htp.ne.symm
            have hp_ne_c : p.1 ≠ S.nodeNext := by have := hV.active_lt p.1 p.2.1 p.2.2; wr_omega
            let p' : S'.ActiveNode := ⟨p.1, by rw [hSp.capN_eq]; exact p.2.1, by rw [hSp.nActive_other p.1 hp_ne_c]; exact p.2.2⟩
            have hπp' : π p' = p := Subtype.ext (by rw [hπ_val]; exact ite_eq_right hp_ne_c)
            have hnot_moved : ∀ h ∈ [2 * teP, 2 * teP + 1],
                ¬ (S.hNode.getD h 0 = t ∧ S.hTorsoE.getD h 0 ∈ C) := fun h hh ⟨hnt, heC⟩ => by
              have hvP := hV.te_valid teP hteP
              have he_h : S.hEdge.getD h 0 = teP := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
                rcases hh with rfl | rfl; exact hvP.2.2.2.2.2.2.2.1; exact hvP.2.2.2.2.2.2.2.2
              have hh_mem : h ∈ S.nodeHalfEdges t := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h).mpr
                ⟨⟨he_h.symm ▸ hteP, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; rw [he_h]; exact hh⟩, hnt⟩
              exact hpm ⟨hteP.1, S.hTorsoE.getD h 0, heC, by rw [(hV.arena_edge_of_half tN ht_deg h hh_mem).2.1, he_h]⟩
            have hend' : (S'.hNode.getD (2 * teP) 0 = t ∧ S'.hNode.getD (2 * teP + 1) 0 = p'.1) ∨
                (S'.hNode.getD (2 * teP) 0 = p'.1 ∧ S'.hNode.getD (2 * teP + 1) 0 = t) := by
              rw [hSp.hNode_old teP hteP (2 * teP) (by simp),
                hSp.hNode_old teP hteP (2 * teP + 1) (by simp),
                ite_eq_right (hnot_moved _ (by simp)), ite_eq_right (hnot_moved _ (by simp))]
              exact hendP
            have hadj_xp' : S'.activeTree.Adj x' p' :=
              ⟨fun h => hp_ne_t (Subtype.ext (hxt.symm.trans (congrArg Subtype.val h)).symm), teP, hteP', by rw [hxt]; exact hend'⟩
            refine ⟨hteP', p', hadj_xp', hend', ?_⟩
            have hne_π : π x' ≠ π p' := by rw [hx_eq, hπ_tN, hπp']; exact htp.ne
            have hbr_iff := hSG.contracted.mem_treeBranch_iff hisTree' hadj_xp' hne_π rS'
            rw [hr_map, hx_eq, hπ_tN, hπp'] at hbr_iff
            rw [hx_eq]; exact hbr_iff.mp hbrP
        · -- `x' ≠ tCN', tN'`
          rw [hSp.par_other x'.1 hxt hxc]
          have hπx_val : (π x').1 = x'.1 := by rw [hπ_val, ite_eq_right hxc]
          have hxr : (π x').1 ≠ S.root := by rw [hπx_val]; rw [hSp.root_eq] at hx'; exact hx'
          obtain ⟨hteP, p, hxp, hendP, hbrP⟩ := hV.par_nonroot (π x') hxr
          rw [hπx_val] at hteP hendP
          wr_set teP := S.nParEdge.getD x'.1 0
          have hteP' : S'.isActiveTE teP := (hte'_iff _).mpr (Or.inr hteP)
          have hvP' := hte_valid' teP hteP'
          have h0 := hSp.hNode_old teP hteP (2 * teP) (by simp)
          have h1 := hSp.hNode_old teP hteP (2 * teP + 1) (by simp)
          rcases hendP with ⟨hx0, hp1⟩ | ⟨hp0, hx1⟩
          · have hx0' : S'.hNode.getD (2 * teP) 0 = x'.1 := by
              rw [h0, ite_eq_right (fun hc => hxt (hx0.symm.trans hc.1)), hx0]
            let p' : S'.ActiveNode := ⟨S'.hNode.getD (2 * teP + 1) 0,
              lt_of_lt_of_le hvP'.2.2.1 hSp.struct'.nodeNext_le, hvP'.2.2.2.1⟩
            have hπp' : π p' = p := Subtype.ext (by
              rw [hπ_val]; change (if S'.hNode.getD (2 * teP + 1) 0 = S.nodeNext then t else S'.hNode.getD (2 * teP + 1) 0) = p.1
              rw [h1]
              by_cases hc : S.hNode.getD (2 * teP + 1) 0 = t ∧ S.hTorsoE.getD (2 * teP + 1) 0 ∈ C
              · rw [ite_eq_left hc, ite_eq_left rfl]; exact hc.1.symm.trans hp1
              · rw [ite_eq_right hc, hp1, ite_eq_right (by have := hV.active_lt p.1 p.2.1 p.2.2; wr_omega)])
            have hadj_xp' : S'.activeTree.Adj x' p' :=
              ⟨fun h => hvP'.2.2.2.2.1 (hx0'.trans (congrArg Subtype.val h)), teP, hteP', Or.inl ⟨hx0', rfl⟩⟩
            have hne_π : π x' ≠ π p' := by rw [hπp']; exact hxp.ne
            refine ⟨hteP', p', hadj_xp', Or.inl ⟨hx0', rfl⟩, ?_⟩
            have hbr_iff := hSG.contracted.mem_treeBranch_iff hisTree' hadj_xp' hne_π rS'
            rw [hr_map, hπp'] at hbr_iff; exact hbr_iff.mp hbrP
          · have hx1' : S'.hNode.getD (2 * teP + 1) 0 = x'.1 := by
              rw [h1, ite_eq_right (fun hc => hxt (hx1.symm.trans hc.1)), hx1]
            let p' : S'.ActiveNode := ⟨S'.hNode.getD (2 * teP) 0,
              lt_of_lt_of_le hvP'.1 hSp.struct'.nodeNext_le, hvP'.2.1⟩
            have hπp' : π p' = p := Subtype.ext (by
              rw [hπ_val]; change (if S'.hNode.getD (2 * teP) 0 = S.nodeNext then t else S'.hNode.getD (2 * teP) 0) = p.1
              rw [h0]
              by_cases hc : S.hNode.getD (2 * teP) 0 = t ∧ S.hTorsoE.getD (2 * teP) 0 ∈ C
              · rw [ite_eq_left hc, ite_eq_left rfl]; exact hc.1.symm.trans hp0
              · rw [ite_eq_right hc, hp0, ite_eq_right (by have := hV.active_lt p.1 p.2.1 p.2.2; wr_omega)])
            have hadj_xp' : S'.activeTree.Adj x' p' :=
              ⟨fun h => hvP'.2.2.2.2.1 ((congrArg Subtype.val h).symm.trans hx1'.symm), teP, hteP', Or.inr ⟨rfl, hx1'⟩⟩
            have hne_π : π x' ≠ π p' := by rw [hπp']; exact hxp.ne
            refine ⟨hteP', p', hadj_xp', Or.inr ⟨rfl, hx1'⟩, ?_⟩
            have hbr_iff := hSG.contracted.mem_treeBranch_iff hisTree' hadj_xp' hne_π rS'
            rw [hr_map, hπp'] at hbr_iff; exact hbr_iff.mp hbrP
    · -- adh_sll
      intro te hte'
      rcases (hte'_iff te).mp hte' with rfl | hteS
      · exact ⟨hSp.adh_new.1, hSp.adh_new.2.1, hSp.adh_new.2.2.2.1, hSp.adh_new.2.2.2.2.2⟩
      · have ⟨hsll, hlen, hnd, hlt⟩ := hV.adh_sll te hteS
        have hslots := hadh_slots_old te hteS
        have hmap_eq : (S.teAdhSlots te).map (fun a => S'.aVert.getD a 0) =
            (S.teAdhSlots te).map (fun a => S.aVert.getD a 0) :=
          List.map_congr_left fun a ha => (hSp.aPool_old a (hsll.bounds a ha).2).1
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hslots, (hSp.adh_old te hteS.2.1).1]
          exact (validSLL_mono_cap hsll hSp.adhNext_ge).congr_nxt fun s hs => (hSp.aPool_old s (hsll.bounds s hs).2).2
        · rw [hslots, (hSp.adh_old te hteS.2.1).2]; exact hlen
        · rw [hslots, hmap_eq]; exact hnd
        · intro a ha; rw [hslots] at ha
          rw [(hSp.aPool_old a (hsll.bounds a ha).2).1, hSp.capVG_eq]; exact hlt a ha
    · -- arena_edge_of_half
      intro x' hx' h hh
      by_cases hxc : x'.1 = S.nodeNext
      · rw [hxc] at hh
        have h1 := hSp.arena_tC h hh
        exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
      · by_cases hxt : x'.1 = t
        · rw [hxt] at hh
          have h1 := hSp.arena_t h hh
          exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
        · have hxS : S.nActive.getD x'.1 0 = 1 := by rw [← hSp.nActive_other x'.1 hxc]; exact x'.2.2
          have hxl0 : S.nIsLeaf.getD x'.1 0 = 0 := by
            rw [← hSp.nIsLeaf_other x'.1 hxc]
            rcases (hleaf_flag' x').2 with h0 | h1
            · exact h0
            · have := (hleaf_flag' x').1.mp h1; wr_omega
          have hlist := (hSp.dll_other x'.1 (hSp.capN_eq ▸ x'.2.1) hxS hxt).1
          have hhS : h ∈ S.nodeHalfEdges x'.1 := hlist ▸ hh
          have h1 := hSp.arena_other x'.1 (hSp.capN_eq ▸ x'.2.1) hxS hxl0 hxt h hhS
          let x : S.ActiveNode := ⟨x'.1, hSp.capN_eq ▸ x'.2.1, hxS⟩
          have hxdeg : 2 ≤ S.activeTree.degree x := by
            by_contra hlt; have := (hV.leaf_flag x).1.mpr (by wr_omega); dsimp only [x] at this; wr_omega
          have hS_edge := hV.arena_edge_of_half x hxdeg h hhS
          have hactS := ((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 h).mp hhS
          have hlt_h : h < 2 * S.teNext := by rcases hactS.1.2 with h0 | h0 <;> have := hactS.1.1.2.1 <;> wr_omega
          refine ⟨h1.2.1, h1.2.2.1, ?_⟩
          rw [h1.2.2.2, hSp.hEdge_old h hlt_h, hadh_slots_old _ hactS.1.1]
          have hmap_v : (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).image (fun lv => S'.vGlob.getD lv 0) =
              (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).image (fun lv => S.vGlob.getD lv 0) :=
            Finset.image_congr fun lv hlv => hSp.vGlob_old lv (hV.arena_verts_lt _ hS_edge.1 lv hlv).1
          have hmap_a : (S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S'.aVert.getD a 0) =
              (S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S.aVert.getD a 0) :=
            List.map_congr_left fun a ha => (hSp.aPool_old a ((hV.adh_sll _ hactS.1.1).1.bounds a ha).2).1
          rw [hmap_v, hmap_a, hS_edge.2.2]
    · -- arena_edges_cover
      intro he hhe
      obtain ⟨x, hxcap, hxact, hxl0, hmem, hto⟩ := hSp.arena_cover he hhe
      let x' : S'.ActiveNode := ⟨x, hxcap, hxact⟩
      have hxdeg : 2 ≤ S'.activeTree.degree x' := by
        by_contra hlt; have := (hleaf_flag' x').1.mpr (by wr_omega); dsimp only [x'] at this; wr_omega
      exact ⟨x', hxdeg, hmem, hto⟩
    · -- arena_verts_lt
      exact hSp.arena_verts_lt
    · -- arena_verts_disj
      intro x' y' hne hx' hy'
      rw [Finset.disjoint_left]
      intro lv hlvx hlvy
      have hv_old : ∀ z' : S'.ActiveNode, 2 ≤ S'.activeTree.degree z' → z'.1 ≠ S.nodeNext →
          S'.torsoVertSet z'.1 ⊆ S.torsoVertSet z'.1 ∧
          (∀ w ∈ S'.torsoVertSet z'.1, w < S.vNext) := by
        intro z' hz' hzc
        have hzS : S.nActive.getD z'.1 0 = 1 := by rw [← hSp.nActive_other z'.1 hzc]; exact z'.2.2
        let z : S.ActiveNode := ⟨z'.1, hSp.capN_eq ▸ z'.2.1, hzS⟩
        have hzdeg : 2 ≤ S.activeTree.degree z := by
          by_cases hzt : z'.1 = t
          · have : z = tN := Subtype.ext hzt; rw [this]; exact ht_deg
          · have : z = π z' := Subtype.ext (by rw [hπ_val, ite_eq_right hzc])
            rw [this, ← hdeg_other z' (fun h => hzc (congrArg Subtype.val h)) (fun h => hzt (congrArg Subtype.val h))]
            exact hz'
        have hsub : S'.torsoVertSet z'.1 ⊆ S.torsoVertSet z'.1 := by
          intro w hw
          obtain ⟨he, hhe, hwh⟩ := HGraph.mem_edgeVerts.mp hw
          simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
          obtain ⟨h, hh, rfl⟩ := hhe
          by_cases hzt : z'.1 = t
          · rw [hzt] at hh ⊢; exact (hSp.arena_t h hh).2.2.2 hwh
          · have hzl0 : S.nIsLeaf.getD z'.1 0 = 0 := by
              rw [← hSp.nIsLeaf_other z'.1 hzc]
              rcases (hleaf_flag' z').2 with h0 | h1; exact h0; have := (hleaf_flag' z').1.mp h1; wr_omega
            have hhS : h ∈ S.nodeHalfEdges z'.1 := (hSp.dll_other z'.1 (hSp.capN_eq ▸ z'.2.1) hzS hzt).1 ▸ hh
            have h1 := hSp.arena_other z'.1 (hSp.capN_eq ▸ z'.2.1) hzS hzl0 hzt h hhS
            exact HGraph.mem_edgeVerts.mpr ⟨S.hTorsoE.getD h 0,
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hhS, rfl⟩), h1.2.2.2 ▸ hwh⟩
        refine ⟨hsub, fun w hw => ?_⟩
        obtain ⟨he, hhe, hwh⟩ := HGraph.mem_edgeVerts.mp (hsub hw)
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
        obtain ⟨h, hh, rfl⟩ := hhe
        exact (hV.arena_verts_lt _ (hV.arena_edge_of_half z hzdeg h hh).1 w hwh).1
      have hv_tC : ∀ w ∈ S'.torsoVertSet S.nodeNext, S.vNext ≤ w := fun w hw => by
        obtain ⟨he, hhe, hwh⟩ := HGraph.mem_edgeVerts.mp hw
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
        obtain ⟨h, hh, rfl⟩ := hhe
        exact (hSp.arena_tC h hh).2.2.2 w hwh
      by_cases hxc : x'.1 = S.nodeNext
      · have hyc : y'.1 ≠ S.nodeNext := fun h => hne (Subtype.ext (hxc.trans h.symm))
        have h1 := hv_tC lv (hxc ▸ hlvx)
        have h2 := (hv_old y' hy' hyc).2 lv hlvy
        wr_omega
      · by_cases hyc : y'.1 = S.nodeNext
        · have h1 := hv_tC lv (hyc ▸ hlvy)
          have h2 := (hv_old x' hx' hxc).2 lv hlvx
          wr_omega
        · have hxS : S.nActive.getD x'.1 0 = 1 := by rw [← hSp.nActive_other x'.1 hxc]; exact x'.2.2
          have hyS : S.nActive.getD y'.1 0 = 1 := by rw [← hSp.nActive_other y'.1 hyc]; exact y'.2.2
          let x : S.ActiveNode := ⟨x'.1, hSp.capN_eq ▸ x'.2.1, hxS⟩
          let y : S.ActiveNode := ⟨y'.1, hSp.capN_eq ▸ y'.2.1, hyS⟩
          have hxdeg : 2 ≤ S.activeTree.degree x := by
            by_cases hxt : x'.1 = t
            · have : x = tN := Subtype.ext hxt; rw [this]; exact ht_deg
            · have : x = π x' := Subtype.ext (by rw [hπ_val, ite_eq_right hxc])
              rw [this, ← hdeg_other x' (fun h => hxc (congrArg Subtype.val h)) (fun h => hxt (congrArg Subtype.val h))]
              exact hx'
          have hydeg : 2 ≤ S.activeTree.degree y := by
            by_cases hyt : y'.1 = t
            · have : y = tN := Subtype.ext hyt; rw [this]; exact ht_deg
            · have : y = π y' := Subtype.ext (by rw [hπ_val, ite_eq_right hyc])
              rw [this, ← hdeg_other y' (fun h => hyc (congrArg Subtype.val h)) (fun h => hyt (congrArg Subtype.val h))]
              exact hy'
          exact Finset.disjoint_left.mp (hV.arena_verts_disj x y
            (fun h => hne (Subtype.ext (show x.1 = y.1 from congrArg Subtype.val h))) hxdeg hydeg)
            ((hv_old x' hx' hxc).1 hlvx) ((hv_old y' hy' hyc).1 hlvy)
    · -- arena_vGlob_inj
      intro x' hx' lv₁ h1 lv₂ h2 heq
      by_cases hxc : x'.1 = S.nodeNext
      · exact hSp.arena_tC_vGlob_inj lv₁ (hxc ▸ h1) lv₂ (hxc ▸ h2) heq
      · have hxS : S.nActive.getD x'.1 0 = 1 := by rw [← hSp.nActive_other x'.1 hxc]; exact x'.2.2
        let x : S.ActiveNode := ⟨x'.1, hSp.capN_eq ▸ x'.2.1, hxS⟩
        have hxdeg : 2 ≤ S.activeTree.degree x := by
          by_cases hxt : x'.1 = t
          · have : x = tN := Subtype.ext hxt; rw [this]; exact ht_deg
          · have : x = π x' := Subtype.ext (by rw [hπ_val, ite_eq_right hxc])
            rw [this, ← hdeg_other x' (fun h => hxc (congrArg Subtype.val h)) (fun h => hxt (congrArg Subtype.val h))]
            exact hx'
        have hsub : ∀ lv ∈ S'.torsoVertSet x'.1, lv ∈ S.torsoVertSet x'.1 ∧ lv < S.vNext := by
          intro lv hlv
          obtain ⟨he, hhe, hlvh⟩ := HGraph.mem_edgeVerts.mp hlv
          simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
          obtain ⟨h, hh, rfl⟩ := hhe
          have hmemS : lv ∈ S.torsoVertSet x'.1 := by
            by_cases hxt : x'.1 = t
            · rw [hxt] at hh ⊢; exact (hSp.arena_t h hh).2.2.2 hlvh
            · have hxl0 : S.nIsLeaf.getD x'.1 0 = 0 := by
                rw [← hSp.nIsLeaf_other x'.1 hxc]
                rcases (hleaf_flag' x').2 with h0 | h1'; exact h0; have := (hleaf_flag' x').1.mp h1'; wr_omega
              have hhS : h ∈ S.nodeHalfEdges x'.1 := (hSp.dll_other x'.1 (hSp.capN_eq ▸ x'.2.1) hxS hxt).1 ▸ hh
              have h1' := hSp.arena_other x'.1 (hSp.capN_eq ▸ x'.2.1) hxS hxl0 hxt h hhS
              exact HGraph.mem_edgeVerts.mpr ⟨S.hTorsoE.getD h 0,
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hhS, rfl⟩), h1'.2.2.2 ▸ hlvh⟩
          obtain ⟨heS, hheS, hlvS⟩ := HGraph.mem_edgeVerts.mp hmemS
          simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hheS
          obtain ⟨hS, hhS, rfl⟩ := hheS
          exact ⟨hmemS, (hV.arena_verts_lt _ (hV.arena_edge_of_half x hxdeg hS hhS).1 lv hlvS).1⟩
        have ⟨h1S, h1lt⟩ := hsub lv₁ h1
        have ⟨h2S, h2lt⟩ := hsub lv₂ h2
        rw [hSp.vGlob_old lv₁ h1lt, hSp.vGlob_old lv₂ h2lt] at heq
        exact hV.arena_vGlob_inj x hxdeg lv₁ h1S lv₂ h2S heq
    · -- node_size_eq
      intro x' hx'
      -- Precompute the sum of `teAdhLen` over the moved half-edges of `C`.
      have hC_sum_eq :
          (C.map (fun e => (S.hg.toHGraph.inc e).card)).sum =
          ∑ h ∈ C.toFinset.image (fun e => S.eToH.getD e 0), S.teAdhLen.getD (S.hEdge.getD h 0) 0 := by
        have hinj : Set.InjOn (fun e => S.eToH.getD e 0) (C.toFinset : Set ℕ) := fun e₁ he₁ e₂ he₂ heq => by
          dsimp only at heq
          have h1 := hSp.C_sub e₁ (List.mem_toFinset.mp he₁)
          have h2 := hSp.C_sub e₂ (List.mem_toFinset.mp he₂)
          simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at h1 h2
          obtain ⟨h₁, hh₁, rfl⟩ := h1; obtain ⟨h₂, hh₂, rfl⟩ := h2
          rw [(hV.arena_edge_of_half tN ht_deg h₁ hh₁).2.1, (hV.arena_edge_of_half tN ht_deg h₂ hh₂).2.1] at heq
          rw [heq]
        rw [Finset.sum_image hinj, ← List.sum_toFinset _ hSp.C_nd]
        refine Finset.sum_congr rfl fun e he => ?_
        have heT := hSp.C_sub e (List.mem_toFinset.mp he)
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
        obtain ⟨h, hh, rfl⟩ := heT
        rw [(hV.arena_edge_of_half tN ht_deg h hh).2.1]
        exact SBDState.arena_inc_card_eq_adhLen hV ht_deg hh
      have hC_sub_t : C.toFinset.image (fun e => S.eToH.getD e 0) ⊆ (S.nodeHalfEdges t).toFinset := by
        intro h hh
        obtain ⟨e, heC, rfl⟩ := Finset.mem_image.mp hh
        have heT := hSp.C_sub e (List.mem_toFinset.mp heC)
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
        obtain ⟨h', hh', rfl⟩ := heT
        rw [(hV.arena_edge_of_half tN ht_deg h' hh').2.1]; exact List.mem_toFinset.mpr hh'
      by_cases hxc : x'.1 = S.nodeNext
      · rw [hxc, hSp.nSize_tC, hSp.nDeg_tC, hC_sum_eq, ← List.sum_toFinset _ hSp.dll_tC.1.nodup]
        have hfin : (S'.nodeHalfEdges S.nodeNext).toFinset =
            insert (2 * S.teNext + 1) (C.toFinset.image fun e => S.eToH.getD e 0) := by
          ext h; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_image, hSp.dll_tC.2]
          constructor
          · rintro (rfl | ⟨hh, heC⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨S.hTorsoE.getD h 0, heC, (hV.arena_edge_of_half tN ht_deg h hh).2.1⟩
          · rintro (rfl | ⟨e, heC, rfl⟩)
            · exact Or.inl rfl
            · have heT := hSp.C_sub e heC
              simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
              obtain ⟨h', hh', rfl⟩ := heT
              have h1 := (hV.arena_edge_of_half tN ht_deg h' hh').2.1
              exact Or.inr ⟨h1.symm ▸ hh', by rwa [h1]⟩
        have hnot_in : 2 * S.teNext + 1 ∉ C.toFinset.image (fun e => S.eToH.getD e 0) := fun hm => by
          have hb := ((hV.node_dll t hSp.t_lt hSp.t_act).1.bounds _ (List.mem_toFinset.mp (hC_sub_t hm))).2; wr_omega
        rw [hfin, Finset.sum_insert hnot_in, hSp.hNew.2.2.2.2.2, hSp.adh_new.2.2.1]
        have hcongr : ∑ h ∈ C.toFinset.image (fun e => S.eToH.getD e 0),
            S'.teAdhLen.getD (S'.hEdge.getD h 0) 0 =
            ∑ h ∈ C.toFinset.image (fun e => S.eToH.getD e 0), S.teAdhLen.getD (S.hEdge.getD h 0) 0 := by
          refine Finset.sum_congr rfl fun h hh => ?_
          have hhS := List.mem_toFinset.mp (hC_sub_t hh)
          have hact := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h).mp hhS
          have hlt_h : h < 2 * S.teNext := by rcases hact.1.2 with h0 | h0 <;> have := hact.1.1.2.1 <;> wr_omega
          rw [hSp.hEdge_old h hlt_h, (hSp.adh_old _ hact.1.1.2.1).2]
        rw [hcongr]; wr_omega
      · by_cases hxt : x'.1 = t
        · rw [hxt, hSp.nSize_t, hSp.nDeg_t, hC_sum_eq, hV.node_size_eq tN ht_deg,
            ← List.sum_toFinset _ hSp.dll_t.1.nodup,
            ← List.sum_toFinset _ (hV.node_dll t hSp.t_lt hSp.t_act).1.nodup]
          have hfin : (S'.nodeHalfEdges t).toFinset =
              insert (2 * S.teNext) ((S.nodeHalfEdges t).toFinset \ (C.toFinset.image fun e => S.eToH.getD e 0)) := by
            ext h; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_image, hSp.dll_t.2]
            constructor
            · rintro (rfl | ⟨hh, hnotC⟩)
              · exact Or.inl rfl
              · refine Or.inr ⟨hh, ?_⟩; rintro ⟨e, heC, heq⟩
                have heT := hSp.C_sub e heC
                simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
                obtain ⟨h', hh', rfl⟩ := heT
                rw [(hV.arena_edge_of_half tN ht_deg h' hh').2.1] at heq; subst heq; exact hnotC heC
            · rintro (rfl | ⟨hh, hnot⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨hh, fun hC => hnot ⟨S.hTorsoE.getD h 0, hC, (hV.arena_edge_of_half tN ht_deg h hh).2.1⟩⟩
          have hnot_in : 2 * S.teNext ∉ (S.nodeHalfEdges t).toFinset \ (C.toFinset.image fun e => S.eToH.getD e 0) := fun hm => by
            have hb := ((hV.node_dll t hSp.t_lt hSp.t_act).1.bounds _ (List.mem_toFinset.mp (Finset.mem_sdiff.mp hm).1)).2; wr_omega
          rw [hfin, Finset.sum_insert hnot_in, hSp.hNew.2.2.2.2.1, hSp.adh_new.2.2.1]
          have hcongr : ∑ h ∈ (S.nodeHalfEdges t).toFinset \ (C.toFinset.image fun e => S.eToH.getD e 0),
              S'.teAdhLen.getD (S'.hEdge.getD h 0) 0 =
              ∑ h ∈ (S.nodeHalfEdges t).toFinset \ (C.toFinset.image fun e => S.eToH.getD e 0),
                S.teAdhLen.getD (S.hEdge.getD h 0) 0 := by
            refine Finset.sum_congr rfl fun h hh => ?_
            have hhS := List.mem_toFinset.mp (Finset.mem_sdiff.mp hh).1
            have hact := ((hV.node_dll t hSp.t_lt hSp.t_act).2.2.1 h).mp hhS
            have hlt_h : h < 2 * S.teNext := by rcases hact.1.2 with h0 | h0 <;> have := hact.1.1.2.1 <;> wr_omega
            rw [hSp.hEdge_old h hlt_h, (hSp.adh_old _ hact.1.1.2.1).2]
          rw [hcongr]
          have hsplit_sum := Finset.sum_sdiff hC_sub_t (f := fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0)
          have htN_val : tN.1 = t := rfl
          rw [htN_val]
          have := hSp.C_compl_ge2
          wr_omega
        · -- `x' ≠ t, S.nodeNext`
          have hxS : S.nActive.getD x'.1 0 = 1 := by rw [← hSp.nActive_other x'.1 hxc]; exact x'.2.2
          let x : S.ActiveNode := ⟨x'.1, hSp.capN_eq ▸ x'.2.1, hxS⟩
          have hxdeg : 2 ≤ S.activeTree.degree x := by
            have : x = π x' := Subtype.ext (by rw [hπ_val, ite_eq_right hxc])
            rw [this, ← hdeg_other x' (fun h => hxc (congrArg Subtype.val h)) (fun h => hxt (congrArg Subtype.val h))]
            exact hx'
          rw [hSp.nSize_other x'.1 hxt hxc, hSp.nDeg_other x'.1 hxt hxc,
            (hSp.dll_other x'.1 (hSp.capN_eq ▸ x'.2.1) hxS hxt).1, hV.node_size_eq x hxdeg]
          congr 1; congr 1
          refine List.map_congr_left fun h hh => ?_
          have hact := ((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 h).mp hh
          have hlt_h : h < 2 * S.teNext := by rcases hact.1.2 with h0 | h0 <;> have := hact.1.1.2.1 <;> wr_omega
          rw [hSp.hEdge_old h hlt_h, (hSp.adh_old _ hact.1.1.2.1).2]
  -- Prove `SuperbranchDecomp.IsSplitOf hV'.toSBD hV.toSBD tN C_nbrs tCN' tN' π` AND `S'.ValidAdh G`!
  have hleaf_eq : ∀ (x' : S'.ActiveNode) (hx' : S'.activeTree.degree x' ≤ 1)
      (hx : S.activeTree.degree (π x') ≤ 1),
      hV.toSBD.leafVal (π x') hx = hV'.toSBD.leafVal x' hx' := by
    intro x' hx' _
    have hx1 : x' ≠ tCN' := fun h => by subst h; wr_omega
    have hxc : x'.1 ≠ S.nodeNext := fun h => hx1 (Subtype.ext h)
    change S.nLeafEdge.getD (π x').1 0 = S'.nLeafEdge.getD x'.1 0
    rw [hπ_val, ite_eq_right hxc, hSp.nLeafEdge_other x'.1 hxc]
  have hdeg_sbd' : ∀ x : S'.ActiveNode, hV'.toSBD.tree.degree x = S'.activeTree.degree x := fun x => by
    simp only [SBDState.Valid.toSBD, SimpleGraph.degree]
    congr 1
  have hedgeSide_old : ∀ x' y' : S'.ActiveNode, S'.activeTree.Adj x' y' → π x' ≠ π y' →
      hV.toSBD.edgeSide (π x') (π y') = hV'.toSBD.edgeSide x' y' := by
    intro x' y' hadj' hneπ
    apply Finset.ext; intro e
    refine (SuperbranchDecomp.mem_edgeSide hV.toSBD).trans ?_
    refine (exists_congr fun heG => ?_).trans (SuperbranchDecomp.mem_edgeSide hV'.toSBD).symm
    let ℓ' := hV'.toSBD.lmap.symm ⟨e, heG⟩
    let ℓ := hV.toSBD.lmap.symm ⟨e, heG⟩
    have hℓ_eq : π ℓ'.1 = ℓ.1 := by
      have h1 : ℓ'.1 ≠ tCN' := fun h => by
        have hlt : S'.activeTree.degree tCN' ≤ 1 := by rw [← hdeg_sbd', ← h]; exact ℓ'.2
        have := hdeg_tCN'; wr_omega
      have h2 : ℓ'.1 ≠ tN' := fun h => by
        have hlt : S'.activeTree.degree tN' ≤ 1 := by rw [← hdeg_sbd', ← h]; exact ℓ'.2
        have := hdeg_tN'; wr_omega
      have hdeg_π : S.activeTree.degree (π ℓ'.1) ≤ 1 := by
        rw [← hdeg_other ℓ'.1 h1 h2]; exact hdeg_sbd' ℓ'.1 ▸ ℓ'.2
      have hv_eq : hV.toSBD.leafVal (π ℓ'.1) hdeg_π = hV.toSBD.leafVal ℓ.1 ℓ.2 := by
        rw [hleaf_eq ℓ'.1 ℓ'.2 hdeg_π]
        change (hV'.toSBD.lmap (hV'.toSBD.lmap.symm ⟨e, heG⟩)).1 = (hV.toSBD.lmap (hV.toSBD.lmap.symm ⟨e, heG⟩)).1
        simp
      exact congrArg Subtype.val (hV.toSBD.lmap.injective (Subtype.ext hv_eq))
    have hiff := hSG.contracted.mem_treeBranch_iff hisTree' hadj'.symm hneπ.symm ℓ'.1
    rw [hℓ_eq] at hiff
    exact hiff
  have hadh_old_eq : ∀ x' y' : S'.ActiveNode, S'.activeTree.Adj x' y' → π x' ≠ π y' →
      hV.toSBD.adh (π x') (π y') = hV'.toSBD.adh x' y' := fun x' y' hadj' hneπ => by
    simp only [SuperbranchDecomp.adh, hedgeSide_old x' y' hadj' hneπ]
  -- New edge `edgeSide tCN' tN' = hV.toSBD.expandTorso tN C_nbrs`.
  have hedgeSide_new : hV'.toSBD.edgeSide tCN' tN' = hV.toSBD.expandTorso tN C_nbrs := by
    apply Finset.ext; intro e
    refine (SuperbranchDecomp.mem_edgeSide hV'.toSBD).trans ?_
    unfold SuperbranchDecomp.expandTorso
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨heG, hbr⟩
      let ℓ' := hV'.toSBD.lmap.symm ⟨e, heG⟩
      have h1 : ℓ'.1 ≠ tCN' := fun h => by
        have hlt : S'.activeTree.degree tCN' ≤ 1 := by rw [← hdeg_sbd', ← h]; exact ℓ'.2
        have := hdeg_tCN'; wr_omega
      have h2 : ℓ'.1 ≠ tN' := fun h => by
        have hlt : S'.activeTree.degree tN' ≤ 1 := by rw [← hdeg_sbd', ← h]; exact ℓ'.2
        have := hdeg_tN'; wr_omega
      obtain ⟨s, hts, hsC, hπℓ⟩ := (hSG.mem_treeBranch_new_edge hV.isTree ℓ'.1 h1 h2).mp hbr
      have hℓ_eq : π ℓ'.1 = (hV.toSBD.lmap.symm ⟨e, heG⟩).1 := by
        have hdeg_π : S.activeTree.degree (π ℓ'.1) ≤ 1 := by
          rw [← hdeg_other ℓ'.1 h1 h2]; exact hdeg_sbd' ℓ'.1 ▸ ℓ'.2
        have hv_eq : hV.toSBD.leafVal (π ℓ'.1) hdeg_π = hV.toSBD.leafVal (hV.toSBD.lmap.symm ⟨e, heG⟩).1
            (hV.toSBD.lmap.symm ⟨e, heG⟩).2 := by
          rw [hleaf_eq ℓ'.1 ℓ'.2 hdeg_π]
          change (hV'.toSBD.lmap (hV'.toSBD.lmap.symm ⟨e, heG⟩)).1 = (hV.toSBD.lmap (hV.toSBD.lmap.symm ⟨e, heG⟩)).1
          simp
        exact congrArg Subtype.val (hV.toSBD.lmap.injective (Subtype.ext hv_eq))
      refine ⟨s, Finset.mem_inter.mpr ⟨hsC, (SimpleGraph.mem_neighborFinset ..).mpr hts⟩,
        (SuperbranchDecomp.mem_edgeSide _).mpr ⟨heG, hℓ_eq ▸ hπℓ⟩⟩
    · rintro ⟨s, hs, hes⟩
      obtain ⟨heG, hℓs⟩ := (SuperbranchDecomp.mem_edgeSide _).mp hes
      have hsC : s ∈ C_nbrs := (Finset.mem_inter.mp hs).1
      have hts : S.activeTree.Adj tN s := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_inter.mp hs).2
      refine ⟨heG, ?_⟩
      let ℓ' := hV'.toSBD.lmap.symm ⟨e, heG⟩
      have h1 : ℓ'.1 ≠ tCN' := fun h => by
        have hlt : S'.activeTree.degree tCN' ≤ 1 := by rw [← hdeg_sbd', ← h]; exact ℓ'.2
        have := hdeg_tCN'; wr_omega
      have h2 : ℓ'.1 ≠ tN' := fun h => by
        have hlt : S'.activeTree.degree tN' ≤ 1 := by rw [← hdeg_sbd', ← h]; exact ℓ'.2
        have := hdeg_tN'; wr_omega
      have hℓ_eq : π ℓ'.1 = (hV.toSBD.lmap.symm ⟨e, heG⟩).1 := by
        have hdeg_π : S.activeTree.degree (π ℓ'.1) ≤ 1 := by
          rw [← hdeg_other ℓ'.1 h1 h2]; exact hdeg_sbd' ℓ'.1 ▸ ℓ'.2
        have hv_eq : hV.toSBD.leafVal (π ℓ'.1) hdeg_π = hV.toSBD.leafVal (hV.toSBD.lmap.symm ⟨e, heG⟩).1
            (hV.toSBD.lmap.symm ⟨e, heG⟩).2 := by
          rw [hleaf_eq ℓ'.1 ℓ'.2 hdeg_π]
          change (hV'.toSBD.lmap (hV'.toSBD.lmap.symm ⟨e, heG⟩)).1 = (hV.toSBD.lmap (hV.toSBD.lmap.symm ⟨e, heG⟩)).1
          simp
        exact congrArg Subtype.val (hV.toSBD.lmap.injective (Subtype.ext hv_eq))
      exact (hSG.mem_treeBranch_new_edge hV.isTree ℓ'.1 h1 h2).mpr ⟨s, hts, hsC, hℓ_eq.symm ▸ hℓs⟩
  have hbd_bridge := arena_bd_image_eq_torso_bd ⟨hV, hadh⟩ ht_deg
    (fun e he => hSp.C_sub e (List.mem_toFinset.mp he))
  have hadh_new_eq : hV'.toSBD.adh tCN' tN' = (hV.toSBD.torso tN).bd C_nbrs := by
    unfold SuperbranchDecomp.adh; rw [hedgeSide_new, ← hV.toSBD.bd_torso ht_deg hbd_bridge.1]
  have hVA' : S'.ValidAdh G := by
    refine ⟨hV', fun te hte' => ?_⟩
    rcases (hte'_iff te).mp hte' with rfl | hteS
    · have hu_eq : (⟨S'.hNode.getD (2 * S.teNext) 0, lt_of_lt_of_le (hV'.te_valid S.teNext hte').1 hV'.nodeNext_le,
          (hV'.te_valid S.teNext hte').2.1⟩ : S'.ActiveNode) = tN' := Subtype.ext hSp.hNew.1
      have hv_eq : (⟨S'.hNode.getD (2 * S.teNext + 1) 0, lt_of_lt_of_le (hV'.te_valid S.teNext hte').2.2.1 hV'.nodeNext_le,
          (hV'.te_valid S.teNext hte').2.2.2.1⟩ : S'.ActiveNode) = tCN' := Subtype.ext hSp.hNew.2.1
      dsimp only
      rw [hu_eq, hv_eq, hV'.toSBD.adh_symm hSG.contracted.adj_uv, hadh_new_eq,
        ← hbd_bridge.2.2.1, hSp.adh_new.2.2.2.2.1]
    · have hslots := hadh_slots_old te hteS
      have hmap_eq : (S.teAdhSlots te).map (fun a => S'.aVert.getD a 0) =
          (S.teAdhSlots te).map (fun a => S.aVert.getD a 0) :=
        List.map_congr_left fun a ha => (hSp.aPool_old a ((hV.adh_sll te hteS).1.bounds a ha).2).1
      rw [hslots, hmap_eq, hadh te hteS]
      have hvS := hV.te_valid te hteS
      let u' : S'.ActiveNode := ⟨S'.hNode.getD (2 * te) 0, lt_of_lt_of_le (hV'.te_valid te hte').1 hV'.nodeNext_le,
        (hV'.te_valid te hte').2.1⟩
      let v' : S'.ActiveNode := ⟨S'.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le (hV'.te_valid te hte').2.2.1 hV'.nodeNext_le,
        (hV'.te_valid te hte').2.2.2.1⟩
      have huv' : S'.activeTree.Adj u' v' := ⟨fun h => (hV'.te_valid te hte').2.2.2.2.1 (congrArg Subtype.val h), te, hte', Or.inl ⟨rfl, rfl⟩⟩
      have hπu : π u' = ⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le hvS.1 hV.nodeNext_le, hvS.2.1⟩ := Subtype.ext (by
        rw [hπ_val]; change (if S'.hNode.getD (2 * te) 0 = S.nodeNext then t else S'.hNode.getD (2 * te) 0) = _
        rw [hSp.hNode_old te hteS (2 * te) (by simp)]
        by_cases hc : S.hNode.getD (2 * te) 0 = t ∧ S.hTorsoE.getD (2 * te) 0 ∈ C
        · rw [ite_eq_left hc, ite_eq_left rfl]; exact hc.1.symm
        · rw [ite_eq_right hc, ite_eq_right (by have := hvS.1; wr_omega)])
      have hπv : π v' = ⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hvS.2.2.1 hV.nodeNext_le, hvS.2.2.2.1⟩ := Subtype.ext (by
        rw [hπ_val]; change (if S'.hNode.getD (2 * te + 1) 0 = S.nodeNext then t else S'.hNode.getD (2 * te + 1) 0) = _
        rw [hSp.hNode_old te hteS (2 * te + 1) (by simp)]
        by_cases hc : S.hNode.getD (2 * te + 1) 0 = t ∧ S.hTorsoE.getD (2 * te + 1) 0 ∈ C
        · rw [ite_eq_left hc, ite_eq_left rfl]; exact hc.1.symm
        · rw [ite_eq_right hc, ite_eq_right (by have := hvS.2.2.1; wr_omega)])
      have hneπ : π u' ≠ π v' := fun h => hvS.2.2.2.2.1 (congrArg Subtype.val (hπu.symm.trans (h.trans hπv)))
      simpa only [hπu, hπv] using hadh_old_eq u' v' huv' hneπ
  have hICO : SuperbranchDecomp.IsContractedOf hV.toSBD hV'.toSBD tCN' tN' tN π := by
    refine ⟨hSG.contracted.adj_uv,
      show 2 ≤ S'.activeTree.degree tCN' by have := hdeg_tCN'; wr_omega,
      show 2 ≤ S'.activeTree.degree tN' by have := hdeg_tN'; wr_omega,
      ht_deg, hπ_tC, hπ_tN, hπ_surj, hπ_inj, ?_, hleaf_eq, hadh_old_eq⟩
    intro x' y'
    constructor
    · intro hxy
      obtain ⟨a', b', ha', hb', hab', hne'⟩ := hSG.contracted.exists_lift_adj hxy
      rcases hπ_inj a' x' ha' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hπ_inj b' y' hb' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hab', fun hc => hne' (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hπ_tC.trans hπ_tN.symm; exact hπ_tN.trans hπ_tC.symm)⟩
      · exact Or.inr (Or.inr ⟨hπ_tN, Or.inl hab'.symm, hπ_tC ▸ hne'⟩)
      · exact Or.inr (Or.inr ⟨hπ_tC, Or.inr hab'.symm, hπ_tN ▸ hne'⟩)
      · exact Or.inr (Or.inl ⟨hπ_tN, Or.inl hab', (hπ_tC ▸ hne').symm⟩)
      · exact (hne' (hπ_tC.trans hπ_tC.symm)).elim
      · exact (hne' (hπ_tC.trans hπ_tN.symm)).elim
      · exact Or.inr (Or.inl ⟨hπ_tC, Or.inr hab', (hπ_tN ▸ hne').symm⟩)
      · exact (hne' (hπ_tN.trans hπ_tC.symm)).elim
      · exact (hne' (hπ_tN.trans hπ_tN.symm)).elim
    · rintro (⟨hxy', hnot⟩ | ⟨hx, h1 | h2, hne⟩ | ⟨hy, h1 | h2, hne⟩)
      · have hne : π x' ≠ π y' := fun heq => by
          rcases hπ_inj x' y' heq with rfl | h1 | h2
          · exact hxy'.ne rfl
          · exact hnot (Or.inl h1)
          · exact hnot (Or.inr h2)
        exact hSG.contracted.adj_of_ne hxy' hne
      · rw [hx, ← hπ_tC]; exact hSG.contracted.adj_of_ne h1 (by rw [hπ_tC]; exact hne.symm)
      · rw [hx, ← hπ_tN]; exact hSG.contracted.adj_of_ne h2 (by rw [hπ_tN]; exact hne.symm)
      · rw [hy, ← hπ_tC]; exact (hSG.contracted.adj_of_ne h1 (by rw [hπ_tC]; exact hne.symm)).symm
      · rw [hy, ← hπ_tN]; exact (hSG.contracted.adj_of_ne h2 (by rw [hπ_tN]; exact hne.symm)).symm
  have hISO : SuperbranchDecomp.IsSplitOf hV'.toSBD hV.toSBD tN C_nbrs tCN' tN' π := by
    have hCn_sub : C_nbrs ⊆ (hV.toSBD.torso tN).edges := hbd_bridge.1
    have hC_card : C_nbrs.card = C.length := by
      have h1 : C_nbrs.card = C.toFinset.card := hbd_bridge.2.1
      rw [h1, List.toFinset_card_of_nodup hSp.C_nd]
    refine ⟨ht_deg, hCn_sub, ?_, ?_, hICO, hSG.nbrs_tC, ?_, hadh_new_eq⟩
    · change 2 ≤ C_nbrs.card; rw [hC_card]; exact hSp.C_ge2
    · change 2 ≤ ((hV.toSBD.torso tN).edges \ C_nbrs).card
      have hsd : ((hV.toSBD.torso tN).edges \ C_nbrs).card = (hV.toSBD.torso tN).edges.card - C_nbrs.card :=
        Finset.card_sdiff_of_subset hCn_sub
      have hec : (hV.toSBD.torso tN).edges.card = S.nDeg.getD t 0 := by
        have hds : S.activeTree.degree tN = S.nDeg.getD t 0 := hdeg_S tN
        rw [← hds]
        change (S.activeTree.neighborFinset tN).card = S.activeTree.degree tN
        rw [SimpleGraph.degree]
      rw [hsd, hec, hC_card]; have := hSp.C_compl_ge2; wr_omega
    · intro s' hadj' hne'
      have hne_π : π tN' ≠ π s' := fun heq => by
        rcases hπ_inj tN' s' heq with rfl | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact hadj'.ne rfl
        · exact htCN'_ne_tN' h.symm
        · exact hne' rfl
      have hadj_ts : S.activeTree.Adj tN (π s') := by
        rw [← hπ_tN]; exact hSG.contracted.adj_of_ne hadj' hne_π
      exact HGraph.mem_compl.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr hadj_ts, hSG.nbrs_tR s' hadj' hne'⟩
  exact ⟨hV', tCN', tN', π, rfl, rfl, hπ_val, hVA', hISO⟩

end MinorDecomp
