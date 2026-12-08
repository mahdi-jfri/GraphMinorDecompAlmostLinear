module

public import MinorDecomp.Lean.SBDContract
import MinorDecomp.Wram.FastArithHook

/-!
# Contracting a tree edge (Korhonen, Lemma 8.1)

Korhonen, Lemma 8.1 (`lem:superbdcontractalgo`) contracts the tree edge `te = ab` of a stored
superbranch decomposition by absorbing the smaller torso into the larger one, in time
`O(min(‖torso(a)‖, ‖torso(b)‖) + 1)`. This file proves the step `sbdContractInto`
(`sbdContractInto_meets`), which runs the move loop of `SBDContract.lean` and then rebuilds the
node of the merged torso.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Pure post-loop theorem: given `ContractLoopInv` with empty `uSl = []` and updated `(root', nPar')`,
the assembled final state `S'` satisfies `IsContractedState S S' te u v` and `S'.ValidAdh G`. -/
private lemma contractLoop_finish {G : HGraph ℕ ℕ} {S : SBDState} {te u v hu hv : ℕ}
    {touched nEH hN hP hX hTE vG eH gM tc vSl mvd : List ℕ} {hg1 : HGState} {vN tL : ℕ}
    (hVA : S.ValidAdh G) (hte : S.isActiveTE te)
    (huv_h : (hu = 2 * te ∧ hv = 2 * te + 1) ∨ (hu = 2 * te + 1 ∧ hv = 2 * te))
    (hhu_n : S.hNode.getD hu 0 = u) (hhv_n : S.hNode.getD hv 0 = v)
    (hu_int : S.nIsLeaf.getD u 0 = 0) (hv_int : S.nIsLeaf.getD v 0 = 0)
    (hvNcap : S.vNext + S.nSize.getD u 0 ≤ S.hg.capV)
    (hinv : ContractLoopInv G S te u v hu hv touched nEH hN hP hX hTE vG eH gM tc hg1 [] vSl mvd vN tL)
    (root' : ℕ) (nPar' : List ℕ)
    (hroot' : root' = if S.root = u then v else S.root)
    (hnPar_len : nPar'.length = S.capN)
    (hnPar_v : nPar'.getD v 0 = if S.root = u then 0 else if S.nParEdge.getD v 0 = te then S.nParEdge.getD u 0 else S.nParEdge.getD v 0)
    (hnPar_oth : ∀ t, t ≠ u → t ≠ v → nPar'.getD t 0 = S.nParEdge.getD t 0) :
    let S' : SBDState :=
      { capN := S.capN, capTE := S.capTE, capA := S.capA, capVG := S.capVG
        nodeNext := S.nodeNext, teNext := S.teNext, adhNext := S.adhNext
        vNext := vN, root := root'
        nActive := S.nActive.set u 0, nIsLeaf := S.nIsLeaf, nLeafEdge := S.nLeafEdge
        nDeg := S.nDeg.set v (S.nDeg.getD v 0 + S.nDeg.getD u 0 - 2)
        nSize := S.nSize.set v (S.nSize.getD v 0 + S.nSize.getD u 0 - 2 * (1 + S.teAdhLen.getD te 0))
        nParEdge := nPar', nEdgeHead := nEH
        teActive := S.teActive.set te 0, teAdhHead := S.teAdhHead, teAdhLen := S.teAdhLen
        hNode := hN, hOpp := S.hOpp, hEdge := S.hEdge, hPrev := hP, hNext := hX, hTorsoE := hTE
        aVert := S.aVert, aNext := S.aNext, hg := hg1, vGlob := vG, eToH := eH
        gMark := List.replicate S.capVG 0 }
    IsContractedState S S' te u v ∧ S'.ValidAdh G := by
  intro S'
  have hV := hVA.1; have hteV := hV.te_valid te hte
  have hu_lt : u < S.nodeNext := by rcases huv_h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rw [← hhu_n]; rw [← hhu_n]] <;> [exact hteV.1; exact hteV.2.2.1]
  have hu_act : S.nActive.getD u 0 = 1 := by rcases huv_h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rw [← hhu_n]; rw [← hhu_n]] <;> [exact hteV.2.1; exact hteV.2.2.2.1]
  have hv_lt : v < S.nodeNext := by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [rw [← hhv_n]; rw [← hhv_n]] <;> [exact hteV.2.2.1; exact hteV.1]
  have hv_act : S.nActive.getD v 0 = 1 := by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [rw [← hhv_n]; rw [← hhv_n]] <;> [exact hteV.2.2.2.1; exact hteV.2.1]
  have huv_ne : u ≠ v := by rcases huv_h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [← hhu_n, ← hhv_n] <;> [exact hteV.2.2.2.2.1; exact hteV.2.2.2.2.1.symm]
  have hu_cap : u < S.capN := lt_of_lt_of_le hu_lt hV.nodeNext_le
  have hv_cap : v < S.capN := lt_of_lt_of_le hv_lt hV.nodeNext_le
  let vNd : S.ActiveNode := ⟨v, hv_cap, hv_act⟩
  have hv_deg2 : 2 ≤ S.activeTree.degree vNd := by
    by_contra h; have := (hV.leaf_flag vNd).1.mpr (by wr_omega); dsimp only [vNd] at this; wr_omega
  have hdll_u := hV.node_dll u hu_cap hu_act
  have hdll_v := hV.node_dll v hv_cap hv_act
  have hhu_e : S.hEdge.getD hu 0 = te := by rcases huv_h with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hteV.2.2.2.2.2.2.2.1; exact hteV.2.2.2.2.2.2.2.2
  have hhv_e : S.hEdge.getD hv 0 = te := by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hteV.2.2.2.2.2.2.2.2; exact hteV.2.2.2.2.2.2.2.1
  have hhv_in : hv ∈ S.nodeHalfEdges v := (hdll_v.2.2.1 hv).mpr
    ⟨⟨by rw [hhv_e]; exact hte, by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inr (by rw [hhv_e]); exact Or.inl (by rw [hhv_e])]⟩, hhv_n⟩
  have hheV := hV.arena_edge_of_half vNd hv_deg2 hv hhv_in
  have hvN_le : vN ≤ S.vNext + S.nSize.getD u 0 := by have := hinv.vN_hi; simp [remWork] at this; exact this
  have hmvd_eq : ∀ h, h ∈ mvd ↔ h ∈ (S.nodeHalfEdges u).erase hu := fun h =>
    ⟨hinv.moved_sub h, fun hm => by by_contra hnm; exact List.not_mem_nil ((hinv.uSlots_sub h).mpr ⟨hm, hnm⟩)⟩
  have hcapH_le : 2 * S.teNext ≤ 2 * S.capTE := by have := hV.teNext_le; wr_omega
  have hstruct' : S'.StructValid :=
    ⟨by simp [S', hV.len_nActive], hV.len_nIsLeaf, hV.len_nLeafEdge,
     by simp [S', hV.len_nDeg], by simp [S', hV.len_nSize], hnPar_len, hinv.len_nEH,
     by simp [S', hV.len_teActive], hV.len_teAdhHead, hV.len_teAdhLen,
     hinv.len_hN, hV.len_hOpp, hV.len_hEdge, hinv.len_hP, hinv.len_hX, hinv.len_hTE,
     hV.len_aVert, hV.len_aNext,
     by rw [hinv.len_vG, hinv.hg_capV], by rw [hinv.len_eH, hinv.hg_capE],
     by simp [S'], hV.nodeNext_le, hV.teNext_pos, hV.teNext_le,
     hV.adhNext_pos, hV.adhNext_le, by dsimp only [S']; rw [hinv.hg_capV]; wr_omega, hinv.hg_valid, rfl⟩
  have hte'_iff : ∀ te', S'.isActiveTE te' ↔ S.isActiveTE te' ∧ te' ≠ te := fun te' => by
    dsimp only [SBDState.isActiveTE, S']
    by_cases heq : te' = te
    · subst heq; rw [hg_getD_set_self (by have := hte.2.1; have := hV.teNext_le; rw [hV.len_teActive]; wr_omega)]; simp
    · rw [hg_getD_set_ne (Ne.symm heq)]; simp [heq]
  have hhN_te' : ∀ te', S'.isActiveTE te' → ∀ h ∈ [2 * te', 2 * te' + 1],
      S'.hNode.getD h 0 = if S.hNode.getD h 0 = u then v else S.hNode.getD h 0 := by
    intro te' hte' h hh
    have ⟨hteS, hne_te⟩ := (hte'_iff te').mp hte'
    dsimp only [S']
    by_cases hnu : S.hNode.getD h 0 = u
    · rw [ite_eq_left hnu]
      have hvS := hV.te_valid te' hteS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      have hh_in_u : h ∈ S.nodeHalfEdges u := by
        rcases hh with rfl | rfl
        · exact (hdll_u.2.2.1 _).mpr ⟨⟨by rw [hvS.2.2.2.2.2.2.2.1]; exact hteS, Or.inl (by rw [hvS.2.2.2.2.2.2.2.1])⟩, hnu⟩
        · exact (hdll_u.2.2.1 _).mpr ⟨⟨by rw [hvS.2.2.2.2.2.2.2.2]; exact hteS, Or.inr (by rw [hvS.2.2.2.2.2.2.2.2])⟩, hnu⟩
      have hh_ne_hu : h ≠ hu := fun heq => hne_te (by
        rw [← hhu_e, ← heq]; rcases hh with rfl | rfl; exact hvS.2.2.2.2.2.2.2.1.symm; exact hvS.2.2.2.2.2.2.2.2.symm)
      exact hinv.hN_moved h ((hmvd_eq h).mpr ((List.Nodup.mem_erase_iff hdll_u.1.nodup).mpr ⟨hh_ne_hu, hh_in_u⟩))
    · rw [ite_eq_right hnu]
      exact hinv.hN_other h (fun hm => hnu (((hdll_u.2.2.1 h).mp (List.mem_of_mem_erase (hinv.moved_sub h hm))).2))
  have hnodeHE_v : S'.nodeHalfEdges v = vSl :=
    (slotWalk_eq_of_validSLL hinv.v_dll.toValidSLL (by dsimp only [S']; exact hcapH_le)).symm
  have hnodeHE_oth : ∀ t < S.capN, S.nActive.getD t 0 = 1 → t ≠ u → t ≠ v →
      S'.nodeHalfEdges t = S.nodeHalfEdges t ∧
      ValidDLL (S'.nEdgeHead.getD t 0) S'.hPrev S'.hNext (2 * S'.teNext) (S'.nodeHalfEdges t) := by
    intro t ht ha htu htv
    have hdS := (hV.node_dll t ht ha).1
    have hdisj : ∀ x ∈ S.nodeHalfEdges t, x ∉ S.nodeHalfEdges u ∧ x ∉ S.nodeHalfEdges v := fun x hx =>
      ⟨fun hxu => htu ((((hV.node_dll t ht ha).2.2.1 x).mp hx).2.symm.trans ((hdll_u.2.2.1 x).mp hxu).2),
       fun hxv => htv ((((hV.node_dll t ht ha).2.2.1 x).mp hx).2.symm.trans ((hdll_v.2.2.1 x).mp hxv).2)⟩
    have hd' : ValidDLL (S'.nEdgeHead.getD t 0) S'.hPrev S'.hNext (2 * S'.teNext) (S.nodeHalfEdges t) := by
      dsimp only [S']; rw [hinv.other_nEH t htu htv]
      exact validDLL_congr hdS (fun x hx => (hinv.other_dll_ptr x (hdisj x hx).1 (hdisj x hx).2).1)
        (fun x hx => (hinv.other_dll_ptr x (hdisj x hx).1 (hdisj x hx).2).2)
    have heq : S'.nodeHalfEdges t = S.nodeHalfEdges t :=
      (slotWalk_eq_of_validSLL hd'.toValidSLL (by dsimp only [S']; exact hcapH_le)).symm
    exact ⟨heq, heq ▸ hd'⟩
  have hIC : IsContractedState S S' te u v := by
    refine ⟨hstruct', hte,
      by rcases huv_h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨hhu_n, hhv_n⟩; exact Or.inr ⟨hhv_n, hhu_n⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, hinv.vN_lo,
      by dsimp only [S']; exact hg_getD_set_self (by rw [hV.len_nActive]; exact hu_cap),
      fun t htu => by dsimp only [S']; exact hg_getD_set_ne htu.symm,
      fun _ _ => rfl, fun _ _ => rfl,
      by dsimp only [S']; exact hg_getD_set_self (by rw [hV.len_nDeg]; exact hv_cap),
      fun t _ htv => by dsimp only [S']; exact hg_getD_set_ne htv.symm,
      by dsimp only [S']; exact hg_getD_set_self (by rw [hV.len_nSize]; exact hv_cap),
      fun t _ htv => by dsimp only [S']; exact hg_getD_set_ne htv.symm,
      hroot', hnPar_v, hnPar_oth,
      by dsimp only [S']; exact hg_getD_set_self (by rw [hV.len_teActive]; have := hte.2.1; have := hV.teNext_le; wr_omega),
      fun te' hne => by dsimp only [S']; exact hg_getD_set_ne hne.symm,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl,
      hhN_te', hnodeHE_oth, ?_, ?_, ?_, ?_, hinv.vG_old, hinv.arena_verts_lt, ?_, ?_⟩
    · -- `dll_v`
      refine ⟨hnodeHE_v.symm ▸ hinv.v_dll, fun h => ?_⟩
      rw [hnodeHE_v, hinv.vSlots_mem]
      constructor
      · rintro (hm | hm)
        · have hm_er := hinv.moved_sub h hm
          have hne_hu := (List.Nodup.mem_erase_iff hdll_u.1.nodup).mp hm_er |>.1
          have ha := (hdll_u.2.2.1 h).mp (List.mem_of_mem_erase hm_er)
          have hne_te : S.hEdge.getD h 0 ≠ te := fun heq => hne_hu (by
            rcases ha.1.2 with h0 | h0 <;> rw [heq] at h0 <;> rcases huv_h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h0
            · exact (huv_ne (ha.2.symm.trans (by rw [h0]; exact hhv_n))).elim
            · exact (huv_ne (ha.2.symm.trans (by rw [h0]; exact hhv_n))).elim
            · exact h0)
          exact ⟨⟨(hte'_iff _).mpr ⟨ha.1.1, hne_te⟩, ha.1.2⟩, hinv.hN_moved h hm⟩
        · have hne_hv := (List.Nodup.mem_erase_iff hdll_v.1.nodup).mp hm |>.1
          have ha := (hdll_v.2.2.1 h).mp (List.mem_of_mem_erase hm)
          have hnm : h ∉ mvd := fun hm' => huv_ne (((hdll_u.2.2.1 h).mp (List.mem_of_mem_erase (hinv.moved_sub h hm'))).2.symm.trans ha.2)
          have hne_te : S.hEdge.getD h 0 ≠ te := fun heq => hne_hv (by
            rcases ha.1.2 with h0 | h0 <;> rw [heq] at h0 <;> rcases huv_h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (huv_ne (hhu_n.symm.trans (by rw [← h0]; exact ha.2))).elim
            · exact h0
            · exact h0
            · exact (huv_ne (hhu_n.symm.trans (by rw [← h0]; exact ha.2))).elim)
          exact ⟨⟨(hte'_iff _).mpr ⟨ha.1.1, hne_te⟩, ha.1.2⟩, by dsimp only [S']; rw [hinv.hN_other h hnm]; exact ha.2⟩
      · rintro ⟨⟨hte', hor⟩, hnv⟩
        have ⟨hteS, hne_te⟩ := (hte'_iff _).mp hte'
        have hin : h ∈ [2 * S'.hEdge.getD h 0, 2 * S'.hEdge.getD h 0 + 1] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hor
        have hn := hhN_te' _ hte' h hin; rw [hnv] at hn
        split_ifs at hn with hnu
        · left; exact (hmvd_eq h).mpr ((List.Nodup.mem_erase_iff hdll_u.1.nodup).mpr
            ⟨fun heq => hne_te (by rw [← hhu_e, ← heq]), (hdll_u.2.2.1 h).mpr ⟨⟨hteS, hor⟩, hnu⟩⟩)
        · right; exact (List.Nodup.mem_erase_iff hdll_v.1.nodup).mpr
            ⟨fun heq => hne_te (by rw [← hhv_e, ← heq]), (hdll_v.2.2.1 h).mpr ⟨⟨hteS, hor⟩, hn.symm⟩⟩
    · -- `arena_other_edges`
      intro t ht ha hl htu htv h hh
      have hnm : h ∉ mvd := fun hm => htu ((((hV.node_dll t ht ha).2.2.1 h).mp hh).2.symm.trans
        ((hdll_u.2.2.1 h).mp (List.mem_of_mem_erase (hinv.moved_sub h hm))).2)
      have h1 := hinv.arena_other_edges t ht ha hl htu htv h hh
      dsimp only [S']; rw [hinv.hTE_other h hnm]; exact ⟨rfl, h1.1, h1.2.1, h1.2.2⟩
    · -- `arena_v_edges`
      intro h hh; rw [hnodeHE_v] at hh; have h1 := hinv.arena_v_edges h hh; dsimp only [S']; exact ⟨h1.1, h1.2.1, h1.2.2⟩
    · -- `arena_cover`
      intro he hhe
      rcases hinv.arena_cover he hhe with ⟨hv1, hv2⟩ | ⟨hu1, _⟩ | ⟨t, ht, ha, hl, htu, htv, hx1, hx2⟩
      · exact ⟨v, hv_cap, by dsimp only [S']; rw [hg_getD_set_ne huv_ne]; exact hv_act, hv_int, hnodeHE_v.symm ▸ hv1, hv2⟩
      · exact (List.not_mem_nil hu1).elim
      · have hnm : S'.eToH.getD he 0 ∉ mvd := fun hm => htu ((((hV.node_dll t ht ha).2.2.1 _).mp hx1).2.symm.trans
          ((hdll_u.2.2.1 _).mp (List.mem_of_mem_erase (hinv.moved_sub _ hm))).2)
        exact ⟨t, ht, by dsimp only [S']; rw [hg_getD_set_ne htu.symm]; exact ha,
          hl, (hnodeHE_oth t ht ha htu htv).1.symm ▸ hx1, by dsimp only [S']; rw [hinv.hTE_other _ hnm]; exact hx2⟩
    · -- `arena_v_verts_disj`
      intro lv hlv
      obtain ⟨he, hhe, hlv'⟩ := HGraph.mem_edgeVerts.mp hlv
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
      obtain ⟨h, hh, rfl⟩ := hhe; rw [hnodeHE_v] at hh
      rcases hinv.arena_v_verts h hh lv hlv' with h1 | ⟨h1, _, _⟩; exact Or.inl h1; exact Or.inr h1
    · -- `arena_v_vGlob_inj`
      intro lv₁ h1 lv₂ h2 heq
      have hv_class : ∀ lv ∈ S'.torsoVertSet v,
          lv ∈ S.torsoVertSet v ∨ (S.vNext ≤ lv ∧ lv < vN ∧ gM.getD (vG.getD lv 0) 0 = lv + 1) := fun lv hlv => by
        obtain ⟨he, hhe, hlv'⟩ := HGraph.mem_edgeVerts.mp hlv
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
        obtain ⟨h, hh, rfl⟩ := hhe; rw [hnodeHE_v] at hh; exact hinv.arena_v_verts h hh lv hlv'
      have hv_lt_S : ∀ lv ∈ S.torsoVertSet v, lv < S.vNext := fun lv hlv => by
        obtain ⟨he, hhe, hlv'⟩ := HGraph.mem_edgeVerts.mp hlv
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
        obtain ⟨h, hh, rfl⟩ := hhe; exact (hV.arena_verts_lt _ (hV.arena_edge_of_half vNd hv_deg2 h hh).1 lv hlv').1
      have hgx_lt : vG.getD lv₁ 0 < S.capVG := by
        obtain ⟨he, hhe, hlv'⟩ := HGraph.mem_edgeVerts.mp h1
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
        obtain ⟨h, hh, rfl⟩ := hhe; rw [hnodeHE_v] at hh; exact (hinv.arena_verts_lt _ (hinv.arena_v_edges h hh).1 lv₁ hlv').2
      rcases hv_class lv₁ h1 with h1v | ⟨h1ge, _, h1gm⟩ <;> rcases hv_class lv₂ h2 with h2v | ⟨h2ge, _, h2gm⟩
      · dsimp only [S'] at heq
        rw [hinv.vG_old lv₁ (hv_lt_S lv₁ h1v), hinv.vG_old lv₂ (hv_lt_S lv₂ h2v)] at heq
        exact hV.arena_vGlob_inj vNd hv_deg2 lv₁ h1v lv₂ h2v heq
      · exfalso; dsimp only [S'] at heq
        have hinvG := hinv.gM_inv (vG.getD lv₂ 0) (heq ▸ hgx_lt) (h2gm.symm ▸ Nat.succ_pos lv₂)
        rw [h2gm, Nat.add_sub_cancel] at hinvG
        rcases hinvG.2.2 with hhv_m | ⟨_, hnot_v⟩
        · have := (hV.arena_verts_lt _ hheV.1 lv₂ hhv_m).1; wr_omega
        · exact hnot_v lv₁ h1v (by rw [← hinv.vG_old lv₁ (hv_lt_S lv₁ h1v), heq])
      · exfalso; dsimp only [S'] at heq
        have hinvG := hinv.gM_inv (vG.getD lv₁ 0) hgx_lt (h1gm.symm ▸ Nat.succ_pos lv₁)
        rw [h1gm, Nat.add_sub_cancel] at hinvG
        rcases hinvG.2.2 with hhv_m | ⟨_, hnot_v⟩
        · have := (hV.arena_verts_lt _ hheV.1 lv₁ hhv_m).1; wr_omega
        · exact hnot_v lv₂ h2v (by rw [← hinv.vG_old lv₂ (hv_lt_S lv₂ h2v), ← heq])
      · dsimp only [S'] at heq; rw [heq] at h1gm; wr_omega
  exact ⟨hIC, (isContractedState_valid hVA hIC hu_int hv_int).choose_spec.choose_spec.choose_spec.2.2.1⟩

set_option maxHeartbeats 800000 in
theorem sbdContractInto_meets {w : ℕ} {p : Program}
    {f markGlobP clearGlobP moveLoopP unlinkHalfP delEdgeP finalizeP : ℕ}
    (hp : p.procs[f]? = some (sbdContractInto markGlobP clearGlobP moveLoopP unlinkHalfP delEdgeP finalizeP))
    (hmk : Meets w p markGlobP ((sbdMarkEdgeGlobSpec w).withCost fun x _ =>
      80 * (x.2.1.toHGraph.inc x.2.2.2.2.2.1).card + 80))
    (hcl : Meets w p clearGlobP ((sbdClearGlobMarksSpec w).withCost fun x _ => 45 * x.2.2 + 30))
    (hml : Meets w p moveLoopP ((sbdContractMoveLoopSpec w).withCost fun I _ => 650 * remWork I.S I.uSl0 + 150))
    (hunl : Meets w p unlinkHalfP ((sbdUnlinkHalfSpec w).withCost fun _ _ => 120))
    (hdelE : Meets w p delEdgeP ((hgDelEdgeSpec w).withCost fun x _ =>
      180 * (x.2.1.toHGraph.inc x.2.2).card + 100))
    (hfin : Meets w p finalizeP ((sbdContractFinalizeSpec w).withCost fun _ _ => 120)) :
    Meets w p f ((sbdContractIntoSpec w).withCost fun x _ =>
      700 * x.2.2.1.nSize.getD x.2.2.2.2.1 0 + 1100) := by
  sep_enter ⟨G, L, S, te, u, v, hu, hv, touched⟩
    with hVA hte huv_h hhu_n hhv_n hu_int hv_int hvNcap heNcap hiNcap htcCap hvNW hnumW htotW hdegW hszW hsuW hAddrs htcP ho2P
  have hV := hVA.1; have hteV := hV.te_valid te hte
  have hu_lt : u < S.nodeNext := by rcases huv_h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rw [← hhu_n]; rw [← hhu_n]] <;> [exact hteV.1; exact hteV.2.2.1]
  have hu_act : S.nActive.getD u 0 = 1 := by rcases huv_h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rw [← hhu_n]; rw [← hhu_n]] <;> [exact hteV.2.1; exact hteV.2.2.2.1]
  have hv_lt : v < S.nodeNext := by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [rw [← hhv_n]; rw [← hhv_n]] <;> [exact hteV.2.2.1; exact hteV.1]
  have hv_act : S.nActive.getD v 0 = 1 := by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [rw [← hhv_n]; rw [← hhv_n]] <;> [exact hteV.2.2.2.1; exact hteV.2.1]
  have huv_ne : u ≠ v := by rcases huv_h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [← hhu_n, ← hhv_n] <;> [exact hteV.2.2.2.2.1; exact hteV.2.2.2.2.1.symm]
  have hu_cap : u < S.capN := lt_of_lt_of_le hu_lt hV.nodeNext_le
  have hv_cap : v < S.capN := lt_of_lt_of_le hv_lt hV.nodeNext_le
  let uN : S.ActiveNode := ⟨u, hu_cap, hu_act⟩
  let vN_node : S.ActiveNode := ⟨v, hv_cap, hv_act⟩
  have hu_deg2 : 2 ≤ S.activeTree.degree uN := by by_contra h; have := (hV.leaf_flag uN).1.mpr (by wr_omega); dsimp only [uN] at this; wr_omega
  have hv_deg2 : 2 ≤ S.activeTree.degree vN_node := by by_contra h; have := (hV.leaf_flag vN_node).1.mpr (by wr_omega); dsimp only [vN_node] at this; wr_omega
  have hhu_e : S.hEdge.getD hu 0 = te := by rcases huv_h with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hteV.2.2.2.2.2.2.2.1; exact hteV.2.2.2.2.2.2.2.2
  have hhv_e : S.hEdge.getD hv 0 = te := by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hteV.2.2.2.2.2.2.2.2; exact hteV.2.2.2.2.2.2.2.1
  have hdll_u := hV.node_dll u hu_cap hu_act
  have hdll_v := hV.node_dll v hv_cap hv_act
  have hhu_in : hu ∈ S.nodeHalfEdges u := (hdll_u.2.2.1 hu).mpr
    ⟨⟨by rw [hhu_e]; exact hte, by rcases huv_h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl (by rw [hhu_e]); exact Or.inr (by rw [hhu_e])]⟩, hhu_n⟩
  have hhv_in : hv ∈ S.nodeHalfEdges v := (hdll_v.2.2.1 hv).mpr
    ⟨⟨by rw [hhv_e]; exact hte, by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inr (by rw [hhv_e]); exact Or.inl (by rw [hhv_e])]⟩, hhv_n⟩
  have hhu_not_v : hu ∉ S.nodeHalfEdges v := fun hm => huv_ne (hhu_n.symm.trans ((hdll_v.2.2.1 hu).mp hm).2)
  have hhv_not_u : hv ∉ S.nodeHalfEdges u := fun hm => huv_ne (((hdll_u.2.2.1 hv).mp hm).2.symm.trans hhv_n)
  have hhu_ltH : hu < 2 * S.capTE := by have := hte.2.1; have := hV.teNext_le; rcases huv_h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> wr_omega
  have hhv_ltH : hv < 2 * S.capTE := by have := hte.2.1; have := hV.teNext_le; rcases huv_h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> wr_omega
  have hheU := hV.arena_edge_of_half uN hu_deg2 hu hhu_in
  have hheV := hV.arena_edge_of_half vN_node hv_deg2 hv hhv_in
  have hheUV_ne : S.hTorsoE.getD hu 0 ≠ S.hTorsoE.getD hv 0 := fun heq => by
    have h1 := hheU.2.1; rw [heq, hheV.2.1] at h1; rcases huv_h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> wr_omega
  have hcard_heU : (S.hg.toHGraph.inc (S.hTorsoE.getD hu 0)).card = S.teAdhLen.getD te 0 := by
    rw [SBDState.arena_inc_card_eq_adhLen hV hu_deg2 hhu_in, hhu_e]
  have hcard_heV : (S.hg.toHGraph.inc (S.hTorsoE.getD hv 0)).card = S.teAdhLen.getD te 0 := by
    rw [SBDState.arena_inc_card_eq_adhLen hV hv_deg2 hhv_in, hhv_e]
  have hrem_init : remWork S ((S.nodeHalfEdges u).erase hu) + (1 + S.teAdhLen.getD te 0) = S.nSize.getD u 0 := by
    have hszu := hV.node_size_eq uN hu_deg2; dsimp only [uN] at hszu
    have hnd := hdll_u.1.nodup
    have hsum_er : remWork S ((S.nodeHalfEdges u).erase hu) + (1 + (S.hg.toHGraph.inc (S.hTorsoE.getD hu 0)).card) =
        remWork S (S.nodeHalfEdges u) := by
      unfold remWork; rw [← List.sum_toFinset _ (hnd.erase hu), ← List.sum_toFinset _ hnd]
      have htf : ((S.nodeHalfEdges u).erase hu).toFinset = (S.nodeHalfEdges u).toFinset.erase hu := by
        ext x; simp only [List.mem_toFinset, Finset.mem_erase, hnd.mem_erase_iff]
      rw [htf, add_comm]
      exact Finset.add_sum_erase (S.nodeHalfEdges u).toFinset
        (fun h => 1 + (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).card) (List.mem_toFinset.mpr hhu_in)
    have hsum_full : remWork S (S.nodeHalfEdges u) = S.nSize.getD u 0 := by
      rw [hszu, ← hdll_u.2.1]; unfold remWork
      have hcongr : (S.nodeHalfEdges u).map (fun h => 1 + (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).card) =
          (S.nodeHalfEdges u).map (fun h => 1 + S.teAdhLen.getD (S.hEdge.getD h 0) 0) :=
        List.map_congr_left fun h hh => by rw [SBDState.arena_inc_card_eq_adhLen hV hu_deg2 hh]
      rw [hcongr]; clear hcongr hsum_er hszu
      induction (S.nodeHalfEdges u) with
      | nil => simp
      | cons x xs ih => simp [List.map_cons, List.sum_cons]; wr_omega
    wr_omega
  have hlen_nA := hV.len_nActive; have hlen_nD := hV.len_nDeg; have hlen_nS := hV.len_nSize
  have hlen_nP := hV.len_nParEdge; have hlen_nEH := hV.len_nEdgeHead
  have hlen_teA := hV.len_teActive; have hlen_teL := hV.len_teAdhLen
  have hlen_hN := hV.len_hNode; have hlen_hP := hV.len_hPrev; have hlen_hX := hV.len_hNext
  have hlen_hTE := hV.len_hTorsoE; have hlen_vG := hV.len_vGlob; have hlen_eH := hV.len_eToH; have hlen_gM := hV.len_gMark
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (sbdArenaAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root)
  -- 15 descriptor reads + repack descriptor immediately!
  have hD23 := hAddrs.descP
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  clear hD23
  -- Read `vNext`, `heU`, `heV` (then immediately repack `hdr`!)
  have hH5 := hAddrs.hdrP; have hTE_a := hAddrs.hTorsoEP
  sep_step
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root).symm
  have hheU_g : S.hTorsoE[hu]'(by wr_omega) = S.hTorsoE.getD hu 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  have hheV_g : S.hTorsoE[hv]'(by wr_omega) = S.hTorsoE.getD hv 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  sep_step; rw [hheU_g] at hheU_1; subst hheU_1
  sep_step; rw [hheV_g] at hheV_1; subst hheV_1
  clear hH5 hTE_a hheU_g hheV_g
  -- `tLen := markGlobP(...)`
  have hmk_vgB : ∀ lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0), S.vGlob.getD lv 0 < S.gMark.length :=
    fun lv hlv => by rw [hlen_gM]; exact (hV.arena_verts_lt _ hheV.1 lv hlv).2
  have hmk_vgInj : ∀ lv₁ ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0),
      ∀ lv₂ ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0), S.vGlob.getD lv₁ 0 = S.vGlob.getD lv₂ 0 → lv₁ = lv₂ := fun lv₁ h1 lv₂ h2 =>
    hV.arena_vGlob_inj vN_node hv_deg2 lv₁ (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨hv, hhv_in, rfl⟩), h1⟩)
      lv₂ (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨hv, hhv_in, rfl⟩), h2⟩)
  have hmk_lvW : ∀ lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0), lv + 1 < 2 ^ w := fun lv hlv => by
    have := (hV.arena_verts_lt _ hheV.1 lv hlv).1; wr_omega
  have hmk1 := hAddrs.hgDescP; have hmk2 := hAddrs.hgEIncHeadP; have hmk3 := hAddrs.hgIncVP
  have hmk4 := hAddrs.hgEiNextP; have hmk5 := hAddrs.vGlobP; have hmk6 := hAddrs.gMarkP
  have hhg_V := hV.hg_valid
  have hheU_in : S.hTorsoE.getD hu 0 ∈ S.hg.toHGraph.edges := hheU.1
  have hheV_in : S.hTorsoE.getD hv 0 ∈ S.hg.toHGraph.edges := hheV.1
  sep_step from (L.hgL, S.hg, S.vGlob, S.gMark, touched, S.hTorsoE.getD hv 0, 0)
  clear hmk_vgB hmk_vgInj hmk_lvW hmk1 hmk2 hmk3 hmk4 hmk5 hmk6
  -- Unlink `hu` and `hv`
  have hcapH_le : 2 * S.teNext ≤ 2 * S.capTE := by have := hV.teNext_le; wr_omega
  have huA1 := hAddrs.nEdgeHeadP; have huA2 := hAddrs.hNodeP; have huA3 := hAddrs.hPrevP; have huA4 := hAddrs.hNextP
  have hdll_u0 : ValidDLL (S.nEdgeHead.getD (S.hNode.getD hu 0) 0) S.hPrev S.hNext (2 * S.teNext) (S.nodeHalfEdges u) := by
    rw [hhu_n]; exact hdll_u.1
  sep_step from (S.nEdgeHead, S.hNode, S.hPrev, S.hNext, 2 * S.teNext, hu, S.nodeHalfEdges u)
  have hdll_v1 : ValidDLL (nEdgeHead'.getD v 0) hPrev' hNext' (2 * S.teNext) (S.nodeHalfEdges v) := by
    rw [‹∀ t' ≠ S.hNode.getD hu 0, nEdgeHead'.getD t' 0 = S.nEdgeHead.getD t' 0› v (by rw [hhu_n]; exact huv_ne.symm)]
    have hdisj_uv : ∀ x ∈ S.nodeHalfEdges v, x ∉ S.nodeHalfEdges u := fun x hx hxu =>
      huv_ne (((hdll_u.2.2.1 x).mp hxu).2.symm.trans ((hdll_v.2.2.1 x).mp hx).2)
    have hfr := ‹∀ x ∉ S.nodeHalfEdges u, hPrev'.getD x 0 = S.hPrev.getD x 0 ∧ hNext'.getD x 0 = S.hNext.getD x 0›
    exact validDLL_congr hdll_v.1 (fun x hx => (hfr x (hdisj_uv x hx)).1) (fun x hx => (hfr x (hdisj_uv x hx)).2)
  have hdll_v1' : ValidDLL (nEdgeHead'.getD (S.hNode.getD hv 0) 0) hPrev' hNext' (2 * S.teNext) (S.nodeHalfEdges v) := by
    rw [hhv_n]; exact hdll_v1
  sep_step from (nEdgeHead', S.hNode, hPrev', hNext', 2 * S.teNext, hv, S.nodeHalfEdges v)
  clear huA1 huA2 huA3 huA4 hdll_u0 hdll_v1'
  have hdll_u2 : ValidDLL (nEdgeHead'_1.getD u 0) hPrev'_1 hNext'_1 (2 * S.teNext) ((S.nodeHalfEdges u).erase hu) := by
    rw [‹∀ t' ≠ S.hNode.getD hv 0, nEdgeHead'_1.getD t' 0 = nEdgeHead'.getD t' 0› u (by rw [hhv_n]; exact huv_ne)]
    have hdisj_er : ∀ x ∈ (S.nodeHalfEdges u).erase hu, x ∉ S.nodeHalfEdges v := fun x hx hxv =>
      huv_ne (((hdll_u.2.2.1 x).mp (List.mem_of_mem_erase hx)).2.symm.trans ((hdll_v.2.2.1 x).mp hxv).2)
    have hu1 := ‹ValidDLL (nEdgeHead'.getD (S.hNode.getD hu 0) 0) hPrev' hNext' (2 * S.teNext) ((S.nodeHalfEdges u).erase hu)›
    rw [hhu_n] at hu1
    have hfr := ‹∀ x ∉ S.nodeHalfEdges v, hPrev'_1.getD x 0 = hPrev'.getD x 0 ∧ hNext'_1.getD x 0 = hNext'.getD x 0›
    exact validDLL_congr hu1 (fun x hx => (hfr x (hdisj_er x hx)).1) (fun x hx => (hfr x (hdisj_er x hx)).2)
  -- Delete `heU` and `heV` (generalizing both `delEdge`s immediately!)
  have hdA1 := hAddrs.hgDescP; have hdA2 := hAddrs.hgHdrP; have hdA3 := hAddrs.hgVDegP
  have hdA4 := hAddrs.hgVIncHeadP; have hdA5 := hAddrs.hgEActiveP; have hdA6 := hAddrs.hgESizeP
  have hdA7 := hAddrs.hgEIncHeadP; have hdA8 := hAddrs.hgIncVP; have hdA9 := hAddrs.hgViPrevP
  have hdA10 := hAddrs.hgViNextP; have hdA11 := hAddrs.hgEiNextP
  sep_step from (L.hgL, S.hg, S.hTorsoE.getD hu 0)
  have hfDelU := hg_delEdge_fields hhg_V hheU.1
  have hhg0a_V : (S.hg.delEdge (S.hTorsoE.getD hu 0)).Valid := by assumption
  have hhg0a_edges : (S.hg.delEdge (S.hTorsoE.getD hu 0)).toHGraph.edges = S.hg.toHGraph.edges.erase (S.hTorsoE.getD hu 0) := by assumption
  have hhg0a_inc : ∀ e' ≠ S.hTorsoE.getD hu 0, (S.hg.delEdge (S.hTorsoE.getD hu 0)).toHGraph.inc e' = S.hg.toHGraph.inc e' := by assumption
  generalize S.hg.delEdge (S.hTorsoE.getD hu 0) = hg0a at *
  have hheV_in1 : S.hTorsoE.getD hv 0 ∈ hg0a.toHGraph.edges := by rw [hhg0a_edges]; exact Finset.mem_erase.mpr ⟨hheUV_ne.symm, hheV.1⟩
  have hheV_inc1 : hg0a.toHGraph.inc (S.hTorsoE.getD hv 0) = S.hg.toHGraph.inc (S.hTorsoE.getD hv 0) := hhg0a_inc _ hheUV_ne.symm
  have hcard_heV1 : (hg0a.toHGraph.inc (S.hTorsoE.getD hv 0)).card = S.teAdhLen.getD te 0 := by rw [hheV_inc1, hcard_heV]
  have hdA3' : L.hgL.vDegP + hg0a.capV < 2 ^ w := hfDelU.1.symm ▸ hdA3
  have hdA4' : L.hgL.vIncHeadP + hg0a.capV < 2 ^ w := hfDelU.1.symm ▸ hdA4
  have hdA5' : L.hgL.eActiveP + hg0a.capE < 2 ^ w := hfDelU.2.1.symm ▸ hdA5
  have hdA6' : L.hgL.eSizeP + hg0a.capE < 2 ^ w := hfDelU.2.1.symm ▸ hdA6
  have hdA7' : L.hgL.eIncHeadP + hg0a.capE < 2 ^ w := hfDelU.2.1.symm ▸ hdA7
  have hdA8' : L.hgL.incVP + hg0a.capI < 2 ^ w := hfDelU.2.2.1.symm ▸ hdA8
  have hdA9' : L.hgL.viPrevP + hg0a.capI < 2 ^ w := hfDelU.2.2.1.symm ▸ hdA9
  have hdA10' : L.hgL.viNextP + hg0a.capI < 2 ^ w := hfDelU.2.2.1.symm ▸ hdA10
  have hdA11' : L.hgL.eiNextP + hg0a.capI < 2 ^ w := hfDelU.2.2.1.symm ▸ hdA11
  sep_step from (L.hgL, hg0a, S.hTorsoE.getD hv 0)
  clear hdA1 hdA2 hdA3 hdA4 hdA5 hdA6 hdA7 hdA8 hdA9 hdA10 hdA11
    hdA3' hdA4' hdA5' hdA6' hdA7' hdA8' hdA9' hdA10' hdA11'
  have hfDelV := hg_delEdge_fields hhg0a_V hheV_in1
  have hhg0_V : (hg0a.delEdge (S.hTorsoE.getD hv 0)).Valid := by assumption
  have hhg0_edges0 : (hg0a.delEdge (S.hTorsoE.getD hv 0)).toHGraph.edges = hg0a.toHGraph.edges.erase (S.hTorsoE.getD hv 0) := by assumption
  have hhg0_inc0 : ∀ e' ≠ S.hTorsoE.getD hv 0, (hg0a.delEdge (S.hTorsoE.getD hv 0)).toHGraph.inc e' = hg0a.toHGraph.inc e' := by assumption
  generalize hg0a.delEdge (S.hTorsoE.getD hv 0) = hg0 at *
  -- Establish initial `ContractLoopInv` for `moveLoopP`!
  have hInv0 : ContractLoopInv G S te u v hu hv touched nEdgeHead'_1 S.hNode hPrev'_1 hNext'_1 S.hTorsoE S.vGlob S.eToH gMark' touched'
      hg0 ((S.nodeHalfEdges u).erase hu) ((S.nodeHalfEdges v).erase hv) [] S.vNext (0 + (S.hg.toHGraph.inc (S.hTorsoE.getD hv 0)).card) := by
    have hnum_ge2 : 2 ≤ S.hg.numEdges := by
      rw [hhg_V.numEdges_eq]
      have hsub : ({S.hTorsoE.getD hu 0, S.hTorsoE.getD hv 0} : Finset ℕ) ⊆ S.hg.toHGraph.edges := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact hheU.1; exact hheV.1
      have hc := Finset.card_le_card hsub; rw [Finset.card_pair hheUV_ne] at hc; exact hc
    have hhg0_edges : hg0.toHGraph.edges = (S.hg.toHGraph.edges.erase (S.hTorsoE.getD hu 0)).erase (S.hTorsoE.getD hv 0) := by
      rw [hhg0_edges0, hhg0a_edges]
    have hhg0_inc : ∀ e', e' ≠ S.hTorsoE.getD hu 0 → e' ≠ S.hTorsoE.getD hv 0 → hg0.toHGraph.inc e' = S.hg.toHGraph.inc e' := fun e' h1 h2 => by
      rw [hhg0_inc0 e' h2, hhg0a_inc e' h1]
    have hv_dll0 : ValidDLL (nEdgeHead'_1.getD v 0) hPrev'_1 hNext'_1 (2 * S.teNext) ((S.nodeHalfEdges v).erase hv) := by
      have h0 := ‹ValidDLL (nEdgeHead'_1.getD (S.hNode.getD hv 0) 0) hPrev'_1 hNext'_1 (2 * S.teNext) ((S.nodeHalfEdges v).erase hv)›; rwa [hhv_n] at h0
    refine ⟨by wr_omega, hlen_hN, by wr_omega, by wr_omega, hlen_hTE, hlen_vG, hlen_eH, by wr_omega, by wr_omega,
      hhg0_V, by wr_omega, by wr_omega, by wr_omega,
      by rw [hfDelV.2.2.2.1, hfDelU.2.2.2.1]; simp,
      by rw [hfDelV.2.2.2.2.1, hfDelU.2.2.2.2.1]; wr_omega,
      by rw [hfDelV.2.2.2.2.2.1, hfDelU.2.2.2.2.2.1]; wr_omega,
      le_trans hfDelV.2.2.2.2.2.2.2.1 hfDelU.2.2.2.2.2.2.2.1,
      fun lv hlv => by simp only [List.length_nil, Nat.add_zero]; exact le_trans (hfDelV.2.2.2.2.2.2.2.2 lv (by wr_omega)) (hfDelU.2.2.2.2.2.2.2.2 lv hlv),
      le_refl _, by wr_omega, by rw [hcard_heV]; wr_omega,
      hdll_u2, hv_dll0,
      fun t htu htv => by
        rw [‹∀ t' ≠ S.hNode.getD hv 0, nEdgeHead'_1.getD t' 0 = nEdgeHead'.getD t' 0› t (by rw [hhv_n]; exact htv),
            ‹∀ t' ≠ S.hNode.getD hu 0, nEdgeHead'.getD t' 0 = S.nEdgeHead.getD t' 0› t (by rw [hhu_n]; exact htu)],
      fun x hxu hxv => by
        have h1 := ‹∀ x ∉ S.nodeHalfEdges v, hPrev'_1.getD x 0 = hPrev'.getD x 0 ∧ hNext'_1.getD x 0 = hNext'.getD x 0› x hxv
        have h2 := ‹∀ x ∉ S.nodeHalfEdges u, hPrev'.getD x 0 = S.hPrev.getD x 0 ∧ hNext'.getD x 0 = S.hNext.getD x 0› x hxu
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩,
      fun h => by simp, fun _ h => (List.not_mem_nil h).elim, List.nodup_nil,
      by rw [List.length_erase_of_mem hhu_in, List.length_nil, hdll_u.2.1]
         have : 1 ≤ S.nDeg.getD u 0 := by rw [← hdll_u.2.1]; exact Nat.succ_le_of_lt (List.length_pos_of_mem hhu_in)
         wr_omega,
      fun h => by simp, fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl, fun _ _ => rfl,
      ?_, ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h hh
      have hne_hu := (List.Nodup.mem_erase_iff hdll_u.1.nodup).mp hh |>.1
      have hh_u := List.mem_of_mem_erase hh
      have h1 := hV.arena_edge_of_half uN hu_deg2 h hh_u
      have hneU : S.hTorsoE.getD h 0 ≠ S.hTorsoE.getD hu 0 := fun heq => hne_hu (by have ha := h1.2.1; rw [heq, hheU.2.1] at ha; exact ha.symm)
      have hneV : S.hTorsoE.getD h 0 ≠ S.hTorsoE.getD hv 0 := fun heq => hhv_not_u (by have ha := h1.2.1; rw [heq, hheV.2.1] at ha; exact ha ▸ hh_u)
      exact ⟨by rw [hhg0_edges, Finset.mem_erase, Finset.mem_erase]; exact ⟨hneV, hneU, h1.1⟩, h1.2.1, hhg0_inc _ hneU hneV⟩
    · intro t ht ha hl htu htv h hh
      let tN : S.ActiveNode := ⟨t, ht, ha⟩
      have htdeg : 2 ≤ S.activeTree.degree tN := by by_contra hlt; have := (hV.leaf_flag tN).1.mpr (by wr_omega); dsimp only [tN] at this; wr_omega
      have h1 := hV.arena_edge_of_half tN htdeg h hh
      have hneU : S.hTorsoE.getD h 0 ≠ S.hTorsoE.getD hu 0 := fun heq => htu (by have ha1 := h1.2.1; rw [heq, hheU.2.1] at ha1; exact ((((hV.node_dll t ht ha).2.2.1 h).mp hh).2.symm.trans (ha1 ▸ hhu_n)))
      have hneV : S.hTorsoE.getD h 0 ≠ S.hTorsoE.getD hv 0 := fun heq => htv (by have ha1 := h1.2.1; rw [heq, hheV.2.1] at ha1; exact ((((hV.node_dll t ht ha).2.2.1 h).mp hh).2.symm.trans (ha1 ▸ hhv_n)))
      exact ⟨by rw [hhg0_edges, Finset.mem_erase, Finset.mem_erase]; exact ⟨hneV, hneU, h1.1⟩, h1.2.1, hhg0_inc _ hneU hneV⟩
    · intro h hh
      have hne_hv := (List.Nodup.mem_erase_iff hdll_v.1.nodup).mp hh |>.1
      have hh_v := List.mem_of_mem_erase hh
      have h1 := hV.arena_edge_of_half vN_node hv_deg2 h hh_v
      have hneU : S.hTorsoE.getD h 0 ≠ S.hTorsoE.getD hu 0 := fun heq => hhu_not_v (by have ha := h1.2.1; rw [heq, hheU.2.1] at ha; exact ha ▸ hh_v)
      have hneV : S.hTorsoE.getD h 0 ≠ S.hTorsoE.getD hv 0 := fun heq => hne_hv (by have ha := h1.2.1; rw [heq, hheV.2.1] at ha; exact ha.symm)
      exact ⟨by rw [hhg0_edges, Finset.mem_erase, Finset.mem_erase]; exact ⟨hneV, hneU, h1.1⟩, h1.2.1, by rw [hhg0_inc _ hneU hneV]; exact h1.2.2⟩
    · intro he hhe
      rw [hhg0_edges, Finset.mem_erase, Finset.mem_erase] at hhe
      obtain ⟨hneV, hneU, hheS⟩ := hhe
      obtain ⟨x, hxdeg, hmem, hteq⟩ := hV.arena_edges_cover he hheS
      by_cases hxv : x.1 = v
      · left; rw [hxv] at hmem; exact ⟨(List.Nodup.mem_erase_iff hdll_v.1.nodup).mpr ⟨fun h => hneV (by rw [← hteq, h]), hmem⟩, hteq⟩
      · by_cases hxu : x.1 = u
        · right; left; rw [hxu] at hmem; exact ⟨(List.Nodup.mem_erase_iff hdll_u.1.nodup).mpr ⟨fun h => hneU (by rw [← hteq, h]), hmem⟩, hteq⟩
        · right; right
          have hxl0 : S.nIsLeaf.getD x.1 0 = 0 := by rcases (hV.leaf_flag x).2 with h0 | h1; exact h0; have := (hV.leaf_flag x).1.mp h1; wr_omega
          exact ⟨x.1, x.2.1, x.2.2, hxl0, hxu, hxv, hmem, hteq⟩
    · intro he hhe lv hlv
      rw [hhg0_edges, Finset.mem_erase, Finset.mem_erase] at hhe
      rw [hhg0_inc he hhe.2.1 hhe.1] at hlv; exact hV.arena_verts_lt he hhe.2.2 lv hlv
    · intro h hh lv hlv
      have hne_hv := (List.Nodup.mem_erase_iff hdll_v.1.nodup).mp hh |>.1
      have hh_v := List.mem_of_mem_erase hh
      have h1 := hV.arena_edge_of_half vN_node hv_deg2 h hh_v
      have hneU : S.hTorsoE.getD h 0 ≠ S.hTorsoE.getD hu 0 := fun heq => hhu_not_v (by have ha := h1.2.1; rw [heq, hheU.2.1] at ha; exact ha ▸ hh_v)
      have hneV : S.hTorsoE.getD h 0 ≠ S.hTorsoE.getD hv 0 := fun heq => hne_hv (by have ha := h1.2.1; rw [heq, hheV.2.1] at ha; exact ha.symm)
      rw [hhg0_inc _ hneU hneV] at hlv
      exact Or.inl (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh_v, rfl⟩), hlv⟩)
    · exact ‹∀ lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0), gMark'.getD (S.vGlob.getD lv 0) 0 = lv + 1›
    · intro gx hgx hpos
      have hnot_all : ¬ (∀ lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0), S.vGlob.getD lv 0 ≠ gx) := by
        intro hall
        have h0 := ‹∀ gx, (∀ lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0), S.vGlob.getD lv 0 ≠ gx) → _› gx hall
        have hz : S.gMark.getD gx 0 = 0 := by rw [hV.gMark_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hgx]; rfl
        rw [hz] at h0; wr_omega
      push Not at hnot_all
      obtain ⟨lv, hlv_in, hlv_gx⟩ := hnot_all
      have hmk1 := ‹∀ lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0), gMark'.getD (S.vGlob.getD lv 0) 0 = lv + 1› lv hlv_in
      rw [hlv_gx] at hmk1; rw [hmk1, Nat.add_sub_cancel]
      exact ⟨(hV.arena_verts_lt _ hheV.1 lv hlv_in).1, hlv_gx, Or.inl hlv_in⟩
    · intro i hi
      have h1 := ‹∀ i, 0 ≤ i → i < 0 + (S.hg.toHGraph.inc (S.hTorsoE.getD hv 0)).card → _› i (Nat.zero_le _) hi
      rw [hlen_gM] at h1; exact h1.1
    · intro gx hgx hne
      have hnot_all : ¬ (∀ lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0), S.vGlob.getD lv 0 ≠ gx) := by
        intro hall
        have h0 := ‹∀ gx, (∀ lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0), S.vGlob.getD lv 0 ≠ gx) → _› gx hall
        have hz : S.gMark.getD gx 0 = 0 := by rw [hV.gMark_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hgx]; rfl
        rw [hz] at h0; exact hne h0
      push Not at hnot_all
      obtain ⟨lv, hlv_in, hlv_gx⟩ := hnot_all
      obtain ⟨i, _, hi2, hi3⟩ := ‹∀ lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0), ∃ i, _› lv hlv_in
      exact ⟨i, hi2, hi3.trans hlv_gx⟩
  -- Call `moveLoopP` directly with `CMLIn.mk` (NO `let I_ml` so projections reduce in O(1)!)
  sep_step from (CMLIn.mk G L S te u v hu hv touched nEdgeHead'_1 S.hNode hPrev'_1 hNext'_1 S.hTorsoE S.vGlob S.eToH
     gMark' touched' hg0 ((S.nodeHalfEdges u).erase hu) ((S.nodeHalfEdges v).erase hv) []
     S.vNext (0 + (S.hg.toHGraph.inc (S.hTorsoE.getD hv 0)).card))
  have hinv : ContractLoopInv G S te u v hu hv touched nEH' hN' hP' hX' hTE' vG' eH' gM' tc' hg' [] vSl' mvd' vN' tL' := by assumption
  clear hInv0 hfDelU hfDelV hhg0a_V hhg0a_edges hhg0a_inc hhg0_V hhg0_edges0 hhg0_inc0 hdll_v1 hdll_u2
  -- Read `vNext := mem[out2P]`, `tLen := mem[out2P + 1]`, clear `gMark`
  sep_step; sep_step
  have hlen_gM1 := hinv.len_gM; have hlen_tc1 := hinv.len_tc
  have htL_le : tL' ≤ S.nSize.getD u 0 := by have := hinv.tL_hi; simp [remWork] at this; exact this
  have hvN_le : vN' ≤ S.vNext + S.nSize.getD u 0 := by have := hinv.vN_hi; simp [remWork] at this; exact this
  have hincN_le : hg'.incNext ≤ S.hg.incNext + S.nSize.getD u 0 := by have := hinv.hg_incNext; simp [remWork] at this; exact this
  have hmvd_len : mvd'.length + 1 = S.nDeg.getD u 0 := by have := hinv.uSlots_len; simp at this; exact this
  have hcl_gM : L.gMarkP + gM'.length < 2 ^ w := hlen_gM1 ▸ hAddrs.gMarkP
  have hcl_tc : tcP + tc'.length < 2 ^ w := hlen_tc1 ▸ htcP
  have hcl_b : ∀ i < tL', tc'.getD i 0 < gM'.length := fun i hi => hlen_gM1.symm ▸ hinv.tc_b i hi
  have hcl_nz : ∀ gx < gM'.length, gM'.getD gx 0 ≠ 0 → ∃ i < tL', tc'.getD i 0 = gx := fun gx hgx => hinv.tc_nz gx (hlen_gM1 ▸ hgx)
  sep_step from (gM', tc', tL')
  clear hcl_gM hcl_tc hcl_b hcl_nz
  -- Call `finalizeP`!
  have hfi1 := hAddrs.hdrP; have hfi2 := hAddrs.nParEdgeP; have hfi3 := hAddrs.nActiveP
  have hfi4 := hAddrs.teActiveP; have hfi5 := hAddrs.nDegP; have hfi6 := hAddrs.nSizeP; have hfi7 := hAddrs.teAdhLenP
  have hte_cap : te < S.capTE := lt_of_lt_of_le hte.2.1 hV.teNext_le
  have hdu_le_su : S.nDeg.getD u 0 ≤ S.nSize.getD u 0 := by
    have h := hV.node_size_eq uN hu_deg2; dsimp only [uN] at h; rw [h]; exact Nat.le_add_right _ _
  have hdv_le_sv : S.nDeg.getD v 0 ≤ S.nSize.getD v 0 := by
    have h := hV.node_size_eq vN_node hv_deg2; dsimp only [vN_node] at h; rw [h]; exact Nat.le_add_right _ _
  have hdu_pos : 1 ≤ S.nDeg.getD u 0 := by rw [← hdll_u.2.1]; exact Nat.succ_le_of_lt (List.length_pos_of_mem hhu_in)
  have hdv_pos : 1 ≤ S.nDeg.getD v 0 := by rw [← hdll_v.2.1]; exact Nat.succ_le_of_lt (List.length_pos_of_mem hhv_in)
  have h2al_le : 2 * (1 + S.teAdhLen.getD te 0) ≤ S.nSize.getD v 0 + S.nSize.getD u 0 := by
    have h1 : 1 + S.teAdhLen.getD te 0 ≤ S.nSize.getD u 0 := by rw [← hrem_init]; exact Nat.le_add_left _ _
    have hle : S.teAdhLen.getD te 0 ≤ ((S.nodeHalfEdges v).map (fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0)).sum := by
      rw [← hhv_e]; exact List.le_sum_of_mem (List.mem_map.mpr ⟨hv, hhv_in, rfl⟩)
    have h2 : 1 + S.teAdhLen.getD te 0 ≤ S.nSize.getD v 0 := by
      have h := hV.node_size_eq vN_node hv_deg2; dsimp only [vN_node] at h; rw [h]
      exact Nat.add_le_add hdv_pos hle
    rw [two_mul]; exact Nat.add_le_add h2 h1
  have hhgEN' : hg'.edgeNext ≤ S.hg.edgeNext + S.nDeg.getD u 0 := by
    rw [hinv.hg_edgeNext, ← hmvd_len]; exact Nat.add_le_add_left (Nat.le_succ _) _
  have hhgNE' : hg'.numEdges ≤ S.hg.numEdges := by
    rw [← hinv.hg_numEdges]; exact Nat.le_add_right _ 2
  have hhgTI' : hg'.totalInc ≤ S.hg.totalInc := hinv.hg_totalInc
  have hdu_ge2 : 2 ≤ S.nDeg.getD v 0 + S.nDeg.getD u 0 := Nat.add_le_add hdv_pos hdu_pos
  have hszW_f : S.nSize.getD v 0 + S.nSize.getD u 0 < 2 ^ w := by rw [Nat.add_comm]; exact hszW
  have hdgW_f : S.nDeg.getD v 0 + S.nDeg.getD u 0 < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add hdv_le_sv hdu_le_su) hszW_f
  have hfi3' : L.nActiveP + S.nActive.length < 2 ^ w := hlen_nA.symm ▸ hfi3
  have hfi5' : L.nDegP + S.nDeg.length < 2 ^ w := hlen_nD.symm ▸ hfi5
  have hfi6' : L.nSizeP + S.nSize.length < 2 ^ w := hlen_nS.symm ▸ hfi6
  have hfi2' : L.nParEdgeP + S.nParEdge.length < 2 ^ w := hlen_nP.symm ▸ hfi2
  have hfi4' : L.teActiveP + S.teActive.length < 2 ^ w := hlen_teA.symm ▸ hfi4
  have hfi7' : L.teAdhLenP + S.teAdhLen.length < 2 ^ w := hlen_teL.symm ▸ hfi7
  clear hV hteV hu_lt hu_act hv_lt hv_act huv_ne uN vN_node hu_deg2 hv_deg2 hhu_e hhv_e
    hdll_u hdll_v hhu_in hhv_in hhu_not_v hhv_not_u hhu_ltH hhv_ltH hheU hheV hheUV_ne
    hheU_in hheV_in hcapH_le hhg_V hdu_le_su hdv_le_sv hdu_pos hdv_pos hfi2 hfi3 hfi4 hfi5 hfi6 hfi7
  sep_step from (SBDContractFinIn.mk S.nodeNext S.teNext S.adhNext S.vNext S.root S.nActive S.nDeg S.nSize S.nParEdge S.teActive S.teAdhLen te u v vN')
  clear hfi1 hfi2' hfi3' hfi4' hfi5' hfi6' hfi7' hdgW_f hszW_f
  let root' := if S.root = u then v else S.root
  let nPar' := if S.root = u then S.nParEdge.set v 0
               else if S.nParEdge.getD v 0 = te then S.nParEdge.set v (S.nParEdge.getD u 0) else S.nParEdge
  have ⟨hIC, hVA'⟩ := contractLoop_finish hVA hte huv_h hhu_n hhv_n hu_int hv_int hvNcap hinv
    root' nPar' rfl
    (by dsimp only [nPar']; split_ifs <;> simp [hlen_nP])
    (by dsimp only [nPar']; split_ifs <;> first | exact hg_getD_set_self (hlen_nP.symm ▸ hv_cap) | rfl)
    (fun t _ htv => by dsimp only [nPar']; split_ifs <;> first | exact hg_getD_set_ne htv.symm | rfl)
  wr_set S' : SBDState :=
    { capN := S.capN, capTE := S.capTE, capA := S.capA, capVG := S.capVG
      nodeNext := S.nodeNext, teNext := S.teNext, adhNext := S.adhNext, vNext := vN', root := root'
      nActive := S.nActive.set u 0, nIsLeaf := S.nIsLeaf, nLeafEdge := S.nLeafEdge
      nDeg := S.nDeg.set v (S.nDeg.getD v 0 + S.nDeg.getD u 0 - 2)
      nSize := S.nSize.set v (S.nSize.getD v 0 + S.nSize.getD u 0 - 2 * (1 + S.teAdhLen.getD te 0))
      nParEdge := nPar', nEdgeHead := nEH'
      teActive := S.teActive.set te 0, teAdhHead := S.teAdhHead, teAdhLen := S.teAdhLen
      hNode := hN', hOpp := S.hOpp, hEdge := S.hEdge, hPrev := hP', hNext := hX', hTorsoE := hTE'
      aVert := S.aVert, aNext := S.aNext, hg := hg', vGlob := vG', eToH := eH', gMark := List.replicate S.capVG 0 }
  have hadh_eq : sbdAdhAssn L S = sbdAdhAssn L S' := rfl
  rw [hlen_gM1, hadh_eq]
  sep_apply (sbdArenaAssn_unfold L S').symm
  sep_apply (sbdEdgeAssn_unfold L S').symm
  sep_apply (sbdNodeAssn_unfold L S').symm
  sep_apply (sbdAssn_unfold L S').symm
  have hA' : L.AddrsOk S' w := hAddrs.of_same_caps rfl rfl rfl rfl hinv.hg_capV hinv.hg_capE hinv.hg_capI
  have hcapV' : S'.hg.capV = S.hg.capV := hinv.hg_capV
  have hcapE' : S'.hg.capE = S.hg.capE := hinv.hg_capE
  have hcapI' : S'.hg.capI = S.hg.capI := hinv.hg_capI
  sep_run

end MinorDecomp
