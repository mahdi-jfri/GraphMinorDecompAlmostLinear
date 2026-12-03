module

public import MinorDecomp.Folio.GenericFolioUnmatched

/-!
# Pure `CliqueData` assembly helper for Phase 2d of `[KPS, Lemma 8.1]`

Constructs `CliqueData G X ps.length δ` and proves the vertex-count bound for matched + unmatched
branches from the postconditions of `gfAssembleMatched` and `gfAssembleUnmatched`.
-/

namespace MinorDecomp

@[expose] public section

lemma matched_unmatched_total_verts_le
    {G : Graph} {M : MinorModel} {h : ℕ} {X : Finset ℕ} {W : List ℕ} {ps : List Path}
    {vL : ℕ → List ℕ} {matched1 slot1 : List ℕ} {cVLs : List (List ℕ)}
    (hG : G.IsValid) (hMod : M.IsModel (completeGraph h) G)
    (hWnd : W.Nodup) (hWlt : ∀ bi ∈ W, bi < h)
    (hWdisjX : ∀ bi ∈ W, Disjoint (M.branch.getD bi []).toFinset X)
    (hps : Flow.IsDisjointABPaths (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
      (X : Set ℕ) (branchRepSet M W : Set ℕ) ps)
    (hvL_spec : ∀ t < W.length, (vL t).Nodup ∧
      (vL t).toFinset = (M.branch.getD (W.getD t 0) []).toFinset)
    (hcVLs_len : cVLs.length = ps.length)
    (hslot_len : slot1.length = W.length)
    (hk_le_W : ps.length ≤ W.length)
    (hm_done : ∀ i < ps.length, slot1.getD i 0 < W.length ∧
      (ps.getD i ⟨[], []⟩).last = (M.branch.getD (W.getD (slot1.getD i 0) 0) []).headD 0 ∧
      cVLs.getD i [] = (ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slot1.getD i 0))
    (hm_matched_0 : ∀ t < W.length, matched1.getD t 0 = 0 ↔ t ∉ slot1.take ps.length) :
    let unm := (List.range W.length).filter fun t => matched1.getD t 0 == 0
    cVLs.flatten.length + (unm.map fun t => (vL t).length).sum ≤ G.n := by
  dsimp only
  wr_set unm := (List.range W.length).filter fun t => matched1.getD t 0 == 0
  have hunm_sub : ∀ t ∈ unm, t < W.length ∧ t ∉ slot1.take ps.length := by
    intro t ht
    rw [List.mem_filter, List.mem_range, beq_iff_eq] at ht
    exact ⟨ht.1, (hm_matched_0 t ht.1).mp ht.2⟩
  have htot_m := matched_total_verts_le hG hMod hWnd hWlt hWdisjX hps
    hvL_spec (le_refl ps.length) (fun i hi => ⟨(hm_done i hi).1, (hm_done i hi).2.1⟩)
  have hWdisj_idx : ∀ a < W.length, ∀ b < W.length, a ≠ b →
      Disjoint (M.branch.getD (W.getD a 0) []).toFinset (M.branch.getD (W.getD b 0) []).toFinset := by
    intro a ha b hb hne
    rw [List.getD_eq_getElem W 0 ha, List.getD_eq_getElem W 0 hb, Finset.disjoint_left]
    intro v h1 h2
    have hWne : W[a]'ha ≠ W[b]'hb := fun heq => hne ((List.Nodup.getElem_inj_iff hWnd).mp heq)
    exact Set.disjoint_left.mp (hMod.2.2.2.2.1 _ (hWlt _ (List.getElem_mem ha))
      _ (hWlt _ (List.getElem_mem hb)) hWne) (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hdrop_notB : ∀ i < ps.length, ∀ v ∈ (ps.getD i ⟨[], []⟩).verts.dropLast, ∀ t < W.length,
      v ∉ (M.branch.getD (W.getD t 0) []).toFinset := by
    intro i hi v hv t ht hvB
    have hPi := hps.1 _ (List.getElem_mem hi)
    rw [List.getD_eq_getElem ps _ hi] at hv
    have hv_mem : v ∈ (ps[i]'hi).verts := List.mem_of_mem_dropLast hv
    have hv_nelast : v ≠ (ps[i]'hi).last := by
      have hne := hPi.1.1; have hnd := hPi.1.2.1
      have hsplit := (List.dropLast_append_getLast hne).symm
      have hlast_eq : (ps[i]'hi).last = (ps[i]'hi).verts.getLast hne := by
        rw [Flow.path_last_eq_getElem hne, List.getLast_eq_getElem]
      rw [hlast_eq]; intro heq; rw [hsplit] at hnd
      exact (List.nodup_append.mp hnd).2.2 v hv _ (List.mem_singleton_self _) heq
    have hv_notZ : v ∉ branchRepSet M W := fun hZ => hv_nelast (hPi.2.2.2.2 v hv_mem hZ)
    have hWt_mem : W.getD t 0 ∈ W := by rw [List.getD_eq_getElem W 0 ht]; exact List.getElem_mem ht
    have hv_notX : v ∉ X := fun hX => Finset.disjoint_left.mp (hWdisjX _ hWt_mem) hvB hX
    have hv_nefirst : v ≠ (ps[i]'hi).first := fun heq => hv_notX (heq ▸ hPi.2.1)
    obtain ⟨idx, hidx, hveq⟩ := List.getElem_of_mem hv_mem
    have hidx_pos : 0 < idx := by
      by_contra h0; have : idx = 0 := by wr_omega
      subst this; exact hv_nefirst (by rw [Flow.path_first_eq_getElem hPi.1.1, hveq])
    have he_lt : idx - 1 < (ps[i]'hi).edges.length := by have := hPi.1.2.2.1; wr_omega
    obtain ⟨hm, _, hjoin⟩ := hPi.1.2.2.2.2 ⟨idx - 1, he_lt⟩
    have hmG : (ps[i]'hi).edges[idx - 1]'he_lt < G.m := by
      simpa [contractOnBranches, redirectGraph, Graph.m] using hm
    have hedge_eq : (contractOnBranches G M W).edge ⟨(ps[i]'hi).edges[idx - 1]'he_lt, hm⟩ =
        (branchContractMap M W (G.edge ⟨(ps[i]'hi).edges[idx - 1]'he_lt, hmG⟩).1,
         branchContractMap M W (G.edge ⟨(ps[i]'hi).edges[idx - 1]'he_lt, hmG⟩).2) := by
      simp [contractOnBranches, redirectGraph, Graph.edge]; exact ⟨rfl, rfl⟩
    change Joins ((contractOnBranches G M W).edge ⟨(ps[i]'hi).edges[idx - 1]'he_lt, hm⟩)
      ((ps[i]'hi).verts.getD (idx - 1) 0) ((ps[i]'hi).verts.getD ((idx - 1) + 1) 0) at hjoin
    rw [hedge_eq, Nat.sub_add_cancel hidx_pos, List.getD_eq_getElem _ _ hidx, hveq] at hjoin
    have hφ_ne : ∀ u, branchContractMap M W u ≠ v := by
      intro u heq; unfold branchContractMap at heq
      cases hf : W.find? (fun j => decide (u ∈ M.branch.getD j [])) with
      | none =>
        rw [hf] at heq; subst heq
        exact absurd (decide_eq_true (List.mem_toFinset.mp hvB)) (List.find?_eq_none.mp hf _ hWt_mem)
      | some j =>
        rw [hf] at heq
        exact hv_notZ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, List.mem_of_find?_eq_some hf, heq⟩))
    rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hφ_ne _ h2
    · exact hφ_ne _ h1
  have hcVLs_nd : cVLs.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      have hi_k : i < ps.length := by wr_omega
      rw [← List.getD_eq_getElem cVLs [] hi, (hm_done i hi_k).2.2, List.nodup_append]
      have hPi := hps.1 _ (List.getElem_mem hi_k)
      refine ⟨by rw [List.getD_eq_getElem ps _ hi_k, List.dropLast_eq_take]; exact hPi.1.2.1.take,
        (hvL_spec _ (hm_done i hi_k).1).1, fun a ha b hb heq => ?_⟩
      subst heq
      exact hdrop_notB i hi_k a ha _ (hm_done i hi_k).1 ((hvL_spec _ (hm_done i hi_k).1).2 ▸ List.mem_toFinset.mpr hb)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi_k : i < ps.length := by wr_omega
      have hj_k : j < ps.length := by wr_omega
      intro v hv1 hv2
      rw [← List.getD_eq_getElem cVLs [] hi, (hm_done i hi_k).2.2] at hv1
      rw [← List.getD_eq_getElem cVLs [] hj, (hm_done j hj_k).2.2] at hv2
      exact Finset.disjoint_left.mp (htot_m.2 i hi_k j hj_k (by wr_omega)).1
        (List.mem_toFinset.mpr hv1) (List.mem_toFinset.mpr hv2)
  have hunm_nd : (unm.map vL).flatten.Nodup := by
    have hunm_list_nd : unm.Nodup := List.nodup_range.filter _
    rw [List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
      exact (hvL_spec t (hunm_sub t ht).1).1
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_map] at hi hj
      simp only [List.getElem_map]
      intro v hv1 hv2
      have hne : unm[i]'hi ≠ unm[j]'hj := fun heq => (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hunm_list_nd).mp heq)
      have ht1 := (hunm_sub _ (List.getElem_mem hi)).1
      have ht2 := (hunm_sub _ (List.getElem_mem hj)).1
      exact Finset.disjoint_left.mp (hWdisj_idx _ ht1 _ ht2 hne)
        ((hvL_spec _ ht1).2 ▸ List.mem_toFinset.mpr hv1)
        ((hvL_spec _ ht2).2 ▸ List.mem_toFinset.mpr hv2)
  have hdisj_mu : Disjoint cVLs.flatten.toFinset (unm.map vL).flatten.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases List.mem_flatten.mp (List.mem_toFinset.mp hv1) with ⟨l1, hl1, hvl1⟩
    rcases List.mem_flatten.mp (List.mem_toFinset.mp hv2) with ⟨l2, hl2, hvl2⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl1
    rcases List.mem_map.mp hl2 with ⟨t, ht, rfl⟩
    have hi_k : i < ps.length := by wr_omega
    have ht_sub := hunm_sub t ht
    rw [← List.getD_eq_getElem cVLs [] hi, (hm_done i hi_k).2.2, List.mem_append] at hvl1
    have hvBt : v ∈ (M.branch.getD (W.getD t 0) []).toFinset :=
      (hvL_spec t ht_sub.1).2 ▸ List.mem_toFinset.mpr hvl2
    rcases hvl1 with h1 | h1
    · exact hdrop_notB i hi_k v h1 t ht_sub.1 hvBt
    · have hne : slot1.getD i 0 ≠ t := fun heq => by
        apply ht_sub.2
        rw [← heq, List.getD_eq_getElem slot1 0 (by wr_omega)]
        have hmem : slot1[i]'(by wr_omega) = (slot1.take ps.length)[i]'(by rw [List.length_take_of_le (by wr_omega)]; exact hi_k) := by
          rw [List.getElem_take]
        rw [hmem]; exact List.getElem_mem _
      exact Finset.disjoint_left.mp (hWdisj_idx _ (hm_done i hi_k).1 t ht_sub.1 hne)
        ((hvL_spec _ (hm_done i hi_k).1).2 ▸ List.mem_toFinset.mpr h1) hvBt
  have hlen_unm : (unm.map vL).flatten.length = (unm.map fun t => (vL t).length).sum := by
    simp [List.length_flatten, List.map_map, Function.comp_def]
  rw [← hlen_unm, ← List.toFinset_card_of_nodup hcVLs_nd, ← List.toFinset_card_of_nodup hunm_nd,
    ← Finset.card_union_of_disjoint hdisj_mu]
  calc _ ≤ (Finset.range G.n).card := Finset.card_le_card (Finset.union_subset ?_ ?_)
    _ = G.n := Finset.card_range G.n
  · intro v hv
    rcases List.mem_flatten.mp (List.mem_toFinset.mp hv) with ⟨l, hl, hvl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi_k : i < ps.length := by wr_omega
    rw [← List.getD_eq_getElem cVLs [] hi, (hm_done i hi_k).2.2, List.mem_append] at hvl
    rcases hvl with h1 | h1
    · rw [List.getD_eq_getElem ps _ hi_k] at h1
      exact (hps.1 _ (List.getElem_mem hi_k)).1.2.2.2.1 v (List.mem_of_mem_dropLast h1)
    · have ht := (hm_done i hi_k).1
      have hvB := (hvL_spec _ ht).2 ▸ List.mem_toFinset.mpr h1
      rw [List.getD_eq_getElem W 0 ht] at hvB
      exact Finset.mem_range.mpr (hMod.2.2.1 _ (hWlt _ (List.getElem_mem ht)) v (List.mem_toFinset.mp hvB))
  · intro v hv
    rcases List.mem_flatten.mp (List.mem_toFinset.mp hv) with ⟨l, hl, hvl⟩
    rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
    have ht_lt := (hunm_sub t ht).1
    have hvB := (hvL_spec t ht_lt).2 ▸ List.mem_toFinset.mpr hvl
    rw [List.getD_eq_getElem W 0 ht_lt] at hvB
    exact Finset.mem_range.mpr (hMod.2.2.1 _ (hWlt _ (List.getElem_mem ht_lt)) v (List.mem_toFinset.mp hvB))

/-- Pure construction of `CliqueData G X ps.length δ` from the outputs of `gfAssembleMatched`,
`gfAssembleUnmatched`, and `gfFillJoinMat`. -/
def mkAssembledCliqueData
    {G : Graph} {M : MinorModel} {h δ : ℕ} {X : Finset ℕ} {W : List ℕ} {ps : List Path}
    {vL teL cVFn cTFn : ℕ → List ℕ} {matched1 slot1 : List ℕ} {cVLs cTLs : List (List ℕ)}
    (hG : G.IsValid) (hMod : M.IsModel (completeGraph h) G)
    (hWnd : W.Nodup) (hWlt : ∀ bi ∈ W, bi < h)
    (hWdisjX : ∀ bi ∈ W, Disjoint (M.branch.getD bi []).toFinset X)
    (hW_len : W.length = ps.length + δ)
    (hps : Flow.IsDisjointABPaths (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
      (X : Set ℕ) (branchRepSet M W : Set ℕ) ps)
    (hvL_spec : ∀ t < W.length, (vL t).Nodup ∧
      (vL t).toFinset = (M.branch.getD (W.getD t 0) []).toFinset ∧
      IsBranchTree G (M.branch.getD (W.getD t 0) []).toFinset (teL t))
    (hcVLs_len : cVLs.length = ps.length)
    (hcTLs_len : cTLs.length = ps.length)
    (hslot_len : slot1.length = W.length)
    (hm_done : ∀ i < ps.length, slot1.getD i 0 < W.length ∧
      (ps.getD i ⟨[], []⟩).last = (M.branch.getD (W.getD (slot1.getD i 0) 0) []).headD 0 ∧
      cVLs.getD i [] = (ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slot1.getD i 0) ∧
      cTLs.getD i [] = (ps.getD i ⟨[], []⟩).edges ++ teL (slot1.getD i 0))
    (hm_slot_nd : (slot1.take ps.length).Nodup)
    (hm_matched_0 : ∀ t < W.length, matched1.getD t 0 = 0 ↔ t ∉ slot1.take ps.length)
    (hu_unm_len : ((List.range W.length).filter fun t => matched1.getD t 0 == 0).length = W.length - ps.length)
    (hu_cVFn : ∀ i < W.length, cVFn i = (cVLs ++ ((List.range W.length).filter fun t => matched1.getD t 0 == 0).map vL).getD i [])
    (hu_cTFn : ∀ i < W.length, cTFn i = (cTLs ++ ((List.range W.length).filter fun t => matched1.getD t 0 == 0).map teL).getD i []) :
    CliqueData G X ps.length δ := by
  wr_set unm := (List.range W.length).filter fun t => matched1.getD t 0 == 0
  wr_set slotFull := slot1.take ps.length ++ unm
  wr_set cVAll := cVLs ++ unm.map vL
  wr_set cTAll := cTLs ++ unm.map teL
  have hunm_sub : ∀ t ∈ unm, t < W.length ∧ t ∉ slot1.take ps.length := by
    intro t ht
    rw [List.mem_filter, List.mem_range, beq_iff_eq] at ht
    exact ⟨ht.1, (hm_matched_0 t ht.1).mp ht.2⟩
  have htot_m := matched_total_verts_le hG hMod hWnd hWlt hWdisjX hps
    (fun t ht => ⟨(hvL_spec t ht).1, (hvL_spec t ht).2.1⟩) (le_refl ps.length)
    (fun i hi => ⟨(hm_done i hi).1, (hm_done i hi).2.1⟩)
  have hWdisj_idx : ∀ a < W.length, ∀ b < W.length, a ≠ b →
      Disjoint (M.branch.getD (W.getD a 0) []).toFinset (M.branch.getD (W.getD b 0) []).toFinset := by
    intro a ha b hb hne
    rw [List.getD_eq_getElem W 0 ha, List.getD_eq_getElem W 0 hb, Finset.disjoint_left]
    intro v h1 h2
    have hWne : W[a]'ha ≠ W[b]'hb := fun heq => hne ((List.Nodup.getElem_inj_iff hWnd).mp heq)
    exact Set.disjoint_left.mp (hMod.2.2.2.2.1 _ (hWlt _ (List.getElem_mem ha))
      _ (hWlt _ (List.getElem_mem hb)) hWne) (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hdrop_notB : ∀ i < ps.length, ∀ v ∈ (ps.getD i ⟨[], []⟩).verts.dropLast, ∀ t < W.length,
      v ∉ (M.branch.getD (W.getD t 0) []).toFinset := by
    intro i hi v hv t ht hvB
    have hPi := hps.1 _ (List.getElem_mem hi)
    rw [List.getD_eq_getElem ps _ hi] at hv
    have hv_mem : v ∈ (ps[i]'hi).verts := List.mem_of_mem_dropLast hv
    have hv_nelast : v ≠ (ps[i]'hi).last := by
      have hne := hPi.1.1; have hnd := hPi.1.2.1
      have hsplit := (List.dropLast_append_getLast hne).symm
      have hlast_eq : (ps[i]'hi).last = (ps[i]'hi).verts.getLast hne := by
        rw [Flow.path_last_eq_getElem hne, List.getLast_eq_getElem]
      rw [hlast_eq]; intro heq; rw [hsplit] at hnd
      exact (List.nodup_append.mp hnd).2.2 v hv _ (List.mem_singleton_self _) heq
    have hv_notZ : v ∉ branchRepSet M W := fun hZ => hv_nelast (hPi.2.2.2.2 v hv_mem hZ)
    have hWt_mem : W.getD t 0 ∈ W := by rw [List.getD_eq_getElem W 0 ht]; exact List.getElem_mem ht
    have hv_notX : v ∉ X := fun hX => Finset.disjoint_left.mp (hWdisjX _ hWt_mem) hvB hX
    have hv_nefirst : v ≠ (ps[i]'hi).first := fun heq => hv_notX (heq ▸ hPi.2.1)
    obtain ⟨idx, hidx, hveq⟩ := List.getElem_of_mem hv_mem
    have hidx_pos : 0 < idx := by
      by_contra h0; have : idx = 0 := by wr_omega
      subst this; exact hv_nefirst (by rw [Flow.path_first_eq_getElem hPi.1.1, hveq])
    have he_lt : idx - 1 < (ps[i]'hi).edges.length := by have := hPi.1.2.2.1; wr_omega
    obtain ⟨hm, _, hjoin⟩ := hPi.1.2.2.2.2 ⟨idx - 1, he_lt⟩
    have hmG : (ps[i]'hi).edges[idx - 1]'he_lt < G.m := by
      simpa [contractOnBranches, redirectGraph, Graph.m] using hm
    have hedge_eq : (contractOnBranches G M W).edge ⟨(ps[i]'hi).edges[idx - 1]'he_lt, hm⟩ =
        (branchContractMap M W (G.edge ⟨(ps[i]'hi).edges[idx - 1]'he_lt, hmG⟩).1,
         branchContractMap M W (G.edge ⟨(ps[i]'hi).edges[idx - 1]'he_lt, hmG⟩).2) := by
      simp [contractOnBranches, redirectGraph, Graph.edge]; exact ⟨rfl, rfl⟩
    change Joins ((contractOnBranches G M W).edge ⟨(ps[i]'hi).edges[idx - 1]'he_lt, hm⟩)
      ((ps[i]'hi).verts.getD (idx - 1) 0) ((ps[i]'hi).verts.getD ((idx - 1) + 1) 0) at hjoin
    rw [hedge_eq, Nat.sub_add_cancel hidx_pos, List.getD_eq_getElem _ _ hidx, hveq] at hjoin
    have hφ_ne : ∀ u, branchContractMap M W u ≠ v := by
      intro u heq; unfold branchContractMap at heq
      cases hf : W.find? (fun j => decide (u ∈ M.branch.getD j [])) with
      | none =>
        rw [hf] at heq; subst heq
        exact absurd (decide_eq_true (List.mem_toFinset.mp hvB)) (List.find?_eq_none.mp hf _ hWt_mem)
      | some j =>
        rw [hf] at heq
        exact hv_notZ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, List.mem_of_find?_eq_some hf, heq⟩))
    rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hφ_ne _ h2
    · exact hφ_ne _ h1
  have hslot1_lt : ∀ x ∈ slot1.take ps.length, x < W.length := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_k : i < ps.length := by rw [List.length_take_of_le (by wr_omega)] at hi; exact hi
    rw [List.getElem_take, ← List.getD_eq_getElem slot1 0 (by wr_omega)]
    exact (hm_done i hi_k).1
  have hslotFull_len : slotFull.length = ps.length + δ := by
    simp only [slotFull, List.length_append, List.length_take_of_le (by wr_omega : ps.length ≤ slot1.length), hu_unm_len]
    wr_omega
  have hslotFull_lt : ∀ x ∈ slotFull, x < W.length := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h1
    · exact hslot1_lt x h1
    · exact (hunm_sub x h1).1
  have hslotFull_nd : slotFull.Nodup := by
    rw [List.nodup_append]
    refine ⟨hm_slot_nd, List.nodup_range.filter _, fun a ha b hb heq => (hunm_sub b hb).2 (heq ▸ ha)⟩
  have hcVAll_len : cVAll.length = ps.length + δ := by
    simp only [cVAll, List.length_append, List.length_map, hcVLs_len, hu_unm_len]; wr_omega
  have hcTAll_len : cTAll.length = ps.length + δ := by
    simp only [cTAll, List.length_append, List.length_map, hcTLs_len, hu_unm_len]; wr_omega
  have hslotFull_at_lt : ∀ a < ps.length + δ, slotFull.getD a 0 < W.length := by
    intro a ha
    rw [List.getD_eq_getElem slotFull 0 (by wr_omega)]
    exact hslotFull_lt _ (List.getElem_mem (l := slotFull) (n := a) (by wr_omega))
  have hslotFull_inj : ∀ a < ps.length + δ, ∀ b < ps.length + δ, a ≠ b →
      slotFull.getD a 0 ≠ slotFull.getD b 0 := by
    intro a ha b hb hne
    rw [List.getD_eq_getElem slotFull 0 (by wr_omega), List.getD_eq_getElem slotFull 0 (by wr_omega)]
    exact fun heq => hne ((List.Nodup.getElem_inj_iff hslotFull_nd).mp heq)
  have hbranch_sub_cV : ∀ a < ps.length + δ,
      (M.branch.getD (W.getD (slotFull.getD a 0) 0) []).toFinset ⊆ (cVFn a).toFinset := by
    intro a ha v hv
    rw [hu_cVFn a (by wr_omega)]
    by_cases hak : a < ps.length
    · have hslot_eq : slotFull.getD a 0 = slot1.getD a 0 := by
        rw [List.getD_eq_getElem slotFull 0 (by wr_omega),
          List.getElem_append_left (by simp [hak]; wr_omega),
          List.getElem_take, ← List.getD_eq_getElem slot1 0 (by wr_omega)]
      rw [hslot_eq] at hv
      have hcV_eq : cVAll.getD a [] = (ps.getD a ⟨[], []⟩).verts.dropLast ++ vL (slot1.getD a 0) := by
        rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_left (by wr_omega),
          ← List.getD_eq_getElem cVLs [] (by wr_omega), (hm_done a hak).2.2.1]
      rw [hcV_eq, List.toFinset_append]
      exact Finset.mem_union_right _ ((hvL_spec _ (hm_done a hak).1).2.1.symm ▸ hv)
    · have ha_unm : a - ps.length < unm.length := by wr_omega
      have hslot_eq : slotFull.getD a 0 = unm[a - ps.length]'ha_unm := by
        rw [List.getD_eq_getElem slotFull 0 (by wr_omega),
          List.getElem_append_right (by simp; wr_omega)]
        simp only [List.length_take_of_le (by wr_omega : ps.length ≤ slot1.length)]
      rw [hslot_eq] at hv
      have hcV_eq : cVAll.getD a [] = vL (unm[a - ps.length]'ha_unm) := by
        rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_right (by wr_omega)]
        simp only [List.getElem_map, hcVLs_len]
      rw [hcV_eq, (hvL_spec _ (hunm_sub _ (List.getElem_mem ha_unm)).1).2.1]
      exact hv
  exact
    { names := ps.map Path.first
      names_len := List.length_map ..
      names_nd := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        simp only [List.length_map] at hi hj
        simp only [List.getElem_map] at heq
        apply Fin.ext; dsimp only
        by_contra hne
        have hPi := hps.1 _ (List.getElem_mem hi)
        have hPj := hps.1 _ (List.getElem_mem hj)
        exact hps.2 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hne (congrArg Fin.val h))
          (ps[i]'hi).first (Flow.path_first_mem hPi.1.1) (heq ▸ Flow.path_first_mem hPj.1.1)
      names_sub := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨P, hP, rfl⟩
        exact (hps.1 P hP).2.1
      cV := cVFn
      cT := cTFn
      joinMat := expectedJoinMat M h W slotFull (ps.length + δ)
      joinMat_len := length_expectedJoinMat M h W slotFull (ps.length + δ)
      cV_nd := by
        intro c hc
        rw [hu_cVFn c (by wr_omega)]
        by_cases hck : c < ps.length
        · have hcV_eq : cVAll.getD c [] = (ps.getD c ⟨[], []⟩).verts.dropLast ++ vL (slot1.getD c 0) := by
            rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_left (by wr_omega),
              ← List.getD_eq_getElem cVLs [] (by wr_omega), (hm_done c hck).2.2.1]
          rw [hcV_eq, List.nodup_append]
          have hPc := hps.1 _ (List.getElem_mem hck)
          refine ⟨by rw [List.getD_eq_getElem ps _ hck, List.dropLast_eq_take]; exact hPc.1.2.1.take,
            (hvL_spec _ (hm_done c hck).1).1, fun a ha b hb heq => ?_⟩
          subst heq
          exact hdrop_notB c hck a ha _ (hm_done c hck).1 ((hvL_spec _ (hm_done c hck).1).2.1 ▸ List.mem_toFinset.mpr hb)
        · have hc_unm : c - ps.length < unm.length := by wr_omega
          have hcV_eq : cVAll.getD c [] = vL (unm[c - ps.length]'hc_unm) := by
            rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_right (by wr_omega)]
            simp only [List.getElem_map, hcVLs_len]
          rw [hcV_eq]; exact (hvL_spec _ (hunm_sub _ (List.getElem_mem hc_unm)).1).1
      cV_tree := by
        intro c hc
        rw [hu_cVFn c (by wr_omega), hu_cTFn c (by wr_omega)]
        by_cases hck : c < ps.length
        · have hcV_eq : cVAll.getD c [] = (ps.getD c ⟨[], []⟩).verts.dropLast ++ vL (slot1.getD c 0) := by
            rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_left (by wr_omega),
              ← List.getD_eq_getElem cVLs [] (by wr_omega), (hm_done c hck).2.2.1]
          have hcT_eq : cTAll.getD c [] = (ps.getD c ⟨[], []⟩).edges ++ teL (slot1.getD c 0) := by
            rw [List.getD_eq_getElem cTAll [] (by wr_omega), List.getElem_append_left (by wr_omega),
              ← List.getD_eq_getElem cTLs [] (by wr_omega), (hm_done c hck).2.2.2]
          rw [hcV_eq, hcT_eq, List.toFinset_append, (hvL_spec _ (hm_done c hck).1).2.1]
          have ht := (hm_done c hck).1
          have hWt_mem : W.getD (slot1.getD c 0) 0 ∈ W := by
            rw [List.getD_eq_getElem W 0 ht]; exact List.getElem_mem ht
          have hPc := hps.1 _ (List.getElem_mem hck)
          rw [List.getD_eq_getElem ps _ hck]
          exact (isBranchTree_of_path_append_branch hG hMod hWlt hWdisjX hWt_mem
            (hvL_spec _ ht).2.2 hPc (by have h1 := (hm_done c hck).2.1; rwa [List.getD_eq_getElem ps _ hck] at h1)).2
        · have hc_unm : c - ps.length < unm.length := by wr_omega
          have ht_lt := (hunm_sub _ (List.getElem_mem hc_unm)).1
          have hcV_eq : cVAll.getD c [] = vL (unm[c - ps.length]'hc_unm) := by
            rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_right (by wr_omega)]
            simp only [List.getElem_map, hcVLs_len]
          have hcT_eq : cTAll.getD c [] = teL (unm[c - ps.length]'hc_unm) := by
            rw [List.getD_eq_getElem cTAll [] (by wr_omega), List.getElem_append_right (by wr_omega)]
            simp only [List.getElem_map, hcTLs_len]
          rw [hcV_eq, hcT_eq, (hvL_spec _ ht_lt).2.1]
          exact (hvL_spec _ ht_lt).2.2
      cV_disj := by
        intro a ha b hb hab
        rw [hu_cVFn a (by wr_omega), hu_cVFn b (by wr_omega)]
        by_cases hak : a < ps.length <;> by_cases hbk : b < ps.length
        · have h1 : cVAll.getD a [] = (ps.getD a ⟨[], []⟩).verts.dropLast ++ vL (slot1.getD a 0) := by
            rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_left (by wr_omega),
              ← List.getD_eq_getElem cVLs [] (by wr_omega), (hm_done a hak).2.2.1]
          have h2 : cVAll.getD b [] = (ps.getD b ⟨[], []⟩).verts.dropLast ++ vL (slot1.getD b 0) := by
            rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_left (by wr_omega),
              ← List.getD_eq_getElem cVLs [] (by wr_omega), (hm_done b hbk).2.2.1]
          rw [h1, h2]; exact (htot_m.2 a hak b hbk hab).1
        · have hb_unm : b - ps.length < unm.length := by wr_omega
          have h1 : cVAll.getD a [] = (ps.getD a ⟨[], []⟩).verts.dropLast ++ vL (slot1.getD a 0) := by
            rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_left (by wr_omega),
              ← List.getD_eq_getElem cVLs [] (by wr_omega), (hm_done a hak).2.2.1]
          have h2 : cVAll.getD b [] = vL (unm[b - ps.length]'hb_unm) := by
            rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_right (by wr_omega)]
            simp only [List.getElem_map, hcVLs_len]
          rw [h1, h2, Finset.disjoint_left]
          intro v hv1 hv2
          have htb := (hunm_sub _ (List.getElem_mem hb_unm)).1
          have hvBb : v ∈ (M.branch.getD (W.getD (unm[b - ps.length]'hb_unm) 0) []).toFinset :=
            (hvL_spec _ htb).2.1 ▸ hv2
          simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset] at hv1
          rcases hv1 with hv1 | hv1
          · exact hdrop_notB a hak v hv1 _ htb hvBb
          · have hne : slot1.getD a 0 ≠ unm[b - ps.length]'hb_unm := by
              have := hslotFull_inj a ha b hb hab
              have hsa : slotFull.getD a 0 = slot1.getD a 0 := by
                rw [List.getD_eq_getElem slotFull 0 (by wr_omega),
                  List.getElem_append_left (by simp [hak]; wr_omega),
                  List.getElem_take, ← List.getD_eq_getElem slot1 0 (by wr_omega)]
              have hsb : slotFull.getD b 0 = unm[b - ps.length]'hb_unm := by
                rw [List.getD_eq_getElem slotFull 0 (by wr_omega),
                  List.getElem_append_right (by simp; wr_omega)]
                simp only [List.length_take_of_le (by wr_omega : ps.length ≤ slot1.length)]
              rwa [hsa, hsb] at this
            exact Finset.disjoint_left.mp (hWdisj_idx _ (hm_done a hak).1 _ htb hne)
              ((hvL_spec _ (hm_done a hak).1).2.1 ▸ List.mem_toFinset.mpr hv1) hvBb
        · have ha_unm : a - ps.length < unm.length := by wr_omega
          have h1 : cVAll.getD a [] = vL (unm[a - ps.length]'ha_unm) := by
            rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_right (by wr_omega)]
            simp only [List.getElem_map, hcVLs_len]
          have h2 : cVAll.getD b [] = (ps.getD b ⟨[], []⟩).verts.dropLast ++ vL (slot1.getD b 0) := by
            rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_left (by wr_omega),
              ← List.getD_eq_getElem cVLs [] (by wr_omega), (hm_done b hbk).2.2.1]
          rw [h1, h2, Finset.disjoint_left]
          intro v hv1 hv2
          have hta := (hunm_sub _ (List.getElem_mem ha_unm)).1
          have hvBa : v ∈ (M.branch.getD (W.getD (unm[a - ps.length]'ha_unm) 0) []).toFinset :=
            (hvL_spec _ hta).2.1 ▸ hv1
          simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset] at hv2
          rcases hv2 with hv2 | hv2
          · exact hdrop_notB b hbk v hv2 _ hta hvBa
          · have hne : unm[a - ps.length]'ha_unm ≠ slot1.getD b 0 := by
              have := hslotFull_inj a ha b hb hab
              have hsa : slotFull.getD a 0 = unm[a - ps.length]'ha_unm := by
                rw [List.getD_eq_getElem slotFull 0 (by wr_omega),
                  List.getElem_append_right (by simp; wr_omega)]
                simp only [List.length_take_of_le (by wr_omega : ps.length ≤ slot1.length)]
              have hsb : slotFull.getD b 0 = slot1.getD b 0 := by
                rw [List.getD_eq_getElem slotFull 0 (by wr_omega),
                  List.getElem_append_left (by simp [hbk]; wr_omega),
                  List.getElem_take, ← List.getD_eq_getElem slot1 0 (by wr_omega)]
              rwa [hsa, hsb] at this
            exact Finset.disjoint_left.mp (hWdisj_idx _ hta _ (hm_done b hbk).1 hne)
              hvBa ((hvL_spec _ (hm_done b hbk).1).2.1 ▸ List.mem_toFinset.mpr hv2)
        · have ha_unm : a - ps.length < unm.length := by wr_omega
          have hb_unm : b - ps.length < unm.length := by wr_omega
          have h1 : cVAll.getD a [] = vL (unm[a - ps.length]'ha_unm) := by
            rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_right (by wr_omega)]
            simp only [List.getElem_map, hcVLs_len]
          have h2 : cVAll.getD b [] = vL (unm[b - ps.length]'hb_unm) := by
            rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_right (by wr_omega)]
            simp only [List.getElem_map, hcVLs_len]
          have hta := (hunm_sub _ (List.getElem_mem ha_unm)).1
          have htb := (hunm_sub _ (List.getElem_mem hb_unm)).1
          have hne : unm[a - ps.length]'ha_unm ≠ unm[b - ps.length]'hb_unm := fun heq =>
            hab (by have := (List.Nodup.getElem_inj_iff (List.nodup_range.filter _)).mp heq; wr_omega)
          rw [h1, h2, (hvL_spec _ hta).2.1, (hvL_spec _ htb).2.1]
          exact hWdisj_idx _ hta _ htb hne
      cV_named := by
        intro r hr
        rw [hu_cVFn r (by wr_omega)]
        have hcV_eq : cVAll.getD r [] = (ps.getD r ⟨[], []⟩).verts.dropLast ++ vL (slot1.getD r 0) := by
          rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_left (by wr_omega),
            ← List.getD_eq_getElem cVLs [] (by wr_omega), (hm_done r hr).2.2.1]
        have hname_eq : (ps.map Path.first).getD r 0 = (ps[r]'hr).first := by
          rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map]
        have hPr := hps.1 _ (List.getElem_mem hr)
        have ht := (hm_done r hr).1
        have hWt_mem : W.getD (slot1.getD r 0) 0 ∈ W := by
          rw [List.getD_eq_getElem W 0 ht]; exact List.getElem_mem ht
        have hB_disjX : Disjoint (vL (slot1.getD r 0)).toFinset X := by
          rw [(hvL_spec _ ht).2.1]; exact hWdisjX _ hWt_mem
        rw [hcV_eq, hname_eq, List.getD_eq_getElem ps _ hr]
        ext v
        simp only [List.toFinset_append, Finset.mem_inter, Finset.mem_union, List.mem_toFinset,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hv1 | hv1, hvX⟩
          · exact hPr.2.2.2.1 v (List.mem_of_mem_dropLast hv1) hvX
          · exact absurd hvX (Finset.disjoint_left.mp hB_disjX (List.mem_toFinset.mpr hv1))
        · rintro rfl
          refine ⟨Or.inl ?_, hPr.2.1⟩
          have hne_fl : (ps[r]'hr).first ≠ (ps[r]'hr).last := by
            intro heq
            have hlast_B : (ps[r]'hr).last ∈ (M.branch.getD (W.getD (slot1.getD r 0) 0) []).toFinset := by
              have h1 := (hm_done r hr).2.1
              rw [List.getD_eq_getElem ps _ hr] at h1
              rw [h1]
              have hbi_lt := hWlt _ hWt_mem
              have hne : M.branch.getD (W.getD (slot1.getD r 0) 0) [] ≠ [] := by
                intro hnil
                rcases (hMod.2.2.2.1 _ hbi_lt).nonempty with ⟨⟨u, hu⟩⟩
                change u ∈ M.branch.getD _ [] at hu; rw [hnil] at hu; exact List.not_mem_nil hu
              cases hl : M.branch.getD (W.getD (slot1.getD r 0) 0) [] with
              | nil => exact absurd hl hne
              | cons a rest => simp
            exact Finset.disjoint_left.mp (hWdisjX _ hWt_mem) hlast_B (heq ▸ hPr.2.1)
          cases hvs : (ps[r]'hr).verts with
          | nil => exact absurd hvs hPr.1.1
          | cons a rest =>
            cases rest with
            | nil =>
              exfalso; apply hne_fl
              simp [Path.first, Path.last, hvs]
            | cons b bs =>
              simp [Path.first, hvs]
      cV_unnamed := by
        intro j hj
        rw [hu_cVFn (ps.length + j) (by wr_omega)]
        have hj_unm : j < unm.length := by wr_omega
        have hcV_eq : cVAll.getD (ps.length + j) [] = vL (unm[j]'hj_unm) := by
          rw [List.getD_eq_getElem cVAll [] (by wr_omega), List.getElem_append_right (by wr_omega)]
          simp only [List.getElem_map, hcVLs_len, Nat.add_sub_cancel_left]
        have ht := (hunm_sub _ (List.getElem_mem hj_unm)).1
        have hWt_mem : W.getD (unm[j]'hj_unm) 0 ∈ W := by
          rw [List.getD_eq_getElem W 0 ht]; exact List.getElem_mem ht
        rw [hcV_eq, (hvL_spec _ ht).2.1]
        exact Finset.disjoint_iff_inter_eq_empty.mp (hWdisjX _ hWt_mem)
      joinMat_spec := by
        intro a ha b hb hab
        rw [expectedJoinMat_getD ha hb]
        simp only [hab, ↓reduceIte]
        wr_set ta := slotFull.getD a 0
        wr_set tb := slotFull.getD b 0
        have hta : ta < W.length := hslotFull_at_lt a ha
        have htb : tb < W.length := hslotFull_at_lt b hb
        have htab : ta ≠ tb := hslotFull_inj a ha b hb hab
        wr_set biA := W.getD ta 0
        wr_set biB := W.getD tb 0
        have hbiA_lt : biA < h := hWlt biA (by dsimp only [biA]; rw [List.getD_eq_getElem W 0 hta]; exact List.getElem_mem hta)
        have hbiB_lt : biB < h := hWlt biB (by dsimp only [biB]; rw [List.getD_eq_getElem W 0 htb]; exact List.getElem_mem htb)
        have hbiAB : biA ≠ biB := by
          simp only [biA, biB, List.getD_eq_getElem W 0 hta, List.getD_eq_getElem W 0 htb]
          exact fun heq => htab ((List.Nodup.getElem_inj_iff hWnd).mp heq)
        have hmin_lt : min biA biB < max biA biB := by wr_omega
        have hmax_lt : max biA biB < h := by wr_omega
        have heIdx_lt : completeGraphEdgeIdx h (min biA biB) (max biA biB) < (completeGraph h).m :=
          completeGraphEdgeIdx_lt hmin_lt hmax_lt
        have hedge_at := completeGraph_edge_at_idx hmin_lt hmax_lt
        obtain ⟨hm, u, hu, v, hv, hjoin⟩ := hMod.2.2.2.2.2 ⟨completeGraphEdgeIdx h (min biA biB) (max biA biB), heIdx_lt⟩
        change Joins (G.edge ⟨M.edge.getD (completeGraphEdgeIdx h (min biA biB) (max biA biB)) 0, hm⟩) u v at hjoin
        have he_eq : (completeGraph h).edge ⟨completeGraphEdgeIdx h (min biA biB) (max biA biB), heIdx_lt⟩ =
            (min biA biB, max biA biB) := hedge_at
        rw [he_eq] at hu hv
        have hu_fin : u ∈ (M.branch.getD (min biA biB) []).toFinset := List.mem_toFinset.mpr hu
        have hv_fin : v ∈ (M.branch.getD (max biA biB) []).toFinset := List.mem_toFinset.mpr hv
        by_cases hle : biA ≤ biB
        · rw [min_eq_left hle] at hu_fin; rw [max_eq_right hle] at hv_fin
          exact ⟨hm, u, hbranch_sub_cV a ha hu_fin, v, hbranch_sub_cV b hb hv_fin, hjoin⟩
        · rw [min_eq_right (by wr_omega)] at hu_fin; rw [max_eq_left (by wr_omega)] at hv_fin
          exact ⟨hm, v, hbranch_sub_cV a ha hv_fin, u, hbranch_sub_cV b hb hu_fin, hjoin.symm⟩ }

end

end MinorDecomp
