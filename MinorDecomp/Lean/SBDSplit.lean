module

public import MinorDecomp.Lean.SBDSplitFinish
import MinorDecomp.Wram.FastArithHook

/-!
# A single split of a stored superbranch decomposition (Korhonen, Lemma 8.2)

`sbdSplit_meets` (**Korhonen, Lemma 8.2, `lem:sbdchippingalgo`**): given an internal node `t` and
`C ⊆ E(torso(t))` with `|C| ≥ 2` and `|C̄| ≥ 2`, `sbdSplit` turns the stored decomposition `𝒯`
into `𝒯 ◁ (t, C)` in time `O(|C| · adhsize(𝒯))`. The program runs the setup phase
(`SBDSplitSetup.lean`), moves the hyperedges of `C` to the new node (`sbdSplitMoveLoop`,
`SBDSplitHelpers.lean`), clears the scratch marks, and finishes (`SBDSplitFinish.lean`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

set_option maxHeartbeats 600000 in
/-- **Korhonen, Lemma 8.2 (`lem:sbdchippingalgo`)**: `sbdSplit` splits internal node `t` along
`C ⊆ E(torso(t))` (`|C| ≥ 2`, `|C̄| ≥ 2`) in deterministic time
`1700 * edgeSetWork S.hg.toHGraph C + 2200 = O(∑_{e ∈ C} (|V(e)| + 1) + 1) ≤ O(|C| · (adhsize(𝒯) + 1) + 1)`.
By `isSplitState_valid`, the post-state `S'` represents `𝒯 ◁ (t, C)` (`SuperbranchDecomp.IsSplitOf`)
and preserves all arena edge IDs of `E(torso(t)) \ C` in `torso(t)`. -/
theorem sbdSplit_meets {w : ℕ} {p : Program}
    {f setupP moveLoopP clearGlobP finP : ℕ}
    (hp : p.procs[f]? = some (sbdSplit setupP moveLoopP clearGlobP finP))
    (hsetup : Meets w p setupP ((sbdSplitSetupSpec w).withCost fun I _ =>
      900 * edgeSetWork I.S.hg.toHGraph I.C + 1100))
    (hloop : Meets w p moveLoopP ((sbdSplitMoveLoopSpec w).withCost fun I _ =>
      650 * edgeSetWork I.S0.hg.toHGraph I.C + 200))
    (hclr : Meets w p clearGlobP ((sbdClearGlobMarksSpec w).withCost fun x _ => 45 * x.2.2 + 30))
    (hfin : Meets w p finP ((sbdSplitFinalizeSpec w).withCost fun _ _ => 250)) :
    Meets w p f ((sbdSplitSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.2.2.1.hg.toHGraph x.2.2.2.2.1 + 2200) := by
  sep_enter ⟨G, L, S, t, C, vOut, bdOut, gBdOut, touched, mapOut⟩
    with hVA ht_lt ht_act ht_int hCnd hCsub hCge2 hCcompl
      hnCap hteCap haCap hvCap heCap hiCap hvOcap hbdOcap hgbdOcap htcCap hmoCap
      hnW hteW haW hvW h2sumW hnumW htotW hdegW hszW hCsumW
      hAddrs hcP hvOP hbdOP hgbdOP htcP hmoP hohP ho2P hom2P
  have hV := hVA.1
  let tN : S.ActiveNode := ⟨t, ht_lt, ht_act⟩
  have ht_lt_next : t < S.nodeNext := hV.active_lt t ht_lt ht_act
  have ht_ne_tC : t ≠ S.nodeNext := by wr_omega
  have ht_deg : 2 ≤ S.activeTree.degree tN := by
    by_contra hlt; have := (hV.leaf_flag tN).1.mpr (by wr_omega); dsimp only [tN] at this; wr_omega
  have hC_in_hg : ∀ e ∈ C, e ∈ S.hg.toHGraph.edges := fun e he => by
    have heT := hCsub e he; simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
    obtain ⟨h, hh, rfl⟩ := heT; exact (hV.arena_edge_of_half tN ht_deg h hh).1
  wr_set sumC := (C.map fun e => (S.hg.toHGraph.inc e).card).sum
  wr_set bdLen := S.hg.toHGraph.lam C.toFinset
  have hlam_le : bdLen ≤ sumC := lam_le_sumC S.hg.toHGraph hC_in_hg
  have hsum_le_W : sumC ≤ edgeSetWork S.hg.toHGraph C := by
    unfold edgeSetWork; dsimp only [sumC]
    have : (C.map fun e => (S.hg.toHGraph.inc e).card).sum ≤ (C.map fun e => (S.hg.toHGraph.inc e).card + 1).sum := by
      induction C with | nil => simp | cons _ _ ih => simp [List.map_cons, List.sum_cons]; wr_omega
    wr_omega
  -- Read 5 descriptor words and `[tC, teNew]` from header.
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  have hD23 := hAddrs.descP; have hA_hdr := hAddrs.hdrP
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  clear hD23
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root)
  sep_step; sep_step
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root).symm
  -- Step 1: `bdLen := setupP(...)`
  wr_set I0 : SplitSetupIn := ⟨G, L, S, t, C, vOut, bdOut, gBdOut, touched⟩
  sep_step from I0
  have hU : SplitSetupPost I0 U := by assumption
  sep_apply (sbdSetupNodeAssn_unfold I0 U)
  sep_apply (sbdSetupEdgeAssn_unfold I0 U)
  sep_apply (sbdSetupBufAssn_unfold I0 cP vOutP bdOutP gBdOutP tcP ohP o2P U)
  -- Step 2: read `adhNext := mem[outHdrP + 1]`, `parT := mem[nParEdgeP + t]`, call `moveLoopP`!
  have hlen_nPE := hV.len_nParEdge; have hA_nPE := hAddrs.nParEdgeP
  have hparT_g : S.nParEdge[t]'(by wr_omega) = S.nParEdge.getD t 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  sep_step
  sep_step; rw [hparT_g] at hparT; subst hparT; clear hparT_g
  have hPre_loop := sbdSplit_pre_loop hVA ht_lt ht_act ht_int hCnd hCsub hnCap hteCap hvCap heCap hiCap
    htcCap hmoCap hvW h2sumW hnumW htotW hdegW hCsumW hAddrs
    hU.nEH'_len hU.nEH'1_len hU.nEH'1_o hU.hN'_eq hU.hN'1_eq hU.hN'_len hU.hN'1_len
    hU.hP'_len hU.hP'1_len hU.hX'_len hU.hX'1_len hU.dll_t_a hU.dll_tC_b hU.px'1_o
    hU.hg_dV hU.hg_d_capV hU.hg_d_capE hU.hg_d_capI hU.hg_d_eN hU.hg_d_iN hU.hg_d_num hU.hg_d_tot
    hU.hg_d_edges hU.hg_d_inc_old hU.hg_d_vDeg hU.vGd_len hU.gMd_len hU.tcd_len
    hU.vNd_lo hU.vNd_hi hU.tLd_hi hU.vGd_old hU.dst_d_p hU.gMd_inv hU.gMd_new hU.tcd_b hU.tcd_nz
  have htcP_d : tcP + U.touched'.length < 2 ^ w := hU.tcd_len.symm ▸ htcP
  sep_step from (SplitLoopIn.mk L S t S.nodeNext S.teNext (S.nParEdge.getD t 0) C
    U.hg_d U.vGlob' U.gMark'
    ((S.eToH.set S.hg.edgeNext (2 * S.teNext)).set (S.hg.edgeNext + 1) (2 * S.teNext + 1))
    U.nEdgeHead'_1 U.hNode'_1 U.hPrev'_1 U.hNext'_1
    ((S.hTorsoE.set (2 * S.teNext) S.hg.edgeNext).set (2 * S.teNext + 1) (S.hg.edgeNext + 1))
    (S.teAdhLen.set S.teNext bdLen)
    ((S.hEdge.set (2 * S.teNext) S.teNext).set (2 * S.teNext + 1) S.teNext)
    U.touched' mapOut U.vNext' U.tLen'
    (2 * S.teNext :: S.nodeHalfEdges t) [2 * S.teNext + 1] S.hg.edgeNext (S.hg.edgeNext + 1))
  have hOinv : SplitLoopInv
      (SplitLoopIn.mk L S t S.nodeNext S.teNext (S.nParEdge.getD t 0) C
        U.hg_d U.vGlob' U.gMark'
        ((S.eToH.set S.hg.edgeNext (2 * S.teNext)).set (S.hg.edgeNext + 1) (2 * S.teNext + 1))
        U.nEdgeHead'_1 U.hNode'_1 U.hPrev'_1 U.hNext'_1
        ((S.hTorsoE.set (2 * S.teNext) S.hg.edgeNext).set (2 * S.teNext + 1) (S.hg.edgeNext + 1))
        (S.teAdhLen.set S.teNext bdLen)
        ((S.hEdge.set (2 * S.teNext) S.teNext).set (2 * S.teNext + 1) S.teNext)
        U.touched' mapOut U.vNext' U.tLen'
        (2 * S.teNext :: S.nodeHalfEdges t) [2 * S.teNext + 1] S.hg.edgeNext (S.hg.edgeNext + 1))
      C.length O := by assumption
  clear hPre_loop
  -- Step 3: read `[vNext, tLen, movedSum, parMoved]`, clear `gMark`, call `finP`.
  have hO_eN := hOinv.edgeNext; have hO_iN := hOinv.incNext; have hO_vN := hOinv.vN_hi
  have hO_num := hOinv.numEdges; have hO_tot := hOinv.totalInc; have hO_deg := hOinv.vDeg_le
  have hO_ms := hOinv.movedSum_eq; have hO_pm := hOinv.parMoved_eq; have hO_tL := hOinv.tL_hi
  dsimp only at hO_eN hO_iN hO_vN hO_num hO_tot hO_deg hO_ms hO_pm hO_tL
  sep_step; sep_step; sep_step; sep_step
  have hA_gmO : L.gMarkP + O.gMark.length < 2 ^ w := by rw [hOinv.lenGM]; exact hAddrs.gMarkP
  have hA_tcO : tcP + O.touched.length < 2 ^ w := by rw [hOinv.lenTC, hU.tcd_len]; exact htcP
  have htL_le_2sum : O.tLen ≤ 2 * sumC := by
    rw [List.take_length] at hO_tL
    exact le_trans hO_tL (by rw [Nat.two_mul]; exact Nat.add_le_add_right (le_trans hU.tLd_hi hlam_le) _)
  have htL_le_tc : O.tLen ≤ O.touched.length := by
    rw [hOinv.lenTC, hU.tcd_len]; exact le_trans htL_le_2sum htcCap
  have htL_W : O.tLen + 1 < 2 ^ w := lt_of_le_of_lt (Nat.add_le_add_right htL_le_2sum 1) h2sumW
  have htcO_b : ∀ j < O.tLen, O.touched.getD j 0 < O.gMark.length := fun j hj => by
    rw [hOinv.lenGM]; exact hOinv.tc_b j hj
  have htcO_nz : ∀ gx < O.gMark.length, O.gMark.getD gx 0 ≠ 0 → ∃ j < O.tLen, O.touched.getD j 0 = gx := fun gx hgx =>
    hOinv.tc_nz gx (hOinv.lenGM.symm ▸ hgx)
  sep_step from (O.gMark, O.touched, O.tLen)
  clear hA_gmO hA_tcO htL_le_tc htL_W htcO_b htcO_nz
  have hlen_nD := hV.len_nDeg; have hlen_nS := hV.len_nSize
  have hA_nD := hAddrs.nDegP; have hA_nS := hAddrs.nSizeP
  have hms_eq : O.movedSum = sumC := by rw [hO_ms, List.take_length]
  have hst_ge : C.length + O.movedSum ≤ S.nSize.getD t 0 := by
    have hns := hV.node_size_eq tN ht_deg; dsimp only [tN] at hns
    rw [hms_eq, hns]
    have hC_sub_t : C.toFinset.image (fun e => S.eToH.getD e 0) ⊆ (S.nodeHalfEdges t).toFinset := fun h hh => by
      obtain ⟨e, heC, rfl⟩ := Finset.mem_image.mp hh
      have heT := hCsub e (List.mem_toFinset.mp heC)
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
      obtain ⟨h', hh', rfl⟩ := heT; rw [(hV.arena_edge_of_half tN ht_deg h' hh').2.1]; exact List.mem_toFinset.mpr hh'
    have hsum_le : sumC ≤ ((S.nodeHalfEdges t).map fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0).sum := by
      rw [← List.sum_toFinset _ (hV.node_dll t ht_lt ht_act).1.nodup]
      have hinj : Set.InjOn (fun e => S.eToH.getD e 0) (C.toFinset : Set ℕ) := fun e₁ h1' e₂ h2' heq => by
        dsimp only at heq
        have h1'' := hCsub e₁ (List.mem_toFinset.mp h1'); have h2'' := hCsub e₂ (List.mem_toFinset.mp h2')
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at h1'' h2''
        obtain ⟨h₁, hh₁, rfl⟩ := h1''; obtain ⟨h₂, hh₂, rfl⟩ := h2''
        rw [(hV.arena_edge_of_half tN ht_deg h₁ hh₁).2.1, (hV.arena_edge_of_half tN ht_deg h₂ hh₂).2.1] at heq
        rw [heq]
      calc sumC = ∑ e ∈ C.toFinset, (S.hg.toHGraph.inc e).card := (List.sum_toFinset _ hCnd).symm
        _ = ∑ e ∈ C.toFinset, S.teAdhLen.getD (S.hEdge.getD (S.eToH.getD e 0) 0) 0 := by
            refine Finset.sum_congr rfl fun e he => ?_
            have heT := hCsub e (List.mem_toFinset.mp he)
            simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
            obtain ⟨h', hh', rfl⟩ := heT
            rw [(hV.arena_edge_of_half tN ht_deg h' hh').2.1]; exact SBDState.arena_inc_card_eq_adhLen hV ht_deg hh'
        _ = ∑ h ∈ C.toFinset.image (fun e => S.eToH.getD e 0), S.teAdhLen.getD (S.hEdge.getD h 0) 0 :=
            (Finset.sum_image (f := fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0) hinj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset hC_sub_t
    wr_omega
  have hUd_eN : U.hg_d.edgeNext = S.hg.edgeNext + 2 := hU.hg_d_eN
  have hUd_iN : U.hg_d.incNext = S.hg.incNext + 2 * bdLen := hU.hg_d_iN
  have hUd_vN : U.vNext' ≤ S.vNext + bdLen := hU.vNd_hi
  have hUd_deg : ∀ v < S.hg.capV, U.hg_d.vDeg.getD v 0 ≤ S.hg.vDeg.getD v 0 + 2 := hU.hg_d_vDeg
  have hfin_eN : O.hg.edgeNext = S.hg.edgeNext + C.length + 2 := by rw [hO_eN, hUd_eN]; wr_omega
  have hfin_iN : O.hg.incNext ≤ S.hg.incNext + 3 * sumC := by
    rw [hO_iN, List.take_length, hUd_iN]; wr_omega
  have hfin_vN : O.vNext ≤ S.vNext + 2 * sumC := by
    rw [List.take_length] at hO_vN; wr_omega
  have hfin_num : O.hg.numEdges = S.hg.numEdges + 2 := by rw [hO_num, hU.hg_d_num]
  have hfin_tot : O.hg.totalInc = S.hg.totalInc + 2 * bdLen := by rw [hO_tot, hU.hg_d_tot]
  have hfin_deg : ∀ lv < S.hg.capV, O.hg.vDeg.getD lv 0 ≤ S.hg.vDeg.getD lv 0 + C.length + 2 := fun lv hlv => by
    have h1' := hO_deg lv (hU.hg_d_capV.symm ▸ hlv)
    have h2' := hUd_deg lv hlv; wr_omega
  have hparT_W : S.nParEdge.getD t 0 < 2 ^ w := by
    by_cases hr : t = S.root
    · rw [hr, hV.par_root]; wr_omega
    · obtain ⟨hte, _, _, _, _⟩ := hV.par_nonroot tN hr; dsimp only [tN] at hte; have := hte.2.1; wr_omega
  have hpm_W : O.parMoved < 2 ^ w := by rw [hO_pm]; split_ifs <;> wr_omega
  have hdt_W : S.nDeg.getD t 0 + 2 < 2 ^ w := by
    have hns := hV.node_size_eq tN ht_deg; dsimp only [tN] at hns
    have hle : S.nDeg.getD t 0 ≤ S.nSize.getD t 0 := by rw [hns]; exact Nat.le_add_right _ _
    exact lt_of_le_of_lt (Nat.add_le_add_right hle 2)
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right _ _) 2) hszW)
  have hA_nD' : L.nDegP + S.nDeg.length < 2 ^ w := by rw [hlen_nD]; exact hA_nD
  have hA_nS' : L.nSizeP + S.nSize.length < 2 ^ w := by rw [hlen_nS]; exact hA_nS
  have hA_nP' : L.nParEdgeP + S.nParEdge.length < 2 ^ w := by rw [hlen_nPE]; exact hA_nPE
  have ht_nD : t < S.nDeg.length := by rw [hlen_nD]; exact ht_lt
  have hn_nD : S.nodeNext < S.nDeg.length := by rw [hlen_nD]; exact Nat.lt_of_succ_le hnCap
  have hnS_eq_nD : S.nSize.length = S.nDeg.length := hlen_nS.trans hlen_nD.symm
  have hnP_eq_nD : S.nParEdge.length = S.nDeg.length := hlen_nPE.trans hlen_nD.symm
  have hC_le_dt : C.length ≤ S.nDeg.getD t 0 := le_trans (Nat.le_add_right _ 2) hCcompl
  have hC2_W : C.length + 2 < 2 ^ w := lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left 2 _) _) hCsumW
  have hsB_W : S.nSize.getD t 0 + bdLen + 2 < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hlam_le _) 2) hszW
  have hcmB_W : C.length + O.movedSum + bdLen + 2 < 2 ^ w := by rw [hms_eq]; wr_omega
  have haB_W : S.adhNext + bdLen < 2 ^ w := lt_of_le_of_lt (Nat.add_le_add_left hlam_le _) haW
  have hvN_W : O.vNext < 2 ^ w := lt_of_le_of_lt hfin_vN (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt hvW))
  have hte1_W : S.teNext + 1 < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hteW
  sep_step from (SBDSplitFinIn.mk S.nodeNext S.teNext S.adhNext S.vNext S.root S.nDeg S.nSize S.nParEdge
    t (S.nParEdge.getD t 0) C.length bdLen (S.adhNext + bdLen) O.vNext O.movedSum O.parMoved)
  clear hA_nD hA_nS hA_nPE hA_hdr hA_nD' hA_nS' hA_nP' hparT_W hpm_W hdt_W
    ht_nD hn_nD hnS_eq_nD hnP_eq_nD hC_le_dt hC2_W hsB_W hcmB_W haB_W hvN_W hte1_W
  have hpm_iff : (0 < S.nParEdge.getD t 0 ∧ ∃ e ∈ C.take C.length,
        ((S.hEdge.set (2 * S.teNext) S.teNext).set (2 * S.teNext + 1) S.teNext).getD (S.eToH.getD e 0) 0 = S.nParEdge.getD t 0) ↔
      (0 < S.nParEdge.getD t 0 ∧ ∃ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 = S.nParEdge.getD t 0) := by
    rw [List.take_length]; refine and_congr_right fun _ => exists_congr fun e => and_congr_right fun heC => ?_
    have heT := hCsub e heC; simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
    obtain ⟨h', hh', rfl⟩ := heT
    have hlt := ((hV.node_dll t ht_lt ht_act).1.bounds h' hh').2
    rw [(hV.arena_edge_of_half tN ht_deg h' hh').2.1, hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]
  have hpm_eq_iff : (O.parMoved = 1) ↔
      (0 < S.nParEdge.getD t 0 ∧ ∃ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 = S.nParEdge.getD t 0) := by
    rw [hO_pm]; split_ifs with hc
    · exact ⟨fun _ => hpm_iff.mp hc, fun _ => rfl⟩
    · exact ⟨False.elim, fun h => (hc (hpm_iff.mpr h)).elim⟩
  let nPar' := if O.parMoved = 1 then (S.nParEdge.set S.nodeNext (S.nParEdge.getD t 0)).set t S.teNext
    else S.nParEdge.set S.nodeNext S.teNext
  have hmk := sbdSplit_finish hVA ht_lt ht_act ht_int hCnd hCsub hCge2 hCcompl hnCap hteCap haCap hvCap heCap hAddrs
    hU.bd_nd hU.bd_fin hU.gbd_pref hU.aV_len hU.aN_len hU.sl_sll hU.sl_len hU.sl_map hU.a_old
    hU.nEH'_o hU.nEH'1_o hU.hN'_eq hU.hN'1_eq hU.px'_o hU.px'1_o
    hU.hg_d_capV hU.hg_d_capE hU.hg_d_capI hU.hg_d_eN hU.hg_d_edges hU.hg_d_inc_heT hU.hg_d_inc_old
    hU.vNd_lo hU.vNd_hi hU.vGd_old (fun lv hlv => (hU.dst_d_p lv hlv).1) hU.dst_d_img hOinv
    nPar'
    (by dsimp only [nPar']; split_ifs <;> simp [hlen_nPE])
    (by dsimp only [nPar']; split_ifs with h1 h2 h2
        · exact hg_getD_set_self (by simp [hlen_nPE]; wr_omega)
        · exact (h2 (hpm_eq_iff.mp h1)).elim
        · exact (h1 (hpm_eq_iff.mpr h2)).elim
        · exact hg_getD_set_ne ht_ne_tC.symm)
    (by dsimp only [nPar']; split_ifs with h1 h2 h2
        · rw [hg_getD_set_ne ht_ne_tC, hg_getD_set_self (by wr_omega)]
        · exact (h2 (hpm_eq_iff.mp h1)).elim
        · exact (h1 (hpm_eq_iff.mpr h2)).elim
        · exact hg_getD_set_self (by wr_omega))
    (fun x hx1 hx2 => by
      dsimp only [nPar']; split_ifs
      · rw [hg_getD_set_ne (Ne.symm hx1), hg_getD_set_ne (Ne.symm hx2)]
      · exact hg_getD_set_ne (Ne.symm hx2))
  have hcapV' : O.hg.capV = S.hg.capV := hOinv.capV.trans hU.hg_d_capV
  have hcapE' : O.hg.capE = S.hg.capE := hOinv.capE.trans hU.hg_d_capE
  have hcapI' : O.hg.capI = S.hg.capI := hOinv.capI.trans hU.hg_d_capI
  have htcLen' : O.touched.length = touched.length := hOinv.lenTC.trans hU.tcd_len
  have hmoLen' : O.mapOut.length = mapOut.length := hOinv.lenMO
  have hvOutLen' : U.vOut'.length = vOut.length := hU.vOut_len
  have hbdOutLen' : U.bdOut'.length = bdOut.length := hU.bd_len
  have hgbdOutLen' : U.gBdOut'.length = gBdOut.length := hU.gbd_len
  wr_set Sfin : SBDState :=
    { capN := S.capN, capTE := S.capTE, capA := S.capA, capVG := S.capVG,
      nodeNext := S.nodeNext + 1, teNext := S.teNext + 1, adhNext := S.adhNext + bdLen,
      vNext := O.vNext, root := S.root,
      nActive := S.nActive.set S.nodeNext 1, nIsLeaf := S.nIsLeaf.set S.nodeNext 0,
      nLeafEdge := S.nLeafEdge.set S.nodeNext 0,
      nDeg := (S.nDeg.set t (S.nDeg.getD t 0 - C.length + 1)).set S.nodeNext (C.length + 1),
      nSize := (S.nSize.set t (S.nSize.getD t 0 - C.length - O.movedSum + 1 + bdLen)).set S.nodeNext (C.length + O.movedSum + 1 + bdLen),
      nParEdge := nPar',
      nEdgeHead := O.nEdgeHead, teActive := S.teActive.set S.teNext 1,
      teAdhHead := S.teAdhHead.set S.teNext (U.slots.headD 0), teAdhLen := S.teAdhLen.set S.teNext bdLen,
      hNode := O.hNode, hOpp := (S.hOpp.set (2 * S.teNext) (2 * S.teNext + 1)).set (2 * S.teNext + 1) (2 * S.teNext),
      hEdge := (S.hEdge.set (2 * S.teNext) S.teNext).set (2 * S.teNext + 1) S.teNext,
      hPrev := O.hPrev, hNext := O.hNext, hTorsoE := O.hTorsoE,
      aVert := U.aVert', aNext := U.aNext', hg := O.hg, vGlob := O.vGlob, eToH := O.eToH,
      gMark := List.replicate O.gMark.length 0 }
  sep_apply (sbdArenaAssn_unfold L Sfin).symm
  sep_apply (sbdAdhAssn_unfold L Sfin).symm
  sep_apply (sbdEdgeAssn_unfold L Sfin).symm
  sep_apply (sbdNodeAssn_unfold L Sfin).symm
  sep_apply (sbdAssn_unfold L Sfin).symm
  have hSfin_sp : IsSplitState S Sfin t C O.mapOut := hmk.1
  have hSfin_va : Sfin.ValidAdh G := hmk.2.1
  have hSfin_ad : L.AddrsOk Sfin w := hmk.2.2
  have hSfin_capV : Sfin.hg.capV = S.hg.capV := hcapV'
  have hSfin_capE : Sfin.hg.capE = S.hg.capE := hcapE'
  have hSfin_capI : Sfin.hg.capI = S.hg.capI := hcapI'
  have hSfin_nN : Sfin.nodeNext = S.nodeNext + 1 := rfl
  have hSfin_teN : Sfin.teNext = S.teNext + 1 := rfl
  have hSfin_adh : Sfin.adhNext ≤ S.adhNext + sumC := by dsimp only [Sfin]; exact Nat.add_le_add_left hlam_le _
  have hSfin_vN : Sfin.vNext ≤ S.vNext + 2 * sumC := hfin_vN
  have hSfin_eN : Sfin.hg.edgeNext = S.hg.edgeNext + C.length + 2 := hfin_eN
  have hSfin_iN : Sfin.hg.incNext ≤ S.hg.incNext + 3 * sumC := hfin_iN
  have hSfin_num : Sfin.hg.numEdges = S.hg.numEdges + 2 := hfin_num
  have hSfin_tot : Sfin.hg.totalInc = S.hg.totalInc + 2 * S.hg.toHGraph.lam C.toFinset := hfin_tot
  have hSfin_deg : ∀ lv < S.hg.capV, Sfin.hg.vDeg.getD lv 0 ≤ S.hg.vDeg.getD lv 0 + C.length + 2 := hfin_deg
  clear_value Sfin
  clear hmk hVA hV hU hOinv hpm_iff hpm_eq_iff hst_ge hms_eq hC_in_hg
    hcapV' hcapE' hcapI' hfin_eN hfin_iN hfin_vN hfin_num hfin_tot hfin_deg
  sep_step -- return res
  dsimp only [I0]; wr_omega

end MinorDecomp
