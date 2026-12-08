module

public import MinorDecomp.Lean.SBDSplitLoopStep
import MinorDecomp.Wram.FastArithHook

/-!
# The move loop of a single split (Korhonen, Lemma 8.2)

`sbdSplitMoveLoop_meets`: the loop of `sbdSplit` that moves every hyperedge of `C` from
`torso(t)` to the new node `t_C` meets `sbdSplitMoveLoopSpec` (`SBDSplitHelpers.lean`), at cost
linear in `Σ_{e ∈ C} (|V(e)| + 1)`. Each iteration is handled by `splitLoop_step`
(`SBDSplitLoopStep.lean`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

private structure SLQ where
  i : ℕ
  O : SplitLoopOut
  heSrc_r : ℕ
  h_r : ℕ
  te_r : ℕ
  alen_r : ℕ
  heDst_r : ℕ
  x_r : ℕ


set_option maxHeartbeats 800000 in
theorem sbdSplitMoveLoop_meets {w : ℕ} {p : Program}
    {f checkParP addEdgeP copyGlobP unlinkHalfP linkHalfP delEdgeP : ℕ}
    (hp : p.procs[f]? = some (sbdSplitMoveLoop checkParP addEdgeP copyGlobP unlinkHalfP linkHalfP delEdgeP))
    (hchk : Meets w p checkParP ((sbdCheckParMovedSpec w).withCost fun _ _ => 25))
    (haddE : Meets w p addEdgeP ((hgAddEdgeSpec w).withCost fun _ _ => 80))
    (hcopy : Meets w p copyGlobP ((sbdCopyEdgeGlobSpec w).withCost fun x _ =>
      320 * (x.2.1.toHGraph.inc x.2.2.2.2.2.1).card + 120))
    (hunl : Meets w p unlinkHalfP ((sbdUnlinkHalfSpec w).withCost fun _ _ => 120))
    (hlnk : Meets w p linkHalfP ((sbdLinkHalfSpec w).withCost fun _ _ => 100))
    (hdelE : Meets w p delEdgeP ((hgDelEdgeSpec w).withCost fun x _ =>
      180 * (x.2.1.toHGraph.inc x.2.2).card + 100)) :
    Meets w p f ((sbdSplitMoveLoopSpec w).withCost fun I _ =>
      650 * edgeSetWork I.S0.hg.toHGraph I.C + 200) := by
  sep_enter I with hPre hcP htcP hmoP ho2P hom2P
  have hpre_save := hPre
  obtain ⟨hSt0, ht_lt, ht_act, ht_int, htC_eq, htC_cap, ht_ne_tC, hteN_eq, hteN_cap,
    hCnd, hCsub, hS0_half, hS0_hb, hS0_hnd,
    hhg0V, hcapV0, hcapE0, hcapI0, hC_hg0, hNewTC_mem, hNewTC_notC, hNewTC_p,
    hvN0_ge, hvG0_old, hgM0_inv, htc0_b, htc0_nz,
    hlenVG0, hlenGM0, hlenET0, hlenNEH0, hlenHN0, hlenHP0, hlenHX0, hlenHTE0, hlenTAL0, hlenHE0,
    heToH0_C, hh0_t, hdllT0, hdllTC0, hslT0, hslTC0, hCaps, hAddrs⟩ := hPre
  dsimp only at hCaps
  obtain ⟨hvNcap, heNcap, hiNcap, htcCap, hmoCap, hvNW, htcW, hnumW, htotW, hdegW, hlenW, hsumW⟩ := hCaps
  have hD23 := hAddrs.descP
  sep_apply (sbd_list_23_eq I.L)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq I.L).symm
  clear hD23
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hsum_split : ∀ i ≤ I.C.length,
      ((I.C.take i).map fun e => (I.S0.hg.toHGraph.inc e).card).sum +
      ((I.C.drop i).map fun e => (I.S0.hg.toHGraph.inc e).card).sum =
      (I.C.map fun e => (I.S0.hg.toHGraph.inc e).card).sum := fun i _ => by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  let O0 : SplitLoopOut :=
    ⟨I.hg0, I.vGlob0, I.gMark0, I.eToH0, I.nEdgeHead0, I.hNode0, I.hPrev0, I.hNext0,
     I.hTorsoE0, I.touched0, I.mapOut0, I.vNext0, I.tLen0, 0, 0, I.slotsT0, I.slotsTC0⟩
  sep_while (fun (q : SLQ) =>
    (⟨[I.L.descP, I.t, I.tC, I.parT, cP, I.C.length, tcP, moP, o2P, om2P,
       I.L.hgL.descP, I.L.nEdgeHeadP, I.L.teAdhLenP, I.L.hNodeP, I.L.hEdgeP,
       I.L.hPrevP, I.L.hNextP, I.L.hTorsoEP, I.L.vGlobP, I.L.eToHP, I.L.gMarkP,
       q.O.vNext, q.O.tLen, q.O.movedSum, q.O.parMoved, q.i,
       q.heSrc_r, q.h_r, q.te_r, q.alen_r, q.heDst_r, q.x_r],
      SplitLoopInv I q.i q.O,
      650 * ((I.C.drop q.i).map fun e => (I.S0.hg.toHGraph.inc e).card + 1).sum + 80,
      [Assn.list I.L.descP I.L.descList,
       Assn.list I.L.nEdgeHeadP q.O.nEdgeHead,
       Assn.list I.L.teAdhLenP I.teAdhLen0,
       Assn.list I.L.hNodeP q.O.hNode,
       Assn.list I.L.hEdgeP I.hEdge0,
       Assn.list I.L.hPrevP q.O.hPrev,
       Assn.list I.L.hNextP q.O.hNext,
       Assn.list I.L.hTorsoEP q.O.hTorsoE,
       hgAssn I.L.hgL q.O.hg,
       Assn.list I.L.vGlobP q.O.vGlob,
       Assn.list I.L.eToHP q.O.eToH,
       Assn.list I.L.gMarkP q.O.gMark,
       Assn.list cP I.C,
       Assn.list tcP q.O.touched,
       Assn.list moP q.O.mapOut,
       (o2P ↦ q.O.vNext), (o2P + 1 ↦ q.O.tLen),
       (om2P ↦ m0), (om2P + 1 ↦ m1)]⟩ : SInv))
    (fun q => I.C.length - q.i)
    from ⟨0, O0, 0, 0, 0, 0, 0, 0⟩
    with ⟨i, O, heSrc_r, h_r, te_r, alen_r, heDst_r, x_r⟩
  · -- Loop body: `i < I.C.length`
    wr_set heSrc := I.C[i]'hcond
    have hheSrc_memC : heSrc ∈ I.C := List.getElem_mem hcond
    have hdrop_eq : I.C.drop i = heSrc :: I.C.drop (i + 1) := List.drop_eq_getElem_cons hcond
    have hheSrc_not_prev : heSrc ∉ I.C.take i := fun hm => by
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
      have hji : j < i := by rw [List.length_take] at hj; wr_omega
      rw [List.getElem_take] at hjeq
      have := (List.nodup_iff_injective_getElem.mp hCnd) (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨i, hcond⟩)
        (by simpa [heSrc] using hjeq)
      have : j = i := congrArg Fin.val this; wr_omega
    have hheSrc_hg0 := hC_hg0 heSrc hheSrc_memC
    have hheSrc_lt_eN0 : heSrc < I.hg0.edgeNext := hheSrc_hg0.2.1
    have hheSrc_in_O : heSrc ∈ O.hg.toHGraph.edges := (hinv.edges_eq heSrc).mpr (Or.inl ⟨hheSrc_hg0.1, hheSrc_not_prev⟩)
    have hheSrc_inc_O : O.hg.toHGraph.inc heSrc = I.S0.hg.toHGraph.inc heSrc := by
      rw [hinv.inc_old heSrc hheSrc_hg0.1 hheSrc_not_prev, hheSrc_hg0.2.2]
    have hheSrc_T := hCsub heSrc hheSrc_memC
    have hh_S0 : I.S0.eToH.getD heSrc 0 ∈ I.S0.nodeHalfEdges I.t ∧
        I.S0.hTorsoE.getD (I.S0.eToH.getD heSrc 0) 0 = heSrc := by
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hheSrc_T
      obtain ⟨h', hh', heq⟩ := hheSrc_T
      rw [← heq, (hS0_half h' hh').2.1]; exact ⟨hh', rfl⟩
    wr_set h := I.S0.eToH.getD heSrc 0
    have hh_props := hS0_half h hh_S0.1
    rw [hh_S0.2] at hh_props
    have hh_b := hS0_hb h hh_S0.1
    have hh_lt_2capTE : h < 2 * I.S0.capTE := by wr_omega
    have hheSrc_capE : heSrc < I.hg0.capE := lt_of_lt_of_le hheSrc_lt_eN0 hhg0V.edgeNext_le
    have hET := hAddrs.eToHP; have hHE := hAddrs.hEdgeP; have hTAL := hAddrs.teAdhLenP
    have hlenET := hinv.lenEToH
    have heToH_O : O.eToH.getD heSrc 0 = h := by
      rw [hinv.eToH_old heSrc hheSrc_lt_eN0, heToH0_C heSrc hheSrc_memC]
    have heToH_g : O.eToH[heSrc]'(by wr_omega) = h := by
      rw [← heToH_O, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
    have hte_lt_capTE : I.hEdge0.getD h 0 < I.S0.capTE := by rw [(hh0_t h hh_S0.1).1]; wr_omega
    have hte_g : I.hEdge0[h]'(by wr_omega) = I.hEdge0.getD h 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
    wr_set te := I.hEdge0.getD h 0
    have halen_g : I.teAdhLen0[te]'(by wr_omega) = I.teAdhLen0.getD te 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
    have halen_eq : I.teAdhLen0.getD te 0 = (I.S0.hg.toHGraph.inc heSrc).card := hh_props.2.2.2.1.symm
    have hms_sum : O.movedSum + (I.S0.hg.toHGraph.inc heSrc).card ≤
        (I.C.map fun e => (I.S0.hg.toHGraph.inc e).card).sum := by
      have hs := hsum_split i (le_of_lt hcond)
      rw [hdrop_eq, List.map_cons, List.sum_cons] at hs
      have := hinv.movedSum_eq; wr_omega
    sep_step -- heSrc := mem[cPtr + i]
    subst heSrc_1
    sep_step -- h := mem[eToHP + heSrc]
    dsimp only [heSrc] at heToH_g; rw [heToH_g] at hh_1; subst hh_1
    sep_step -- te := mem[hEdgeP + h]
    rw [hte_g] at hte_1; subst hte_1
    sep_step -- alen := mem[teAdhLenP + te]
    rw [halen_g, halen_eq] at halen; subst halen
    sep_step -- movedSum := movedSum + alen
    clear hET hHE hTAL heToH_g hte_g halen_g
    -- `parMoved := checkParP(parT, te, parMoved)`
    sep_step from (I.parT, te, O.parMoved)
    -- `heDst := addEdgeP(hgDescP)` (generalize `O.hg.addEdge` immediately!)
    have hOhgV := hinv.hg_valid
    have hOcapV := hinv.capV; have hOcapE := hinv.capE; have hOcapI := hinv.capI
    have hOeN := hinv.edgeNext; have hOiN := hinv.incNext
    have hOnum := hinv.numEdges; have hOtot := hinv.totalInc
    have hOeN_lt : O.hg.edgeNext < O.hg.capE := by wr_omega
    have hOnumW : O.hg.numEdges + 1 < 2 ^ w := by wr_omega
    have hA_d := hAddrs.hgDescP; have hA_h := hAddrs.hgHdrP
    have hA_eA := hAddrs.hgEActiveP; have hA_eS := hAddrs.hgESizeP; have hA_eH := hAddrs.hgEIncHeadP
    have hA_eA' : I.L.hgL.eActiveP + O.hg.capE < 2 ^ w := by wr_omega
    have hA_eS' : I.L.hgL.eSizeP + O.hg.capE < 2 ^ w := by wr_omega
    have hA_eH' : I.L.hgL.eIncHeadP + O.hg.capE < 2 ^ w := by wr_omega
    sep_step from (I.L.hgL, O.hg)
    have hdst_r : heDst = O.hg.edgeNext := by assumption
    clear hA_eA hA_eS hA_eH hA_eA' hA_eS' hA_eH'
    wr_set heDst := O.hg.edgeNext
    have haddF := hg_addEdge_fields O.hg
    have hhg1V : O.hg.addEdge.Valid := by assumption
    have hhg1_edges : O.hg.addEdge.toHGraph.edges = insert heDst O.hg.toHGraph.edges := by assumption
    have hhg1_inc_dst : O.hg.addEdge.toHGraph.inc heDst = ∅ := by assumption
    have hhg1_inc_other : ∀ e' ≠ heDst, O.hg.addEdge.toHGraph.inc e' = O.hg.toHGraph.inc e' := by assumption
    generalize O.hg.addEdge = hg1 at *
    have hne_SD : heSrc ≠ heDst := by wr_omega
    have hheSrc_in_1 : heSrc ∈ hg1.toHGraph.edges := by rw [hhg1_edges]; exact Finset.mem_insert_of_mem hheSrc_in_O
    have hheDst_in_1 : heDst ∈ hg1.toHGraph.edges := by rw [hhg1_edges]; exact Finset.mem_insert_self _ _
    have hheSrc_inc_1 : hg1.toHGraph.inc heSrc = I.S0.hg.toHGraph.inc heSrc := by
      rw [hhg1_inc_other heSrc hne_SD, hheSrc_inc_O]
    have hheSrc_card_1 : (hg1.toHGraph.inc heSrc).card = (I.S0.hg.toHGraph.inc heSrc).card := by rw [hheSrc_inc_1]
    -- Preconditions for `copyGlobP`
    have hsum_rem : ((I.C.take i).map fun e => (I.S0.hg.toHGraph.inc e).card).sum +
        (I.S0.hg.toHGraph.inc heSrc).card ≤ (I.C.map fun e => (I.S0.hg.toHGraph.inc e).card).sum := by
      have := hinv.movedSum_eq; wr_omega
    have hhg1_capV : hg1.capV = I.S0.hg.capV := by rw [haddF.1]; wr_omega
    have hhg1_capE : hg1.capE = I.S0.hg.capE := by rw [haddF.2.1]; wr_omega
    have hhg1_capI : hg1.capI = I.S0.hg.capI := by rw [haddF.2.2.1]; wr_omega
    have hhg1_incN : hg1.incNext + (hg1.toHGraph.inc heSrc).card ≤ hg1.capI := by
      rw [haddF.2.2.2.2.1, hheSrc_card_1, hhg1_capI]; wr_omega
    have hhg1_totW : hg1.totalInc + (hg1.toHGraph.inc heSrc).card < 2 ^ w := by
      rw [haddF.2.2.2.2.2.2.1, hheSrc_card_1]; wr_omega
    have hhg1_degW : ∀ lv < hg1.capV, hg1.vDeg.getD lv 0 + 1 < 2 ^ w := fun lv hlv => by
      rw [haddF.2.2.2.2.2.2.2]
      have h1 := hinv.vDeg_le lv (by wr_omega); have h2 := hdegW lv (by wr_omega); wr_omega
    have hvN_cap1 : O.vNext + (hg1.toHGraph.inc heSrc).card ≤ hg1.capV := by
      rw [hheSrc_card_1, hhg1_capV]; have := hinv.vN_hi; wr_omega
    have htc_cap1 : O.tLen + (hg1.toHGraph.inc heSrc).card ≤ O.touched.length := by
      rw [hheSrc_card_1, hinv.lenTC]; have := hinv.tL_hi; wr_omega
    have hvN_w1 : O.vNext + (hg1.toHGraph.inc heSrc).card + 1 < 2 ^ w := by
      rw [hheSrc_card_1]; have := hinv.vN_hi; wr_omega
    have htc_w1 : O.tLen + (hg1.toHGraph.inc heSrc).card < 2 ^ w := by
      rw [hheSrc_card_1]; have := hinv.tL_hi; wr_omega
    have hlenVG1 : O.vGlob.length = hg1.capV := by rw [hinv.lenVG, hhg1_capV, hcapV0]
    have hSrcB1 : ∀ lu ∈ hg1.toHGraph.inc heSrc, lu < O.vNext ∧ O.vGlob.getD lu 0 < O.gMark.length := by
      intro lu hlu; rw [hheSrc_inc_1] at hlu
      have ⟨hlt, hvg⟩ := hh_props.2.2.2.2.1 lu hlu
      have hlu_lt0 : lu < I.vNext0 := lt_of_lt_of_le hlt hvN0_ge
      refine ⟨lt_of_lt_of_le hlu_lt0 hinv.vN_lo, ?_⟩
      rw [hinv.vG_old lu hlu_lt0, hvG0_old lu hlt, hinv.lenGM]; exact hvg
    have hSrcInj1 : ∀ lu₁ ∈ hg1.toHGraph.inc heSrc, ∀ lu₂ ∈ hg1.toHGraph.inc heSrc,
        O.vGlob.getD lu₁ 0 = O.vGlob.getD lu₂ 0 → lu₁ = lu₂ := by
      intro lu₁ h1 lu₂ h2 heq; rw [hheSrc_inc_1] at h1 h2
      have hlt1 := (hh_props.2.2.2.2.1 lu₁ h1).1; have hlt2 := (hh_props.2.2.2.2.1 lu₂ h2).1
      rw [hinv.vG_old lu₁ (lt_of_lt_of_le hlt1 hvN0_ge), hvG0_old lu₁ hlt1,
          hinv.vG_old lu₂ (lt_of_lt_of_le hlt2 hvN0_ge), hvG0_old lu₂ hlt2] at heq
      exact hh_props.2.2.2.2.2 lu₁ h1 lu₂ h2 heq
    have hgM_inv1 : ∀ gx < O.gMark.length, 0 < O.gMark.getD gx 0 →
        O.gMark.getD gx 0 - 1 < O.vNext ∧ O.vGlob.getD (O.gMark.getD gx 0 - 1) 0 = gx := fun gx hgx hpos => by
      have h' := hinv.gM_inv gx (hinv.lenGM ▸ hgx) hpos; exact ⟨h'.2.1, h'.2.2⟩
    have htc_b1 : ∀ j < O.tLen, O.touched.getD j 0 < O.gMark.length := fun j hj => by
      rw [hinv.lenGM]; exact hinv.tc_b j hj
    have htc_nz1 : ∀ gx < O.gMark.length, O.gMark.getD gx 0 ≠ 0 → ∃ j < O.tLen, O.touched.getD j 0 = gx := fun gx hgx =>
      hinv.tc_nz gx (hinv.lenGM ▸ hgx)
    have hA_vD : I.L.hgL.vDegP + hg1.capV < 2 ^ w := hhg1_capV.symm ▸ hAddrs.hgVDegP
    have hA_vH : I.L.hgL.vIncHeadP + hg1.capV < 2 ^ w := hhg1_capV.symm ▸ hAddrs.hgVIncHeadP
    have hA_eS1 : I.L.hgL.eSizeP + hg1.capE < 2 ^ w := hhg1_capE.symm ▸ hAddrs.hgESizeP
    have hA_eH1 : I.L.hgL.eIncHeadP + hg1.capE < 2 ^ w := hhg1_capE.symm ▸ hAddrs.hgEIncHeadP
    have hA_iV : I.L.hgL.incVP + hg1.capI < 2 ^ w := hhg1_capI.symm ▸ hAddrs.hgIncVP
    have hA_iE : I.L.hgL.incEP + hg1.capI < 2 ^ w := hhg1_capI.symm ▸ hAddrs.hgIncEP
    have hA_viP : I.L.hgL.viPrevP + hg1.capI < 2 ^ w := hhg1_capI.symm ▸ hAddrs.hgViPrevP
    have hA_viN : I.L.hgL.viNextP + hg1.capI < 2 ^ w := hhg1_capI.symm ▸ hAddrs.hgViNextP
    have hA_eiN : I.L.hgL.eiNextP + hg1.capI < 2 ^ w := hhg1_capI.symm ▸ hAddrs.hgEiNextP
    have hA_vg : I.L.vGlobP + O.vGlob.length < 2 ^ w := by rw [hinv.lenVG, hcapV0]; exact hAddrs.vGlobP
    have hA_gm : I.L.gMarkP + O.gMark.length < 2 ^ w := by rw [hinv.lenGM]; exact hAddrs.gMarkP
    have hA_tc : tcP + O.touched.length < 2 ^ w := by rw [hinv.lenTC]; exact htcP
    sep_step from (I.L.hgL, hg1, O.vGlob, O.gMark, O.touched, heSrc, heDst, O.vNext, O.tLen)
    clear hA_vD hA_vH hA_eS1 hA_eH1 hA_iV hA_iE hA_viP hA_viN hA_eiN hA_vg hA_gm hA_tc
      hhg1_incN hhg1_totW hhg1_degW hvN_cap1 htc_cap1 hvN_w1 htc_w1 hlenVG1 hSrcB1 hSrcInj1 hgM_inv1 htc_b1 htc_nz1
    have hhg2V : S'.Valid := by assumption
    have hhg2_capV : S'.capV = hg1.capV := by assumption
    have hhg2_capE : S'.capE = hg1.capE := by assumption
    have hhg2_capI : S'.capI = hg1.capI := by assumption
    have hhg2_eN : S'.edgeNext = hg1.edgeNext := by assumption
    have hhg2_iN : S'.incNext = hg1.incNext + (hg1.toHGraph.inc heSrc).card := by assumption
    have hhg2_tot : S'.totalInc = hg1.totalInc + (hg1.toHGraph.inc heSrc).card := by assumption
    have hhg2_edges : S'.toHGraph.edges = hg1.toHGraph.edges := by assumption
    have hhg2_inc_other : ∀ e' ≠ heDst, S'.toHGraph.inc e' = hg1.toHGraph.inc e' := by assumption
    have hvDeg2 : ∀ v < hg1.capV, S'.vDeg.getD v 0 ≤ hg1.vDeg.getD v 0 + 1 := by assumption
    have hvG2_len : vGlob'.length = O.vGlob.length := by assumption
    have hgM2_len : gMark'.length = O.gMark.length := by assumption
    have htc2_len : touched'.length = O.touched.length := by assumption
    have hvN2_lo : O.vNext ≤ vNext' := by assumption
    have hvN2_hi : vNext' ≤ O.vNext + (hg1.toHGraph.inc heSrc).card := by assumption
    have htL2_lo : O.tLen ≤ tLen' := by assumption
    have htL2_hi : tLen' ≤ O.tLen + (hg1.toHGraph.inc heSrc).card := by assumption
    have hvG2_old : ∀ lv < O.vNext, vGlob'.getD lv 0 = O.vGlob.getD lv 0 := by assumption
    have hdst2_p : ∀ lv ∈ S'.toHGraph.inc heDst, lv < vNext' ∧ vGlob'.getD lv 0 < O.gMark.length ∧
        gMark'.getD (vGlob'.getD lv 0) 0 = lv + 1 := by assumption
    have hdst2_img : (S'.toHGraph.inc heDst).image (fun lv => vGlob'.getD lv 0) =
        (hg1.toHGraph.inc heSrc).image (fun lu => O.vGlob.getD lu 0) := by assumption
    have hgM2_mono : ∀ gx < O.gMark.length, 0 < O.gMark.getD gx 0 → gMark'.getD gx 0 = O.gMark.getD gx 0 := by assumption
    have hgM2_inv : ∀ gx < O.gMark.length, 0 < gMark'.getD gx 0 →
        gMark'.getD gx 0 - 1 < vNext' ∧ vGlob'.getD (gMark'.getD gx 0 - 1) 0 = gx := by assumption
    have hgM2_new : ∀ gx < O.gMark.length, O.gMark.getD gx 0 = 0 → 0 < gMark'.getD gx 0 →
        O.vNext ≤ gMark'.getD gx 0 - 1 ∧ ∃ lu ∈ hg1.toHGraph.inc heSrc, O.vGlob.getD lu 0 = gx := by assumption
    have htc2_b : ∀ j < tLen', touched'.getD j 0 < O.gMark.length := by assumption
    have htc2_nz : ∀ gx < O.gMark.length, gMark'.getD gx 0 ≠ 0 → ∃ j < tLen', touched'.getD j 0 = gx := by assumption
    sep_step -- vNext := mem[out2P]
    sep_step -- tLen := mem[out2P + 1]
    have hh_in_T : h ∈ O.slotsT := (hinv.slotsT_mem h).mpr (Or.inr ⟨hh_S0.1, by rw [hh_S0.2]; exact hheSrc_not_prev⟩)
    have hh_hNode : O.hNode.getD h 0 = I.t := by
      rw [hinv.hNode_eq h (by wr_omega), ite_eq_right (fun hc => hheSrc_not_prev (hh_S0.2 ▸ hc.2)), (hh0_t h hh_S0.1).2]
    have hlenNEH := hinv.lenNEH; have hlenHN := hinv.lenHN
    have hlenHP := hinv.lenHP; have hlenHX := hinv.lenHX
    have hA_nEH : I.L.nEdgeHeadP + O.nEdgeHead.length < 2 ^ w := hlenNEH.symm ▸ hAddrs.nEdgeHeadP
    have hA_hN : I.L.hNodeP + O.hNode.length < 2 ^ w := hlenHN.symm ▸ hAddrs.hNodeP
    have hA_hP : I.L.hPrevP + O.hPrev.length < 2 ^ w := hlenHP.symm ▸ hAddrs.hPrevP
    have hA_hX : I.L.hNextP + O.hNext.length < 2 ^ w := hlenHX.symm ▸ hAddrs.hNextP
    have hcapH_le_P : 2 * (I.teNew + 1) ≤ O.hPrev.length := by wr_omega
    have hcapH_le_X : 2 * (I.teNew + 1) ≤ O.hNext.length := by wr_omega
    have hdll_t_unl : ValidDLL (O.nEdgeHead.getD (O.hNode.getD h 0) 0) O.hPrev O.hNext (2 * (I.teNew + 1)) O.slotsT := by
      rw [hh_hNode]; exact hinv.dll_t
    sep_step from (O.nEdgeHead, O.hNode, O.hPrev, O.hNext, 2 * (I.teNew + 1), h, O.slotsT)
    have hneh1_len : nEdgeHead'.length = O.nEdgeHead.length := by assumption
    have hhP1_len : hPrev'.length = O.hPrev.length := by assumption
    have hhX1_len : hNext'.length = O.hNext.length := by assumption
    have hdll_t_1 : ValidDLL (nEdgeHead'.getD (O.hNode.getD h 0) 0) hPrev' hNext' (2 * (I.teNew + 1)) (O.slotsT.erase h) := by assumption
    have hneh1_o : ∀ t' ≠ O.hNode.getD h 0, nEdgeHead'.getD t' 0 = O.nEdgeHead.getD t' 0 := by assumption
    have hpx1_o : ∀ x ∉ O.slotsT, hPrev'.getD x 0 = O.hPrev.getD x 0 ∧ hNext'.getD x 0 = O.hNext.getD x 0 := by assumption
    have hh_not_TC : h ∉ O.slotsTC := by
      rw [hinv.slotsTC_mem]; rintro (heq | ⟨_, heC⟩)
      · have hlt : h < 2 * I.teNew := hh_b.1
        rw [heq] at hlt
        exact Nat.not_lt_of_ge (Nat.le_succ (2 * I.teNew)) hlt
      · exact hheSrc_not_prev (hh_S0.2 ▸ heC)
    have hdisj_T_TC : ∀ x ∈ O.slotsTC, x ∉ O.slotsT := fun x hx hxt => by
      rw [hinv.slotsTC_mem] at hx; rw [hinv.slotsT_mem] at hxt
      rcases hx with rfl | ⟨hxS, hxC⟩ <;> rcases hxt with h0 | ⟨hxtS, hnot⟩
      · exact Nat.succ_ne_self (2 * I.teNew) h0
      · exact Nat.not_lt_of_ge (Nat.le_succ (2 * I.teNew)) (hS0_hb _ hxtS).1
      · exact Nat.lt_irrefl (2 * I.teNew) (h0 ▸ (hS0_hb _ hxS).1)
      · exact hnot hxC
    have hdll_tC_1 : ValidDLL (nEdgeHead'.getD I.tC 0) hPrev' hNext' (2 * (I.teNew + 1)) O.slotsTC := by
      rw [hneh1_o I.tC (by rw [hh_hNode]; exact ht_ne_tC.symm)]
      exact validDLL_congr hinv.dll_tC (fun x hx => (hpx1_o x (hdisj_T_TC x hx)).1) (fun x hx => (hpx1_o x (hdisj_T_TC x hx)).2)
    have hA_nEH1 : I.L.nEdgeHeadP + nEdgeHead'.length < 2 ^ w := hneh1_len.symm ▸ hA_nEH
    have hA_hP1 : I.L.hPrevP + hPrev'.length < 2 ^ w := hhP1_len.symm ▸ hA_hP
    have hA_hX1 : I.L.hNextP + hNext'.length < 2 ^ w := hhX1_len.symm ▸ hA_hX
    sep_step from (nEdgeHead', O.hNode, hPrev', hNext', 2 * (I.teNew + 1), I.tC, h, O.slotsTC)
    clear hA_nEH hA_hN hA_hP hA_hX hA_nEH1 hA_hP1 hA_hX1 hdll_t_unl hdll_tC_1
    have hneh2_len : nEdgeHead'_1.length = nEdgeHead'.length := by assumption
    have hhN2_eq : hNode' = O.hNode.set h I.tC := by assumption
    have hhP2_len : hPrev'_1.length = hPrev'.length := by assumption
    have hhX2_len : hNext'_1.length = hNext'.length := by assumption
    have hdll_tC_2 : ValidDLL (nEdgeHead'_1.getD I.tC 0) hPrev'_1 hNext'_1 (2 * (I.teNew + 1)) (h :: O.slotsTC) := by assumption
    have hneh2_o : ∀ t' ≠ I.tC, nEdgeHead'_1.getD t' 0 = nEdgeHead'.getD t' 0 := by assumption
    have hpx2_o : ∀ x, x ≠ h → x ∉ O.slotsTC → hPrev'_1.getD x 0 = hPrev'.getD x 0 ∧ hNext'_1.getD x 0 = hNext'.getD x 0 := by assumption
    have hlenHTE := hinv.lenHTE; have hlenMO := hinv.lenMO
    have hA_hTE := hAddrs.hTorsoEP; have hA_eT := hAddrs.eToHP
    have hheDst_capE : heDst < O.eToH.length := by wr_omega
    sep_step; sep_step; sep_step
    clear hA_hTE hA_eT
    have hheSrc_in_2 : heSrc ∈ S'.toHGraph.edges := hhg2_edges ▸ hheSrc_in_1
    have hheSrc_inc_2 : S'.toHGraph.inc heSrc = I.S0.hg.toHGraph.inc heSrc := by
      rw [hhg2_inc_other heSrc hne_SD, hheSrc_inc_1]
    have hheSrc_card_2 : (S'.toHGraph.inc heSrc).card = (I.S0.hg.toHGraph.inc heSrc).card := by rw [hheSrc_inc_2]
    have hA_vD2 : I.L.hgL.vDegP + S'.capV < 2 ^ w := by rw [hhg2_capV, hhg1_capV]; exact hAddrs.hgVDegP
    have hA_vH2 : I.L.hgL.vIncHeadP + S'.capV < 2 ^ w := by rw [hhg2_capV, hhg1_capV]; exact hAddrs.hgVIncHeadP
    have hA_eA2 : I.L.hgL.eActiveP + S'.capE < 2 ^ w := by rw [hhg2_capE, hhg1_capE]; exact hAddrs.hgEActiveP
    have hA_eS2 : I.L.hgL.eSizeP + S'.capE < 2 ^ w := by rw [hhg2_capE, hhg1_capE]; exact hAddrs.hgESizeP
    have hA_eH2 : I.L.hgL.eIncHeadP + S'.capE < 2 ^ w := by rw [hhg2_capE, hhg1_capE]; exact hAddrs.hgEIncHeadP
    have hA_iV2 : I.L.hgL.incVP + S'.capI < 2 ^ w := by rw [hhg2_capI, hhg1_capI]; exact hAddrs.hgIncVP
    have hA_viP2 : I.L.hgL.viPrevP + S'.capI < 2 ^ w := by rw [hhg2_capI, hhg1_capI]; exact hAddrs.hgViPrevP
    have hA_viN2 : I.L.hgL.viNextP + S'.capI < 2 ^ w := by rw [hhg2_capI, hhg1_capI]; exact hAddrs.hgViNextP
    have hA_eiN2 : I.L.hgL.eiNextP + S'.capI < 2 ^ w := by rw [hhg2_capI, hhg1_capI]; exact hAddrs.hgEiNextP
    sep_step from (I.L.hgL, S', heSrc)
    clear hA_d hA_h hA_vD2 hA_vH2 hA_eA2 hA_eS2 hA_eH2 hA_iV2 hA_viP2 hA_viN2 hA_eiN2
    have hdelF := hg_delEdge_fields hhg2V hheSrc_in_2
    have hhg3V : (S'.delEdge heSrc).Valid := by assumption
    have hhg3_edges : (S'.delEdge heSrc).toHGraph.edges = S'.toHGraph.edges.erase heSrc := by assumption
    have hhg3_inc_other : ∀ e' ≠ heSrc, (S'.delEdge heSrc).toHGraph.inc e' = S'.toHGraph.inc e' := by assumption
    generalize S'.delEdge heSrc = hg3 at *
    have hinv_next := splitLoop_step hpre_save hinv hcond rfl rfl rfl rfl
      hhg1V haddF.1 haddF.2.1 haddF.2.2.1 haddF.2.2.2.1 haddF.2.2.2.2.1 haddF.2.2.2.2.2.1
      haddF.2.2.2.2.2.2.1 haddF.2.2.2.2.2.2.2 hhg1_edges hhg1_inc_other
      hhg2V hhg2_capV hhg2_capE hhg2_capI hhg2_eN hhg2_iN hhg2_tot hhg2_edges hhg2_inc_other hvDeg2
      hvG2_len hgM2_len htc2_len hvN2_lo hvN2_hi htL2_lo htL2_hi hvG2_old hdst2_p hdst2_img
      hgM2_mono hgM2_inv hgM2_new htc2_b htc2_nz
      hneh2_len hneh1_len hhN2_eq hhP2_len hhP1_len hhX2_len hhX1_len hdll_t_1 hdll_tC_2
      hneh1_o hneh2_o hpx1_o hpx2_o
      hhg3V hdelF.1 hdelF.2.1 hdelF.2.2.1 hdelF.2.2.2.1 hdelF.2.2.2.2.1 hdelF.2.2.2.2.2.1
      hdelF.2.2.2.2.2.2.1 hdelF.2.2.2.2.2.2.2.2 hhg3_edges hhg3_inc_other
    have hcost_step :
        650 * ((I.C.drop i).map fun e => (I.S0.hg.toHGraph.inc e).card + 1).sum + 80 ≥
        650 * ((I.C.drop (i + 1)).map fun e => (I.S0.hg.toHGraph.inc e).card + 1).sum + 80 +
        (320 * (hg1.toHGraph.inc heSrc).card + 180 * (S'.toHGraph.inc heSrc).card + 648) := by
      rw [hdrop_eq, List.map_cons, List.sum_cons, hheSrc_card_1, hheSrc_card_2]; wr_omega
    have hms_eq : movedSum = O.movedSum + (I.S0.hg.toHGraph.inc heSrc).card := by assumption
    have hpm_eq : parMoved = if 0 < I.parT ∧ te = I.parT then 1 else O.parMoved := by assumption
    -- A small context keeps the side conditions of the last step fast.
    clear * - hinv_next hcost_step hcond hms_eq hpm_eq hdst_r hheSrc_card_1 hheSrc_card_2
    refine se_loopPost_at ⟨i + 1,
      ⟨hg3, vGlob', gMark', O.eToH.set heDst h, nEdgeHead'_1, hNode', hPrev'_1, hNext'_1,
       O.hTorsoE.set h heDst, touched', O.mapOut.set i heDst, vNext', tLen',
       O.movedSum + (I.S0.hg.toHGraph.inc heSrc).card,
       if 0 < I.parT ∧ te = I.parT then 1 else O.parMoved,
       O.slotsT.erase h, h :: O.slotsTC⟩,
      heSrc, h, te, (I.S0.hg.toHGraph.inc heSrc).card, heDst, 0⟩ ?_
    sep_step
  · -- Loop exit: `i = I.C.length`
    have hieq : i = I.C.length := by have := hinv.hi; wr_omega
    subst i
    sep_step; sep_step; sep_step; sep_step
    sep_run
  · -- Initial credit check
    simp only [edgeSetWork, List.drop_zero]; wr_omega
  · -- Initial `SplitLoopInv I 0 O0`
    refine ⟨Nat.zero_le _, hhg0V, rfl, rfl, rfl, by dsimp only [O0]; simp, by dsimp only [O0]; simp, rfl, rfl,
      fun _ _ => by dsimp only [O0]; simp, hlenVG0, hlenGM0, hlenET0, hlenNEH0, hlenHN0, hlenHP0, hlenHX0, hlenHTE0,
      rfl, rfl, le_refl _, by dsimp only [O0]; simp, le_refl _, by dsimp only [O0]; simp,
      fun _ _ => rfl, hgM0_inv, htc0_b, htc0_nz,
      by dsimp only [O0]; simp, by dsimp only [O0]; simp, hdllT0, hdllTC0,
      fun h => by dsimp only [O0]; simp [hslT0], fun h => by dsimp only [O0]; simp [hslTC0],
      fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun h _ => by dsimp only [O0]; simp,
      fun he => by dsimp only [O0]; simp, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun j hj => by wr_omega, hNewTC_p⟩


end MinorDecomp
