module

public import MinorDecomp.Lean.SBDSplitHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# One step of the move loop of a single split (Korhonen, Lemma 8.2)

`splitLoop_step`: one iteration of `sbdSplitMoveLoop` (`SBDSplitHelpers.lean`), which moves one
hyperedge of `C` from `torso(t)` to `torso(t_C)`, keeps the loop invariant `SplitLoopInv`. This is
the pure part of the proof of `sbdSplitMoveLoop_meets` (`SBDSplitMoveLoop.lean`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- One step of the loop of `sbdSplitMoveLoop` keeps the loop invariant `SplitLoopInv`. -/
lemma splitLoop_step {w : ℕ} {I : SplitLoopIn} {i : ℕ} {O : SplitLoopOut}
    (hpre : splitLoopPre w I) (hinv : SplitLoopInv I i O) (hi_lt : i < I.C.length)
    {heSrc h te heDst : ℕ}
    (hheSrc_def : heSrc = I.C[i]'hi_lt)
    (hh_def : h = I.S0.eToH.getD heSrc 0)
    (hte_def : te = I.hEdge0.getD h 0)
    (hheDst_def : heDst = O.hg.edgeNext)
    {hg1 hg2 hg3 : HGState} {vGlob' gMark' touched' : List ℕ} {vNext' tLen' : ℕ}
    {nEdgeHead' hPrev' hNext' nEdgeHead'_1 hNode' hPrev'_1 hNext'_1 : List ℕ}
    -- `addEdge` (`hg1` vs `O.hg`)
    (hhg1V : hg1.Valid)
    (hhg1_capV : hg1.capV = O.hg.capV) (hhg1_capE : hg1.capE = O.hg.capE) (hhg1_capI : hg1.capI = O.hg.capI)
    (hhg1_eN : hg1.edgeNext = O.hg.edgeNext + 1) (hhg1_iN : hg1.incNext = O.hg.incNext)
    (hhg1_num : hg1.numEdges = O.hg.numEdges + 1) (hhg1_tot : hg1.totalInc = O.hg.totalInc)
    (hhg1_vDeg : hg1.vDeg = O.hg.vDeg)
    (hhg1_edges : hg1.toHGraph.edges = insert heDst O.hg.toHGraph.edges)
    (hhg1_inc_other : ∀ e' ≠ heDst, hg1.toHGraph.inc e' = O.hg.toHGraph.inc e')
    -- `copyGlob` (`hg2` vs `hg1`)
    (hhg2V : hg2.Valid)
    (hhg2_capV : hg2.capV = hg1.capV) (hhg2_capE : hg2.capE = hg1.capE) (hhg2_capI : hg2.capI = hg1.capI)
    (hhg2_eN : hg2.edgeNext = hg1.edgeNext)
    (hhg2_iN : hg2.incNext = hg1.incNext + (hg1.toHGraph.inc heSrc).card)
    (hhg2_tot : hg2.totalInc = hg1.totalInc + (hg1.toHGraph.inc heSrc).card)
    (hhg2_edges : hg2.toHGraph.edges = hg1.toHGraph.edges)
    (hhg2_inc_other : ∀ e' ≠ heDst, hg2.toHGraph.inc e' = hg1.toHGraph.inc e')
    (hvDeg2 : ∀ v < hg1.capV, hg2.vDeg.getD v 0 ≤ hg1.vDeg.getD v 0 + 1)
    (hvG2_len : vGlob'.length = O.vGlob.length) (hgM2_len : gMark'.length = O.gMark.length)
    (htc2_len : touched'.length = O.touched.length)
    (hvN2_lo : O.vNext ≤ vNext') (hvN2_hi : vNext' ≤ O.vNext + (hg1.toHGraph.inc heSrc).card)
    (htL2_lo : O.tLen ≤ tLen') (htL2_hi : tLen' ≤ O.tLen + (hg1.toHGraph.inc heSrc).card)
    (hvG2_old : ∀ lv < O.vNext, vGlob'.getD lv 0 = O.vGlob.getD lv 0)
    (hdst2_p : ∀ lv ∈ hg2.toHGraph.inc heDst, lv < vNext' ∧ vGlob'.getD lv 0 < O.gMark.length ∧
      gMark'.getD (vGlob'.getD lv 0) 0 = lv + 1)
    (hdst2_img : (hg2.toHGraph.inc heDst).image (fun lv => vGlob'.getD lv 0) =
      (hg1.toHGraph.inc heSrc).image (fun lu => O.vGlob.getD lu 0))
    (hgM2_mono : ∀ gx < O.gMark.length, 0 < O.gMark.getD gx 0 → gMark'.getD gx 0 = O.gMark.getD gx 0)
    (hgM2_inv : ∀ gx < O.gMark.length, 0 < gMark'.getD gx 0 →
      gMark'.getD gx 0 - 1 < vNext' ∧ vGlob'.getD (gMark'.getD gx 0 - 1) 0 = gx)
    (hgM2_new : ∀ gx < O.gMark.length, O.gMark.getD gx 0 = 0 → 0 < gMark'.getD gx 0 →
      O.vNext ≤ gMark'.getD gx 0 - 1 ∧ ∃ lu ∈ hg1.toHGraph.inc heSrc, O.vGlob.getD lu 0 = gx)
    (htc2_b : ∀ j < tLen', touched'.getD j 0 < O.gMark.length)
    (htc2_nz : ∀ gx < O.gMark.length, gMark'.getD gx 0 ≠ 0 → ∃ j < tLen', touched'.getD j 0 = gx)
    -- Unlink / Link
    (hneh2_len : nEdgeHead'_1.length = nEdgeHead'.length)
    (hneh1_len : nEdgeHead'.length = O.nEdgeHead.length)
    (hhN2_eq : hNode' = O.hNode.set h I.tC)
    (hhP2_len : hPrev'_1.length = hPrev'.length) (hhP1_len : hPrev'.length = O.hPrev.length)
    (hhX2_len : hNext'_1.length = hNext'.length) (hhX1_len : hNext'.length = O.hNext.length)
    (hdll_t_1 : ValidDLL (nEdgeHead'.getD (O.hNode.getD h 0) 0) hPrev' hNext' (2 * (I.teNew + 1)) (O.slotsT.erase h))
    (hdll_tC_2 : ValidDLL (nEdgeHead'_1.getD I.tC 0) hPrev'_1 hNext'_1 (2 * (I.teNew + 1)) (h :: O.slotsTC))
    (hneh1_o : ∀ t' ≠ O.hNode.getD h 0, nEdgeHead'.getD t' 0 = O.nEdgeHead.getD t' 0)
    (hneh2_o : ∀ t' ≠ I.tC, nEdgeHead'_1.getD t' 0 = nEdgeHead'.getD t' 0)
    (hpx1_o : ∀ x ∉ O.slotsT, hPrev'.getD x 0 = O.hPrev.getD x 0 ∧ hNext'.getD x 0 = O.hNext.getD x 0)
    (hpx2_o : ∀ x, x ≠ h → x ∉ O.slotsTC → hPrev'_1.getD x 0 = hPrev'.getD x 0 ∧ hNext'_1.getD x 0 = hNext'.getD x 0)
    -- `delEdge` (`hg3` vs `hg2`)
    (hhg3V : hg3.Valid)
    (hhg3_capV : hg3.capV = hg2.capV) (hhg3_capE : hg3.capE = hg2.capE) (hhg3_capI : hg3.capI = hg2.capI)
    (hhg3_eN : hg3.edgeNext = hg2.edgeNext) (hhg3_iN : hg3.incNext = hg2.incNext)
    (hhg3_num : hg3.numEdges = hg2.numEdges - 1)
    (hhg3_tot : hg3.totalInc = hg2.totalInc - (hg2.toHGraph.inc heSrc).card)
    (hhg3_vDeg : ∀ v < hg2.capV, hg3.vDeg.getD v 0 ≤ hg2.vDeg.getD v 0)
    (hhg3_edges : hg3.toHGraph.edges = hg2.toHGraph.edges.erase heSrc)
    (hhg3_inc_other : ∀ e' ≠ heSrc, hg3.toHGraph.inc e' = hg2.toHGraph.inc e') :
    SplitLoopInv I (i + 1)
      ⟨hg3, vGlob', gMark', O.eToH.set heDst h, nEdgeHead'_1, hNode', hPrev'_1, hNext'_1,
       O.hTorsoE.set h heDst, touched', O.mapOut.set i heDst, vNext', tLen',
       O.movedSum + (I.S0.hg.toHGraph.inc heSrc).card,
       if 0 < I.parT ∧ te = I.parT then 1 else O.parMoved,
       O.slotsT.erase h, h :: O.slotsTC⟩ := by
  subst heSrc h te heDst
  obtain ⟨hSt0, ht_lt, ht_act, ht_int, htC_eq, htC_cap, ht_ne_tC, hteN_eq, hteN_cap,
    hCnd, hCsub, hS0_half, hS0_hb, hS0_hnd,
    hhg0V, hcapV0, hcapE0, hcapI0, hC_hg0, hNewTC_mem, hNewTC_notC, hNewTC_p,
    hvN0_ge, hvG0_old, hgM0_inv, htc0_b, htc0_nz,
    hlenVG0, hlenGM0, hlenET0, hlenNEH0, hlenHN0, hlenHP0, hlenHX0, hlenHTE0, hlenTAL0, hlenHE0,
    heToH0_C, hh0_t, hdllT0, hdllTC0, hslT0, hslTC0, hCaps, _⟩ := hpre
  wr_set heSrc := I.C[i]'hi_lt
  wr_set h := I.S0.eToH.getD heSrc 0
  wr_set te := I.hEdge0.getD h 0
  wr_set heDst := O.hg.edgeNext
  have hheSrc_memC : heSrc ∈ I.C := List.getElem_mem hi_lt
  have hheSrc_getD : I.C.getD i 0 = heSrc := by
    dsimp only [heSrc]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; rfl
  have htake_eq : I.C.take (i + 1) = I.C.take i ++ [heSrc] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
  have hheSrc_not_prev : heSrc ∉ I.C.take i := fun hm => by
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
    have hji : j < i := by rw [List.length_take] at hj; wr_omega
    rw [List.getElem_take] at hjeq
    have := (List.nodup_iff_injective_getElem.mp hCnd) (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨i, hi_lt⟩)
      (by simpa [heSrc] using hjeq)
    have : j = i := congrArg Fin.val this; wr_omega
  have hheSrc_hg0 := hC_hg0 heSrc hheSrc_memC
  have hheDst_eq : heDst = I.hg0.edgeNext + i := hinv.edgeNext
  have hne_SD : heSrc ≠ heDst := by have := hheSrc_hg0.2.1; wr_omega
  have hheSrc_inc_O : O.hg.toHGraph.inc heSrc = I.S0.hg.toHGraph.inc heSrc := by
    rw [hinv.inc_old heSrc hheSrc_hg0.1 hheSrc_not_prev, hheSrc_hg0.2.2]
  have hheSrc_inc_1 : hg1.toHGraph.inc heSrc = I.S0.hg.toHGraph.inc heSrc := by
    rw [hhg1_inc_other heSrc hne_SD, hheSrc_inc_O]
  have hheSrc_card_1 : (hg1.toHGraph.inc heSrc).card = (I.S0.hg.toHGraph.inc heSrc).card := by rw [hheSrc_inc_1]
  have hheSrc_inc_2 : hg2.toHGraph.inc heSrc = I.S0.hg.toHGraph.inc heSrc := by
    rw [hhg2_inc_other heSrc hne_SD, hheSrc_inc_1]
  have hheSrc_card_2 : (hg2.toHGraph.inc heSrc).card = (I.S0.hg.toHGraph.inc heSrc).card := by rw [hheSrc_inc_2]
  have hh_S0 : h ∈ I.S0.nodeHalfEdges I.t ∧ I.S0.hTorsoE.getD h 0 = heSrc := by
    have hT := hCsub heSrc hheSrc_memC
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hT
    obtain ⟨h', hh', heq⟩ := hT
    have : h = h' := by dsimp only [h]; rw [← heq]; exact (hS0_half h' hh').2.1
    rw [this]; exact ⟨hh', heq⟩
  have hh_props := hS0_half h hh_S0.1
  rw [hh_S0.2] at hh_props
  have hh_b := hS0_hb h hh_S0.1
  have hh_lt_2capTE : h < 2 * I.S0.capTE := by wr_omega
  have hh_hNode : O.hNode.getD h 0 = I.t := by
    rw [hinv.hNode_eq h (by wr_omega), ite_eq_right (fun hc => hheSrc_not_prev (hh_S0.2 ▸ hc.2)), (hh0_t h hh_S0.1).2]
  have hdisj_T_TC : ∀ x ∈ O.slotsTC, x ∉ O.slotsT := fun x hx hxt => by
    rw [hinv.slotsTC_mem] at hx; rw [hinv.slotsT_mem] at hxt
    rcases hx with rfl | ⟨hxS, hxC⟩ <;> rcases hxt with h0 | ⟨hxtS, hnot⟩
    · exact Nat.succ_ne_self (2 * I.teNew) h0
    · exact Nat.not_lt_of_ge (Nat.le_succ (2 * I.teNew)) (hS0_hb _ hxtS).1
    · exact Nat.lt_irrefl (2 * I.teNew) (h0 ▸ (hS0_hb _ hxS).1)
    · exact hnot hxC
  have hsum_take_succ : ((I.C.take (i + 1)).map fun e => (I.S0.hg.toHGraph.inc e).card).sum =
      ((I.C.take i).map fun e => (I.S0.hg.toHGraph.inc e).card).sum + (I.S0.hg.toHGraph.inc heSrc).card := by
    rw [htake_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hhg2_num : hg2.numEdges = hg1.numEdges := by
    rw [hhg2V.numEdges_eq, hhg2_edges, ← hhg1V.numEdges_eq]
  have hOcapV := hinv.capV; have hOcapE := hinv.capE; have hOcapI := hinv.capI
  have hOeN := hinv.edgeNext; have hOiN := hinv.incNext
  have hOnum := hinv.numEdges; have hOtot := hinv.totalInc
  have hlenET := hinv.lenEToH; have hlenNEH := hinv.lenNEH; have hlenHN := hinv.lenHN
  have hlenHP := hinv.lenHP; have hlenHX := hinv.lenHX; have hlenHTE := hinv.lenHTE; have hlenMO := hinv.lenMO
  have hheDst_capE : heDst < O.eToH.length := by have := hCaps.2.1; wr_omega
  have hheSrc_card_1' : (hg1.toHGraph.inc (I.C[i]'hi_lt)).card = (I.S0.hg.toHGraph.inc heSrc).card := hheSrc_card_1
  refine ⟨by wr_omega, hhg3V,
    hhg3_capV.trans (hhg2_capV.trans (hhg1_capV.trans hOcapV)),
    hhg3_capE.trans (hhg2_capE.trans (hhg1_capE.trans hOcapE)),
    hhg3_capI.trans (hhg2_capI.trans (hhg1_capI.trans hOcapI)),
    by rw [hhg3_eN, hhg2_eN, hhg1_eN]; wr_omega,
    by rw [hhg3_iN, hhg2_iN, hhg1_iN, hheSrc_card_1', hsum_take_succ]; wr_omega,
    by rw [hhg3_num, hhg2_num, hhg1_num]; wr_omega,
    by rw [hhg3_tot, hhg2_tot, hhg1_tot, hheSrc_card_2, hheSrc_card_1]; wr_omega,
    fun v hv => le_trans (hhg3_vDeg v (by rw [hhg2_capV, hhg1_capV, hOcapV]; exact hv))
      (le_trans (hvDeg2 v (by rw [hhg1_capV, hOcapV]; exact hv)) (by rw [hhg1_vDeg]; have := hinv.vDeg_le v hv; wr_omega)),
    by rw [hvG2_len, hinv.lenVG], by rw [hgM2_len, hinv.lenGM],
    by simp [hlenET], by rw [hneh2_len, hneh1_len, hlenNEH],
    by rw [hhN2_eq]; simp [hlenHN], by rw [hhP2_len, hhP1_len, hlenHP],
    by rw [hhX2_len, hhX1_len, hlenHX], by simp [hlenHTE],
    by rw [htc2_len, hinv.lenTC], by simp [hlenMO],
    le_trans hinv.vN_lo hvN2_lo,
    calc vNext' ≤ O.vNext + (I.S0.hg.toHGraph.inc heSrc).card := hheSrc_card_1' ▸ hvN2_hi
      _ ≤ (I.vNext0 + ((I.C.take i).map fun e => (I.S0.hg.toHGraph.inc e).card).sum) +
            (I.S0.hg.toHGraph.inc heSrc).card := Nat.add_le_add_right hinv.vN_hi _
      _ = I.vNext0 + ((I.C.take (i + 1)).map fun e => (I.S0.hg.toHGraph.inc e).card).sum := by
            rw [hsum_take_succ, Nat.add_assoc],
    le_trans hinv.tL_lo htL2_lo,
    calc tLen' ≤ O.tLen + (I.S0.hg.toHGraph.inc heSrc).card := hheSrc_card_1' ▸ htL2_hi
      _ ≤ (I.tLen0 + ((I.C.take i).map fun e => (I.S0.hg.toHGraph.inc e).card).sum) +
            (I.S0.hg.toHGraph.inc heSrc).card := Nat.add_le_add_right hinv.tL_hi _
      _ = I.tLen0 + ((I.C.take (i + 1)).map fun e => (I.S0.hg.toHGraph.inc e).card).sum := by
            rw [hsum_take_succ, Nat.add_assoc],
    fun lv hlv => by rw [hvG2_old lv (lt_of_lt_of_le hlv hinv.vN_lo), hinv.vG_old lv hlv],
    fun gx hgx hpos => ?_,
    fun j hj => by have := htc2_b j hj; rwa [hinv.lenGM] at this,
    fun gx hgx hne => htc2_nz gx (hinv.lenGM.symm ▸ hgx) hne,
    by rw [hsum_take_succ, hinv.movedSum_eq],
    ?_, ?_, hdll_tC_2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hinv2 := hgM2_inv gx (hinv.lenGM.symm ▸ hgx) hpos
    refine ⟨?_, hinv2.1, hinv2.2⟩
    by_cases h0 : O.gMark.getD gx 0 = 0
    · have hn := (hgM2_new gx (hinv.lenGM.symm ▸ hgx) h0 hpos).1
      exact le_trans (le_trans hvN0_ge hinv.vN_lo) hn
    · rw [hgM2_mono gx (hinv.lenGM.symm ▸ hgx) (by wr_omega)]
      exact (hinv.gM_inv gx hgx (by wr_omega)).1
  · dsimp only; rw [hinv.parMoved_eq]
    have hiff_ex : (0 < I.parT ∧ ∃ e ∈ I.C.take (i + 1), I.hEdge0.getD (I.S0.eToH.getD e 0) 0 = I.parT) ↔
        (0 < I.parT ∧ te = I.parT) ∨ (0 < I.parT ∧ ∃ e ∈ I.C.take i, I.hEdge0.getD (I.S0.eToH.getD e 0) 0 = I.parT) := by
      rw [htake_eq]; simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨hp, e, he | rfl, hte'⟩
        · exact Or.inr ⟨hp, e, he, hte'⟩
        · exact Or.inl ⟨hp, hte'⟩
      · rintro (⟨hp, hte'⟩ | ⟨hp, e, he, hte'⟩)
        · exact ⟨hp, heSrc, Or.inr rfl, hte'⟩
        · exact ⟨hp, e, Or.inl he, hte'⟩
    by_cases hc1 : 0 < I.parT ∧ te = I.parT
    · rw [ite_eq_left hc1, ite_eq_left (hiff_ex.mpr (Or.inl hc1))]
    · rw [ite_eq_right hc1]
      by_cases hc2 : 0 < I.parT ∧ ∃ e ∈ I.C.take i, I.hEdge0.getD (I.S0.eToH.getD e 0) 0 = I.parT
      · rw [ite_eq_left hc2, ite_eq_left (hiff_ex.mpr (Or.inr hc2))]
      · rw [ite_eq_right hc2, ite_eq_right (fun hm => by rcases hiff_ex.mp hm with h1 | h2; exact hc1 h1; exact hc2 h2)]
  · dsimp only; rw [hneh2_o I.t ht_ne_tC, ← hh_hNode]
    refine validDLL_congr hdll_t_1 ?_ ?_
    · intro x hx
      have hmem := (List.Nodup.mem_erase_iff hinv.dll_t.nodup).mp hx
      exact (hpx2_o x hmem.1 (fun htc => hdisj_T_TC x htc hmem.2)).1
    · intro x hx
      have hmem := (List.Nodup.mem_erase_iff hinv.dll_t.nodup).mp hx
      exact (hpx2_o x hmem.1 (fun htc => hdisj_T_TC x htc hmem.2)).2
  · intro x; dsimp only
    rw [List.Nodup.mem_erase_iff hinv.dll_t.nodup, hinv.slotsT_mem, htake_eq]
    simp only [List.mem_append, List.mem_singleton, not_or]
    constructor
    · rintro ⟨hne, rfl | ⟨hxS, hxnot⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxS, hxnot, fun heq => hne (by have h1 := (hS0_half x hxS).2.1; rw [heq] at h1; exact h1.symm)⟩
    · rintro (rfl | ⟨hxS, hxnot, hne_e⟩)
      · exact ⟨by wr_omega, Or.inl rfl⟩
      · exact ⟨fun heq => hne_e (heq ▸ hh_S0.2), Or.inr ⟨hxS, hxnot⟩⟩
  · intro x; dsimp only
    rw [List.mem_cons, hinv.slotsTC_mem, htake_eq]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | rfl | ⟨hxS, hxC⟩)
      · exact Or.inr ⟨hh_S0.1, Or.inr hh_S0.2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxS, Or.inl hxC⟩
    · rintro (rfl | ⟨hxS, hxC | heq⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hxS, hxC⟩)
      · left; have h1 := (hS0_half x hxS).2.1; rw [heq] at h1; exact h1.symm
  · intro x hxt hxc
    rw [hneh2_o x hxc, hneh1_o x (by rw [hh_hNode]; exact hxt), hinv.neh_other x hxt hxc]
  · intro x hxT hxTC
    have hnotT : x ∉ O.slotsT := fun hm => by
      rw [hinv.slotsT_mem] at hm; rw [hslT0] at hxT
      rcases hm with rfl | ⟨hS, _⟩; exact hxT (Or.inl rfl); exact hxT (Or.inr hS)
    have hnotTC : x ∉ O.slotsTC := fun hm => by
      rw [hinv.slotsTC_mem] at hm; rw [hslT0] at hxT; rw [hslTC0] at hxTC
      rcases hm with rfl | ⟨hS, _⟩; exact hxTC rfl; exact hxT (Or.inr hS)
    have hne_h : x ≠ h := fun heq => hxT ((hslT0 x).mpr (Or.inr (heq ▸ hh_S0.1)))
    exact ⟨by rw [(hpx2_o x hne_h hnotTC).1, (hpx1_o x hnotT).1, (hinv.hp_other x hxT hxTC).1],
           by rw [(hpx2_o x hne_h hnotTC).2, (hpx1_o x hnotT).2, (hinv.hp_other x hxT hxTC).2]⟩
  · intro x hx; dsimp only
    rw [hhN2_eq, htake_eq]; simp only [List.mem_append, List.mem_singleton]
    by_cases hxh : x = h
    · subst x
      rw [hg_getD_set_self (by wr_omega), ite_eq_left ⟨hh_S0.1, Or.inr hh_S0.2⟩]
    · rw [hg_getD_set_ne (Ne.symm hxh), hinv.hNode_eq x hx]
      have hiff : (x ∈ I.S0.nodeHalfEdges I.t ∧ (I.S0.hTorsoE.getD x 0 ∈ I.C.take i ∨ I.S0.hTorsoE.getD x 0 = heSrc)) ↔
          (x ∈ I.S0.nodeHalfEdges I.t ∧ I.S0.hTorsoE.getD x 0 ∈ I.C.take i) := by
        constructor
        · rintro ⟨hxS, h1 | h2⟩
          · exact ⟨hxS, h1⟩
          · exfalso; have h1 := (hS0_half x hxS).2.1; rw [h2] at h1; exact hxh h1.symm
        · rintro ⟨hxS, h1⟩; exact ⟨hxS, Or.inl h1⟩
      by_cases hc : x ∈ I.S0.nodeHalfEdges I.t ∧ I.S0.hTorsoE.getD x 0 ∈ I.C.take i
      · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc)]
      · rw [ite_eq_right hc, ite_eq_right (fun hm => hc (hiff.mp hm))]
  · intro he; dsimp only
    rw [hhg3_edges, Finset.mem_erase, hhg2_edges, hhg1_edges, Finset.mem_insert, hinv.edges_eq, htake_eq]
    simp only [List.mem_append, List.mem_singleton, not_or]
    constructor
    · rintro ⟨hne, rfl | ⟨h0, hnot⟩ | ⟨j, hj, rfl⟩⟩
      · exact Or.inr ⟨i, by wr_omega, hheDst_eq⟩
      · exact Or.inl ⟨h0, hnot, hne⟩
      · exact Or.inr ⟨j, by wr_omega, rfl⟩
    · rintro (⟨h0, hnot, hne⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨hne, Or.inr (Or.inl ⟨h0, hnot⟩)⟩
      · by_cases hji : j = i
        · subst j; exact ⟨by wr_omega, Or.inl hheDst_eq.symm⟩
        · have hne_e : I.hg0.edgeNext + j ≠ heSrc := by have := hheSrc_hg0.2.1; wr_omega
          exact ⟨hne_e, Or.inr (Or.inr ⟨j, by wr_omega, rfl⟩)⟩
  · intro he hhe hnot; dsimp only
    rw [htake_eq, List.mem_append, List.mem_singleton, not_or] at hnot
    have hlt_e : he < I.hg0.edgeNext := (hhg0V.mem_edges_iff.mp hhe).1
    rw [hhg3_inc_other he hnot.2, hhg2_inc_other he (by wr_omega), hhg1_inc_other he (by wr_omega),
      hinv.inc_old he hhe hnot.1]
  · intro he hhe; dsimp only; rw [hg_getD_set_ne (by wr_omega), hinv.eToH_old he hhe]
  · intro x hx; dsimp only; rw [htake_eq] at hx
    have hne_h : x ≠ h := fun heq => hx ⟨heq ▸ hh_S0.1, by rw [heq, hh_S0.2]; exact List.mem_append.mpr (Or.inr (List.mem_singleton_self heSrc))⟩
    rw [hg_getD_set_ne (Ne.symm hne_h)]
    exact hinv.hTorsoE_not_moved x (fun ⟨h1, h2⟩ => hx ⟨h1, List.mem_append.mpr (Or.inl h2)⟩)
  · intro j hj; dsimp only
    by_cases hji : j = i
    · subst j
      rw [hheSrc_getD]
      have hinc_dst : hg3.toHGraph.inc (I.hg0.edgeNext + i) = hg2.toHGraph.inc heDst := by
        rw [← hheDst_eq]; exact hhg3_inc_other heDst hne_SD.symm
      refine ⟨by rw [← hheDst_eq, hg_getD_set_self (by wr_omega)],
        by rw [← hheDst_eq, hg_getD_set_self (by wr_omega)],
        by rw [← hheDst_eq, hg_getD_set_self (hlenMO.symm ▸ lt_of_lt_of_le hi_lt hCaps.2.2.2.2.1)],
        fun lv hlv => ?_, ?_⟩
      · rw [hinc_dst] at hlv
        have hp2 := hdst2_p lv hlv
        have hgx_lt : vGlob'.getD lv 0 < I.S0.capVG := by rw [← hinv.lenGM]; exact hp2.2.1
        have hpos : 0 < gMark'.getD (vGlob'.getD lv 0) 0 := by wr_omega
        have hge : I.S0.vNext ≤ lv := by
          by_cases h0 : O.gMark.getD (vGlob'.getD lv 0) 0 = 0
          · have := (hgM2_new _ hp2.2.1 h0 hpos).1; rw [hp2.2.2] at this; exact le_trans (le_trans hvN0_ge hinv.vN_lo) (by wr_omega)
          · rw [hgM2_mono _ hp2.2.1 (by wr_omega)] at hp2
            have := (hinv.gM_inv _ hgx_lt (by wr_omega)).1; wr_omega
        exact ⟨hge, hp2.1, hgx_lt, hp2.2.2⟩
      · rw [hinc_dst, hdst2_img, hheSrc_inc_1]
        refine Finset.image_congr fun lu hlu => ?_
        have hlt := (hh_props.2.2.2.2.1 lu hlu).1
        rw [hinv.vG_old lu (lt_of_lt_of_le hlt hvN0_ge), hvG0_old lu hlt]
    · have hj_lt : j < i := by wr_omega
      have hmp := hinv.moved_props j hj_lt
      wr_set ej := I.C.getD j 0
      wr_set hj_h := I.S0.eToH.getD ej 0
      wr_set heDst_j := I.hg0.edgeNext + j
      have hej_mem : ej ∈ I.C.take i := by
        have h1 : j < (I.C.take i).length := by rw [List.length_take]; wr_omega
        have h2 : (I.C.take i)[j]'h1 = ej := by
          rw [List.getElem_take]; dsimp only [ej]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
        rw [← h2]; exact List.getElem_mem h1
      have hne_hh : h ≠ hj_h := fun heq => by
        have hej_inC : ej ∈ I.C := List.mem_of_mem_take hej_mem
        have hejT := hCsub ej hej_inC
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hejT
        obtain ⟨h', hh', heq'⟩ := hejT
        have h3 : hj_h = h' := by dsimp only [hj_h]; rw [← heq']; exact (hS0_half h' hh').2.1
        rw [h3] at heq
        exact hheSrc_not_prev (by rw [← hh_S0.2, heq, heq']; exact hej_mem)
      have hinc_j : hg3.toHGraph.inc heDst_j = O.hg.toHGraph.inc heDst_j := by
        have := hheSrc_hg0.2.1
        rw [hhg3_inc_other heDst_j (by wr_omega), hhg2_inc_other heDst_j (by wr_omega),
          hhg1_inc_other heDst_j (by wr_omega)]
      refine ⟨by rw [hg_getD_set_ne hne_hh]; exact hmp.1,
        by rw [hg_getD_set_ne (by wr_omega)]; exact hmp.2.1,
        by rw [hg_getD_set_ne (by wr_omega)]; exact hmp.2.2.1,
        fun lv hlv => ?_, ?_⟩
      · rw [hinc_j] at hlv
        have hp := hmp.2.2.2.1 lv hlv
        have hvg_eq : vGlob'.getD lv 0 = O.vGlob.getD lv 0 := hvG2_old lv hp.2.1
        refine ⟨hp.1, lt_of_lt_of_le hp.2.1 hvN2_lo, by rw [hvg_eq]; exact hp.2.2.1, ?_⟩
        rw [hvg_eq, hgM2_mono _ (by rw [hinv.lenGM]; exact hp.2.2.1) (by wr_omega), hp.2.2.2]
      · rw [hinc_j, ← hmp.2.2.2.2]
        exact Finset.image_congr fun lv hlv => hvG2_old lv (hmp.2.2.2.1 lv hlv).2.1
  · intro lv hlv; dsimp only
    have hne_tc_src : I.heNewTC ≠ heSrc := fun heq => hNewTC_notC (heq ▸ hheSrc_memC)
    have hlt_tc : I.heNewTC < I.hg0.edgeNext := (hhg0V.mem_edges_iff.mp hNewTC_mem).1
    have hinc_tc : hg3.toHGraph.inc I.heNewTC = O.hg.toHGraph.inc I.heNewTC := by
      rw [hhg3_inc_other I.heNewTC hne_tc_src, hhg2_inc_other I.heNewTC (by wr_omega),
        hhg1_inc_other I.heNewTC (by wr_omega)]
    rw [hinc_tc] at hlv
    have hp := hinv.heNewTC_props lv hlv
    have hvg_eq : vGlob'.getD lv 0 = O.vGlob.getD lv 0 := hvG2_old lv hp.2.1
    refine ⟨hp.1, lt_of_lt_of_le hp.2.1 hvN2_lo, by rw [hvg_eq]; exact hp.2.2.1, ?_⟩
    rw [hvg_eq, hgM2_mono _ (by rw [hinv.lenGM]; exact hp.2.2.1) (by wr_omega), hp.2.2.2]

end MinorDecomp
