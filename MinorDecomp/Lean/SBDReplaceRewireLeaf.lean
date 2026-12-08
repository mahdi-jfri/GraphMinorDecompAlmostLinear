module

public import MinorDecomp.Lean.SBDReplaceRewire
import MinorDecomp.Wram.FastArithHook

/-!
# Rewiring one leaf (Korhonen, Lemma 8.5)

`sbdRewireOneLeaf_meets`: the step of `sbdReplaceNode` (Korhonen, Lemma 8.5,
`lem:superb_impl_breakbydecomp`) that rewires one active leaf `lf` of `St`. It copies the torso
hyperedge across from `St` into the arena of `S`, links the half-edge of the leaf edge onto the
image of the neighbour of `lf`, and deletes the old hyperedge, with its cost. The program and its
specification are in `SBDReplaceRewire.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

private lemma hg_list_13_rew (L : HGLayout) :
    Assn.list L.descP L.descList =
      (L.descP ↦ L.hdrP) * (L.descP + 1 ↦ L.vDegP) * (L.descP + 2 ↦ L.vIncHeadP) *
      (L.descP + 3 ↦ L.vMarkP) * (L.descP + 4 ↦ L.eActiveP) * (L.descP + 5 ↦ L.eSizeP) *
      (L.descP + 6 ↦ L.eIncHeadP) * (L.descP + 7 ↦ L.eMarkP) * (L.descP + 8 ↦ L.incVP) *
      (L.descP + 9 ↦ L.incEP) * (L.descP + 10 ↦ L.viPrevP) * (L.descP + 11 ↦ L.viNextP) *
      (L.descP + 12 ↦ L.eiNextP) := by
  simp only [HGLayout.descList, Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma hgAssn_unfold_rew (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
      Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP S.vMark *
      Assn.list L.eActiveP S.eActive * Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
      Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
      Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext * Assn.list L.eiNextP S.eiNext := rfl

private lemma hgDelEdge_counts {S : HGState} (hV : S.Valid) {e : ℕ} (he : e ∈ S.toHGraph.edges) :
    (S.delEdge e).capV = S.capV ∧ (S.delEdge e).capE = S.capE ∧ (S.delEdge e).capI = S.capI ∧
    (S.delEdge e).edgeNext = S.edgeNext ∧ (S.delEdge e).incNext = S.incNext ∧
    (S.delEdge e).numEdges + 1 = S.numEdges ∧
    (S.delEdge e).totalInc + (S.toHGraph.inc e).card = S.totalInc ∧
    (∀ v < S.capV, (S.delEdge e).vDeg.getD v 0 ≤ S.vDeg.getD v 0) := by
  have hf := hg_delEdge_fields hV he
  have ⟨hVd, hEd, hId⟩ := S.delEdge_valid hV he
  refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, ?_, ?_, ?_⟩
  · have h1 := hVd.numEdges_eq; have h2 := hV.numEdges_eq
    rw [hEd, Finset.card_erase_of_mem he] at h1
    have hpos : 0 < S.toHGraph.edges.card := Finset.card_pos.mpr ⟨e, he⟩
    wr_omega
  · have h1 := hVd.totalInc_eq; have h2 := hV.totalInc_eq
    rw [hEd] at h1
    have hsum : ∑ e' ∈ S.toHGraph.edges.erase e, ((S.delEdge e).toHGraph.inc e').card =
        ∑ e' ∈ S.toHGraph.edges.erase e, (S.toHGraph.inc e').card :=
      Finset.sum_congr rfl fun e' he' => by rw [hId e' (Finset.ne_of_mem_erase he')]
    rw [hsum] at h1
    have hadd := Finset.add_sum_erase S.toHGraph.edges (fun e' => (S.toHGraph.inc e').card) he
    wr_omega
  · intro v hv
    have hv_d : v < (S.delEdge e).capV := by rw [hf.1]; exact hv
    rw [hVd.vDeg_eq_card_incEdges hv_d, hV.vDeg_eq_card_incEdges hv]
    apply Finset.card_le_card
    intro e' he'
    simp only [HGraph.incEdges, Finset.mem_filter] at he' ⊢
    rw [hEd, Finset.mem_erase] at he'
    exact ⟨he'.1.2, (hId e' he'.1.1) ▸ he'.2⟩

set_option maxHeartbeats 600000 in
theorem sbdRewireOneLeaf_meets {w : ℕ} {p : Program} {f copyEdgeP delEdgeP linkHalfP : ℕ}
    (hp : p.procs[f]? = some (sbdRewireOneLeaf copyEdgeP delEdgeP linkHalfP))
    (hEdge : Meets w p copyEdgeP ((sbdCopyEdgeShiftedSpec w).withCost fun x _ =>
      250 * (x.2.2.1.toHGraph.inc x.2.2.2.1).card + 130))
    (hDel : Meets w p delEdgeP ((hgDelEdgeSpec w).withCost fun x _ =>
      180 * (x.2.1.toHGraph.inc x.2.2).card + 100))
    (hLink : Meets w p linkHalfP ((sbdLinkHalfSpec w).withCost fun _ _ => 60)) :
    Meets w p f ((sbdRewireOneLeafSpec w).withCost fun I _ =>
      let eU := I.St.nLeafEdge.getD I.lf 0
      let hV := I.St.hOpp.getD (I.St.nEdgeHead.getD I.lf 0) 0
      let heV := I.St.hTorsoE.getD hV 0
      250 * ((I.S.hg.toHGraph.inc eU).card + (I.St.hg.toHGraph.inc heV).card) + 450) := by
  sep_enter I with hS hVt hlf hintEx heU_e hhU_pos hhU_lt hhU_not hvNew_lt hdllV hincV
    heCap hiCap hnumW htotW hvDegW hkW hAdS hAdSt
  have hlopp := leaf_opp_internal hVt hintEx hlf
  wr_set eU := I.St.nLeafEdge.getD I.lf 0
  wr_set hL := I.St.nEdgeHead.getD I.lf 0
  wr_set hV := I.St.hOpp.getD hL 0
  wr_set heV := I.St.hTorsoE.getD hV 0
  wr_set hU := I.S.eToH.getD eU 0
  have heU_lt_S : eU < I.S.hg.edgeNext := (hS.hg_valid.mem_edges_iff.mp heU_e).1
  have heU_cap_S : eU < I.S.hg.capE := lt_of_lt_of_le heU_lt_S hS.hg_valid.edgeNext_le
  have hheV_e : heV ∈ I.St.hg.toHGraph.edges := hlopp.2.2.2.2.2.2.2.2.2.2.2.1
  have hlf_cap : I.lf < I.St.capN := lt_of_lt_of_le hlf.1 hVt.nodeNext_le
  have hhL_cap : hL < 2 * I.St.capTE := by have := hVt.teNext_le; wr_omega
  have hhV_cap : hV < 2 * I.St.capTE := by have := hVt.teNext_le; wr_omega
  have hhU_cap : hU < 2 * I.S.capTE := by have := hS.teNext_le; wr_omega
  have hD23_S := hAdS.descP; have hD23_St := hAdSt.descP; have hHgD_St := hAdSt.hgDescP
  -- Phase A: Load 7 ptrs from `sbdDescP`
  sep_apply (sbdAssn_unfold I.L I.S)
  sep_apply (sbd_list_23_eq I.L)
  sep_step; try subst hhgDstP
  sep_step; try subst hnHeadP
  sep_step; try subst hhNodeP
  sep_step; try subst hhPrevP
  sep_step; try subst hhNextP
  sep_step; try subst hhTorsoP
  sep_step; try subst heToHP
  sep_apply (sbd_list_23_eq I.L).symm
  -- Phase B: Load 5 ptrs from `stDescP`, 3 from `stHgP`, then `eU, hL, hV, heV`
  sep_apply (sbdAssn_unfold I.Lt I.St)
  sep_apply (sbd_list_23_eq I.Lt)
  sep_step; try subst hstHgP
  sep_step; try subst hstLeafEP
  sep_step; try subst hstNHeadP
  sep_step; try subst hstHOppP
  sep_step; try subst hstHTorsoP
  sep_apply (sbd_list_23_eq I.Lt).symm
  sep_apply (sbdArenaAssn_unfold I.Lt I.St)
  sep_apply (hgAssn_unfold_rew I.Lt.hgL I.St.hg)
  sep_apply (hg_list_13_rew I.Lt.hgL)
  sep_step; try subst hstEIncHP
  sep_step; try subst hstIncVP
  sep_step; try subst hstEiNextP
  sep_apply (hg_list_13_rew I.Lt.hgL).symm
  -- Read `eU`, `hL` from `St` node arrays (then repack `sbdNodeAssn I.Lt I.St`)
  sep_apply (sbdNodeAssn_unfold I.Lt I.St)
  have hA_stLE : I.Lt.nLeafEdgeP + I.St.nLeafEdge.length < 2 ^ w := by rw [hVt.len_nLeafEdge]; exact hAdSt.nLeafEdgeP
  have hA_stNH : I.Lt.nEdgeHeadP + I.St.nEdgeHead.length < 2 ^ w := by rw [hVt.len_nEdgeHead]; exact hAdSt.nEdgeHeadP
  have hlf_le : I.lf < I.St.nLeafEdge.length := by rw [hVt.len_nLeafEdge]; exact hlf_cap
  have hlf_nh : I.lf < I.St.nEdgeHead.length := by rw [hVt.len_nEdgeHead]; exact hlf_cap
  have heU_g : I.St.nLeafEdge[I.lf]'hlf_le = eU := (List.getD_eq_getElem I.St.nLeafEdge 0 hlf_le).symm
  have hhL_g : I.St.nEdgeHead[I.lf]'hlf_nh = hL := (List.getD_eq_getElem I.St.nEdgeHead 0 hlf_nh).symm
  sep_step; rw [heU_g] at *; try subst eU_1
  sep_step; rw [hhL_g] at *; try subst hL_1
  sep_apply (sbdNodeAssn_unfold I.Lt I.St).symm
  -- Read `hV`, `heV` from `St` edge arrays (then repack `sbdEdgeAssn I.Lt I.St`)
  sep_apply (sbdEdgeAssn_unfold I.Lt I.St)
  have hA_stHO : I.Lt.hOppP + I.St.hOpp.length < 2 ^ w := by rw [hVt.len_hOpp]; exact hAdSt.hOppP
  have hA_stHT : I.Lt.hTorsoEP + I.St.hTorsoE.length < 2 ^ w := by rw [hVt.len_hTorsoE]; exact hAdSt.hTorsoEP
  have hhL_ho : hL < I.St.hOpp.length := by rw [hVt.len_hOpp]; exact hhL_cap
  have hhV_ht : hV < I.St.hTorsoE.length := by rw [hVt.len_hTorsoE]; exact hhV_cap
  have hhV_g : I.St.hOpp[hL]'hhL_ho = hV := (List.getD_eq_getElem I.St.hOpp 0 hhL_ho).symm
  have hheV_g : I.St.hTorsoE[hV]'hhV_ht = heV := (List.getD_eq_getElem I.St.hTorsoE 0 hhV_ht).symm
  sep_step; rw [hhV_g] at *; try subst hV_1
  sep_step; rw [hheV_g] at *; try subst heV_1
  sep_apply (sbdEdgeAssn_unfold I.Lt I.St).symm
  -- Phase C: Read `hU` from `S.eToH`, call `copyEdgeP`, then repack `I.Lt` completely!
  sep_apply (sbdArenaAssn_unfold I.L I.S)
  have hA_e2H : I.L.eToHP + I.S.eToH.length < 2 ^ w := by rw [hS.len_eToH]; exact hAdS.eToHP
  have heU_e2H : eU < I.S.eToH.length := by rw [hS.len_eToH]; exact heU_cap_S
  have hhU_g : I.S.eToH[eU]'heU_e2H = hU := (List.getD_eq_getElem I.S.eToH 0 heU_e2H).symm
  sep_step; rw [hhU_g] at *; try subst hU_1
  have hhgV_S := hS.hg_valid; have hhgV_St := hVt.hg_valid
  have hvDegW_inc : ∀ lv ∈ I.St.hg.toHGraph.inc heV, I.S.hg.vDeg.getD (I.vOff + lv) 0 + 1 < 2 ^ w :=
    fun lv hlv => hvDegW (I.vOff + lv) (hincV lv hlv)
  have hAdHgS_d := hAdS.hgDescP; have hAdHgS_h := hAdS.hgHdrP
  have hAdHgS_vD := hAdS.hgVDegP; have hAdHgS_vH := hAdS.hgVIncHeadP
  have hAdHgS_eA := hAdS.hgEActiveP; have hAdHgS_eS := hAdS.hgESizeP; have hAdHgS_eH := hAdS.hgEIncHeadP
  have hAdHgS_iV := hAdS.hgIncVP; have hAdHgS_iE := hAdS.hgIncEP
  have hAdHgS_viP := hAdS.hgViPrevP; have hAdHgS_viN := hAdS.hgViNextP; have hAdHgS_eiN := hAdS.hgEiNextP
  have hAdHgSt_eH := hAdSt.hgEIncHeadP; have hAdHgSt_iV := hAdSt.hgIncVP; have hAdHgSt_eiN := hAdSt.hgEiNextP
  sep_step from (I.L.hgL, I.S.hg, I.St.hg, heV, I.vOff)
  try subst heNew
  clear hvDegW_inc hAdHgSt_eH hAdHgSt_iV hAdHgSt_eiN
  -- Completely repack `I.Lt` right now!
  sep_apply (hgAssn_unfold_rew I.Lt.hgL I.St.hg).symm
  sep_apply (sbdArenaAssn_unfold I.Lt I.St).symm
  sep_apply (sbdAssn_unfold I.Lt I.St).symm
  have hhg1_V : Sdst'.Valid := by assumption
  have hhg1_cV : Sdst'.capV = I.S.hg.capV := by assumption
  have hhg1_cE : Sdst'.capE = I.S.hg.capE := by assumption
  have hhg1_cI : Sdst'.capI = I.S.hg.capI := by assumption
  have hhg1_eN : Sdst'.edgeNext = I.S.hg.edgeNext + 1 := by assumption
  have hhg1_iN : Sdst'.incNext = I.S.hg.incNext + (I.St.hg.toHGraph.inc heV).card := by assumption
  have hhg1_num : Sdst'.numEdges = I.S.hg.numEdges + 1 := by assumption
  have hhg1_tot : Sdst'.totalInc = I.S.hg.totalInc + (I.St.hg.toHGraph.inc heV).card := by assumption
  have hhg1_vD : ∀ v < I.S.hg.capV, Sdst'.vDeg.getD v 0 ≤ I.S.hg.vDeg.getD v 0 +
      if v ∈ (I.St.hg.toHGraph.inc heV).image (· + I.vOff) then 1 else 0 := by assumption
  have hhg1_ed : Sdst'.toHGraph.edges = insert I.S.hg.edgeNext I.S.hg.toHGraph.edges := by assumption
  have hhg1_incN : Sdst'.toHGraph.inc I.S.hg.edgeNext = (I.St.hg.toHGraph.inc heV).image (· + I.vOff) := by assumption
  have hhg1_o : ∀ e' ≠ I.S.hg.edgeNext, Sdst'.toHGraph.inc e' = I.S.hg.toHGraph.inc e' := by assumption
  -- Phase D: Store `hTorsoE[hU] := heNew`, `eToH[heNew] := hU`, delete `eU` from `S.hg`
  sep_apply (sbdEdgeAssn_unfold I.L I.S)
  have hA_hT : I.L.hTorsoEP + I.S.hTorsoE.length < 2 ^ w := by rw [hS.len_hTorsoE]; exact hAdS.hTorsoEP
  have hhU_hT : hU < I.S.hTorsoE.length := by rw [hS.len_hTorsoE]; exact hhU_cap
  have heNew_e2H : I.S.hg.edgeNext < I.S.eToH.length := by rw [hS.len_eToH]; exact heCap
  have heNew_W : I.S.hg.edgeNext < 2 ^ w := by have := hAdS.eToHP; wr_omega
  have hhU_W : hU < 2 ^ w := by have := hAdS.hNodeP; wr_omega
  sep_step -- mem[hTorsoP + hU] := heNew
  sep_step -- mem[eToHP + heNew] := hU
  have heU_e1 : eU ∈ Sdst'.toHGraph.edges := by rw [hhg1_ed]; exact Finset.mem_insert_of_mem heU_e
  have hAdHg1_vD : I.L.hgL.vDegP + Sdst'.capV < 2 ^ w := by rw [hhg1_cV]; exact hAdHgS_vD
  have hAdHg1_vH : I.L.hgL.vIncHeadP + Sdst'.capV < 2 ^ w := by rw [hhg1_cV]; exact hAdHgS_vH
  have hAdHg1_eA : I.L.hgL.eActiveP + Sdst'.capE < 2 ^ w := by rw [hhg1_cE]; exact hAdHgS_eA
  have hAdHg1_eS : I.L.hgL.eSizeP + Sdst'.capE < 2 ^ w := by rw [hhg1_cE]; exact hAdHgS_eS
  have hAdHg1_eH : I.L.hgL.eIncHeadP + Sdst'.capE < 2 ^ w := by rw [hhg1_cE]; exact hAdHgS_eH
  have hAdHg1_iV : I.L.hgL.incVP + Sdst'.capI < 2 ^ w := by rw [hhg1_cI]; exact hAdHgS_iV
  have hAdHg1_viP : I.L.hgL.viPrevP + Sdst'.capI < 2 ^ w := by rw [hhg1_cI]; exact hAdHgS_viP
  have hAdHg1_viN : I.L.hgL.viNextP + Sdst'.capI < 2 ^ w := by rw [hhg1_cI]; exact hAdHgS_viN
  have hAdHg1_eiN : I.L.hgL.eiNextP + Sdst'.capI < 2 ^ w := by rw [hhg1_cI]; exact hAdHgS_eiN
  sep_step from (I.L.hgL, Sdst', eU)
  clear hAdHg1_vD hAdHg1_vH hAdHg1_eA hAdHg1_eS hAdHg1_eH hAdHg1_iV hAdHg1_viP hAdHg1_viN hAdHg1_eiN
  wr_set Sdst2 := Sdst'.delEdge eU
  have hdelC := hgDelEdge_counts hhg1_V heU_e1
  have hdelV := Sdst'.delEdge_valid hhg1_V heU_e1
  have hinc_eU_eq : Sdst'.toHGraph.inc eU = I.S.hg.toHGraph.inc eU := hhg1_o eU (by wr_omega)
  -- Repack `sbdArenaAssn` right now before Phase E!
  wr_set S_mid : SBDState :=
    { I.S with
      hTorsoE := I.S.hTorsoE.set hU I.S.hg.edgeNext
      hg := Sdst2
      eToH := I.S.eToH.set I.S.hg.edgeNext hU }
  sep_apply (sbdArenaAssn_unfold I.L S_mid).symm
  -- Phase E: Call `linkHalfP(nHeadP, hNodeP, hPrevP, hNextP, vNew, hU)`
  sep_apply (sbdNodeAssn_unfold I.L I.S)
  have hA_nEH : I.L.nEdgeHeadP + I.S.nEdgeHead.length < 2 ^ w := by rw [hS.len_nEdgeHead]; exact hAdS.nEdgeHeadP
  have hA_hN : I.L.hNodeP + I.S.hNode.length < 2 ^ w := by rw [hS.len_hNode]; exact hAdS.hNodeP
  have hA_hP : I.L.hPrevP + I.S.hPrev.length < 2 ^ w := by rw [hS.len_hPrev]; exact hAdS.hPrevP
  have hA_hX : I.L.hNextP + I.S.hNext.length < 2 ^ w := by rw [hS.len_hNext]; exact hAdS.hNextP
  have hv_eh : I.vNew < I.S.nEdgeHead.length := by rw [hS.len_nEdgeHead]; exact hvNew_lt
  have hhU_hN : hU < I.S.hNode.length := by rw [hS.len_hNode]; exact hhU_cap
  have h2t_hP : 2 * I.S.teNext ≤ I.S.hPrev.length := by rw [hS.len_hPrev]; have := hS.teNext_le; wr_omega
  have h2t_hX : 2 * I.S.teNext ≤ I.S.hNext.length := by rw [hS.len_hNext]; have := hS.teNext_le; wr_omega
  sep_step from (I.S.nEdgeHead, I.S.hNode, I.S.hPrev, I.S.hNext, 2 * I.S.teNext, I.vNew, hU, I.slotsV)
  clear hA_nEH hA_hN hA_hP hA_hX hv_eh hhU_hN h2t_hP h2t_hX
  wr_set S' : SBDState :=
    { S_mid with
      nEdgeHead := nEdgeHead'
      hNode := hNode'
      hPrev := hPrev'
      hNext := hNext' }
  sep_apply (sbdNodeAssn_unfold I.L S').symm
  sep_apply (sbdEdgeAssn_unfold I.L S').symm
  rw [show [I.S.nodeNext, I.S.teNext, I.S.adhNext, I.S.vNext, I.S.root] =
        [S'.nodeNext, S'.teNext, S'.adhNext, S'.vNext, S'.root] from rfl,
      show sbdAdhAssn I.L I.S = sbdAdhAssn I.L S' from rfl,
      show sbdArenaAssn I.L S_mid = sbdArenaAssn I.L S' from rfl]
  sep_apply (sbdAssn_unfold I.L S').symm
  have hnEH_len : nEdgeHead'.length = I.S.nEdgeHead.length := by assumption
  have hhN_eq : hNode' = I.S.hNode.set hU I.vNew := by assumption
  have hhP_len : hPrev'.length = I.S.hPrev.length := by assumption
  have hhX_len : hNext'.length = I.S.hNext.length := by assumption
  have hPost : RewireOneLeafPost I S' := by
    have hSV' : S'.StructValid := by
      refine ⟨hS.len_nActive, hS.len_nIsLeaf, hS.len_nLeafEdge, hS.len_nDeg, hS.len_nSize,
        hS.len_nParEdge, by dsimp only [S', S_mid]; rw [hnEH_len, hS.len_nEdgeHead],
        hS.len_teActive, hS.len_teAdhHead, hS.len_teAdhLen,
        by dsimp only [S', S_mid]; rw [hhN_eq, List.length_set, hS.len_hNode],
        hS.len_hOpp, hS.len_hEdge,
        by dsimp only [S', S_mid]; rw [hhP_len, hS.len_hPrev],
        by dsimp only [S', S_mid]; rw [hhX_len, hS.len_hNext],
        by simp [S', S_mid, hS.len_hTorsoE], hS.len_aVert, hS.len_aNext,
        by dsimp only [S', S_mid]; rw [hdelC.1, hhg1_cV, hS.len_vGlob],
        by dsimp only [S', S_mid]; rw [hdelC.2.1, hhg1_cE, List.length_set, hS.len_eToH],
        hS.len_gMark, hS.nodeNext_le, hS.teNext_pos, hS.teNext_le, hS.adhNext_pos, hS.adhNext_le,
        by dsimp only [S', S_mid]; rw [hdelC.1, hhg1_cV]; exact hS.vNext_le, hdelV.1, hS.gMark_zero⟩
    refine ⟨hSV', ⟨rfl, rfl, rfl, hdelC.1.trans hhg1_cV, hdelC.2.1.trans hhg1_cE, hdelC.2.2.1.trans hhg1_cI⟩,
      ⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨by dsimp only [S', S_mid, Sdst2]; rw [hdelC.2.2.2.1, hhg1_eN],
       by dsimp only [S', S_mid, Sdst2]; rw [hdelC.2.2.2.2.1, hhg1_iN],
       by dsimp only [S', S_mid, Sdst2]; have := hdelC.2.2.2.2.2.1; wr_omega,
       by dsimp only [S', S_mid, Sdst2]; have h1 := hdelC.2.2.2.2.2.2.1; rw [hinc_eU_eq] at h1
          have h2 := hhg1_tot; dsimp only [heV, hV, hL, eU] at h1 h2 ⊢; wr_omega,
       fun lv hlv => by
         dsimp only [S', S_mid, Sdst2]
         have h2 := hdelC.2.2.2.2.2.2.2 lv (hhg1_cV.symm ▸ hlv)
         have h1 := hhg1_vD lv hlv
         split_ifs at h1 <;> wr_omega⟩,
      ⟨by dsimp only [S', S_mid]; rw [hdelV.2.1, hhg1_ed],
       by dsimp only [S', S_mid]; rw [hdelV.2.2 I.S.hg.edgeNext (by wr_omega), hhg1_incN],
       fun e' h1 h2 => by dsimp only [S', S_mid]; rw [hdelV.2.2 e' h2, hhg1_o e' h1],
       rfl, rfl⟩,
      ⟨hnEH_len, hhP_len, hhX_len, hhN_eq, by assumption, by assumption, by assumption⟩, rfl⟩
  have hAdS' : I.L.AddrsOk S' w := by
    refine ⟨hAdS.descP, hAdS.hdrP, hAdS.hgDescP, hAdS.hgHdrP,
      by rw [hPost.caps.2.2.2.1]; exact hAdS.hgVDegP,
      by rw [hPost.caps.2.2.2.1]; exact hAdS.hgVIncHeadP,
      by rw [hPost.caps.2.2.2.1]; exact hAdS.hgVMarkP,
      by rw [hPost.caps.2.2.2.2.1]; exact hAdS.hgEActiveP,
      by rw [hPost.caps.2.2.2.2.1]; exact hAdS.hgESizeP,
      by rw [hPost.caps.2.2.2.2.1]; exact hAdS.hgEIncHeadP,
      by rw [hPost.caps.2.2.2.2.1]; exact hAdS.hgEMarkP,
      by rw [hPost.caps.2.2.2.2.2]; exact hAdS.hgIncVP,
      by rw [hPost.caps.2.2.2.2.2]; exact hAdS.hgIncEP,
      by rw [hPost.caps.2.2.2.2.2]; exact hAdS.hgViPrevP,
      by rw [hPost.caps.2.2.2.2.2]; exact hAdS.hgViNextP,
      by rw [hPost.caps.2.2.2.2.2]; exact hAdS.hgEiNextP,
      hAdS.nActiveP, hAdS.nIsLeafP, hAdS.nLeafEdgeP, hAdS.nDegP, hAdS.nSizeP,
      hAdS.nParEdgeP, hAdS.nEdgeHeadP, hAdS.teActiveP, hAdS.teAdhHeadP, hAdS.teAdhLenP,
      hAdS.hNodeP, hAdS.hOppP, hAdS.hEdgeP, hAdS.hPrevP, hAdS.hNextP, hAdS.hTorsoEP,
      hAdS.aVertP, hAdS.aNextP, by rw [hPost.caps.2.2.2.1]; exact hAdS.vGlobP,
      by rw [hPost.caps.2.2.2.2.1]; exact hAdS.eToHP, hAdS.gMarkP⟩
  sep_step -- return heNew
  · rw [hinc_eU_eq]; wr_omega

/-! ## Helper 6b: `sbdRewireLeaves` (`O(St.nodeNext + sumLeafInc + 1)`) -/

end MinorDecomp
