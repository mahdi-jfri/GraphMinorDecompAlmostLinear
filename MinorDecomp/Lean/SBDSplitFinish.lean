module

public import MinorDecomp.Lean.SBDSplitSetup
import MinorDecomp.Wram.FastArithHook

/-!
# The program of a single split and its last step (Korhonen, Lemma 8.2)

Defines `sbdSplit` and its specification (Korhonen, Lemma 8.2, `lem:sbdchippingalgo`), and proves
the two pure steps used by `sbdSplit_meets` (`SBDSplit.lean`): `sbdSplit_pre_loop` (the state
after the setup phase) and `sbdSplit_finish` (the final state satisfies the split relation
`IsSplitState` and the cost bound).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def sbdSplit (setupP moveLoopP clearGlobP finP : ℕ)
    (sbdDescP, t, cPtr, cLen, vOutP, bdOutP, gBdOutP, touchedP, mapOutP, outHdrP, out2P, outM2P) {
  hdrP := mem[sbdDescP]
  nDegP := mem[sbdDescP + 5]
  nSizeP := mem[sbdDescP + 6]
  nParEdgeP := mem[sbdDescP + 7]
  gMarkP := mem[sbdDescP + 22]
  tC := mem[hdrP]
  teNew := mem[hdrP + 1]
  bdLen := setupP(sbdDescP, t, cPtr, cLen, vOutP, bdOutP, gBdOutP, touchedP, outHdrP, out2P)
  adhNext := mem[outHdrP + 1]
  parT := mem[nParEdgeP + t]
  x := moveLoopP(sbdDescP, t, tC, parT, cPtr, cLen, touchedP, mapOutP, out2P, outM2P)
  vNext := mem[out2P]
  tLen := mem[out2P + 1]
  movedSum := mem[outM2P]
  parMoved := mem[outM2P + 1]
  x := clearGlobP(gMarkP, touchedP, tLen)
  res := finP(hdrP, nDegP, nSizeP, nParEdgeP, t, tC, teNew, parT, cLen, bdLen, adhNext, vNext, movedSum, parMoved)
  return res
}

/-- Specification of **Korhonen, Lemma 8.2 (`lem:sbdchippingalgo`)**. -/
def sbdSplitSpec (w : ℕ) :
    Spec (HGraph ℕ ℕ × SBDLayout × SBDState × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, L, S, t, C, vOut, bdOut, gBdOut, touched, mapOut) args =>
    ⨆ (cP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      let sumC := (C.map fun e => (S.hg.toHGraph.inc e).card).sum
      ⌜args = [L.descP, t, cP, C.length, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        S.ValidAdh G ∧
        t < S.capN ∧ S.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = 0 ∧
        C.Nodup ∧ (∀ e ∈ C, e ∈ S.torsoEdgeSet t) ∧
        2 ≤ C.length ∧ C.length + 2 ≤ S.nDeg.getD t 0 ∧
        -- Capacities
        S.nodeNext + 1 ≤ S.capN ∧
        S.teNext + 1 ≤ S.capTE ∧
        S.adhNext + sumC ≤ S.capA ∧
        S.vNext + 2 * sumC ≤ S.hg.capV ∧
        S.hg.edgeNext + C.length + 2 ≤ S.hg.capE ∧
        S.hg.incNext + 3 * sumC ≤ S.hg.capI ∧
        -- Scratch buffer sizes
        sumC ≤ vOut.length ∧ sumC ≤ bdOut.length ∧ sumC ≤ gBdOut.length ∧
        2 * sumC ≤ touched.length ∧ C.length ≤ mapOut.length ∧
        -- Word bounds
        S.nodeNext + 1 < 2 ^ w ∧
        2 * (S.teNext + 1) < 2 ^ w ∧
        S.adhNext + sumC < 2 ^ w ∧
        S.vNext + 2 * sumC + 1 < 2 ^ w ∧
        2 * sumC + 1 < 2 ^ w ∧
        S.hg.numEdges + 4 < 2 ^ w ∧
        S.hg.totalInc + 3 * sumC < 2 ^ w ∧
        (∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + C.length + 3 < 2 ^ w) ∧
        S.nSize.getD t 0 + sumC + 2 < 2 ^ w ∧
        C.length + 2 * sumC + 2 < 2 ^ w ∧
        L.AddrsOk S w ∧
        cP + C.length < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
        bdOutP + bdOut.length < 2 ^ w ∧ gBdOutP + gBdOut.length < 2 ^ w ∧
        tcP + touched.length < 2 ^ w ∧ moP + mapOut.length < 2 ^ w ∧
        ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
      sbdAssn L S * Assn.list cP C * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      Assn.list gBdOutP gBdOut * Assn.list tcP touched * Assn.list moP mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)
  post := fun (G, L, S, t, C, vOut, bdOut, gBdOut, touched, mapOut) args r =>
    ⨆ (cP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (S' : SBDState) (vOut' : List ℕ) (bdOut' : List ℕ) (gBdOut' : List ℕ)
      (touched' : List ℕ) (mapOut' : List ℕ)
      (a0' : ℕ) (a1' : ℕ) (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ),
      let sumC := (C.map fun e => (S.hg.toHGraph.inc e).card).sum
      ⌜args = [L.descP, t, cP, C.length, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        r = S.nodeNext ∧
        IsSplitState S S' t C mapOut' ∧
        S'.ValidAdh G ∧
        S'.hg.capV = S.hg.capV ∧ S'.hg.capE = S.hg.capE ∧ S'.hg.capI = S.hg.capI ∧
        S'.nodeNext = S.nodeNext + 1 ∧
        S'.teNext = S.teNext + 1 ∧
        S'.adhNext ≤ S.adhNext + sumC ∧
        S'.vNext ≤ S.vNext + 2 * sumC ∧
        S'.hg.edgeNext = S.hg.edgeNext + C.length + 2 ∧
        S'.hg.incNext ≤ S.hg.incNext + 3 * sumC ∧
        S'.hg.numEdges = S.hg.numEdges + 2 ∧
        S'.hg.totalInc = S.hg.totalInc + 2 * S.hg.toHGraph.lam C.toFinset ∧
        (∀ lv < S.hg.capV, S'.hg.vDeg.getD lv 0 ≤ S.hg.vDeg.getD lv 0 + C.length + 2) ∧
        vOut'.length = vOut.length ∧ bdOut'.length = bdOut.length ∧
        gBdOut'.length = gBdOut.length ∧ touched'.length = touched.length ∧
        mapOut'.length = mapOut.length ∧
        L.AddrsOk S' w⌝ *
      sbdAssn L S' * Assn.list cP C * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      Assn.list gBdOutP gBdOut' * Assn.list tcP touched' * Assn.list moP mapOut' *
      (ohP ↦ a0') * (ohP + 1 ↦ a1') * (o2P ↦ b0') * (o2P + 1 ↦ b1') * (om2P ↦ c0') * (om2P + 1 ↦ c1')


lemma sbdSplit_finish {w : ℕ} {G : HGraph ℕ ℕ} {L : SBDLayout} {S : SBDState}
    {t : ℕ} {C : List ℕ}
    (hVA : S.ValidAdh G)
    (ht_lt : t < S.capN) (ht_act : S.nActive.getD t 0 = 1) (ht_int : S.nIsLeaf.getD t 0 = 0)
    (hCnd : C.Nodup) (hCsub : ∀ e ∈ C, e ∈ S.torsoEdgeSet t)
    (hCge2 : 2 ≤ C.length) (hCcompl : C.length + 2 ≤ S.nDeg.getD t 0)
    (hnCap : S.nodeNext + 1 ≤ S.capN) (hteCap : S.teNext + 1 ≤ S.capTE)
    (haCap : S.adhNext + (C.map fun e => (S.hg.toHGraph.inc e).card).sum ≤ S.capA)
    (hvCap : S.vNext + 2 * (C.map fun e => (S.hg.toHGraph.inc e).card).sum ≤ S.hg.capV)
    (heCap : S.hg.edgeNext + C.length + 2 ≤ S.hg.capE)
    (hAddrs : L.AddrsOk S w)
    -- Boundary and adhesion list data
    {bdOut' outBuf' slots aVert' aNext' : List ℕ}
    (hbd_nd : (bdOut'.take (S.hg.toHGraph.lam C.toFinset)).Nodup)
    (hbd_fin : (bdOut'.take (S.hg.toHGraph.lam C.toFinset)).toFinset = S.hg.toHGraph.bd C.toFinset)
    (hgbd_pref : outBuf'.take (S.hg.toHGraph.lam C.toFinset) =
      (bdOut'.take (S.hg.toHGraph.lam C.toFinset)).map (fun lv => S.vGlob.getD lv 0))
    (haV_len : aVert'.length = S.aVert.length) (haN_len : aNext'.length = S.aNext.length)
    (hsl_sll : ValidSLL (slots.headD 0) aNext' (S.adhNext + S.hg.toHGraph.lam C.toFinset) slots)
    (hsl_len : slots.length = S.hg.toHGraph.lam C.toFinset)
    (hsl_map : slots.map (fun s => aVert'.getD s 0) = (outBuf'.take (S.hg.toHGraph.lam C.toFinset)).reverse)
    (ha_old : ∀ s < S.adhNext, aVert'.getD s 0 = S.aVert.getD s 0 ∧ aNext'.getD s 0 = S.aNext.getD s 0)
    -- Link-half pre-loop data
    {nEdgeHead' hNode' hPrev' hNext' nEdgeHead'_1 hNode'_1 hPrev'_1 hNext'_1 : List ℕ}
    (hnEH'_o : ∀ t' ≠ t, nEdgeHead'.getD t' 0 = (S.nEdgeHead.set S.nodeNext 0).getD t' 0)
    (hnEH'1_o : ∀ t' ≠ S.nodeNext, nEdgeHead'_1.getD t' 0 = nEdgeHead'.getD t' 0)
    (hhN'_eq : hNode' = S.hNode.set (2 * S.teNext) t)
    (hhN'1_eq : hNode'_1 = hNode'.set (2 * S.teNext + 1) S.nodeNext)
    (hpx'_o : ∀ x, x ≠ 2 * S.teNext → x ∉ S.nodeHalfEdges t →
      hPrev'.getD x 0 = S.hPrev.getD x 0 ∧ hNext'.getD x 0 = S.hNext.getD x 0)
    (hpx'1_o : ∀ x, x ≠ 2 * S.teNext + 1 → x ∉ ([] : List ℕ) →
      hPrev'_1.getD x 0 = hPrev'.getD x 0 ∧ hNext'_1.getD x 0 = hNext'.getD x 0)
    -- Pre-loop arena state `hg_d` (after adding `heT` and `heTC`)
    {hg_d : HGState} {vGlob' gMark' touched' mapOut : List ℕ} {vNext' tLen' : ℕ}
    (hhg_d_capV : hg_d.capV = S.hg.capV)
    (hhg_d_capE : hg_d.capE = S.hg.capE)
    (hhg_d_capI : hg_d.capI = S.hg.capI)
    (hhg_d_eN : hg_d.edgeNext = S.hg.edgeNext + 2)
    (hhg_d_edges : hg_d.toHGraph.edges = insert (S.hg.edgeNext + 1) (insert S.hg.edgeNext S.hg.toHGraph.edges))
    (hhg_d_inc_heT : hg_d.toHGraph.inc S.hg.edgeNext = S.hg.toHGraph.bd C.toFinset)
    (hhg_d_inc_old : ∀ e ∈ S.hg.toHGraph.edges, hg_d.toHGraph.inc e = S.hg.toHGraph.inc e)
    (hvNd_lo : S.vNext ≤ vNext')
    (hvNd_hi : vNext' ≤ S.vNext + S.hg.toHGraph.lam C.toFinset)
    (hvGd_old : ∀ lv < S.vNext, vGlob'.getD lv 0 = S.vGlob.getD lv 0)
    (hdst_d_p : ∀ lv ∈ hg_d.toHGraph.inc (S.hg.edgeNext + 1), lv < vNext')
    (hdst_d_img : (hg_d.toHGraph.inc (S.hg.edgeNext + 1)).image (fun lv => vGlob'.getD lv 0) =
      (S.hg.toHGraph.bd C.toFinset).image (fun lu => S.vGlob.getD lu 0))
    -- Loop output `O` and invariant
    {O : SplitLoopOut}
    (hOinv : SplitLoopInv
      (SplitLoopIn.mk L S t S.nodeNext S.teNext (S.nParEdge.getD t 0) C
        hg_d vGlob' gMark'
        ((S.eToH.set S.hg.edgeNext (2 * S.teNext)).set (S.hg.edgeNext + 1) (2 * S.teNext + 1))
        nEdgeHead'_1 hNode'_1 hPrev'_1 hNext'_1
        ((S.hTorsoE.set (2 * S.teNext) S.hg.edgeNext).set (2 * S.teNext + 1) (S.hg.edgeNext + 1))
        (S.teAdhLen.set S.teNext (S.hg.toHGraph.lam C.toFinset))
        ((S.hEdge.set (2 * S.teNext) S.teNext).set (2 * S.teNext + 1) S.teNext)
        touched' mapOut vNext' tLen'
        (2 * S.teNext :: S.nodeHalfEdges t) [2 * S.teNext + 1] S.hg.edgeNext (S.hg.edgeNext + 1))
      C.length O)
    -- Final `nParEdge'`
    (nParEdge' : List ℕ)
    (hlen_pe : nParEdge'.length = S.capN)
    (hpe_t : nParEdge'.getD t 0 =
      (if 0 < S.nParEdge.getD t 0 ∧ (∃ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 = S.nParEdge.getD t 0)
       then S.teNext else S.nParEdge.getD t 0))
    (hpe_tC : nParEdge'.getD S.nodeNext 0 =
      (if 0 < S.nParEdge.getD t 0 ∧ (∃ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 = S.nParEdge.getD t 0)
       then S.nParEdge.getD t 0 else S.teNext))
    (hpe_o : ∀ x, x ≠ t → x ≠ S.nodeNext → nParEdge'.getD x 0 = S.nParEdge.getD x 0) :
    let bdLen := S.hg.toHGraph.lam C.toFinset
    let h1 := 2 * S.teNext
    let h2 := 2 * S.teNext + 1
    let Sfin : SBDState :=
      { capN := S.capN, capTE := S.capTE, capA := S.capA, capVG := S.capVG,
        nodeNext := S.nodeNext + 1, teNext := S.teNext + 1, adhNext := S.adhNext + bdLen,
        vNext := O.vNext, root := S.root,
        nActive := S.nActive.set S.nodeNext 1, nIsLeaf := S.nIsLeaf.set S.nodeNext 0,
        nLeafEdge := S.nLeafEdge.set S.nodeNext 0,
        nDeg := (S.nDeg.set t (S.nDeg.getD t 0 - C.length + 1)).set S.nodeNext (C.length + 1),
        nSize := (S.nSize.set t (S.nSize.getD t 0 - C.length - O.movedSum + 1 + bdLen)).set S.nodeNext (C.length + O.movedSum + 1 + bdLen),
        nParEdge := nParEdge', nEdgeHead := O.nEdgeHead,
        teActive := S.teActive.set S.teNext 1,
        teAdhHead := S.teAdhHead.set S.teNext (slots.headD 0),
        teAdhLen := S.teAdhLen.set S.teNext bdLen,
        hNode := O.hNode, hOpp := (S.hOpp.set h1 h2).set h2 h1,
        hEdge := (S.hEdge.set h1 S.teNext).set h2 S.teNext,
        hPrev := O.hPrev, hNext := O.hNext, hTorsoE := O.hTorsoE,
        aVert := aVert', aNext := aNext',
        hg := O.hg, vGlob := O.vGlob, eToH := O.eToH,
        gMark := List.replicate O.gMark.length 0 }
    IsSplitState S Sfin t C O.mapOut ∧ Sfin.ValidAdh G ∧ L.AddrsOk Sfin w := by
  intro bdLen h1 h2 Sfin
  have hV := hVA.1
  have hhgV := hV.hg_valid
  let tN : S.ActiveNode := ⟨t, ht_lt, ht_act⟩
  have ht_lt_next : t < S.nodeNext := hV.active_lt t ht_lt ht_act
  have ht_ne_tC : t ≠ S.nodeNext := by wr_omega
  have ht_deg : 2 ≤ S.activeTree.degree tN := by
    by_contra hlt; have := (hV.leaf_flag tN).1.mpr (by wr_omega); dsimp only [tN] at this; wr_omega
  have hC_in_hg : ∀ e ∈ C, e ∈ S.hg.toHGraph.edges := fun e he => by
    have heT := hCsub e he
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
    obtain ⟨h, hh, rfl⟩ := heT
    exact (hV.arena_edge_of_half tN ht_deg h hh).1
  wr_set sumC := (C.map fun e => (S.hg.toHGraph.inc e).card).sum
  have hlam_le : bdLen ≤ sumC := lam_le_sumC S.hg.toHGraph hC_in_hg
  have hbd_bridge := arena_bd_image_eq_torso_bd hVA ht_deg (fun e he => hCsub e (List.mem_toFinset.mp he))
  have hlen_nA := hV.len_nActive; have hlen_nIL := hV.len_nIsLeaf; have hlen_nLE := hV.len_nLeafEdge
  have hlen_nD := hV.len_nDeg; have hlen_nS := hV.len_nSize
  have hlen_teA := hV.len_teActive; have hlen_teAH := hV.len_teAdhHead; have hlen_teAL := hV.len_teAdhLen
  have hlen_hO := hV.len_hOpp; have hlen_hE := hV.len_hEdge
  have hlen_hN := hV.len_hNode; have hlen_hTE := hV.len_hTorsoE; have hlen_eT := hV.len_eToH
  have hlen_aV := hV.len_aVert; have hlen_aN := hV.len_aNext
  have hadh_pos := hV.adhNext_pos; have hte_pos := hV.teNext_pos
  have hbd_def : bdLen = S.hg.toHGraph.lam C.toFinset := rfl
  have hh1_def : h1 = 2 * S.teNext := rfl
  have hh2_def : h2 = 2 * S.teNext + 1 := rfl
  have hsum_def : sumC = (C.map fun e => (S.hg.toHGraph.inc e).card).sum := rfl
  have heToH_old := hOinv.eToH_old; have hhTE_nm := hOinv.hTorsoE_not_moved
  have hhN_eq := hOinv.hNode_eq; have hmp_all := hOinv.moved_props
  have hO_vNhi := hOinv.vN_hi
  dsimp only at heToH_old hhTE_nm hhN_eq hmp_all hO_vNhi
  have hO_take : C.take C.length = C := List.take_length
  have hms_eq : O.movedSum = sumC := by rw [hOinv.movedSum_eq, hO_take]
  have hh1_not_t : h1 ∉ S.nodeHalfEdges t := fun hm => by
    have := ((hV.node_dll t ht_lt ht_act).1.bounds h1 hm).2; wr_omega
  have hh2_not_t : h2 ∉ S.nodeHalfEdges t := fun hm => by
    have := ((hV.node_dll t ht_lt ht_act).1.bounds h2 hm).2; wr_omega
  have hSt' : Sfin.StructValid :=
    ⟨by simp [Sfin, hlen_nA], by simp [Sfin, hlen_nIL], by simp [Sfin, hlen_nLE],
     by simp [Sfin, hlen_nD], by simp [Sfin, hlen_nS], hlen_pe, hOinv.lenNEH,
     by simp [Sfin, hlen_teA], by simp [Sfin, hlen_teAH], by simp [Sfin, hlen_teAL],
     hOinv.lenHN, by simp [Sfin, hlen_hO], by simp [Sfin, hlen_hE],
     hOinv.lenHP, hOinv.lenHX, hOinv.lenHTE,
     by rw [haV_len, hlen_aV], by rw [haN_len, hlen_aN],
     by rw [hOinv.lenVG, hOinv.capV], by rw [hOinv.lenEToH, hOinv.capE],
     by simp [Sfin, hOinv.lenGM],
     hnCap, by dsimp only [Sfin]; wr_omega, hteCap, by dsimp only [Sfin]; wr_omega, by dsimp only [Sfin]; wr_omega,
     by dsimp only [Sfin]; rw [hOinv.capV, hhg_d_capV]; rw [hO_take] at hO_vNhi; wr_omega,
     hOinv.hg_valid, by dsimp only [Sfin]; rw [hOinv.lenGM]⟩
  have hAdhNew_slots : Sfin.teAdhSlots S.teNext = slots := by
    have hsll : ValidSLL (Sfin.teAdhHead.getD S.teNext 0) Sfin.aNext Sfin.adhNext slots := by
      dsimp only [Sfin]; rw [hg_getD_set_self (by wr_omega)]; exact hsl_sll
    exact (slotWalk_eq_of_validSLL hsll hSt'.adhNext_le).symm
  have hAdhNew_map : slots.map (fun a => aVert'.getD a 0) = ((bdOut'.take bdLen).map fun lv => S.vGlob.getD lv 0).reverse := by
    rw [hsl_map, hgbd_pref]
  have hAdhNew_nd : (slots.map (fun a => aVert'.getD a 0)).Nodup := by
    rw [hAdhNew_map, List.nodup_reverse]
    exact hbd_nd.map_on fun a ha b hb hab => by
      have ha' : a ∈ S.hg.toHGraph.bd C.toFinset := hbd_fin ▸ List.mem_toFinset.mpr ha
      have hb' : b ∈ S.hg.toHGraph.bd C.toFinset := hbd_fin ▸ List.mem_toFinset.mpr hb
      exact hV.arena_vGlob_inj tN ht_deg a (hbd_bridge.2.2.2.2 a ha').1 b (hbd_bridge.2.2.2.2 b hb').1 hab
  have hAdhNew_fin : (slots.map (fun a => aVert'.getD a 0)).toFinset =
      (S.hg.toHGraph.bd C.toFinset).image (fun lv => S.vGlob.getD lv 0) := by
    have hmem : ∀ v, v ∈ slots.map (fun a => aVert'.getD a 0) ↔
        v ∈ (bdOut'.take bdLen).map (fun lv => S.vGlob.getD lv 0) := fun v => by
      rw [hAdhNew_map, List.mem_reverse]
    apply Finset.ext; intro v
    rw [List.mem_toFinset, hmem, List.mem_map]
    simp only [Finset.mem_image, ← hbd_fin, List.mem_toFinset]; rfl
  have hAdhOld_slots : ∀ te, S.isActiveTE te → Sfin.teAdhSlots te = S.teAdhSlots te := fun te hte => by
    have ⟨hsll, _, _, _⟩ := hV.adh_sll te hte
    have hcongr : ValidSLL (Sfin.teAdhHead.getD te 0) Sfin.aNext Sfin.adhNext (S.teAdhSlots te) := by
      dsimp only [Sfin]; rw [hg_getD_set_ne (by have := hte.2.1; wr_omega)]
      refine (validSLL_mono_cap hsll (by wr_omega)).congr_nxt fun s hs => (ha_old s (hsll.bounds s hs).2).2
    exact (slotWalk_eq_of_validSLL hcongr hSt'.adhNext_le).symm
  have hslots_t_eq : Sfin.nodeHalfEdges t = O.slotsT :=
    (slotWalk_eq_of_validSLL hOinv.dll_t.toValidSLL (by dsimp only [Sfin]; wr_omega)).symm
  have hslots_tC_eq : Sfin.nodeHalfEdges S.nodeNext = O.slotsTC :=
    (slotWalk_eq_of_validSLL hOinv.dll_tC.toValidSLL (by dsimp only [Sfin]; wr_omega)).symm
  have hSp : IsSplitState S Sfin t C O.mapOut := by
    refine ⟨hSt', ht_lt, ht_act, ht_int, hCnd, hCsub, hCge2, hCcompl,
      rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only [Sfin]; wr_omega,
      le_trans hvNd_lo hOinv.vN_lo,
      by dsimp only [Sfin]; exact hg_getD_set_self (by wr_omega),
      fun x hx => by dsimp only [Sfin]; exact hg_getD_set_ne (Ne.symm hx),
      by dsimp only [Sfin]; exact hg_getD_set_self (by wr_omega),
      fun x hx => by dsimp only [Sfin]; exact hg_getD_set_ne (Ne.symm hx),
      fun x hx => by dsimp only [Sfin]; exact hg_getD_set_ne (Ne.symm hx),
      by dsimp only [Sfin]; rw [hg_getD_set_ne ht_ne_tC.symm, hg_getD_set_self (by wr_omega)],
      by dsimp only [Sfin]; exact hg_getD_set_self (by simp only [List.length_set, hlen_nD]; wr_omega),
      fun x h1' h2' => by dsimp only [Sfin]; rw [hg_getD_set_ne (Ne.symm h2'), hg_getD_set_ne (Ne.symm h1')],
      by dsimp only [Sfin]; rw [hg_getD_set_ne ht_ne_tC.symm, hg_getD_set_self (by wr_omega), hms_eq]; wr_omega,
      by dsimp only [Sfin]; rw [hg_getD_set_self (by simp only [List.length_set, hlen_nS]; wr_omega), hms_eq]; wr_omega,
      fun x h1' h2' => by dsimp only [Sfin]; rw [hg_getD_set_ne (Ne.symm h2'), hg_getD_set_ne (Ne.symm h1')],
      rfl, hpe_t, hpe_tC, hpe_o,
      by dsimp only [Sfin]; exact hg_getD_set_self (by wr_omega),
      fun te hne => by dsimp only [Sfin]; exact hg_getD_set_ne (Ne.symm hne),
      ?_, fun te hlt => ⟨by dsimp only [Sfin]; exact hg_getD_set_ne (by wr_omega),
        by dsimp only [Sfin]; exact hg_getD_set_ne (by wr_omega)⟩,
      ha_old,
      ?_, fun h hlt => by dsimp only [Sfin]; rw [hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)],
      fun h hlt => by dsimp only [Sfin]; rw [hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- adh_new
      refine ⟨by rw [hAdhNew_slots]; dsimp only [Sfin]; rw [hg_getD_set_self (by wr_omega)]; exact hsl_sll,
        by rw [hAdhNew_slots]; dsimp only [Sfin]; rw [hg_getD_set_self (by wr_omega)]; exact hsl_len,
        by dsimp only [Sfin]; exact hg_getD_set_self (by wr_omega),
        by rw [hAdhNew_slots]; exact hAdhNew_nd,
        by rw [hAdhNew_slots]; exact hAdhNew_fin,
        fun a ha => by
          rw [hAdhNew_slots] at ha
          have hm : aVert'.getD a 0 ∈ (S.hg.toHGraph.bd C.toFinset).image (fun lv => S.vGlob.getD lv 0) := by
            rw [← hAdhNew_fin, List.mem_toFinset, List.mem_map]; exact ⟨a, ha, rfl⟩
          obtain ⟨lv, hlv, hveq⟩ := Finset.mem_image.mp hm
          rw [← hveq]; exact (hbd_bridge.2.2.2.2 lv hlv).2.2⟩
    · -- hNew
      refine ⟨by dsimp only [Sfin]; rw [hhN_eq h1 (by wr_omega), ite_eq_right (fun hc => hh1_not_t hc.1),
          hhN'1_eq, hhN'_eq, hg_getD_set_ne (by wr_omega), hg_getD_set_self (by wr_omega)],
        by dsimp only [Sfin]; rw [hhN_eq h2 (by wr_omega), ite_eq_right (fun hc => hh2_not_t hc.1),
          hhN'1_eq, hg_getD_set_self (by simp only [hhN'_eq, List.length_set, hlen_hN]; wr_omega)],
        by dsimp only [Sfin]; rw [hg_getD_set_ne (by wr_omega), hg_getD_set_self (by wr_omega)],
        by dsimp only [Sfin]; rw [hg_getD_set_self (by simp only [List.length_set, hlen_hO]; wr_omega)],
        by dsimp only [Sfin]; rw [hg_getD_set_ne (by wr_omega), hg_getD_set_self (by wr_omega)],
        by dsimp only [Sfin]; rw [hg_getD_set_self (by simp only [List.length_set, hlen_hE]; wr_omega)]⟩
    · -- hNode_old
      intro te hte h hh
      have hlt_h : h < 2 * S.teNext := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl <;> have := hte.2.1 <;> wr_omega
      dsimp only [Sfin]; rw [hhN_eq h (by wr_omega), hO_take]
      have hactH : S.isActiveH h := by
        have hv := hV.te_valid te hte
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · exact ⟨by rw [hv.2.2.2.2.2.2.2.1]; exact hte, Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩
        · exact ⟨by rw [hv.2.2.2.2.2.2.2.2]; exact hte, Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩
      have hiff : h ∈ S.nodeHalfEdges t ↔ S.hNode.getD h 0 = t := by
        rw [(hV.node_dll t ht_lt ht_act).2.2.1]; exact ⟨fun h => h.2, fun h => ⟨hactH, h⟩⟩
      have hb_eq : hNode'_1.getD h 0 = S.hNode.getD h 0 := by
        rw [hhN'1_eq, hhN'_eq, hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]
      rw [hb_eq]; by_cases hc : S.hNode.getD h 0 = t ∧ S.hTorsoE.getD h 0 ∈ C
      · have hc' : h ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD h 0 ∈ C := ⟨hiff.mpr hc.1, hc.2⟩
        simp only [hc, hc']
      · have hc' : ¬ (h ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD h 0 ∈ C) := fun hm => hc ⟨hiff.mp hm.1, hm.2⟩
        simp only [hc, hc']
    · -- dll_other
      intro x hx hxa hxt
      have hxc : x ≠ S.nodeNext := by have := hV.active_lt x hx hxa; wr_omega
      have hdllS := (hV.node_dll x hx hxa).1
      have hdisj_x : ∀ h ∈ S.nodeHalfEdges x, h ∉ h1 :: S.nodeHalfEdges t ∧ h ∉ ([h2] : List ℕ) := fun h hh => by
        have hact := ((hV.node_dll x hx hxa).2.2.1 h).mp hh
        have hlt := (hdllS.bounds h hh).2
        refine ⟨fun hm => ?_, by simp; wr_omega⟩
        rcases List.mem_cons.mp hm with rfl | hmt
        · wr_omega
        · exact hxt (hact.2.symm.trans (((hV.node_dll t ht_lt ht_act).2.2.1 h).mp hmt).2)
      have hneh_x : Sfin.nEdgeHead.getD x 0 = S.nEdgeHead.getD x 0 := by
        dsimp only [Sfin]
        rw [hOinv.neh_other x hxt hxc, hnEH'1_o x hxc, hnEH'_o x hxt, hg_getD_set_ne (Ne.symm hxc)]
      have hcongr : ValidDLL (Sfin.nEdgeHead.getD x 0) Sfin.hPrev Sfin.hNext (2 * Sfin.teNext) (S.nodeHalfEdges x) := by
        rw [hneh_x]
        refine validDLL_congr (validDLL_mono_cap hdllS (by dsimp only [Sfin]; wr_omega)) ?_ ?_
        · intro h hh
          have ⟨h1n, h2n⟩ := hdisj_x h hh; have hlt := (hdllS.bounds h hh).2
          rw [(hOinv.hp_other h h1n h2n).1, (hpx'1_o h (by wr_omega) (by simp)).1,
            (hpx'_o h (by wr_omega) (fun hm => h1n (List.mem_cons_of_mem _ hm))).1]
        · intro h hh
          have ⟨h1n, h2n⟩ := hdisj_x h hh; have hlt := (hdllS.bounds h hh).2
          rw [(hOinv.hp_other h h1n h2n).2, (hpx'1_o h (by wr_omega) (by simp)).2,
            (hpx'_o h (by wr_omega) (fun hm => h1n (List.mem_cons_of_mem _ hm))).2]
      have heq_list : Sfin.nodeHalfEdges x = S.nodeHalfEdges x :=
        (slotWalk_eq_of_validSLL hcongr.toValidSLL (by dsimp only [Sfin]; wr_omega)).symm
      exact ⟨heq_list, heq_list.symm ▸ hcongr⟩
    · -- dll_t
      rw [hslots_t_eq]; exact ⟨hOinv.dll_t, fun h => by rw [hOinv.slotsT_mem, hO_take]⟩
    · -- dll_tC
      rw [hslots_tC_eq]; exact ⟨hOinv.dll_tC, fun h => by rw [hOinv.slotsTC_mem, hO_take]⟩
    · -- arena_other
      intro x hx hxa hxl0 hxt h hh
      have hnot_t : h ∉ S.nodeHalfEdges t := fun hm =>
        hxt ((((hV.node_dll x hx hxa).2.2.1 h).mp hh).2.symm.trans (((hV.node_dll t ht_lt ht_act).2.2.1 h).mp hm).2)
      let xN : S.ActiveNode := ⟨x, hx, hxa⟩
      have hxdeg : 2 ≤ S.activeTree.degree xN := by
        by_contra hlt; have := (hV.leaf_flag xN).1.mpr (by wr_omega); dsimp only [xN] at this; wr_omega
      have h1' := hV.arena_edge_of_half xN hxdeg h hh
      have hlt_e := (hhgV.mem_edges_iff.mp h1'.1).1
      have hlt_h := ((hV.node_dll x hx hxa).1.bounds h hh).2
      have hnotC : S.hTorsoE.getD h 0 ∉ C := fun hm => by
        have heT' := hCsub _ hm; simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT'
        obtain ⟨h', hh', heq⟩ := heT'
        have := (hV.arena_edge_of_half tN ht_deg h' hh').2.1
        rw [heq, h1'.2.1] at this; exact hnot_t (this ▸ hh')
      have hhte_eq : O.hTorsoE.getD h 0 = S.hTorsoE.getD h 0 := by
        rw [hhTE_nm h (fun hc => hnot_t hc.1), hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]
      have he_in_d : S.hTorsoE.getD h 0 ∈ hg_d.toHGraph.edges := by
        rw [hhg_d_edges]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1'.1)
      refine ⟨hhte_eq,
        by rw [hhte_eq]; exact (hOinv.edges_eq _).mpr (Or.inl ⟨he_in_d, hO_take.symm ▸ hnotC⟩),
        by rw [hhte_eq, heToH_old _ (by wr_omega), hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega), h1'.2.1],
        by rw [hhte_eq, hOinv.inc_old _ he_in_d (hO_take.symm ▸ hnotC), hhg_d_inc_old _ h1'.1]⟩
    · -- arena_t
      intro h hh; rw [hslots_t_eq, hOinv.slotsT_mem, hO_take] at hh
      rcases hh with rfl | ⟨hhS, hnotC⟩
      · have hhte : O.hTorsoE.getD h1 0 = S.hg.edgeNext := by
          rw [hhTE_nm h1 (fun hc => hh1_not_t hc.1), hg_getD_set_ne (by wr_omega), hg_getD_set_self (by wr_omega)]
        have heT_notC : S.hg.edgeNext ∉ C := fun hm => by have := (hhgV.mem_edges_iff.mp (hC_in_hg _ hm)).1; wr_omega
        have heT_in_d : S.hg.edgeNext ∈ hg_d.toHGraph.edges := by
          rw [hhg_d_edges]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hinc_heT : O.hg.toHGraph.inc S.hg.edgeNext = S.hg.toHGraph.bd C.toFinset := by
          rw [hOinv.inc_old _ heT_in_d (hO_take.symm ▸ heT_notC), hhg_d_inc_heT]
        refine ⟨by rw [hhte]; exact (hOinv.edges_eq _).mpr (Or.inl ⟨heT_in_d, hO_take.symm ▸ heT_notC⟩),
          by rw [hhte, heToH_old _ (by wr_omega), hg_getD_set_ne (by wr_omega), hg_getD_set_self (by wr_omega)],
          ?_, fun lv hlv => by rw [hhte, hinc_heT] at hlv; exact (hbd_bridge.2.2.2.2 lv hlv).1⟩
        dsimp only [Sfin]; rw [hhte, hinc_heT, hg_getD_set_ne (by wr_omega), hg_getD_set_self (by wr_omega), hAdhNew_slots, hAdhNew_fin]
        refine Finset.image_congr fun lv hlv => ?_
        have hlt := (hbd_bridge.2.2.2.2 lv hlv).2.1
        rw [hOinv.vG_old lv (lt_of_lt_of_le hlt hvNd_lo), hvGd_old lv hlt]
      · have h1' := hV.arena_edge_of_half tN ht_deg h hhS
        have hact := ((hV.node_dll t ht_lt ht_act).2.2.1 h).mp hhS
        have hlt_h := ((hV.node_dll t ht_lt ht_act).1.bounds h hhS).2
        have hlt_e := (hhgV.mem_edges_iff.mp h1'.1).1
        have hhte : O.hTorsoE.getD h 0 = S.hTorsoE.getD h 0 := by
          rw [hhTE_nm h (fun hc => hnotC (hO_take ▸ hc.2)), hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]
        have he_in_d : S.hTorsoE.getD h 0 ∈ hg_d.toHGraph.edges := by
          rw [hhg_d_edges]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1'.1)
        have hinc_eq : O.hg.toHGraph.inc (S.hTorsoE.getD h 0) = S.hg.toHGraph.inc (S.hTorsoE.getD h 0) := by
          rw [hOinv.inc_old _ he_in_d (hO_take.symm ▸ hnotC), hhg_d_inc_old _ h1'.1]
        refine ⟨by rw [hhte]; exact (hOinv.edges_eq _).mpr (Or.inl ⟨he_in_d, hO_take.symm ▸ hnotC⟩),
          by rw [hhte, heToH_old _ (by wr_omega), hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega), h1'.2.1],
          ?_, fun lv hlv => by
            rw [hhte, hinc_eq] at hlv
            exact HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hhS, rfl⟩), hlv⟩⟩
        dsimp only [Sfin]; rw [hhte, hinc_eq, hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega), hAdhOld_slots _ hact.1.1]
        have hmap_v : (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).image (fun lv => O.vGlob.getD lv 0) =
            (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).image (fun lv => S.vGlob.getD lv 0) :=
          Finset.image_congr fun lv hlv => by
            have hlt := (hV.arena_verts_lt _ h1'.1 lv hlv).1
            rw [hOinv.vG_old lv (lt_of_lt_of_le hlt hvNd_lo), hvGd_old lv hlt]
        have hmap_a : (S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => aVert'.getD a 0) =
            (S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S.aVert.getD a 0) :=
          List.map_congr_left fun a ha => (ha_old a ((hV.adh_sll _ hact.1.1).1.bounds a ha).2).1
        rw [hmap_v, hmap_a, h1'.2.2]
    · -- arena_t_old_preserved
      intro h hhS hnotC
      have hlt_h := ((hV.node_dll t ht_lt ht_act).1.bounds h hhS).2
      dsimp only [Sfin]; rw [hhTE_nm h (fun hc => hnotC (hO_take ▸ hc.2)),
        hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]
    · -- arena_tC
      intro h hh; rw [hslots_tC_eq, hOinv.slotsTC_mem, hO_take] at hh
      rcases hh with rfl | ⟨hhS, heC⟩
      · have hhte : O.hTorsoE.getD h2 0 = S.hg.edgeNext + 1 := by
          rw [hhTE_nm h2 (fun hc => hh2_not_t hc.1), hg_getD_set_self (by simp only [List.length_set, hlen_hTE]; wr_omega)]
        have heTC_notC : S.hg.edgeNext + 1 ∉ C := fun hm => by have := (hhgV.mem_edges_iff.mp (hC_in_hg _ hm)).1; wr_omega
        have heTC_in_d : S.hg.edgeNext + 1 ∈ hg_d.toHGraph.edges := by rw [hhg_d_edges]; exact Finset.mem_insert_self _ _
        have hinc_heTC : O.hg.toHGraph.inc (S.hg.edgeNext + 1) = hg_d.toHGraph.inc (S.hg.edgeNext + 1) :=
          hOinv.inc_old _ heTC_in_d (hO_take.symm ▸ heTC_notC)
        refine ⟨by rw [hhte]; exact (hOinv.edges_eq _).mpr (Or.inl ⟨heTC_in_d, hO_take.symm ▸ heTC_notC⟩),
          by rw [hhte, heToH_old _ (by wr_omega), hg_getD_set_self (by simp only [List.length_set, hlen_eT]; wr_omega)],
          ?_, fun lv hlv => by rw [hhte] at hlv; exact (hOinv.heNewTC_props lv hlv).1⟩
        dsimp only [Sfin]; rw [hhte, hg_getD_set_self (by simp only [List.length_set, hlen_hE]; wr_omega), hAdhNew_slots, hAdhNew_fin, hinc_heTC]
        have hmap_eq : (hg_d.toHGraph.inc (S.hg.edgeNext + 1)).image (fun lv => O.vGlob.getD lv 0) =
            (hg_d.toHGraph.inc (S.hg.edgeNext + 1)).image (fun lv => vGlob'.getD lv 0) :=
          Finset.image_congr fun lv hlv => hOinv.vG_old lv (hdst_d_p lv hlv)
        rw [hmap_eq, hdst_d_img]
      · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp heC
        have hgetj : C.getD j 0 = S.hTorsoE.getD h 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hjeq]; rfl
        have hmp := hmp_all j hj
        have hh_eq : S.eToH.getD (C.getD j 0) 0 = h := by
          rw [hgetj]; exact (hV.arena_edge_of_half tN ht_deg h hhS).2.1
        rw [hh_eq] at hmp
        have hact := ((hV.node_dll t ht_lt ht_act).2.2.1 h).mp hhS
        have hlt_h := ((hV.node_dll t ht_lt ht_act).1.bounds h hhS).2
        have h1' := hV.arena_edge_of_half tN ht_deg h hhS
        refine ⟨by rw [hmp.1]; exact (hOinv.edges_eq _).mpr (Or.inr ⟨j, hj, rfl⟩),
          by rw [hmp.1]; exact hmp.2.1, ?_, fun lv hlv => by rw [hmp.1] at hlv; exact (hmp.2.2.2.1 lv hlv).1⟩
        dsimp only [Sfin]; rw [hmp.1, hmp.2.2.2.2, hgetj, hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega), hAdhOld_slots _ hact.1.1]
        have hmap_a : (S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => aVert'.getD a 0) =
            (S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S.aVert.getD a 0) :=
          List.map_congr_left fun a ha => (ha_old a ((hV.adh_sll _ hact.1.1).1.bounds a ha).2).1
        rw [hmap_a, h1'.2.2]
    · -- arena_cover
      intro he hhe
      rcases (hOinv.edges_eq he).mp hhe with ⟨he_d, hnotC⟩ | ⟨j, hj, rfl⟩
      · rw [hO_take] at hnotC
        rw [hhg_d_edges, Finset.mem_insert, Finset.mem_insert] at he_d
        rcases he_d with rfl | rfl | heS
        · refine ⟨S.nodeNext, by dsimp only [Sfin]; wr_omega, by dsimp only [Sfin]; exact hg_getD_set_self (by wr_omega),
            by dsimp only [Sfin]; exact hg_getD_set_self (by wr_omega), ?_, ?_⟩
          · have heT2 : O.eToH.getD (S.hg.edgeNext + 1) 0 = h2 := by
              rw [heToH_old _ (by wr_omega), hg_getD_set_self (by simp only [List.length_set, hlen_eT]; wr_omega)]
            rw [hslots_tC_eq, heT2, hOinv.slotsTC_mem]; exact Or.inl rfl
          · have heT2 : O.eToH.getD (S.hg.edgeNext + 1) 0 = h2 := by
              rw [heToH_old _ (by wr_omega), hg_getD_set_self (by simp only [List.length_set, hlen_eT]; wr_omega)]
            rw [heT2, hhTE_nm h2 (fun hc => hh2_not_t hc.1), hg_getD_set_self (by simp only [List.length_set, hlen_hTE]; wr_omega)]
        · refine ⟨t, ht_lt, by dsimp only [Sfin]; rw [hg_getD_set_ne ht_ne_tC.symm]; exact ht_act,
            by dsimp only [Sfin]; rw [hg_getD_set_ne ht_ne_tC.symm]; exact ht_int, ?_, ?_⟩
          · have heT1 : O.eToH.getD S.hg.edgeNext 0 = h1 := by
              rw [heToH_old _ (by wr_omega), hg_getD_set_ne (by wr_omega), hg_getD_set_self (by wr_omega)]
            rw [hslots_t_eq, heT1, hOinv.slotsT_mem]; exact Or.inl rfl
          · have heT1 : O.eToH.getD S.hg.edgeNext 0 = h1 := by
              rw [heToH_old _ (by wr_omega), hg_getD_set_ne (by wr_omega), hg_getD_set_self (by wr_omega)]
            rw [heT1, hhTE_nm h1 (fun hc => hh1_not_t hc.1), hg_getD_set_ne (by wr_omega), hg_getD_set_self (by wr_omega)]
        · obtain ⟨x, hxdeg, hxh, hxhe⟩ := hV.arena_edges_cover he heS
          have hxc : x.1 ≠ S.nodeNext := by have := hV.active_lt x.1 x.2.1 x.2.2; wr_omega
          have hxl0 : S.nIsLeaf.getD x.1 0 = 0 := by
            rcases (hV.leaf_flag x).2 with h0 | h1'; exact h0; have := (hV.leaf_flag x).1.mp h1'; wr_omega
          have hlt_e := (hhgV.mem_edges_iff.mp heS).1
          have heT_O : O.eToH.getD he 0 = S.eToH.getD he 0 := by
            rw [heToH_old he (by wr_omega), hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]
          have hlt_h := ((hV.node_dll x.1 x.2.1 x.2.2).1.bounds _ hxh).2
          refine ⟨x.1, x.2.1, by dsimp only [Sfin]; rw [hg_getD_set_ne (Ne.symm hxc)]; exact x.2.2,
            by dsimp only [Sfin]; rw [hg_getD_set_ne (Ne.symm hxc)]; exact hxl0, ?_, ?_⟩
          · rw [heT_O]
            by_cases hxt : x.1 = t
            · rw [hxt, hslots_t_eq, hOinv.slotsT_mem, hO_take]
              exact Or.inr ⟨hxt ▸ hxh, by rwa [hxhe]⟩
            · have hdllS := (hV.node_dll x.1 x.2.1 x.2.2).1
              have hdisj_x : ∀ h' ∈ S.nodeHalfEdges x.1, h' ∉ h1 :: S.nodeHalfEdges t ∧ h' ∉ ([h2] : List ℕ) := fun h' hh' => by
                have hact' := ((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 h').mp hh'
                have hlt' := (hdllS.bounds h' hh').2
                refine ⟨fun hm => ?_, by simp; wr_omega⟩
                rcases List.mem_cons.mp hm with rfl | hmt; wr_omega
                exact hxt (hact'.2.symm.trans (((hV.node_dll t ht_lt ht_act).2.2.1 h').mp hmt).2)
              have hneh_x : Sfin.nEdgeHead.getD x.1 0 = S.nEdgeHead.getD x.1 0 := by
                dsimp only [Sfin]; rw [hOinv.neh_other x.1 hxt hxc, hnEH'1_o x.1 hxc, hnEH'_o x.1 hxt, hg_getD_set_ne (Ne.symm hxc)]
              have hcongr : ValidDLL (Sfin.nEdgeHead.getD x.1 0) Sfin.hPrev Sfin.hNext (2 * Sfin.teNext) (S.nodeHalfEdges x.1) := by
                rw [hneh_x]
                refine validDLL_congr (validDLL_mono_cap hdllS (by dsimp only [Sfin]; wr_omega)) ?_ ?_
                · intro h' hh'; have ⟨h1n, h2n⟩ := hdisj_x h' hh'; have hlt' := (hdllS.bounds h' hh').2
                  rw [(hOinv.hp_other h' h1n h2n).1, (hpx'1_o h' (by wr_omega) (by simp)).1,
                    (hpx'_o h' (by wr_omega) (fun hm => h1n (List.mem_cons_of_mem _ hm))).1]
                · intro h' hh'; have ⟨h1n, h2n⟩ := hdisj_x h' hh'; have hlt' := (hdllS.bounds h' hh').2
                  rw [(hOinv.hp_other h' h1n h2n).2, (hpx'1_o h' (by wr_omega) (by simp)).2,
                    (hpx'_o h' (by wr_omega) (fun hm => h1n (List.mem_cons_of_mem _ hm))).2]
              have heq_list : Sfin.nodeHalfEdges x.1 = S.nodeHalfEdges x.1 :=
                (slotWalk_eq_of_validSLL hcongr.toValidSLL (by dsimp only [Sfin]; wr_omega)).symm
              rw [heq_list]; exact hxh
          · rw [heT_O, hhTE_nm _ (fun hc => hnotC (by rw [← hxhe, ← hO_take]; exact hc.2)),
              hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega), hxhe]
      · have hmp := hmp_all j hj
        have hejC : C.getD j 0 ∈ C := by
          have h1' : C.getD j 0 = C[j]'hj := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
          rw [h1']; exact List.getElem_mem hj
        have hejT := hCsub _ hejC
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hejT
        obtain ⟨h', hh', heq⟩ := hejT
        have hh_eq : S.eToH.getD (C.getD j 0) 0 = h' := by rw [← heq]; exact (hV.arena_edge_of_half tN ht_deg h' hh').2.1
        refine ⟨S.nodeNext, by dsimp only [Sfin]; wr_omega, by dsimp only [Sfin]; exact hg_getD_set_self (by wr_omega),
          by dsimp only [Sfin]; exact hg_getD_set_self (by wr_omega), ?_, ?_⟩
        · rw [hslots_tC_eq, hmp.2.1, hh_eq, hOinv.slotsTC_mem, hO_take]
          exact Or.inr ⟨hh', heq.symm ▸ hejC⟩
        · rw [hmp.2.1]; exact hmp.1
    · -- vGlob_old
      intro lv hlv; rw [hOinv.vG_old lv (lt_of_lt_of_le hlv hvNd_lo), hvGd_old lv hlv]
    · -- arena_verts_lt
      intro he hhe lv hlv
      rcases (hOinv.edges_eq he).mp hhe with ⟨he_d, hnotC⟩ | ⟨j, hj, rfl⟩
      · rw [hO_take] at hnotC
        rw [hhg_d_edges, Finset.mem_insert, Finset.mem_insert] at he_d
        rcases he_d with rfl | rfl | heS
        · have hp := hOinv.heNewTC_props lv hlv; exact ⟨hp.2.1, hp.2.2.1⟩
        · have hinc : O.hg.toHGraph.inc S.hg.edgeNext = S.hg.toHGraph.bd C.toFinset := by
            rw [hOinv.inc_old _ (by rw [hhg_d_edges]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (hO_take.symm ▸ hnotC),
              hhg_d_inc_heT]
          rw [hinc] at hlv
          have hp := (hbd_bridge.2.2.2.2 lv hlv).2
          refine ⟨lt_of_lt_of_le (lt_of_lt_of_le hp.1 hvNd_lo) hOinv.vN_lo, ?_⟩
          rw [hOinv.vG_old lv (lt_of_lt_of_le hp.1 hvNd_lo), hvGd_old lv hp.1]; exact hp.2
        · have hinc : O.hg.toHGraph.inc he = S.hg.toHGraph.inc he := by
            rw [hOinv.inc_old he (by rw [hhg_d_edges]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem heS))
              (hO_take.symm ▸ hnotC), hhg_d_inc_old he heS]
          rw [hinc] at hlv
          have hp := hV.arena_verts_lt he heS lv hlv
          refine ⟨lt_of_lt_of_le (lt_of_lt_of_le hp.1 hvNd_lo) hOinv.vN_lo, ?_⟩
          rw [hOinv.vG_old lv (lt_of_lt_of_le hp.1 hvNd_lo), hvGd_old lv hp.1]; exact hp.2
      · have hp := (hmp_all j hj).2.2.2.1 lv hlv; exact ⟨hp.2.1, hp.2.2.1⟩
    · -- arena_tC_vGlob_inj
      have hmark_tC : ∀ lv ∈ Sfin.torsoVertSet S.nodeNext, O.gMark.getD (O.vGlob.getD lv 0) 0 = lv + 1 := fun lv hlv => by
        obtain ⟨he, hhe, hlv'⟩ := HGraph.mem_edgeVerts.mp hlv
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
        obtain ⟨h, hh, rfl⟩ := hhe
        rw [hslots_tC_eq, hOinv.slotsTC_mem, hO_take] at hh
        rcases hh with rfl | ⟨hhS, heC⟩
        · have hhte : O.hTorsoE.getD h2 0 = S.hg.edgeNext + 1 := by
            rw [hhTE_nm h2 (fun hc => hh2_not_t hc.1), hg_getD_set_self (by simp only [List.length_set, hlen_hTE]; wr_omega)]
          rw [hhte] at hlv'; exact (hOinv.heNewTC_props lv hlv').2.2.2
        · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp heC
          have hgetj : C.getD j 0 = S.hTorsoE.getD h 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hjeq]; rfl
          have hmp := hmp_all j hj
          have hh_eq : S.eToH.getD (C.getD j 0) 0 = h := by
            rw [hgetj]; exact (hV.arena_edge_of_half tN ht_deg h hhS).2.1
          rw [hh_eq] at hmp; rw [hmp.1] at hlv'
          exact (hmp.2.2.2.1 lv hlv').2.2.2
      intro lv₁ h1' lv₂ h2' heq
      have m1 := hmark_tC lv₁ h1'; have m2 := hmark_tC lv₂ h2'
      dsimp only [Sfin] at heq; rw [heq] at m1; wr_omega
    · -- mapOut_spec
      intro j hj
      have hmp := hOinv.moved_props j hj
      have hejC : C.getD j 0 ∈ C := by
        have h1' : C.getD j 0 = C[j]'hj := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
        rw [h1']; exact List.getElem_mem hj
      have hejT := hCsub _ hejC
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hejT
      obtain ⟨h', hh', heq⟩ := hejT
      have hh_eq : S.eToH.getD (C.getD j 0) 0 = h' := by rw [← heq]; exact (hV.arena_edge_of_half tN ht_deg h' hh').2.1
      refine ⟨hmp.2.2.1.trans hmp.1.symm, ?_⟩
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map]
      exact ⟨h', by rw [hslots_tC_eq, hOinv.slotsTC_mem, hO_take]; exact Or.inr ⟨hh', heq.symm ▸ hejC⟩,
        by rw [← hh_eq, hmp.1, hmp.2.2.1]⟩
  have hVA' := (isSplitState_valid hVA hSp).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  have hAddrs' : L.AddrsOk Sfin w :=
    hAddrs.of_same_caps rfl rfl rfl rfl (by dsimp only [Sfin]; rw [hOinv.capV, hhg_d_capV])
      (by dsimp only [Sfin]; rw [hOinv.capE, hhg_d_capE])
      (by dsimp only [Sfin]; rw [hOinv.capI, hhg_d_capI])
  exact ⟨hSp, hVA', hAddrs'⟩

/-- Pure pre-loop proof of `splitLoopPre` for `sbdSplit`, factored out of `sbdSplit_meets`
so `omega` runs in a clean context with zero `SE` overhead. -/
lemma sbdSplit_pre_loop {w : ℕ} {G : HGraph ℕ ℕ} {L : SBDLayout} {S : SBDState}
    {t : ℕ} {C touched mapOut : List ℕ}
    (hVA : S.ValidAdh G)
    (ht_lt : t < S.capN) (ht_act : S.nActive.getD t 0 = 1) (ht_int : S.nIsLeaf.getD t 0 = 0)
    (hCnd : C.Nodup) (hCsub : ∀ e ∈ C, e ∈ S.torsoEdgeSet t)
    (hnCap : S.nodeNext + 1 ≤ S.capN) (hteCap : S.teNext + 1 ≤ S.capTE)
    (hvCap : S.vNext + 2 * (C.map fun e => (S.hg.toHGraph.inc e).card).sum ≤ S.hg.capV)
    (heCap : S.hg.edgeNext + C.length + 2 ≤ S.hg.capE)
    (hiCap : S.hg.incNext + 3 * (C.map fun e => (S.hg.toHGraph.inc e).card).sum ≤ S.hg.capI)
    (htcCap : 2 * (C.map fun e => (S.hg.toHGraph.inc e).card).sum ≤ touched.length)
    (hmoCap : C.length ≤ mapOut.length)
    (hvW : S.vNext + 2 * (C.map fun e => (S.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w)
    (_h2sumW : 2 * (C.map fun e => (S.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w)
    (hnumW : S.hg.numEdges + 4 < 2 ^ w)
    (htotW : S.hg.totalInc + 3 * (C.map fun e => (S.hg.toHGraph.inc e).card).sum < 2 ^ w)
    (hdegW : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + C.length + 3 < 2 ^ w)
    (hCsumW : C.length + 2 * (C.map fun e => (S.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w)
    (hAddrs : L.AddrsOk S w)
    {nEdgeHead' hNode' hPrev' hNext' nEdgeHead'_1 hNode'_1 hPrev'_1 hNext'_1 : List ℕ}
    (hnEH'_len : nEdgeHead'.length = (S.nEdgeHead.set S.nodeNext 0).length)
    (hnEH'1_len : nEdgeHead'_1.length = nEdgeHead'.length)
    (hnEH'1_o : ∀ t' ≠ S.nodeNext, nEdgeHead'_1.getD t' 0 = nEdgeHead'.getD t' 0)
    (hhN'_eq : hNode' = S.hNode.set (2 * S.teNext) t)
    (hhN'1_eq : hNode'_1 = hNode'.set (2 * S.teNext + 1) S.nodeNext)
    (hhN'_len : hNode'.length = S.hNode.length) (hhN'1_len : hNode'_1.length = hNode'.length)
    (hhP'_len : hPrev'.length = S.hPrev.length) (hhP'1_len : hPrev'_1.length = hPrev'.length)
    (hhX'_len : hNext'.length = S.hNext.length) (hhX'1_len : hNext'_1.length = hNext'.length)
    (hdll_t_a : ValidDLL (nEdgeHead'.getD t 0) hPrev' hNext' (2 * (S.teNext + 1)) (2 * S.teNext :: S.nodeHalfEdges t))
    (hdll_tC_b : ValidDLL (nEdgeHead'_1.getD S.nodeNext 0) hPrev'_1 hNext'_1 (2 * (S.teNext + 1)) [2 * S.teNext + 1])
    (hpx'1_o : ∀ x, x ≠ 2 * S.teNext + 1 → x ∉ ([] : List ℕ) →
      hPrev'_1.getD x 0 = hPrev'.getD x 0 ∧ hNext'_1.getD x 0 = hNext'.getD x 0)
    {hg_d : HGState} {vGlob' gMark' touched' : List ℕ} {vNext' tLen' : ℕ}
    (hhg_dV : hg_d.Valid)
    (hhg_d_capV : hg_d.capV = S.hg.capV) (hhg_d_capE : hg_d.capE = S.hg.capE) (hhg_d_capI : hg_d.capI = S.hg.capI)
    (hhg_d_eN : hg_d.edgeNext = S.hg.edgeNext + 2)
    (hhg_d_iN : hg_d.incNext = S.hg.incNext + 2 * S.hg.toHGraph.lam C.toFinset)
    (hhg_d_num : hg_d.numEdges = S.hg.numEdges + 2)
    (hhg_d_tot : hg_d.totalInc = S.hg.totalInc + 2 * S.hg.toHGraph.lam C.toFinset)
    (hhg_d_edges : hg_d.toHGraph.edges = insert (S.hg.edgeNext + 1) (insert S.hg.edgeNext S.hg.toHGraph.edges))
    (hhg_d_inc_old : ∀ e ∈ S.hg.toHGraph.edges, hg_d.toHGraph.inc e = S.hg.toHGraph.inc e)
    (hhg_d_vDeg : ∀ v < S.hg.capV, hg_d.vDeg.getD v 0 ≤ S.hg.vDeg.getD v 0 + 2)
    (hvGd_len : vGlob'.length = S.vGlob.length) (hgMd_len : gMark'.length = S.gMark.length)
    (htcd_len : touched'.length = touched.length)
    (hvNd_lo : S.vNext ≤ vNext') (hvNd_hi : vNext' ≤ S.vNext + S.hg.toHGraph.lam C.toFinset)
    (htLd_hi : tLen' ≤ S.hg.toHGraph.lam C.toFinset)
    (hvGd_old : ∀ lv < S.vNext, vGlob'.getD lv 0 = S.vGlob.getD lv 0)
    (hdst_d_p : ∀ lv ∈ hg_d.toHGraph.inc (S.hg.edgeNext + 1), lv < vNext' ∧ vGlob'.getD lv 0 < S.gMark.length ∧
      gMark'.getD (vGlob'.getD lv 0) 0 = lv + 1)
    (hgMd_inv : ∀ gx < S.gMark.length, 0 < gMark'.getD gx 0 →
      gMark'.getD gx 0 - 1 < vNext' ∧ vGlob'.getD (gMark'.getD gx 0 - 1) 0 = gx)
    (hgMd_new : ∀ gx < S.gMark.length, S.gMark.getD gx 0 = 0 → 0 < gMark'.getD gx 0 →
      S.vNext ≤ gMark'.getD gx 0 - 1)
    (htcd_b : ∀ j < tLen', touched'.getD j 0 < S.gMark.length)
    (htcd_nz : ∀ gx < S.gMark.length, gMark'.getD gx 0 ≠ 0 → ∃ j < tLen', touched'.getD j 0 = gx) :
    splitLoopPre w
      (SplitLoopIn.mk L S t S.nodeNext S.teNext (S.nParEdge.getD t 0) C
        hg_d vGlob' gMark'
        ((S.eToH.set S.hg.edgeNext (2 * S.teNext)).set (S.hg.edgeNext + 1) (2 * S.teNext + 1))
        nEdgeHead'_1 hNode'_1 hPrev'_1 hNext'_1
        ((S.hTorsoE.set (2 * S.teNext) S.hg.edgeNext).set (2 * S.teNext + 1) (S.hg.edgeNext + 1))
        (S.teAdhLen.set S.teNext (S.hg.toHGraph.lam C.toFinset))
        ((S.hEdge.set (2 * S.teNext) S.teNext).set (2 * S.teNext + 1) S.teNext)
        touched' mapOut vNext' tLen'
        (2 * S.teNext :: S.nodeHalfEdges t) [2 * S.teNext + 1] S.hg.edgeNext (S.hg.edgeNext + 1)) := by
  have hV := hVA.1; have hhgV := hV.hg_valid
  let tN : S.ActiveNode := ⟨t, ht_lt, ht_act⟩
  have ht_lt_next : t < S.nodeNext := hV.active_lt t ht_lt ht_act
  have ht_ne_tC : t ≠ S.nodeNext := by wr_omega
  have ht_deg : 2 ≤ S.activeTree.degree tN := by
    by_contra hlt; have := (hV.leaf_flag tN).1.mpr (by wr_omega); dsimp only [tN] at this; wr_omega
  have hC_in_hg : ∀ e ∈ C, e ∈ S.hg.toHGraph.edges := fun e he => by
    have heT := hCsub e he; simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
    obtain ⟨h, hh, rfl⟩ := heT; exact (hV.arena_edge_of_half tN ht_deg h hh).1
  have hlam_le : S.hg.toHGraph.lam C.toFinset ≤ (C.map fun e => (S.hg.toHGraph.inc e).card).sum :=
    lam_le_sumC S.hg.toHGraph hC_in_hg
  have hgM0_zero : ∀ gx < S.gMark.length, S.gMark.getD gx 0 = 0 := fun gx hgx => by
    rw [hV.gMark_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hV.gMark_zero] at hgx; exact hgx),
      List.getElem_replicate]; rfl
  have hdll_t_b : ValidDLL (nEdgeHead'_1.getD t 0) hPrev'_1 hNext'_1 (2 * (S.teNext + 1)) (2 * S.teNext :: S.nodeHalfEdges t) := by
    rw [hnEH'1_o t ht_ne_tC]
    refine validDLL_congr hdll_t_a ?_ ?_
    · intro x hx
      have hne2 : x ≠ 2 * S.teNext + 1 := by
        rcases List.mem_cons.mp hx with rfl | hxS; wr_omega
        have := ((hV.node_dll t ht_lt ht_act).1.bounds x hxS).2; wr_omega
      exact (hpx'1_o x hne2 (by simp)).1
    · intro x hx
      have hne2 : x ≠ 2 * S.teNext + 1 := by
        rcases List.mem_cons.mp hx with rfl | hxS; wr_omega
        have := ((hV.node_dll t ht_lt ht_act).1.bounds x hxS).2; wr_omega
      exact (hpx'1_o x hne2 (by simp)).2
  have hte_pos := hV.teNext_pos
  have hlen_nEH := hV.len_nEdgeHead; have hlen_hN := hV.len_hNode
  have hlen_hP := hV.len_hPrev; have hlen_hX := hV.len_hNext
  have hlen_hTE := hV.len_hTorsoE; have hlen_teAL := hV.len_teAdhLen
  have hlen_hE := hV.len_hEdge; have hlen_eT := hV.len_eToH
  dsimp only [splitLoopPre]
  refine ⟨hV.toStructValid, ht_lt, ht_act, ht_int, rfl, by wr_omega, ht_ne_tC, rfl, by wr_omega,
    hCnd, hCsub, ?_, ?_, (hV.node_dll t ht_lt ht_act).1.nodup,
    hhg_dV, hhg_d_capV, hhg_d_capE, hhg_d_capI, ?_, ?_, ?_, ?_,
    hvNd_lo, hvGd_old, ?_, fun j hj => by rw [← hV.len_gMark]; exact htcd_b j hj,
    fun gx hgx => htcd_nz gx (hV.len_gMark.symm ▸ hgx),
    by rw [hvGd_len, hV.len_vGlob, hhg_d_capV],
    by rw [hgMd_len, hV.len_gMark], by simp [hlen_eT, hhg_d_capE],
    by rw [hnEH'1_len, hnEH'_len]; simp [hlen_nEH],
    by rw [hhN'1_len, hhN'_len, hlen_hN],
    by rw [hhP'1_len, hhP'_len, hlen_hP],
    by rw [hhX'1_len, hhX'_len, hlen_hX],
    by simp [hlen_hTE], by simp [hlen_teAL], by simp [hlen_hE],
    ?_, ?_, hdll_t_b, hdll_tC_b, fun h => by simp, fun h => by simp, ?_, hAddrs⟩
  · intro h hh
    have h1' := hV.arena_edge_of_half tN ht_deg h hh
    have hact := ((hV.node_dll t ht_lt ht_act).2.2.1 h).mp hh
    have hlt_h : h < 2 * S.teNext := ((hV.node_dll t ht_lt ht_act).1.bounds h hh).2
    have hhe_eq : ((S.hEdge.set (2 * S.teNext) S.teNext).set (2 * S.teNext + 1) S.teNext).getD h 0 = S.hEdge.getD h 0 := by
      rw [hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]
    have htal_eq : (S.teAdhLen.set S.teNext (S.hg.toHGraph.lam C.toFinset)).getD (S.hEdge.getD h 0) 0 = S.teAdhLen.getD (S.hEdge.getD h 0) 0 :=
      hg_getD_set_ne (by have := hact.1.1.2.1; wr_omega)
    refine ⟨h1'.1, h1'.2.1, hact.1.1.2.1, by rw [hhe_eq, htal_eq]; exact SBDState.arena_inc_card_eq_adhLen hV ht_deg hh,
      fun lv hlv => hV.arena_verts_lt _ h1'.1 lv hlv, fun lv₁ hlv1 lv₂ hlv2 =>
        hV.arena_vGlob_inj tN ht_deg lv₁
          (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩), hlv1⟩)
          lv₂ (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩), hlv2⟩)⟩
  · intro h hh; have := (hV.node_dll t ht_lt ht_act).1.bounds h hh; wr_omega
  · intro e heC
    have heS := hC_in_hg e heC; have hltS := (hhgV.mem_edges_iff.mp heS).1
    exact ⟨by rw [hhg_d_edges]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem heS),
      by wr_omega, hhg_d_inc_old e heS⟩
  · rw [hhg_d_edges]; exact Finset.mem_insert_self _ _
  · intro hm; have := (hhgV.mem_edges_iff.mp (hC_in_hg _ hm)).1; wr_omega
  · intro lv hlv
    have hp := hdst_d_p lv hlv
    have hge : S.vNext ≤ lv := by
      have := hgMd_new _ hp.2.1 (hgM0_zero _ hp.2.1) (by wr_omega); rw [hp.2.2] at this; wr_omega
    exact ⟨hge, hp.1, by rw [← hV.len_gMark]; exact hp.2.1, hp.2.2⟩
  · intro gx hgx hpos
    have h1' := hgMd_inv gx (hV.len_gMark.symm ▸ hgx) hpos
    have h2' := hgMd_new gx (hV.len_gMark.symm ▸ hgx) (hgM0_zero gx (hV.len_gMark.symm ▸ hgx)) hpos
    exact ⟨h2', h1'.1, h1'.2⟩
  · intro e heC; have := (hhgV.mem_edges_iff.mp (hC_in_hg e heC)).1
    rw [hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]
  · intro h hh
    have hlt := ((hV.node_dll t ht_lt ht_act).1.bounds h hh).2
    have hact := ((hV.node_dll t ht_lt ht_act).2.2.1 h).mp hh
    refine ⟨by rw [hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)], ?_⟩
    rw [hhN'1_eq, hhN'_eq, hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega), hact.2]
  · refine ⟨by wr_omega, by wr_omega, by wr_omega, by rw [htcd_len]; wr_omega, hmoCap,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      fun lv hlv => by have := hhg_d_vDeg lv (hhg_d_capV ▸ hlv); have := hdegW lv (hhg_d_capV ▸ hlv); wr_omega,
      by wr_omega, by wr_omega⟩

end MinorDecomp
