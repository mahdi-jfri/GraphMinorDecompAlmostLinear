module

public import MinorDecomp.Lean.TubrAlgoTriv
import MinorDecomp.Wram.FastArithHook

/-!
# Compact trivial star `SBDState` population (`tubrPopulateTriv`)

This file implements and verifies `tubrPopulateTriv` (using two small static-array helpers
`tubrInitStarNodes` and `tubrInitStarEdges` plus `tubrClearVMark`), populating an empty
`SBDState` (allocated by `sbdInit`) into a compact trivial star `SBDState` for `S.torsoHGraph t`
satisfying `TrivSBDInv`, while restoring `S.hg.vMark` to all zeros, in time
`O(‖S.torsoHGraph t‖ + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp

/-! ## Pure incidence-sum helper -/

/-- Sum of incidence cardinalities of edges `edgeIds[j .. d - 1]` in `H`. -/
def edgeIdsRemInc (H : HGraph ℕ ℕ) (edgeIds : List ℕ) (j d : ℕ) : ℕ :=
  (((List.range d).drop j).map fun i => (H.inc (edgeIds.getD i 0)).card).sum

lemma edgeIdsRemInc_step (H : HGraph ℕ ℕ) (edgeIds : List ℕ) {j d : ℕ} (hj : j < d) :
    edgeIdsRemInc H edgeIds j d =
      (H.inc (edgeIds.getD j 0)).card + edgeIdsRemInc H edgeIds (j + 1) d := by
  unfold edgeIdsRemInc
  have hdrop : (List.range d).drop j = j :: (List.range d).drop (j + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; exact hj), List.getElem_range]
  rw [hdrop, List.map_cons, List.sum_cons]

/-! ## Helper 1: `tubrInitStarNodes` -/

/-- Initialize the node arrays (`nActive`, `nIsLeaf`, `nLeafEdge`, `nDeg`, `nParEdge`, `nEdgeHead`)
for root `0` and leaves `1 .. d`. -/
wram_def tubrInitStarNodes (stDescP, edgeIdsP, d) {
  nActP  := mem[stDescP + 2]
  nLeafP := mem[stDescP + 3]
  nLEP   := mem[stDescP + 4]
  nDegP  := mem[stDescP + 5]
  nParP  := mem[stDescP + 7]
  nEHP   := mem[stDescP + 8]
  mem[nActP]  := 1
  mem[nLeafP] := 0
  mem[nDegP]  := d
  mem[nParP]  := 0
  mem[nEHP]   := 0
  j := 0
  while j < d {
    te := j + 1
    h1 := 2 * te + 1
    origE := mem[edgeIdsP + j]
    mem[nActP + te]  := 1
    mem[nLeafP + te] := 1
    mem[nLEP + te]   := origE
    mem[nDegP + te]  := 1
    mem[nParP + te]  := te
    mem[nEHP + te]   := h1
    j := j + 1
  }
  return 0
}

private structure InitNodesInv (capN d : ℕ) (edgeIds : List ℕ) (j : ℕ)
    (nA nL nLE nD nP nEH : List ℕ) : Prop where
  hj : j ≤ d
  len_nA : nA.length = capN
  len_nL : nL.length = capN
  len_nLE : nLE.length = capN
  len_nD : nD.length = capN
  len_nP : nP.length = capN
  len_nEH : nEH.length = capN
  nA_eq : ∀ x < capN, nA.getD x 0 = if x ≤ j then 1 else 0
  nL_eq : ∀ x ≤ j, nL.getD x 0 = if x = 0 then 0 else 1
  nLE_eq : ∀ i < j, nLE.getD (i + 1) 0 = edgeIds.getD i 0
  nD_root : nD.getD 0 0 = d
  nD_leaf : ∀ i < j, nD.getD (i + 1) 0 = 1
  nP_root : nP.getD 0 0 = 0
  nP_leaf : ∀ i < j, nP.getD (i + 1) 0 = i + 1
  nEH_root : nEH.getD 0 0 = 0
  nEH_leaf : ∀ i < j, nEH.getD (i + 1) 0 = 2 * (i + 1) + 1

def tubrInitStarNodesSpec (w : ℕ) :
    Spec (SBDLayout × ℕ × ℕ × List ℕ) where
  pre := fun (L, capN, d, edgeIds) args =>
    ⨆ (edgeIdsP : ℕ),
      ⌜args = [L.descP, edgeIdsP, d] ∧
        d + 1 ≤ capN ∧ d ≤ edgeIds.length ∧
        L.descP + 23 < 2 ^ w ∧
        L.nActiveP + capN < 2 ^ w ∧ L.nIsLeafP + capN < 2 ^ w ∧
        L.nLeafEdgeP + capN < 2 ^ w ∧ L.nDegP + capN < 2 ^ w ∧
        L.nParEdgeP + capN < 2 ^ w ∧ L.nEdgeHeadP + capN < 2 ^ w ∧
        edgeIdsP + edgeIds.length < 2 ^ w ∧ 2 * (d + 1) + 1 < 2 ^ w⌝ *
      Assn.list L.descP L.descList *
      Assn.list L.nActiveP (List.replicate capN 0) *
      Assn.list L.nIsLeafP (List.replicate capN 0) *
      Assn.list L.nLeafEdgeP (List.replicate capN 0) *
      Assn.list L.nDegP (List.replicate capN 0) *
      Assn.list L.nParEdgeP (List.replicate capN 0) *
      Assn.list L.nEdgeHeadP (List.replicate capN 0) *
      Assn.list edgeIdsP edgeIds
  post := fun (L, capN, d, edgeIds) args r =>
    ⨆ (edgeIdsP : ℕ) (nA : List ℕ) (nL : List ℕ) (nLE : List ℕ)
      (nD : List ℕ) (nP : List ℕ) (nEH : List ℕ),
      ⌜args = [L.descP, edgeIdsP, d] ∧ r = 0 ∧
        nA.length = capN ∧ nL.length = capN ∧ nLE.length = capN ∧
        nD.length = capN ∧ nP.length = capN ∧ nEH.length = capN ∧
        (∀ x < capN, nA.getD x 0 = if x ≤ d then 1 else 0) ∧
        (∀ x ≤ d, nL.getD x 0 = if x = 0 then 0 else 1) ∧
        (∀ i < d, nLE.getD (i + 1) 0 = edgeIds.getD i 0) ∧
        nD.getD 0 0 = d ∧ (∀ i < d, nD.getD (i + 1) 0 = 1) ∧
        nP.getD 0 0 = 0 ∧ (∀ i < d, nP.getD (i + 1) 0 = i + 1) ∧
        nEH.getD 0 0 = 0 ∧ (∀ i < d, nEH.getD (i + 1) 0 = 2 * (i + 1) + 1)⌝ *
      Assn.list L.descP L.descList *
      Assn.list L.nActiveP nA * Assn.list L.nIsLeafP nL *
      Assn.list L.nLeafEdgeP nLE * Assn.list L.nDegP nD *
      Assn.list L.nParEdgeP nP * Assn.list L.nEdgeHeadP nEH *
      Assn.list edgeIdsP edgeIds

set_option maxHeartbeats 600000 in
theorem tubrInitStarNodes_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrInitStarNodes) :
    Meets w p f ((tubrInitStarNodesSpec w).withCost fun x _ => 90 * x.2.2.1 + 120) := by
  sep_enter ⟨L, capN, d, edgeIds⟩ with hcapN hd_le hdesc hnA hnL hnLE hnD hnP hnEH heiP h2d
  sep_apply (tubr_sbd_desc_eq L)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (tubr_sbd_desc_eq L).symm
  have h0 : 0 < (List.replicate capN 0).length := by simp; wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_while (fun (q : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, edgeIdsP, d, L.nActiveP, L.nIsLeafP, L.nLeafEdgeP, L.nDegP, L.nParEdgeP, L.nEdgeHeadP,
       q.1, q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2],
      InitNodesInv capN d edgeIds q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1,
      90 * (d - q.1) + 50,
      [Assn.list L.descP L.descList, Assn.list edgeIdsP edgeIds,
       Assn.list L.nActiveP q.2.1, Assn.list L.nIsLeafP q.2.2.1, Assn.list L.nLeafEdgeP q.2.2.2.1,
       Assn.list L.nDegP q.2.2.2.2.1, Assn.list L.nParEdgeP q.2.2.2.2.2.1,
       Assn.list L.nEdgeHeadP q.2.2.2.2.2.2.1]⟩ : SInv))
    (fun q => d - q.1)
    from (0, (List.replicate capN 0).set 0 1, (List.replicate capN 0).set 0 0,
      List.replicate capN 0, (List.replicate capN 0).set 0 d,
      (List.replicate capN 0).set 0 0, (List.replicate capN 0).set 0 0, 0, 0, 0)
    with ⟨j, nA, nL, nLE, nD, nP, nEH, teO, h1O, oEO⟩
  · have hj_lt : j < d := hcond
    have hj_ei : j < edgeIds.length := by wr_omega
    have hte : j + 1 < capN := by wr_omega
    have hlen1 : j + 1 < nA.length := by rw [hinv.len_nA]; exact hte
    have hlen2 : j + 1 < nL.length := by rw [hinv.len_nL]; exact hte
    have hlen3 : j + 1 < nLE.length := by rw [hinv.len_nLE]; exact hte
    have hlen4 : j + 1 < nD.length := by rw [hinv.len_nD]; exact hte
    have hlen5 : j + 1 < nP.length := by rw [hinv.len_nP]; exact hte
    have hlen6 : j + 1 < nEH.length := by rw [hinv.len_nEH]; exact hte
    sep_step; sep_step; sep_step
    try subst h1
    have hei_g : edgeIds[j]'hj_ei = edgeIds.getD j 0 := (List.getD_eq_getElem _ _ hj_ei).symm
    rw [hei_g]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    refine ⟨by wr_omega, by rw [List.length_set, hinv.len_nA], by rw [List.length_set, hinv.len_nL],
      by rw [List.length_set, hinv.len_nLE], by rw [List.length_set, hinv.len_nD],
      by rw [List.length_set, hinv.len_nP], by rw [List.length_set, hinv.len_nEH],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxj : x = j + 1
      · subst hxj; rw [hg_getD_set_self hlen1]; simp
      · rw [hg_getD_set_ne (Ne.symm hxj), hinv.nA_eq x hx]
        by_cases hle : x ≤ j
        · rw [ite_eq_left hle, ite_eq_left (by wr_omega)]
        · rw [ite_eq_right hle, ite_eq_right (by wr_omega)]
    · intro x hx
      by_cases hxj : x = j + 1
      · subst hxj; rw [hg_getD_set_self hlen2]; simp
      · rw [hg_getD_set_ne (Ne.symm hxj)]; exact hinv.nL_eq x (by wr_omega)
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact hg_getD_set_self hlen3
      · rw [hg_getD_set_ne (by wr_omega)]; exact hinv.nLE_eq i (by wr_omega)
    · rw [hg_getD_set_ne (by wr_omega)]; exact hinv.nD_root
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact hg_getD_set_self hlen4
      · rw [hg_getD_set_ne (by wr_omega)]; exact hinv.nD_leaf i (by wr_omega)
    · rw [hg_getD_set_ne (by wr_omega)]; exact hinv.nP_root
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact hg_getD_set_self hlen5
      · rw [hg_getD_set_ne (by wr_omega)]; exact hinv.nP_leaf i (by wr_omega)
    · rw [hg_getD_set_ne (by wr_omega)]; exact hinv.nEH_root
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact hg_getD_set_self hlen6
      · rw [hg_getD_set_ne (by wr_omega)]; exact hinv.nEH_leaf i (by wr_omega)
  · have hj_eq : j = d := by have := hinv.hj; wr_omega
    subst hj_eq
    sep_run
    · exact hinv.len_nA
    · exact hinv.len_nL
    · exact hinv.len_nLE
    · exact hinv.len_nD
    · exact hinv.len_nP
    · exact hinv.len_nEH
    · exact hinv.nA_eq
    · exact hinv.nL_eq
    · exact hinv.nLE_eq
    · exact hinv.nD_root
    · exact hinv.nD_leaf
    · exact hinv.nP_root
    · exact hinv.nP_leaf
    · exact hinv.nEH_root
    · exact hinv.nEH_leaf
  · refine ⟨Nat.zero_le _, by simp, by simp, by simp, by simp, by simp, by simp,
      ?_, ?_, fun _ h => by wr_omega, hg_getD_set_self h0, fun _ h => by wr_omega,
      hg_getD_set_self h0, fun _ h => by wr_omega, hg_getD_set_self h0, fun _ h => by wr_omega⟩
    · intro x hx
      by_cases hx0 : x = 0
      · subst hx0; rw [hg_getD_set_self h0]; simp
      · rw [hg_getD_set_ne (Ne.symm hx0)]; simp [hx0]
    · intro x hx
      have hx0 : x = 0 := by wr_omega
      subst hx0; rw [hg_getD_set_self h0]; simp

/-! ## Helper 2: `tubrInitStarEdges` -/

/-- Initialize the tree-edge and half-edge arrays (`teActive`, `hNode`, `hOpp`, `hEdge`, `hTorsoE`)
for tree edges `1 .. d` and half-edges `2 .. 2 * d + 1`. -/
wram_def tubrInitStarEdges (stDescP, d) {
  teActP := mem[stDescP + 9]
  hNodeP := mem[stDescP + 12]
  hOppP  := mem[stDescP + 13]
  hEdgeP := mem[stDescP + 14]
  hTEP   := mem[stDescP + 17]
  j := 0
  while j < d {
    te := j + 1
    h0 := 2 * te
    h1 := h0 + 1
    mem[teActP + te] := 1
    mem[hOppP + h0]  := h1
    mem[hEdgeP + h0] := te
    mem[hTEP + h0]   := j
    mem[hNodeP + h1] := te
    mem[hOppP + h1]  := h0
    mem[hEdgeP + h1] := te
    j := j + 1
  }
  return 0
}

private structure InitEdgesInv (capTE d : ℕ) (j : ℕ)
    (teA hN hO hE hT : List ℕ) : Prop where
  hj : j ≤ d
  len_teA : teA.length = capTE
  len_hN : hN.length = 2 * capTE
  len_hO : hO.length = 2 * capTE
  len_hE : hE.length = 2 * capTE
  len_hT : hT.length = 2 * capTE
  teA_eq : ∀ te < capTE, teA.getD te 0 = if 1 ≤ te ∧ te ≤ j then 1 else 0
  half_root : ∀ i < j,
    let te := i + 1
    hO.getD (2 * te) 0 = 2 * te + 1 ∧ hE.getD (2 * te) 0 = te ∧ hT.getD (2 * te) 0 = i
  half_leaf : ∀ i < j,
    let te := i + 1
    hN.getD (2 * te + 1) 0 = te ∧ hO.getD (2 * te + 1) 0 = 2 * te ∧ hE.getD (2 * te + 1) 0 = te

def tubrInitStarEdgesSpec (w : ℕ) :
    Spec (SBDLayout × ℕ × ℕ) where
  pre := fun (L, capTE, d) args =>
    ⌜args = [L.descP, d] ∧
      d + 1 ≤ capTE ∧
      L.descP + 23 < 2 ^ w ∧
      L.teActiveP + capTE < 2 ^ w ∧
      L.hNodeP + 2 * capTE < 2 ^ w ∧ L.hOppP + 2 * capTE < 2 ^ w ∧
      L.hEdgeP + 2 * capTE < 2 ^ w ∧ L.hTorsoEP + 2 * capTE < 2 ^ w ∧
      2 * (d + 1) + 1 < 2 ^ w⌝ *
    Assn.list L.descP L.descList *
    Assn.list L.teActiveP (List.replicate capTE 0) *
    Assn.list L.hNodeP (List.replicate (2 * capTE) 0) *
    Assn.list L.hOppP (List.replicate (2 * capTE) 0) *
    Assn.list L.hEdgeP (List.replicate (2 * capTE) 0) *
    Assn.list L.hTorsoEP (List.replicate (2 * capTE) 0)
  post := fun (L, capTE, d) args r =>
    ⨆ (teA : List ℕ) (hN : List ℕ) (hO : List ℕ) (hE : List ℕ) (hT : List ℕ),
      ⌜args = [L.descP, d] ∧ r = 0 ∧
        teA.length = capTE ∧ hN.length = 2 * capTE ∧ hO.length = 2 * capTE ∧
        hE.length = 2 * capTE ∧ hT.length = 2 * capTE ∧
        (∀ te < capTE, teA.getD te 0 = if 1 ≤ te ∧ te ≤ d then 1 else 0) ∧
        (∀ i < d, hO.getD (2 * (i + 1)) 0 = 2 * (i + 1) + 1 ∧
          hE.getD (2 * (i + 1)) 0 = i + 1 ∧ hT.getD (2 * (i + 1)) 0 = i) ∧
        (∀ i < d, hN.getD (2 * (i + 1) + 1) 0 = i + 1 ∧
          hO.getD (2 * (i + 1) + 1) 0 = 2 * (i + 1) ∧ hE.getD (2 * (i + 1) + 1) 0 = i + 1)⌝ *
      Assn.list L.descP L.descList *
      Assn.list L.teActiveP teA * Assn.list L.hNodeP hN *
      Assn.list L.hOppP hO * Assn.list L.hEdgeP hE * Assn.list L.hTorsoEP hT

set_option maxHeartbeats 600000 in
theorem tubrInitStarEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrInitStarEdges) :
    Meets w p f ((tubrInitStarEdgesSpec w).withCost fun x _ => 95 * x.2.2 + 90) := by
  sep_enter ⟨L, capTE, d⟩ with hcapTE hdesc hteA hhN hhO hhE hhT h2d
  sep_apply (tubr_sbd_desc_eq L)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (tubr_sbd_desc_eq L).symm
  sep_step
  sep_while (fun (q : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, d, L.teActiveP, L.hNodeP, L.hOppP, L.hEdgeP, L.hTorsoEP,
       q.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2],
      InitEdgesInv capTE d q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1,
      95 * (d - q.1) + 40,
      [Assn.list L.descP L.descList,
       Assn.list L.teActiveP q.2.1, Assn.list L.hNodeP q.2.2.1, Assn.list L.hOppP q.2.2.2.1,
       Assn.list L.hEdgeP q.2.2.2.2.1, Assn.list L.hTorsoEP q.2.2.2.2.2.1]⟩ : SInv))
    (fun q => d - q.1)
    from (0, List.replicate capTE 0, List.replicate (2 * capTE) 0, List.replicate (2 * capTE) 0,
      List.replicate (2 * capTE) 0, List.replicate (2 * capTE) 0, 0, 0, 0)
    with ⟨j, teA, hN, hO, hE, hT, teO, h0O, h1O⟩
  · have hj_lt : j < d := hcond
    have h1_te : j + 1 < teA.length := by rw [hinv.len_teA]; wr_omega
    have h1_hO : 2 * (j + 1) < hO.length := by rw [hinv.len_hO]; wr_omega
    have h1_hE : 2 * (j + 1) < hE.length := by rw [hinv.len_hE]; wr_omega
    have h1_hT : 2 * (j + 1) < hT.length := by rw [hinv.len_hT]; wr_omega
    have h1_hN : 2 * (j + 1) + 1 < hN.length := by rw [hinv.len_hN]; wr_omega
    have h1_hO1 : 2 * (j + 1) + 1 < hO.length := by rw [hinv.len_hO]; wr_omega
    have h1_hE1 : 2 * (j + 1) + 1 < hE.length := by rw [hinv.len_hE]; wr_omega
    sep_step; sep_step; sep_step
    try subst h0
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    refine ⟨by wr_omega, by rw [List.length_set, hinv.len_teA], by rw [List.length_set, hinv.len_hN],
      by rw [List.length_set, List.length_set, hinv.len_hO],
      by rw [List.length_set, List.length_set, hinv.len_hE],
      by rw [List.length_set, hinv.len_hT], ?_, ?_, ?_⟩
    · intro t' ht'
      by_cases htt : t' = j + 1
      · subst htt; rw [hg_getD_set_self h1_te]; simp
      · rw [hg_getD_set_ne (Ne.symm htt), hinv.teA_eq t' ht']
        by_cases hc : 1 ≤ t' ∧ t' ≤ j
        · rw [ite_eq_left hc, ite_eq_left (by wr_omega)]
        · rw [ite_eq_right hc, ite_eq_right (by wr_omega)]
    · intro i hi
      by_cases hij : i = j
      · subst hij
        exact ⟨by rw [hg_getD_set_ne (by wr_omega), hg_getD_set_self h1_hO],
               by rw [hg_getD_set_ne (by wr_omega), hg_getD_set_self h1_hE],
               hg_getD_set_self h1_hT⟩
      · have hr := hinv.half_root i (by wr_omega)
        exact ⟨by rw [hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]; exact hr.1,
               by rw [hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]; exact hr.2.1,
               by rw [hg_getD_set_ne (by wr_omega)]; exact hr.2.2⟩
    · intro i hi
      by_cases hij : i = j
      · subst hij
        exact ⟨hg_getD_set_self h1_hN,
               hg_getD_set_self (by rw [List.length_set]; exact h1_hO1),
               hg_getD_set_self (by rw [List.length_set]; exact h1_hE1)⟩
      · have hl := hinv.half_leaf i (by wr_omega)
        exact ⟨by rw [hg_getD_set_ne (by wr_omega)]; exact hl.1,
               by rw [hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]; exact hl.2.1,
               by rw [hg_getD_set_ne (by wr_omega), hg_getD_set_ne (by wr_omega)]; exact hl.2.2⟩
  · have hj_eq : j = d := by have := hinv.hj; wr_omega
    subst hj_eq
    sep_run
    · exact hinv.len_teA
    · exact hinv.len_hN
    · exact hinv.len_hO
    · exact hinv.len_hE
    · exact hinv.len_hT
    · exact hinv.teA_eq
    · exact hinv.half_root
    · exact hinv.half_leaf
  · refine ⟨Nat.zero_le _, by simp, by simp, by simp, by simp, by simp,
      fun _ _ => by simp; wr_omega, fun _ h => by wr_omega, fun _ h => by wr_omega⟩

/-! ## Helper 3: `tubrClearVMark` -/

/-- Set `vGlob[lv] := lv` and clear `S.hg.vMark[localToArena[lv]] := 0` for `lv = 0 .. nV - 1`. -/
wram_def tubrClearVMark (vGlobP, vMarkP, localToArenaP, nV) {
  lv := 0
  while lv < nV {
    mem[vGlobP + lv] := lv
    av := mem[localToArenaP + lv]
    mem[vMarkP + av] := 0
    lv := lv + 1
  }
  return 0
}

private structure ClearVMarkInv (H : HGraph ℕ ℕ) (nV capV srcCapV : ℕ)
    (l2a vm0 : List ℕ) (lv : ℕ) (vG vm : List ℕ) : Prop where
  hlv : lv ≤ nV
  len_vG : vG.length = capV
  len_vm : vm.length = srcCapV
  vG_eq : ∀ i < lv, vG.getD i 0 = i
  vm_clr : ∀ i < lv, vm.getD (l2a.getD i 0) 0 = 0
  vm_oth : ∀ av, (∀ i < lv, av ≠ l2a.getD i 0) → vm.getD av 0 = vm0.getD av 0

def tubrClearVMarkSpec (w : ℕ) :
    Spec (HGraph ℕ ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (H, nV, capV, srcCapV, l2a, vm) args =>
    ⨆ (vGlobP : ℕ) (vMarkP : ℕ) (l2aP : ℕ),
      ⌜args = [vGlobP, vMarkP, l2aP, nV] ∧
        nV ≤ capV ∧ vm.length = srcCapV ∧
        VertCompaction H nV l2a vm ∧
        (∀ av ∈ H.verts, av < srcCapV) ∧
        vGlobP + capV < 2 ^ w ∧ vMarkP + srcCapV < 2 ^ w ∧
        l2aP + l2a.length < 2 ^ w ∧ nV + 1 < 2 ^ w⌝ *
      Assn.list vGlobP (List.replicate capV 0) *
      Assn.list vMarkP vm * Assn.list l2aP l2a
  post := fun (_H, nV, capV, srcCapV, l2a, _vm) args r =>
    ⨆ (vGlobP : ℕ) (vMarkP : ℕ) (l2aP : ℕ) (vG' : List ℕ),
      ⌜args = [vGlobP, vMarkP, l2aP, nV] ∧ r = 0 ∧
        vG'.length = capV ∧ (∀ i < nV, vG'.getD i 0 = i)⌝ *
      Assn.list vGlobP vG' *
      Assn.list vMarkP (List.replicate srcCapV 0) * Assn.list l2aP l2a

set_option maxHeartbeats 600000 in
theorem tubrClearVMark_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrClearVMark) :
    Meets w p f ((tubrClearVMarkSpec w).withCost fun x _ => 45 * x.2.1 + 40) := by
  sep_enter ⟨H, nV, capV, srcCapV, l2a, vm⟩ with hnV_cap hvm_len hcomp hH_lt hvGP hvMP hl2aP hnV_w
  sep_step
  sep_while (fun (q : ℕ × List ℕ × List ℕ × ℕ) =>
    (⟨[vGlobP, vMarkP, l2aP, nV, q.1, q.2.2.2],
      ClearVMarkInv H nV capV srcCapV l2a vm q.1 q.2.1 q.2.2.1,
      45 * (nV - q.1) + 20,
      [Assn.list l2aP l2a, Assn.list vGlobP q.2.1, Assn.list vMarkP q.2.2.1]⟩ : SInv))
    (fun q => nV - q.1)
    from (0, List.replicate capV 0, vm, 0)
    with ⟨lv, vGC, vmC, avO⟩
  · have hlv_lt : lv < nV := hcond
    have hlv_l2a : lv < l2a.length := lt_of_lt_of_le hlv_lt hcomp.len_l2a
    have hlv_vG : lv < vGC.length := by rw [hinv.len_vG]; wr_omega
    sep_step; sep_step
    have hav_g : l2a[lv]'hlv_l2a = l2a.getD lv 0 := (List.getD_eq_getElem _ _ hlv_l2a).symm
    simp only [hav_g]
    wr_set av := l2a.getD lv 0
    have hav_vm : av < vmC.length := by rw [hinv.len_vm]; exact hH_lt av (hcomp.l2a_mem lv hlv_lt)
    sep_step; sep_step
    refine ⟨by wr_omega, by rw [List.length_set, hinv.len_vG], by rw [List.length_set, hinv.len_vm],
      ?_, ?_, ?_⟩
    · intro i hi
      by_cases hil : i = lv
      · subst hil; exact hg_getD_set_self hlv_vG
      · rw [hg_getD_set_ne (Ne.symm hil)]; exact hinv.vG_eq i (by wr_omega)
    · intro i hi
      by_cases hil : i = lv
      · subst hil; exact hg_getD_set_self hav_vm
      · rw [hg_getD_set_ne (fun heq => hil (hcomp.l2a_inj lv hlv_lt i (by wr_omega) heq).symm)]
        exact hinv.vm_clr i (by wr_omega)
    · intro x hx
      rw [hg_getD_set_ne (Ne.symm (hx lv (Nat.lt_succ_self lv)))]
      exact hinv.vm_oth x (fun i hi => hx i (by wr_omega))
  · have hlv_eq : lv = nV := by have := hinv.hlv; wr_omega
    subst hlv_eq
    have hvm_zero : vmC = List.replicate srcCapV 0 := by
      apply List.ext_getElem (by rw [hinv.len_vm, List.length_replicate])
      intro av h1 _
      rw [List.getElem_replicate, ← List.getD_eq_getElem _ _ h1]
      by_cases hav : av ∈ H.verts
      · have hm := hcomp.vMark_mem av hav
        rw [← hm.2.2]; exact hinv.vm_clr _ (by wr_omega)
      · rw [hinv.vm_oth av (fun i hi heq => hav (heq ▸ hcomp.l2a_mem i hi))]
        exact hcomp.vMark_out av hav
    rw [hvm_zero]
    sep_run
    · exact hinv.len_vG
    · exact hinv.vG_eq
  · refine ⟨Nat.zero_le _, by simp, hvm_len, fun _ h => by wr_omega, fun _ h => by wr_omega, fun _ _ => rfl⟩

/-! ## Helper 4a: `tubrLinkStarRoot` -/

/-- Link the root-side half-edges `2 * (j + 1)` (`j = 0 .. d - 1`) into root `0`'s DLL. -/
wram_def tubrLinkStarRoot (linkHalfP : ℕ) (nEHP, hNodeP, hPrevP, hNextP, d) {
  j := 0
  while j < d {
    h0 := 2 * (j + 1)
    u := linkHalfP(nEHP, hNodeP, hPrevP, hNextP, 0, h0)
    j := j + 1
  }
  return 0
}

/-- Loop invariant for `tubrLinkStarRoot`. -/
structure LinkRootInv (capN capTE d j : ℕ) (nEH hN hPr hNx rSlots : List ℕ) : Prop where
  hj : j ≤ d
  len_nEH : nEH.length = capN
  len_hN : hN.length = 2 * capTE
  len_hPr : hPr.length = 2 * capTE
  len_hNx : hNx.length = 2 * capTE
  hN_root : ∀ i < j, hN.getD (2 * (i + 1)) 0 = 0
  hN_leaf : ∀ i < d, hN.getD (2 * (i + 1) + 1) 0 = i + 1
  nEH_leaf : ∀ i < d, nEH.getD (i + 1) 0 = 2 * (i + 1) + 1
  hPr_leaf : ∀ i < d, hPr.getD (2 * (i + 1) + 1) 0 = 0
  hNx_leaf : ∀ i < d, hNx.getD (2 * (i + 1) + 1) 0 = 0
  root_dll : ValidDLL (nEH.getD 0 0) hPr hNx (2 * (d + 1)) rSlots
  root_perm : rSlots.Perm ((List.range j).map fun i => 2 * (i + 1))

def tubrLinkStarRootSpec (w : ℕ) :
    Spec (SBDLayout × ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (L, capN, capTE, d, nEH0, hN0) args =>
    ⌜args = [L.nEdgeHeadP, L.hNodeP, L.hPrevP, L.hNextP, d] ∧
      d + 1 ≤ capN ∧ d + 1 ≤ capTE ∧
      nEH0.length = capN ∧ nEH0.getD 0 0 = 0 ∧
      (∀ i < d, nEH0.getD (i + 1) 0 = 2 * (i + 1) + 1) ∧
      hN0.length = 2 * capTE ∧
      (∀ i < d, hN0.getD (2 * (i + 1) + 1) 0 = i + 1) ∧
      L.nEdgeHeadP + capN < 2 ^ w ∧
      L.hNodeP + 2 * capTE < 2 ^ w ∧
      L.hPrevP + 2 * capTE < 2 ^ w ∧
      L.hNextP + 2 * capTE < 2 ^ w ∧
      2 * (d + 1) + 1 < 2 ^ w⌝ *
    Assn.list L.nEdgeHeadP nEH0 * Assn.list L.hNodeP hN0 *
    Assn.list L.hPrevP (List.replicate (2 * capTE) 0) *
    Assn.list L.hNextP (List.replicate (2 * capTE) 0)
  post := fun (L, capN, capTE, d, _nEH0, _hN0) args r =>
    ⨆ (nEH : List ℕ) (hN : List ℕ) (hPr : List ℕ) (hNx : List ℕ),
      ⌜args = [L.nEdgeHeadP, L.hNodeP, L.hPrevP, L.hNextP, d] ∧ r = 0 ∧
        ∃ rSlots : List ℕ, LinkRootInv capN capTE d d nEH hN hPr hNx rSlots⌝ *
      Assn.list L.nEdgeHeadP nEH * Assn.list L.hNodeP hN *
      Assn.list L.hPrevP hPr * Assn.list L.hNextP hNx

set_option maxHeartbeats 400000 in
theorem tubrLinkStarRoot_meets {w : ℕ} {p : Program} {f linkHalfP : ℕ}
    (hp : p.procs[f]? = some (tubrLinkStarRoot linkHalfP))
    (hLH : Meets w p linkHalfP ((sbdLinkHalfSpec w).withCost fun _ _ => 100)) :
    Meets w p f ((tubrLinkStarRootSpec w).withCost fun x _ => 140 * x.2.2.2.1 + 60) := by
  sep_enter ⟨L, capN, capTE, d, nEH0, hN0⟩ with hcapN hcapTE hnEH_l hnEH_0 hnEH_lf
    hhN_l hhN_lf hnEHP hhNP hhPrP hhNxP h2d
  sep_step
  sep_while (fun (q : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[L.nEdgeHeadP, L.hNodeP, L.hPrevP, L.hNextP, d, q.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2],
      LinkRootInv capN capTE d q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1,
      140 * (d - q.1) + 25,
      [Assn.list L.nEdgeHeadP q.2.1, Assn.list L.hNodeP q.2.2.1,
       Assn.list L.hPrevP q.2.2.2.1, Assn.list L.hNextP q.2.2.2.2.1]⟩ : SInv))
    (fun q => d - q.1)
    from (0, nEH0, hN0, List.replicate (2 * capTE) 0, List.replicate (2 * capTE) 0, [], 0, 0)
    with ⟨j, nEH, hN, hPr, hNx, rSlots, h0O, uO⟩
  · have hj_lt : j < d := hcond
    have hh0_lt : 2 * (j + 1) < 2 * capTE := by wr_omega
    have hh0_not : 2 * (j + 1) ∉ rSlots := fun hm => by
      rw [hinv.root_perm.mem_iff, List.mem_map] at hm
      obtain ⟨i, hi, heq⟩ := hm; have := List.mem_range.mp hi; wr_omega
    have hl1 := hinv.len_nEH; have hl2 := hinv.len_hN
    have hl3 := hinv.len_hPr; have hl4 := hinv.len_hNx
    have hrdll := hinv.root_dll
    sep_step
    try subst h0
    sep_step from (nEH, hN, hPr, hNx, 2 * (d + 1), 0, 2 * (j + 1), rSlots)
    sep_step
    sep_exists (j + 1, nEdgeHead', hNode', hPrev', hNext', 2 * (j + 1) :: rSlots, 2 * (j + 1), 0)
    have hpres_h : ∀ s, s ≠ 2 * (j + 1) → s ∉ rSlots →
        hPrev'.getD s 0 = hPr.getD s 0 ∧ hNext'.getD s 0 = hNx.getD s 0 := by assumption
    refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, ?_, ?_, ?_, ?_, ?_, by assumption, ?_⟩
    · intro i hi
      by_cases hij : i = j
      · subst hij; rw [‹hNode' = _›, hg_getD_set_self (by rw [hl2]; exact hh0_lt)]
      · rw [‹hNode' = _›, hg_getD_set_ne (by wr_omega)]; exact hinv.hN_root i (by wr_omega)
    · intro i hi; rw [‹hNode' = _›, hg_getD_set_ne (by wr_omega)]; exact hinv.hN_leaf i hi
    · intro i hi; rw [‹∀ x ≠ 0, nEdgeHead'.getD x 0 = _› (i + 1) (by wr_omega)]; exact hinv.nEH_leaf i hi
    · intro i hi
      have hnot : 2 * (i + 1) + 1 ∉ rSlots := fun hm => by
        rw [hinv.root_perm.mem_iff, List.mem_map] at hm; obtain ⟨q, _, heq⟩ := hm; wr_omega
      rw [(hpres_h (2 * (i + 1) + 1) (by wr_omega) hnot).1]; exact hinv.hPr_leaf i hi
    · intro i hi
      have hnot : 2 * (i + 1) + 1 ∉ rSlots := fun hm => by
        rw [hinv.root_perm.mem_iff, List.mem_map] at hm; obtain ⟨q, _, heq⟩ := hm; wr_omega
      rw [(hpres_h (2 * (i + 1) + 1) (by wr_omega) hnot).2]; exact hinv.hNx_leaf i hi
    · rw [List.range_succ, List.map_append, List.map_singleton]
      exact (hinv.root_perm.cons (2 * (j + 1))).trans (List.perm_append_singleton _ _).symm
  · have hj_eq : j = d := by have := hinv.hj; wr_omega
    subst j
    have hex : ∃ rSlots, LinkRootInv capN capTE d d nEH hN hPr hNx rSlots := ⟨rSlots, hinv⟩
    sep_run
  · refine ⟨Nat.zero_le _, hnEH_l, hhN_l, by simp, by simp, fun _ h => by wr_omega,
      hhN_lf, hnEH_lf, fun _ _ => by simp, fun _ _ => by simp, ?_, List.Perm.refl _⟩
    rw [hnEH_0]
    exact ⟨⟨List.nodup_nil, fun _ h => by simp at h, rfl, fun _ h => by simp at h, fun h => (h rfl).elim⟩,
      fun h => (h rfl).elim, fun _ h => by simp at h⟩

/-! ## Helper 4b: `tubrPopEdges` -/

/-- Populate the compact `St.hg`, leaf adhesions, and `eToH` for `j = 0 .. d - 1`, returning
`adhNext = 1 + sumInc`. -/
wram_def tubrPopEdges (hgAddEdgeP copyIncP addAdhP : ℕ)
    (eIncHP, incVP, eiNextP, vMarkP, edgeIdsP, lvBufP, stHgDP,
     teAHP, teALP, aVertP, aNextP, eToHP, d) {
  adhNext := 1
  j := 0
  while j < d {
    origE := mem[edgeIdsP + j]
    newE := hgAddEdgeP(stHgDP)
    mem[eToHP + newE] := 2 * (j + 1)
    len := copyIncP(eIncHP, incVP, eiNextP, vMarkP, stHgDP, lvBufP, origE, newE)
    adhNext := addAdhP(teAHP, teALP, aVertP, aNextP, adhNext, j + 1, lvBufP, len)
    j := j + 1
  }
  return adhNext
}

/-- Input bundle for `tubrPopEdgesSpec`. -/
structure TubrPopEdgesIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  t : ℕ
  vm : List ℕ
  l2a : List ℕ
  edgeIds : List ℕ
  lvBuf : List ℕ
  d : ℕ
  nV : ℕ
  stL : SBDLayout
  capN : ℕ
  capTE : ℕ
  capA : ℕ
  capV : ℕ
  capE : ℕ
  capI : ℕ
  capVG : ℕ

/-- Loop invariant for `tubrPopEdges`. -/
structure PopEdgesInv (I : TubrPopEdgesIn) (j adhNext : ℕ)
    (teAH teAL aV aN e2H lvB : List ℕ) (stHg : HGState) : Prop where
  hj : j ≤ I.d
  len_teAH : teAH.length = I.capTE
  len_teAL : teAL.length = I.capTE
  len_aV : aV.length = I.capA
  len_aN : aN.length = I.capA
  len_e2H : e2H.length = I.capE
  len_lvB : lvB.length = I.lvBuf.length
  adhNext_eq : adhNext = 1 + ((List.range j).map fun i => ((I.S.torsoHGraph I.t).inc (I.edgeIds.getD i 0)).card).sum
  adh_eq : ∀ i < j,
    let te := i + 1
    let a2l := fun av => I.vm.getD av 0 - 1
    ∃ slots : List ℕ,
      ValidSLL (teAH.getD te 0) aN adhNext slots ∧
      slots.length = teAL.getD te 0 ∧
      (slots.map fun a => aV.getD a 0).Nodup ∧
      (slots.map fun a => aV.getD a 0).toFinset = ((I.S.torsoHGraph I.t).inc (I.edgeIds.getD i 0)).image a2l
  hg_valid : stHg.Valid
  hg_caps : stHg.capV = I.capV ∧ stHg.capE = I.capE ∧ stHg.capI = I.capI
  hg_eNext : stHg.edgeNext = j
  hg_numE : stHg.numEdges = j
  hg_iNext : stHg.incNext = adhNext
  hg_totInc : stHg.totalInc = adhNext - 1
  hg_vDeg : ∀ lv < I.capV, stHg.vDeg.getD lv 0 ≤ j
  hg_edges : stHg.toHGraph.edges = Finset.range j
  hg_inc : ∀ i < j, stHg.toHGraph.inc i =
    ((I.S.torsoHGraph I.t).inc (I.edgeIds.getD i 0)).image (fun av => I.vm.getD av 0 - 1)
  eToH_eq : ∀ i < j, e2H.getD i 0 = 2 * (i + 1)

/-- Packed read-only source hypergraph arrays needed by `tubrPopEdges`. -/
def popSrcAssn (L : HGLayout) (S : HGState) (vm : List ℕ) : Assn :=
  Assn.list L.eIncHeadP S.eIncHead * Assn.list L.incVP S.incV *
  Assn.list L.eiNextP S.eiNext * Assn.list L.vMarkP vm

/-- Packed destination edge/adhesion arrays updated by `tubrPopEdges`. -/
def popEdgesAssn (L : SBDLayout) (teAH teAL aV aN e2H : List ℕ) (stHg : HGState) : Assn :=
  hgAssn L.hgL stHg *
  Assn.list L.teAdhHeadP teAH * Assn.list L.teAdhLenP teAL *
  Assn.list L.aVertP aV * Assn.list L.aNextP aN * Assn.list L.eToHP e2H

private lemma popSrcAssn_unfold (L : HGLayout) (S : HGState) (vm : List ℕ) :
    popSrcAssn L S vm =
      Assn.list L.eIncHeadP S.eIncHead * Assn.list L.incVP S.incV *
      Assn.list L.eiNextP S.eiNext * Assn.list L.vMarkP vm := rfl

private lemma popEdgesAssn_unfold (L : SBDLayout) (teAH teAL aV aN e2H : List ℕ) (stHg : HGState) :
    popEdgesAssn L teAH teAL aV aN e2H stHg =
      hgAssn L.hgL stHg *
      Assn.list L.teAdhHeadP teAH * Assn.list L.teAdhLenP teAL *
      Assn.list L.aVertP aV * Assn.list L.aNextP aN * Assn.list L.eToHP e2H := rfl

private def popSrcRest (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.descP L.descList *
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
  Assn.list L.hgL.descP L.hgL.descList *
  Assn.list L.hgL.hdrP [S.hg.edgeNext, S.hg.incNext, S.hg.numEdges, S.hg.totalInc] *
  Assn.list L.hgL.vDegP S.hg.vDeg * Assn.list L.hgL.vIncHeadP S.hg.vIncHead *
  Assn.list L.hgL.eActiveP S.hg.eActive * Assn.list L.hgL.eSizeP S.hg.eSize *
  Assn.list L.hgL.eMarkP S.hg.eMark * Assn.list L.hgL.incEP S.hg.incE *
  Assn.list L.hgL.viPrevP S.hg.viPrev * Assn.list L.hgL.viNextP S.hg.viNext *
  Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark

private lemma sbdAssn_split_popSrc (L : SBDLayout) (S : SBDState) (vm : List ℕ) :
    sbdAssn L (S.withVMark vm) = popSrcRest L S * popSrcAssn L.hgL S.hg vm := by
  unfold sbdAssn sbdArenaAssn hgAssn popSrcRest popSrcAssn SBDState.withVMark
  ac_rfl

private def popStNodeRest (L : SBDLayout) (nA nL nLE nD nP : List ℕ) : Assn :=
  Assn.list L.nActiveP nA * Assn.list L.nIsLeafP nL * Assn.list L.nLeafEdgeP nLE *
  Assn.list L.nDegP nD * Assn.list L.nParEdgeP nP

private lemma popStNodeRest_eq (L : SBDLayout) (nA nL nLE nD nP : List ℕ) :
    popStNodeRest L nA nL nLE nD nP =
      Assn.list L.nActiveP nA * Assn.list L.nIsLeafP nL * Assn.list L.nLeafEdgeP nLE *
      Assn.list L.nDegP nD * Assn.list L.nParEdgeP nP := rfl

private def popStEdgeRest (L : SBDLayout) (teA hO hE hT : List ℕ) : Assn :=
  Assn.list L.teActiveP teA * Assn.list L.hOppP hO * Assn.list L.hEdgeP hE *
  Assn.list L.hTorsoEP hT

private lemma popStEdgeRest_eq (L : SBDLayout) (teA hO hE hT : List ℕ) :
    popStEdgeRest L teA hO hE hT =
      Assn.list L.teActiveP teA * Assn.list L.hOppP hO * Assn.list L.hEdgeP hE *
      Assn.list L.hTorsoEP hT := rfl

private def popStLinkPack (L : SBDLayout) (nEH hN hPr hNx : List ℕ) : Assn :=
  Assn.list L.nEdgeHeadP nEH * Assn.list L.hNodeP hN *
  Assn.list L.hPrevP hPr * Assn.list L.hNextP hNx

private lemma popStLinkPack_eq (L : SBDLayout) (nEH hN hPr hNx : List ℕ) :
    popStLinkPack L nEH hN hPr hNx =
      Assn.list L.nEdgeHeadP nEH * Assn.list L.hNodeP hN *
      Assn.list L.hPrevP hPr * Assn.list L.hNextP hNx := rfl

private lemma popEdgesAssn_from_parts (L : SBDLayout)
    (teAH teAL aV aN e2H : List ℕ) (stHg : HGState) :
    hgAssn L.hgL stHg *
    Assn.list L.teAdhHeadP teAH * Assn.list L.teAdhLenP teAL *
    Assn.list L.aVertP aV * Assn.list L.aNextP aN * Assn.list L.eToHP e2H =
    popEdgesAssn L teAH teAL aV aN e2H stHg := rfl

private lemma popSt_reasm (L : SBDLayout) (St : SBDState) :
    Assn.list L.descP L.descList *
    Assn.list L.hdrP [St.nodeNext, St.teNext, St.adhNext, St.vNext, St.root] *
    popStNodeRest L St.nActive St.nIsLeaf St.nLeafEdge St.nDeg St.nParEdge *
    Assn.list L.nSizeP St.nSize *
    popStEdgeRest L St.teActive St.hOpp St.hEdge St.hTorsoE *
    popStLinkPack L St.nEdgeHead St.hNode St.hPrev St.hNext *
    Assn.list L.vGlobP St.vGlob * Assn.list L.gMarkP St.gMark *
    popEdgesAssn L St.teAdhHead St.teAdhLen St.aVert St.aNext St.eToH St.hg =
    sbdAssn L St := by
  unfold sbdAssn sbdNodeAssn sbdEdgeAssn sbdAdhAssn sbdArenaAssn
    popStNodeRest popStEdgeRest popStLinkPack popEdgesAssn
  ac_rfl

def tubrPopEdgesSpec (w : ℕ) : Spec TubrPopEdgesIn where
  pre := fun I args =>
    ⨆ (edgeIdsP : ℕ) (lvBufP : ℕ),
      let sumInc := edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d
      ⌜args = [I.L.hgL.eIncHeadP, I.L.hgL.incVP, I.L.hgL.eiNextP, I.L.hgL.vMarkP,
          edgeIdsP, lvBufP, I.stL.hgL.descP,
          I.stL.teAdhHeadP, I.stL.teAdhLenP, I.stL.aVertP, I.stL.aNextP, I.stL.eToHP, I.d] ∧
        I.S.ValidAdh I.G ∧
        I.t < I.S.capN ∧ I.S.nActive.getD I.t 0 = 1 ∧ I.S.nIsLeaf.getD I.t 0 = 0 ∧
        I.vm.length = I.S.hg.capV ∧
        VertCompaction (I.S.torsoHGraph I.t) I.nV I.l2a I.vm ∧
        3 ≤ I.d ∧ I.d ≤ I.edgeIds.length ∧
        (I.edgeIds.take I.d).toFinset = (I.S.torsoHGraph I.t).edges ∧
        I.d + 1 ≤ I.capTE ∧
        1 + sumInc ≤ I.capA ∧ I.nV ≤ I.capV ∧
        I.d ≤ I.capE ∧ 1 + sumInc ≤ I.capI ∧
        sumInc ≤ I.lvBuf.length ∧
        I.L.AddrsOk I.S w ∧
        I.stL.AddrsOk (emptySBDState I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG) w ∧
        edgeIdsP + I.edgeIds.length < 2 ^ w ∧
        lvBufP + I.lvBuf.length < 2 ^ w ∧
        I.d + sumInc + 2 < 2 ^ w ∧
        2 * (I.d + 1) + 1 < 2 ^ w ∧
        1 + sumInc < 2 ^ w⌝ *
      popSrcAssn I.L.hgL I.S.hg I.vm *
      Assn.list edgeIdsP I.edgeIds *
      Assn.list lvBufP I.lvBuf *
      popEdgesAssn I.stL (List.replicate I.capTE 0) (List.replicate I.capTE 0)
        (List.replicate I.capA 0) (List.replicate I.capA 0) (List.replicate I.capE 0)
        (emptyHGState I.capV I.capE I.capI)
  post := fun I args r =>
    ⨆ (edgeIdsP : ℕ) (lvBufP : ℕ) (teAH : List ℕ) (teAL : List ℕ)
      (aV : List ℕ) (aN : List ℕ) (e2H : List ℕ) (lvB : List ℕ) (stHg : HGState),
      let sumInc := edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d
      ⌜args = [I.L.hgL.eIncHeadP, I.L.hgL.incVP, I.L.hgL.eiNextP, I.L.hgL.vMarkP,
          edgeIdsP, lvBufP, I.stL.hgL.descP,
          I.stL.teAdhHeadP, I.stL.teAdhLenP, I.stL.aVertP, I.stL.aNextP, I.stL.eToHP, I.d] ∧
        r = 1 + sumInc ∧
        PopEdgesInv I I.d r teAH teAL aV aN e2H lvB stHg⌝ *
      popSrcAssn I.L.hgL I.S.hg I.vm *
      Assn.list edgeIdsP I.edgeIds *
      Assn.list lvBufP lvB *
      popEdgesAssn I.stL teAH teAL aV aN e2H stHg

set_option maxHeartbeats 800000 in
theorem tubrPopEdges_meets {w : ℕ} {p : Program}
    {f hgAddEdgeP copyIncP addAdhP : ℕ}
    (hp : p.procs[f]? = some (tubrPopEdges hgAddEdgeP copyIncP addAdhP))
    (hAE : Meets w p hgAddEdgeP ((hgAddEdgeSpec w).withCost fun _ _ => 80))
    (hCI : Meets w p copyIncP ((tubrCopyIncSpec w).withCost fun I _ =>
      260 * (I.src.eSlots I.origE).length + 60))
    (hAA : Meets w p addAdhP ((sbdAddAdhListSpec w).withCost fun x _ =>
      50 * x.2.2.2.2.2.2.2 + 50)) :
    Meets w p f ((tubrPopEdgesSpec w).withCost fun I _ =>
      270 * I.d + 360 * edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d + 80) := by
  sep_enter I with hVA ht_lt ht_act ht_int hvm_len hcomp hd3 hd_le hei_eq
    hcapTE hcapA hcapV hcapE hcapI hbuf_len
    hAd hStAd heiP hlvP hsz_w h2d_w hsum_w
  have hV := hVA.valid
  have hhg0_v : (emptyHGState I.capV I.capE I.capI).Valid := emptyHGState_valid (by wr_omega)
  sep_apply (popSrcAssn_unfold I.L.hgL I.S.hg I.vm)
  sep_apply (popEdgesAssn_unfold I.stL (List.replicate I.capTE 0) (List.replicate I.capTE 0)
    (List.replicate I.capA 0) (List.replicate I.capA 0) (List.replicate I.capE 0)
    (emptyHGState I.capV I.capE I.capI))
  sep_step; sep_step
  sep_while (fun (q : ℕ × ℕ × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) ×
      HGState × (ℕ × ℕ × ℕ)) =>
    let j := q.1; let adhN := q.2.1
    let (teAHC, teALC, aVC, aNC, e2HC, lvBC) := q.2.2.1
    let stHg := q.2.2.2.1
    let (oEO, nEO, lenO) := q.2.2.2.2
    (⟨[I.L.hgL.eIncHeadP, I.L.hgL.incVP, I.L.hgL.eiNextP, I.L.hgL.vMarkP,
       edgeIdsP, lvBufP, I.stL.hgL.descP,
       I.stL.teAdhHeadP, I.stL.teAdhLenP, I.stL.aVertP, I.stL.aNextP, I.stL.eToHP, I.d,
       adhN, j, oEO, nEO, lenO],
      PopEdgesInv I j adhN teAHC teALC aVC aNC e2HC lvBC stHg,
      270 * (I.d - j) + 360 * edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds j I.d + 30,
      [Assn.list I.L.hgL.eIncHeadP I.S.hg.eIncHead, Assn.list I.L.hgL.incVP I.S.hg.incV,
       Assn.list I.L.hgL.eiNextP I.S.hg.eiNext, Assn.list I.L.hgL.vMarkP I.vm,
       Assn.list edgeIdsP I.edgeIds,
       Assn.list I.stL.teAdhHeadP teAHC, Assn.list I.stL.teAdhLenP teALC,
       Assn.list I.stL.aVertP aVC, Assn.list I.stL.aNextP aNC,
       Assn.list I.stL.eToHP e2HC, Assn.list lvBufP lvBC,
       hgAssn I.stL.hgL stHg]⟩ : SInv))
    (fun q => I.d - q.1)
    from (0, 1,
      (List.replicate I.capTE 0, List.replicate I.capTE 0,
       List.replicate I.capA 0, List.replicate I.capA 0,
       List.replicate I.capE 0, I.lvBuf),
      emptyHGState I.capV I.capE I.capI, (0, 0, 0))
    with ⟨j, adhN, ⟨teAHC, teALC, aVC, aNC, e2HC, lvBC⟩, stHg, ⟨oEO, nEO, lenO⟩⟩
  · have hj_lt : j < I.d := hcond
    have hrem := edgeIdsRemInc_step (I.S.torsoHGraph I.t) I.edgeIds hj_lt
    have hj_ei : j < I.edgeIds.length := by wr_omega
    have hte_te : j + 1 < I.capTE := by wr_omega
    have horigE_H : I.edgeIds.getD j 0 ∈ (I.S.torsoHGraph I.t).edges := by
      rw [← hei_eq, List.mem_toFinset]
      have hget : I.edgeIds.getD j 0 = (I.edgeIds.take I.d)[j]'(by rw [List.length_take]; wr_omega) := by
        rw [List.getElem_take, List.getD_eq_getElem _ _ hj_ei]
      rw [hget]; exact List.getElem_mem _
    have horigE_src : I.edgeIds.getD j 0 ∈ I.S.hg.toHGraph.edges := by
      have heT : I.edgeIds.getD j 0 ∈ I.S.torsoEdgeSet I.t := horigE_H
      obtain ⟨h, hh, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp heT)
      have ht_deg : 2 ≤ I.S.activeTree.degree ⟨I.t, ht_lt, ht_act⟩ := by
        by_contra hlt; have h1 := (hV.leaf_flag ⟨I.t, ht_lt, ht_act⟩).1.mpr (by wr_omega)
        dsimp only at h1; wr_omega
      rw [← heq]; exact (hV.arena_edge_of_half ⟨I.t, ht_lt, ht_act⟩ ht_deg h hh).1
    have hinc_src_eq : I.S.hg.toHGraph.inc (I.edgeIds.getD j 0) = (I.S.torsoHGraph I.t).inc (I.edgeIds.getD j 0) :=
      (I.S.torsoHGraph_inc_of_mem horigE_H).symm
    have hdeg_orig : (I.S.hg.eSlots (I.edgeIds.getD j 0)).length = ((I.S.torsoHGraph I.t).inc (I.edgeIds.getD j 0)).card := by
      have he_lt := (hV.hg_valid.mem_edges_iff.mp horigE_src).1
      have he_cap := lt_of_lt_of_le he_lt hV.hg_valid.edgeNext_le
      have he_act := (hV.hg_valid.mem_edges_iff.mp horigE_src).2
      have hsll := (hV.hg_valid.eSLL (I.edgeIds.getD j 0) he_cap).1 he_act
      rw [← hinc_src_eq]; simp only [HGState.toHGraph]
      rw [List.toFinset_card_of_nodup hsll.2.2.1, List.length_map]
    have hsum_split : ((List.range j).map fun i => ((I.S.torsoHGraph I.t).inc (I.edgeIds.getD i 0)).card).sum +
        edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds j I.d =
        edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d := by
      have h1 : List.range I.d = List.range j ++ (List.range I.d).drop j := by
        have ht : (List.range I.d).take j = List.range j := by
          apply List.ext_getElem
          · simp; wr_omega
          · intro idx _ _; simp
        rw [← ht, List.take_append_drop]
      simp only [edgeIdsRemInc, List.drop_zero]
      conv_rhs => rw [h1, List.map_append, List.sum_append]
    sep_step
    try subst origE
    have horigE_g : I.edgeIds[j]'hj_ei = I.edgeIds.getD j 0 := (List.getD_eq_getElem _ _ hj_ei).symm
    rw [horigE_g]
    -- Call `hgAddEdge`
    have hhgV := hinv.hg_valid; have hhgE := hinv.hg_eNext; have hhgN := hinv.hg_numE
    have hhgC1 := hinv.hg_caps.1; have hhgC2 := hinv.hg_caps.2.1; have hhgC3 := hinv.hg_caps.2.2
    have hSt_hgD : I.stL.hgL.descP + 13 < 2 ^ w := hStAd.hgDescP
    have hSt_hgH : I.stL.hgL.hdrP + 4 < 2 ^ w := hStAd.hgHdrP
    have hSt_hgEA : I.stL.hgL.eActiveP + stHg.capE < 2 ^ w := by rw [hhgC2]; exact hStAd.hgEActiveP
    have hSt_hgES : I.stL.hgL.eSizeP + stHg.capE < 2 ^ w := by rw [hhgC2]; exact hStAd.hgESizeP
    have hSt_hgEIH : I.stL.hgL.eIncHeadP + stHg.capE < 2 ^ w := by rw [hhgC2]; exact hStAd.hgEIncHeadP
    sep_step from (I.stL.hgL, stHg)
    have hae_edges : stHg.addEdge.toHGraph.edges = insert j stHg.toHGraph.edges := hhgE ▸ h_2
    have hae_emp : stHg.addEdge.toHGraph.inc j = ∅ := hhgE ▸ h_3
    have hae_oth : ∀ e' ≠ j, stHg.addEdge.toHGraph.inc e' = stHg.toHGraph.inc e' := hhgE ▸ h_4
    have hj_e2h : j < e2HC.length := by rw [hinv.len_e2H]; wr_omega
    have hstE_e2h : stHg.edgeNext < e2HC.length := by rw [hhgE]; exact hj_e2h
    sep_step
    rw [hhgE]
    -- Call `tubrCopyInc`
    have hSrcV : I.S.hg.Valid := hV.hg_valid
    have hAd_eih : I.L.hgL.eIncHeadP + I.S.hg.capE < 2 ^ w := hAd.hgEIncHeadP
    have hAd_iv : I.L.hgL.incVP + I.S.hg.capI < 2 ^ w := hAd.hgIncVP
    have hAd_ein : I.L.hgL.eiNextP + I.S.hg.capI < 2 ^ w := hAd.hgEiNextP
    have hAd_vm : I.L.hgL.vMarkP + I.S.hg.capV < 2 ^ w := hAd.hgVMarkP
    have hl_lvB := hinv.len_lvB; have hhgI := hinv.hg_iNext; have hhgT := hinv.hg_totInc
    have hadhE := hinv.adhNext_eq
    have hvD_b : ∀ lv < stHg.addEdge.capV, stHg.addEdge.vDeg.getD lv 0 + (I.S.hg.eSlots (I.edgeIds.getD j 0)).length < 2 ^ w := by
      intro lv hlv
      dsimp [HGState.addEdge] at hlv ⊢
      rw [hhgC1] at hlv
      have := hinv.hg_vDeg lv hlv
      rw [hdeg_orig]; wr_omega
    have hstE_in : j ∈ stHg.addEdge.toHGraph.edges := by rw [hae_edges]; exact Finset.mem_insert_self ..
    have hstE_emp : stHg.addEdge.toHGraph.inc j = ∅ := hae_emp
    have hstCapI : stHg.addEdge.incNext + (I.S.hg.eSlots (I.edgeIds.getD j 0)).length ≤ stHg.addEdge.capI := by
      dsimp [HGState.addEdge]; rw [hhgI, hhgC3, hadhE, hdeg_orig]; wr_omega
    have hstTotI : stHg.addEdge.totalInc + (I.S.hg.eSlots (I.edgeIds.getD j 0)).length < 2 ^ w := by
      dsimp [HGState.addEdge]; rw [hhgT, hadhE, hdeg_orig]; wr_omega
    have hstCapV : I.nV ≤ stHg.addEdge.capV := by dsimp [HGState.addEdge]; rw [hhgC1]; exact hcapV
    have hst_vD : I.stL.hgL.vDegP + stHg.addEdge.capV < 2 ^ w := by dsimp [HGState.addEdge]; rw [hhgC1]; exact hStAd.hgVDegP
    have hst_vH : I.stL.hgL.vIncHeadP + stHg.addEdge.capV < 2 ^ w := by dsimp [HGState.addEdge]; rw [hhgC1]; exact hStAd.hgVIncHeadP
    have hst_eS : I.stL.hgL.eSizeP + stHg.addEdge.capE < 2 ^ w := by dsimp [HGState.addEdge]; rw [hhgC2]; exact hStAd.hgESizeP
    have hst_eH : I.stL.hgL.eIncHeadP + stHg.addEdge.capE < 2 ^ w := by dsimp [HGState.addEdge]; rw [hhgC2]; exact hStAd.hgEIncHeadP
    have hst_iV : I.stL.hgL.incVP + stHg.addEdge.capI < 2 ^ w := by dsimp [HGState.addEdge]; rw [hhgC3]; exact hStAd.hgIncVP
    have hst_iE : I.stL.hgL.incEP + stHg.addEdge.capI < 2 ^ w := by dsimp [HGState.addEdge]; rw [hhgC3]; exact hStAd.hgIncEP
    have hst_viP : I.stL.hgL.viPrevP + stHg.addEdge.capI < 2 ^ w := by dsimp [HGState.addEdge]; rw [hhgC3]; exact hStAd.hgViPrevP
    have hst_viN : I.stL.hgL.viNextP + stHg.addEdge.capI < 2 ^ w := by dsimp [HGState.addEdge]; rw [hhgC3]; exact hStAd.hgViNextP
    have hst_eiN : I.stL.hgL.eiNextP + stHg.addEdge.capI < 2 ^ w := by dsimp [HGState.addEdge]; rw [hhgC3]; exact hStAd.hgEiNextP
    sep_step from (TubrCopyIncIn.mk (I.S.torsoHGraph I.t) I.S.hg I.vm I.nV I.l2a I.stL.hgL stHg.addEdge lvBC (I.edgeIds.getD j 0) j)
    -- Call `sbdAddAdhList`
    have hl_aV := hinv.len_aV; have hl_aN := hinv.len_aN
    have hl_teAH := hinv.len_teAH; have hl_teAL := hinv.len_teAL
    have hl_lvB' : lvBuf'.length = I.lvBuf.length := by rw [h_17, hl_lvB]
    have hcard_lv : ((I.S.torsoHGraph I.t).inc (I.edgeIds.getD j 0)).card ≤ lvBuf'.length := by rw [hl_lvB']; wr_omega
    have hlvP' : lvBufP + lvBuf'.length < 2 ^ w := by rw [hl_lvB']; exact hlvP
    have hadh_aV : adhN + ((I.S.torsoHGraph I.t).inc (I.edgeIds.getD j 0)).card ≤ aVC.length := by rw [hl_aV, hadhE]; wr_omega
    have hlen_aN' : aNC.length = aVC.length := by rw [hl_aN, hl_aV]
    have hlen_teAL' : teALC.length = teAHC.length := by rw [hl_teAL, hl_teAH]
    have hte_teAH : j + 1 < teAHC.length := by rw [hl_teAH]; exact hte_te
    have hSt_teAH' : I.stL.teAdhHeadP + teAHC.length < 2 ^ w := by rw [hl_teAH]; exact hStAd.teAdhHeadP
    have hSt_teAL' : I.stL.teAdhLenP + teALC.length < 2 ^ w := by rw [hl_teAL]; exact hStAd.teAdhLenP
    have hSt_aV' : I.stL.aVertP + aVC.length < 2 ^ w := by rw [hl_aV]; exact hStAd.aVertP
    have hSt_aN' : I.stL.aNextP + aNC.length < 2 ^ w := by rw [hl_aN]; exact hStAd.aNextP
    sep_step from (teAHC, teALC, aVC, aNC, adhN, j + 1, lvBuf', ((I.S.torsoHGraph I.t).inc (I.edgeIds.getD j 0)).card)
    sep_step
    have hsum_succ : ((List.range (j + 1)).map fun i => ((I.S.torsoHGraph I.t).inc (I.edgeIds.getD i 0)).card).sum =
        ((List.range j).map fun i => ((I.S.torsoHGraph I.t).inc (I.edgeIds.getD i 0)).card).sum +
          ((I.S.torsoHGraph I.t).inc (I.edgeIds.getD j 0)).card := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hdst_eN : dst'.edgeNext = j + 1 := h_9.trans (congrArg (· + 1) hhgE)
    have hdst_nE : dst'.numEdges = j + 1 := h_10.trans (congrArg (· + 1) hhgN)
    have hdst_iN : dst'.incNext = adhNext := h_11.trans ((congrArg (· + _) hhgI).trans hadhNext.symm)
    have hdst_tI : dst'.totalInc = adhNext - 1 := by
      have h1 : stHg.addEdge.totalInc = stHg.totalInc := rfl
      rw [h_12, h1, hhgT, hadhNext, hadhE, Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left]
    have hdst_c1 : dst'.capV = I.capV := h_6.trans hhgC1
    have hdst_c2 : dst'.capE = I.capE := h_7.trans hhgC2
    have hdst_c3 : dst'.capI = I.capI := h_8.trans hhgC3
    refine ⟨Nat.succ_le_of_lt hj_lt,
      by rw [List.length_set, hinv.len_teAH], by rw [List.length_set, hinv.len_teAL],
      h_20.trans hl_aV, h_21.trans hl_aN, by rw [List.length_set, hinv.len_e2H], hl_lvB',
      by rw [hadhNext, hsum_succ, hadhE, Nat.add_assoc], ?_,
      h_5, ⟨hdst_c1, hdst_c2, hdst_c3⟩,
      hdst_eN, hdst_nE, hdst_iN, hdst_tI, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hij : i = j
      · subst hij
        refine ⟨slots, ?_, ?_, ?_, ?_⟩
        · rw [hg_getD_set_self (by rw [hinv.len_teAH]; exact hte_te), hadhNext]; exact h_22
        · rw [hg_getD_set_self (by rw [hinv.len_teAL]; exact hte_te)]; exact h_23
        · rw [h_25, List.nodup_reverse]; exact h_18
        · rw [h_25, List.toFinset_reverse]; exact h_19
      · have hi_lt_j : i < j := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hij
        obtain ⟨sl, hsll, hslen, hsnd, hsset⟩ := hinv.adh_eq i hi_lt_j
        have hne_s : i + 1 ≠ j + 1 := fun h => hij (Nat.succ.inj h)
        have hsll' : ValidSLL (teAHC.getD (i + 1) 0) aNext' adhNext sl := by
          rw [hadhNext]
          refine ⟨hsll.nodup, fun s hs => ⟨(hsll.bounds s hs).1, Nat.lt_of_lt_of_le (hsll.bounds s hs).2 (Nat.le_add_right _ _)⟩,
            hsll.head_eq, fun idx hidx => ?_, fun hne => ?_⟩
          · have hidx_sl : idx < sl.length := Nat.lt_of_succ_lt hidx
            have hlt := (hsll.bounds _ (List.getElem_mem hidx_sl)).2
            rw [(h_27 _ hlt).2]; exact hsll.step idx hidx
          · have hlt := (hsll.bounds _ (List.getLast_mem hne)).2
            rw [(h_27 _ hlt).2]; exact hsll.last_zero hne
        have hmap_eq : sl.map (fun a => aVert'.getD a 0) = sl.map (fun a => aVC.getD a 0) :=
          List.map_congr_left fun a ha => (h_27 a (hsll.bounds a ha).2).1
        refine ⟨sl, by rw [hg_getD_set_ne (Ne.symm hne_s)]; exact hsll',
          by rw [hg_getD_set_ne (Ne.symm hne_s)]; exact hslen,
          by rw [hmap_eq]; exact hsnd, by rw [hmap_eq]; exact hsset⟩
    · intro lv hlv
      have h1 := h_13 lv (by dsimp [HGState.addEdge]; rw [hhgC1]; exact hlv)
      have h2 := hinv.hg_vDeg lv hlv
      exact Nat.le_trans h1 (Nat.add_le_add_right h2 1)
    · rw [h_14, hae_edges, hinv.hg_edges, Finset.range_add_one]
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact h_15
      · rw [h_16 i hij, hae_oth i hij]
        exact hinv.hg_inc i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hij)
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact hg_getD_set_self hj_e2h
      · rw [hg_getD_set_ne (Ne.symm hij)]; exact hinv.eToH_eq i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hij)
  · have hj_eq : j = I.d := by have := hinv.hj; wr_omega
    subst hj_eq
    have hadhF : adhN = 1 + edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d := by
      simpa [edgeIdsRemInc] using hinv.adhNext_eq
    subst hadhF
    sep_apply (popSrcAssn_unfold I.L.hgL I.S.hg I.vm).symm
    sep_apply (popEdgesAssn_unfold I.stL teAHC teALC aVC aNC e2HC stHg).symm
    sep_run
  · refine ⟨Nat.zero_le _, by simp, by simp, by simp, by simp, by simp, rfl, by simp,
      fun _ h => by wr_omega, hhg0_v, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      fun _ _ => by simp [emptyHGState], by simp [emptyHGState, HGState.toHGraph],
      fun _ h => by wr_omega, fun _ h => by wr_omega⟩

/-! ## Main procedure: `tubrPopulateTriv` -/

/-- Populate an empty `SBDState` (at `stDescP`) into a compact trivial star `SBDState` for
`S.torsoHGraph t` satisfying `TrivSBDInv`, restoring `S.hg.vMark` to all zeros. -/
wram_def tubrPopulateTriv (initNodesP initEdgesP linkRootP popEdgesP clearVMP : ℕ)
    (sbdDescP, stDescP, localToArenaP, edgeIdsP, lvBufP, d, nV) {
  u := initNodesP(stDescP, edgeIdsP, d)
  u := initEdgesP(stDescP, d)
  hgDescP := mem[sbdDescP + 1]
  vMarkP  := mem[hgDescP + 3]
  eIncHP  := mem[hgDescP + 6]
  incVP   := mem[hgDescP + 8]
  eiNextP := mem[hgDescP + 12]
  stHdrP  := mem[stDescP]
  stHgDP  := mem[stDescP + 1]
  nSizeP  := mem[stDescP + 6]
  nEHP    := mem[stDescP + 8]
  teAHP   := mem[stDescP + 10]
  teALP   := mem[stDescP + 11]
  hNodeP  := mem[stDescP + 12]
  hPrevP  := mem[stDescP + 15]
  hNextP  := mem[stDescP + 16]
  aVertP  := mem[stDescP + 18]
  aNextP  := mem[stDescP + 19]
  vGlobP  := mem[stDescP + 20]
  eToHP   := mem[stDescP + 21]
  u := linkRootP(nEHP, hNodeP, hPrevP, hNextP, d)
  adhNext := popEdgesP(eIncHP, incVP, eiNextP, vMarkP, edgeIdsP, lvBufP, stHgDP,
                       teAHP, teALP, aVertP, aNextP, eToHP, d)
  totSize := d + adhNext - 1
  mem[nSizeP]     := totSize
  mem[stHdrP]     := d + 1
  mem[stHdrP + 1] := d + 1
  mem[stHdrP + 2] := adhNext
  mem[stHdrP + 3] := nV
  mem[stHdrP + 4] := 0
  u := clearVMP(vGlobP, vMarkP, localToArenaP, nV)
  return 0
}

/-- Input bundle for `tubrPopulateTrivSpec`. -/
structure TubrPopIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  t : ℕ
  vm : List ℕ
  l2a : List ℕ
  edgeIds : List ℕ
  lvBuf : List ℕ
  d : ℕ
  nV : ℕ
  stL : SBDLayout
  capN : ℕ
  capTE : ℕ
  capA : ℕ
  capV : ℕ
  capE : ℕ
  capI : ℕ
  capVG : ℕ

/-- Specification of `tubrPopulateTriv`. -/
def tubrPopulateTrivSpec (w : ℕ) : Spec TubrPopIn where
  pre := fun I args =>
    ⨆ (l2aP : ℕ) (edgeIdsP : ℕ) (lvBufP : ℕ),
      let H := I.S.torsoHGraph I.t
      let sumInc := edgeIdsRemInc H I.edgeIds 0 I.d
      ⌜args = [I.L.descP, I.stL.descP, l2aP, edgeIdsP, lvBufP, I.d, I.nV] ∧
        I.S.ValidAdh I.G ∧
        I.t < I.S.capN ∧ I.S.nActive.getD I.t 0 = 1 ∧ I.S.nIsLeaf.getD I.t 0 = 0 ∧
        I.S.hg.vMark = List.replicate I.S.hg.capV 0 ∧
        I.vm.length = I.S.hg.capV ∧
        VertCompaction H I.nV I.l2a I.vm ∧
        3 ≤ I.d ∧ I.d ≤ I.edgeIds.length ∧
        (I.edgeIds.take I.d).Nodup ∧
        (I.edgeIds.take I.d).toFinset = H.edges ∧
        H.IsNormal ∧
        I.d + 1 ≤ I.capN ∧ I.d + 1 ≤ I.capTE ∧
        1 + sumInc ≤ I.capA ∧ I.nV ≤ I.capV ∧ I.nV ≤ I.capVG ∧
        I.d ≤ I.capE ∧ 1 + sumInc ≤ I.capI ∧
        sumInc ≤ I.lvBuf.length ∧
        I.L.AddrsOk I.S w ∧
        I.stL.AddrsOk (emptySBDState I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG) w ∧
        l2aP + I.l2a.length < 2 ^ w ∧
        edgeIdsP + I.edgeIds.length < 2 ^ w ∧
        lvBufP + I.lvBuf.length < 2 ^ w ∧
        I.d + sumInc + 2 < 2 ^ w ∧
        2 * (I.d + 1) + 1 < 2 ^ w ∧
        I.nV + 1 < 2 ^ w ∧
        1 + sumInc < 2 ^ w⌝ *
      sbdAssn I.L (I.S.withVMark I.vm) *
      sbdAssn I.stL (emptySBDState I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG) *
      Assn.list l2aP I.l2a * Assn.list edgeIdsP I.edgeIds * Assn.list lvBufP I.lvBuf
  post := fun I args r =>
    ⨆ (l2aP : ℕ) (edgeIdsP : ℕ) (lvBufP : ℕ) (St : SBDState) (lvBuf' : List ℕ),
      let H := I.S.torsoHGraph I.t
      let Gc := compactHGraph H (fun av => I.vm.getD av 0 - 1)
      let sumInc := edgeIdsRemInc H I.edgeIds 0 I.d
      ⌜args = [I.L.descP, I.stL.descP, l2aP, edgeIdsP, lvBufP, I.d, I.nV] ∧
        r = 0 ∧
        TrivSBDInv Gc I.nV (I.edgeIds.take I.d) St ∧
        St.capN = I.capN ∧ St.capTE = I.capTE ∧ St.capA = I.capA ∧ St.capVG = I.capVG ∧
        St.hg.capV = I.capV ∧ St.hg.capE = I.capE ∧ St.hg.capI = I.capI ∧
        St.adhNext = 1 + sumInc ∧
        St.hg.edgeNext = I.d ∧ St.hg.numEdges = I.d ∧
        St.hg.incNext = 1 + sumInc ∧ St.hg.totalInc = sumInc ∧
        (∀ lv < I.capV, St.hg.vDeg.getD lv 0 ≤ I.d) ∧
        lvBuf'.length = I.lvBuf.length ∧
        I.stL.AddrsOk St w⌝ *
      sbdAssn I.L I.S *
      sbdAssn I.stL St *
      Assn.list l2aP I.l2a * Assn.list edgeIdsP I.edgeIds * Assn.list lvBufP lvBuf'

private def popFrameSt (stL : SBDLayout) (capN capTE capA capV capE capI capVG l2aP edgeIdsP lvBufP : ℕ)
    (l2a edgeIds lvBuf nA nL nLE nD nP nEH teA hO hE hT hN : List ℕ) : Assn :=
  Assn.list stL.hdrP [0, 1, 1, 0, 0] *
  Assn.list stL.nSizeP (List.replicate capN 0) *
  popEdgesAssn stL (List.replicate capTE 0) (List.replicate capTE 0)
    (List.replicate capA 0) (List.replicate capA 0) (List.replicate capE 0)
    (emptyHGState capV capE capI) *
  Assn.list stL.hPrevP (List.replicate (2 * capTE) 0) *
  Assn.list stL.hNextP (List.replicate (2 * capTE) 0) *
  Assn.list stL.vGlobP (List.replicate capV 0) *
  Assn.list stL.gMarkP (List.replicate capVG 0) *
  Assn.list l2aP l2a * Assn.list lvBufP lvBuf *
  popStNodeRest stL nA nL nLE nD nP * Assn.list stL.nEdgeHeadP nEH *
  Assn.list edgeIdsP edgeIds * popStEdgeRest stL teA hO hE hT * Assn.list stL.hNodeP hN

private lemma popFrameSt_eq (stL : SBDLayout) (capN capTE capA capV capE capI capVG l2aP edgeIdsP lvBufP : ℕ)
    (l2a edgeIds lvBuf nA nL nLE nD nP nEH teA hO hE hT hN : List ℕ) :
    Assn.list stL.hdrP [0, 1, 1, 0, 0] *
    Assn.list stL.nSizeP (List.replicate capN 0) *
    popEdgesAssn stL (List.replicate capTE 0) (List.replicate capTE 0)
      (List.replicate capA 0) (List.replicate capA 0) (List.replicate capE 0)
      (emptyHGState capV capE capI) *
    Assn.list stL.hPrevP (List.replicate (2 * capTE) 0) *
    Assn.list stL.hNextP (List.replicate (2 * capTE) 0) *
    Assn.list stL.vGlobP (List.replicate capV 0) *
    Assn.list stL.gMarkP (List.replicate capVG 0) *
    Assn.list l2aP l2a * Assn.list lvBufP lvBuf *
    popStNodeRest stL nA nL nLE nD nP * Assn.list stL.nEdgeHeadP nEH *
    Assn.list edgeIdsP edgeIds * popStEdgeRest stL teA hO hE hT * Assn.list stL.hNodeP hN =
    popFrameSt stL capN capTE capA capV capE capI capVG l2aP edgeIdsP lvBufP
      l2a edgeIds lvBuf nA nL nLE nD nP nEH teA hO hE hT hN := rfl

private def popFrameHdr (L stL : SBDLayout) (S : SBDState) (vm : List ℕ)
    (capV capVG l2aP edgeIdsP lvBufP : ℕ) (l2a edgeIds lvB : List ℕ)
    (teAH teAL aV aN e2H : List ℕ) (stHg : HGState)
    (nA nL nLE nD nP teA hO hE hT nEH1 hN1 hPr hNx : List ℕ) : Assn :=
  popSrcRest L S * popSrcAssn L.hgL S.hg vm *
  popEdgesAssn stL teAH teAL aV aN e2H stHg *
  Assn.list stL.vGlobP (List.replicate capV 0) *
  Assn.list stL.gMarkP (List.replicate capVG 0) *
  Assn.list l2aP l2a * Assn.list lvBufP lvB *
  popStNodeRest stL nA nL nLE nD nP * Assn.list edgeIdsP edgeIds *
  Assn.list stL.descP stL.descList * popStEdgeRest stL teA hO hE hT *
  popStLinkPack stL nEH1 hN1 hPr hNx

private lemma popFrameHdr_eq (L stL : SBDLayout) (S : SBDState) (vm : List ℕ)
    (capV capVG l2aP edgeIdsP lvBufP : ℕ) (l2a edgeIds lvB : List ℕ)
    (teAH teAL aV aN e2H : List ℕ) (stHg : HGState)
    (nA nL nLE nD nP teA hO hE hT nEH1 hN1 hPr hNx : List ℕ) :
    popSrcRest L S * popSrcAssn L.hgL S.hg vm *
    popEdgesAssn stL teAH teAL aV aN e2H stHg *
    Assn.list stL.vGlobP (List.replicate capV 0) *
    Assn.list stL.gMarkP (List.replicate capVG 0) *
    Assn.list l2aP l2a * Assn.list lvBufP lvB *
    popStNodeRest stL nA nL nLE nD nP * Assn.list edgeIdsP edgeIds *
    Assn.list stL.descP stL.descList * popStEdgeRest stL teA hO hE hT *
    popStLinkPack stL nEH1 hN1 hPr hNx =
    popFrameHdr L stL S vm capV capVG l2aP edgeIdsP lvBufP l2a edgeIds lvB
      teAH teAL aV aN e2H stHg nA nL nLE nD nP teA hO hE hT nEH1 hN1 hPr hNx := rfl

private def mkPopSt (I : TubrPopIn) (nA nL nLE nD nP nEH1 teA teAH teAL hN1 hO hE hPr hNx hT aV aN vG' e2H : List ℕ)
    (stHg : HGState) : SBDState :=
  let sumInc := edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d
  { capN := I.capN, capTE := I.capTE, capA := I.capA, capVG := I.capVG,
    nodeNext := I.d + 1, teNext := I.d + 1, adhNext := 1 + sumInc, vNext := I.nV, root := 0,
    nActive := nA, nIsLeaf := nL, nLeafEdge := nLE, nDeg := nD,
    nSize := (List.replicate I.capN 0).set 0 (I.d + (1 + sumInc) - 1), nParEdge := nP, nEdgeHead := nEH1,
    teActive := teA, teAdhHead := teAH, teAdhLen := teAL,
    hNode := hN1, hOpp := hO, hEdge := hE, hPrev := hPr, hNext := hNx, hTorsoE := hT,
    aVert := aV, aNext := aN, hg := stHg, vGlob := vG', eToH := e2H,
    gMark := List.replicate I.capVG 0 }

private lemma tubrPop_build_triv {I : TubrPopIn}
    {nA nL nLE nD nP nEH1 teA teAH teAL hN1 hO hE hPr hNx hT aV aN vG' e2H lvB rSlots : List ℕ}
    {stHg : HGState}
    (hcomp : VertCompaction (I.S.torsoHGraph I.t) I.nV I.l2a I.vm)
    (hd3 : 3 ≤ I.d) (hd_le : I.d ≤ I.edgeIds.length)
    (hei_nd : (I.edgeIds.take I.d).Nodup)
    (hei_eq : (I.edgeIds.take I.d).toFinset = (I.S.torsoHGraph I.t).edges)
    (hH_norm : (I.S.torsoHGraph I.t).IsNormal)
    (hcapN : I.d + 1 ≤ I.capN) (hcapTE : I.d + 1 ≤ I.capTE)
    (hcapA : 1 + edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d ≤ I.capA)
    (hcapV : I.nV ≤ I.capV) (hcapVG : I.nV ≤ I.capVG)
    (hnA_l : nA.length = I.capN) (hnL_l : nL.length = I.capN) (hnLE_l : nLE.length = I.capN)
    (hnD_l : nD.length = I.capN) (hnP_l : nP.length = I.capN)
    (hnA_eq : ∀ x < I.capN, nA.getD x 0 = if x ≤ I.d then 1 else 0)
    (hnL_eq : ∀ x ≤ I.d, nL.getD x 0 = if x = 0 then 0 else 1)
    (hnLE_eq : ∀ i < I.d, nLE.getD (i + 1) 0 = I.edgeIds.getD i 0)
    (hnD0 : nD.getD 0 0 = I.d) (hnD_lf : ∀ i < I.d, nD.getD (i + 1) 0 = 1)
    (hnP0 : nP.getD 0 0 = 0) (hnP_lf : ∀ i < I.d, nP.getD (i + 1) 0 = i + 1)
    (hteA_l : teA.length = I.capTE) (hhO_l : hO.length = 2 * I.capTE)
    (hhE_l : hE.length = 2 * I.capTE) (hhT_l : hT.length = 2 * I.capTE)
    (hteA_eq : ∀ te < I.capTE, teA.getD te 0 = if 1 ≤ te ∧ te ≤ I.d then 1 else 0)
    (hh_root : ∀ i < I.d, hO.getD (2 * (i + 1)) 0 = 2 * (i + 1) + 1 ∧
      hE.getD (2 * (i + 1)) 0 = i + 1 ∧ hT.getD (2 * (i + 1)) 0 = i)
    (hh_leaf : ∀ i < I.d, hO.getD (2 * (i + 1) + 1) 0 = 2 * (i + 1) ∧
      hE.getD (2 * (i + 1) + 1) 0 = i + 1)
    (hvG_l : vG'.length = I.capV) (hvG_id : ∀ i < I.nV, vG'.getD i 0 = i)
    (hLR_inv : LinkRootInv I.capN I.capTE I.d I.d nEH1 hN1 hPr hNx rSlots)
    (hPE_inv : PopEdgesInv (TubrPopEdgesIn.mk I.G I.L I.S I.t I.vm I.l2a I.edgeIds I.lvBuf I.d I.nV
      I.stL I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG) I.d
      (1 + edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d) teAH teAL aV aN e2H lvB stHg) :
    TrivSBDInv (compactHGraph (I.S.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)) I.nV (I.edgeIds.take I.d)
      (mkPopSt I nA nL nLE nD nP nEH1 teA teAH teAL hN1 hO hE hPr hNx hT aV aN vG' e2H stHg) := by
  let H := I.S.torsoHGraph I.t
  let Gc := compactHGraph H (fun av => I.vm.getD av 0 - 1)
  let sumInc := edgeIdsRemInc H I.edgeIds 0 I.d
  let St := mkPopSt I nA nL nLE nD nP nEH1 teA teAH teAL hN1 hO hE hPr hNx hT aV aN vG' e2H stHg
  have h0_capN : 0 < (List.replicate I.capN 0).length := by simp; wr_omega
  have hSt_sv : St.StructValid :=
    ⟨hnA_l, hnL_l, hnLE_l, hnD_l, by simp [St, mkPopSt], hnP_l,
     hLR_inv.len_nEH, hteA_l, hPE_inv.len_teAH, hPE_inv.len_teAL, hLR_inv.len_hN,
     hhO_l, hhE_l, hLR_inv.len_hPr, hLR_inv.len_hNx, hhT_l,
     hPE_inv.len_aV, hPE_inv.len_aN, by dsimp only [St, mkPopSt]; rw [hPE_inv.hg_caps.1]; exact hvG_l,
     hPE_inv.len_e2H.trans hPE_inv.hg_caps.2.1.symm, by simp [St, mkPopSt], hcapN,
     by dsimp [St, mkPopSt]; wr_omega, hcapTE, by dsimp [St, mkPopSt]; wr_omega, hcapA,
     by dsimp only [St, mkPopSt]; rw [hPE_inv.hg_caps.1]; exact hcapV, hPE_inv.hg_valid, rfl⟩
  have hlen_take : (I.edgeIds.take I.d).length = I.d := by rw [List.length_take]; exact Nat.min_eq_left hd_le
  have htake_getD : ∀ j < I.d, (I.edgeIds.take I.d).getD j 0 = I.edgeIds.getD j 0 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
  have hGc_inc : ∀ j < I.d, Gc.inc ((I.edgeIds.take I.d).getD j 0) =
      (H.inc (I.edgeIds.getD j 0)).image (fun av => I.vm.getD av 0 - 1) := fun j hj => by
    rw [htake_getD j hj]; rfl
  have hGc_card : ∀ j < I.d, (Gc.inc ((I.edgeIds.take I.d).getD j 0)).card =
      (H.inc (I.edgeIds.getD j 0)).card := fun j hj => by
    rw [hGc_inc j hj, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have haV : a ∈ H.verts := HGraph.mem_verts.mpr ⟨I.edgeIds.getD j 0, by
      rw [← hei_eq, List.mem_toFinset, ← htake_getD j hj, List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem _, ha⟩
    have hbV : b ∈ H.verts := HGraph.mem_verts.mpr ⟨I.edgeIds.getD j 0, by
      rw [← hei_eq, List.mem_toFinset, ← htake_getD j hj, List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem _, hb⟩
    dsimp only at hab
    rw [← (hcomp.vMark_mem a haV).2.2, hab, (hcomp.vMark_mem b hbV).2.2]
  refine ⟨hSt_sv, by wr_omega, hei_nd, hei_eq,
    (hcomp.compactHGraph_iso).isNormal_iff.mp hH_norm,
    fun v hv => by rw [hcomp.compact_verts, Finset.mem_range] at hv; exact hv,
    hcapVG, by dsimp only [St, mkPopSt]; rw [hPE_inv.hg_caps.1]; exact hcapV,
    by simp [mkPopSt, hlen_take], by simp [mkPopSt, hlen_take], rfl, rfl,
    fun x hx => by simpa [St, mkPopSt, hlen_take] using hnA_eq x hx,
    fun x hx => by simpa [St, mkPopSt, hlen_take] using hnL_eq x (by wr_omega),
    fun j hj => by rw [htake_getD j (by wr_omega)]; exact hnLE_eq j (by wr_omega),
    by simpa [St, mkPopSt, hlen_take] using hnD0,
    fun j hj => hnD_lf j (by wr_omega),
    hnP0, fun j hj => hnP_lf j (by wr_omega), ?_, ?_,
    fun j hj => ⟨hLR_inv.hN_root j (by wr_omega),
      (hh_root j (by wr_omega)).1, (hh_root j (by wr_omega)).2.1, (hh_root j (by wr_omega)).2.2⟩,
    fun j hj => ⟨hLR_inv.hN_leaf j (by wr_omega),
      (hh_leaf j (by wr_omega)).1, (hh_leaf j (by wr_omega)).2,
      hLR_inv.nEH_leaf j (by wr_omega), hLR_inv.hPr_leaf j (by wr_omega), hLR_inv.hNx_leaf j (by wr_omega)⟩,
    ⟨rSlots, by simpa [St, mkPopSt, hlen_take] using hLR_inv.root_dll,
      by simpa [hlen_take] using hLR_inv.root_perm⟩,
    fun j hj => by
      obtain ⟨sl, hsll, hslen, hsnd, hsset⟩ := hPE_inv.adh_eq j (by wr_omega)
      exact ⟨sl, hsll, hslen, hsnd, hsset.trans (hGc_inc j (by wr_omega)).symm⟩,
    by simpa [St, mkPopSt, hlen_take] using hPE_inv.hg_edges,
    fun j hj => (hPE_inv.hg_inc j (by wr_omega)).trans (hGc_inc j (by wr_omega)).symm,
    fun j hj => hPE_inv.eToH_eq j (by wr_omega),
    hvG_id⟩
  · simp only [mkPopSt, hlen_take, hg_getD_set_self h0_capN, edgeIdsRemInc, List.drop_zero]
    have hsub : I.d + (1 + ((List.range I.d).map fun i => (H.inc (I.edgeIds.getD i 0)).card).sum) - 1 =
        I.d + ((List.range I.d).map fun i => (H.inc (I.edgeIds.getD i 0)).card).sum := by wr_omega
    rw [hsub]; congr 1; congr 1
    apply List.map_congr_left
    intro j hj; exact (hGc_card j (List.mem_range.mp hj)).symm
  · intro te hte
    have hte_lt : te < I.capTE := by simp [mkPopSt] at hte; wr_omega
    dsimp only [mkPopSt]
    rw [hteA_eq te hte_lt]
    have : te ≤ I.d := by simp [mkPopSt] at hte; wr_omega
    simp [this]

set_option maxHeartbeats 800000 in
theorem tubrPopulateTriv_meets {w : ℕ} {p : Program}
    {f initNodesP initEdgesP linkRootP popEdgesP clearVMP : ℕ}
    (hp : p.procs[f]? = some (tubrPopulateTriv initNodesP initEdgesP linkRootP popEdgesP clearVMP))
    (hIN : Meets w p initNodesP ((tubrInitStarNodesSpec w).withCost fun x _ => 90 * x.2.2.1 + 120))
    (hIE : Meets w p initEdgesP ((tubrInitStarEdgesSpec w).withCost fun x _ => 95 * x.2.2 + 90))
    (hLR : Meets w p linkRootP ((tubrLinkStarRootSpec w).withCost fun x _ => 140 * x.2.2.2.1 + 60))
    (hPE : Meets w p popEdgesP ((tubrPopEdgesSpec w).withCost fun I _ =>
      270 * I.d + 360 * edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d + 80))
    (hCV : Meets w p clearVMP ((tubrClearVMarkSpec w).withCost fun x _ => 45 * x.2.1 + 40)) :
    Meets w p f ((tubrPopulateTrivSpec w).withCost fun I _ =>
      620 * I.d + 360 * edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d + 45 * I.nV + 650) := by
  sep_enter I with hVA ht_lt ht_act ht_int hvm0 hvm_len hcomp hd3 hd_le hei_nd hei_eq hH_norm
    hcapN hcapTE hcapA hcapV hcapVG hcapE hcapI hbuf_len hAd hStAd hl2aP heiP hlvP
    hsz_w h2d_w hnV_w hsum_w
  have hV := hVA.valid
  sep_apply (sbdAssn_unfold I.stL (emptySBDState I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG))
  sep_apply (sbdNodeAssn_unfold I.stL (emptySBDState I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG))
  have hStD : I.stL.descP + 23 < 2 ^ w := hStAd.descP
  have hStNA : I.stL.nActiveP + I.capN < 2 ^ w := hStAd.nActiveP
  have hStNL : I.stL.nIsLeafP + I.capN < 2 ^ w := hStAd.nIsLeafP
  have hStNLE : I.stL.nLeafEdgeP + I.capN < 2 ^ w := hStAd.nLeafEdgeP
  have hStND : I.stL.nDegP + I.capN < 2 ^ w := hStAd.nDegP
  have hStNP : I.stL.nParEdgeP + I.capN < 2 ^ w := hStAd.nParEdgeP
  have hStNEH : I.stL.nEdgeHeadP + I.capN < 2 ^ w := hStAd.nEdgeHeadP
  have hStTA : I.stL.teActiveP + I.capTE < 2 ^ w := hStAd.teActiveP
  have hStHN : I.stL.hNodeP + 2 * I.capTE < 2 ^ w := hStAd.hNodeP
  have hStHO : I.stL.hOppP + 2 * I.capTE < 2 ^ w := hStAd.hOppP
  have hStHE : I.stL.hEdgeP + 2 * I.capTE < 2 ^ w := hStAd.hEdgeP
  have hStHT : I.stL.hTorsoEP + 2 * I.capTE < 2 ^ w := hStAd.hTorsoEP
  -- Call 1: `tubrInitStarNodes`
  sep_step from (I.stL, I.capN, I.d, I.edgeIds)
  sep_apply (popStNodeRest_eq I.stL nA nL nLE nD nP).symm
  -- Call 2: `tubrInitStarEdges`
  sep_apply (sbdEdgeAssn_unfold I.stL (emptySBDState I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG))
  sep_step from (I.stL, I.capTE, I.d)
  sep_apply (popStEdgeRest_eq I.stL teA hO hE hT).symm
  -- Pack `popEdgesAssn` BEFORE reading descriptors!
  sep_apply (sbdAdhAssn_unfold I.stL (emptySBDState I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG))
  sep_apply (sbdArenaAssn_unfold I.stL (emptySBDState I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG))
  sep_apply (popEdgesAssn_from_parts I.stL (List.replicate I.capTE 0) (List.replicate I.capTE 0)
    (List.replicate I.capA 0) (List.replicate I.capA 0) (List.replicate I.capE 0)
    (emptyHGState I.capV I.capE I.capI))
  dsimp only [emptySBDState]
  -- Pack all `I.stL` + scratch atoms into 1 opaque frame while reading `I.L` pointers!
  sep_apply (popFrameSt_eq I.stL I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG l2aP edgeIdsP lvBufP
    I.l2a I.edgeIds I.lvBuf nA nL nLE nD nP nEH teA hO hE hT hN)
  -- Read `I.L` pointers (tiny heap!)
  sep_apply (sbdAssn_unfold I.L (I.S.withVMark I.vm))
  sep_apply (tubr_sbd_desc_eq I.L)
  sep_step
  sep_apply (tubr_sbd_desc_eq I.L).symm
  sep_apply (sbdArenaAssn_unfold I.L (I.S.withVMark I.vm))
  sep_apply (tubr_hgAssn_unfold I.L.hgL (I.S.withVMark I.vm).hg)
  sep_apply (tubr_hg_desc_eq I.L.hgL)
  sep_step; sep_step; sep_step; sep_step
  sep_apply (tubr_hg_desc_eq I.L.hgL).symm
  sep_apply (tubr_hgAssn_unfold I.L.hgL (I.S.withVMark I.vm).hg).symm
  sep_apply (sbdArenaAssn_unfold I.L (I.S.withVMark I.vm)).symm
  sep_apply (sbdAssn_unfold I.L (I.S.withVMark I.vm)).symm
  sep_apply (sbdAssn_split_popSrc I.L I.S I.vm)
  -- Read `I.stL` pointers (ONLY 4 atoms in heap!)
  sep_apply (tubr_sbd_desc_eq I.stL)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  sep_apply (tubr_sbd_desc_eq I.stL).symm
  sep_apply (popFrameSt_eq I.stL I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG l2aP edgeIdsP lvBufP
    I.l2a I.edgeIds I.lvBuf nA nL nLE nD nP nEH teA hO hE hT hN).symm
  subst hgDescP vMarkP eIncHP incVP eiNextP stHdrP stHgDP nSizeP nEHP teAHP teALP hNodeP hPrevP hNextP aVertP aNextP vGlobP eToHP
  -- Call 3: `tubrLinkStarRoot` (4 atoms!)
  have hhN_leaf0 : ∀ i < I.d, hN.getD (2 * (i + 1) + 1) 0 = i + 1 := fun i hi => (h_23 i hi).1
  have hStHPr : I.stL.hPrevP + 2 * I.capTE < 2 ^ w := hStAd.hPrevP
  have hStHNx : I.stL.hNextP + 2 * I.capTE < 2 ^ w := hStAd.hNextP
  sep_step from (I.stL, I.capN, I.capTE, I.d, nEH, hN)
  sep_apply (popStLinkPack_eq I.stL nEH_1 hN_1 hPr hNx).symm
  -- Call 4: `tubrPopEdges` (4 atoms!)
  sep_step from (TubrPopEdgesIn.mk I.G I.L I.S I.t I.vm I.l2a I.edgeIds I.lvBuf I.d I.nV
    I.stL I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG)
  -- Write `nSize[0]` and header words (pack untouched atoms!)
  sep_apply (popFrameHdr_eq I.L I.stL I.S I.vm I.capV I.capVG l2aP edgeIdsP lvBufP I.l2a I.edgeIds lvB
    teAH teAL aV aN e2H stHg nA nL nLE nD nP teA hO hE hT nEH_1 hN_1 hPr hNx)
  have h0_capN : 0 < (List.replicate I.capN 0).length := by simp; wr_omega
  have hStNS : I.stL.nSizeP + I.capN < 2 ^ w := hStAd.nSizeP
  have hStH : I.stL.hdrP + 5 < 2 ^ w := hStAd.hdrP
  sep_step; sep_step
  sep_apply (tubr_sbd_list_5 I.stL.hdrP 0 1 1 0 0)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (tubr_sbd_list_5 I.stL.hdrP (I.d + 1) (I.d + 1)
    (1 + edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d) I.nV 0).symm
  sep_apply (popFrameHdr_eq I.L I.stL I.S I.vm I.capV I.capVG l2aP edgeIdsP lvBufP I.l2a I.edgeIds lvB
    teAH teAL aV aN e2H stHg nA nL nLE nD nP teA hO hE hT nEH_1 hN_1 hPr hNx).symm
  sep_apply (popSrcAssn_unfold I.L.hgL I.S.hg I.vm)
  -- Call 5: `tubrClearVMark`
  have hH_lt_capV : ∀ av ∈ (I.S.torsoHGraph I.t).verts, av < I.S.hg.capV := by
    intro av hav
    obtain ⟨e, he, hinc⟩ := HGraph.mem_verts.mp hav
    have heT : e ∈ I.S.torsoEdgeSet I.t := he
    rw [I.S.torsoHGraph_inc_of_mem heT] at hinc
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heT)
    have ht_deg : 2 ≤ I.S.activeTree.degree ⟨I.t, ht_lt, ht_act⟩ := by
      by_contra hlt; have h1 := (hV.leaf_flag ⟨I.t, ht_lt, ht_act⟩).1.mpr (by wr_omega)
      dsimp only at h1; wr_omega
    have he_mem := (hV.arena_edge_of_half ⟨I.t, ht_lt, ht_act⟩ ht_deg h hh).1
    exact lt_of_lt_of_le (hV.arena_verts_lt _ he_mem av hinc).1 hV.vNext_le
  have hStVG : I.stL.vGlobP + I.capV < 2 ^ w := hStAd.vGlobP
  have hAdVM : I.L.hgL.vMarkP + I.S.hg.capV < 2 ^ w := hAd.hgVMarkP
  sep_step from (I.S.torsoHGraph I.t, I.nV, I.capV, I.S.hg.capV, I.l2a, I.vm)
  -- Assemble `St` and prove `TrivSBDInv` via `tubrPop_build_triv`
  obtain ⟨rSlots, hLR_inv⟩ := ‹∃ rSlots : List ℕ, LinkRootInv I.capN I.capTE I.d I.d nEH_1 hN_1 hPr hNx rSlots›
  have hPE_inv : PopEdgesInv (TubrPopEdgesIn.mk I.G I.L I.S I.t I.vm I.l2a I.edgeIds I.lvBuf I.d I.nV
      I.stL I.capN I.capTE I.capA I.capV I.capE I.capI I.capVG) I.d
      (1 + edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d) teAH teAL aV aN e2H lvB stHg := by
    assumption
  have hvG_l : vG'.length = I.capV := by assumption
  have hvG_id : ∀ i < I.nV, vG'.getD i 0 = i := by assumption
  have hTriv := tubrPop_build_triv hcomp hd3 hd_le hei_nd hei_eq hH_norm hcapN hcapTE hcapA hcapV hcapVG
    h_1 h_2 h_3 h_4 h_5 h_7 h_8 h_9 h_10 h_11 h_12 h_13 h_16 h_18 h_19 h_20 h_21 h_22
    (fun i hi => ⟨(h_23 i hi).2.1, (h_23 i hi).2.2⟩) hvG_l hvG_id hLR_inv hPE_inv
  wr_set St := mkPopSt I nA nL nLE nD nP nEH_1 teA teAH teAL hN_1 hO hE hPr hNx hT aV aN vG' e2H stHg
  subst adhNext totSize
  rw [← hvm0]
  sep_apply (popSrcAssn_unfold I.L.hgL I.S.hg I.S.hg.vMark).symm
  have hS_vm : I.S.withVMark I.S.hg.vMark = I.S := rfl
  sep_apply (sbdAssn_split_popSrc I.L I.S I.S.hg.vMark).symm
  rw [hS_vm]
  sep_apply (popSt_reasm I.stL St)
  have hStAd' : I.stL.AddrsOk St w :=
    hStAd.of_same_caps rfl rfl rfl rfl hPE_inv.hg_caps.1 hPE_inv.hg_caps.2.1 hPE_inv.hg_caps.2.2
  have hc1 : St.hg.capV = I.capV := hPE_inv.hg_caps.1
  have hc2 : St.hg.capE = I.capE := hPE_inv.hg_caps.2.1
  have hc3 : St.hg.capI = I.capI := hPE_inv.hg_caps.2.2
  have heN : St.hg.edgeNext = I.d := hPE_inv.hg_eNext
  have hnE : St.hg.numEdges = I.d := hPE_inv.hg_numE
  have hiN : St.hg.incNext = 1 + edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d := hPE_inv.hg_iNext
  have htI : St.hg.totalInc = edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d :=
    hPE_inv.hg_totInc.trans (Nat.add_sub_cancel_left 1 _)
  have hvD : ∀ lv < I.capV, St.hg.vDeg.getD lv 0 ≤ I.d := hPE_inv.hg_vDeg
  have hlvL : lvB.length = I.lvBuf.length := hPE_inv.len_lvB
  have hSt_capN : St.capN = I.capN := rfl
  have hSt_capTE : St.capTE = I.capTE := rfl
  have hSt_capA : St.capA = I.capA := rfl
  have hSt_capVG : St.capVG = I.capVG := rfl
  have hSt_adhN : St.adhNext = 1 + edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d := rfl
  sep_run

end MinorDecomp
