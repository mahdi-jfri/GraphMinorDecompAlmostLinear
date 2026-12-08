module

public import MinorDecomp.Wall.Lemma131RefineAlgo
public import MinorDecomp.Wall.Lemma131DiskTraced
import MinorDecomp.Nest.Claim10A
import MinorDecomp.Wall.Lemma131UnpackCells
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Grounded-Cycle Tracing for Lemma 13.1

Implements deterministic Word-RAM tracing of a grounded cycle `C` (avoiding `R.center`) into a
directed flag cycle `Γ = T.fullTrace hR hG hAv` in the refined traced map `T` of `diskTracedMap`
(Section 10; Lemma 13.1):

- `collectNodePositions`: scans `C.verts` against `isNode` in `O(|C| + 1)` to extract the
  increasing list `nodePositions R C`.
- `lookupChord`: `O(1)` closed-form directed chord lookup matching `diskRefineChord` verbatim.
- `traceGroundedStep` / `traceGroundedCycle`: traces `C` in `O(|C| + 1)`, returning `|Γ|` and
  writing `(T.fullTrace hR hG hAv).map Fin.val`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Pure Helpers and Bridge to `TracedMap.fullTrace` -/

@[expose] public section

/-- Positions `t < k` in `cV` where `isNode[cV[t]] ≠ 0`. -/
def nodePositionsNat (isNode cV : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).filter (fun t => decide (isNode.getD (cV.getD t 0) 0 ≠ 0))

/-- Concrete list of flag indices traced from `(cV, cE)` through node positions `ps`. -/
def traceGroundedList (M_fin : NodeMap) (cells : List Cell) (base : ℕ → ℕ)
    (eToC cV cE ps : List ℕ) : List ℕ :=
  (List.range ps.length).map fun idx =>
    let a := ps.getD idx 0
    let b := ps.getD (if idx + 1 < ps.length then idx + 1 else 0) 0
    let ci := eToC.getD (cE.getD a 0) 0
    diskRefineChord M_fin cells base ci (cV.getD a 0) (cV.getD b 0)

/-- Prefix of `traceGroundedList` for the first `k` segments. -/
def traceGroundedPref (M_fin : NodeMap) (cells : List Cell) (base : ℕ → ℕ)
    (eToC cV cE ps : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun idx =>
    let a := ps.getD idx 0
    let b := ps.getD (if idx + 1 < ps.length then idx + 1 else 0) 0
    let ci := eToC.getD (cE.getD a 0) 0
    diskRefineChord M_fin cells base ci (cV.getD a 0) (cV.getD b 0)

end

lemma nodePositionsNat_length_le (isNode cV : List ℕ) (k : ℕ) :
    (nodePositionsNat isNode cV k).length ≤ k := by
  simpa [nodePositionsNat] using List.length_filter_le
    (fun t => decide (isNode.getD (cV.getD t 0) 0 ≠ 0)) (List.range k)

lemma nodePositionsNat_succ (isNode cV : List ℕ) (k : ℕ) :
    nodePositionsNat isNode cV (k + 1) =
      if isNode.getD (cV.getD k 0) 0 = 0 then nodePositionsNat isNode cV k
      else nodePositionsNat isNode cV k ++ [k] := by
  by_cases h : isNode.getD (cV.getD k 0) 0 = 0 <;>
    simp only [nodePositionsNat, List.range_succ, List.filter_append, List.filter_cons,
      List.filter_nil, h, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true,
      decide_false, decide_true, Bool.false_eq_true, List.append_nil]

private lemma list_set_pref_at' {D pref : List ℕ} {i v : ℕ}
    (hp : pref.length = i) (hi : i < D.length) :
    (pref ++ D.drop i).set i v = (pref ++ [v]) ++ D.drop (i + 1) := by
  rw [List.set_append, if_neg (by wr_omega), hp, Nat.sub_self, List.append_assoc]
  congr 1
  rw [← List.cons_getElem_drop_succ (h := hi), List.set_cons_zero]
  rfl

lemma traceGroundedPref_length (M_fin : NodeMap) (cells : List Cell) (base : ℕ → ℕ)
    (eToC cV cE ps : List ℕ) (k : ℕ) :
    (traceGroundedPref M_fin cells base eToC cV cE ps k).length = k := by
  simp [traceGroundedPref]

lemma traceGroundedPref_full (M_fin : NodeMap) (cells : List Cell) (base : ℕ → ℕ)
    (eToC cV cE ps : List ℕ) :
    traceGroundedPref M_fin cells base eToC cV cE ps ps.length =
      traceGroundedList M_fin cells base eToC cV cE ps := rfl

public lemma nodePositionsNat_eq_map_val (R : Rendition) (C : Cycle) (isNode : List ℕ)
    (hv_lt : ∀ v ∈ C.verts, v < isNode.length)
    (hnode : ∀ v < isNode.length, isNode.getD v 0 ≠ 0 ↔ R.map.IsNode v) :
    nodePositionsNat isNode C.verts C.verts.length = (nodePositions R C).map Fin.val := by
  classical
  unfold nodePositionsNat nodePositions
  have hr : List.range C.verts.length = (List.finRange C.verts.length).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hr, List.filter_map]
  congr 1
  apply List.filter_congr
  intro k _
  have hvk_lt : C.verts[k.1]'k.2 < isNode.length := hv_lt _ (List.getElem_mem k.2)
  have hget : C.verts.getD k.1 0 = C.verts[k.1]'k.2 := List.getD_eq_getElem _ _ k.2
  simp only [Function.comp_apply, hget, decide_eq_decide]
  exact hnode _ hvk_lt

private lemma no_node_between_consecutive_pos {R : Rendition} {C : Cycle}
    (hL : 0 < C.verts.length)
    (r : ℕ) (hr : r < (nodePositions R C).length) (h2 : 2 ≤ (nodePositions R C).length) :
    let ps := nodePositions R C
    let a := ps[r]'hr
    let b := ps[(r + 1) % ps.length]'(Nat.mod_lt _ (show 0 < (nodePositions R C).length by wr_omega))
    let cd := if a.1 < b.1 then b.1 - a.1 else b.1 + C.verts.length - a.1
    ∀ d, 0 < d → d < cd →
      ¬ R.map.IsNode (C.verts[(a.1 + d) % C.verts.length]'(Nat.mod_lt _ hL)) := by
  classical
  intro ps a b cd d hd hcd hnode
  have hps_len : ps.length = (nodePositions R C).length := rfl
  have hord : ps.Pairwise (· < ·) := by
    unfold ps nodePositions
    exact List.Pairwise.filter _ (List.pairwise_lt_finRange C.verts.length)
  have hord_get : ∀ i j (hi : i < ps.length) (hj : j < ps.length), i < j → ps[i]'hi < ps[j]'hj :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hord i j hi hj hij
  let m : Fin C.verts.length := ⟨(a.1 + d) % C.verts.length, Nat.mod_lt _ hL⟩
  have hm_mem : m ∈ ps := by
    unfold ps nodePositions
    simp [m, hnode]
  rcases List.mem_iff_getElem.mp hm_mem with ⟨q, hq, hqm⟩
  by_cases hlast : r + 1 < ps.length
  · have hb_eq : b = ps[r + 1]'hlast := by dsimp only [b]; congr 1; exact Nat.mod_eq_of_lt hlast
    have hab : a.1 < b.1 := by simpa [a, hb_eq] using hord_get r (r + 1) hr hlast (by wr_omega)
    have hcd_eq : cd = b.1 - a.1 := by simp [cd, hab]
    have hm_val : m.1 = a.1 + d := Nat.mod_eq_of_lt (by have := b.2; wr_omega)
    have hgt : a < m := show a.1 < m.1 by rw [hm_val]; wr_omega
    have hlt : m < b := show m.1 < b.1 by rw [hm_val]; wr_omega
    have hq_gt : r < q := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt'
      · exact ne_of_lt hgt hqm
      · exact lt_asymm hgt (hqm ▸ hord_get q r hq hr hlt')
    have hq_lt : q < r + 1 := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt'
      · exact ne_of_lt hlt (hqm.symm.trans hb_eq.symm)
      · exact lt_asymm hlt (by rw [← hqm, hb_eq]; exact hord_get (r + 1) q hlast hq hlt')
    wr_omega
  · have hb_eq : b = ps[0]'(by wr_omega) := by
      dsimp only [b]; congr 1
      rw [show r + 1 = ps.length by wr_omega, Nat.mod_self]
    have hba : b.1 < a.1 := by simpa [a, hb_eq] using hord_get 0 r (by wr_omega) hr (by wr_omega)
    have hcd_eq : cd = b.1 + C.verts.length - a.1 := by simp [cd, show ¬ a.1 < b.1 by wr_omega]
    by_cases hwrap : a.1 + d < C.verts.length
    · have hm_val : m.1 = a.1 + d := Nat.mod_eq_of_lt hwrap
      have hgt : a < m := show a.1 < m.1 by rw [hm_val]; wr_omega
      have hq_le : q ≤ r := by wr_omega
      rcases eq_or_lt_of_le hq_le with rfl | hlt'
      · exact ne_of_lt hgt hqm
      · exact lt_asymm hgt (hqm ▸ hord_get q r hq hr hlt')
    · have hm_val : m.1 = a.1 + d - C.verts.length := by
        dsimp only [m]
        have hs : a.1 + d = (a.1 + d - C.verts.length) + C.verts.length := by wr_omega
        conv_lhs => rw [hs]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := a.2; have := b.2; wr_omega)]
      have hlt : m < b := show m.1 < b.1 by rw [hm_val]; have := a.2; have := b.2; wr_omega
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · exact ne_of_lt hlt (hqm.symm.trans hb_eq.symm)
      · exact lt_asymm hlt (by rw [← hqm, hb_eq]; exact hord_get 0 q (by wr_omega) hq hpos)

/-- Bridge theorem: `traceGroundedList` on `nodePositions R C` reproduces
`(T.fullTrace hR hG hAv).map Fin.val` verbatim. -/
public theorem traceGroundedList_eq_fullTrace {S : Society} {R : Rendition}
    (T : TracedMap S R) (hR : R.IsRendition S) {C : Cycle}
    (hG : Rendition.IsGrounded S R C) (hAv : Rendition.AvoidsCenter R C)
    (base : ℕ → ℕ) (eToC : List ℕ)
    (heToC : ∀ i : Fin R.cells.length, ∀ e ∈ R.cells[i].edges, eToC.getD e 0 = i.1)
    (hchord : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ),
      a ∈ R.cells[i].ports → b ∈ R.cells[i].ports → a ≠ b →
        ((T.cellData i hi).chord a b).1 = diskRefineChord T.map R.cells base i.1 a b) :
    traceGroundedList T.map R.cells base eToC C.verts C.edges ((nodePositions R C).map Fin.val) =
      (T.fullTrace hR hG hAv).map Fin.val := by
  classical
  let ps := nodePositions R C
  have hps_ge2 : 2 ≤ ps.length := by
    have h2 : 2 ≤ (Rendition.cycleNodes R C).length := hG.cycleNodes_length_ge_two hR
    have hlen : (T.fullTrace hR hG hAv).length = (Rendition.cycleNodes R C).length :=
      T.fullTrace_length hR hG hAv
    have hlen2 : (T.fullTrace hR hG hAv).length = ps.length := by simp [TracedMap.fullTrace, ps]
    wr_omega
  have hord : ps.Pairwise (· < ·) := by
    unfold ps nodePositions
    exact List.Pairwise.filter _ (List.pairwise_lt_finRange C.verts.length)
  have hnodup : ps.Nodup := hord.imp (fun h => ne_of_lt h)
  apply List.ext_getElem
  · simp [traceGroundedList, TracedMap.fullTrace]
  · intro idx h1 h2
    have hidx : idx < ps.length := by simpa [traceGroundedList, ps] using h1
    let a : Fin C.verts.length := ps[idx]'hidx
    let nxtIdx : ℕ := if idx + 1 < ps.length then idx + 1 else 0
    have hnxt_eq : nxtIdx = (idx + 1) % ps.length := by
      dsimp only [nxtIdx]
      split_ifs with hlt
      · exact (Nat.mod_eq_of_lt hlt).symm
      · rw [show idx + 1 = ps.length by wr_omega, Nat.mod_self]
    have hnxt_lt : nxtIdx < ps.length := by rw [hnxt_eq]; exact Nat.mod_lt _ (by wr_omega)
    let b : Fin C.verts.length := ps[nxtIdx]'hnxt_lt
    have hab_ne : a ≠ b := by
      intro hab
      have hidx_eq : idx = nxtIdx := (List.Nodup.getElem_inj_iff hnodup).mp hab
      dsimp only [nxtIdx] at hidx_eq
      split_ifs at hidx_eq <;> wr_omega
    have ha_node : R.map.IsNode (C.verts[a.1]'a.2) := by
      have hm : a ∈ ps := List.getElem_mem hidx
      unfold ps nodePositions at hm; simpa using hm
    have hb_node : R.map.IsNode (C.verts[b.1]'b.2) := by
      have hm : b ∈ ps := List.getElem_mem hnxt_lt
      unfold ps nodePositions at hm; simpa using hm
    let i := Rendition.cycleCellAt hR hG.1 a.1
    have hi_ne : i.1 ≠ R.center := by
      intro hctr
      have hlt : R.center < R.cells.length := hctr ▸ i.2
      have hm := Rendition.cellOfEdge_mem hR (hG.1.edge_lt ⟨a.1, hG.1.2.1.symm ▸ a.2⟩)
      have hce : Rendition.cellOfEdge hR (hG.1.edge_lt ⟨a.1, hG.1.2.1.symm ▸ a.2⟩) = i :=
        (Rendition.cycleCellAt_eq_of_lt hR hG.1 a.2).symm
      have hfin : i = ⟨R.center, hlt⟩ := Fin.ext hctr
      simp only [hce, hfin] at hm
      exact hAv hlt _ (List.getElem_mem _) hm
    have hv_ne : C.verts[a.1]'a.2 ≠ C.verts[b.1]'b.2 :=
      fun h => hab_ne (Fin.ext ((List.Nodup.getElem_inj_iff hG.1.2.2.1).mp h))
    have ha_cell : C.verts[a.1]'a.2 ∈ R.cells[i].verts := by
      have hm := (Rendition.cycleCellAt_ends_mem hR hG.1 a.1).1
      simpa [Nat.mod_eq_of_lt a.2] using hm
    let cd := if a.1 < b.1 then b.1 - a.1 else b.1 + C.verts.length - a.1
    have hcd_pos : 0 < cd := by
      dsimp only [cd]; split_ifs
      · wr_omega
      · have := a.2; wr_omega
    have hno_tr : ∀ d, 0 < d → d < cd →
        ¬ Rendition.IsTransitionPos hR hG.1 ⟨(a.1 + d) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ := by
      intro d hd hlt htr
      have hnd := Rendition.isTransitionPos_isNode hR hG.1 htr
      have hnb := no_node_between_consecutive_pos hG.1.1 idx hidx hps_ge2
      have hb_cast : ps[(idx + 1) % ps.length]'(Nat.mod_lt _ (by wr_omega)) = b := by
        simp only [b, hnxt_eq]
      exact hnb d hd (by simpa only [a, hb_cast, cd, ps] using hlt) hnd
    have hsame := Rendition.same_cell_between_transitions hR hG.1 a.1 cd hno_tr
    have hb_cell : C.verts[b.1]'b.2 ∈ R.cells[i].verts := by
      have hprev := hsame (cd - 1) (by wr_omega)
      have hm := (Rendition.cycleCellAt_ends_mem hR hG.1 (a.1 + (cd - 1))).2
      have hmod : (a.1 + (cd - 1) + 1) % C.verts.length = b.1 := by
        have hsum : a.1 + (cd - 1) + 1 = a.1 + cd := by wr_omega
        rw [hsum]
        dsimp only [cd]; split_ifs with hab
        · rw [show a.1 + (b.1 - a.1) = b.1 by wr_omega, Nat.mod_eq_of_lt b.2]
        · rw [show a.1 + (b.1 + C.verts.length - a.1) = b.1 + C.verts.length by have := a.2; wr_omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
      simpa only [hprev, hmod] using hm
    have ha_port : C.verts[a.1]'a.2 ∈ R.cells[i].ports :=
      hR.node_in_cell_is_port (List.getElem_mem i.2) ha_cell ha_node
    have hb_port : C.verts[b.1]'b.2 ∈ R.cells[i].ports :=
      hR.node_in_cell_is_port (List.getElem_mem i.2) hb_cell hb_node
    have ha_e : a.1 < C.edges.length := by have := hG.1.2.1; have := a.2; wr_omega
    have hea_mem : C.edges[a.1]'ha_e ∈ R.cells[i].edges := by
      have hm := Rendition.cellOfEdge_mem hR (hG.1.edge_lt ⟨a.1, ha_e⟩)
      have hce : Rendition.cellOfEdge hR (hG.1.edge_lt ⟨a.1, ha_e⟩) = i :=
        (Rendition.cycleCellAt_eq_of_lt hR hG.1 a.2).symm
      simp only [hce] at hm; exact hm
    have hci_eq : eToC.getD (C.edges.getD a.1 0) 0 = i.1 := by
      rw [List.getD_eq_getElem C.edges 0 ha_e]
      exact heToC i _ hea_mem
    have hps_a : (ps.map Fin.val).getD idx 0 = a.1 := by
      rw [List.getD_eq_getElem _ _ (by simp [hidx])]; simp [a]
    have hps_b : (ps.map Fin.val).getD (if idx + 1 < (ps.map Fin.val).length then idx + 1 else 0) 0 = b.1 := by
      have hidx_b : (if idx + 1 < (ps.map Fin.val).length then idx + 1 else 0) = nxtIdx := by
        simp [nxtIdx]
      rw [hidx_b, List.getD_eq_getElem _ _ (by simp [hnxt_lt])]; simp [b]
    have hva : C.verts.getD a.1 0 = C.verts[a.1]'a.2 := List.getD_eq_getElem _ _ a.2
    have hvb : C.verts.getD b.1 0 = C.verts[b.1]'b.2 := List.getD_eq_getElem _ _ b.2
    simp only [traceGroundedList, List.getElem_map, List.getElem_range, TracedMap.fullTrace,
      List.getElem_ofFn]
    rw [hps_a, hps_b, hci_eq, hva, hvb]
    have hb_get : ps[(idx + 1) % ps.length]'(Nat.mod_lt _ (by wr_omega)) = b := by
      simp only [b, hnxt_eq]
    have hch := hchord i hi_ne (C.verts[a.1]'a.2) (C.verts[b.1]'b.2) ha_port hb_port hv_ne
    simpa only [ps, a, hb_get, i, Fin.getElem_fin] using hch.symm

/-! ## 2. `collectNodePositions`: Scan `C.verts` Against `isNode` -/

@[expose] public section

/-- Scan `cV[0 .. len - 1]` and append every position `t` with `isNode[cV[t]] ≠ 0` into `posBuf`,
returning the number of collected node positions. -/
wram_def collectNodePositions (cV, len, isNode, posBuf) {
  cnt := 0
  for t in 0 .. len {
    v := mem[cV + t]
    flg := mem[isNode + v]
    if flg == 0 {
      tmp := 0
    } else {
      mem[posBuf + cnt] := t
      cnt := cnt + 1
    }
  }
  return cnt
}

/-- Specification of `collectNodePositions`. -/
def collectNodePositionsSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (cV, isNode) args =>
    ⨆ (pCV : ℕ) (pIsN : ℕ) (pPos : ℕ),
      ⌜args = [pCV, cV.length, pIsN, pPos] ∧
        (∀ v ∈ cV, v < isNode.length) ∧
        pCV + cV.length < 2 ^ w ∧
        pIsN + isNode.length < 2 ^ w ∧
        pPos + cV.length < 2 ^ w⌝ *
      Assn.list pCV cV * Assn.list pIsN isNode * Assn.free pPos cV.length
  post := fun (cV, isNode) args ret =>
    let ps := nodePositionsNat isNode cV cV.length
    ⨆ (pCV : ℕ) (pIsN : ℕ) (pPos : ℕ),
      ⌜args = [pCV, cV.length, pIsN, pPos] ∧ ret = ps.length⌝ *
      Assn.list pCV cV * Assn.list pIsN isNode *
      Assn.list pPos ps * Assn.free (pPos + ps.length) (cV.length - ps.length)

def collectNodePositionsCost (len : ℕ) : ℕ := 65 * len + 30

end

public theorem collectNodePositions_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some collectNodePositions) :
    Meets w p f ((collectNodePositionsSpec w).withCost fun x _ => collectNodePositionsCost x.1.length) := by
  sep_enter ⟨cV, isNode⟩ with hvlt hpCV hpIsN hpPos
  dsimp only [collectNodePositionsCost]
  let D := List.replicate cV.length 0
  have hDlen : D.length = cV.length := List.length_replicate
  have hinit : Assn.free pPos cV.length =
      Assn.list pPos (nodePositionsNat isNode cV 0 ++ D.drop (nodePositionsNat isNode cV 0).length) := by
    simp [Assn.free, nodePositionsNat, D]
  sep_apply hinit
  sep_step -- cnt := 0
  sep_for (fun t (st : ℕ × ℕ × ℕ) =>
    ⟨[pCV, cV.length, pIsN, pPos, (nodePositionsNat isNode cV t).length, t, st.1, st.2.1, st.2.2],
     t ≤ cV.length,
     45 * (cV.length - t) + 12,
     [Assn.list pCV cV, Assn.list pIsN isNode,
      Assn.list pPos (nodePositionsNat isNode cV t ++ D.drop (nodePositionsNat isNode cV t).length)]⟩) with st
  · have ht : t < cV.length := by wr_omega
    have hps_le : (nodePositionsNat isNode cV t).length ≤ t := nodePositionsNat_length_le isNode cV t
    have hcur_l : (nodePositionsNat isNode cV t ++ D.drop (nodePositionsNat isNode cV t).length).length =
        cV.length := by simp [hDlen]; wr_omega
    have hvt_lt : cV[t]'ht < isNode.length := hvlt _ (List.getElem_mem ht)
    have hvt_getD : cV.getD t 0 = cV[t]'ht := List.getD_eq_getElem _ _ ht
    have hflg_getD : isNode.getD (cV.getD t 0) 0 = isNode[cV[t]'ht]'hvt_lt := by
      rw [hvt_getD, List.getD_eq_getElem _ _ hvt_lt]
    sep_step; try subst v
    sep_step; try subst flg
    sep_step -- if flg == 0
    · have hsucc : nodePositionsNat isNode cV (t + 1) = nodePositionsNat isNode cV t := by
        rw [nodePositionsNat_succ, ite_eq_left (by rw [hflg_getD]; exact hcond)]
      rw [hsucc]
      sep_step -- tmp := 0
    · have hne : isNode.getD (cV.getD t 0) 0 ≠ 0 := by rw [hflg_getD]; exact hcond
      have hsucc : nodePositionsNat isNode cV (t + 1) = nodePositionsNat isNode cV t ++ [t] := by
        rw [nodePositionsNat_succ, ite_eq_right hne]
      have hset : (nodePositionsNat isNode cV t ++ D.drop (nodePositionsNat isNode cV t).length).set
          (nodePositionsNat isNode cV t).length t =
          nodePositionsNat isNode cV (t + 1) ++ D.drop (nodePositionsNat isNode cV (t + 1)).length := by
        have h1 := list_set_pref_at' (D := D) (pref := nodePositionsNat isNode cV t)
          (v := t) rfl (by rw [hDlen]; wr_omega)
        rw [h1, hsucc]; simp
      have hlen1 : (nodePositionsNat isNode cV (t + 1)).length = (nodePositionsNat isNode cV t).length + 1 := by
        rw [hsucc]; simp
      sep_step; rw [hset]
      sep_step -- cnt := cnt + 1
  · have hps_le := nodePositionsNat_length_le isNode cV cV.length
    have hsp : Assn.list pPos (nodePositionsNat isNode cV cV.length ++
        D.drop (nodePositionsNat isNode cV cV.length).length) =
        Assn.list pPos (nodePositionsNat isNode cV cV.length) *
        Assn.free (pPos + (nodePositionsNat isNode cV cV.length).length)
          (cV.length - (nodePositionsNat isNode cV cV.length).length) := by
      rw [Assn.list_append, List.drop_replicate]; rfl
    sep_apply hsp
    sep_step -- return cnt

/-! ## 3. `lookupChord`: `O(1)` Directed Chord Lookup Matching `diskRefineChord` -/

@[expose] public section

/-- `O(1)` lookup of the directed chord flag from terminal `a` to terminal `b` in cell `cellIdx`,
matching `diskRefineChord M_fin cells base cellIdx a b` verbatim. -/
wram_def lookupChord (cPOff, cFace, cBase, labPtr, cellIdx, a, b) {
  p0 := mem[cPOff + cellIdx]
  p1 := mem[cPOff + cellIdx + 1]
  kp := p1 - p0
  f0 := mem[cBase + cellIdx]
  if kp == 2 {
    l0 := mem[labPtr + f0]
    if l0 == a { return f0 } else { res := f0 + 1; return res }
  } else {
    if kp == 3 {
      u0 := mem[labPtr + f0 + 2]
      u1 := mem[labPtr + f0 + 6]
      if a == u0 {
        if b == u1 { res := f0 + 2; return res } else { res := f0 + 11; return res }
      } else {
        if a == u1 {
          u2 := mem[labPtr + f0 + 10]
          if b == u2 { res := f0 + 6; return res } else { res := f0 + 3; return res }
        } else {
          if b == u0 { res := f0 + 10; return res } else { res := f0 + 7; return res }
        }
      }
    } else {
      fc := mem[cFace + cellIdx]
      return fc
    }
  }
}

/-- Specification of `lookupChord`. -/
def lookupChordSpec (w : ℕ) : Spec (NodeMap × List Cell × (ℕ → ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (M_fin, cells, base, ci, a, b) args =>
    let nC := cells.length
    let fP := fun k => (cells.getD k emptyCell).ports
    ⨆ (pPO : ℕ) (pF : ℕ) (pBase : ℕ) (pLab : ℕ),
      ⌜args = [pPO, pF, pBase, pLab, ci, a, b] ∧
        ci < nC ∧
        ((cells[ci]?.map (fun c => c.ports.length)).getD 0 = 2 → base ci + 4 ≤ M_fin.F) ∧
        ((cells[ci]?.map (fun c => c.ports.length)).getD 0 = 3 → base ci + 12 ≤ M_fin.F) ∧
        a < 2 ^ w ∧ b < 2 ^ w ∧
        pPO + nC + 1 < 2 ^ w ∧ pF + nC < 2 ^ w ∧
        pBase + nC < 2 ^ w ∧ pLab + M_fin.F < 2 ^ w⌝ *
      Assn.list pPO (offsets nC fP) *
      Assn.list pF (cells.map Cell.face) *
      Assn.list pBase ((List.range nC).map base) *
      Assn.list pLab (nodeMapLabTable M_fin)
  post := fun (M_fin, cells, base, ci, a, b) args ret =>
    let nC := cells.length
    let fP := fun k => (cells.getD k emptyCell).ports
    ⨆ (pPO : ℕ) (pF : ℕ) (pBase : ℕ) (pLab : ℕ),
      ⌜args = [pPO, pF, pBase, pLab, ci, a, b] ∧
        ret = diskRefineChord M_fin cells base ci a b⌝ *
      Assn.list pPO (offsets nC fP) *
      Assn.list pF (cells.map Cell.face) *
      Assn.list pBase ((List.range nC).map base) *
      Assn.list pLab (nodeMapLabTable M_fin)

def lookupChordCost : ℕ := 100

end

public theorem lookupChord_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 16 < 2 ^ w)
    (hp : p.procs[f]? = some lookupChord) :
    Meets w p f ((lookupChordSpec w).withCost fun _ _ => lookupChordCost) := by
  sep_enter ⟨M_fin, cells, base, ci, a, b⟩ with hci h2b h3b haw hbw hpPO hpF hpBase hpLab
  dsimp only [lookupChordCost]
  let fP : ℕ → List ℕ := fun k => (cells.getD k emptyCell).ports
  have hPO_len : (offsets cells.length fun k => (cells.getD k emptyCell).ports).length =
      cells.length + 1 := by simp [offsets]
  have hPO_i : (offsets cells.length fun k => (cells.getD k emptyCell).ports)[ci]'(by simp [offsets]; wr_omega) =
      start fP ci := by simp [offsets, fP]
  have hPO_i1 : (offsets cells.length fun k => (cells.getD k emptyCell).ports)[ci + 1]'(by simp [offsets]; wr_omega) =
      start fP (ci + 1) := by simp [offsets, fP]
  have hkp_eq : start fP (ci + 1) - start fP ci = (cells[ci]'hci).ports.length := by
    rw [start_succ, Nat.add_sub_cancel_left]
    dsimp only [fP]; rw [List.getD_eq_getElem _ _ hci]
  have hBase_g : ((List.range cells.length).map base)[ci]'(by simp [hci]) = base ci := by simp
  have hF_g : (cells.map Cell.face)[ci]'(by simp [hci]) = (cells[ci]'hci).face := by simp
  have hLab_len : (nodeMapLabTable M_fin).length = M_fin.F := nodeMapLabTable_length M_fin
  have hc_opt : (cells[ci]?.map (fun c => c.ports.length)).getD 0 = (cells[ci]'hci).ports.length := by
    simp [hci]
  rw [hc_opt] at h2b h3b
  sep_step; subst p0; rw [hPO_i]
  sep_step; subst p1; rw [hPO_i1]
  sep_step; subst kp; rw [hkp_eq]
  sep_step; subst f0; rw [hBase_g]
  sep_step -- if kp == 2
  · have hkp2 : (cells[ci]'hci).ports.length = 2 := hcond; clear hcond
    have hf0_lt : base ci + 4 ≤ M_fin.F := h2b hkp2
    have hl0_g : (nodeMapLabTable M_fin)[base ci]'(by rw [hLab_len]; wr_omega) =
        (nodeMapLabTable M_fin).getD (base ci) 0 := (List.getD_eq_getElem _ _ (by rw [hLab_len]; wr_omega)).symm
    sep_step; subst l0; rw [hl0_g]
    sep_step -- if l0 == a
    · sep_step; unfold diskRefineChord; rw [dite_eq_left hci]; dsimp only; rw [ite_eq_left hkp2, ite_eq_left hcond]
    · sep_step; try subst res
      sep_step; unfold diskRefineChord; rw [dite_eq_left hci]; dsimp only; rw [ite_eq_left hkp2, ite_eq_right hcond]
  · have hkp2 : (cells[ci]'hci).ports.length ≠ 2 := hcond; clear hcond
    sep_step -- if kp == 3
    · have hkp3 : (cells[ci]'hci).ports.length = 3 := hcond; clear hcond
      have hf0_lt : base ci + 12 ≤ M_fin.F := h3b hkp3
      have hu0_g : (nodeMapLabTable M_fin)[base ci + 2]'(by rw [hLab_len]; wr_omega) =
          (nodeMapLabTable M_fin).getD (base ci + 2) 0 :=
        (List.getD_eq_getElem _ _ (by rw [hLab_len]; wr_omega)).symm
      have hu1_g : (nodeMapLabTable M_fin)[base ci + 6]'(by rw [hLab_len]; wr_omega) =
          (nodeMapLabTable M_fin).getD (base ci + 6) 0 :=
        (List.getD_eq_getElem _ _ (by rw [hLab_len]; wr_omega)).symm
      have hu2_g : (nodeMapLabTable M_fin)[base ci + 10]'(by rw [hLab_len]; wr_omega) =
          (nodeMapLabTable M_fin).getD (base ci + 10) 0 :=
        (List.getD_eq_getElem _ _ (by rw [hLab_len]; wr_omega)).symm
      sep_step; subst u0; rw [hu0_g]
      sep_step; subst u1; rw [hu1_g]
      sep_step -- if a == u0
      · have ha0 : a = (nodeMapLabTable M_fin).getD (base ci + 2) 0 := hcond; clear hcond
        sep_step -- if b == u1
        · sep_step; try subst res
          sep_step; unfold diskRefineChord; rw [dite_eq_left hci]; dsimp only
          rw [ite_eq_right hkp2, ite_eq_left hkp3, ite_eq_left ha0, ite_eq_left hcond]
        · sep_step; try subst res
          sep_step; unfold diskRefineChord; rw [dite_eq_left hci]; dsimp only
          rw [ite_eq_right hkp2, ite_eq_left hkp3, ite_eq_left ha0, ite_eq_right hcond]
      · have ha0 : a ≠ (nodeMapLabTable M_fin).getD (base ci + 2) 0 := hcond; clear hcond
        sep_step -- if a == u1
        · have ha1 : a = (nodeMapLabTable M_fin).getD (base ci + 6) 0 := hcond; clear hcond
          sep_step; subst u2; rw [hu2_g]
          sep_step -- if b == u2
          · sep_step; try subst res
            sep_step; unfold diskRefineChord; rw [dite_eq_left hci]; dsimp only
            rw [ite_eq_right hkp2, ite_eq_left hkp3, ite_eq_right ha0, ite_eq_left ha1, ite_eq_left hcond]
          · sep_step; try subst res
            sep_step; unfold diskRefineChord; rw [dite_eq_left hci]; dsimp only
            rw [ite_eq_right hkp2, ite_eq_left hkp3, ite_eq_right ha0, ite_eq_left ha1, ite_eq_right hcond]
        · have ha1 : a ≠ (nodeMapLabTable M_fin).getD (base ci + 6) 0 := hcond; clear hcond
          sep_step -- if b == u0
          · sep_step; try subst res
            sep_step; unfold diskRefineChord; rw [dite_eq_left hci]; dsimp only
            rw [ite_eq_right hkp2, ite_eq_left hkp3, ite_eq_right ha0, ite_eq_right ha1, ite_eq_left hcond]
          · sep_step; try subst res
            sep_step; unfold diskRefineChord; rw [dite_eq_left hci]; dsimp only
            rw [ite_eq_right hkp2, ite_eq_left hkp3, ite_eq_right ha0, ite_eq_right ha1, ite_eq_right hcond]
    · have hkp3 : (cells[ci]'hci).ports.length ≠ 3 := hcond; clear hcond
      sep_step; subst fc; rw [hF_g]
      sep_step; unfold diskRefineChord; rw [dite_eq_left hci]; dsimp only
      rw [ite_eq_right hkp2, ite_eq_right hkp3]

/-! ## 4. `traceGroundedStep` & `traceGroundedCycle` -/

@[expose] public section

/-- Trace segment `idx` from `posBuf[idx]` to `posBuf[(idx + 1) % pLen]` and write the resulting
chord flag into `outGamma[idx]`. -/
wram_def traceGroundedStep (lookupP : ℕ)
    (cV, cE, eToC, cPOff, cFace, cBase, labPtr, posBuf, pLen, idx, outGamma) {
  a := mem[posBuf + idx]
  nxt := idx + 1
  if nxt == pLen {
    nxt := 0
  }
  b := mem[posBuf + nxt]
  va := mem[cV + a]
  vb := mem[cV + b]
  ea := mem[cE + a]
  ci := mem[eToC + ea]
  ch := lookupP(cPOff, cFace, cBase, labPtr, ci, va, vb)
  mem[outGamma + idx] := ch
  return 0
}

/-- Bundled state for `traceGroundedStep`. -/
structure TraceStepState where
  M_fin : NodeMap
  cells : List Cell
  base : ℕ → ℕ
  eToC : List ℕ
  cV : List ℕ
  cE : List ℕ
  ps : List ℕ
  idx : ℕ

/-- Specification of `traceGroundedStep`. -/
def traceGroundedStepSpec (w : ℕ) : Spec TraceStepState where
  pre := fun s args =>
    let nC := s.cells.length
    let fP := fun k => (s.cells.getD k emptyCell).ports
    ⨆ (pCV : ℕ) (pCE : ℕ) (pEC : ℕ) (pPO : ℕ) (pF : ℕ) (pBase : ℕ) (pLab : ℕ)
      (pPos : ℕ) (pOut : ℕ),
      ⌜args = [pCV, pCE, pEC, pPO, pF, pBase, pLab, pPos, s.ps.length, s.idx, pOut] ∧
        s.idx < s.ps.length ∧
        (∀ x ∈ s.ps, x < s.cV.length ∧ x < s.cE.length) ∧
        (∀ e ∈ s.cE, e < s.eToC.length) ∧
        (∀ e ∈ s.cE, s.eToC.getD e 0 < nC) ∧
        (∀ e ∈ s.cE,
          let i := s.eToC.getD e 0
          ((s.cells[i]?.map (fun c => c.ports.length)).getD 0 = 2 → s.base i + 4 ≤ s.M_fin.F) ∧
          ((s.cells[i]?.map (fun c => c.ports.length)).getD 0 = 3 → s.base i + 12 ≤ s.M_fin.F)) ∧
        (∀ v ∈ s.cV, v < 2 ^ w) ∧
        pCV + s.cV.length < 2 ^ w ∧ pCE + s.cE.length < 2 ^ w ∧
        pEC + s.eToC.length < 2 ^ w ∧ pPO + nC + 1 < 2 ^ w ∧
        pF + nC < 2 ^ w ∧ pBase + nC < 2 ^ w ∧ pLab + s.M_fin.F < 2 ^ w ∧
        pPos + s.ps.length < 2 ^ w ∧ pOut + s.ps.length < 2 ^ w⌝ *
      Assn.list pCV s.cV * Assn.list pCE s.cE * Assn.list pEC s.eToC *
      Assn.list pPO (offsets nC fP) * Assn.list pF (s.cells.map Cell.face) *
      Assn.list pBase ((List.range nC).map s.base) * Assn.list pLab (nodeMapLabTable s.M_fin) *
      Assn.list pPos s.ps *
      Assn.list pOut (traceGroundedPref s.M_fin s.cells s.base s.eToC s.cV s.cE s.ps s.idx ++
        (List.replicate s.ps.length 0).drop s.idx)
  post := fun s args ret =>
    let nC := s.cells.length
    let fP := fun k => (s.cells.getD k emptyCell).ports
    ⨆ (pCV : ℕ) (pCE : ℕ) (pEC : ℕ) (pPO : ℕ) (pF : ℕ) (pBase : ℕ) (pLab : ℕ)
      (pPos : ℕ) (pOut : ℕ),
      ⌜args = [pCV, pCE, pEC, pPO, pF, pBase, pLab, pPos, s.ps.length, s.idx, pOut] ∧ ret = 0⌝ *
      Assn.list pCV s.cV * Assn.list pCE s.cE * Assn.list pEC s.eToC *
      Assn.list pPO (offsets nC fP) * Assn.list pF (s.cells.map Cell.face) *
      Assn.list pBase ((List.range nC).map s.base) * Assn.list pLab (nodeMapLabTable s.M_fin) *
      Assn.list pPos s.ps *
      Assn.list pOut (traceGroundedPref s.M_fin s.cells s.base s.eToC s.cV s.cE s.ps (s.idx + 1) ++
        (List.replicate s.ps.length 0).drop (s.idx + 1))

def traceGroundedStepCost : ℕ := lookupChordCost + 80

end

public theorem traceGroundedStep_meets {w : ℕ} {p : Program} {f lookupP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (traceGroundedStep lookupP))
    (hLook : Meets w p lookupP ((lookupChordSpec w).withCost fun _ _ => lookupChordCost)) :
    Meets w p f ((traceGroundedStepSpec w).withCost fun _ _ => traceGroundedStepCost) := by
  sep_enter s with hidx hps_lt hce_lt hec_lt hbase_ok hcv_w hpCV hpCE hpEC hpPO hpF hpBase hpLab hpPos hpOut
  rcases s with ⟨M_fin, cells, base, eToC, cV, cE, ps, idx⟩
  dsimp only [traceGroundedStepCost] at *
  have ha_mem : ps[idx]'hidx ∈ ps := List.getElem_mem hidx
  have ha_v : ps[idx]'hidx < cV.length := (hps_lt _ ha_mem).1
  have ha_e : ps[idx]'hidx < cE.length := (hps_lt _ ha_mem).2
  let a0 := ps[idx]'hidx
  let nxtIdx := if idx + 1 < ps.length then idx + 1 else 0
  have hnxt_lt : nxtIdx < ps.length := by dsimp only [nxtIdx]; split_ifs <;> wr_omega
  have hb_mem : ps[nxtIdx]'hnxt_lt ∈ ps := List.getElem_mem hnxt_lt
  have hb_v : ps[nxtIdx]'hnxt_lt < cV.length := (hps_lt _ hb_mem).1
  let b0 := ps[nxtIdx]'hnxt_lt
  have hea_lt : cE[a0]'ha_e < eToC.length := hce_lt _ (List.getElem_mem ha_e)
  have hci_lt : eToC[cE[a0]'ha_e]'hea_lt < cells.length := by
    rw [← List.getD_eq_getElem _ _ hea_lt]; exact hec_lt _ (List.getElem_mem ha_e)
  let ci0 := eToC[cE[a0]'ha_e]'hea_lt
  have hci_eq : eToC.getD (cE[a0]'ha_e) 0 = ci0 := List.getD_eq_getElem _ _ hea_lt
  have h2b := (hbase_ok _ (List.getElem_mem ha_e)).1; rw [hci_eq] at h2b
  have h3b := (hbase_ok _ (List.getElem_mem ha_e)).2; rw [hci_eq] at h3b
  have hva_w : cV[a0]'ha_v < 2 ^ w := hcv_w _ (List.getElem_mem ha_v)
  have hvb_w : cV[b0]'hb_v < 2 ^ w := hcv_w _ (List.getElem_mem hb_v)
  have hout_l : (traceGroundedPref M_fin cells base eToC cV cE ps idx ++
      (List.replicate ps.length 0).drop idx).length = ps.length := by
    simp [traceGroundedPref_length]; wr_omega
  have hsetOut : (traceGroundedPref M_fin cells base eToC cV cE ps idx ++
      (List.replicate ps.length 0).drop idx).set idx
      (diskRefineChord M_fin cells base ci0 (cV[a0]'ha_v) (cV[b0]'hb_v)) =
      traceGroundedPref M_fin cells base eToC cV cE ps (idx + 1) ++
      (List.replicate ps.length 0).drop (idx + 1) := by
    have h1 := list_set_pref_at' (D := List.replicate ps.length 0)
      (pref := traceGroundedPref M_fin cells base eToC cV cE ps idx) (i := idx)
      (v := diskRefineChord M_fin cells base ci0 (cV[a0]'ha_v) (cV[b0]'hb_v))
      (traceGroundedPref_length M_fin cells base eToC cV cE ps idx) (by simp; wr_omega)
    rw [h1]; congr 1
    simp only [traceGroundedPref, List.range_succ, List.map_append, List.map_singleton]
    congr 1; congr 1
    have hpa : ps.getD idx 0 = a0 := List.getD_eq_getElem _ _ hidx
    have hpb : ps.getD (if idx + 1 < ps.length then idx + 1 else 0) 0 = b0 :=
      List.getD_eq_getElem _ _ hnxt_lt
    have hea : cE.getD a0 0 = cE[a0]'ha_e := List.getD_eq_getElem _ _ ha_e
    have hci_g : eToC.getD (cE[a0]'ha_e) 0 = ci0 := List.getD_eq_getElem _ _ hea_lt
    have hva_g : cV.getD a0 0 = cV[a0]'ha_v := List.getD_eq_getElem _ _ ha_v
    have hvb_g : cV.getD b0 0 = cV[b0]'hb_v := List.getD_eq_getElem _ _ hb_v
    rw [hpa, hpb, hea, hci_g, hva_g, hvb_g]
  sep_step
  sep_step
  sep_step -- if nxt == pLen
  · have hnxt0 : nxtIdx = 0 := by dsimp only [nxtIdx]; rw [ite_eq_right (by wr_omega)]
    have hb0 : ps[0]'(by wr_omega) = b0 := by simp only [b0, hnxt0]
    sep_step -- nxt := 0
    sep_step; rw [hb0]; sep_step; try subst va; sep_step; sep_step; try subst ea; sep_step; try subst ci
    sep_step from (M_fin, cells, base, ci0, cV[a0]'ha_v, cV[b0]'hb_v); try subst ch
    sep_step; rw [hsetOut]; sep_step
  · have hnxt1 : nxtIdx = idx + 1 := by dsimp only [nxtIdx]; rw [ite_eq_left (by wr_omega)]
    have hb1 : ps[idx + 1]'(by wr_omega) = b0 := by simp only [b0, hnxt1]
    sep_step -- nop
    sep_step; (try subst b); rw [hb1]; sep_step; try subst va; sep_step; sep_step; try subst ea; sep_step; try subst ci
    sep_step from (M_fin, cells, base, ci0, cV[a0]'ha_v, cV[b0]'hb_v); try subst ch
    sep_step; rw [hsetOut]; sep_step

@[expose] public section

/-- Trace a grounded cycle `(cV, cE)` of length `len` into `outGamma`, returning `|Γ|`. -/
wram_def traceGroundedCycle (collectP stepP : ℕ)
    (cV, cE, len, isNode, eToC, cPOff, cFace, cBase, labPtr, posBuf, outGamma) {
  pLen := collectP(cV, len, isNode, posBuf)
  for idx in 0 .. pLen {
    tmp := stepP(cV, cE, eToC, cPOff, cFace, cBase, labPtr, posBuf, pLen, idx, outGamma)
    tmp := 0
  }
  return pLen
}

/-- Bundled input for `traceGroundedCycle`. -/
structure TraceCycleInput where
  M_fin : NodeMap
  cells : List Cell
  base : ℕ → ℕ
  isNode : List ℕ
  eToC : List ℕ
  cV : List ℕ
  cE : List ℕ

/-- Specification of `traceGroundedCycle`. -/
def traceGroundedCycleSpec (w : ℕ) : Spec TraceCycleInput where
  pre := fun s args =>
    let nC := s.cells.length
    let fP := fun k => (s.cells.getD k emptyCell).ports
    ⨆ (pCV : ℕ) (pCE : ℕ) (pIsN : ℕ) (pEC : ℕ) (pPO : ℕ) (pF : ℕ)
      (pBase : ℕ) (pLab : ℕ) (pPos : ℕ) (pOut : ℕ),
      ⌜args = [pCV, pCE, s.cV.length, pIsN, pEC, pPO, pF, pBase, pLab, pPos, pOut] ∧
        s.cV.length = s.cE.length ∧
        (∀ v ∈ s.cV, v < s.isNode.length) ∧
        (∀ e ∈ s.cE, e < s.eToC.length) ∧
        (∀ e ∈ s.cE, s.eToC.getD e 0 < nC) ∧
        (∀ e ∈ s.cE,
          let i := s.eToC.getD e 0
          ((s.cells[i]?.map (fun c => c.ports.length)).getD 0 = 2 → s.base i + 4 ≤ s.M_fin.F) ∧
          ((s.cells[i]?.map (fun c => c.ports.length)).getD 0 = 3 → s.base i + 12 ≤ s.M_fin.F)) ∧
        pCV + s.cV.length < 2 ^ w ∧ pCE + s.cE.length < 2 ^ w ∧
        pIsN + s.isNode.length < 2 ^ w ∧ pEC + s.eToC.length < 2 ^ w ∧
        pPO + nC + 1 < 2 ^ w ∧ pF + nC < 2 ^ w ∧
        pBase + nC < 2 ^ w ∧ pLab + s.M_fin.F < 2 ^ w ∧
        pPos + s.cV.length < 2 ^ w ∧ pOut + s.cV.length < 2 ^ w⌝ *
      Assn.list pCV s.cV * Assn.list pCE s.cE * Assn.list pIsN s.isNode *
      Assn.list pEC s.eToC * Assn.list pPO (offsets nC fP) *
      Assn.list pF (s.cells.map Cell.face) * Assn.list pBase ((List.range nC).map s.base) *
      Assn.list pLab (nodeMapLabTable s.M_fin) *
      Assn.free pPos s.cV.length * Assn.free pOut s.cV.length
  post := fun s args ret =>
    let nC := s.cells.length
    let fP := fun k => (s.cells.getD k emptyCell).ports
    let ps := nodePositionsNat s.isNode s.cV s.cV.length
    let gamma := traceGroundedList s.M_fin s.cells s.base s.eToC s.cV s.cE ps
    ⨆ (pCV : ℕ) (pCE : ℕ) (pIsN : ℕ) (pEC : ℕ) (pPO : ℕ) (pF : ℕ)
      (pBase : ℕ) (pLab : ℕ) (pPos : ℕ) (pOut : ℕ),
      ⌜args = [pCV, pCE, s.cV.length, pIsN, pEC, pPO, pF, pBase, pLab, pPos, pOut] ∧
        ret = ps.length⌝ *
      Assn.list pCV s.cV * Assn.list pCE s.cE * Assn.list pIsN s.isNode *
      Assn.list pEC s.eToC * Assn.list pPO (offsets nC fP) *
      Assn.list pF (s.cells.map Cell.face) * Assn.list pBase ((List.range nC).map s.base) *
      Assn.list pLab (nodeMapLabTable s.M_fin) *
      Assn.list pPos ps * Assn.free (pPos + ps.length) (s.cV.length - ps.length) *
      Assn.list pOut gamma * Assn.free (pOut + ps.length) (s.cV.length - ps.length)

def traceGroundedCycleCost (len : ℕ) : ℕ :=
  collectNodePositionsCost len + (traceGroundedStepCost + 45) * len + 45

end

public theorem traceGroundedCycle_meets {w : ℕ} {p : Program} {f collectP stepP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (traceGroundedCycle collectP stepP))
    (hCol : Meets w p collectP ((collectNodePositionsSpec w).withCost fun x _ => collectNodePositionsCost x.1.length))
    (hStep : Meets w p stepP ((traceGroundedStepSpec w).withCost fun _ _ => traceGroundedStepCost)) :
    Meets w p f ((traceGroundedCycleSpec w).withCost fun s _ => traceGroundedCycleCost s.cV.length) := by
  sep_enter s with hlenE hvlt hce_lt hec_lt hbase_ok hpCV hpCE hpIsN hpEC hpPO hpF hpBase hpLab hpPos hpOut
  rcases s with ⟨M_fin, cells, base, isNode, eToC, cV, cE⟩
  dsimp only [traceGroundedCycleCost] at *
  let ps := nodePositionsNat isNode cV cV.length
  have hps_le : ps.length ≤ cV.length := nodePositionsNat_length_le isNode cV cV.length
  have hps_mem : ∀ x ∈ ps, x < cV.length ∧ x < cE.length := by
    intro x hx
    have hlt : x < cV.length := by
      have hm := List.mem_of_mem_filter hx
      exact List.mem_range.mp hm
    exact ⟨hlt, by wr_omega⟩
  have hcv_w : ∀ v ∈ cV, v < 2 ^ w := fun v hv => by have := hvlt v hv; wr_omega
  sep_step from (cV, isNode)
  try subst pLen
  have hsplitOut : Assn.free pOut cV.length =
      Assn.list pOut (traceGroundedPref M_fin cells base eToC cV cE ps 0 ++
        (List.replicate ps.length 0).drop 0) *
      Assn.free (pOut + ps.length) (cV.length - ps.length) := by
    have h1 := Assn.free_add' pOut ps.length (cV.length - ps.length)
    rw [show ps.length + (cV.length - ps.length) = cV.length by wr_omega] at h1
    rw [h1]; simp [Assn.free, traceGroundedPref]
  sep_apply hsplitOut
  sep_for (fun idx =>
    ⟨[pCV, pCE, cV.length, pIsN, pEC, pPO, pF, pBase, pLab, pPos, pOut, ps.length, idx, 0],
     idx ≤ ps.length,
     (traceGroundedStepCost + 25) * (ps.length - idx) + 12,
     [Assn.list pCV cV, Assn.list pCE cE, Assn.list pIsN isNode, Assn.list pEC eToC,
      Assn.list pPO (offsets cells.length fun k => (cells.getD k emptyCell).ports),
      Assn.list pF (cells.map Cell.face), Assn.list pBase ((List.range cells.length).map base),
      Assn.list pLab (nodeMapLabTable M_fin),
      Assn.list pPos ps, Assn.free (pPos + ps.length) (cV.length - ps.length),
      Assn.list pOut (traceGroundedPref M_fin cells base eToC cV cE ps idx ++
        (List.replicate ps.length 0).drop idx),
      Assn.free (pOut + ps.length) (cV.length - ps.length)]⟩)
  · have hidx : idx < ps.length := by wr_omega
    sep_step from (⟨M_fin, cells, base, eToC, cV, cE, ps, idx⟩ : TraceStepState)
    sep_step -- tmp := 0
    dsimp only [traceGroundedStepCost, lookupChordCost]; clear * - hidx; wr_omega
  · have hout_fin : traceGroundedPref M_fin cells base eToC cV cE ps ps.length ++
        (List.replicate ps.length 0).drop ps.length =
        traceGroundedList M_fin cells base eToC cV cE ps := by
      simp [traceGroundedPref_full]
    rw [hout_fin]
    sep_step -- return pLen
  · have : (traceGroundedStepCost + 34) * ps.length ≤ (traceGroundedStepCost + 45) * cV.length :=
      Nat.mul_le_mul (by wr_omega) hps_le
    dsimp only [traceGroundedStepCost, lookupChordCost, collectNodePositionsCost] at *
    have hps_len : (nodePositionsNat isNode cV cV.length).length = ps.length := rfl
    rw [hps_len]; clear * - hps_le; wr_omega

end MinorDecomp.Wall
