module

public import MinorDecomp.Dyn.WramRefineGraftComp1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2b-1 of Refinement Grafting: Component Node Lists & Sorted Row Ops (`WramRefineGraftComp2a`)

Provides the building blocks for bottom-up component-tree construction:
* `refGraftCollectCompNodesBag` / `refGraftCollectCompNodes`: scans `expOrd` top-down and pushes
  each unique `(cid, t)` onto the singly-linked list `compHead[cid]` (with count `compCount[cid]`),
  yielding `compNodes_F(C)` in exact bottom-up order with `homeBag C` last (`O(nExp · (B + 1) + numComps + 1)`).
* `refGraftMergeIntoRow`: inserts every element of `src[0..srcLen)` into sorted zero-padded `dst`
  (`O(srcLen · (B + 1) + 1)`).
* `refGraftInterIntoRow`: inserts elements of `bagRow[0..bLen)` present in `ifaceRow[0..iLen)` into
  sorted zero-padded `dst` (`O(bLen · (B + 1) + 1)`).
* `refGraftFilterCompIntoRow`: inserts elements `v` of `bagRow[0..bLen)` with `inX[v] = 0` and
  `compId[mapV[v] - 1] = cid` into sorted zero-padded `dst` (`O(bLen · (B + 1) + 1)`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Zero-Padding Preservation for `refGraftInsertSortedModel` -/

section ZeroPadLemmas

lemma refGraftInsertUniqueModel_drop (row : List ℕ) (len val : ℕ) (hlen : len < row.length) :
    (refGraftInsertUniqueModel row len val).drop (len + 1) = row.drop (len + 1) := by
  unfold refGraftInsertUniqueModel
  wr_set pos := refGraftInsertUniquePos row len val
  have hpos : pos ≤ len := refGraftInsertUniquePos_le row len val
  have hlen1 : (row.take pos ++ [val] ++ (row.drop pos).take (len - pos)).length = len + 1 := by
    simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]; wr_omega
  rw [List.drop_append_of_le_length (by wr_omega), List.drop_eq_nil_of_le (by wr_omega), List.nil_append]

lemma refGraftInsertSortedModel_zeroPad (len val B : ℕ) (row : List ℕ)
    (hB : row.length = B) (_hlen : len ≤ B)
    (hcap : val ∈ row.take len ∨ len < B)
    (hpad : row.drop len = List.replicate (B - len) 0) :
    let r := refGraftInsertSortedModel len val row
    r.2.drop r.1 = List.replicate (B - r.1) 0 := by
  unfold refGraftInsertSortedModel
  by_cases hm : val ∈ row.take len
  · rw [ite_eq_left_iff.mpr fun h => absurd hm h]; exact hpad
  · rw [ite_eq_right_iff.mpr fun h => absurd h hm]
    have hlt : len < row.length := by have := hcap.resolve_left hm; wr_omega
    dsimp only
    rw [refGraftInsertUniqueModel_drop row len val hlt]
    have h1 : row.drop (len + 1) = (row.drop len).drop 1 := by rw [List.drop_drop, Nat.add_comm]
    rw [h1, hpad, List.drop_replicate, Nat.sub_sub]

private lemma refGraft_mem_take_mono {l : List ℕ} {a b x : ℕ} (hab : a ≤ b) (hx : x ∈ l.take a) :
    x ∈ l.take b := by
  have h : (l.take b).take a = l.take a := by rw [List.take_take, Nat.min_eq_left hab]
  rw [← h] at hx
  exact List.mem_of_mem_take hx

end ZeroPadLemmas

/-! ## Section 2: Collecting `compNodes_F(cid)` in Bottom-Up Linked Lists -/

section RefGraftCollectCompNodes

/-- Pure state of the linked-list component-node collector:
`(nCN, compHead, compCount, lastNode, cnNode, cnNext)`. -/
abbrev RefGraftCNState := ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

/-- Inner model: scans `j = 0 .. k - 1` of bag `t`, pushing `(cid, t)` once per distinct `cid`. -/
def refGraftCollectCNBagModel (t : ℕ) (bagRow inX mapV compId : List ℕ) :
    ℕ → RefGraftCNState → RefGraftCNState
  | 0, st => st
  | j + 1, st =>
    let r := refGraftCollectCNBagModel t bagRow inX mapV compId j st
    let v := bagRow.getD j 0
    if inX.getD v 0 = 0 then
      let cid := compId.getD (mapV.getD v 0 - 1) 0
      if r.2.2.2.1.getD cid 0 ≠ t then
        let e := r.1
        let oldH := r.2.1.getD cid 0
        let oldC := r.2.2.1.getD cid 0
        (e + 1, r.2.1.set cid e, r.2.2.1.set cid (oldC + 1),
         r.2.2.2.1.set cid t, r.2.2.2.2.1.set e t, r.2.2.2.2.2.set e oldH)
      else r
    else r

/-- Outer model: scans `expOrd[0..k)` top-down, accumulating bottom-up lists `compHead[cid]`. -/
def refGraftCollectCNLoop (B : ℕ) (expOrd bagLen bagFlat inX mapV compId : List ℕ) :
    ℕ → RefGraftCNState → RefGraftCNState
  | 0, st => st
  | i + 1, st =>
    let r := refGraftCollectCNLoop B expOrd bagLen bagFlat inX mapV compId i st
    let t := expOrd.getD i 0
    let bLen := bagLen.getD t 0
    refGraftCollectCNBagModel t (flatRow bagFlat B t) inX mapV compId bLen r

/-- Full Phase 2b-1 collector model starting from initialized arrays. -/
def refGraftCollectCNModel (nExp numComps cap B maxNodes : ℕ)
    (expOrd bagLen bagFlat inX mapV compId cnNode0 cnNext0 : List ℕ) : RefGraftCNState :=
  refGraftCollectCNLoop B expOrd bagLen bagFlat inX mapV compId nExp
    (0, List.replicate numComps maxNodes, List.replicate numComps 0,
     List.replicate numComps cap, cnNode0, cnNext0)

lemma refGraftCollectCNBagModel_props (t numComps maxNodes : ℕ)
    (bagRow inX mapV compId : List ℕ) (bLen : ℕ)
    (hvOk : ∀ j < bLen,
      let v := bagRow.getD j 0
      inX.getD v 0 = 0 → compId.getD (mapV.getD v 0 - 1) 0 < numComps)
    (st : RefGraftCNState)
    (hhL : st.2.1.length = numComps) (hcL : st.2.2.1.length = numComps)
    (hlL : st.2.2.2.1.length = numComps)
    (hnL : st.2.2.2.2.1.length = maxNodes) (hxL : st.2.2.2.2.2.length = maxNodes)
    (_hcap : st.1 + bLen ≤ maxNodes)
    (hsum : ∑ cid ∈ Finset.range numComps, st.2.2.1.getD cid 0 = st.1) :
    ∀ k ≤ bLen,
      let r := refGraftCollectCNBagModel t bagRow inX mapV compId k st
      st.1 ≤ r.1 ∧ r.1 ≤ st.1 + k ∧
      r.2.1.length = numComps ∧ r.2.2.1.length = numComps ∧ r.2.2.2.1.length = numComps ∧
      r.2.2.2.2.1.length = maxNodes ∧ r.2.2.2.2.2.length = maxNodes ∧
      ∑ cid ∈ Finset.range numComps, r.2.2.1.getD cid 0 = r.1 := by
  intro k hk
  induction k with
  | zero => exact ⟨le_rfl, le_rfl, hhL, hcL, hlL, hnL, hxL, hsum⟩
  | succ k ih =>
    rcases ih (by wr_omega) with ⟨hlo, hhi, h1, h2, h3, h4, h5, hsum'⟩
    simp only [refGraftCollectCNBagModel]
    wr_set r := refGraftCollectCNBagModel t bagRow inX mapV compId k st
    wr_set v := bagRow.getD k 0
    by_cases hv0 : inX.getD v 0 = 0
    · rw [ite_eq_left_iff.mpr fun h => absurd hv0 h]
      wr_set cid := compId.getD (mapV.getD v 0 - 1) 0
      have hcid : cid < numComps := hvOk k (by wr_omega) hv0
      by_cases hne : r.2.2.2.1.getD cid 0 ≠ t
      · rw [ite_eq_left_iff.mpr fun h => absurd hne h]
        refine ⟨by wr_omega, by wr_omega, by rw [List.length_set, h1], by rw [List.length_set, h2],
          by rw [List.length_set, h3], by rw [List.length_set, h4], by rw [List.length_set, h5], ?_⟩
        dsimp only
        have hmem : cid ∈ Finset.range numComps := Finset.mem_range.mpr hcid
        rw [← Finset.add_sum_erase _ _ hmem] at hsum' ⊢
        have hself : (r.2.2.1.set cid (r.2.2.1.getD cid 0 + 1)).getD cid 0 = r.2.2.1.getD cid 0 + 1 := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, h2]; exact hcid), List.getElem_set_self]
        have hother : ∑ x ∈ (Finset.range numComps).erase cid,
              (r.2.2.1.set cid (r.2.2.1.getD cid 0 + 1)).getD x 0 =
            ∑ x ∈ (Finset.range numComps).erase cid, r.2.2.1.getD x 0 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxc : x ≠ cid := (Finset.mem_erase.mp hx).1
          have hxN : x < numComps := Finset.mem_range.mp (Finset.mem_erase.mp hx).2
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, h2]; exact hxN),
            List.getElem_set_ne (Ne.symm hxc), ← List.getD_eq_getElem _ _ (by wr_omega)]
        rw [hself, hother]; wr_omega
      · rw [ite_eq_right_iff.mpr fun h => absurd h hne]
        exact ⟨hlo, by wr_omega, h1, h2, h3, h4, h5, hsum'⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h hv0]
      exact ⟨hlo, by wr_omega, h1, h2, h3, h4, h5, hsum'⟩

wram_def refGraftCollectCompNodesBag
    (t, bLen, nCN, pBagRow, pInX, pMapV, pCompId, pCompHead, pCompCount, pLastNode, pCnNode, pCnNext) {
  j := 0
  cnt := nCN
  while j < bLen {
    v := mem[pBagRow + j]
    xv := mem[pInX + v]
    if xv == 0 {
      uid := mem[pMapV + v] - 1
      cid := mem[pCompId + uid]
      ln := mem[pLastNode + cid]
      if ln == t {
        ln := ln
      } else {
        mem[pLastNode + cid] := t
        oldH := mem[pCompHead + cid]
        oldC := mem[pCompCount + cid]
        mem[pCnNode + cnt] := t
        mem[pCnNext + cnt] := oldH
        mem[pCompHead + cid] := cnt
        mem[pCompCount + cid] := oldC + 1
        cnt := cnt + 1
      }
    }
    j := j + 1
  }
  return cnt
}

structure RefGraftCollectCNBagIn where
  t : ℕ
  bLen : ℕ
  numComps : ℕ
  maxNodes : ℕ
  bagRow : List ℕ
  inX : List ℕ
  mapV : List ℕ
  compId : List ℕ
  st0 : RefGraftCNState

def refGraftCollectCNBagSpec (ws : ℕ) : Spec RefGraftCollectCNBagIn where
  pre := fun d args =>
    ⨆ (pBagRow : ℕ) (pInX : ℕ) (pMapV : ℕ) (pCompId : ℕ)
      (pCompHead : ℕ) (pCompCount : ℕ) (pLastNode : ℕ) (pCnNode : ℕ) (pCnNext : ℕ),
      ⌜args = [d.t, d.bLen, d.st0.1, pBagRow, pInX, pMapV, pCompId,
        pCompHead, pCompCount, pLastNode, pCnNode, pCnNext] ∧
        d.bLen ≤ d.bagRow.length ∧ d.mapV.length = d.inX.length ∧
        d.st0.2.1.length = d.numComps ∧ d.st0.2.2.1.length = d.numComps ∧
        d.st0.2.2.2.1.length = d.numComps ∧
        d.st0.2.2.2.2.1.length = d.maxNodes ∧ d.st0.2.2.2.2.2.length = d.maxNodes ∧
        d.st0.1 + d.bLen ≤ d.maxNodes ∧
        (∑ cid ∈ Finset.range d.numComps, d.st0.2.2.1.getD cid 0 = d.st0.1) ∧
        (∀ j < d.bLen,
          let v := d.bagRow.getD j 0
          v < d.inX.length ∧
          (d.inX.getD v 0 = 0 →
            1 ≤ d.mapV.getD v 0 ∧ d.mapV.getD v 0 - 1 < d.compId.length ∧
            d.compId.getD (d.mapV.getD v 0 - 1) 0 < d.numComps)) ∧
        d.maxNodes + d.numComps + d.bagRow.length + 64 < 2 ^ ws⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pInX d.inX * Assn.list pMapV d.mapV *
      Assn.list pCompId d.compId * Assn.list pCompHead d.st0.2.1 *
      Assn.list pCompCount d.st0.2.2.1 * Assn.list pLastNode d.st0.2.2.2.1 *
      Assn.list pCnNode d.st0.2.2.2.2.1 * Assn.list pCnNext d.st0.2.2.2.2.2
  post := fun d args outCnt =>
    ⨆ (pBagRow : ℕ) (pInX : ℕ) (pMapV : ℕ) (pCompId : ℕ)
      (pCompHead : ℕ) (pCompCount : ℕ) (pLastNode : ℕ) (pCnNode : ℕ) (pCnNext : ℕ),
      let r := refGraftCollectCNBagModel d.t d.bagRow d.inX d.mapV d.compId d.bLen d.st0
      ⌜args = [d.t, d.bLen, d.st0.1, pBagRow, pInX, pMapV, pCompId,
        pCompHead, pCompCount, pLastNode, pCnNode, pCnNext] ∧ outCnt = r.1⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pInX d.inX * Assn.list pMapV d.mapV *
      Assn.list pCompId d.compId * Assn.list pCompHead r.2.1 *
      Assn.list pCompCount r.2.2.1 * Assn.list pLastNode r.2.2.2.1 *
      Assn.list pCnNode r.2.2.2.2.1 * Assn.list pCnNext r.2.2.2.2.2

private irreducible_def RefGraftCollectCNBagInv (d : RefGraftCollectCNBagIn)
    (j : ℕ) (stCur : RefGraftCNState) : Prop :=
  j ≤ d.bLen ∧ stCur = refGraftCollectCNBagModel d.t d.bagRow d.inX d.mapV d.compId j d.st0

set_option maxHeartbeats 1200000 in
theorem refGraftCollectCompNodesBag_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftCollectCompNodesBag) :
    Meets ws prog f ((refGraftCollectCNBagSpec ws).withCost fun d _ => 115 * d.bLen + 30) := by
  sep_enter d with hbL hML hhL hcL hlL hnL hxL hcap hsum hvOk hws
  sep_words
  have hvOk' : ∀ j < d.bLen, d.inX.getD (d.bagRow.getD j 0) 0 = 0 →
      d.compId.getD (d.mapV.getD (d.bagRow.getD j 0) 0 - 1) 0 < d.numComps :=
    fun j hj h0 => ((hvOk j hj).2 h0).2.2
  have hpB_end : 0 < d.bagRow.length → pBagRow + d.bagRow.length ≤ 2 ^ ws := fun h =>
    hwords (List.ne_nil_of_length_pos h)
  have hpX_end : 0 < d.inX.length → pInX + d.inX.length ≤ 2 ^ ws := fun h =>
    hwords_2 (List.ne_nil_of_length_pos h)
  have hpM_end : 0 < d.mapV.length → pMapV + d.mapV.length ≤ 2 ^ ws := fun h =>
    hwords_3 (List.ne_nil_of_length_pos h)
  have hpC_end : 0 < d.compId.length → pCompId + d.compId.length ≤ 2 ^ ws := fun h =>
    hwords_4 (List.ne_nil_of_length_pos h)
  have hpH_end : 0 < d.numComps → pCompHead + d.numComps ≤ 2 ^ ws := fun h => by
    have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpCnt_end : 0 < d.numComps → pCompCount + d.numComps ≤ 2 ^ ws := fun h => by
    have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpLN_end : 0 < d.numComps → pLastNode + d.numComps ≤ 2 ^ ws := fun h => by
    have := hwords_7 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpNode_end : 0 < d.maxNodes → pCnNode + d.maxNodes ≤ 2 ^ ws := fun h => by
    have := hwords_8 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpNext_end : 0 < d.maxNodes → pCnNext + d.maxNodes ≤ 2 ^ ws := fun h => by
    have := hwords_9 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- j := 0
  sep_step -- cnt := nCN
  sep_while (fun st : ℕ × RefGraftCNState × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.t, d.bLen, d.st0.1, pBagRow, pInX, pMapV, pCompId,
       pCompHead, pCompCount, pLastNode, pCnNode, pCnNext,
       st.1, st.2.1.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
       st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2],
      RefGraftCollectCNBagInv d st.1 st.2.1,
      115 * (d.bLen - st.1) + 12,
      [Assn.list pBagRow d.bagRow, Assn.list pInX d.inX, Assn.list pMapV d.mapV,
       Assn.list pCompId d.compId, Assn.list pCompHead st.2.1.2.1,
       Assn.list pCompCount st.2.1.2.2.1, Assn.list pLastNode st.2.1.2.2.2.1,
       Assn.list pCnNode st.2.1.2.2.2.2.1, Assn.list pCnNext st.2.1.2.2.2.2.2]⟩ : SInv))
    (fun st => d.bLen - st.1)
    from (0, d.st0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨j, stCur, v0, xv0, uid0, cid0, ln0, oh0, oc0⟩
  · rw [RefGraftCollectCNBagInv_def] at hinv
    rcases hinv with ⟨hj_le, hst_eq⟩
    have hj_lt : j < d.bLen := by wr_omega
    have hprops := refGraftCollectCNBagModel_props d.t d.numComps d.maxNodes d.bagRow d.inX
      d.mapV d.compId d.bLen hvOk' d.st0 hhL hcL hlL hnL hxL hcap hsum j (by wr_omega)
    rcases hprops with ⟨hlo, hhi, hhL', hcL', hlL', hnL', hxL', hsum'⟩
    rw [← hst_eq] at hlo hhi hhL' hcL' hlL' hnL' hxL' hsum'
    wr_set vVal := d.bagRow[j]'(by wr_omega)
    have hv_get : d.bagRow.getD j 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    obtain ⟨hv_lt, hv_rest⟩ := hvOk j hj_lt
    rw [hv_get] at hv_lt hv_rest
    wr_set xvVal := d.inX[vVal]'hv_lt
    have hxv_get : d.inX.getD vVal 0 = xvVal := List.getD_eq_getElem _ _ hv_lt
    have hpB_j : pBagRow + j < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
    have hpX_v : pInX + vVal < 2 ^ ws := by have := hpX_end (by wr_omega); wr_omega
    sep_step -- v := mem[pBagRow + j]
    have hv1 : v = vVal := hv; subst hv1
    sep_step -- xv := mem[pInX + v]
    have hxv1 : xv = xvVal := hxv; subst hxv1
    sep_step -- if xv == 0
    · have hxv0 : d.inX.getD vVal 0 = 0 := by rw [hxv_get]; exact hcond_1
      obtain ⟨hmv_pos, hmv_lt, hcid_lt⟩ := hv_rest hxv0
      wr_set mvVal := d.mapV[vVal]'(by wr_omega)
      have hmv_get : d.mapV.getD vVal 0 = mvVal := List.getD_eq_getElem _ _ (by wr_omega)
      rw [hmv_get] at hmv_pos hmv_lt hcid_lt
      wr_set cidVal := d.compId[mvVal - 1]'hmv_lt
      have hcid_get : d.compId.getD (mvVal - 1) 0 = cidVal := List.getD_eq_getElem _ _ hmv_lt
      rw [hcid_get] at hcid_lt
      wr_set lnVal := stCur.2.2.2.1[cidVal]'(by wr_omega)
      have hln_get : stCur.2.2.2.1.getD cidVal 0 = lnVal := List.getD_eq_getElem _ _ (by wr_omega)
      have hpM_v : pMapV + vVal < 2 ^ ws := by have := hpM_end (by wr_omega); wr_omega
      have hpC_u : pCompId + (mvVal - 1) < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
      have hpLN_c : pLastNode + cidVal < 2 ^ ws := by have := hpLN_end (by wr_omega); wr_omega
      sep_step -- seq_assoc
      sep_step -- uid := mem[pMapV + v] - 1
      have huid1 : uid = mvVal - 1 := huid; subst huid1
      sep_step -- seq_assoc
      sep_step -- cid := mem[pCompId + uid]
      have hcid1 : cid = cidVal := hcid; subst hcid1
      sep_step -- seq_assoc
      sep_step -- ln := mem[pLastNode + cid]
      have hln1 : ln = lnVal := hln; subst hln1
      sep_step -- if ln == t
      · sep_step -- ln := ln
        have hinv' : RefGraftCollectCNBagInv d (j + 1) stCur := by
          rw [RefGraftCollectCNBagInv_def]; dsimp only [refGraftCollectCNBagModel]
          rw [← hst_eq, hv_get, hxv_get, ite_eq_left_iff.mpr fun h => absurd hcond_1 h,
            hmv_get, hcid_get, hln_get, ite_eq_right_iff.mpr fun h => absurd hcond_2 h]
          exact ⟨by wr_omega, rfl⟩
        sep_step -- j := j + 1
      · wr_set ohVal := stCur.2.1[cidVal]'(by wr_omega)
        wr_set ocVal := stCur.2.2.1[cidVal]'(by wr_omega)
        have hoh_get : stCur.2.1.getD cidVal 0 = ohVal := List.getD_eq_getElem _ _ (by wr_omega)
        have hoc_get : stCur.2.2.1.getD cidVal 0 = ocVal := List.getD_eq_getElem _ _ (by wr_omega)
        have hoc_le : ocVal ≤ stCur.1 := by
          rw [← hsum', ← hoc_get]
          exact Finset.single_le_sum (f := fun c => stCur.2.2.1.getD c 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcid_lt)
        have hpH_c : pCompHead + cidVal < 2 ^ ws := by have := hpH_end (by wr_omega); wr_omega
        have hpCnt_c : pCompCount + cidVal < 2 ^ ws := by have := hpCnt_end (by wr_omega); wr_omega
        have hpNode_e : pCnNode + stCur.1 < 2 ^ ws := by have := hpNode_end (by wr_omega); wr_omega
        have hpNext_e : pCnNext + stCur.1 < 2 ^ ws := by have := hpNext_end (by wr_omega); wr_omega
        sep_step -- seq_assoc
        sep_step -- mem[pLastNode + cid] := t
        sep_step -- seq_assoc
        sep_step -- oldH := mem[pCompHead + cid]
        have hoh1 : oldH = ohVal := holdH; subst hoh1
        sep_step -- seq_assoc
        sep_step -- oldC := mem[pCompCount + cid]
        have hoc1 : oldC = ocVal := holdC; subst hoc1
        sep_step -- seq_assoc
        sep_step -- mem[pCnNode + cnt] := t
        sep_step -- seq_assoc
        sep_step -- mem[pCnNext + cnt] := oldH
        sep_step -- seq_assoc
        sep_step -- mem[pCompHead + cid] := cnt
        sep_step -- seq_assoc
        sep_step -- mem[pCompCount + cid] := oldC + 1
        sep_step -- cnt := cnt + 1
        have hinv' : RefGraftCollectCNBagInv d (j + 1)
            (stCur.1 + 1, stCur.2.1.set cidVal stCur.1, stCur.2.2.1.set cidVal (ocVal + 1),
             stCur.2.2.2.1.set cidVal d.t, stCur.2.2.2.2.1.set stCur.1 d.t,
             stCur.2.2.2.2.2.set stCur.1 ohVal) := by
          rw [RefGraftCollectCNBagInv_def]; dsimp only [refGraftCollectCNBagModel]
          rw [← hst_eq, hv_get, hxv_get, ite_eq_left_iff.mpr fun h => absurd hcond_1 h,
            hmv_get, hcid_get, hln_get, ite_eq_left_iff.mpr fun h => absurd hcond_2 h, hoh_get, hoc_get]
          exact ⟨by wr_omega, rfl⟩
        sep_step -- j := j + 1
    · sep_step -- skip
      have hinv' : RefGraftCollectCNBagInv d (j + 1) stCur := by
        rw [RefGraftCollectCNBagInv_def]; dsimp only [refGraftCollectCNBagModel]
        rw [← hst_eq, hv_get, hxv_get, ite_eq_right_iff.mpr fun h => absurd h hcond_1]
        exact ⟨by wr_omega, rfl⟩
      sep_step -- j := j + 1
  · rw [RefGraftCollectCNBagInv_def] at hinv
    rcases hinv with ⟨hj_le, hst_eq⟩
    have hj_eq : j = d.bLen := by wr_omega
    subst hj_eq; subst hst_eq
    sep_step -- return cnt
  · rw [RefGraftCollectCNBagInv_def]; exact ⟨Nat.zero_le _, rfl⟩

lemma refGraftCollectCNLoop_props (nExp numComps B maxNodes : ℕ)
    (expOrd bagLen bagFlat inX mapV compId : List ℕ)
    (hmax : nExp * B ≤ maxNodes)
    (hexpOk : ∀ i < nExp,
      let t := expOrd.getD i 0
      bagLen.getD t 0 ≤ B ∧
      ∀ j < bagLen.getD t 0,
        let v := (flatRow bagFlat B t).getD j 0
        inX.getD v 0 = 0 → compId.getD (mapV.getD v 0 - 1) 0 < numComps)
    (st0 : RefGraftCNState)
    (hst0_zero : st0.1 = 0)
    (hhL : st0.2.1.length = numComps) (hcL : st0.2.2.1.length = numComps)
    (hlL : st0.2.2.2.1.length = numComps)
    (hnL : st0.2.2.2.2.1.length = maxNodes) (hxL : st0.2.2.2.2.2.length = maxNodes)
    (hsum0 : ∑ cid ∈ Finset.range numComps, st0.2.2.1.getD cid 0 = 0) :
    ∀ k ≤ nExp,
      let r := refGraftCollectCNLoop B expOrd bagLen bagFlat inX mapV compId k st0
      r.1 ≤ k * B ∧
      r.2.1.length = numComps ∧ r.2.2.1.length = numComps ∧ r.2.2.2.1.length = numComps ∧
      r.2.2.2.2.1.length = maxNodes ∧ r.2.2.2.2.2.length = maxNodes ∧
      ∑ cid ∈ Finset.range numComps, r.2.2.1.getD cid 0 = r.1 := by
  intro k hk
  induction k with
  | zero =>
    dsimp only [refGraftCollectCNLoop]
    exact ⟨by wr_omega, hhL, hcL, hlL, hnL, hxL, by rw [hst0_zero]; exact hsum0⟩
  | succ k ih =>
    rcases ih (by wr_omega) with ⟨hcnt_le, h1, h2, h3, h4, h5, hsum'⟩
    simp only [refGraftCollectCNLoop]
    wr_set r := refGraftCollectCNLoop B expOrd bagLen bagFlat inX mapV compId k st0
    wr_set t := expOrd.getD k 0
    wr_set bLen := bagLen.getD t 0
    obtain ⟨hbLen_le, hvOk⟩ := hexpOk k (by wr_omega)
    change bLen ≤ B at hbLen_le
    have hcap_k : r.1 + bLen ≤ maxNodes := by
      have : (k + 1) * B ≤ nExp * B := Nat.mul_le_mul_right B hk
      have : k * B + B = (k + 1) * B := by ring
      wr_omega
    have hbag := refGraftCollectCNBagModel_props t numComps maxNodes (flatRow bagFlat B t)
      inX mapV compId bLen hvOk r h1 h2 h3 h4 h5 hcap_k hsum' bLen le_rfl
    rcases hbag with ⟨_, hhi, hb1, hb2, hb3, hb4, hb5, hbsum⟩
    have hmul : k * B + B = (k + 1) * B := by ring
    exact ⟨by wr_omega, hb1, hb2, hb3, hb4, hb5, hbsum⟩

wram_def refGraftCollectCNPass (bagP : ℕ)
    (nExp, B, pExpOrd, pBagLen, pBag, pInX, pMapV, pCompId, pCompHead, pCompCount, pLastNode, pCnNode, pCnNext) {
  i := 0
  nCN := 0
  while i < nExp {
    t := mem[pExpOrd + i]
    bLen := mem[pBagLen + t]
    tOff := t * B
    nCN := bagP(t, bLen, nCN, pBag + tOff, pInX, pMapV, pCompId, pCompHead, pCompCount, pLastNode, pCnNode, pCnNext)
    i := i + 1
  }
  return nCN
}

structure RefGraftCollectCNIn where
  nExp : ℕ
  numComps : ℕ
  cap : ℕ
  B : ℕ
  maxNodes : ℕ
  expOrd : List ℕ
  bagLen : List ℕ
  bagFlat : List ℕ
  inX : List ℕ
  mapV : List ℕ
  compId : List ℕ
  compHead0 : List ℕ
  compCount0 : List ℕ
  lastNode0 : List ℕ
  cnNode0 : List ℕ
  cnNext0 : List ℕ

def refGraftCollectCNPassSpec (ws : ℕ) : Spec RefGraftCollectCNIn where
  pre := fun d args =>
    ⨆ (pExpOrd : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pInX : ℕ) (pMapV : ℕ) (pCompId : ℕ)
      (pCompHead : ℕ) (pCompCount : ℕ) (pLastNode : ℕ) (pCnNode : ℕ) (pCnNext : ℕ),
      ⌜args = [d.nExp, d.B, pExpOrd, pBagLen, pBag, pInX, pMapV, pCompId,
        pCompHead, pCompCount, pLastNode, pCnNode, pCnNext] ∧
        d.nExp ≤ d.expOrd.length ∧ d.bagLen.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧
        d.mapV.length = d.inX.length ∧ d.nExp * d.B ≤ d.maxNodes ∧
        d.compHead0 = List.replicate d.numComps d.maxNodes ∧
        d.compCount0 = List.replicate d.numComps 0 ∧
        d.lastNode0 = List.replicate d.numComps d.cap ∧
        d.cnNode0.length = d.maxNodes ∧ d.cnNext0.length = d.maxNodes ∧
        (∀ i < d.nExp,
          let t := d.expOrd.getD i 0
          t < d.cap ∧ d.bagLen.getD t 0 ≤ d.B ∧
          ∀ j < d.bagLen.getD t 0,
            let v := (flatRow d.bagFlat d.B t).getD j 0
            v < d.inX.length ∧
            (d.inX.getD v 0 = 0 →
              1 ≤ d.mapV.getD v 0 ∧ d.mapV.getD v 0 - 1 < d.compId.length ∧
              d.compId.getD (d.mapV.getD v 0 - 1) 0 < d.numComps)) ∧
        d.cap * d.B + d.maxNodes + d.numComps + d.B + 64 < 2 ^ ws⌝ *
      Assn.list pExpOrd d.expOrd * Assn.list pBagLen d.bagLen * Assn.list pBag d.bagFlat *
      Assn.list pInX d.inX * Assn.list pMapV d.mapV * Assn.list pCompId d.compId *
      Assn.list pCompHead d.compHead0 * Assn.list pCompCount d.compCount0 *
      Assn.list pLastNode d.lastNode0 * Assn.list pCnNode d.cnNode0 * Assn.list pCnNext d.cnNext0
  post := fun d args outNCN =>
    ⨆ (pExpOrd : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pInX : ℕ) (pMapV : ℕ) (pCompId : ℕ)
      (pCompHead : ℕ) (pCompCount : ℕ) (pLastNode : ℕ) (pCnNode : ℕ) (pCnNext : ℕ),
      let r := refGraftCollectCNModel d.nExp d.numComps d.cap d.B d.maxNodes
        d.expOrd d.bagLen d.bagFlat d.inX d.mapV d.compId d.cnNode0 d.cnNext0
      ⌜args = [d.nExp, d.B, pExpOrd, pBagLen, pBag, pInX, pMapV, pCompId,
        pCompHead, pCompCount, pLastNode, pCnNode, pCnNext] ∧ outNCN = r.1⌝ *
      Assn.list pExpOrd d.expOrd * Assn.list pBagLen d.bagLen * Assn.list pBag d.bagFlat *
      Assn.list pInX d.inX * Assn.list pMapV d.mapV * Assn.list pCompId d.compId *
      Assn.list pCompHead r.2.1 * Assn.list pCompCount r.2.2.1 *
      Assn.list pLastNode r.2.2.2.1 * Assn.list pCnNode r.2.2.2.2.1 * Assn.list pCnNext r.2.2.2.2.2

private irreducible_def RefGraftCollectCNPassInv (d : RefGraftCollectCNIn)
    (i : ℕ) (stCur : RefGraftCNState) : Prop :=
  i ≤ d.nExp ∧
  stCur = refGraftCollectCNLoop d.B d.expOrd d.bagLen d.bagFlat d.inX d.mapV d.compId i
    (0, List.replicate d.numComps d.maxNodes, List.replicate d.numComps 0,
     List.replicate d.numComps d.cap, d.cnNode0, d.cnNext0)

set_option maxHeartbeats 1200000 in
theorem refGraftCollectCNPass_meets {ws : ℕ} {prog : Program} {f bagP : ℕ}
    (hp : prog.procs[f]? = some (refGraftCollectCNPass bagP))
    (hbag : Meets ws prog bagP ((refGraftCollectCNBagSpec ws).withCost fun d _ => 115 * d.bLen + 30)) :
    Meets ws prog f ((refGraftCollectCNPassSpec ws).withCost fun d _ =>
      d.nExp * (115 * d.B + 90) + 30) := by
  sep_enter d with hexpL hblL hbfL hML hmax hH0 hC0 hL0 hnL hxL hexpOk hws
  sep_words
  have hsum0 : ∑ cid ∈ Finset.range d.numComps, (List.replicate d.numComps 0).getD cid 0 = 0 := by
    refine Finset.sum_eq_zero fun cid hcid => ?_
    have hc : cid < d.numComps := Finset.mem_range.mp hcid
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hc), List.getElem_replicate]
  have hexpOk' : ∀ i < d.nExp,
      let t := d.expOrd.getD i 0
      d.bagLen.getD t 0 ≤ d.B ∧
      ∀ j < d.bagLen.getD t 0,
        let v := (flatRow d.bagFlat d.B t).getD j 0
        d.inX.getD v 0 = 0 → d.compId.getD (d.mapV.getD v 0 - 1) 0 < d.numComps := fun i hi =>
    ⟨(hexpOk i hi).2.1, fun j hj h0 => (((hexpOk i hi).2.2 j hj).2 h0).2.2⟩
  have hpE_end : 0 < d.expOrd.length → pExpOrd + d.expOrd.length ≤ 2 ^ ws := fun h =>
    hwords (List.ne_nil_of_length_pos h)
  have hpBL_end : 0 < d.cap → pBagLen + d.cap ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBF_end : 0 < d.cap * d.B → pBag + d.cap * d.B ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- i := 0
  sep_step -- nCN := 0
  sep_while (fun st : ℕ × RefGraftCNState × ℕ × ℕ × ℕ =>
    (⟨[d.nExp, d.B, pExpOrd, pBagLen, pBag, pInX, pMapV, pCompId,
       pCompHead, pCompCount, pLastNode, pCnNode, pCnNext,
       st.1, st.2.1.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      RefGraftCollectCNPassInv d st.1 st.2.1,
      (d.nExp - st.1) * (115 * d.B + 90) + 12,
      [Assn.list pExpOrd d.expOrd, Assn.list pBagLen d.bagLen, Assn.list pBag d.bagFlat,
       Assn.list pInX d.inX, Assn.list pMapV d.mapV, Assn.list pCompId d.compId,
       Assn.list pCompHead st.2.1.2.1, Assn.list pCompCount st.2.1.2.2.1,
       Assn.list pLastNode st.2.1.2.2.2.1, Assn.list pCnNode st.2.1.2.2.2.2.1,
       Assn.list pCnNext st.2.1.2.2.2.2.2]⟩ : SInv))
    (fun st => d.nExp - st.1)
    from (0, (0, d.compHead0, d.compCount0, d.lastNode0, d.cnNode0, d.cnNext0), 0, 0, 0)
    with ⟨i, stCur, t0, bl0, toff0⟩
  · rw [RefGraftCollectCNPassInv_def] at hinv
    rcases hinv with ⟨hi_le, hst_eq⟩
    have hi_lt : i < d.nExp := by wr_omega
    have hprops := refGraftCollectCNLoop_props d.nExp d.numComps d.B d.maxNodes
      d.expOrd d.bagLen d.bagFlat d.inX d.mapV d.compId hmax hexpOk'
      (0, List.replicate d.numComps d.maxNodes, List.replicate d.numComps 0,
       List.replicate d.numComps d.cap, d.cnNode0, d.cnNext0)
      rfl List.length_replicate List.length_replicate List.length_replicate hnL hxL hsum0 i (by wr_omega)
    rcases hprops with ⟨hcnt_le, hhL', hcL', hlL', hnL', hxL', hsum'⟩
    rw [← hst_eq] at hcnt_le hhL' hcL' hlL' hnL' hxL' hsum'
    wr_set tVal := d.expOrd[i]'(by wr_omega)
    have ht_get : d.expOrd.getD i 0 = tVal := List.getD_eq_getElem _ _ (by wr_omega)
    obtain ⟨ht_cap, hbLen_le, hvOk⟩ := hexpOk i hi_lt
    rw [ht_get] at ht_cap hbLen_le hvOk
    wr_set bLenVal := d.bagLen[tVal]'(by wr_omega)
    have hbLen_get : d.bagLen.getD tVal 0 = bLenVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hbLen_get] at hbLen_le hvOk
    have hbrow_len : (flatRow d.bagFlat d.B tVal).length = d.B := flatRow_length hbfL ht_cap
    have htoff_le : tVal * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B (le_of_lt ht_cap)
    have htoff1_le : (tVal + 1) * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B ht_cap
    have hpE_i : pExpOrd + i < 2 ^ ws := by have := hpE_end (by wr_omega); wr_omega
    have hpBL_t : pBagLen + tVal < 2 ^ ws := by have := hpBL_end (by wr_omega); wr_omega
    have hpB_off : pBag + tVal * d.B < 2 ^ ws := by
      by_cases hB0 : d.B = 0
      · rw [hB0]; simp; assumption
      · have := hpBF_end (Nat.mul_pos (by wr_omega) (by wr_omega))
        have hadd : tVal * d.B + d.B = (tVal + 1) * d.B := by ring
        wr_omega
    have hcap_i : stCur.1 + bLenVal ≤ d.maxNodes := by
      have h1 : (i + 1) * d.B ≤ d.nExp * d.B := Nat.mul_le_mul_right d.B hi_lt
      have h2 : i * d.B + d.B = (i + 1) * d.B := by ring
      wr_omega
    have hws_bag : d.maxNodes + d.numComps + (flatRow d.bagFlat d.B tVal).length + 64 < 2 ^ ws := by
      rw [hbrow_len]; wr_omega
    sep_step -- t := mem[pExpOrd + i]
    have ht1 : t = tVal := ht; subst ht1
    sep_step -- bLen := mem[pBagLen + t]
    have hbl1 : bLen = bLenVal := hbLen; subst hbl1
    sep_step -- tOff := t * B
    have htoff1 : tOff = tVal * d.B := htOff; subst htoff1
    sep_apply (assn_flat_split_row pBag hbfL ht_cap)
    sep_step from (RefGraftCollectCNBagIn.mk tVal bLenVal d.numComps d.maxNodes
      (flatRow d.bagFlat d.B tVal) d.inX d.mapV d.compId stCur)
    sep_apply (assn_flat_split_row pBag hbfL ht_cap).symm
    have hinv' : RefGraftCollectCNPassInv d (i + 1)
        (refGraftCollectCNBagModel tVal (flatRow d.bagFlat d.B tVal) d.inX d.mapV d.compId bLenVal stCur) := by
      rw [RefGraftCollectCNPassInv_def]; dsimp only [refGraftCollectCNLoop]
      rw [ht_get, hbLen_get, ← hst_eq]
      exact ⟨by wr_omega, rfl⟩
    sep_step -- i := i + 1
  · rw [RefGraftCollectCNPassInv_def] at hinv
    rcases hinv with ⟨hi_le, hst_eq⟩
    have hi_eq : i = d.nExp := by wr_omega
    subst hi_eq; subst hst_eq
    sep_step -- return nCN
  · rw [RefGraftCollectCNPassInv_def]; rw [hH0, hC0, hL0]; exact ⟨Nat.zero_le _, rfl⟩

end RefGraftCollectCompNodes

/-! ## Section 3: Sorted Zero-Padded Row Operations -/

section RefGraftRowOps

/-- Pure model: inserts `src[0..k)` into `(dstLen, dstRow)` via `refGraftInsertSortedModel`. -/
def refGraftMergeRowModel (src : List ℕ) : ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, dstLen, dstRow => (dstLen, dstRow)
  | j + 1, dstLen, dstRow =>
    let r := refGraftMergeRowModel src j dstLen dstRow
    refGraftInsertSortedModel r.1 (src.getD j 0) r.2

lemma refGraftMergeRowModel_props (src : List ℕ) (srcLen dstLen0 B : ℕ) (dstRow0 : List ℕ)
    (hsrcLen : srcLen ≤ src.length)
    (hB : dstRow0.length = B) (hlen0 : dstLen0 ≤ B)
    (hsort0 : (dstRow0.take dstLen0).Pairwise (· < ·))
    (hpad0 : dstRow0.drop dstLen0 = List.replicate (B - dstLen0) 0)
    (hcard_le : ((dstRow0.take dstLen0).toFinset ∪ (src.take srcLen).toFinset).card ≤ B) :
    ∀ k ≤ srcLen,
      let r := refGraftMergeRowModel src k dstLen0 dstRow0
      r.2.length = B ∧ r.1 ≤ B ∧
      (r.2.take r.1).Pairwise (· < ·) ∧
      r.2.drop r.1 = List.replicate (B - r.1) 0 ∧
      (∀ x, x ∈ r.2.take r.1 ↔ x ∈ dstRow0.take dstLen0 ∨ x ∈ src.take k) ∧
      r.1 = ((dstRow0.take dstLen0).toFinset ∪ (src.take k).toFinset).card := by
  intro k hk
  induction k with
  | zero =>
    dsimp only [refGraftMergeRowModel]
    have hnd0 : (dstRow0.take dstLen0).Nodup := hsort0.imp (fun h => ne_of_lt h)
    refine ⟨hB, hlen0, hsort0, hpad0, fun x => by simp, ?_⟩
    simp only [List.take_zero, List.toFinset_nil, Finset.union_empty]
    rw [List.toFinset_card_of_nodup hnd0, List.length_take]; wr_omega
  | succ k ih =>
    rcases ih (by wr_omega) with ⟨hr_rlen, hr_len, hr_sort, hr_pad, hr_mem, hr_card⟩
    simp only [refGraftMergeRowModel]
    wr_set r := refGraftMergeRowModel src k dstLen0 dstRow0
    wr_set v := src.getD k 0
    have hk_lt : k < src.length := by wr_omega
    have hv_eq : v = src[k]'hk_lt := List.getD_eq_getElem _ _ hk_lt
    have htake_k1 : (src.take (k + 1)).toFinset = insert v (src.take k).toFinset := by
      ext x; rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
        List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert,
        List.mem_toFinset, hv_eq]; tauto
    have hsub_fin : (src.take (k + 1)).toFinset ⊆ (src.take srcLen).toFinset := by
      intro x hx; rw [List.mem_toFinset] at hx ⊢
      exact refGraft_mem_take_mono hk hx
    have hcap : v ∈ r.2.take r.1 ∨ r.1 < r.2.length := by
      by_cases hm : v ∈ r.2.take r.1
      · exact Or.inl hm
      · right
        have hv_not : v ∉ (dstRow0.take dstLen0).toFinset ∪ (src.take k).toFinset := by
          rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
          intro h; exact hm ((hr_mem v).mpr h)
        have hsub : insert v ((dstRow0.take dstLen0).toFinset ∪ (src.take k).toFinset) ⊆
            (dstRow0.take dstLen0).toFinset ∪ (src.take srcLen).toFinset := by
          rw [← Finset.union_insert, ← htake_k1]
          exact Finset.union_subset_union_right hsub_fin
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_not] at hc; wr_omega
    have hcapB : v ∈ r.2.take r.1 ∨ r.1 < B := by rw [← hr_rlen]; exact hcap
    have hins := refGraftInsertSortedModel_props r.1 v r.2 (by wr_omega) hr_sort hcap
    have hpad' := refGraftInsertSortedModel_zeroPad r.1 v B r.2 hr_rlen hr_len hcapB hr_pad
    wr_set ins := refGraftInsertSortedModel r.1 v r.2
    rcases hins with ⟨hins_rlen, hins_len, hins_sort, hins_mem⟩
    have hmem_f : ∀ x, x ∈ ins.2.take ins.1 ↔ x ∈ dstRow0.take dstLen0 ∨ x ∈ src.take (k + 1) := fun x => by
      rw [hins_mem x, hr_mem x, List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
        List.mem_append, List.mem_singleton, hv_eq]; tauto
    have hnd : (ins.2.take ins.1).Nodup := hins_sort.imp (fun h => ne_of_lt h)
    have hfin : (ins.2.take ins.1).toFinset = (dstRow0.take dstLen0).toFinset ∪ (src.take (k + 1)).toFinset := by
      ext x; rw [List.mem_toFinset, Finset.mem_union, List.mem_toFinset, List.mem_toFinset, hmem_f x]
    have hcard_eq : ins.1 = ((dstRow0.take dstLen0).toFinset ∪ (src.take (k + 1)).toFinset).card := by
      rw [← hfin, List.toFinset_card_of_nodup hnd, List.length_take]; wr_omega
    exact ⟨by rw [hins_rlen, hr_rlen], by wr_omega, hins_sort, hpad', hmem_f, hcard_eq⟩

wram_def refGraftMergeIntoRow (insSortedP : ℕ) (pSrc, srcLen, pDst, dstLen) {
  j := 0
  len := dstLen
  while j < srcLen {
    v := mem[pSrc + j]
    len := insSortedP(pDst, len, v)
    j := j + 1
  }
  return len
}

structure RefGraftMergeRowIn where
  srcLen : ℕ
  dstLen0 : ℕ
  src : List ℕ
  dstRow0 : List ℕ

def refGraftMergeRowSpec (ws : ℕ) : Spec RefGraftMergeRowIn where
  pre := fun d args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, d.srcLen, pDst, d.dstLen0] ∧
        d.srcLen ≤ d.src.length ∧ d.dstLen0 ≤ d.dstRow0.length ∧
        (d.dstRow0.take d.dstLen0).Pairwise (· < ·) ∧
        d.dstRow0.drop d.dstLen0 = List.replicate (d.dstRow0.length - d.dstLen0) 0 ∧
        ((d.dstRow0.take d.dstLen0).toFinset ∪ (d.src.take d.srcLen).toFinset).card ≤ d.dstRow0.length ∧
        d.src.length + d.dstRow0.length + 64 < 2 ^ ws⌝ *
      Assn.list pSrc d.src * Assn.list pDst d.dstRow0
  post := fun d args outLen =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      let r := refGraftMergeRowModel d.src d.srcLen d.dstLen0 d.dstRow0
      ⌜args = [pSrc, d.srcLen, pDst, d.dstLen0] ∧ outLen = r.1⌝ *
      Assn.list pSrc d.src * Assn.list pDst r.2

private irreducible_def RefGraftMergeRowInv (d : RefGraftMergeRowIn)
    (j len : ℕ) (rowCur : List ℕ) : Prop :=
  let r := refGraftMergeRowModel d.src j d.dstLen0 d.dstRow0
  j ≤ d.srcLen ∧ len = r.1 ∧ rowCur = r.2

set_option maxHeartbeats 600000 in
theorem refGraftMergeIntoRow_meets {ws : ℕ} {prog : Program} {f insSortedP : ℕ}
    (hp : prog.procs[f]? = some (refGraftMergeIntoRow insSortedP))
    (hins : Meets ws prog insSortedP ((refGraftInsertSortedSpec ws).withCost fun d _ => 110 * d.len + 145)) :
    Meets ws prog f ((refGraftMergeRowSpec ws).withCost fun d _ =>
      d.srcLen * (110 * d.dstRow0.length + 190) + 30) := by
  sep_enter d with hsrcL hdst0 hsort0 hpad0 hcard_le hws
  sep_words
  have hpS_end : 0 < d.src.length → pSrc + d.src.length ≤ 2 ^ ws := fun h =>
    hwords (List.ne_nil_of_length_pos h)
  sep_step -- j := 0
  sep_step -- len := dstLen
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ =>
    (⟨[pSrc, d.srcLen, pDst, d.dstLen0, st.1, st.2.1, st.2.2.2],
      RefGraftMergeRowInv d st.1 st.2.1 st.2.2.1,
      (d.srcLen - st.1) * (110 * d.dstRow0.length + 190) + 12,
      [Assn.list pSrc d.src, Assn.list pDst st.2.2.1]⟩ : SInv))
    (fun st => d.srcLen - st.1)
    from (0, d.dstLen0, d.dstRow0, 0)
    with ⟨j, len, rowCur, v0⟩
  · rw [RefGraftMergeRowInv_def] at hinv
    rcases hinv with ⟨hj_le, hlen_eq, hrow_eq⟩
    have hj_lt : j < d.srcLen := by wr_omega
    have hprops := refGraftMergeRowModel_props d.src d.srcLen d.dstLen0 d.dstRow0.length d.dstRow0
      hsrcL rfl hdst0 hsort0 hpad0 hcard_le j (by wr_omega)
    rcases hprops with ⟨hr_rlen, hr_len, hr_sort, hr_pad, hr_mem, hr_card⟩
    rw [← hlen_eq] at hr_len hr_sort hr_pad hr_mem hr_card
    rw [← hrow_eq] at hr_rlen hr_sort hr_pad hr_mem
    wr_set vVal := d.src[j]'(by wr_omega)
    have hv_get : d.src.getD j 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hpS_j : pSrc + j < 2 ^ ws := by have := hpS_end (by wr_omega); wr_omega
    have hcap : vVal ∈ rowCur.take len ∨ len < rowCur.length := by
      by_cases hm : vVal ∈ rowCur.take len
      · exact Or.inl hm
      · right
        have hv_not : vVal ∉ (d.dstRow0.take d.dstLen0).toFinset ∪ (d.src.take j).toFinset := by
          rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
          intro h; exact hm ((hr_mem vVal).mpr h)
        have hv_in : vVal ∈ (d.src.take d.srcLen).toFinset := by
          rw [List.mem_toFinset, List.mem_iff_getElem]
          exact ⟨j, by rw [List.length_take]; wr_omega, by simp [vVal]⟩
        have hsub : insert vVal ((d.dstRow0.take d.dstLen0).toFinset ∪ (d.src.take j).toFinset) ⊆
            (d.dstRow0.take d.dstLen0).toFinset ∪ (d.src.take d.srcLen).toFinset := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_union_right _ hv_in
          · rcases Finset.mem_union.mp hx' with hx1 | hx2
            · exact Finset.mem_union_left _ hx1
            · rw [List.mem_toFinset] at hx2
              exact Finset.mem_union_right _ (List.mem_toFinset.mpr (refGraft_mem_take_mono (by wr_omega) hx2))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_not] at hc; wr_omega
    sep_step -- v := mem[pSrc + j]
    have hv1 : v = vVal := hv; subst hv1
    sep_step from (RefGraftInsertSortedIn.mk len vVal rowCur)
    have hinv' : RefGraftMergeRowInv d (j + 1)
        (refGraftInsertSortedModel len vVal rowCur).1
        (refGraftInsertSortedModel len vVal rowCur).2 := by
      rw [RefGraftMergeRowInv_def]; dsimp only [refGraftMergeRowModel]
      rw [hv_get, ← hlen_eq, ← hrow_eq]; exact ⟨by wr_omega, rfl, rfl⟩
    sep_step -- j := j + 1
  · rw [RefGraftMergeRowInv_def] at hinv
    rcases hinv with ⟨hj_le, hlen_eq, hrow_eq⟩
    have hj_eq : j = d.srcLen := by wr_omega
    subst hj_eq; subst hlen_eq; subst hrow_eq
    sep_step -- return len
  · rw [RefGraftMergeRowInv_def]; exact ⟨Nat.zero_le _, rfl, rfl⟩

/-- Pure model: inserts `v ∈ bagRow[0..k)` satisfying `v ∈ ifaceRow.take iLen` into `(dstLen, dstRow)`. -/
def refGraftInterRowModel (bagRow ifaceRow : List ℕ) (iLen : ℕ) :
    ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, dstLen, dstRow => (dstLen, dstRow)
  | j + 1, dstLen, dstRow =>
    let r := refGraftInterRowModel bagRow ifaceRow iLen j dstLen dstRow
    let v := bagRow.getD j 0
    if v ∈ ifaceRow.take iLen then
      refGraftInsertSortedModel r.1 v r.2
    else r

def refGraftInterSet (bagRow ifaceRow : List ℕ) (k iLen : ℕ) : Finset ℕ :=
  (bagRow.take k).toFinset ∩ (ifaceRow.take iLen).toFinset

lemma refGraftInterRowModel_props (bagRow ifaceRow : List ℕ) (bLen iLen dstLen0 B : ℕ) (dstRow0 : List ℕ)
    (hbL : bLen ≤ bagRow.length) (hB : dstRow0.length = B) (hlen0 : dstLen0 ≤ B)
    (hsort0 : (dstRow0.take dstLen0).Pairwise (· < ·))
    (hpad0 : dstRow0.drop dstLen0 = List.replicate (B - dstLen0) 0)
    (hcard_le : ((dstRow0.take dstLen0).toFinset ∪ refGraftInterSet bagRow ifaceRow bLen iLen).card ≤ B) :
    ∀ k ≤ bLen,
      let r := refGraftInterRowModel bagRow ifaceRow iLen k dstLen0 dstRow0
      r.2.length = B ∧ r.1 ≤ B ∧
      (r.2.take r.1).Pairwise (· < ·) ∧
      r.2.drop r.1 = List.replicate (B - r.1) 0 ∧
      (∀ x, x ∈ r.2.take r.1 ↔ x ∈ dstRow0.take dstLen0 ∨ x ∈ refGraftInterSet bagRow ifaceRow k iLen) ∧
      r.1 = ((dstRow0.take dstLen0).toFinset ∪ refGraftInterSet bagRow ifaceRow k iLen).card := by
  intro k hk
  induction k with
  | zero =>
    dsimp only [refGraftInterRowModel]
    have hnd0 : (dstRow0.take dstLen0).Nodup := hsort0.imp (fun h => ne_of_lt h)
    refine ⟨hB, hlen0, hsort0, hpad0, fun x => by simp [refGraftInterSet], ?_⟩
    simp only [refGraftInterSet, List.take_zero, List.toFinset_nil, Finset.empty_inter, Finset.union_empty]
    rw [List.toFinset_card_of_nodup hnd0, List.length_take]; wr_omega
  | succ k ih =>
    rcases ih (by wr_omega) with ⟨hr_rlen, hr_len, hr_sort, hr_pad, hr_mem, hr_card⟩
    simp only [refGraftInterRowModel]
    wr_set r := refGraftInterRowModel bagRow ifaceRow iLen k dstLen0 dstRow0
    wr_set v := bagRow.getD k 0
    have hk_lt : k < bagRow.length := by wr_omega
    have hv_eq : v = bagRow[k]'hk_lt := List.getD_eq_getElem _ _ hk_lt
    have htake_k1 : (bagRow.take (k + 1)).toFinset = insert v (bagRow.take k).toFinset := by
      ext x; rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
        List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert,
        List.mem_toFinset, hv_eq]; tauto
    by_cases hvI : v ∈ ifaceRow.take iLen
    · rw [ite_eq_left_iff.mpr fun h => absurd hvI h]
      have hset_upd : refGraftInterSet bagRow ifaceRow (k + 1) iLen =
          insert v (refGraftInterSet bagRow ifaceRow k iLen) := by
        ext x; unfold refGraftInterSet
        rw [htake_k1, Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_inter, List.mem_toFinset]
        constructor
        · rintro ⟨heq | hx, hxi⟩
          · exact Or.inl heq
          · exact Or.inr ⟨hx, hxi⟩
        · rintro (rfl | ⟨hx, hxi⟩); exact ⟨Or.inl rfl, List.mem_toFinset.mpr hvI⟩; exact ⟨Or.inr hx, hxi⟩
      have hsub_fin : refGraftInterSet bagRow ifaceRow (k + 1) iLen ⊆
          refGraftInterSet bagRow ifaceRow bLen iLen := by
        unfold refGraftInterSet
        refine Finset.inter_subset_inter_right fun x hx => ?_
        rw [List.mem_toFinset] at hx ⊢
        exact refGraft_mem_take_mono hk hx
      have hcap : v ∈ r.2.take r.1 ∨ r.1 < r.2.length := by
        by_cases hm : v ∈ r.2.take r.1
        · exact Or.inl hm
        · right
          have hv_not : v ∉ (dstRow0.take dstLen0).toFinset ∪ refGraftInterSet bagRow ifaceRow k iLen := by
            rw [Finset.mem_union, List.mem_toFinset]; intro h; exact hm ((hr_mem v).mpr h)
          have hsub : insert v ((dstRow0.take dstLen0).toFinset ∪ refGraftInterSet bagRow ifaceRow k iLen) ⊆
              (dstRow0.take dstLen0).toFinset ∪ refGraftInterSet bagRow ifaceRow bLen iLen := by
            rw [← Finset.union_insert, ← hset_upd]
            exact Finset.union_subset_union_right hsub_fin
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_not] at hc; wr_omega
      have hcapB : v ∈ r.2.take r.1 ∨ r.1 < B := by rw [← hr_rlen]; exact hcap
      have hins := refGraftInsertSortedModel_props r.1 v r.2 (by wr_omega) hr_sort hcap
      have hpad' := refGraftInsertSortedModel_zeroPad r.1 v B r.2 hr_rlen hr_len hcapB hr_pad
      wr_set ins := refGraftInsertSortedModel r.1 v r.2
      rcases hins with ⟨hins_rlen, hins_len, hins_sort, hins_mem⟩
      have hmem_f : ∀ x, x ∈ ins.2.take ins.1 ↔ x ∈ dstRow0.take dstLen0 ∨ x ∈ refGraftInterSet bagRow ifaceRow (k + 1) iLen := by
        intro x; rw [hins_mem x, hr_mem x, hset_upd, Finset.mem_insert]; tauto
      have hnd : (ins.2.take ins.1).Nodup := hins_sort.imp (fun h => ne_of_lt h)
      have hfin : (ins.2.take ins.1).toFinset = (dstRow0.take dstLen0).toFinset ∪ refGraftInterSet bagRow ifaceRow (k + 1) iLen := by
        ext x; rw [List.mem_toFinset, Finset.mem_union, List.mem_toFinset, hmem_f x]
      have hcard_eq : ins.1 = ((dstRow0.take dstLen0).toFinset ∪ refGraftInterSet bagRow ifaceRow (k + 1) iLen).card := by
        rw [← hfin, List.toFinset_card_of_nodup hnd, List.length_take]; wr_omega
      exact ⟨by rw [hins_rlen, hr_rlen], by wr_omega, hins_sort, hpad', hmem_f, hcard_eq⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h hvI]
      have hset_eq : refGraftInterSet bagRow ifaceRow (k + 1) iLen = refGraftInterSet bagRow ifaceRow k iLen := by
        ext x; unfold refGraftInterSet
        rw [htake_k1, Finset.mem_inter, Finset.mem_insert, Finset.mem_inter, List.mem_toFinset]
        constructor
        · rintro ⟨heq | hx, hxi⟩
          · subst heq; exact absurd (List.mem_toFinset.mp hxi) hvI
          · exact ⟨hx, hxi⟩
        · rintro ⟨hx, hxi⟩; exact ⟨Or.inr hx, hxi⟩
      rw [hset_eq]; exact ⟨hr_rlen, hr_len, hr_sort, hr_pad, hr_mem, hr_card⟩

wram_def refGraftInterIntoRow (containsP insSortedP : ℕ) (pBagRow, bLen, pIfaceRow, iLen, pDst, dstLen) {
  j := 0
  len := dstLen
  while j < bLen {
    v := mem[pBagRow + j]
    c := containsP(pIfaceRow, iLen, v)
    if c == 1 {
      len := insSortedP(pDst, len, v)
    }
    j := j + 1
  }
  return len
}

structure RefGraftInterRowIn where
  bLen : ℕ
  iLen : ℕ
  dstLen0 : ℕ
  bagRow : List ℕ
  ifaceRow : List ℕ
  dstRow0 : List ℕ

def refGraftInterRowSpec (ws : ℕ) : Spec RefGraftInterRowIn where
  pre := fun d args =>
    ⨆ (pBagRow : ℕ) (pIfaceRow : ℕ) (pDst : ℕ),
      ⌜args = [pBagRow, d.bLen, pIfaceRow, d.iLen, pDst, d.dstLen0] ∧
        d.bLen ≤ d.bagRow.length ∧ d.iLen ≤ d.ifaceRow.length ∧ d.dstLen0 ≤ d.dstRow0.length ∧
        (d.dstRow0.take d.dstLen0).Pairwise (· < ·) ∧
        d.dstRow0.drop d.dstLen0 = List.replicate (d.dstRow0.length - d.dstLen0) 0 ∧
        ((d.dstRow0.take d.dstLen0).toFinset ∪ refGraftInterSet d.bagRow d.ifaceRow d.bLen d.iLen).card ≤ d.dstRow0.length ∧
        d.bagRow.length + d.ifaceRow.length + d.dstRow0.length + 64 < 2 ^ ws⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pIfaceRow d.ifaceRow * Assn.list pDst d.dstRow0
  post := fun d args outLen =>
    ⨆ (pBagRow : ℕ) (pIfaceRow : ℕ) (pDst : ℕ),
      let r := refGraftInterRowModel d.bagRow d.ifaceRow d.iLen d.bLen d.dstLen0 d.dstRow0
      ⌜args = [pBagRow, d.bLen, pIfaceRow, d.iLen, pDst, d.dstLen0] ∧ outLen = r.1⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pIfaceRow d.ifaceRow * Assn.list pDst r.2

private irreducible_def RefGraftInterRowInv (d : RefGraftInterRowIn)
    (j len : ℕ) (rowCur : List ℕ) : Prop :=
  let r := refGraftInterRowModel d.bagRow d.ifaceRow d.iLen j d.dstLen0 d.dstRow0
  j ≤ d.bLen ∧ len = r.1 ∧ rowCur = r.2

set_option maxHeartbeats 800000 in
theorem refGraftInterIntoRow_meets {ws : ℕ} {prog : Program} {f containsP insSortedP : ℕ}
    (hp : prog.procs[f]? = some (refGraftInterIntoRow containsP insSortedP))
    (hcnt : Meets ws prog containsP ((refGraftContainsSpec ws).withCost fun d _ => 45 * d.len + 25))
    (hins : Meets ws prog insSortedP ((refGraftInsertSortedSpec ws).withCost fun d _ => 110 * d.len + 145)) :
    Meets ws prog f ((refGraftInterRowSpec ws).withCost fun d _ =>
      d.bLen * (45 * d.iLen + 110 * d.dstRow0.length + 230) + 30) := by
  sep_enter d with hbL hiL hdst0 hsort0 hpad0 hcard_le hws
  sep_words
  have hpB_end : 0 < d.bagRow.length → pBagRow + d.bagRow.length ≤ 2 ^ ws := fun h =>
    hwords (List.ne_nil_of_length_pos h)
  sep_step -- j := 0
  sep_step -- len := dstLen
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pBagRow, d.bLen, pIfaceRow, d.iLen, pDst, d.dstLen0, st.1, st.2.1, st.2.2.2.1, st.2.2.2.2],
      RefGraftInterRowInv d st.1 st.2.1 st.2.2.1,
      (d.bLen - st.1) * (45 * d.iLen + 110 * d.dstRow0.length + 230) + 12,
      [Assn.list pBagRow d.bagRow, Assn.list pIfaceRow d.ifaceRow, Assn.list pDst st.2.2.1]⟩ : SInv))
    (fun st => d.bLen - st.1)
    from (0, d.dstLen0, d.dstRow0, 0, 0)
    with ⟨j, len, rowCur, v0, c0⟩
  · rw [RefGraftInterRowInv_def] at hinv
    rcases hinv with ⟨hj_le, hlen_eq, hrow_eq⟩
    have hj_lt : j < d.bLen := by wr_omega
    have hprops := refGraftInterRowModel_props d.bagRow d.ifaceRow d.bLen d.iLen d.dstLen0
      d.dstRow0.length d.dstRow0 hbL rfl hdst0 hsort0 hpad0 hcard_le j (by wr_omega)
    rcases hprops with ⟨hr_rlen, hr_len, hr_sort, hr_pad, hr_mem, hr_card⟩
    rw [← hlen_eq] at hr_len hr_sort hr_pad hr_mem hr_card
    rw [← hrow_eq] at hr_rlen hr_sort hr_pad hr_mem
    wr_set vVal := d.bagRow[j]'(by wr_omega)
    have hv_get : d.bagRow.getD j 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hpB_j : pBagRow + j < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
    sep_step -- v := mem[pBagRow + j]
    have hv1 : v = vVal := hv; subst hv1
    sep_step from (RefGraftContainsIn.mk d.iLen vVal d.ifaceRow)
    have hc1 : c = refGraftContainsVal d.ifaceRow d.iLen vVal := hc; subst hc1
    sep_step -- if c == 1
    · have hvI : vVal ∈ d.ifaceRow.take d.iLen := by
        by_contra hnot; unfold refGraftContainsVal at hcond_1
        rw [ite_eq_right_iff.mpr fun h => absurd h hnot] at hcond_1; wr_omega
      have hcap : vVal ∈ rowCur.take len ∨ len < rowCur.length := by
        by_cases hm : vVal ∈ rowCur.take len
        · exact Or.inl hm
        · right
          have hv_not : vVal ∉ (d.dstRow0.take d.dstLen0).toFinset ∪ refGraftInterSet d.bagRow d.ifaceRow j d.iLen := by
            rw [Finset.mem_union, List.mem_toFinset]; intro h; exact hm ((hr_mem vVal).mpr h)
          have hv_in : vVal ∈ refGraftInterSet d.bagRow d.ifaceRow d.bLen d.iLen := by
            unfold refGraftInterSet
            rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset]
            refine ⟨?_, hvI⟩
            rw [List.mem_iff_getElem]
            exact ⟨j, by rw [List.length_take]; wr_omega, by simp [vVal]⟩
          have hsub : insert vVal ((d.dstRow0.take d.dstLen0).toFinset ∪ refGraftInterSet d.bagRow d.ifaceRow j d.iLen) ⊆
              (d.dstRow0.take d.dstLen0).toFinset ∪ refGraftInterSet d.bagRow d.ifaceRow d.bLen d.iLen := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_union_right _ hv_in
            · rcases Finset.mem_union.mp hx' with hx1 | hx2
              · exact Finset.mem_union_left _ hx1
              · refine Finset.mem_union_right _ ?_
                unfold refGraftInterSet at hx2 ⊢
                rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hx2 ⊢
                exact ⟨refGraft_mem_take_mono (by wr_omega) hx2.1, hx2.2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_not] at hc; wr_omega
      sep_step from (RefGraftInsertSortedIn.mk len vVal rowCur)
      have hinv' : RefGraftInterRowInv d (j + 1)
          (refGraftInsertSortedModel len vVal rowCur).1
          (refGraftInsertSortedModel len vVal rowCur).2 := by
        rw [RefGraftInterRowInv_def]; dsimp only [refGraftInterRowModel]
        rw [hv_get, ite_eq_left_iff.mpr fun h => absurd hvI h, ← hlen_eq, ← hrow_eq]
        exact ⟨by wr_omega, rfl, rfl⟩
      sep_step -- j := j + 1
    · have hvNotI : vVal ∉ d.ifaceRow.take d.iLen := by
        intro hm; unfold refGraftContainsVal at hcond_1
        rw [ite_eq_left_iff.mpr fun h => absurd hm h] at hcond_1; exact hcond_1 rfl
      sep_step -- skip
      have hinv' : RefGraftInterRowInv d (j + 1) len rowCur := by
        rw [RefGraftInterRowInv_def]; dsimp only [refGraftInterRowModel]
        rw [hv_get, ite_eq_right_iff.mpr fun h => absurd h hvNotI]
        exact ⟨by wr_omega, hlen_eq, hrow_eq⟩
      sep_step -- j := j + 1
  · rw [RefGraftInterRowInv_def] at hinv
    rcases hinv with ⟨hj_le, hlen_eq, hrow_eq⟩
    have hj_eq : j = d.bLen := by wr_omega
    subst hj_eq; subst hlen_eq; subst hrow_eq
    sep_step -- return len
  · rw [RefGraftInterRowInv_def]; exact ⟨Nat.zero_le _, rfl, rfl⟩

/-- Pure model: inserts `v ∈ bagRow[0..k)` with `inX[v] = 0` and `compId[mapV[v] - 1] = cid`
into `(dstLen, dstRow)`. -/
def refGraftFilterCompRowModel (bagRow inX mapV compId : List ℕ) (cid : ℕ) :
    ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, dstLen, dstRow => (dstLen, dstRow)
  | j + 1, dstLen, dstRow =>
    let r := refGraftFilterCompRowModel bagRow inX mapV compId cid j dstLen dstRow
    let v := bagRow.getD j 0
    if inX.getD v 0 = 0 then
      if compId.getD (mapV.getD v 0 - 1) 0 = cid then
        refGraftInsertSortedModel r.1 v r.2
      else r
    else r

def refGraftFilterCompSet (bagRow inX mapV compId : List ℕ) (k cid : ℕ) : Finset ℕ :=
  ((Finset.range k).filter fun j =>
    let v := bagRow.getD j 0
    inX.getD v 0 = 0 ∧ compId.getD (mapV.getD v 0 - 1) 0 = cid).image (fun j => bagRow.getD j 0)

lemma refGraftFilterCompRowModel_props (bagRow inX mapV compId : List ℕ) (bLen cid dstLen0 B : ℕ) (dstRow0 : List ℕ)
    (hB : dstRow0.length = B) (hlen0 : dstLen0 ≤ B)
    (hsort0 : (dstRow0.take dstLen0).Pairwise (· < ·))
    (hpad0 : dstRow0.drop dstLen0 = List.replicate (B - dstLen0) 0)
    (hcard_le : ((dstRow0.take dstLen0).toFinset ∪ refGraftFilterCompSet bagRow inX mapV compId bLen cid).card ≤ B) :
    ∀ k ≤ bLen,
      let r := refGraftFilterCompRowModel bagRow inX mapV compId cid k dstLen0 dstRow0
      r.2.length = B ∧ r.1 ≤ B ∧
      (r.2.take r.1).Pairwise (· < ·) ∧
      r.2.drop r.1 = List.replicate (B - r.1) 0 ∧
      (∀ x, x ∈ r.2.take r.1 ↔ x ∈ dstRow0.take dstLen0 ∨ x ∈ refGraftFilterCompSet bagRow inX mapV compId k cid) ∧
      r.1 = ((dstRow0.take dstLen0).toFinset ∪ refGraftFilterCompSet bagRow inX mapV compId k cid).card := by
  intro k hk
  induction k with
  | zero =>
    dsimp only [refGraftFilterCompRowModel]
    have hnd0 : (dstRow0.take dstLen0).Nodup := hsort0.imp (fun h => ne_of_lt h)
    refine ⟨hB, hlen0, hsort0, hpad0, fun x => by simp [refGraftFilterCompSet], ?_⟩
    simp only [refGraftFilterCompSet, Finset.range_zero, Finset.filter_empty, Finset.image_empty, Finset.union_empty]
    rw [List.toFinset_card_of_nodup hnd0, List.length_take]; wr_omega
  | succ k ih =>
    rcases ih (by wr_omega) with ⟨hr_rlen, hr_len, hr_sort, hr_pad, hr_mem, hr_card⟩
    simp only [refGraftFilterCompRowModel]
    wr_set r := refGraftFilterCompRowModel bagRow inX mapV compId cid k dstLen0 dstRow0
    wr_set v := bagRow.getD k 0
    by_cases hv0 : inX.getD v 0 = 0
    · rw [ite_eq_left_iff.mpr fun h => absurd hv0 h]
      by_cases hvc : compId.getD (mapV.getD v 0 - 1) 0 = cid
      · rw [ite_eq_left_iff.mpr fun h => absurd hvc h]
        have hset_upd : refGraftFilterCompSet bagRow inX mapV compId (k + 1) cid =
            insert v (refGraftFilterCompSet bagRow inX mapV compId k cid) := by
          ext x; unfold refGraftFilterCompSet
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨j, ⟨hj, h1, h2⟩, rfl⟩
            by_cases hjk : j = k
            · subst hjk; exact Or.inl rfl
            · exact Or.inr ⟨j, ⟨by wr_omega, h1, h2⟩, rfl⟩
          · rintro (rfl | ⟨j, ⟨hj, h1, h2⟩, rfl⟩)
            · exact ⟨k, ⟨by wr_omega, hv0, hvc⟩, rfl⟩
            · exact ⟨j, ⟨by wr_omega, h1, h2⟩, rfl⟩
        have hcap : v ∈ r.2.take r.1 ∨ r.1 < r.2.length := by
          by_cases hm : v ∈ r.2.take r.1
          · exact Or.inl hm
          · right
            have hv_not : v ∉ (dstRow0.take dstLen0).toFinset ∪ refGraftFilterCompSet bagRow inX mapV compId k cid := by
              rw [Finset.mem_union, List.mem_toFinset]; intro h; exact hm ((hr_mem v).mpr h)
            have hsub : insert v ((dstRow0.take dstLen0).toFinset ∪ refGraftFilterCompSet bagRow inX mapV compId k cid) ⊆
                (dstRow0.take dstLen0).toFinset ∪ refGraftFilterCompSet bagRow inX mapV compId bLen cid := by
              rw [← Finset.union_insert, ← hset_upd]
              exact Finset.union_subset_union_right
                (Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono hk)))
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hv_not] at hc; wr_omega
        have hcapB : v ∈ r.2.take r.1 ∨ r.1 < B := by rw [← hr_rlen]; exact hcap
        have hins := refGraftInsertSortedModel_props r.1 v r.2 (by wr_omega) hr_sort hcap
        have hpad' := refGraftInsertSortedModel_zeroPad r.1 v B r.2 hr_rlen hr_len hcapB hr_pad
        wr_set ins := refGraftInsertSortedModel r.1 v r.2
        rcases hins with ⟨hins_rlen, hins_len, hins_sort, hins_mem⟩
        have hmem_f : ∀ x, x ∈ ins.2.take ins.1 ↔ x ∈ dstRow0.take dstLen0 ∨ x ∈ refGraftFilterCompSet bagRow inX mapV compId (k + 1) cid := by
          intro x; rw [hins_mem x, hr_mem x, hset_upd, Finset.mem_insert]; tauto
        have hnd : (ins.2.take ins.1).Nodup := hins_sort.imp (fun h => ne_of_lt h)
        have hfin : (ins.2.take ins.1).toFinset = (dstRow0.take dstLen0).toFinset ∪ refGraftFilterCompSet bagRow inX mapV compId (k + 1) cid := by
          ext x; rw [List.mem_toFinset, Finset.mem_union, List.mem_toFinset, hmem_f x]
        have hcard_eq : ins.1 = ((dstRow0.take dstLen0).toFinset ∪ refGraftFilterCompSet bagRow inX mapV compId (k + 1) cid).card := by
          rw [← hfin, List.toFinset_card_of_nodup hnd, List.length_take]; wr_omega
        exact ⟨by rw [hins_rlen, hr_rlen], by wr_omega, hins_sort, hpad', hmem_f, hcard_eq⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h hvc]
        have hset_eq : refGraftFilterCompSet bagRow inX mapV compId (k + 1) cid = refGraftFilterCompSet bagRow inX mapV compId k cid := by
          ext x; unfold refGraftFilterCompSet
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨j, ⟨hj, h1, h2⟩, rfl⟩
            by_cases hjk : j = k
            · subst hjk; exact absurd h2 hvc
            · exact ⟨j, ⟨by wr_omega, h1, h2⟩, rfl⟩
          · rintro ⟨j, ⟨hj, h1, h2⟩, rfl⟩
            exact ⟨j, ⟨by wr_omega, h1, h2⟩, rfl⟩
        rw [hset_eq]; exact ⟨hr_rlen, hr_len, hr_sort, hr_pad, hr_mem, hr_card⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h hv0]
      have hset_eq : refGraftFilterCompSet bagRow inX mapV compId (k + 1) cid = refGraftFilterCompSet bagRow inX mapV compId k cid := by
        ext x; unfold refGraftFilterCompSet
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨j, ⟨hj, h1, h2⟩, rfl⟩
          by_cases hjk : j = k
          · subst hjk; exact absurd h1 hv0
          · exact ⟨j, ⟨by wr_omega, h1, h2⟩, rfl⟩
        · rintro ⟨j, ⟨hj, h1, h2⟩, rfl⟩
          exact ⟨j, ⟨by wr_omega, h1, h2⟩, rfl⟩
      rw [hset_eq]; exact ⟨hr_rlen, hr_len, hr_sort, hr_pad, hr_mem, hr_card⟩

wram_def refGraftFilterCompIntoRow (insSortedP : ℕ)
    (pBagRow, bLen, pInX, pMapV, pCompId, cid, pDst, dstLen) {
  j := 0
  len := dstLen
  while j < bLen {
    v := mem[pBagRow + j]
    xv := mem[pInX + v]
    if xv == 0 {
      uid := mem[pMapV + v] - 1
      c := mem[pCompId + uid]
      if c == cid {
        len := insSortedP(pDst, len, v)
      }
    }
    j := j + 1
  }
  return len
}

structure RefGraftFilterCompRowIn where
  bLen : ℕ
  cid : ℕ
  dstLen0 : ℕ
  bagRow : List ℕ
  inX : List ℕ
  mapV : List ℕ
  compId : List ℕ
  dstRow0 : List ℕ

def refGraftFilterCompRowSpec (ws : ℕ) : Spec RefGraftFilterCompRowIn where
  pre := fun d args =>
    ⨆ (pBagRow : ℕ) (pInX : ℕ) (pMapV : ℕ) (pCompId : ℕ) (pDst : ℕ),
      ⌜args = [pBagRow, d.bLen, pInX, pMapV, pCompId, d.cid, pDst, d.dstLen0] ∧
        d.bLen ≤ d.bagRow.length ∧ d.mapV.length = d.inX.length ∧ d.dstLen0 ≤ d.dstRow0.length ∧
        (d.dstRow0.take d.dstLen0).Pairwise (· < ·) ∧
        d.dstRow0.drop d.dstLen0 = List.replicate (d.dstRow0.length - d.dstLen0) 0 ∧
        (∀ j < d.bLen,
          let v := d.bagRow.getD j 0
          v < d.inX.length ∧
          (d.inX.getD v 0 = 0 → 1 ≤ d.mapV.getD v 0 ∧ d.mapV.getD v 0 - 1 < d.compId.length)) ∧
        ((d.dstRow0.take d.dstLen0).toFinset ∪ refGraftFilterCompSet d.bagRow d.inX d.mapV d.compId d.bLen d.cid).card ≤ d.dstRow0.length ∧
        d.bagRow.length + d.dstRow0.length + 64 < 2 ^ ws⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pInX d.inX * Assn.list pMapV d.mapV *
      Assn.list pCompId d.compId * Assn.list pDst d.dstRow0
  post := fun d args outLen =>
    ⨆ (pBagRow : ℕ) (pInX : ℕ) (pMapV : ℕ) (pCompId : ℕ) (pDst : ℕ),
      let r := refGraftFilterCompRowModel d.bagRow d.inX d.mapV d.compId d.cid d.bLen d.dstLen0 d.dstRow0
      ⌜args = [pBagRow, d.bLen, pInX, pMapV, pCompId, d.cid, pDst, d.dstLen0] ∧ outLen = r.1⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pInX d.inX * Assn.list pMapV d.mapV *
      Assn.list pCompId d.compId * Assn.list pDst r.2

private irreducible_def RefGraftFilterCompRowInv (d : RefGraftFilterCompRowIn)
    (j len : ℕ) (rowCur : List ℕ) : Prop :=
  let r := refGraftFilterCompRowModel d.bagRow d.inX d.mapV d.compId d.cid j d.dstLen0 d.dstRow0
  j ≤ d.bLen ∧ len = r.1 ∧ rowCur = r.2

set_option maxHeartbeats 900000 in
theorem refGraftFilterCompIntoRow_meets {ws : ℕ} {prog : Program} {f insSortedP : ℕ}
    (hp : prog.procs[f]? = some (refGraftFilterCompIntoRow insSortedP))
    (hins : Meets ws prog insSortedP ((refGraftInsertSortedSpec ws).withCost fun d _ => 110 * d.len + 145)) :
    Meets ws prog f ((refGraftFilterCompRowSpec ws).withCost fun d _ =>
      d.bLen * (110 * d.dstRow0.length + 230) + 30) := by
  sep_enter d with hbL hML hdst0 hsort0 hpad0 hvOk hcard_le hws
  sep_words
  have hpB_end : 0 < d.bagRow.length → pBagRow + d.bagRow.length ≤ 2 ^ ws := fun h =>
    hwords (List.ne_nil_of_length_pos h)
  have hpX_end : 0 < d.inX.length → pInX + d.inX.length ≤ 2 ^ ws := fun h =>
    hwords_2 (List.ne_nil_of_length_pos h)
  have hpM_end : 0 < d.mapV.length → pMapV + d.mapV.length ≤ 2 ^ ws := fun h =>
    hwords_3 (List.ne_nil_of_length_pos h)
  have hpC_end : 0 < d.compId.length → pCompId + d.compId.length ≤ 2 ^ ws := fun h =>
    hwords_4 (List.ne_nil_of_length_pos h)
  sep_step -- j := 0
  sep_step -- len := dstLen
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pBagRow, d.bLen, pInX, pMapV, pCompId, d.cid, pDst, d.dstLen0,
       st.1, st.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      RefGraftFilterCompRowInv d st.1 st.2.1 st.2.2.1,
      (d.bLen - st.1) * (110 * d.dstRow0.length + 230) + 12,
      [Assn.list pBagRow d.bagRow, Assn.list pInX d.inX, Assn.list pMapV d.mapV,
       Assn.list pCompId d.compId, Assn.list pDst st.2.2.1]⟩ : SInv))
    (fun st => d.bLen - st.1)
    from (0, d.dstLen0, d.dstRow0, 0, 0, 0, 0)
    with ⟨j, len, rowCur, v0, xv0, uid0, c0⟩
  · rw [RefGraftFilterCompRowInv_def] at hinv
    rcases hinv with ⟨hj_le, hlen_eq, hrow_eq⟩
    have hj_lt : j < d.bLen := by wr_omega
    have hprops := refGraftFilterCompRowModel_props d.bagRow d.inX d.mapV d.compId d.bLen d.cid
      d.dstLen0 d.dstRow0.length d.dstRow0 rfl hdst0 hsort0 hpad0 hcard_le j (by wr_omega)
    rcases hprops with ⟨hr_rlen, hr_len, hr_sort, hr_pad, hr_mem, hr_card⟩
    rw [← hlen_eq] at hr_len hr_sort hr_pad hr_mem hr_card
    rw [← hrow_eq] at hr_rlen hr_sort hr_pad hr_mem
    wr_set vVal := d.bagRow[j]'(by wr_omega)
    have hv_get : d.bagRow.getD j 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    obtain ⟨hv_lt, hv_rest⟩ := hvOk j hj_lt
    rw [hv_get] at hv_lt hv_rest
    wr_set xvVal := d.inX[vVal]'hv_lt
    have hxv_get : d.inX.getD vVal 0 = xvVal := List.getD_eq_getElem _ _ hv_lt
    have hpB_j : pBagRow + j < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
    have hpX_v : pInX + vVal < 2 ^ ws := by have := hpX_end (by wr_omega); wr_omega
    sep_step -- v := mem[pBagRow + j]
    have hv1 : v = vVal := hv; subst hv1
    sep_step -- xv := mem[pInX + v]
    have hxv1 : xv = xvVal := hxv; subst hxv1
    sep_step -- if xv == 0
    · have hxv0 : d.inX.getD vVal 0 = 0 := by rw [hxv_get]; exact hcond_1
      obtain ⟨hmv_pos, hmv_lt⟩ := hv_rest hxv0
      wr_set mvVal := d.mapV[vVal]'(by wr_omega)
      have hmv_get : d.mapV.getD vVal 0 = mvVal := List.getD_eq_getElem _ _ (by wr_omega)
      rw [hmv_get] at hmv_pos hmv_lt
      wr_set cVal := d.compId[mvVal - 1]'hmv_lt
      have hc_get : d.compId.getD (mvVal - 1) 0 = cVal := List.getD_eq_getElem _ _ hmv_lt
      have hpM_v : pMapV + vVal < 2 ^ ws := by have := hpM_end (by wr_omega); wr_omega
      have hpC_u : pCompId + (mvVal - 1) < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
      sep_step -- seq_assoc
      sep_step -- uid := mem[pMapV + v] - 1
      have huid1 : uid = mvVal - 1 := huid; subst huid1
      sep_step -- seq_assoc
      sep_step -- c := mem[pCompId + uid]
      have hc1 : c = cVal := hc; subst hc1
      sep_step -- if c == cid
      · have hvc : d.compId.getD (d.mapV.getD vVal 0 - 1) 0 = d.cid := by rw [hmv_get, hc_get]; exact hcond_2
        have hcap : vVal ∈ rowCur.take len ∨ len < rowCur.length := by
          by_cases hm : vVal ∈ rowCur.take len
          · exact Or.inl hm
          · right
            have hv_not : vVal ∉ (d.dstRow0.take d.dstLen0).toFinset ∪ refGraftFilterCompSet d.bagRow d.inX d.mapV d.compId j d.cid := by
              rw [Finset.mem_union, List.mem_toFinset]; intro h; exact hm ((hr_mem vVal).mpr h)
            have hv_in : vVal ∈ refGraftFilterCompSet d.bagRow d.inX d.mapV d.compId d.bLen d.cid := by
              unfold refGraftFilterCompSet
              exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt,
                by rw [hv_get]; exact hxv0, by rw [hv_get]; exact hvc⟩, hv_get⟩
            have hsub : insert vVal ((d.dstRow0.take d.dstLen0).toFinset ∪ refGraftFilterCompSet d.bagRow d.inX d.mapV d.compId j d.cid) ⊆
                (d.dstRow0.take d.dstLen0).toFinset ∪ refGraftFilterCompSet d.bagRow d.inX d.mapV d.compId d.bLen d.cid := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_union_right _ hv_in
              · exact Finset.union_subset_union_right
                  (Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega)))) hx'
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hv_not] at hc; wr_omega
        sep_step from (RefGraftInsertSortedIn.mk len vVal rowCur)
        have hinv' : RefGraftFilterCompRowInv d (j + 1)
            (refGraftInsertSortedModel len vVal rowCur).1
            (refGraftInsertSortedModel len vVal rowCur).2 := by
          rw [RefGraftFilterCompRowInv_def]; dsimp only [refGraftFilterCompRowModel]
          rw [hv_get, hxv_get, ite_eq_left_iff.mpr fun h => absurd hcond_1 h,
            hmv_get, hc_get, ite_eq_left_iff.mpr fun h => absurd hcond_2 h, ← hlen_eq, ← hrow_eq]
          exact ⟨by wr_omega, rfl, rfl⟩
        sep_step -- j := j + 1
      · sep_step -- skip
        have hinv' : RefGraftFilterCompRowInv d (j + 1) len rowCur := by
          rw [RefGraftFilterCompRowInv_def]; dsimp only [refGraftFilterCompRowModel]
          rw [hv_get, hxv_get, ite_eq_left_iff.mpr fun h => absurd hcond_1 h,
            hmv_get, hc_get, ite_eq_right_iff.mpr fun h => absurd h hcond_2]
          exact ⟨by wr_omega, hlen_eq, hrow_eq⟩
        sep_step -- j := j + 1
    · sep_step -- skip
      have hinv' : RefGraftFilterCompRowInv d (j + 1) len rowCur := by
        rw [RefGraftFilterCompRowInv_def]; dsimp only [refGraftFilterCompRowModel]
        rw [hv_get, hxv_get, ite_eq_right_iff.mpr fun h => absurd h hcond_1]
        exact ⟨by wr_omega, hlen_eq, hrow_eq⟩
      sep_step -- j := j + 1
  · rw [RefGraftFilterCompRowInv_def] at hinv
    rcases hinv with ⟨hj_le, hlen_eq, hrow_eq⟩
    have hj_eq : j = d.bLen := by wr_omega
    subst hj_eq; subst hlen_eq; subst hrow_eq
    sep_step -- return len
  · rw [RefGraftFilterCompRowInv_def]; exact ⟨Nat.zero_le _, rfl, rfl⟩

end RefGraftRowOps

section RefGraftScatterVal

end RefGraftScatterVal

end MinorDecomp.Dyn
