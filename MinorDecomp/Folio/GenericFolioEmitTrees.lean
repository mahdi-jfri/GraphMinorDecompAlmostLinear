module

public import MinorDecomp.Folio.GenericFolioEmitVerts
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Phase 3b of `[KPS, Lemma 8.1]`: branch-tree and joining-edge emission

This file verifies `gfEmitRowTrees_meets` and `gfEmitRowJEdges_meets` on top of
`MinorDecomp.Folio.GenericFolioEmitVerts`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ### Specification and verification of `gfEmitRowTrees` -/

/-- Specification of `gfEmitRowTrees`. -/
def gfEmitRowTreesSpec (w k δ : ℕ) :
    Spec (List ℕ × ℕ × RowSpec k δ × (ℕ → List ℕ) × List ℕ × List ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (tbl, tblPos0, spec, cT, cTTail, joinMat, out0, outPos0, om0) args =>
    let K := k + δ
    ⨆ (tblA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ) (joinMatA : ℕ) (outA : ℕ) (outMeta : ℕ),
    ⌜args = [K, tblA, tblPos0, cTOffA, cTBufA, joinMatA, outA, outPos0, outMeta] ∧
      (∃ tblTail, tbl.drop tblPos0 = encLists spec.constituents ++ tblTail) ∧
      tblPos0 + (encLists spec.constituents).length ≤ tbl.length ∧
      joinMat.length = K * K ∧ om0.length = 2 ∧
      outPos0 + (encLists (emitRowTrees cT joinMat spec)).length ≤ out0.length ∧
      (∀ u < spec.rN,
        ((spec.constituents.getD u []).flatMap cT).length + ((spec.constituents.getD u []).length - 1) < 2 ^ w) ∧
      tbl.length < 2 ^ w ∧ out0.length < 2 ^ w ∧ K * K < 2 ^ w ∧
      joinMatA + K * K < 2 ^ w ∧ outMeta + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tblA tbl *
      Assn.list cTOffA (offsets K cT) *
      Assn.list cTBufA (targets K cT ++ cTTail) *
      Assn.list joinMatA joinMat *
      Assn.list outA out0 *
      Assn.list outMeta om0
  post := fun (tbl, tblPos0, spec, cT, cTTail, joinMat, out0, outPos0, _) args r =>
    let K := k + δ
    let emitted := encLists (emitRowTrees cT joinMat spec)
    ⨆ (tblA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ) (joinMatA : ℕ) (outA : ℕ) (outMeta : ℕ),
    ⌜args = [K, tblA, tblPos0, cTOffA, cTBufA, joinMatA, outA, outPos0, outMeta] ∧ r = 0⌝ *
      Assn.list tblA tbl *
      Assn.list cTOffA (offsets K cT) *
      Assn.list cTBufA (targets K cT ++ cTTail) *
      Assn.list joinMatA joinMat *
      Assn.list outA (out0.take outPos0 ++ emitted ++ out0.drop (outPos0 + emitted.length)) *
      Assn.list outMeta [tblPos0 + (encLists spec.constituents).length, outPos0 + emitted.length]

/-- Step cost of `gfEmitRowTrees`: `O(out_trees + K + 1)`. -/
def gfEmitRowTreesCost (k δ : ℕ) (cT : ℕ → List ℕ) (joinMat : List ℕ) (spec : RowSpec k δ) : ℕ :=
  60 * (encLists (emitRowTrees cT joinMat spec)).length + 260 * (k + δ) + 180

private def emitTreesOuterInv {k δ : ℕ} (spec : RowSpec k δ) (cT : ℕ → List ℕ) (joinMat : List ℕ)
    (out0 : List ℕ) (tblPos0 outPos0 u tblPosC outPosC : ℕ) (outArr : List ℕ) : Prop :=
  let rowItem : List ℕ → List ℕ := fun cs =>
    cs.flatMap cT ++ cs.tail.map fun cj => joinMat.getD (cs.headD 0 * (k + δ) + cj) 0
  let prefTrees := ((spec.constituents.take u).map rowItem).flatMap encList
  u ≤ spec.rN ∧
  tblPosC = tblPos0 + constListOff spec.constituents u ∧
  outPosC = outPos0 + 1 + prefTrees.length ∧
  outArr = (out0.take outPos0 ++ spec.rN :: prefTrees) ++ out0.drop outPosC

private def emitTreesCopyInv (cT : ℕ → List ℕ) (out0 prefTrees cs : List ℕ)
    (outPos0 rN outPosC itemLen j oPos : ℕ) (oArr : List ℕ) : Prop :=
  j ≤ cs.length ∧
  oPos = outPosC + 1 + ((cs.take j).flatMap cT).length ∧
  oArr = (out0.take outPos0 ++ rN :: prefTrees ++ itemLen :: ((cs.take j).flatMap cT)) ++
    out0.drop oPos

private def emitTreesJoinInv (cT : ℕ → List ℕ) (jEdgeFn : ℕ → ℕ) (out0 prefTrees cs : List ℕ)
    (outPos0 rN outPosC itemLen j oPos3 : ℕ) (oArr3 : List ℕ) : Prop :=
  1 ≤ j ∧ j ≤ cs.length ∧
  oPos3 = outPosC + 1 + (cs.flatMap cT).length + (j - 1) ∧
  oArr3 = (out0.take outPos0 ++ rN :: prefTrees ++
    itemLen :: (cs.flatMap cT ++ (cs.tail.take (j - 1)).map jEdgeFn)) ++ out0.drop oPos3

set_option maxHeartbeats 1200000 in
theorem gfEmitRowTrees_meets {w k δ : ℕ} {p : Program} {f copySliceP : ℕ}
    (hp : p.procs[f]? = some (gfEmitRowTrees copySliceP))
    (hcopy : Meets w p copySliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((gfEmitRowTreesSpec w k δ).withCost fun x _ =>
      gfEmitRowTreesCost k δ x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.1) := by
  sep_enter ⟨tbl, tblPos0, spec, cT, cTTail, joinMat, out0, outPos0, om0⟩
    with hdropE htbl_fit hjm_len hom0 hout_fit ht_w htbl_w hout_w hKK_w hjm_fit houtMeta_w hw1
  wr_set K := k + δ
  rcases hdropE with ⟨tblTail, htbl_drop⟩
  have hcs_len : spec.constituents.length = spec.rN := spec.constituents_len
  have hrN_le : spec.rN ≤ K := spec.rN_le
  have hcTOff_len := length_offsets K cT
  have hcTBuf_len := length_targets K cT
  have htblPos0_lt : tblPos0 < tbl.length := by unfold encLists at htbl_fit; simp at htbl_fit; wr_omega
  have houtPos0_lt : outPos0 < out0.length := by unfold encLists at hout_fit; simp at hout_fit; wr_omega
  have hrN_eq : tbl[tblPos0]'htblPos0_lt = spec.rN := by
    have h1 := tbl_getElem_of_drop htbl_drop (idx := 0) (by simp [encLists]) htblPos0_lt
    simpa [encLists, hcs_len] using h1
  sep_words
  have htbl_word : tblA + tbl.length ≤ 2 ^ w :=
    (by assumption : tbl ≠ [] → tblA + tbl.length ≤ 2 ^ w) (List.ne_nil_of_length_pos (by wr_omega))
  sep_step; sep_step; sep_step; sep_step
  have hout_init : out0.set outPos0 (tbl[tblPos0]'htblPos0_lt) =
      (out0.take outPos0 ++ [spec.rN]) ++ out0.drop (outPos0 + 1) := by
    rw [hrN_eq]
    have htl : (out0.take outPos0).length = outPos0 := List.length_take_of_le (by wr_omega)
    have hset := list_set_at_prefix_end (base := out0) (pref := out0.take outPos0)
      (val := spec.rN) (by wr_omega)
    rw [htl, List.take_append_drop] at hset
    exact hset
  let rowItem : List ℕ → List ℕ := fun cs =>
    cs.flatMap cT ++ cs.tail.map fun cj => joinMat.getD (cs.headD 0 * K + cj) 0
  let remEnc : ℕ → ℕ := fun u => (((spec.constituents.drop u).map rowItem).flatMap encList).length
  let remCs : ℕ → ℕ := fun u => ((spec.constituents.drop u).map List.length).sum
  have hremEnc_0 : remEnc 0 = (encLists (emitRowTrees cT joinMat spec)).length - 1 := by
    simp [remEnc, encLists, emitRowTrees, rowItem, K]
  have hremCs_0 : remCs 0 ≤ K := by simpa [remCs] using rowSpec_constituents_sum_le spec
  have hremEnc_split : ∀ u (hu : u < spec.rN),
      remEnc u = 1 + (rowItem (spec.constituents[u]'(by wr_omega))).length + remEnc (u + 1) := by
    intro u hu
    have hd : spec.constituents.drop u = spec.constituents[u]'(by wr_omega) :: spec.constituents.drop (u + 1) :=
      List.drop_eq_getElem_cons (by wr_omega)
    simp only [remEnc, hd, List.map_cons, List.flatMap_cons, List.length_append, encList, List.length_cons]
    wr_omega
  have hremCs_split : ∀ u (hu : u < spec.rN),
      remCs u = (spec.constituents[u]'(by wr_omega)).length + remCs (u + 1) := by
    intro u hu
    have hd : spec.constituents.drop u = spec.constituents[u]'(by wr_omega) :: spec.constituents.drop (u + 1) :=
      List.drop_eq_getElem_cons (by wr_omega)
    simp only [remCs, hd, List.map_cons, List.sum_cons]
  have hrem_pref : ∀ u ≤ spec.rN,
      (((spec.constituents.take u).map rowItem).flatMap encList).length + remEnc u =
        (encLists (emitRowTrees cT joinMat spec)).length - 1 := by
    intro u hu
    have hs : spec.constituents = spec.constituents.take u ++ spec.constituents.drop u :=
      (List.take_append_drop u spec.constituents).symm
    have h1 : (encLists (emitRowTrees cT joinMat spec)).length - 1 =
        ((spec.constituents.map rowItem).flatMap encList).length := by
      simp [encLists, emitRowTrees, rowItem, K]
    rw [h1]; conv_rhs => rw [hs]
    simp [remEnc]
  sep_for (fun u (st : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let outArr := st.1; let tblPosC := st.2.1; let outPosC := st.2.2.1
    ⟨[K, tblA, tblPosC, cTOffA, cTBufA, joinMatA, outA, outPosC, outMeta,
      spec.rN, u, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.2],
     emitTreesOuterInv spec cT joinMat out0 tblPos0 outPos0 u tblPosC outPosC outArr,
     55 * remEnc u + 185 * remCs u + 60 * (spec.rN - u) + 30,
     [Assn.list tblA tbl,
      Assn.list cTOffA (offsets K cT),
      Assn.list cTBufA (targets K cT ++ cTTail),
      Assn.list joinMatA joinMat,
      Assn.list outA outArr,
      Assn.list outMeta om0]⟩) with ⟨outArr, tblPosC, outPosC,
        t_clen, t_c0, t_tTot, t_j, t_c, t_lo, t_len, t_x, t_cj⟩
  · dsimp only
    rw [hrN_eq] at hhi
    rcases hinv with ⟨_, htblC, houtC, houtArr⟩
    have hu_cs : u < spec.constituents.length := by wr_omega
    wr_set cs := spec.constituents[u]'hu_cs
    have hcs_mem : cs ∈ spec.constituents := List.getElem_mem hu_cs
    have hcs_ne : cs ≠ [] := spec.constituents_ne cs hcs_mem
    have hcs_pos : 0 < cs.length := List.length_pos_of_ne_nil hcs_ne
    have hcs_lt : ∀ c ∈ cs, c < K := spec.constituents_lt cs hcs_mem
    have hdrop_u : tbl.drop tblPosC = cs.length :: (cs ++ ((spec.constituents.drop (u + 1)).flatMap encList ++ tblTail)) := by
      rw [htblC, list_drop_add, htbl_drop]
      have hsub : constListOff spec.constituents u ≤ (encLists spec.constituents).length := by
        have h1 := constListOff_succ hu_cs
        have h2 : constListOff spec.constituents (u + 1) ≤ constListOff spec.constituents spec.constituents.length := by
          unfold constListOff
          have hsubL : (spec.constituents.take (u + 1)).Sublist (spec.constituents.take spec.constituents.length) := by
            rw [List.take_length]; exact List.take_sublist _ _
          have := (hsubL.flatMap encList).length_le; wr_omega
        rw [constListOff_end] at h2; wr_omega
      rw [List.drop_append_of_le_length hsub, drop_encLists_take hu_cs]
      simp [List.append_assoc, cs]
    have htbl_step_le : tblPosC + 1 + cs.length ≤ tbl.length := by
      have h1 := constListOff_succ hu_cs
      have h2 : constListOff spec.constituents (u + 1) ≤ (encLists spec.constituents).length := by
        rw [← constListOff_end]; unfold constListOff; rw [List.take_length]
        have := ((List.take_sublist (u + 1) spec.constituents).flatMap encList).length_le; wr_omega
      dsimp only [cs] at *; wr_omega
    have hclen_eq : tbl[tblPosC]'(by wr_omega) = cs.length := by
      have h1 := tbl_getElem_of_drop (pref := [cs.length]) (suf := cs ++ ((spec.constituents.drop (u + 1)).flatMap encList ++ tblTail))
        (by simpa using hdrop_u) (idx := 0) (by simp) (by wr_omega)
      simpa using h1
    have htbl_at : ∀ j (hj : j < cs.length), tbl[tblPosC + 1 + j]'(by wr_omega) = cs[j]'hj := by
      intro j hj
      have h1 := tbl_getElem_of_drop (pref := cs.length :: cs)
        (suf := (spec.constituents.drop (u + 1)).flatMap encList ++ tblTail)
        (by simpa [List.cons_append] using hdrop_u) (idx := 1 + j) (by simp; wr_omega) (by wr_omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1
    have hc0_eq : tbl[tblPosC + 1]'(by wr_omega) = cs.headD 0 := by
      have h1 := htbl_at 0 hcs_pos
      cases hcs : cs with
      | nil => exact absurd hcs hcs_ne
      | cons a t => simpa [hcs] using h1
    have hc0_lt : cs.headD 0 < K := by
      cases hcs : cs with
      | nil => exact absurd hcs hcs_ne
      | cons a t => exact hcs_lt a (hcs ▸ List.mem_cons_self ..)
    have hitem_len : (rowItem cs).length = (cs.flatMap cT).length + (cs.length - 1) := by
      simp [rowItem]
    have htTot_lt_w : (rowItem cs).length < 2 ^ w := by
      rw [hitem_len]
      have := ht_w u hhi
      rwa [List.getD_eq_getElem _ _ hu_cs] at this
    have hout_rem : outPosC + 1 + (rowItem cs).length ≤ out0.length := by
      have h1 := hrem_pref u (by wr_omega); have h2 := hremEnc_split u hhi
      have h3 : (rowItem cs).length = (rowItem (spec.constituents[u]'hu_cs)).length := rfl
      dsimp only [rowItem, K] at h1 h2 h3 houtC hout_fit ⊢; wr_omega
    have houtArr_len : outArr.length = out0.length := by
      rw [houtArr, List.length_append, List.length_append, List.length_take_of_le (by wr_omega),
        List.length_cons, List.length_drop]; wr_omega
    have hfit_tp1 : tblPosC + 1 < 2 ^ w := by wr_omega
    have hfit_tbl1 : tblA + (tblPosC + 1) < 2 ^ w := by wr_omega
    sep_step -- clen
    sep_step -- tblPos := tblPos + 1
    sep_step -- c0 := mem[tbl + tblPos]
    have hc0_r : c0 = cs.headD 0 := by rw [← hc0_eq]; assumption
    subst hc0_r
    sep_step -- tTot := clen - 1
    have htTot_r : tTot = cs.length - 1 := by rw [htTot, hclen_eq]
    subst htTot_r
    -- Inner loop 1: sum `(cT c).length`
    sep_for (fun j (ist : ℕ) =>
      ⟨[K, tblA, tblPosC + 1, cTOffA, cTBufA, joinMatA, outA, outPosC, outMeta,
        spec.rN, u, cs.length, cs.headD 0, (cs.length - 1) + ((cs.take j).flatMap cT).length, j,
        ist, t_lo, t_len, t_x, t_cj],
       j ≤ cs.length,
       35 * (cs.length - j) + 55 * remEnc u + 185 * remCs (u + 1) + 135 * cs.length + 60 * (spec.rN - (u + 1)) + 60,
       [Assn.list tblA tbl,
        Assn.list cTOffA (offsets K cT),
        Assn.list cTBufA (targets K cT ++ cTTail),
        Assn.list joinMatA joinMat,
        Assn.list outA outArr,
        Assn.list outMeta om0]⟩) with t_c1
    · rw [hclen_eq] at hhi_1
      have hc_eq : tbl[tblPosC + 1 + j]'(by wr_omega) = cs[j]'hhi_1 := htbl_at j hhi_1
      have hc_lt : cs[j]'hhi_1 < K := hcs_lt _ (List.getElem_mem hhi_1)
      have hO0 : (offsets K cT)[cs[j]'hhi_1]'(by wr_omega) = start cT (cs[j]'hhi_1) := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD cT (by wr_omega)]
      have hO1 : (offsets K cT)[cs[j]'hhi_1 + 1]'(by wr_omega) = start cT (cs[j]'hhi_1) + (cT (cs[j]'hhi_1)).length := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD cT (by wr_omega), start_succ]
      have hsum_succ : ((cs.take (j + 1)).flatMap cT).length = ((cs.take j).flatMap cT).length + (cT (cs[j]'hhi_1)).length := by
        rw [List.take_succ_eq_append_getElem hhi_1, List.flatMap_append, List.flatMap_singleton, List.length_append]
      have hsum_le : ((cs.take (j + 1)).flatMap cT).length ≤ (cs.flatMap cT).length :=
        ((List.take_sublist (j + 1) cs).flatMap cT).length_le
      have hfit_tj : tblA + (tblPosC + 1) + j < 2 ^ w := by wr_omega
      sep_step -- c
      have hc_r : c = cs[j]'hhi_1 := by rw [hc, ← hc_eq]; congr 1; wr_omega
      subst hc_r
      sep_step -- tTot := tTot + ...
    · -- Write `tTot` to `outBuf[outPos]`, increment `outPos`
      rw [hclen_eq, List.take_length]
      have htTot_eq : cs.length - 1 + (cs.flatMap cT).length = (rowItem cs).length := by wr_omega
      have hout_lt_arr : outPosC < outArr.length := by wr_omega
      sep_step -- mem[outBuf + outPos] := tTot
      sep_step -- outPos := outPos + 1
      wr_set prefTrees := ((spec.constituents.take u).map rowItem).flatMap encList
      have hout_after_len :
          outArr.set outPosC (cs.length - 1 + (cs.flatMap cT).length) =
            (out0.take outPos0 ++ spec.rN :: prefTrees ++ [(rowItem cs).length]) ++
              out0.drop (outPosC + 1) := by
        have hplen : (out0.take outPos0 ++ spec.rN :: prefTrees).length = outPosC := by
          simp [List.length_take_of_le (by wr_omega : outPos0 ≤ out0.length), houtC]; wr_omega
        rw [htTot_eq, houtArr, ← hplen, list_set_at_prefix_end (by wr_omega), hplen]
      -- Inner loop 2: copy each `cT (cs[j])`
      let remT : ℕ → ℕ := fun j => ((cs.drop j).flatMap cT).length
      have hremT_0 : remT 0 = (cs.flatMap cT).length := by simp [remT]
      have hremT_split : ∀ j (hj : j < cs.length), remT j = (cT (cs[j]'hj)).length + remT (j + 1) := by
        intro j hj
        dsimp only [remT]
        rw [List.drop_eq_getElem_cons hj, List.flatMap_cons, List.length_append]
      have hremT_add : ∀ j ≤ cs.length, ((cs.take j).flatMap cT).length + remT j = (cs.flatMap cT).length := by
        intro j hj
        have hs : cs = cs.take j ++ cs.drop j := (List.take_append_drop j cs).symm
        conv_rhs => rw [hs]
        simp [remT]
      sep_for (fun j (ist : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let oArr := ist.1; let oPos := ist.2.1
        ⟨[K, tblA, tblPosC + 1, cTOffA, cTBufA, joinMatA, outA, oPos, outMeta,
          spec.rN, u, cs.length, cs.headD 0, (rowItem cs).length, j,
          ist.2.2.1, ist.2.2.2.1, ist.2.2.2.2.1, ist.2.2.2.2.2, t_cj],
         emitTreesCopyInv cT out0 prefTrees cs outPos0 spec.rN outPosC (rowItem cs).length j oPos oArr,
         50 * remT j + 60 * (cs.length - j) + 60 * cs.length + 55 * remEnc (u + 1) + 185 * remCs (u + 1) + 60 * (spec.rN - (u + 1)) + 55,
         [Assn.list tblA tbl,
          Assn.list cTOffA (offsets K cT),
          Assn.list cTBufA (targets K cT ++ cTTail),
          Assn.list joinMatA joinMat,
          Assn.list outA oArr,
          Assn.list outMeta om0]⟩) with ⟨oArr, oPos, t_c2, t_lo2, t_len2, t_x2⟩
      · rcases hinv_1 with ⟨_, hoPos_eq, hoArr_eq⟩
        have hc_eq : tbl[tblPosC + 1 + j]'(by wr_omega) = cs[j]'hhi_1 := htbl_at j hhi_1
        have hc_lt : cs[j]'hhi_1 < K := hcs_lt _ (List.getElem_mem hhi_1)
        have hO0 : (offsets K cT)[cs[j]'hhi_1]'(by wr_omega) = start cT (cs[j]'hhi_1) := by
          rw [← List.getD_eq_getElem _ 0, offsets_getD cT (by wr_omega)]
        have hO1 : (offsets K cT)[cs[j]'hhi_1 + 1]'(by wr_omega) = start cT (cs[j]'hhi_1) + (cT (cs[j]'hhi_1)).length := by
          rw [← List.getD_eq_getElem _ 0, offsets_getD cT (by wr_omega), start_succ]
        have hsm := start_mono cT (show cs[j]'hhi_1 + 1 ≤ K by wr_omega)
        have hss := start_succ cT (cs[j]'hhi_1)
        have hsum_succ : ((cs.take (j + 1)).flatMap cT).length = ((cs.take j).flatMap cT).length + (cT (cs[j]'hhi_1)).length := by
          rw [List.take_succ_eq_append_getElem hhi_1, List.flatMap_append, List.flatMap_singleton, List.length_append]
        have hrem_j := hremT_add j (by wr_omega)
        have hrem_sp := hremT_split j hhi_1
        have hoArr_len : oArr.length = out0.length := by
          rw [hoArr_eq, List.length_append, List.length_append, List.length_append,
            List.length_take_of_le (by wr_omega), List.length_cons, List.length_cons, List.length_drop]
          wr_omega
        have hfit_tj : tblA + (tblPosC + 1) + j < 2 ^ w := by wr_omega
        sep_step -- c
        have hc_r : c = cs[j]'hhi_1 := by rw [hc, ← hc_eq]; congr 1; wr_omega
        subst hc_r
        sep_step -- lo
        have hlo_r : lo = start cT (cs[j]'hhi_1) := by rwa [← hO0]
        subst hlo_r
        sep_step -- len
        have hlen_r : len = (cT (cs[j]'hhi_1)).length := by rw [hO1] at hlen; wr_omega
        subst hlen_r
        sep_step from (targets K cT ++ cTTail, oArr, start cT (cs[j]'hhi_1), oPos, (cT (cs[j]'hhi_1)).length)
        sep_step -- outPos := outPos + len
        unfold emitTreesCopyInv; refine ⟨by wr_omega, by wr_omega, ?_⟩
        wr_set bigPref := out0.take outPos0 ++ spec.rN :: prefTrees ++ (rowItem cs).length :: ((cs.take j).flatMap cT)
        have hbig_len : bigPref.length = oPos := by
          simp only [bigPref, List.length_append, List.length_take_of_le (by wr_omega : outPos0 ≤ out0.length),
            List.length_cons]; wr_omega
        have hslice := gf_targets_slice_eq (K := K) (f := cT) (tail := cTTail) hc_lt
        rw [hoArr_eq, ← hbig_len, list_copySlice_prefix_end, hslice, hbig_len]
        simp only [bigPref, List.take_succ_eq_append_getElem hhi_1, List.flatMap_append,
          List.flatMap_singleton, List.append_assoc, List.cons_append]
      · -- Inner loop 3: emit joining edges `joinMat[c0 * K + cs[j]]` for `j in 1 .. cs.length`
        rcases hinv_1 with ⟨_, hoPos_eq, hoArr_eq⟩
        rw [List.take_length] at hoPos_eq hoArr_eq
        let jEdgeFn : ℕ → ℕ := fun cj => joinMat.getD (cs.headD 0 * K + cj) 0
        sep_for (fun j (ist : List ℕ × ℕ × ℕ) =>
          let oArr3 := ist.1; let oPos3 := ist.2.1
          ⟨[K, tblA, tblPosC + 1, cTOffA, cTBufA, joinMatA, outA, oPos3, outMeta,
            spec.rN, u, cs.length, cs.headD 0, (rowItem cs).length, j,
            t_c2, t_lo2, t_len2, t_x2, ist.2.2],
           emitTreesJoinInv cT jEdgeFn out0 prefTrees cs outPos0 spec.rN outPosC (rowItem cs).length j oPos3 oArr3,
           35 * (cs.length - j) + 55 * remEnc (u + 1) + 185 * remCs (u + 1) + 60 * (spec.rN - (u + 1)) + 40,
           [Assn.list tblA tbl,
            Assn.list cTOffA (offsets K cT),
            Assn.list cTBufA (targets K cT ++ cTTail),
            Assn.list joinMatA joinMat,
            Assn.list outA oArr3,
            Assn.list outMeta om0]⟩) with ⟨oArr3, oPos3, t_cj3⟩
        · rcases hinv_1 with ⟨hj1, _, hoPos3_eq, hoArr3_eq⟩
          have hcj_eq : tbl[tblPosC + 1 + j]'(by wr_omega) = cs[j]'hhi_1 := htbl_at j hhi_1
          have hcj_lt : cs[j]'hhi_1 < K := hcs_lt _ (List.getElem_mem hhi_1)
          have hidx_lt : cs.headD 0 * K + cs[j]'hhi_1 < K * K := by
            have h1 : (cs.headD 0 + 1) * K ≤ K * K := Nat.mul_le_mul_right K (by wr_omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
          have hoArr3_len : oArr3.length = out0.length := by
            rw [hoArr3_eq, List.length_append, List.length_append, List.length_append,
              List.length_take_of_le (by wr_omega), List.length_cons, List.length_cons,
              List.length_append, List.length_map, List.length_take_of_le (by simp; wr_omega), List.length_drop]
            wr_omega
          have hfit_tj : tblA + (tblPosC + 1) + j < 2 ^ w := by wr_omega
          have hfit_jm : joinMatA + cs.headD 0 * K + cs[j]'hhi_1 < 2 ^ w := by wr_omega
          sep_step -- cj := mem[tbl + tblPos + j]
          have hcj_r : cj = cs[j]'hhi_1 := by rw [hcj, ← hcj_eq]; congr 1; wr_omega
          subst hcj_r
          sep_step -- mem[outBuf + outPos] := mem[joinMat + c0 * K + cj]
          sep_step -- outPos := outPos + 1
          · unfold emitTreesJoinInv; refine ⟨by wr_omega, by wr_omega, by wr_omega, ?_⟩
            wr_set bigP3 := out0.take outPos0 ++ spec.rN :: prefTrees ++
              (rowItem cs).length :: (cs.flatMap cT ++ (cs.tail.take (j - 1)).map jEdgeFn)
            have hbig3_len : bigP3.length = oPos3 := by
              simp only [bigP3, List.length_append, List.length_take_of_le (by wr_omega : outPos0 ≤ out0.length),
                List.length_cons, List.length_map, List.length_take_of_le (by simp; wr_omega : j - 1 ≤ cs.tail.length)]
              wr_omega
            have hj_tail : j - 1 < cs.tail.length := by rw [List.length_tail]; wr_omega
            have htail_at : cs.tail[j - 1]'hj_tail = cs[j]'hhi_1 := by
              rw [List.getElem_tail]; congr 1; wr_omega
            have hnext_tail : (cs.tail.take j).map jEdgeFn =
                (cs.tail.take (j - 1)).map jEdgeFn ++ [joinMat[cs.headD 0 * K + cs[j]'hhi_1]'(by wr_omega)] := by
              have h1 : j = (j - 1) + 1 := by wr_omega
              conv_lhs => rw [h1]
              rw [List.take_succ_eq_append_getElem hj_tail, List.map_append, List.map_singleton, htail_at]
              simp only [jEdgeFn, List.getD_eq_getElem joinMat 0 (by rw [hjm_len]; exact hidx_lt)]
            rw [hoArr3_eq, ← hbig3_len, list_set_at_prefix_end (by wr_omega), hbig3_len,
              show j + 1 - 1 = j by wr_omega, hnext_tail]
            simp only [bigP3, List.append_assoc, List.cons_append]
        · -- Exit inner loop 3: `tblPos := tblPos + clen`
          rcases hinv_1 with ⟨_, _, hoPos3_eq, hoArr3_eq⟩
          have htake_tail : cs.tail.take (cs.length - 1) = cs.tail :=
            List.take_of_length_le (by simp)
          rw [htake_tail] at hoArr3_eq
          sep_step -- tblPos := tblPos + clen
          unfold emitTreesOuterInv
          have hpref_next : ((spec.constituents.take (u + 1)).map rowItem).flatMap encList =
              prefTrees ++ (rowItem cs).length :: rowItem cs := by
            rw [List.take_succ_eq_append_getElem hu_cs, List.map_append, List.flatMap_append,
              List.map_singleton, List.flatMap_singleton]
            rfl
          have htp_next : tblPosC + 1 + cs.length = tblPos0 + constListOff spec.constituents (u + 1) := by
            rw [htblC, constListOff_succ hu_cs]; dsimp only [cs]; wr_omega
          refine ⟨by wr_omega, htp_next, by rw [hpref_next, List.length_append, List.length_cons, hitem_len]; wr_omega, ?_⟩
          rw [hoArr3_eq, hpref_next]
          simp only [rowItem, jEdgeFn, K, List.append_assoc, List.cons_append]
        · unfold emitTreesJoinInv; refine ⟨le_refl 1, hcs_pos, by wr_omega, ?_⟩
          simp [hoArr_eq]
      · have h1 := hremEnc_split u hhi; have h2 := hremCs_split u hhi
        have h3 : (rowItem cs).length = (rowItem (spec.constituents[u]'hu_cs)).length := rfl
        rw [← h3] at h1; rw [hremT_0]; dsimp only [cs] at *; push_cast; wr_omega
      · unfold emitTreesCopyInv
        refine ⟨Nat.zero_le _, by simp, ?_⟩
        simpa [List.append_assoc] using hout_after_len
    · have h1 := hremEnc_split u hhi; have h2 := hremCs_split u hhi
      have h3 : (rowItem cs).length = (rowItem (spec.constituents[u]'hu_cs)).length := rfl
      rw [← h3] at h1; rw [hclen_eq]; dsimp only [cs] at *; push_cast; wr_omega
  · -- Exit outer loop: write `(tblPos, outPos)` to `outMeta`, return 0!
    rw [hrN_eq] at hinv
    rcases hinv with ⟨_, htblC, houtC, houtArr⟩
    rw [← hcs_len, constListOff_end] at htblC
    rw [← hcs_len, List.take_length] at houtC houtArr
    have hom_eq : om0 = [om0.getD 0 0, om0.getD 1 0] := by
      cases hc : om0 with
      | nil => rw [hc] at hom0; simp at hom0
      | cons a rest =>
        cases hr : rest with
        | nil => rw [hc, hr] at hom0; simp at hom0
        | cons b tl =>
          cases htl : tl with
          | nil => rfl
          | cons c u => rw [hc, hr, htl] at hom0; simp at hom0
    have hem_eq : spec.constituents.length :: ((spec.constituents.map rowItem).flatMap encList) =
        encLists (emitRowTrees cT joinMat spec) := by
      simp [encLists, emitRowTrees, rowItem, K]
    have houtC_eq : outPosC = outPos0 + (encLists (emitRowTrees cT joinMat spec)).length := by
      rw [houtC, ← hem_eq, List.length_cons]; dsimp only [rowItem, K] at *; wr_omega
    have houtArr_fin : outArr = out0.take outPos0 ++ encLists (emitRowTrees cT joinMat spec) ++
        out0.drop (outPos0 + (encLists (emitRowTrees cT joinMat spec)).length) := by
      rw [houtArr, hem_eq, houtC_eq]
    sep_apply (congrArg (Assn.list outMeta) hom_eq)
    sep_step; sep_step
    sep_apply (congrArg (Assn.list outA) houtArr_fin)
    sep_apply (congrArg (Assn.list outMeta) (show [tblPosC, outPosC] =
      [tblPos0 + (encLists spec.constituents).length, outPos0 + (encLists (emitRowTrees cT joinMat spec)).length] by
      rw [htblC, houtC_eq]))
    refine SE.ret (EvalsTo.const (by wr_omega)) (by rfl : (((Expr.const 0).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    sep_exists tblA, cTOffA, cTBufA, joinMatA, outA, outMeta
  · unfold gfEmitRowTreesCost
    have hrem0 := hremEnc_0
    have hcs0 := hremCs_0
    have hpos_em : 1 ≤ (encLists (emitRowTrees cT joinMat spec)).length := by simp [encLists]
    dsimp only [K] at *; rw [hrN_eq]; push_cast; wr_omega
  · unfold emitTreesOuterInv
    refine ⟨Nat.zero_le _, by rw [constListOff_zero], by simp, ?_⟩
    simp [hout_init]

/-! ### Specification and verification of `gfEmitRowJEdges` -/

/-- Specification of `gfEmitRowJEdges`. -/
def gfEmitRowJEdgesSpec (w k δ : ℕ) :
    Spec (List ℕ × ℕ × RowSpec k δ × List ℕ × List ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (tbl, tblPos0, spec, headRest, joinMat, out0, outPos0, om0) args =>
    let K := k + δ
    let heads := spec.constituents.map fun cs => cs.headD 0
    ⨆ (tblA : ℕ) (headA : ℕ) (joinMatA : ℕ) (outA : ℕ) (outMeta : ℕ),
    ⌜args = [K, tblA, tblPos0, headA, joinMatA, outA, outPos0, outMeta] ∧
      (∃ tblTail, tbl.drop tblPos0 =
        (spec.rEdges.length :: spec.rEdges.flatMap (fun e => [e.1, e.2])) ++ tblTail) ∧
      tblPos0 + 1 + 2 * spec.rEdges.length ≤ tbl.length ∧
      joinMat.length = K * K ∧ om0.length = 2 ∧
      outPos0 + 1 + spec.rEdges.length ≤ out0.length ∧
      tbl.length < 2 ^ w ∧ out0.length < 2 ^ w ∧ K * K < 2 ^ w ∧
      joinMatA + K * K < 2 ^ w ∧ outMeta + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tblA tbl *
      Assn.list headA (heads ++ headRest) *
      Assn.list joinMatA joinMat *
      Assn.list outA out0 *
      Assn.list outMeta om0
  post := fun (tbl, tblPos0, spec, headRest, joinMat, out0, outPos0, _) args r =>
    let K := k + δ
    let heads := spec.constituents.map fun cs => cs.headD 0
    let emitted := encList (emitRowJEdges joinMat spec)
    ⨆ (tblA : ℕ) (headA : ℕ) (joinMatA : ℕ) (outA : ℕ) (outMeta : ℕ),
    ⌜args = [K, tblA, tblPos0, headA, joinMatA, outA, outPos0, outMeta] ∧ r = 0⌝ *
      Assn.list tblA tbl *
      Assn.list headA (heads ++ headRest) *
      Assn.list joinMatA joinMat *
      Assn.list outA (out0.take outPos0 ++ emitted ++ out0.drop (outPos0 + emitted.length)) *
      Assn.list outMeta [tblPos0 + 1 + 2 * spec.rEdges.length, outPos0 + emitted.length]

/-- Step cost of `gfEmitRowJEdges`: `O(rM + 1)`. -/
def gfEmitRowJEdgesCost {k δ : ℕ} (spec : RowSpec k δ) : ℕ :=
  65 * spec.rEdges.length + 80

private def emitJEdgesInv {k δ : ℕ} (spec : RowSpec k δ) (joinMat out0 : List ℕ)
    (outPos0 j : ℕ) (outArr : List ℕ) : Prop :=
  let K := k + δ
  let jFn : ℕ × ℕ → ℕ := fun e =>
    joinMat.getD ((spec.constituents.getD e.1 []).headD 0 * K + (spec.constituents.getD e.2 []).headD 0) 0
  j ≤ spec.rEdges.length ∧
  outArr = (out0.take outPos0 ++ spec.rEdges.length :: ((spec.rEdges.take j).map jFn)) ++
    out0.drop (outPos0 + 1 + j)

theorem gfEmitRowJEdges_meets {w k δ : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some gfEmitRowJEdges) :
    Meets w p f ((gfEmitRowJEdgesSpec w k δ).withCost fun x _ =>
      gfEmitRowJEdgesCost x.2.2.1) := by
  sep_enter ⟨tbl, tblPos0, spec, headRest, joinMat, out0, outPos0, om0⟩
    with hdropE htbl_fit hjm_len hom0 hout_fit htbl_w hout_w hKK_w hjm_fit houtMeta_w hw1
  wr_set K := k + δ
  wr_set heads := spec.constituents.map fun cs => cs.headD 0
  rcases hdropE with ⟨tblTail, htbl_drop⟩
  have hheads_len : heads.length = spec.rN := by simp [heads, spec.constituents_len]
  have hrM_eq : tbl[tblPos0]'(by wr_omega) = spec.rEdges.length := by
    have h1 := tbl_getElem_of_drop (pref := [spec.rEdges.length])
      (suf := spec.rEdges.flatMap (fun e => [e.1, e.2]) ++ tblTail)
      (by simpa using htbl_drop) (idx := 0) (by simp) (by wr_omega)
    simpa using h1
  have hflat_len : ∀ es : List (ℕ × ℕ), (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
    intro es; induction es with
    | nil => simp
    | cons a t ih => simp [ih]; wr_omega
  have hflat_at : ∀ (j : ℕ) (hj : j < spec.rEdges.length),
      tbl[tblPos0 + 1 + 2 * j]'(by wr_omega) = (spec.rEdges[j]'hj).1 ∧
      tbl[tblPos0 + 1 + 2 * j + 1]'(by wr_omega) = (spec.rEdges[j]'hj).2 := by
    intro j hj
    have hsplit : spec.rEdges = spec.rEdges.take j ++ (spec.rEdges[j]'hj :: spec.rEdges.drop (j + 1)) := by
      rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    have hd_j : tbl.drop (tblPos0 + 1 + 2 * j) =
        [(spec.rEdges[j]'hj).1, (spec.rEdges[j]'hj).2] ++
          ((spec.rEdges.drop (j + 1)).flatMap (fun e => [e.1, e.2]) ++ tblTail) := by
      rw [show tblPos0 + 1 + 2 * j = tblPos0 + (1 + 2 * j) by wr_omega, list_drop_add, htbl_drop,
        list_drop_add, List.cons_append, List.drop_succ_cons, List.drop_zero]
      have hlen_t : ((spec.rEdges.take j).flatMap fun e => [e.1, e.2]).length = 2 * j := by
        rw [hflat_len, List.length_take_of_le (by wr_omega)]
      rw [List.drop_append_of_le_length (by rw [hflat_len]; wr_omega)]
      conv_lhs => arg 1; arg 2; rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons, ← hlen_t, List.drop_append_of_le_length (le_refl _),
        List.drop_length, List.nil_append]
      simp
    have h1 := tbl_getElem_of_drop hd_j (idx := 0) (by simp) (by wr_omega)
    have h2 := tbl_getElem_of_drop hd_j (idx := 1) (by simp) (by wr_omega)
    exact ⟨by simpa using h1, by simpa using h2⟩
  sep_words
  have htbl_word : tblA + tbl.length ≤ 2 ^ w :=
    (by assumption : tbl ≠ [] → tblA + tbl.length ≤ 2 ^ w) (List.ne_nil_of_length_pos (by wr_omega))
  sep_step -- rM
  sep_step -- tblPos := tblPos + 1
  sep_step -- mem[outBuf + outPos] := rM
  sep_step -- outPos := outPos + 1
  have hout_init : out0.set outPos0 (tbl[tblPos0]'(by wr_omega)) =
      (out0.take outPos0 ++ [spec.rEdges.length]) ++ out0.drop (outPos0 + 1) := by
    rw [hrM_eq]
    have htl : (out0.take outPos0).length = outPos0 := List.length_take_of_le (by wr_omega)
    have hset := list_set_at_prefix_end (base := out0) (pref := out0.take outPos0)
      (val := spec.rEdges.length) (by wr_omega)
    rw [htl, List.take_append_drop] at hset
    exact hset
  let jFn : ℕ × ℕ → ℕ := fun e =>
    joinMat.getD ((spec.constituents.getD e.1 []).headD 0 * K + (spec.constituents.getD e.2 []).headD 0) 0
  sep_for (fun j (ist : List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let outArr := ist.1
    ⟨[K, tblA, tblPos0 + 1 + 2 * j, headA, joinMatA, outA, outPos0 + 1 + j, outMeta,
      spec.rEdges.length, j, ist.2.1, ist.2.2.1, ist.2.2.2.1, ist.2.2.2.2],
     emitJEdgesInv spec joinMat out0 outPos0 j outArr,
     50 * (spec.rEdges.length - j) + 25,
     [Assn.list tblA tbl,
      Assn.list headA (heads ++ headRest),
      Assn.list joinMatA joinMat,
      Assn.list outA outArr,
      Assn.list outMeta om0]⟩) with ⟨outArr, t_u, t_v, t_cu, t_cv⟩
  · rw [hrM_eq] at hhi
    rcases hinv with ⟨hj_le, houtArr⟩
    change outArr = (out0.take outPos0 ++ spec.rEdges.length :: ((spec.rEdges.take j).map jFn)) ++
      out0.drop (outPos0 + 1 + j) at houtArr
    wr_set e := spec.rEdges[j]'hhi
    have he_lt := spec.rEdges_lt e (List.getElem_mem hhi)
    have hfat := hflat_at j hhi
    have hcs_len : spec.constituents.length = spec.rN := spec.constituents_len
    have hu_lt : e.1 < spec.rN := Nat.lt_trans he_lt.1 he_lt.2
    have hv_lt : e.2 < spec.rN := he_lt.2
    have hhead_u : (heads ++ headRest)[e.1]'(by simp [hheads_len]; wr_omega) = (spec.constituents.getD e.1 []).headD 0 := by
      rw [List.getElem_append_left (by rw [hheads_len]; exact hu_lt)]
      simp only [heads, List.getElem_map, List.getD_eq_getElem spec.constituents [] (by rw [hcs_len]; exact hu_lt)]
    have hhead_v : (heads ++ headRest)[e.2]'(by simp [hheads_len]; wr_omega) = (spec.constituents.getD e.2 []).headD 0 := by
      rw [List.getElem_append_left (by rw [hheads_len]; exact hv_lt)]
      simp only [heads, List.getElem_map, List.getD_eq_getElem spec.constituents [] (by rw [hcs_len]; exact hv_lt)]
    have hcu_lt : (spec.constituents.getD e.1 []).headD 0 < K := by
      have hmem : spec.constituents.getD e.1 [] ∈ spec.constituents := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
      generalize hce : spec.constituents.getD e.1 [] = cs at hmem ⊢
      cases cs with
      | nil => exact absurd rfl (spec.constituents_ne _ hmem)
      | cons a t => exact spec.constituents_lt _ hmem a (List.mem_cons_self ..)
    have hcv_lt : (spec.constituents.getD e.2 []).headD 0 < K := by
      have hmem : spec.constituents.getD e.2 [] ∈ spec.constituents := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
      generalize hce : spec.constituents.getD e.2 [] = cs at hmem ⊢
      cases cs with
      | nil => exact absurd rfl (spec.constituents_ne _ hmem)
      | cons a t => exact spec.constituents_lt _ hmem a (List.mem_cons_self ..)
    have hjm_idx_lt : (spec.constituents.getD e.1 []).headD 0 * K + (spec.constituents.getD e.2 []).headD 0 < K * K := by
      have h1 : ((spec.constituents.getD e.1 []).headD 0 + 1) * K ≤ K * K := Nat.mul_le_mul_right K (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have houtArr_len : outArr.length = out0.length := by
      rw [houtArr, List.length_append, List.length_append, List.length_take_of_le (by wr_omega),
        List.length_cons, List.length_map, List.length_take_of_le (by wr_omega), List.length_drop]; wr_omega
    have hfit_tp : tblPos0 + 1 + 2 * j + 1 < 2 ^ w := by wr_omega
    have hfit_tbl1 : tblA + (tblPos0 + 1 + 2 * j) + 1 < 2 ^ w := by wr_omega
    have hfit_jm : joinMatA + (spec.constituents.getD e.1 []).headD 0 * K + (spec.constituents.getD e.2 []).headD 0 < 2 ^ w := by wr_omega
    sep_step -- u
    have hu_r : u = e.1 := by rw [hu, ← hfat.1]
    subst hu_r
    sep_step -- v
    have hv_r : v = e.2 := by rw [hv, ← hfat.2]; congr 1; wr_omega
    subst hv_r
    sep_step -- tblPos := tblPos + 2
    sep_step -- cu
    have hcu_r : cu = (spec.constituents.getD e.1 []).headD 0 := by rw [← hhead_u]; assumption
    subst hcu_r
    sep_step -- cv
    have hcv_r : cv = (spec.constituents.getD e.2 []).headD 0 := by rw [← hhead_v]; assumption
    subst hcv_r
    sep_step -- mem[outBuf + outPos] := mem[joinMat + cu * K + cv]
    sep_step -- outPos := outPos + 1
    · unfold emitJEdgesInv; refine ⟨by wr_omega, ?_⟩
      wr_set bigP := out0.take outPos0 ++ spec.rEdges.length :: ((spec.rEdges.take j).map jFn)
      have hbig_len : bigP.length = outPos0 + 1 + j := by
        simp only [bigP, List.length_append, List.length_take_of_le (by wr_omega : outPos0 ≤ out0.length),
          List.length_cons, List.length_map, List.length_take_of_le (by wr_omega : j ≤ spec.rEdges.length)]
        wr_omega
      rw [houtArr, ← hbig_len, list_set_at_prefix_end (by wr_omega), hbig_len,
        List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton]
      have hget_jm : joinMat.getD ((spec.constituents.getD e.1 []).headD 0 * (k + δ) + (spec.constituents.getD e.2 []).headD 0) 0 =
          joinMat[(spec.constituents.getD e.1 []).headD 0 * (k + δ) + (spec.constituents.getD e.2 []).headD 0]'(by dsimp only [K] at hjm_idx_lt hjm_len; rw [hjm_len]; exact hjm_idx_lt) :=
        List.getD_eq_getElem joinMat 0 (by dsimp only [K] at hjm_idx_lt hjm_len; rw [hjm_len]; exact hjm_idx_lt)
      simp only [bigP, jFn, e, K, List.append_assoc, List.cons_append, Nat.add_assoc]
      rw [hget_jm]
  · rw [hrM_eq] at hinv
    rcases hinv with ⟨_, houtArr⟩
    change outArr = (out0.take outPos0 ++ spec.rEdges.length :: ((spec.rEdges.take spec.rEdges.length).map jFn)) ++
      out0.drop (outPos0 + 1 + spec.rEdges.length) at houtArr
    rw [List.take_length] at houtArr
    have hom_eq : om0 = [om0.getD 0 0, om0.getD 1 0] := by
      cases hc : om0 with
      | nil => rw [hc] at hom0; simp at hom0
      | cons a rest =>
        cases hr : rest with
        | nil => rw [hc, hr] at hom0; simp at hom0
        | cons b tl =>
          cases htl : tl with
          | nil => rfl
          | cons c u => rw [hc, hr, htl] at hom0; simp at hom0
    have hem_eq : spec.rEdges.length :: spec.rEdges.map jFn = encList (emitRowJEdges joinMat spec) := by
      simp [encList, emitRowJEdges, jFn, K]
    have hem_len : (encList (emitRowJEdges joinMat spec)).length = 1 + spec.rEdges.length := by
      simp [encList, emitRowJEdges]; wr_omega
    have houtArr_fin : outArr = out0.take outPos0 ++ encList (emitRowJEdges joinMat spec) ++
        out0.drop (outPos0 + (encList (emitRowJEdges joinMat spec)).length) := by
      rw [houtArr, hem_eq, hem_len, Nat.add_assoc]
    rw [hrM_eq]
    sep_apply (congrArg (Assn.list outMeta) hom_eq)
    sep_step; sep_step
    sep_apply (congrArg (Assn.list outA) houtArr_fin)
    sep_apply (congrArg (Assn.list outMeta) (show [tblPos0 + 1 + 2 * spec.rEdges.length, outPos0 + 1 + spec.rEdges.length] =
      [tblPos0 + 1 + 2 * spec.rEdges.length, outPos0 + (encList (emitRowJEdges joinMat spec)).length] by
      rw [hem_len, Nat.add_assoc outPos0]))
    refine SE.ret (EvalsTo.const (by wr_omega)) (by rfl : (((Expr.const 0).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    sep_exists tblA, headA, joinMatA, outA, outMeta
  · unfold gfEmitRowJEdgesCost; rw [hrM_eq]; push_cast; wr_omega
  · unfold emitJEdgesInv; refine ⟨Nat.zero_le _, ?_⟩
    simp [hout_init]


end

end MinorDecomp
