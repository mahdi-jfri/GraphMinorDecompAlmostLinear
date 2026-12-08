module

public import MinorDecomp.Wall.Claim13ASpiderCore
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Spider-Forest Extension (`spiderExtend`, Cases 1–4 of `[RS95, (9.4)]`)

This file implements and verifies `spiderExtend`, executing Cases 1–4 of `[RS95, (9.4)]` from an
escape path `vs` in `pathBuf` on the concrete `SpiderMem` forest representation, matching
`rawForestCase1`, `rawForestCase2`, `rawForestCase3`, and `rawForestCase4` verbatim.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

namespace MinorDecomp.Wall

/-! ## 1. Pure `SpiderMem` Preservation Lemmas for Cases 1–4 -/

private lemma spiderMem_case1 {n k cap maxSlots : ℕ}
    {pathBuf vs fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ}
    {F : List RawSpider}
    (hMem : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    (hvs2 : 2 ≤ vs.length) (hvs_le : vs.length ≤ n) (hvs_lt : ∀ v ∈ vs, v < n)
    (hPB_vs : ∀ t (ht : t < vs.length), pathBuf.getD t 0 = vs[t]'ht)
    (hF_lt_k : F.length < k) (hns_room : fMeta.getD 1 0 + 1 ≤ maxSlots) :
    let sc0 := F.length
    let ns0 := fMeta.getD 1 0
    let y0 := vs.headD 0
    let endV0 := vs.getLastD 0
    SpiderMem n k cap maxSlots
      ((fMeta.set 0 (sc0 + 1)).set 1 (ns0 + 1))
      (sKind.set sc0 0) sCenter (sDeg.set sc0 1)
      (sSlot.set (sc0 * cap) ns0) (leafCnt.set sc0 2)
      ((leafTbl.set (sc0 * cap) y0).set (sc0 * cap + 1) endV0)
      (rayLen.set ns0 vs.length)
      (copySlicePrefix pathBuf rayBuf 0 (ns0 * n) vs.length)
      (rawForestCase1 F vs) := by
  intro sc0 ns0 y0 endV0
  have hmlen := hMem.meta_len
  have hKlen := hMem.sKind_len
  have hClen := hMem.sCenter_len
  have hDlen := hMem.sDeg_len
  have hSlen := hMem.sSlot_len
  have hLClen := hMem.leafCnt_len
  have hLTlen := hMem.leafTbl_len
  have hRLlen := hMem.rayLen_len
  have hRBlen := hMem.rayBuf_len
  have hcap := hMem.cap_eq
  have hsc_cap_lt : sc0 * cap + 1 < k * cap := by
    have h1 : (sc0 + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hns_n_le : ns0 * n + vs.length ≤ maxSlots * n := by
    have h1 : (ns0 + 1) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hRB1_len : (copySlicePrefix pathBuf rayBuf 0 (ns0 * n) vs.length).length = maxSlots * n := by
    rw [length_copySlicePrefix, hRBlen]
  have hfMeta1_len : (fMeta.set 0 (sc0 + 1)).length = 2 := by simp [hmlen]
  have hLT1_len : (leafTbl.set (sc0 * cap) y0).length = k * cap := by simp [hLTlen]
  refine ⟨hcap, by simp [hfMeta1_len], by simp [hKlen], hClen, by simp [hDlen],
    by simp [hSlen], by simp [hLClen], by simp [hLT1_len], by simp [hRLlen], hRB1_len,
    ?_, by simp [rawForestCase1]; wr_omega, ?_, ?_⟩
  · rw [getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]; simp [rawForestCase1, sc0]
  · rw [getD_set_self (by wr_omega)]; wr_omega
  · intro j' hj'
    simp only [rawForestCase1, List.length_append, List.length_singleton] at hj'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj'_lt | rfl
    · simp only [rawForestCase1, List.getElem_append_left hj'_lt]
      have hrep' := hMem.spider_rep j' hj'_lt
      have hne : j' ≠ sc0 := by wr_omega
      cases hFj' : F[j']'hj'_lt with
      | two L =>
        rw [hFj'] at hrep'
        rcases hrep' with ⟨hK', hD', hLC', hL2, hLn, hLlt, hlt0, hlt1, hsl', hrl', hbuf'⟩
        have hlt_ns : sSlot.getD (j' * cap + 0) 0 * n + L.length ≤ ns0 * n := by
          have h1 : (sSlot.getD (j' * cap + 0) 0 + 1) * n ≤ ns0 * n :=
            Nat.mul_le_mul_right n (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
        have hsl_eq : (sSlot.set (sc0 * cap) ns0).getD (j' * cap + 0) 0 =
            sSlot.getD (j' * cap + 0) 0 :=
          getD_set_ne (by
            have h0 := @row_index_ne_of_ne j' sc0 cap 0 0 hne (by wr_omega) (by wr_omega); wr_omega)
        refine ⟨by rw [getD_set_ne hne]; exact hK', by rw [getD_set_ne hne]; exact hD',
          by rw [getD_set_ne hne]; exact hLC', hL2, hLn, hLlt,
          by rw [getD_set_ne (@row_index_ne_of_ne j' sc0 cap 0 1 hne (by wr_omega) (by wr_omega)),
              getD_set_ne (by
                have h0 := @row_index_ne_of_ne j' sc0 cap 0 0 hne (by wr_omega) (by wr_omega); wr_omega)]; exact hlt0,
          by rw [getD_set_ne (@row_index_ne_of_ne j' sc0 cap 1 1 hne (by wr_omega) (by wr_omega)),
              getD_set_ne (by
                have h0 := @row_index_ne_of_ne j' sc0 cap 1 0 hne (by wr_omega) (by wr_omega); wr_omega)]; exact hlt1,
          by rw [hsl_eq, getD_set_self (by wr_omega)]; wr_omega,
          by rw [hsl_eq, getD_set_ne (by wr_omega)]; exact hrl',
          fun t ht => ?_⟩
        rw [hsl_eq, getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
          ite_eq_right_iff.mpr (fun h => by wr_omega)]
        exact hbuf' t ht
      | many c' rs2 =>
        rw [hFj'] at hrep'
        rcases hrep' with ⟨hK', hC', hD', hLC', h3', hrc', hrays'⟩
        refine ⟨by rw [getD_set_ne hne]; exact hK', hC',
          by rw [getD_set_ne hne]; exact hD', by rw [getD_set_ne hne]; exact hLC',
          h3', hrc', fun q hq => ?_⟩
        rcases hrays' q hq with ⟨hR2, hRn, hRlt, hltq, hsl', hrl', hbuf'⟩
        have hlt_ns : sSlot.getD (j' * cap + q) 0 * n + (rs2[q]'hq).length ≤ ns0 * n := by
          have h1 : (sSlot.getD (j' * cap + q) 0 + 1) * n ≤ ns0 * n :=
            Nat.mul_le_mul_right n (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
        have hsl_eq : (sSlot.set (sc0 * cap) ns0).getD (j' * cap + q) 0 =
            sSlot.getD (j' * cap + q) 0 :=
          getD_set_ne (by
            have h0 := @row_index_ne_of_ne j' sc0 cap q 0 hne (by wr_omega) (by wr_omega); wr_omega)
        refine ⟨hR2, hRn, hRlt,
          by rw [getD_set_ne (@row_index_ne_of_ne j' sc0 cap q 1 hne (by wr_omega) (by wr_omega)),
              getD_set_ne (by
                have h0 := @row_index_ne_of_ne j' sc0 cap q 0 hne (by wr_omega) (by wr_omega); wr_omega)]; exact hltq,
          by rw [hsl_eq, getD_set_self (by wr_omega)]; wr_omega,
          by rw [hsl_eq, getD_set_ne (by wr_omega)]; exact hrl',
          fun t ht => ?_⟩
        rw [hsl_eq, getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
          ite_eq_right_iff.mpr (fun h => by wr_omega)]
        exact hbuf' t ht
    · simp only [rawForestCase1, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      dsimp only [sc0] at hsc_cap_lt hfMeta1_len hLT1_len ⊢
      refine ⟨getD_set_self (by wr_omega), getD_set_self (by wr_omega), getD_set_self (by wr_omega),
        hvs2, hvs_le, hvs_lt,
        by rw [getD_set_ne (by wr_omega), show F.length * cap + 0 = F.length * cap from Nat.add_zero _,
            getD_set_self (by wr_omega)],
        getD_set_self (by wr_omega),
        by rw [show F.length * cap + 0 = F.length * cap from Nat.add_zero _,
            getD_set_self (by wr_omega), getD_set_self (by wr_omega)]; wr_omega,
        by rw [show F.length * cap + 0 = F.length * cap from Nat.add_zero _,
            getD_set_self (by wr_omega), getD_set_self (by wr_omega)],
        fun t ht => ?_⟩
      rw [show F.length * cap + 0 = F.length * cap from Nat.add_zero _,
        getD_set_self (by wr_omega), getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
        ite_eq_left_iff.mpr (fun h => (h ⟨by wr_omega, by wr_omega⟩).elim)]
      have hsub : 0 + (ns0 * n + t - ns0 * n) = t := by wr_omega
      rw [hsub, hPB_vs t ht]

private lemma spiderMem_case2 {n k cap maxSlots j0 pos0 : ℕ}
    {L pathBuf vs fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ}
    {F : List RawSpider}
    (hMem : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    (hj : j0 < F.length) (hFj : F[j0]'hj = RawSpider.two L)
    (hpos_lt : pos0 < L.length) (hpos_int : 0 < pos0 ∧ pos0 + 1 < L.length)
    (hy_Lpos : vs.headD 0 = L[pos0]'hpos_lt)
    (hvs2 : 2 ≤ vs.length) (hvs_le : vs.length ≤ n) (hvs_lt : ∀ v ∈ vs, v < n)
    (hPB_vs : ∀ t (ht : t < vs.length), pathBuf.getD t 0 = vs[t]'ht)
    (h3cap : 3 ≤ cap) (hns_room : fMeta.getD 1 0 + 3 ≤ maxSlots) :
    let oldSl0 := sSlot.getD (j0 * cap + 0) 0
    let ns0 := fMeta.getD 1 0
    let y0 := vs.headD 0
    let endV0 := vs.getLastD 0
    let rayBuf1 := copyWithinRevPrefix rayBuf rayBuf (oldSl0 * n) (pos0 + 1) (ns0 * n) (pos0 + 1)
    let rayBuf2 := copySlicePrefix rayBuf1 rayBuf1 (oldSl0 * n + pos0) ((ns0 + 1) * n) (L.length - pos0)
    let rayBuf3 := copySlicePrefix pathBuf rayBuf2 0 ((ns0 + 2) * n) vs.length
    SpiderMem n k cap maxSlots
      (fMeta.set 1 (ns0 + 3))
      (sKind.set j0 1) (sCenter.set j0 y0) (sDeg.set j0 3)
      (((sSlot.set (j0 * cap) ns0).set (j0 * cap + 1) (ns0 + 1)).set (j0 * cap + 2) (ns0 + 2))
      (leafCnt.set j0 3) (leafTbl.set (j0 * cap + 2) endV0)
      (((rayLen.set ns0 (pos0 + 1)).set (ns0 + 1) (L.length - pos0)).set (ns0 + 2) vs.length)
      rayBuf3 (rawForestCase2 F j0 pos0 L vs) := by
  intro oldSl0 ns0 y0 endV0 rayBuf1 rayBuf2 rayBuf3
  have hmlen := hMem.meta_len
  have hKlen := hMem.sKind_len
  have hClen := hMem.sCenter_len
  have hDlen := hMem.sDeg_len
  have hSlen := hMem.sSlot_len
  have hLClen := hMem.leafCnt_len
  have hLTlen := hMem.leafTbl_len
  have hRLlen := hMem.rayLen_len
  have hRBlen := hMem.rayBuf_len
  have hj_k : j0 < k := lt_of_lt_of_le hj hMem.sCount_le
  have hrep := hMem.spider_rep j0 hj
  rw [hFj] at hrep; dsimp only at hrep
  rcases hrep with ⟨_, hDj, hLCj, hL2, hLn, hLlt, hlt0, hlt1, hsl_lt, hrl_eq, hbuf_L⟩
  have hrow2_lt : j0 * cap + 2 < k * cap := by
    have h1 : (j0 + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hold_le_ns : oldSl0 * n + L.length ≤ ns0 * n := by
    have h1 : (oldSl0 + 1) * n ≤ ns0 * n := Nat.mul_le_mul_right n (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hns0_le : ns0 * n + (pos0 + 1) ≤ maxSlots * n := by
    have h1 : (ns0 + 1) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hns01 : (ns0 + 1) * n = ns0 * n + n := by ring
  have hns12 : (ns0 + 2) * n = (ns0 + 1) * n + n := by ring
  have hns1_le : (ns0 + 1) * n + (L.length - pos0) ≤ maxSlots * n := by
    have h1 : (ns0 + 2) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
    wr_omega
  have hns2_le : (ns0 + 2) * n + vs.length ≤ maxSlots * n := by
    have h1 : (ns0 + 3) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
    have h2 : (ns0 + 3) * n = (ns0 + 2) * n + n := by ring
    wr_omega
  have hRB1_len : rayBuf1.length = maxSlots * n := by rw [length_copyWithinRevPrefix, hRBlen]
  have hRB2_len : rayBuf2.length = maxSlots * n := by rw [length_copySlicePrefix, hRB1_len]
  have hRB3_len : rayBuf3.length = maxSlots * n := by rw [length_copySlicePrefix, hRB2_len]
  have hRB3_pres : ∀ sl < ns0, ∀ t < n, rayBuf3.getD (sl * n + t) 0 = rayBuf.getD (sl * n + t) 0 := by
    intro sl hsl t ht
    have hlt_ns : sl * n + t < ns0 * n := by
      have h1 : (sl + 1) * n ≤ ns0 * n := Nat.mul_le_mul_right n (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    dsimp only [rayBuf3]
    rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega), ite_eq_right_iff.mpr (fun h => by wr_omega)]
    dsimp only [rayBuf2]
    rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega), ite_eq_right_iff.mpr (fun h => by wr_omega)]
    dsimp only [rayBuf1]
    rw [getD_copyWithinRevPrefix _ _ _ _ _ _ _ (by wr_omega), ite_eq_right_iff.mpr (fun h => by wr_omega)]
  wr_set sSlotA := sSlot.set (j0 * cap) ns0
  wr_set sSlotB := sSlotA.set (j0 * cap + 1) (ns0 + 1)
  wr_set sSlotC := sSlotB.set (j0 * cap + 2) (ns0 + 2)
  have hSA_len : sSlotA.length = k * cap := by simp [sSlotA, hSlen]
  have hSB_len : sSlotB.length = k * cap := by simp [sSlotB, hSA_len]
  have hSC_len : sSlotC.length = k * cap := by simp [sSlotC, hSB_len]
  wr_set rayLenA := rayLen.set ns0 (pos0 + 1)
  wr_set rayLenB := rayLenA.set (ns0 + 1) (L.length - pos0)
  wr_set rayLenC := rayLenB.set (ns0 + 2) vs.length
  have hRLA_len : rayLenA.length = maxSlots := by simp [rayLenA, hRLlen]
  have hRLB_len : rayLenB.length = maxSlots := by simp [rayLenB, hRLA_len]
  have hRLC_len : rayLenC.length = maxSlots := by simp [rayLenC, hRLB_len]
  wr_set R0 := (L.take (pos0 + 1)).reverse
  wr_set R1 := L.drop pos0
  have hR0_len : R0.length = pos0 + 1 := by simp [R0]; wr_omega
  have hR1_len : R1.length = L.length - pos0 := by simp [R1]
  refine ⟨hMem.cap_eq, by simp [hmlen], by simp [hKlen], by simp [hClen], by simp [hDlen],
    hSC_len, by simp [hLClen], by simp [hLTlen], hRLC_len, hRB3_len,
    ?_, by simp [rawForestCase2, hMem.sCount_le], ?_, ?_⟩
  · rw [getD_set_ne (by wr_omega)]; simp only [rawForestCase2, List.length_set]; exact hMem.sCount_eq
  · rw [getD_set_self (by wr_omega)]; wr_omega
  · intro j' hj'
    simp only [rawForestCase2, List.length_set] at hj'
    by_cases hjj : j' = j0
    · subst j'
      simp only [rawForestCase2, List.getElem_set_self]
      refine ⟨getD_set_self (by wr_omega), ?_, getD_set_self (by wr_omega),
        getD_set_self (by wr_omega), le_rfl, h3cap, ?_⟩
      · rw [getD_set_self (by wr_omega), List.getD_eq_getElem _ _ hpos_lt, ← hy_Lpos]
      · intro q hq
        simp only [List.length_cons, List.length_nil] at hq
        have hq012 : q = 0 ∨ q = 1 ∨ q = 2 := by wr_omega
        rcases hq012 with rfl | rfl | rfl
        · simp only [List.getElem_cons_zero]
          have hR0_l : (L.take (pos0 + 1)).reverse.length = pos0 + 1 := by simp; wr_omega
          have hR0_last : (L.take (pos0 + 1)).reverse.getLastD 0 = L.headD 0 := by
            rw [list_getLastD_reverse (by simp; wr_omega), list_headD_eq_getElem0 (by simp; wr_omega)]
            simp only [List.getElem_take]
            exact (list_headD_eq_getElem0 (by wr_omega)).symm
          have hsl0 : sSlotC.getD (j0 * cap + 0) 0 = ns0 := by
            dsimp only [sSlotC, sSlotB, sSlotA]
            rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega),
              show j0 * cap + 0 = j0 * cap from Nat.add_zero _, getD_set_self (by wr_omega)]
          have hrl0 : rayLenC.getD ns0 0 = (L.take (pos0 + 1)).reverse.length := by
            dsimp only [rayLenC, rayLenB, rayLenA]
            rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]; exact hR0_l.symm
          refine ⟨by rw [hR0_l]; wr_omega, by rw [hR0_l]; wr_omega,
            fun v hv => hLlt v (List.mem_of_mem_take (List.mem_reverse.mp hv)),
            by rw [getD_set_ne (by wr_omega), hlt0, hR0_last],
            by rw [hsl0, getD_set_self (by wr_omega)]; wr_omega,
            by rw [hsl0]; exact hrl0,
            fun t ht => ?_⟩
          rw [hR0_l] at ht
          rw [hsl0]
          dsimp only [rayBuf3]
          rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega), ite_eq_right_iff.mpr (fun h => by wr_omega)]
          dsimp only [rayBuf2]
          rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega), ite_eq_right_iff.mpr (fun h => by wr_omega)]
          dsimp only [rayBuf1]
          rw [getD_copyWithinRevPrefix _ _ _ _ _ _ _ (by wr_omega),
            ite_eq_left_iff.mpr (fun h => (h ⟨by wr_omega, by wr_omega⟩).elim)]
          have hsub : ns0 * n + t - ns0 * n = t := by wr_omega
          rw [hsub, hbuf_L (pos0 + 1 - 1 - t) (by wr_omega)]
          simp only [List.getElem_reverse, List.length_take, List.getElem_take]
          congr 1; wr_omega
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have hR1_l : (L.drop pos0).length = L.length - pos0 := by simp
          have hR1_last : (L.drop pos0).getLastD 0 = L.getLastD 0 := by
            rw [list_getLastD_eq_getElem (by wr_omega),
              list_getLastD_eq_getElem (by wr_omega)]
            simp only [List.length_drop, List.getElem_drop]
            congr 1; wr_omega
          have hsl1 : sSlotC.getD (j0 * cap + 1) 0 = ns0 + 1 := by
            dsimp only [sSlotC, sSlotB]
            rw [getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]
          have hrl1 : rayLenC.getD (ns0 + 1) 0 = (L.drop pos0).length := by
            dsimp only [rayLenC, rayLenB]
            rw [getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]; exact hR1_l.symm
          refine ⟨by rw [hR1_l]; wr_omega, by rw [hR1_l]; wr_omega,
            fun v hv => hLlt v (List.mem_of_mem_drop hv),
            by rw [getD_set_ne (by wr_omega), hlt1, hR1_last],
            by rw [hsl1, getD_set_self (by wr_omega)]; wr_omega,
            by rw [hsl1]; exact hrl1,
            fun t ht => ?_⟩
          rw [hR1_l] at ht
          rw [hsl1]
          dsimp only [rayBuf3]
          rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega), ite_eq_right_iff.mpr (fun h => by wr_omega)]
          dsimp only [rayBuf2]
          rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
            ite_eq_left_iff.mpr (fun h => (h ⟨by wr_omega, by wr_omega⟩).elim)]
          have hsub : (ns0 + 1) * n + t - (ns0 + 1) * n = t := by wr_omega
          rw [hsub]
          dsimp only [rayBuf1]
          rw [getD_copyWithinRevPrefix _ _ _ _ _ _ _ (by wr_omega),
            ite_eq_right_iff.mpr (fun h => by wr_omega)]
          have hadd : oldSl0 * n + pos0 + t = oldSl0 * n + (pos0 + t) := by wr_omega
          rw [hadd, hbuf_L (pos0 + t) (by wr_omega)]
          simp only [List.getElem_drop]
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have hsl2 : sSlotC.getD (j0 * cap + 2) 0 = ns0 + 2 := by
            dsimp only [sSlotC]; exact getD_set_self (by wr_omega)
          have hrl2 : rayLenC.getD (ns0 + 2) 0 = vs.length := by
            dsimp only [rayLenC]; exact getD_set_self (by wr_omega)
          refine ⟨hvs2, hvs_le, hvs_lt,
            getD_set_self (by wr_omega),
            by rw [hsl2, getD_set_self (by wr_omega)]; wr_omega,
            by rw [hsl2]; exact hrl2,
            fun t ht => ?_⟩
          rw [hsl2]
          dsimp only [rayBuf3]
          rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
            ite_eq_left_iff.mpr (fun h => (h ⟨by wr_omega, by wr_omega⟩).elim)]
          have hsub : 0 + ((ns0 + 2) * n + t - (ns0 + 2) * n) = t := by wr_omega
          rw [hsub, hPB_vs t ht]
    · simp only [rawForestCase2, List.getElem_set_ne (Ne.symm hjj)]
      have hrep' := hMem.spider_rep j' hj'
      cases hFj' : F[j']'hj' with
      | two L2 =>
        rw [hFj'] at hrep'
        rcases hrep' with ⟨hK', hD', hLC', hL2', hLn', hLlt', hlt0', hlt1', hsl', hrl', hbuf'⟩
        have hsl_eq : sSlotC.getD (j' * cap + 0) 0 = sSlot.getD (j' * cap + 0) 0 := by
          dsimp only [sSlotC, sSlotB, sSlotA]
          rw [getD_set_ne (@row_index_ne_of_ne j' j0 cap 0 2 hjj (by wr_omega) (by wr_omega)),
            getD_set_ne (@row_index_ne_of_ne j' j0 cap 0 1 hjj (by wr_omega) (by wr_omega)),
            getD_set_ne (by
              have h0 := @row_index_ne_of_ne j' j0 cap 0 0 hjj (by wr_omega) (by wr_omega); wr_omega)]
        refine ⟨by rw [getD_set_ne hjj]; exact hK', by rw [getD_set_ne hjj]; exact hD',
          by rw [getD_set_ne hjj]; exact hLC', hL2', hLn', hLlt',
          by rw [getD_set_ne (@row_index_ne_of_ne j' j0 cap 0 2 hjj (by wr_omega) (by wr_omega))]; exact hlt0',
          by rw [getD_set_ne (@row_index_ne_of_ne j' j0 cap 1 2 hjj (by wr_omega) (by wr_omega))]; exact hlt1',
          by rw [hsl_eq, getD_set_self (by wr_omega)]; wr_omega,
          by rw [hsl_eq]; dsimp only [rayLenC, rayLenB, rayLenA]
             rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega), getD_set_ne (by wr_omega)]; exact hrl',
          fun t ht => by rw [hsl_eq, hRB3_pres _ hsl' t (by wr_omega)]; exact hbuf' t ht⟩
      | many c' rs2 =>
        rw [hFj'] at hrep'
        rcases hrep' with ⟨hK', hC', hD', hLC', h3', hrc', hrays'⟩
        refine ⟨by rw [getD_set_ne hjj]; exact hK', by rw [getD_set_ne hjj]; exact hC',
          by rw [getD_set_ne hjj]; exact hD', by rw [getD_set_ne hjj]; exact hLC',
          h3', hrc', fun q hq => ?_⟩
        rcases hrays' q hq with ⟨hR2, hRn, hRlt, hltq, hsl', hrl', hbuf'⟩
        have hsl_eq : sSlotC.getD (j' * cap + q) 0 = sSlot.getD (j' * cap + q) 0 := by
          dsimp only [sSlotC, sSlotB, sSlotA]
          rw [getD_set_ne (@row_index_ne_of_ne j' j0 cap q 2 hjj (by wr_omega) (by wr_omega)),
            getD_set_ne (@row_index_ne_of_ne j' j0 cap q 1 hjj (by wr_omega) (by wr_omega)),
            getD_set_ne (by
              have h0 := @row_index_ne_of_ne j' j0 cap q 0 hjj (by wr_omega) (by wr_omega); wr_omega)]
        refine ⟨hR2, hRn, hRlt,
          by rw [getD_set_ne (@row_index_ne_of_ne j' j0 cap q 2 hjj (by wr_omega) (by wr_omega))]; exact hltq,
          by rw [hsl_eq, getD_set_self (by wr_omega)]; wr_omega,
          by rw [hsl_eq]; dsimp only [rayLenC, rayLenB, rayLenA]
             rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega), getD_set_ne (by wr_omega)]; exact hrl',
          fun t ht => by rw [hsl_eq, hRB3_pres _ hsl' t (by wr_omega)]; exact hbuf' t ht⟩

private lemma spiderMem_case3 {n k cap maxSlots j0 c : ℕ}
    {rs : List (List ℕ)}
    {pathBuf vs fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ}
    {F : List RawSpider}
    (hMem : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    (hj : j0 < F.length) (hFj : F[j0]'hj = RawSpider.many c rs)
    (hrs_lt_cap : rs.length < cap)
    (hvs2 : 2 ≤ vs.length) (hvs_le : vs.length ≤ n) (hvs_lt : ∀ v ∈ vs, v < n)
    (hPB_vs : ∀ t (ht : t < vs.length), pathBuf.getD t 0 = vs[t]'ht)
    (hns_room : fMeta.getD 1 0 + 1 ≤ maxSlots) :
    let ns0 := fMeta.getD 1 0
    let endV0 := vs.getLastD 0
    SpiderMem n k cap maxSlots
      (fMeta.set 1 (ns0 + 1))
      sKind sCenter (sDeg.set j0 (rs.length + 1))
      (sSlot.set (j0 * cap + rs.length) ns0) (leafCnt.set j0 (rs.length + 1))
      (leafTbl.set (j0 * cap + rs.length) endV0)
      (rayLen.set ns0 vs.length)
      (copySlicePrefix pathBuf rayBuf 0 (ns0 * n) vs.length)
      (rawForestCase3 F j0 c rs vs) := by
  intro ns0 endV0
  have hmlen := hMem.meta_len
  have hKlen := hMem.sKind_len
  have hClen := hMem.sCenter_len
  have hDlen := hMem.sDeg_len
  have hSlen := hMem.sSlot_len
  have hLClen := hMem.leafCnt_len
  have hLTlen := hMem.leafTbl_len
  have hRLlen := hMem.rayLen_len
  have hRBlen := hMem.rayBuf_len
  have hj_k : j0 < k := lt_of_lt_of_le hj hMem.sCount_le
  have hrep := hMem.spider_rep j0 hj
  rw [hFj] at hrep; dsimp only at hrep
  rcases hrep with ⟨hKj, hCj, hDj, hLCj, h3, hrscap, hrays⟩
  have hrow_d : j0 * cap + rs.length < k * cap := by
    have h1 : (j0 + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hns_n_le : ns0 * n + vs.length ≤ maxSlots * n := by
    have h1 : (ns0 + 1) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hRB1_len : (copySlicePrefix pathBuf rayBuf 0 (ns0 * n) vs.length).length = maxSlots * n := by
    rw [length_copySlicePrefix, hRBlen]
  refine ⟨hMem.cap_eq, by simp [hmlen], hKlen, hClen, by simp [hDlen],
    by simp [hSlen], by simp [hLClen], by simp [hLTlen], by simp [hRLlen], hRB1_len,
    ?_, by simp [rawForestCase3, hMem.sCount_le], ?_, ?_⟩
  · rw [getD_set_ne (by wr_omega)]; simp only [rawForestCase3, List.length_set]; exact hMem.sCount_eq
  · rw [getD_set_self (by wr_omega)]; wr_omega
  · intro j' hj'
    simp only [rawForestCase3, List.length_set] at hj'
    by_cases hjj : j' = j0
    · subst j'
      simp only [rawForestCase3, List.getElem_set_self]
      refine ⟨hKj, hCj, by rw [getD_set_self (by wr_omega)]; simp,
        by rw [getD_set_self (by wr_omega)]; simp, by simp; wr_omega, by simp; wr_omega, ?_⟩
      intro q hq
      simp only [List.length_append, List.length_singleton] at hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq_lt | rfl
      · simp only [List.getElem_append_left hq_lt]
        rcases hrays q hq_lt with ⟨hR2, hRn, hRlt, hltq, hsl', hrl', hbuf'⟩
        have hsl_lt_ns : sSlot.getD (j0 * cap + q) 0 < ns0 := hsl'
        have hlt_ns : sSlot.getD (j0 * cap + q) 0 * n + (rs[q]'hq_lt).length ≤ ns0 * n := by
          have h1 : (sSlot.getD (j0 * cap + q) 0 + 1) * n ≤ ns0 * n :=
            Nat.mul_le_mul_right n (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
        have hsl_q : (sSlot.set (j0 * cap + rs.length) ns0).getD (j0 * cap + q) 0 =
            sSlot.getD (j0 * cap + q) 0 := getD_set_ne (by wr_omega)
        refine ⟨hR2, hRn, hRlt,
          by rw [getD_set_ne (by wr_omega)]; exact hltq,
          by rw [hsl_q, getD_set_self (by wr_omega)]; wr_omega,
          by rw [hsl_q, getD_set_ne (by wr_omega)]; exact hrl',
          fun t ht => ?_⟩
        rw [hsl_q, getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
          ite_eq_right_iff.mpr (fun h => by wr_omega)]
        exact hbuf' t ht
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        refine ⟨hvs2, hvs_le, hvs_lt,
          getD_set_self (by wr_omega),
          by rw [getD_set_self (by wr_omega), getD_set_self (by wr_omega)]; wr_omega,
          by rw [getD_set_self (by wr_omega), getD_set_self (by wr_omega)],
          fun t ht => ?_⟩
        rw [getD_set_self (by wr_omega), getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
          ite_eq_left_iff.mpr (fun h => (h ⟨by wr_omega, by wr_omega⟩).elim)]
        have hsub : 0 + (ns0 * n + t - ns0 * n) = t := by wr_omega
        rw [hsub, hPB_vs t ht]
    · simp only [rawForestCase3, List.getElem_set_ne (Ne.symm hjj)]
      have hrep' := hMem.spider_rep j' hj'
      cases hFj' : F[j']'hj' with
      | two L2 =>
        rw [hFj'] at hrep'
        rcases hrep' with ⟨hK', hD', hLC', hL2, hLn', hLlt', hlt0', hlt1', hsl', hrl', hbuf'⟩
        have hsl_lt_ns : sSlot.getD (j' * cap + 0) 0 < ns0 := hsl'
        have hlt_ns : sSlot.getD (j' * cap + 0) 0 * n + L2.length ≤ ns0 * n := by
          have h1 : (sSlot.getD (j' * cap + 0) 0 + 1) * n ≤ ns0 * n :=
            Nat.mul_le_mul_right n (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
        have hsl_eq : (sSlot.set (j0 * cap + rs.length) ns0).getD (j' * cap + 0) 0 =
            sSlot.getD (j' * cap + 0) 0 :=
          getD_set_ne (@row_index_ne_of_ne j' j0 cap 0 rs.length hjj (by have := hMem.cap_eq; wr_omega) hrs_lt_cap)
        refine ⟨hK', by rw [getD_set_ne hjj]; exact hD', by rw [getD_set_ne hjj]; exact hLC',
          hL2, hLn', hLlt',
          by rw [getD_set_ne (@row_index_ne_of_ne j' j0 cap 0 rs.length hjj (by have := hMem.cap_eq; wr_omega) hrs_lt_cap)]; exact hlt0',
          by rw [getD_set_ne (@row_index_ne_of_ne j' j0 cap 1 rs.length hjj (by have := hMem.cap_eq; wr_omega) hrs_lt_cap)]; exact hlt1',
          by rw [hsl_eq, getD_set_self (by wr_omega)]; wr_omega,
          by rw [hsl_eq, getD_set_ne (by wr_omega)]; exact hrl',
          fun t ht => by
            rw [hsl_eq, getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
              ite_eq_right_iff.mpr (fun h => by wr_omega)]
            exact hbuf' t ht⟩
      | many c' rs2 =>
        rw [hFj'] at hrep'
        rcases hrep' with ⟨hK', hC', hD', hLC', h3', hrc', hrays'⟩
        refine ⟨hK', hC', by rw [getD_set_ne hjj]; exact hD',
          by rw [getD_set_ne hjj]; exact hLC', h3', hrc', fun q hq => ?_⟩
        rcases hrays' q hq with ⟨hR2, hRn, hRlt, hltq, hsl', hrl', hbuf'⟩
        have hsl_lt_ns : sSlot.getD (j' * cap + q) 0 < ns0 := hsl'
        have hlt_ns : sSlot.getD (j' * cap + q) 0 * n + (rs2[q]'hq).length ≤ ns0 * n := by
          have h1 : (sSlot.getD (j' * cap + q) 0 + 1) * n ≤ ns0 * n :=
            Nat.mul_le_mul_right n (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
        have hsl_eq : (sSlot.set (j0 * cap + rs.length) ns0).getD (j' * cap + q) 0 =
            sSlot.getD (j' * cap + q) 0 :=
          getD_set_ne (@row_index_ne_of_ne j' j0 cap q rs.length hjj (by wr_omega) hrs_lt_cap)
        refine ⟨hR2, hRn, hRlt,
          by rw [getD_set_ne (@row_index_ne_of_ne j' j0 cap q rs.length hjj (by wr_omega) hrs_lt_cap)]; exact hltq,
          by rw [hsl_eq, getD_set_self (by wr_omega)]; wr_omega,
          by rw [hsl_eq, getD_set_ne (by wr_omega)]; exact hrl',
          fun t ht => by
            rw [hsl_eq, getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
              ite_eq_right_iff.mpr (fun h => by wr_omega)]
            exact hbuf' t ht⟩

private lemma spiderMem_case4 {n k cap maxSlots j0 c r0 pos0 oldSl0 : ℕ}
    {rs : List (List ℕ)}
    {pathBuf vs fMeta' sKind' sCenter' sDeg' sSlot' leafCnt' leafTbl' rayLen' rayBuf' : List ℕ}
    {F : List RawSpider}
    (hMem1 : SpiderMem n k cap maxSlots fMeta' sKind' sCenter' sDeg' sSlot' leafCnt' leafTbl' rayLen' rayBuf'
      (F.set j0 (RawSpider.dropRay c r0 rs)))
    (hr_lt : r0 < rs.length) (hpos_lt : pos0 < (rs[r0]'hr_lt).length)
    (hR2 : 2 ≤ (rs[r0]'hr_lt).length) (hRn : (rs[r0]'hr_lt).length ≤ n)
    (hRlt : ∀ v ∈ rs[r0]'hr_lt, v < n)
    (hold_lt_ns1 : oldSl0 < fMeta'.getD 1 0)
    (hbuf_R' : ∀ t (ht : t < (rs[r0]'hr_lt).length), rayBuf'.getD (oldSl0 * n + t) 0 = (rs[r0]'hr_lt)[t]'ht)
    (hvs2 : 2 ≤ vs.length) (_hvs_le : vs.length ≤ n) (hvs_lt : ∀ v ∈ vs, v < n)
    (hPB_vs : ∀ t (ht : t < vs.length), pathBuf.getD t 0 = vs[t]'ht)
    (hF_lt_k : F.length < k) (hns1_room : fMeta'.getD 1 0 + 1 ≤ maxSlots)
    (htlen_comb : ((rs[r0]'hr_lt).length - pos0) + (vs.length - 1) ≤ n) :
    let R := rs[r0]'hr_lt
    let sc0 := F.length
    let ns1 := fMeta'.getD 1 0
    let endV0 := vs.getLastD 0
    let rayBuf2 := copyWithinRevPrefix rayBuf' rayBuf' (oldSl0 * n + pos0) (R.length - pos0) (ns1 * n) (R.length - pos0)
    let rayBuf3 := copySlicePrefix pathBuf rayBuf2 1 (ns1 * n + (R.length - pos0)) (vs.length - 1)
    SpiderMem n k cap maxSlots
      ((fMeta'.set 0 (sc0 + 1)).set 1 (ns1 + 1))
      (sKind'.set sc0 0) sCenter' (sDeg'.set sc0 1)
      (sSlot'.set (sc0 * cap) ns1) (leafCnt'.set sc0 2)
      ((leafTbl'.set (sc0 * cap) (R.getLastD 0)).set (sc0 * cap + 1) endV0)
      (rayLen'.set ns1 ((R.length - pos0) + (vs.length - 1)))
      rayBuf3 (rawForestCase4 F j0 c r0 pos0 rs vs) := by
  intro R sc0 ns1 endV0 rayBuf2 rayBuf3
  change pos0 < R.length at hpos_lt
  change 2 ≤ R.length at hR2
  change R.length ≤ n at hRn
  change ∀ v ∈ R, v < n at hRlt
  change ∀ t (ht : t < R.length), rayBuf'.getD (oldSl0 * n + t) 0 = R[t]'ht at hbuf_R'
  change (R.length - pos0) + (vs.length - 1) ≤ n at htlen_comb
  have hmlen1 := hMem1.meta_len
  have hKlen1 := hMem1.sKind_len
  have hClen1 := hMem1.sCenter_len
  have hDlen1 := hMem1.sDeg_len
  have hSlen1 := hMem1.sSlot_len
  have hLClen1 := hMem1.leafCnt_len
  have hLTlen1 := hMem1.leafTbl_len
  have hRLlen1 := hMem1.rayLen_len
  have hRBlen1 := hMem1.rayBuf_len
  have hcap := hMem1.cap_eq
  have hsc_cap_lt : sc0 * cap + 1 < k * cap := by
    have h1 : (sc0 + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hold_n_le : oldSl0 * n + pos0 + (R.length - pos0) ≤ ns1 * n := by
    have h1 : (oldSl0 + 1) * n ≤ ns1 * n := Nat.mul_le_mul_right n (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hns1_n_le : ns1 * n + (R.length - pos0) + (vs.length - 1) ≤ maxSlots * n := by
    have h1 : (ns1 + 1) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hRB2_len : rayBuf2.length = maxSlots * n := by rw [length_copyWithinRevPrefix, hRBlen1]
  have hRB3_len : rayBuf3.length = maxSlots * n := by rw [length_copySlicePrefix, hRB2_len]
  have hRB3_pres : ∀ sl < ns1, ∀ t < n, rayBuf3.getD (sl * n + t) 0 = rayBuf'.getD (sl * n + t) 0 := by
    intro sl hsl t ht
    have hlt_ns1 : sl * n + t < ns1 * n := by
      have h1 : (sl + 1) * n ≤ ns1 * n := Nat.mul_le_mul_right n (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    dsimp only [rayBuf3]
    rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega), ite_eq_right_iff.mpr (fun h => by wr_omega)]
    dsimp only [rayBuf2]
    rw [getD_copyWithinRevPrefix _ _ _ _ _ _ _ (by wr_omega), ite_eq_right_iff.mpr (fun h => by wr_omega)]
  wr_set Lnew := (R.drop pos0).reverse ++ vs.tail
  have hR_getD : rs.getD r0 [] = R := List.getD_eq_getElem rs [] hr_lt
  have hcase4_eq : rawForestCase4 F j0 c r0 pos0 rs vs =
      F.set j0 (RawSpider.dropRay c r0 rs) ++ [RawSpider.two Lnew] := by
    simp only [rawForestCase4, hR_getD, Lnew]
  rw [hcase4_eq]
  have hLnew_len : Lnew.length = (R.length - pos0) + (vs.length - 1) := by simp [Lnew]
  have hLnew_head : Lnew.headD 0 = R.getLastD 0 := by
    rw [list_headD_eq_getElem0 (by wr_omega), List.getElem_append_left (by simp; wr_omega),
      List.getElem_reverse, list_getLastD_eq_getElem (by wr_omega)]
    simp only [List.length_drop, List.getElem_drop]
    congr 1; wr_omega
  have hLnew_last : Lnew.getLastD 0 = endV0 := by
    dsimp only [endV0]
    rw [list_getLastD_eq_getElem (by wr_omega), List.getElem_append_right (by simp [Lnew]; wr_omega),
      List.getElem_tail, list_getLastD_eq_getElem (by wr_omega)]
    congr 1; simp [Lnew]; wr_omega
  have hfMeta1_len : (fMeta'.set 0 (sc0 + 1)).length = 2 := by simp [hmlen1]
  have hLT1_len : (leafTbl'.set (sc0 * cap) (R.getLastD 0)).length = k * cap := by simp [hLTlen1]
  refine ⟨hcap, by simp [hmlen1], by simp [hKlen1], hClen1, by simp [hDlen1],
    by simp [hSlen1], by simp [hLClen1], by simp [hLTlen1], by simp [hRLlen1], hRB3_len,
    ?_, by simp; wr_omega, ?_, ?_⟩
  · rw [getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]; simp [sc0]
  · rw [getD_set_self (by wr_omega)]; wr_omega
  · intro j' hj'
    simp only [List.length_append, List.length_set, List.length_singleton] at hj'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj'_lt | rfl
    · have hj'_set : j' < (F.set j0 (RawSpider.dropRay c r0 rs)).length := by
        rw [List.length_set]; exact hj'_lt
      simp only [List.getElem_append_left hj'_set]
      have hrep' := hMem1.spider_rep j' hj'_set
      have hne : j' ≠ sc0 := by wr_omega
      cases hFj' : (F.set j0 (RawSpider.dropRay c r0 rs))[j']'hj'_set with
      | two L2 =>
        rw [hFj'] at hrep'
        dsimp only
        rcases hrep' with ⟨hK', hD', hLC', hL2, hLn', hLlt', hlt0', hlt1', hsl', hrl', hbuf'⟩
        have hsl_lt_ns1 : sSlot'.getD (j' * cap + 0) 0 < ns1 := hsl'
        have hsl_eq : (sSlot'.set (sc0 * cap) ns1).getD (j' * cap + 0) 0 =
            sSlot'.getD (j' * cap + 0) 0 :=
          getD_set_ne (by
            have h0 := @row_index_ne_of_ne j' sc0 cap 0 0 hne (by wr_omega) (by wr_omega); wr_omega)
        refine ⟨by rw [getD_set_ne hne]; exact hK', by rw [getD_set_ne hne]; exact hD',
          by rw [getD_set_ne hne]; exact hLC', hL2, hLn', hLlt',
          by rw [getD_set_ne (@row_index_ne_of_ne j' sc0 cap 0 1 hne (by wr_omega) (by wr_omega)),
              getD_set_ne (by
                have h0 := @row_index_ne_of_ne j' sc0 cap 0 0 hne (by wr_omega) (by wr_omega); wr_omega)]; exact hlt0',
          by rw [getD_set_ne (@row_index_ne_of_ne j' sc0 cap 1 1 hne (by wr_omega) (by wr_omega)),
              getD_set_ne (by
                have h0 := @row_index_ne_of_ne j' sc0 cap 1 0 hne (by wr_omega) (by wr_omega); wr_omega)]; exact hlt1',
          by rw [hsl_eq, getD_set_self (by wr_omega)]; wr_omega,
          by rw [hsl_eq, getD_set_ne (by wr_omega)]; exact hrl',
          fun t ht => by rw [hsl_eq, hRB3_pres _ hsl' t (by wr_omega)]; exact hbuf' t ht⟩
      | many c' rs2 =>
        rw [hFj'] at hrep'
        dsimp only
        rcases hrep' with ⟨hK', hC', hD', hLC', h3', hrc', hrays'⟩
        refine ⟨by rw [getD_set_ne hne]; exact hK', hC',
          by rw [getD_set_ne hne]; exact hD', by rw [getD_set_ne hne]; exact hLC',
          h3', hrc', fun q hq => ?_⟩
        rcases hrays' q hq with ⟨hR2', hRn', hRlt', hltq, hsl', hrl', hbuf'⟩
        have hsl_lt_ns1 : sSlot'.getD (j' * cap + q) 0 < ns1 := hsl'
        have hsl_eq : (sSlot'.set (sc0 * cap) ns1).getD (j' * cap + q) 0 =
            sSlot'.getD (j' * cap + q) 0 :=
          getD_set_ne (by
            have h0 := @row_index_ne_of_ne j' sc0 cap q 0 hne (by wr_omega) (by wr_omega); wr_omega)
        refine ⟨hR2', hRn', hRlt',
          by rw [getD_set_ne (@row_index_ne_of_ne j' sc0 cap q 1 hne (by wr_omega) (by wr_omega)),
              getD_set_ne (by
                have h0 := @row_index_ne_of_ne j' sc0 cap q 0 hne (by wr_omega) (by wr_omega); wr_omega)]; exact hltq,
          by rw [hsl_eq, getD_set_self (by wr_omega)]; wr_omega,
          by rw [hsl_eq, getD_set_ne (by wr_omega)]; exact hrl',
          fun t ht => by rw [hsl_eq, hRB3_pres _ hsl' t (by wr_omega)]; exact hbuf' t ht⟩
    · have hle_set : (F.set j0 (RawSpider.dropRay c r0 rs)).length ≤ sc0 := by
        rw [List.length_set]
      have hsub_set : sc0 - (F.set j0 (RawSpider.dropRay c r0 rs)).length = 0 := by
        rw [List.length_set, Nat.sub_self]
      rw [List.getElem_append_right hle_set]
      simp only [hsub_set, List.getElem_cons_zero]
      dsimp only [sc0] at hsc_cap_lt hfMeta1_len hLT1_len ⊢
      refine ⟨getD_set_self (by wr_omega), getD_set_self (by wr_omega), getD_set_self (by wr_omega),
        by wr_omega, by wr_omega, ?_,
        by rw [getD_set_ne (by wr_omega), show F.length * cap + 0 = F.length * cap from Nat.add_zero _,
            getD_set_self (by wr_omega), hLnew_head],
        by rw [getD_set_self (by wr_omega), hLnew_last],
        by rw [show F.length * cap + 0 = F.length * cap from Nat.add_zero _,
            getD_set_self (by wr_omega), getD_set_self (by wr_omega)]; wr_omega,
        by rw [show F.length * cap + 0 = F.length * cap from Nat.add_zero _,
            getD_set_self (by wr_omega), getD_set_self (by wr_omega)]; wr_omega,
        fun t ht => ?_⟩
      · intro v hv
        rcases List.mem_append.1 hv with hvR | hvV
        · exact hRlt v (List.mem_of_mem_drop (List.mem_reverse.mp hvR))
        · exact hvs_lt v (List.mem_of_mem_tail hvV)
      · rw [show F.length * cap + 0 = F.length * cap from Nat.add_zero _, getD_set_self (by wr_omega)]
        by_cases htR : t < R.length - pos0
        · dsimp only [rayBuf3]
          rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
            ite_eq_right_iff.mpr (fun h => by wr_omega)]
          dsimp only [rayBuf2]
          rw [getD_copyWithinRevPrefix _ _ _ _ _ _ _ (by wr_omega),
            ite_eq_left_iff.mpr (fun h => (h ⟨by wr_omega, by wr_omega⟩).elim)]
          have hsub : ns1 * n + t - ns1 * n = t := by wr_omega
          rw [hsub]
          have hadd : oldSl0 * n + pos0 + (R.length - pos0 - 1 - t) =
              oldSl0 * n + (pos0 + (R.length - pos0 - 1 - t)) := by wr_omega
          rw [hadd, hbuf_R' (pos0 + (R.length - pos0 - 1 - t)) (by wr_omega)]
          rw [List.getElem_append_left (by simp; wr_omega)]
          simp only [List.getElem_reverse, List.length_drop, List.getElem_drop]
        · dsimp only [rayBuf3]
          rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega),
            ite_eq_left_iff.mpr (fun h => (h ⟨by wr_omega, by wr_omega⟩).elim)]
          have hsub : 1 + (ns1 * n + t - (ns1 * n + (R.length - pos0))) =
              1 + (t - (R.length - pos0)) := by wr_omega
          rw [hsub, hPB_vs (1 + (t - (R.length - pos0))) (by wr_omega)]
          rw [List.getElem_append_right (by simp; wr_omega), List.getElem_tail]
          congr 1; simp; wr_omega

/-! ## 2. `spiderExtendCase4` and `spiderExtend`: Cases 1–4 of `[RS95, (9.4)]` -/

/-- Case 4 helper: split ray `r` of a `many` spider `j` at position `pos` and attach `vs`. -/
wram_def spiderExtendCase4 (copySliceP copyWithinRevP dropRayP : ℕ)
    (n, cap, pathBuf, len, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, j, r, pos, endV) {
  rowOff := j * cap
  oldSl := mem[sSlot + rowOff + r]
  oldLen := mem[rayLen + oldSl]
  oldLeaf := mem[leafTbl + rowOff + r]
  tmp := dropRayP(n, cap, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, j, r)
  sc := mem[fMeta + 0]
  ns := mem[fMeta + 1]
  tLen := oldLen - pos
  tmp := copyWithinRevP(rayBuf, oldSl * n + pos, tLen, ns * n)
  tmp := copySliceP(pathBuf, 1, len - 1, rayBuf, ns * n + tLen)
  mem[rayLen + ns] := tLen + (len - 1)
  mem[sKind + sc] := 0
  mem[sDeg + sc] := 1
  mem[sSlot + sc * cap + 0] := ns
  mem[leafCnt + sc] := 2
  mem[leafTbl + sc * cap + 0] := oldLeaf
  mem[leafTbl + sc * cap + 1] := endV
  mem[fMeta + 0] := sc + 1
  mem[fMeta + 1] := ns + 1
  return 0
}

def spiderExtendCase4Cost (n : ℕ) : ℕ :=
  spiderDropRayCost n + 130 * n + 250

def spiderExtendCase4Spec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List RawSpider × ℕ × ℕ × ℕ × ℕ × List (List ℕ)) where
  pre := fun (n, k, cap, maxSlots, pathBuf, vs, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, j, r, pos, c, rs) args =>
    ⨆ (pPath : ℕ) (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ)
      (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ),
      ⌜args = [n, cap, pPath, vs.length, pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf,
          j, r, pos, vs.getLastD 0] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        pathBuf.length = n ∧
        2 ≤ vs.length ∧ vs.length ≤ n ∧ (∀ v ∈ vs, v < n) ∧
        (∀ t (ht : t < vs.length), pathBuf.getD t 0 = vs[t]'ht) ∧
        F.length < k ∧ fMeta.getD 1 0 + 2 ≤ maxSlots ∧
        (∃ hj : j < F.length, F[j]'hj = RawSpider.many c rs) ∧
        (∃ hr : r < rs.length, pos < (rs[r]'hr).length ∧
          ((rs[r]'hr).length - pos) + (vs.length - 1) ≤ n) ∧
        (rs.length = 3 →
          ((swapPop rs r).getD 0 []).length + (((swapPop rs r).getD 1 []).length - 1) ≤ n) ∧
        pPath + n < 2 ^ w ∧
        SpiderPtrsFit w n k cap maxSlots pMeta pKind pCen pDeg pSlot pLCnt pLTbl pRLen pRBuf⌝ *
      Assn.list pPath pathBuf *
      Assn.list pMeta fMeta * Assn.list pKind sKind * Assn.list pCen sCenter *
      Assn.list pDeg sDeg * Assn.list pSlot sSlot * Assn.list pLCnt leafCnt *
      Assn.list pLTbl leafTbl * Assn.list pRLen rayLen * Assn.list pRBuf rayBuf
  post := fun (n, k, cap, maxSlots, pathBuf, vs, fMeta, _sKind, _sCenter, _sDeg, _sSlot, _leafCnt, _leafTbl,
      _rayLen, _rayBuf, F, j, r, pos, c, rs) args res =>
    ⨆ (pPath : ℕ) (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ)
      (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ)
      (fMeta' : List ℕ) (sKind' : List ℕ) (sCenter' : List ℕ) (sDeg' : List ℕ) (sSlot' : List ℕ)
      (leafCnt' : List ℕ) (leafTbl' : List ℕ) (rayLen' : List ℕ) (rayBuf' : List ℕ),
      ⌜args = [n, cap, pPath, vs.length, pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf,
          j, r, pos, vs.getLastD 0] ∧ res = 0 ∧
        SpiderMem n k cap maxSlots fMeta' sKind' sCenter' sDeg' sSlot' leafCnt' leafTbl' rayLen' rayBuf'
          (rawForestCase4 F j c r pos rs vs) ∧
        fMeta'.getD 1 0 + totalLeaves (rawForestCase4 F j c r pos rs vs) ≤
          fMeta.getD 1 0 + totalLeaves F + 4⌝ *
      Assn.list pPath pathBuf *
      Assn.list pMeta fMeta' * Assn.list pKind sKind' * Assn.list pCen sCenter' *
      Assn.list pDeg sDeg' * Assn.list pSlot sSlot' * Assn.list pLCnt leafCnt' *
      Assn.list pLTbl leafTbl' * Assn.list pRLen rayLen' * Assn.list pRBuf rayBuf'

set_option maxHeartbeats 600000 in
theorem spiderExtendCase4_meets {w : ℕ} {prog : Program} {f copySliceP copyWithinRevP dropRayP : ℕ}
    (hproc : prog.procs[f]? = some (spiderExtendCase4 copySliceP copyWithinRevP dropRayP))
    (hcs : Meets w prog copySliceP ((copySliceSpec w).withCost fun (_, _, _, len, _) _ => 55 * len + 40))
    (hcwr : Meets w prog copyWithinRevP ((copyWithinRevSpec w).withCost fun (_, _, len, _) _ => 65 * len + 40))
    (hdr : Meets w prog dropRayP ((spiderDropRaySpec w).withCost fun (n, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderDropRayCost n)) :
    Meets w prog f ((spiderExtendCase4Spec w).withCost fun (n, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderExtendCase4Cost n) := by
  sep_enter ⟨n, k, cap, maxSlots, pathBuf, vs, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, j0, r0, pos0, c, rs⟩ with
    hMem hPBl hvs2 hvs_le hvs_lt hPB_vs hF_lt_k hns_room hFj_ex hr_ex hdem_safe hpbfit hfit
  rcases hFj_ex with ⟨hj, hFj⟩
  rcases hr_ex with ⟨hr_lt, hpos_lt, htlen_comb⟩
  rcases hfit with ⟨hmfit, hkfit, hcenfit, hdfit, hsfit, hlcfit, hltfit, hrlfit, hrbfit, hnfit, hk_w, hcap_w, hms_w, hw1⟩
  have hrep := hMem.spider_rep j0 hj
  rw [hFj] at hrep; dsimp only at hrep
  rcases hrep with ⟨_, hCj, hDj, hLCj, h3, hrscap, hrays⟩
  have hR := hrays r0 hr_lt
  have hSlen := hMem.sSlot_len
  have hLTlen := hMem.leafTbl_len
  have hRLlen := hMem.rayLen_len
  have hj_k : j0 < k := lt_of_lt_of_le hj hMem.sCount_le
  wr_set R := rs[r0]'hr_lt
  wr_set oldSl0 := sSlot.getD (j0 * cap + r0) 0
  have hrow_r_lt : j0 * cap + r0 < k * cap := by
    have h1 : (j0 + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hrow_fit : j0 * cap < 2 ^ w := by wr_omega
  have hgetOldSl : sSlot[j0 * cap + r0]'(by wr_omega) = oldSl0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hgetOldLen : rayLen[oldSl0]'(by wr_omega) = R.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hR.2.2.2.2.2.1
  have hgetOldLeaf : leafTbl[j0 * cap + r0]'(by wr_omega) = R.getLastD 0 := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hR.2.2.2.1
  sep_step -- rowOff := j * cap
  sep_step -- oldSl := mem[sSlot + rowOff + r]
  rw [hgetOldSl] at holdSl; subst holdSl
  sep_step -- oldLen := mem[rayLen + oldSl]
  simp only [hgetOldLen]
  sep_step -- oldLeaf := mem[leafTbl + rowOff + r]
  rw [hgetOldLeaf] at holdLeaf; subst holdLeaf
  sep_step from (n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, j0, r0, c, rs)
    with hMem1 hns1_le hns1_ge hpres1 -- tmp := dropRayP(...)
  · wr_set sc0 := F.length
    wr_set ns1 := fMeta'.getD 1 0
    have hmlen1 := hMem1.meta_len
    have hKlen1 := hMem1.sKind_len
    have hClen1 := hMem1.sCenter_len
    have hDlen1 := hMem1.sDeg_len
    have hSlen1 := hMem1.sSlot_len
    have hLClen1 := hMem1.leafCnt_len
    have hLTlen1 := hMem1.leafTbl_len
    have hRLlen1 := hMem1.rayLen_len
    have hRBlen1 := hMem1.rayBuf_len
    have hgetSc1 : fMeta'[0]'(by wr_omega) = sc0 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; simpa [sc0] using hMem1.sCount_eq
    have hgetNs1 : fMeta'[1]'(by wr_omega) = ns1 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hsc_cap_lt : sc0 * cap + 1 < k * cap := by
      have h1 : (sc0 + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
      have := hMem1.cap_eq; rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hold_lt_ns1 : oldSl0 < ns1 := lt_of_lt_of_le hR.2.2.2.2.1 hns1_ge
    have hold_n_le : oldSl0 * n + pos0 + (R.length - pos0) ≤ ns1 * n := by
      have h1 : (oldSl0 + 1) * n ≤ ns1 * n := Nat.mul_le_mul_right n (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hns1_n_le : ns1 * n + (R.length - pos0) + (vs.length - 1) ≤ maxSlots * n := by
      have h1 : (ns1 + 1) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hcost4 : 65 * (R.length - pos0) + 55 * (vs.length - 1) ≤ 120 * n := by
      have h1 : 65 * (R.length - pos0) ≤ 65 * n := Nat.mul_le_mul_left 65 (by wr_omega)
      have h2 : 55 * (vs.length - 1) ≤ 55 * n := Nat.mul_le_mul_left 55 (by wr_omega)
      wr_omega
    have hbuf_R' : ∀ t (ht : t < R.length), rayBuf'.getD (oldSl0 * n + t) 0 = R[t]'ht := fun t ht => by
      rw [(hpres1 oldSl0 hR.2.2.2.2.1).2 t (by wr_omega)]
      exact hR.2.2.2.2.2.2 t ht
    sep_step -- sc := mem[fMeta + 0]
    simp only [hgetSc1]
    sep_step -- ns := mem[fMeta + 1]
    simp only [hgetNs1]
    sep_step -- tLen := oldLen - pos
    subst htLen
    sep_step from (rayBuf', oldSl0 * n + pos0, R.length - pos0, ns1 * n) -- copyWithinRevP
    wr_set rayBuf2 := copyWithinRevPrefix rayBuf' rayBuf' (oldSl0 * n + pos0) (R.length - pos0) (ns1 * n) (R.length - pos0)
    have hRB2_len : rayBuf2.length = maxSlots * n := by rw [length_copyWithinRevPrefix, hRBlen1]
    sep_step from (pathBuf, rayBuf2, 1, vs.length - 1, ns1 * n + (R.length - pos0)) -- copySliceP
    sep_run
    · simp only [spiderExtendCase4Cost]; wr_omega
    · exact spiderMem_case4 hMem1 hr_lt hpos_lt hR.1 hR.2.1 hR.2.2.1 hold_lt_ns1 hbuf_R'
        hvs2 hvs_le hvs_lt hPB_vs hF_lt_k (by wr_omega) htlen_comb
    · have hfMeta1_len : (fMeta'.set 0 (sc0 + 1)).length = 2 := by simp [hmlen1]
      rw [getD_set_self (by wr_omega), totalLeaves_case4 hj hFj hr_lt h3]; wr_omega
  · exact ⟨hj, hFj⟩

/-- Pure specification of the forest produced by `spiderExtend` given `(F, vs, W_V)`. -/
def spiderExtendResult (F : List RawSpider) (vs : List ℕ) (W_V : Set ℕ) :
    List RawSpider → Prop := fun F' =>
  (vs.headD 0 ∉ rawForestOffWall W_V F ∧ F' = rawForestCase1 F vs) ∨
  (vs.headD 0 ∉ W_V ∧ ∃ (j : ℕ) (hj : j < F.length),
    (∃ (L : List ℕ) (pos : ℕ), F[j]'hj = RawSpider.two L ∧
      ∃ hpos : pos < L.length, vs.headD 0 = L[pos]'hpos ∧ F' = rawForestCase2 F j pos L vs) ∨
    (∃ (c : ℕ) (rs : List (List ℕ)), F[j]'hj = RawSpider.many c rs ∧
      vs.headD 0 = c ∧ F' = rawForestCase3 F j c rs vs) ∨
    (∃ (c : ℕ) (rs : List (List ℕ)) (r : ℕ) (hr : r < rs.length) (pos : ℕ),
      F[j]'hj = RawSpider.many c rs ∧
      ∃ hpos : pos < (rs[r]'hr).length, vs.headD 0 = (rs[r]'hr)[pos]'hpos ∧
      vs.headD 0 ≠ c ∧ F' = rawForestCase4 F j c r pos rs vs))

/-- Execute Cases 1–4 of `[RS95, (9.4)]` from an escape path `vs` stored in `pathBuf[0 .. len - 1]`. -/
wram_def spiderExtend (copySliceP copyWithinP copyWithinRevP findHitP extendCase4P : ℕ)
    (n, cap, mF, pathBuf, len, hitBuf, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf) {
  y := mem[pathBuf + 0]
  endV := mem[pathBuf + (len - 1)]
  if mem[mF + y] == 0 {
    sc := mem[fMeta + 0]
    ns := mem[fMeta + 1]
    tmp := copySliceP(pathBuf, 0, len, rayBuf, ns * n)
    mem[rayLen + ns] := len
    mem[sKind + sc] := 0
    mem[sDeg + sc] := 1
    mem[sSlot + sc * cap + 0] := ns
    mem[leafCnt + sc] := 2
    mem[leafTbl + sc * cap + 0] := y
    mem[leafTbl + sc * cap + 1] := endV
    mem[fMeta + 0] := sc + 1
    mem[fMeta + 1] := ns + 1
    return 0
  } else {
    tmp := findHitP(n, cap, fMeta, sDeg, sSlot, rayLen, rayBuf, y, hitBuf)
    j := mem[hitBuf + 1]
    r := mem[hitBuf + 2]
    pos := mem[hitBuf + 3]
    rowOff := j * cap
    if mem[sKind + j] == 0 {
      oldSl := mem[sSlot + rowOff + 0]
      oldLen := mem[rayLen + oldSl]
      ns := mem[fMeta + 1]
      tmp := copyWithinRevP(rayBuf, oldSl * n, pos + 1, ns * n)
      tmp := copyWithinP(rayBuf, oldSl * n + pos, oldLen - pos, (ns + 1) * n)
      tmp := copySliceP(pathBuf, 0, len, rayBuf, (ns + 2) * n)
      mem[rayLen + ns] := pos + 1
      mem[rayLen + (ns + 1)] := oldLen - pos
      mem[rayLen + (ns + 2)] := len
      mem[sKind + j] := 1
      mem[sCenter + j] := y
      mem[sDeg + j] := 3
      mem[leafCnt + j] := 3
      mem[sSlot + rowOff + 0] := ns
      mem[sSlot + rowOff + 1] := ns + 1
      mem[sSlot + rowOff + 2] := ns + 2
      mem[leafTbl + rowOff + 2] := endV
      mem[fMeta + 1] := ns + 3
      return 0
    } else {
      if y == mem[sCenter + j] {
        d := mem[sDeg + j]
        ns := mem[fMeta + 1]
        tmp := copySliceP(pathBuf, 0, len, rayBuf, ns * n)
        mem[rayLen + ns] := len
        mem[sSlot + rowOff + d] := ns
        mem[leafTbl + rowOff + d] := endV
        mem[sDeg + j] := d + 1
        mem[leafCnt + j] := d + 1
        mem[fMeta + 1] := ns + 1
        return 0
      } else {
        tmp := extendCase4P(n, cap, pathBuf, len, fMeta, sKind, sCenter, sDeg, sSlot,
          leafCnt, leafTbl, rayLen, rayBuf, j, r, pos, endV)
        return 0
      }
    }
  }
}

def spiderExtendCost (n k cap : ℕ) : ℕ :=
  spiderFindHitCost n k cap + spiderExtendCase4Cost n + 200 * n + 350

def spiderExtendSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × Set ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List RawSpider) where
  pre := fun (n, k, cap, maxSlots, W_V, M_F, pathBuf, vs, H,
      fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, F) args =>
    ⨆ (pF : ℕ) (pPath : ℕ) (pHit : ℕ)
      (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ) (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ),
      ⌜args = [n, cap, pF, pPath, vs.length, pHit,
          pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        M_F.length = n ∧ markSet M_F = rawForestOffWall W_V F ∧
        pathBuf.length = n ∧ H.length = 4 ∧
        2 ≤ vs.length ∧ vs.length ≤ n ∧ (∀ v ∈ vs, v < n) ∧
        (∀ t (ht : t < vs.length), pathBuf.getD t 0 = vs[t]'ht) ∧
        F.length < k ∧ (∀ j (hj : j < F.length), (F[j]'hj).leaves.length < cap) ∧
        fMeta.getD 1 0 + 3 ≤ maxSlots ∧
        -- Case-2 interior-hit safety (guaranteed because `y ∉ W_V` while endpoints of `L` lie in `W_V`)
        (∀ (j : ℕ) (hj : j < F.length) (L : List ℕ) (pos : ℕ) (hpos : pos < L.length),
          vs.headD 0 ∉ W_V → F[j]'hj = RawSpider.two L → vs.headD 0 = L[pos]'hpos → 0 < pos ∧ pos + 1 < L.length) ∧
        -- Case-4 demotion & new-spider length safety (guaranteed by `RawForestValid`)
        (∀ (j : ℕ) (hj : j < F.length) (c : ℕ) (rs : List (List ℕ)) (r : ℕ) (_hr : r < rs.length),
          F[j]'hj = RawSpider.many c rs → rs.length = 3 →
          ((swapPop rs r).getD 0 []).length + (((swapPop rs r).getD 1 []).length - 1) ≤ n) ∧
        (∀ (j : ℕ) (hj : j < F.length) (c : ℕ) (rs : List (List ℕ)) (r : ℕ) (hr : r < rs.length)
          (pos : ℕ) (hpos : pos < (rs[r]'hr).length),
          vs.headD 0 ∉ W_V → F[j]'hj = RawSpider.many c rs → vs.headD 0 = (rs[r]'hr)[pos]'hpos → vs.headD 0 ≠ c →
          ((rs[r]'hr).length - pos) + (vs.length - 1) ≤ n) ∧
        pF + n < 2 ^ w ∧ pPath + n < 2 ^ w ∧ pHit + 4 < 2 ^ w ∧
        SpiderPtrsFit w n k cap maxSlots pMeta pKind pCen pDeg pSlot pLCnt pLTbl pRLen pRBuf⌝ *
      Assn.list pF M_F * Assn.list pPath pathBuf * Assn.list pHit H *
      Assn.list pMeta fMeta * Assn.list pKind sKind * Assn.list pCen sCenter *
      Assn.list pDeg sDeg * Assn.list pSlot sSlot * Assn.list pLCnt leafCnt *
      Assn.list pLTbl leafTbl * Assn.list pRLen rayLen * Assn.list pRBuf rayBuf
  post := fun (n, k, cap, maxSlots, W_V, M_F, pathBuf, vs, _H,
      fMeta, _sKind, _sCenter, _sDeg, _sSlot, _leafCnt, _leafTbl, _rayLen, _rayBuf, F) args res =>
    ⨆ (pF : ℕ) (pPath : ℕ) (pHit : ℕ)
      (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ) (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ)
      (H' : List ℕ) (fMeta' : List ℕ) (sKind' : List ℕ) (sCenter' : List ℕ) (sDeg' : List ℕ)
      (sSlot' : List ℕ) (leafCnt' : List ℕ) (leafTbl' : List ℕ) (rayLen' : List ℕ) (rayBuf' : List ℕ),
      ⌜args = [n, cap, pF, pPath, vs.length, pHit,
          pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf] ∧ res = 0 ∧
        H'.length = 4 ∧
        ∃ F' : List RawSpider,
          SpiderMem n k cap maxSlots fMeta' sKind' sCenter' sDeg' sSlot' leafCnt' leafTbl' rayLen' rayBuf' F' ∧
          spiderExtendResult F vs W_V F' ∧
          fMeta'.getD 1 0 + totalLeaves F' ≤ fMeta.getD 1 0 + totalLeaves F + 4⌝ *
      Assn.list pF M_F * Assn.list pPath pathBuf * Assn.list pHit H' *
      Assn.list pMeta fMeta' * Assn.list pKind sKind' * Assn.list pCen sCenter' *
      Assn.list pDeg sDeg' * Assn.list pSlot sSlot' * Assn.list pLCnt leafCnt' *
      Assn.list pLTbl leafTbl' * Assn.list pRLen rayLen' * Assn.list pRBuf rayBuf'

set_option maxHeartbeats 1200000 in
theorem spiderExtend_meets {w : ℕ} {prog : Program}
    {f copySliceP copyWithinP copyWithinRevP findHitP extendCase4P : ℕ}
    (hproc : prog.procs[f]? = some (spiderExtend copySliceP copyWithinP copyWithinRevP findHitP extendCase4P))
    (hcs : Meets w prog copySliceP ((copySliceSpec w).withCost fun (_, _, _, len, _) _ => 55 * len + 40))
    (hcw : Meets w prog copyWithinP ((copyWithinSpec w).withCost fun (_, _, len, _) _ => 55 * len + 40))
    (hcwr : Meets w prog copyWithinRevP ((copyWithinRevSpec w).withCost fun (_, _, len, _) _ => 65 * len + 40))
    (hfh : Meets w prog findHitP ((spiderFindHitSpec w).withCost fun (n, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderFindHitCost n k cap))
    (hc4 : Meets w prog extendCase4P ((spiderExtendCase4Spec w).withCost fun (n, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderExtendCase4Cost n)) :
    Meets w prog f ((spiderExtendSpec w).withCost fun (n, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderExtendCost n k cap) := by
  sep_enter ⟨n, k, cap, maxSlots, W_V, M_F, pathBuf, vs, H,
      fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, F⟩ with
    hMem hFlen hFset hPBl hHlen hvs2 hvs_le hvs_lt hPB_vs hF_lt_k hleaves_lt hns_room
    hcase2_int hdem_safe hcase4_safe hffit hpbfit hhfit hfit
  rcases hfit with ⟨hmfit, hkfit, hcenfit, hdfit, hsfit, hlcfit, hltfit, hrlfit, hrbfit, hnfit, hk_w, hcap_w, hms_w, hw1⟩
  have hmlen := hMem.meta_len
  have hKlen := hMem.sKind_len
  have hClen := hMem.sCenter_len
  have hDlen := hMem.sDeg_len
  have hSlen := hMem.sSlot_len
  have hLClen := hMem.leafCnt_len
  have hLTlen := hMem.leafTbl_len
  have hRLlen := hMem.rayLen_len
  have hRBlen := hMem.rayBuf_len
  wr_set y0 := vs.headD 0
  wr_set endV0 := vs.getLastD 0
  have hy_eq : pathBuf[0]'(by wr_omega) = y0 := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), hPB_vs 0 (by wr_omega)]
    exact (list_headD_eq_getElem0 (by wr_omega)).symm
  have hend_eq : pathBuf[vs.length - 1]'(by wr_omega) = endV0 := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), hPB_vs (vs.length - 1) (by wr_omega)]
    exact (list_getLastD_eq_getElem (by wr_omega)).symm
  have hy_lt : y0 < n := by
    dsimp only [y0]; rw [list_headD_eq_getElem0 (by wr_omega)]; exact hvs_lt _ (List.getElem_mem _)
  have hend_lt : endV0 < n := by
    dsimp only [endV0]; rw [list_getLastD_eq_getElem (by wr_omega)]; exact hvs_lt _ (List.getElem_mem _)
  have hgetMF : M_F[y0]'(by wr_omega) = M_F.getD y0 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  sep_step -- y := mem[pathBuf + 0]
  simp only [hy_eq]
  sep_step -- endV := mem[pathBuf + (len - 1)]
  rw [hend_eq] at hendV; subst hendV
  sep_step -- if mem[mF + y] == 0
  · -- CASE 1: `y0 ∉ rawForestOffWall W_V F`
    have hy_notF : y0 ∉ rawForestOffWall W_V F := by
      rw [← hFset]; intro hm; exact hm.2 (by rw [← hgetMF]; exact hcond)
    wr_set sc0 := F.length
    wr_set ns0 := fMeta.getD 1 0
    have hgetSc : fMeta[0]'(by wr_omega) = sc0 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hMem.sCount_eq
    have hgetNs : fMeta[1]'(by wr_omega) = ns0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hsc_cap_lt : sc0 * cap + 1 < k * cap := by
      have h1 : (sc0 + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
      have h2 := hMem.cap_eq
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hns_n_le : ns0 * n + vs.length ≤ maxSlots * n := by
      have h1 : (ns0 + 1) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hcost_cs : 55 * vs.length ≤ 55 * n := Nat.mul_le_mul_left 55 hvs_le
    sep_step -- sc := mem[fMeta + 0]
    simp only [hgetSc]
    sep_step -- ns := mem[fMeta + 1]
    simp only [hgetNs]
    sep_step from (pathBuf, rayBuf, 0, vs.length, ns0 * n) -- copySliceP
    sep_run
    · simp only [spiderExtendCost]; wr_omega
    · refine ⟨rawForestCase1 F vs,
        spiderMem_case1 hMem hvs2 hvs_le hvs_lt hPB_vs hF_lt_k (by wr_omega),
        Or.inl ⟨hy_notF, rfl⟩, ?_⟩
      have hfMeta1_len : (fMeta.set 0 (sc0 + 1)).length = 2 := by simp [hmlen]
      rw [getD_set_self (by wr_omega), totalLeaves_case1]; wr_omega
  · -- `y0 ∈ rawForestOffWall W_V F` → call `findHitP`
    have hy_inF : y0 ∈ rawForestOffWall W_V F := by
      rw [← hFset]; exact ⟨by wr_omega, by rw [← hgetMF]; exact hcond⟩
    have hy_notW : y0 ∉ W_V := by rcases hy_inF with ⟨_, _, _, h⟩; exact h
    sep_step from (n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
        rayLen, rayBuf, y0, H, F) with hH'len hH'01 hH'hit hH'miss -- findHitP
    have hH'1 : H'.getD 0 0 = 1 := by
      rcases hH'01 with h0 | h1
      · exfalso
        rcases hy_inF with ⟨S, hS, hvS, _⟩
        rcases List.mem_iff_getElem.mp hS with ⟨j0, hj0, rfl⟩
        exact hH'miss h0 j0 hj0 hvS
      · exact h1
    rcases hH'hit hH'1 with ⟨hj, hr_deg, hpos_rl, hbuf_y⟩
    wr_set j0 := H'.getD 1 0
    wr_set r0 := H'.getD 2 0
    wr_set pos0 := H'.getD 3 0
    have hj_k : j0 < k := lt_of_lt_of_le hj hMem.sCount_le
    have hgetJ : H'[1]'(by wr_omega) = j0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetR : H'[2]'(by wr_omega) = r0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetPos : H'[3]'(by wr_omega) = pos0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hrow_fit : j0 * cap < 2 ^ w := by
      have h1 : (j0 + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hgetKind : sKind[j0]'(by wr_omega) = sKind.getD j0 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- j := mem[hitBuf + 1]
    simp only [hgetJ]
    sep_step -- r := mem[hitBuf + 2]
    simp only [hgetR]
    sep_step -- pos := mem[hitBuf + 3]
    simp only [hgetPos]
    sep_step -- rowOff := j * cap
    sep_step -- if mem[sKind + j] == 0
    · -- CASE 2: `F[j0] = RawSpider.two L`
      have hK0 : sKind.getD j0 0 = 0 := by rw [← hgetKind]; exact hcond_1
      have hrep := hMem.spider_rep j0 hj
      cases hFj : F[j0]'hj with
      | many c rs => rw [hFj] at hrep; dsimp only at hrep; wr_omega
      | two L =>
        rw [hFj] at hrep; dsimp only at hrep
        rcases hrep with ⟨_, hDj, hLCj, hL2, hLn, hLlt, hlt0, hlt1, hsl_lt, hrl_eq, hbuf_L⟩
        have hr0 : r0 = 0 := by wr_omega
        have hpos_lt : pos0 < L.length := by rw [hr0] at hpos_rl; wr_omega
        have hy_Lpos : y0 = L[pos0]'hpos_lt := by
          rw [hr0] at hbuf_y; rw [← hbuf_y, hbuf_L pos0 hpos_lt]
        wr_set oldSl0 := sSlot.getD (j0 * cap + 0) 0
        wr_set ns0 := fMeta.getD 1 0
        have hj0_cap_lt : j0 * cap < k * cap := by
          have h1 : (j0 + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
          have := hMem.cap_eq; rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
        have hgetOldSl : sSlot[j0 * cap]'(by wr_omega) = oldSl0 := by
          rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; rfl
        have hgetOldLen : rayLen[oldSl0]'(by wr_omega) = L.length := by
          rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hrl_eq
        have hgetNs : fMeta[1]'(by wr_omega) = ns0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
        have hold_le_ns : oldSl0 * n + L.length ≤ ns0 * n := by
          have h1 : (oldSl0 + 1) * n ≤ ns0 * n := Nat.mul_le_mul_right n (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
        have hns01 : (ns0 + 1) * n = ns0 * n + n := by ring
        have hns12 : (ns0 + 2) * n = (ns0 + 1) * n + n := by ring
        have hns2_le : (ns0 + 2) * n + vs.length ≤ maxSlots * n := by
          have h1 : (ns0 + 3) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
          have h2 : (ns0 + 3) * n = (ns0 + 2) * n + n := by ring
          wr_omega
        have hns1_le : (ns0 + 1) * n + (L.length - pos0) ≤ maxSlots * n := by
          have h1 : (ns0 + 2) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
          wr_omega
        have hns0_le : ns0 * n + (pos0 + 1) ≤ maxSlots * n := by
          have h1 : (ns0 + 1) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
        have h3cap : 3 ≤ cap := by
          have := hleaves_lt j0 hj; rw [hFj] at this; simp [RawSpider.leaves] at this; wr_omega
        have hrow2_lt : j0 * cap + 2 < k * cap := by
          have h1 : (j0 + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
        have hcost1 : 65 * (pos0 + 1) + 55 * (L.length - pos0) + 55 * vs.length ≤ 180 * n := by
          have h1 : 65 * (pos0 + 1) ≤ 65 * L.length := Nat.mul_le_mul_left 65 (by wr_omega)
          have h2 : 55 * (L.length - pos0) ≤ 55 * L.length := Nat.mul_le_mul_left 55 (by wr_omega)
          have h3 : 65 * L.length ≤ 65 * n := Nat.mul_le_mul_left 65 hLn
          have h4 : 55 * L.length ≤ 55 * n := Nat.mul_le_mul_left 55 hLn
          have h5 : 55 * vs.length ≤ 55 * n := Nat.mul_le_mul_left 55 hvs_le
          wr_omega
        sep_step -- oldSl := mem[sSlot + rowOff + 0]
        rw [hgetOldSl] at holdSl; subst holdSl
        sep_step -- oldLen := mem[rayLen + oldSl]
        simp only [hgetOldLen]
        sep_step -- ns := mem[fMeta + 1]
        simp only [hgetNs]
        sep_step from (rayBuf, oldSl0 * n, pos0 + 1, ns0 * n) -- copyWithinRevP
        wr_set rayBuf1 := copyWithinRevPrefix rayBuf rayBuf (oldSl0 * n) (pos0 + 1) (ns0 * n) (pos0 + 1)
        have hRB1_len : rayBuf1.length = maxSlots * n := by rw [length_copyWithinRevPrefix, hRBlen]
        have hns01 : (ns0 + 1) * n = ns0 * n + n := by ring
        have hns12 : (ns0 + 2) * n = (ns0 + 1) * n + n := by ring
        sep_step from (rayBuf1, oldSl0 * n + pos0, L.length - pos0, (ns0 + 1) * n) -- copyWithinP
        wr_set rayBuf2 := copySlicePrefix rayBuf1 rayBuf1 (oldSl0 * n + pos0) ((ns0 + 1) * n) (L.length - pos0)
        have hRB2_len : rayBuf2.length = maxSlots * n := by rw [length_copySlicePrefix, hRB1_len]
        sep_step from (pathBuf, rayBuf2, 0, vs.length, (ns0 + 2) * n) -- copySliceP
        have hpos_int := hcase2_int j0 hj L pos0 hpos_lt hy_notW hFj hy_Lpos
        sep_run
        · simp only [spiderExtendCost]; wr_omega
        · refine ⟨rawForestCase2 F j0 pos0 L vs,
            spiderMem_case2 hMem hj hFj hpos_lt hpos_int hy_Lpos hvs2 hvs_le hvs_lt hPB_vs h3cap hns_room,
            Or.inr ⟨hy_notW, j0, hj, Or.inl ⟨L, pos0, hFj, hpos_lt, hy_Lpos, rfl⟩⟩, ?_⟩
          rw [getD_set_self (by wr_omega), totalLeaves_case2 hj hFj]; wr_omega
    · -- `sKind[j0] == 1`: `F[j0] = RawSpider.many c rs`
      have hK1 : sKind.getD j0 0 ≠ 0 := by rw [← hgetKind]; exact hcond_1
      have hrep := hMem.spider_rep j0 hj
      cases hFj : F[j0]'hj with
      | two L => rw [hFj] at hrep; dsimp only at hrep; wr_omega
      | many c rs =>
        rw [hFj] at hrep; dsimp only at hrep
        rcases hrep with ⟨_, hCj, hDj, hLCj, h3, hrscap, hrays⟩
        have hr_lt : r0 < rs.length := by wr_omega
        have hR := hrays r0 hr_lt
        have hpos_lt : pos0 < (rs[r0]'hr_lt).length := by wr_omega
        have hy_Rpos : y0 = (rs[r0]'hr_lt)[pos0]'hpos_lt := by
          rw [← hbuf_y, hR.2.2.2.2.2.2 pos0 hpos_lt]
        have hgetCen : sCenter[j0]'(by wr_omega) = c := by
          rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hCj
        sep_step -- if y == mem[sCenter + j]
        · -- CASE 3: `y0 = c`
          have hy_c : y0 = c := by rw [← hgetCen]; exact hcond_2
          have hrs_lt_cap : rs.length < cap := by
            have := hleaves_lt j0 hj; rw [hFj] at this; simpa [RawSpider.leaves] using this
          wr_set ns0 := fMeta.getD 1 0
          have hgetD : sDeg[j0]'(by wr_omega) = rs.length := by
            rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hDj
          have hgetNs : fMeta[1]'(by wr_omega) = ns0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
          have hrow_d : j0 * cap + rs.length < k * cap := by
            have h1 : (j0 + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
          have hns_n_le : ns0 * n + vs.length ≤ maxSlots * n := by
            have h1 : (ns0 + 1) * n ≤ maxSlots * n := Nat.mul_le_mul_right n (by wr_omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
          have hcost_cs : 55 * vs.length ≤ 55 * n := Nat.mul_le_mul_left 55 hvs_le
          sep_step -- d := mem[sDeg + j]
          simp only [hgetD]
          sep_step -- ns := mem[fMeta + 1]
          simp only [hgetNs]
          sep_step from (pathBuf, rayBuf, 0, vs.length, ns0 * n) -- copySliceP
          sep_run
          · simp only [spiderExtendCost]; wr_omega
          · refine ⟨rawForestCase3 F j0 c rs vs,
              spiderMem_case3 hMem hj hFj hrs_lt_cap hvs2 hvs_le hvs_lt hPB_vs (by wr_omega),
              Or.inr ⟨hy_notW, j0, hj, Or.inr (Or.inl ⟨c, rs, hFj, hy_c, rfl⟩)⟩, ?_⟩
            rw [getD_set_self (by wr_omega), totalLeaves_case3 hj hFj]; wr_omega
        · -- CASE 4: `y0 ≠ c`, delegate to `extendCase4P`
          have hy_ne_c : y0 ≠ c := by rw [← hgetCen]; exact hcond_2
          sep_step from (n, k, cap, maxSlots, pathBuf, vs, fMeta, sKind, sCenter, sDeg, sSlot,
              leafCnt, leafTbl, rayLen, rayBuf, F, j0, r0, pos0, c, rs)
            with hMem4 hpot4 -- tmp := extendCase4P(...)
          · sep_run
            · simp only [spiderExtendCost]; wr_omega
            · exact ⟨rawForestCase4 F j0 c r0 pos0 rs vs, hMem4,
                Or.inr ⟨hy_notW, j0, hj, Or.inr (Or.inr ⟨c, rs, r0, hr_lt, pos0, hFj, hpos_lt, hy_Rpos, hy_ne_c, rfl⟩)⟩,
                hpot4⟩
          · exact ⟨hj, hFj⟩
          · exact ⟨hr_lt, hpos_lt, hcase4_safe j0 hj c rs r0 hr_lt pos0 hpos_lt hy_notW hFj hy_Rpos hy_ne_c⟩
          · exact hdem_safe j0 hj c rs r0 hr_lt hFj

end MinorDecomp.Wall
